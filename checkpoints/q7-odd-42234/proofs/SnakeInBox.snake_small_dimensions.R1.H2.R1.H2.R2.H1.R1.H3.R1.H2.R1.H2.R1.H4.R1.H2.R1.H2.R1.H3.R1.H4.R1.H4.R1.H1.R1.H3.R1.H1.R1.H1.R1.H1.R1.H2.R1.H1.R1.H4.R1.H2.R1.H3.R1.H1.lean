import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 1105972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 69825364451407)) (node (node (lf 385055) (lf 3506473) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 11274715176) (lf 129205167038635) (lf 129205167038635)) (lf 8486466157489704943750) (lf 61029808136231)) (node (node (lf 87421443301523) (lf 3162451) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187619) (lf 128658162139236) (lf 3557187619) (lf 3557187619)) (lf 1695823) (lf 1062978719843958954)) (node (node (lf 846764701413228692) (lf 3424633) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399648939) (lf 122609976533143) (lf 17248919761))) (node (node (node (lf 873787397950718084) (lf 3195149) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 15704580202) (lf 96218610196643) (lf 96218610196643)) (lf 55530505150531) (lf 778321)) (node (node (lf 270353) (lf 3391797) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 14630469684) (lf 7315267629) (lf 7315267629)) (lf 128107668906183) (lf 1044962122311188646)) (node (node (lf 10330428896601853558792) (lf 3391835) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538661720085) (lf 14966972619) (lf 15906726061)) (node (node (lf 14966595743) (lf 3408255) (lf 14966595743) (lf 14966595743)) (lf 8389107771) (lf 1117012018962530504) (lf 2039929))) (node (node (node (lf 1237127) (lf 3277077) (lf 1237127) (lf 1237127)) (node (lf 31339370061861) (lf 13422960712) (lf 31339370061861) (lf 31339370061861)) (lf 125908377215173) (lf 15504023779)) (node (node (lf 10134659219) (lf 3408193) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 136904835899593)) (node (node (lf 50031738740763) (lf 3457381) (lf 50031738740763) (lf 50031738740763)) (lf 104465954128038) (lf 5704933395) (lf 61030076833839)) (node (node (lf 88521290514576) (lf 425989) (lf 88521290514576) (lf 88521290514576)) (lf 138551150198940) (lf 14899962010) (lf 2072701))) (node (node (node (lf 630829) (lf 3408159) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 16912621692) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98530627489893313900199942) (lf 13134568224772871192612)) (node (node (lf 83417800140907063963435012) (lf 3342663) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 138552693194836) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 13355938164705535475754)) (node (node (lf 981871590655615122) (lf 3309933) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416524441) (lf 14497259668) (lf 140203773485287)) (node (node (lf 11476983971) (lf 15704342533) (lf 11476983971) (lf 11476983971)) (lf 17114325167) (lf 8389304397) (lf 141304358756543)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 13422878792) (lf 125905692598437) (lf 125905692598437)) (lf 5570617411) (lf 122610245099727)) (node (node (lf 1302673) (lf 3244331) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 117659019165736) (lf 129205167022243) (lf 129205167022243)) (lf 44535120437257) (lf 1612345298024710182)) (node (node (lf 118208171548823) (lf 3375445) (lf 118208171548823) (lf 118208171548823)) (node (lf 11289668610479358230546) (lf 128658296356966) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 5302214727) (lf 59930565189709)) (node (node (lf 4228128799) (lf 3539321) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 999917878962077846) (lf 1153052362330144976))) (node (node (node (lf 303109) (lf 3326221) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 16912539772) (lf 127005338443943) (lf 127005338443943)) (lf 55531042054213) (lf 193520355377184)) (node (node (lf 1319057) (lf 3522869) (lf 1319057) (lf 1319057)) (node (lf 90673421238059478307651620) (lf 16643981364) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107132035269) (lf 136904835916005)) (node (node (lf 119307280507029) (lf 3318163) (lf 119307280507029) (lf 119307280507029)) (lf 11363464594523139899412) (lf 16040845519) (lf 139104127639725)) (node (node (lf 12819095703) (lf 3539327) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 1117012018828214424) (lf 25233924152))) (node (node (node (lf 79790579942186610048679940) (lf 3227927) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724715757726105608) (lf 14362484822) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8412670170696942895236) (lf 15772475619)) (node (node (lf 12013723795) (lf 3522881) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 125357748158536) (lf 7449485359) (lf 7449485359)) (lf 120410416455883) (lf 16712016041)) (node (node (lf 10404369013426501156891) (lf 3408231) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104465551376534) (lf 6107586627) (lf 69826438291503)) (node (node (lf 2617548835) (lf 13422362629) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 745557) (lf 140754468831420))) (node (node (node (lf 1679505) (lf 3522851) (lf 1679505) (lf 1679505)) (node (lf 25841543503907) (lf 10200973336) (lf 25841543503907) (lf 25841543503907)) (lf 127007083520195) (lf 130307497681093)) (node (node (lf 117108257235091) (lf 3457353) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 126458199326806) (lf 16040583343) (lf 16040583343)) (lf 663629) (lf 131407546245347)) (node (node (lf 4093878299) (lf 3309935) (lf 4093878299) (lf 4093878299)) (lf 136351858360472) (lf 1761367) (lf 140203773485231)) (node (node (lf 15235113123) (lf 16912449541) (lf 15235113123) (lf 15235113123)) (lf 4228358177) (lf 6376087639) (lf 140754602934462)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 1026915284316102788) (lf 14362402902) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 13624713411) (lf 140202699612319)) (node (node (lf 1433735) (lf 3178801) (lf 1433735) (lf 1433735)) (node (lf 1053944578930204834) (lf 128654135607336) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1477224663142154248) (lf 128108608643239)) (node (node (lf 14429642899) (lf 3490133) (lf 14429642899) (lf 14429642899)) (node (lf 12550824099) (lf 136355146301546) (lf 12550824099) (lf 12550824099)) (lf 7449731143) (lf 68726792429645)) (node (node (lf 6375596059) (lf 3391869) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 119311441764505) (lf 1153052362061512880))) (node (node (node (lf 1351813) (lf 3260687) (lf 1351813) (lf 1351813)) (node (lf 15503515811) (lf 10201735192) (lf 15503515811) (lf 15503515811)) (lf 97926681115943859833552900) (lf 6778806339)) (node (node (lf 1543675923) (lf 3473723) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 116560715481146) (lf 15906218155) (lf 15906218155)) (lf 7969930299079227113608) (lf 15638257865)) (node (node (lf 119309428007061) (lf 3473761) (lf 119309428007061) (lf 119309428007061)) (lf 12416606359) (lf 5436448841) (lf 16980484301)) (node (node (lf 1318945) (lf 1106053) (lf 1318945) (lf 1318945)) (lf 8389107757) (lf 6107586587) (lf 141303956054201))) (node (node (node (lf 6198790635083801870468) (lf 3424537) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 15302008932) (lf 101716168335525) (lf 101716168335525)) (lf 47833655337027) (lf 15772442787)) (node (node (lf 29138736029715) (lf 3490115) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 138551887888456) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 1925227)) (node (node (lf 102814874558611) (lf 3539303) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 5704933445) (lf 17114718443)) (node (node (lf 2886000675) (lf 14362001413) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 8389353557) (lf 2089087))) (node (node (node (lf 1679517) (lf 3162407) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 117657945423896) (lf 58827831861283) (lf 58827831861283)) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 954848892909928580) (lf 3195211) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3288703017) (lf 139652339056726) (lf 3288703017) (lf 3288703017)) (lf 893005) (lf 130307900334251)) (node (node (lf 4093878293) (lf 3391859) (lf 4093878293) (lf 4093878293)) (lf 34638576115739) (lf 12617996332616565440534) (lf 16040960233)) (node (node (lf 55528088969251) (lf 1187847) (lf 55528088969251) (lf 55528088969251)) (lf 11806195463340117327904) (lf 6376054863) (lf 17249067257)))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 15301927012) (lf 56628003266595) (lf 56628003266595)) (lf 15235375299) (lf 1004422578034032798)) (node (node (lf 1695919) (lf 3309873) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 12482723892) (lf 4094009387) (lf 4094009387)) (lf 128106595147973) (lf 127008828350631)) (node (node (lf 13745439023113) (lf 3424599) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538661834789) (lf 139654620758136) (lf 33538661834789) (lf 33538661834789)) (lf 14027448519) (lf 13429788191944442740780)) (node (node (lf 86441664369572614550798358) (lf 3506557) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 136903762026697) (lf 679987))) (node (node (node (lf 188423) (lf 3522835) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 1187892) (lf 26940786663461) (lf 26940786663461)) (lf 125907840311491) (lf 6913024035)) (node (node (lf 3422740499) (lf 3277119) (lf 3422740499) (lf 3422740499)) (node (lf 12684992677) (lf 126456320278586) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 7969822190145161576584) (lf 3309923) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819259559) (lf 941365585509941392) (lf 9298226494919463764140)) (node (node (lf 270367) (lf 10200743941) (lf 270367) (lf 270367)) (lf 139100906021037) (lf 12765570287405265141786) (lf 140754200232120))) (node (node (node (lf 368657) (lf 3162395) (lf 368657) (lf 368657)) (node (lf 101716705222821) (lf 15704662122) (lf 101716705222821) (lf 101716705222821)) (lf 56630687899719) (lf 59930162274341)) (node (node (lf 29139004497941) (lf 3342661) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 59930565173291)) (node (node (lf 120407194820755) (lf 3457387) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 1531270608053633044) (lf 16040911055)) (node (node (lf 87650737709102135901454371) (lf 15301640197) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12819325087) (lf 1024085) (lf 210015244501054))) (node (node (node (lf 385041) (lf 3375401) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 128653061865496) (lf 102816082665643) (lf 102816082665643)) (lf 7896134315035445444742) (lf 1062975421309026468)) (node (node (lf 47830836387863) (lf 3408207) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686313) (lf 136354072559706) (lf 11879686313) (lf 11879686313)) (lf 14027432133) (lf 129207851638955)) (node (node (lf 10537361557) (lf 3539315) (lf 10537361557) (lf 10537361557)) (lf 11584825526706189451290) (lf 12617996332616565440534) (lf 16040927409)) (node (node (lf 55528357437477) (lf 10201653272) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969377509408) (lf 8523603999) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3260675) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 12482723847) (lf 95119098552483) (lf 95119098552483)) (lf 5570601027) (lf 69825364451359)) (node (node (lf 647199) (lf 3522857) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 102265856147496) (lf 102816082649251) (lf 102816082649251)) (lf 1646665) (lf 1612349146651181126)) (node (node (lf 10268893331) (lf 3195219) (lf 10268893331) (lf 10268893331)) (node (lf 3557187603) (lf 136354743648356) (lf 3557187603) (lf 3557187603)) (lf 5436465223) (lf 1071985919098699946)) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 122060287959238) (lf 17248919729))) (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 16643981319) (lf 11342766243) (lf 11342766243)) (lf 55531042021443) (lf 778273)) (node (node (lf 401425) (lf 3424565) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 15301640244) (lf 4094009381) (lf 4094009381)) (lf 119310502125705) (lf 1071984270166769830)) (node (node (lf 10330428900450345598984) (lf 3178845) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608782372) (lf 16040714443) (lf 139104127639781)) (node (node (lf 10671579287) (lf 3441023) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 977398781112287384) (lf 3080313))) (node (node (node (lf 1368199) (lf 3293461) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 14227767313) (lf 26940786647049) (lf 26940786647049)) (lf 125908377247941) (lf 15772459235)) (node (node (lf 10403094675) (lf 3440961) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 116561655005256) (lf 3288719403) (lf 3288719403)) (lf 58829979607107) (lf 136904835899561)) (node (node (lf 50031738707987) (lf 3506533) (lf 50031738707987) (lf 50031738707987)) (lf 104465954128022) (lf 6107619411) (lf 69826438324303)) (node (node (lf 88521290481808) (lf 1089588) (lf 88521290481808) (lf 88521290481808)) (lf 138551150084252) (lf 122060489179290) (lf 8389500989))) (node (node (node (lf 9887797121271134814212) (lf 3522847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 17046683665) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98531217785703672605851654) (lf 1603340847750348836)) (node (node (lf 83418980732527781374738436) (lf 3375433) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 139652204838996) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 13355938164705535279146)) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (lf 16711622825) (lf 118761551593620) (lf 131407411994831)) (node (node (lf 12013854883) (lf 15704563818) (lf 12013854883) (lf 12013854883)) (lf 17114325151) (lf 8389304349) (lf 140203773386943)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 774711505958748292) (lf 14227767303) (lf 774711505958748292) (lf 774711505958748292)) (lf 6644359235) (lf 140202699612375)) (node (node (lf 1433745) (lf 3260715) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 119858042454056) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142154308) (lf 1612349146650951718)) (node (node (lf 14429659287) (lf 3391829) (lf 14429659287) (lf 14429659287)) (node (lf 1532083) (lf 136354877866086) (lf 1532083) (lf 1532083)) (lf 6375989323) (lf 59930565189677)) (node (node (lf 6375612447) (lf 3187075) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 122060220711062) (lf 1153052362330144944))) (node (node (node (lf 565253) (lf 3162383) (lf 565253) (lf 565253)) (node (lf 15503532199) (lf 17046683655) (lf 15503532199) (lf 15503532199)) (lf 55531042086981) (lf 1859683)) (node (node (lf 1450129) (lf 3359035) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 16912449588) (lf 11879686315) (lf 11879686315)) (lf 128107668906181) (lf 128108608659657)) (node (node (lf 119307817394327) (lf 3375457) (lf 119307817394327) (lf 119307817394327)) (lf 11363464596172608667668) (lf 8781650092566125297862) (lf 16980484325)) (node (node (lf 14966579351) (lf 57349) (lf 14966579351) (lf 14966579351)) (lf 4094074925) (lf 1794139) (lf 25233924152))) (node (node (node (lf 79791760533807327459983364) (lf 3277079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724719606218145800) (lf 14630469649) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8412670172895966150788) (lf 15504007363)) (node (node (lf 12013756563) (lf 3547567) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 126457259802696) (lf 3154468903) (lf 3154468903)) (lf 129206509478091) (lf 15638012073)) (node (node (lf 87421711769747) (lf 3424615) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 6107586579) (lf 13503516619794991923246)) (node (node (lf 2885984291) (lf 13422862408) (lf 2885984291) (lf 2885984291)) (lf 8523341883) (lf 745549) (lf 17181941948))) (node (node (node (lf 1286277) (lf 3178789) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 102264782405656) (lf 58827831877675) (lf 58827831877675)) (lf 118211393167559) (lf 125909316706469)) (node (node (lf 117108525670547) (lf 3490121) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 128657222615126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315529805) (lf 131407546245323)) (node (node (lf 237595) (lf 3342703) (lf 237595) (lf 237595)) (lf 1531963) (lf 52232641470535) (lf 140203773452495)) (node (node (lf 8338730055520019054755) (lf 16912523388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228325409) (lf 6376087631) (lf 140203706269886)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 14630469639) (lf 1368103) (lf 1368103)) (lf 15235326147) (lf 140202699579599)) (node (node (lf 1695879) (lf 3211569) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (lf 1477224663142137864) (lf 131407277777095)) (node (node (lf 14429708439) (lf 3539285) (lf 14429708439) (lf 14429708439)) (node (lf 12550824083) (lf 138554169589866) (lf 12550824083) (lf 12550824083)) (lf 7449862223) (lf 68726792429613)) (node (node (lf 4228112407) (lf 3416479) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 136903762043081) (lf 1153051262549885104))) (node (node (node (lf 1613957) (lf 3293455) (lf 1613957) (lf 1613957)) (node (lf 15503581351) (lf 11274616849) (lf 15503581351) (lf 15503581351)) (lf 117111478853827) (lf 6778806307)) (node (node (lf 1812111379) (lf 3522875) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 117660227125306) (lf 11879686309) (lf 11879686309)) (lf 8560226109437932765320) (lf 15638257833)) (node (node (lf 6789122479188201341064) (lf 3490145) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308711) (lf 12396576851988690042896) (lf 16980484269)) (node (node (lf 2214846493) (lf 1187845) (lf 2214846493) (lf 2214846493)) (lf 8389107741) (lf 6107521051) (lf 136904835801273))) (node (node (node (lf 7379382255801213173892) (lf 3473689) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 15435874321) (lf 128104447402149) (lf 128104447402149)) (lf 56629748359235) (lf 8634112179769926238370)) (node (node (lf 46730922074131) (lf 3178821) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 139651399532616) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 61030211084387)) (node (node (lf 120407060603027) (lf 3359083) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 5704933397) (lf 16040943823)) (node (node (lf 3422871587) (lf 14362386518) (lf 3422871587) (lf 3422871587)) (lf 69823216705567) (lf 8389353549) (lf 69826438225983))) (node (node (node (lf 1679533) (lf 3211559) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 119856968712216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486173379) (lf 1062977070778040516)) (node (node (lf 954848893111279748) (lf 3244363) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11215841098488869093392) (lf 125358956118106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14027432139) (lf 131407411962059)) (node (node (lf 237589) (lf 3424627) (lf 237589) (lf 237589)) (lf 11584834534455804051498) (lf 1540282755446358038) (lf 17248936173)) (node (node (lf 29140078338083) (lf 1105937) (lf 29140078338083) (lf 29140078338083)) (lf 1441185969646010416) (lf 8523604055) (lf 17249050873)))) (node (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 15435874311) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1017924579749298371) (lf 1144036915530088606)) (node (node (lf 927837191354318982) (lf 3195187) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 13422362676) (lf 7315234859) (lf 7315234859)) (lf 110514274869385) (lf 131407143297191)) (node (node (lf 18143619768329) (lf 3473751) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661834773) (lf 139654889193596) (lf 33538661834773) (lf 33538661834773)) (lf 14966989007) (lf 15906726117)) (node (node (lf 10805829787) (lf 3539325) (lf 10805829787) (lf 10805829787)) (lf 4094124085) (lf 119311307448473) (lf 203416228479026))) (node (node (node (lf 319495) (lf 3178773) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 12482723857) (lf 31338833174565) (lf 31338833174565)) (lf 125908377182403) (lf 7181459523)) (node (node (lf 5570224147) (lf 3309887) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 128655343566906) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 16712016101)) (node (node (lf 7969822190145161560200) (lf 3375461) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819259543) (lf 5839167571) (lf 1957999)) (node (node (lf 2214830105) (lf 10201636888) (lf 2214830105) (lf 2214830105)) (lf 139100906021021) (lf 122610245001371) (lf 136904768684216))) (node (node (node (lf 630801) (lf 3195163) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 16643981329) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834057990211) (lf 1603340847750594628)) (node (node (lf 46731190542357) (lf 3162439) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 126458065109076) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 59930564976683)) (node (node (lf 120409073901723) (lf 3539307) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 119311307415701) (lf 16040911023)) (node (node (lf 11208532131) (lf 15301910628) (lf 11208532131) (lf 11208532131)) (lf 17114325179) (lf 696349) (lf 1720444884026638398))) (node (node (node (lf 647185) (lf 3408169) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 136349643374616) (lf 129204361732267) (lf 129204361732267)) (lf 8486430125394151096454) (lf 1062977070777794724)) (node (node (lf 10256524826167014998022) (lf 3178833) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 797232803100295312) (lf 138553095848026) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906513101) (lf 1071986469458690250)) (node (node (lf 12684861595) (lf 3252619) (lf 12684861595) (lf 12684861595)) (lf 11584834533905444192282) (lf 122610110881991) (lf 17248936145)) (node (node (lf 55528894308389) (lf 11274616839) (lf 55528894308389) (lf 55528894308389)) (lf 1441184869865881632) (lf 52232909938767) (lf 3195139))))) (node (node (node (node (node (lf 548871) (lf 3293443) (lf 548871) (lf 548871)) (node (lf 125905424130211) (lf 12483354682) (lf 125905424130211) (lf 125905424130211)) (lf 6644342851) (lf 69825364418639)) (node (node (lf 647215) (lf 3162411) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 109962437656616) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453701) (lf 1612349146651181094)) (node (node (lf 118207768879251) (lf 3227987) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840803) (lf 138553766936676) (lf 3959840803) (lf 3959840803)) (lf 6376005711) (lf 1941613)) (node (node (lf 2214846491) (lf 3473785) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 122060287959190) (lf 17248886993))) (node (node (node (lf 73733) (lf 3260685) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 16644104312) (lf 127004935774371) (lf 127004935774371)) (lf 46734412161093) (lf 6376005665)) (node (node (lf 663569) (lf 3473717) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 15435874356) (lf 7315234853) (lf 7315234853)) (lf 128106595147913) (lf 1071983720075411622)) (node (node (lf 10330428900450345582600) (lf 3277149) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464596172608782356) (lf 14966972615) (lf 130307900350669)) (node (node (lf 12819095707) (lf 3473791) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 1117012018962530456) (lf 25233924152))) (node (node (node (lf 1630343) (lf 3162391) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 14228267092) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7822338331541218279556) (lf 15369789635)) (node (node (lf 12013707411) (lf 3473729) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 117661166649416) (lf 3288719399) (lf 3288719399)) (lf 12175256455500821782594) (lf 128108474212521)) (node (node (lf 10404224882845128286226) (lf 3539301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101167016493206) (lf 5839151171) (lf 69826438324271)) (node (node (lf 88521156264080) (lf 12482723845) (lf 88521156264080) (lf 88521156264080)) (lf 1564735) (lf 14698496154) (lf 208915598770236))) (node (node (node (lf 1286289) (lf 3359011) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 17046839422) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217821735768159698950) (lf 130307766132963)) (node (node (lf 83418980840616371454885892) (lf 3408201) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226791) (lf 119861129461846) (lf 12819226791) (lf 12819226791)) (lf 630859) (lf 13355929156955920744490)) (node (node (lf 2214830107) (lf 3211631) (lf 2214830107) (lf 2214830107)) (lf 16711622809) (lf 14295793812) (lf 131407411994799)) (node (node (lf 15235080355) (lf 16643981317) (lf 15235080355) (lf 15235080355)) (lf 1144019321196232862) (lf 12839492371139302883356) (lf 140754603065566)))) (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026913085091496068) (lf 14228185172) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 97322144410151951708749891) (lf 122610245099679)) (node (node (lf 1695889) (lf 3309867) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 125355600674856) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101424440460528091144) (lf 13208364209366475784230)) (node (node (lf 10671546515) (lf 3424597) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 138553901154406) (lf 1466531) (lf 1466531)) (lf 7449731147) (lf 68726792478797)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 119311441764553) (lf 1071986469257216176))) (node (node (node (lf 1122437) (lf 3211535) (lf 1122437) (lf 1122437)) (node (lf 11745419427) (lf 17046757502) (lf 11745419427) (lf 11745419427)) (lf 97926090784102505085681668) (lf 6913040483)) (node (node (lf 1712273) (lf 3391803) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 17046683700) (lf 11611234469) (lf 11611234469)) (lf 128106595131529) (lf 128108608659625)) (node (node (lf 119309428007063) (lf 3408225) (lf 119309428007063) (lf 119309428007063)) (lf 12819308723) (lf 1712209) (lf 15906676941)) (node (node (lf 14966841503) (lf 1105925) (lf 14966841503) (lf 14966841503)) (lf 4094074909) (lf 6376087579) (lf 141303956185305))) (node (node (node (lf 79791760605864921497911300) (lf 3375385) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724719606218129416) (lf 14630920282) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8412670172896167501956) (lf 15504007331)) (node (node (lf 801725406134829203) (lf 3359043) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4228243499) (lf 128656283091016) (lf 4228243499) (lf 4228243499)) (lf 120410282221763) (lf 136904835670185)) (node (node (lf 102815008792731) (lf 3457383) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 102157552558725185994768402) (lf 13503584176538449985582)) (node (node (lf 3422855203) (lf 14227767301) (lf 3422855203) (lf 3422855203)) (lf 8523341871) (lf 1024091) (lf 16980476092))) (node (node (node (lf 1417349) (lf 3227941) (lf 1417349) (lf 1417349)) (node (lf 58827026554915) (lf 109961363914776) (lf 58827026554915) (lf 58827026554915)) (lf 127007486189767) (lf 130307766132933)) (node (node (lf 117108525703317) (lf 3539273) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 136353804124246) (lf 1450033) (lf 1450033)) (lf 630853) (lf 131407546245291)) (node (node (lf 2214830101) (lf 3482023) (lf 2214830101) (lf 2214830101)) (lf 33539064487979) (lf 47834326425623) (lf 140203773452463)) (node (node (lf 1351717) (lf 17046683653) (lf 1351717) (lf 1351717)) (lf 4228259873) (lf 8523604059) (lf 141304359002361)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 14630838362) (lf 56627600613411) (lf 56627600613411)) (lf 13624729795) (lf 140202699579551)) (node (node (lf 1433759) (lf 3244337) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 138549740404776) (lf 3288703019) (lf 3288703019)) (lf 114912455614661) (lf 128108608413863)) (node (node (lf 7895918115861830975622) (lf 3359063) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638579237) (lf 139653681234026) (lf 31339638579237) (lf 31339638579237)) (lf 100949364644900102929465414) (lf 13429720636300764741676)) (node (node (lf 6375596055) (lf 3441021) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 119311441666201) (lf 811091))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 11275477032) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907571876035) (lf 7181492323)) (node (node (lf 5570207763) (lf 3162431) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 119859250413626) (lf 12685025453) (lf 12685025453)) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 7969714099905612644488) (lf 3514795) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819308695) (lf 14027448521) (lf 139104127590605)) (node (node (lf 2214846489) (lf 1089553) (lf 2214846489) (lf 2214846489)) (lf 68723570810925) (lf 52232909905947) (lf 140754200363224))) (node (node (node (lf 7379454313395251101828) (lf 3490073) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222823) (lf 15436226662) (lf 101716705222823) (lf 101716705222823)) (lf 47834058006599) (lf 1876069)) (node (node (lf 29139004465171) (lf 3195205) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 117661971955796) (lf 7449600047) (lf 7449600047)) (lf 129206509461699) (lf 61030211084363)) (node (node (lf 120409073885339) (lf 3391851) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 46734814781461) (lf 16040943791)) (node (node (lf 3422904355) (lf 14630469637) (lf 3422904355) (lf 3422904355)) (lf 11732696719070832476190) (lf 8389353501) (lf 210015244632158))) (node (node (node (lf 918828892453732484) (lf 3227943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 125354526933016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023044291) (lf 1062977070778040484)) (node (node (lf 1237015) (lf 3293515) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 126458467762266) (lf 11879702701) (lf 11879702701)) (lf 13758980293) (lf 131407411962027)) (node (node (lf 499741) (lf 3473779) (lf 499741) (lf 499741)) (lf 11584834534455804051482) (lf 1540278906820018198) (lf 17248936169)) (node (node (lf 55528894275619) (lf 1187975) (lf 55528894275619) (lf 55528894275619)) (lf 1441185969646010400) (lf 6376054815) (lf 141304291885304)))) (node (node (node (node (lf 1597587) (lf 3326217) (lf 1597587) (lf 1597587)) (node (lf 10847144907794660253702) (lf 15436144742) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1613893) (lf 1144036915530023070)) (node (node (lf 1187857) (lf 3277107) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 14227767348) (lf 3288703013) (lf 3288703013)) (lf 119311039013063) (lf 1071984270166999238)) (node (node (lf 10330320810210796666888) (lf 3490135) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 29140480991253) (lf 16040730831) (lf 16980484331)) (node (node (lf 10805829783) (lf 3359103) (lf 10805829783) (lf 10805829783)) (lf 4094124077) (lf 136903762026649) (lf 1859763))) (node (node (node (lf 581639) (lf 3195157) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 12483436602) (lf 22542605918217) (lf 22542605918217)) (lf 117111747322053) (lf 7181459491)) (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 136351925076026) (lf 15906349229) (lf 15906349229)) (lf 58829979623499) (lf 15638241481)) (node (node (lf 1269787) (lf 3391845) (lf 1269787) (lf 1269787)) (lf 12013854871) (lf 6107603027) (lf 69826438324327)) (node (node (lf 270365) (lf 11274616837) (lf 270365) (lf 270365)) (lf 103916332482716) (lf 14899962058) (lf 1153058409375531192))) (node (node (node (lf 368669) (lf 3244315) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 16644186232) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687883331) (lf 1603340847750594596)) (node (node (lf 46732801155093) (lf 3211591) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 128657088397396) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 61030076801067)) (node (node (lf 120409073868947) (lf 3178861) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 14497259716) (lf 17114718415)) (node (node (lf 11476967587) (lf 15435874309) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 1024077) (lf 1720444884026638398))) (node (node (node (lf 385031) (lf 3424553) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 138548666662936) (lf 102815948431523) (lf 102815948431523)) (lf 8486466154191170060422) (lf 1892455)) (node (node (lf 10256777031044749778950) (lf 3211601) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1466419) (lf 139652607492186) (lf 1466419) (lf 1466419)) (lf 15906480325) (lf 1071986469458690218)) (node (node (lf 10805813397) (lf 3375481) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 122610110881943) (lf 17248936113)) (node (node (lf 55528894341157) (lf 11275395112) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 69825364451415) (lf 3219847))))) (node (node (node (node (node (lf 286739) (lf 3326211) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 13422362631) (lf 125905692565667) (lf 125905692565667)) (lf 5033746499) (lf 69825364418591)) (node (node (lf 9961593105864873607174) (lf 3195179) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 116559507521576) (lf 129205167055019) (lf 129205167055019)) (lf 40136939708425) (lf 13208364209366475784230)) (node (node (lf 10671562903) (lf 3277139) (lf 10671562903) (lf 10671562903)) (node (lf 3959840787) (lf 139653278580836) (lf 3959840787) (lf 3959840787)) (lf 7449747535) (lf 68726792478821)) (node (node (lf 2214846487) (lf 3506553) (lf 2214846487) (lf 2214846487)) (lf 105015911276715) (lf 118761685827734) (lf 17248886961))) (node (node (node (lf 172037) (lf 3293453) (lf 172037) (lf 172037)) (node (lf 11745435815) (lf 16912449543) (lf 11745435815) (lf 11745435815)) (lf 55530505183301) (lf 663585)) (node (node (lf 1187977) (lf 3506485) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 15704342580) (lf 7315365933) (lf 7315365933)) (lf 119311039013061) (lf 15638257893)) (node (node (lf 101715094462613) (lf 3342685) (lf 101715094462613) (lf 101715094462613)) (lf 11363446580124630417428) (lf 16040714439) (lf 139104127639757)) (node (node (lf 14966579355) (lf 3506559) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 1117012018962432152) (lf 25233924152))) (node (node (node (lf 40134926082057) (lf 3211543) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145828) (lf 14362001425) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8412634141899923931268) (lf 15369789603)) (node (node (lf 10403111059) (lf 3506497) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 119860189937736) (lf 4228259887) (lf 4228259887)) (lf 12175328519692063703115) (lf 16712016073)) (node (node (lf 10404368998033204142098) (lf 3359079) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954029718) (lf 5839151123) (lf 69826438291535)) (node (node (lf 1335331) (lf 12483338298) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 122060489179290) (lf 17181941996))) (node (node (node (lf 1417361) (lf 3457315) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (lf 118210990497987) (lf 128108474425541)) (node (node (lf 86321931657363) (lf 3424585) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 125358687682646) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 13355938164155175485482)) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 118761551593620) (lf 140203773485263)) (node (node (lf 12013887651) (lf 16644087928) (lf 12013887651) (lf 12013887651)) (lf 4228358193) (lf 1826911) (lf 140754603065534)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 14362001415) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13356277955) (lf 140202699612367)) (node (node (lf 1302663) (lf 3457325) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 126455112319016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1477220814650114056) (lf 128108608643271)) (node (node (lf 118208171532435) (lf 3473749) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466515) (lf 139653412798566) (lf 1466515) (lf 1466515)) (lf 6375989319) (lf 68726792478765)) (node (node (lf 4228112411) (lf 3375485) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 136903762043093) (lf 1153052362329948336))) (node (node (node (lf 1220741) (lf 3244303) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 10200743953) (lf 127005338427555) (lf 127005338427555)) (lf 97926681079912863791333380) (lf 7181475939)) (node (node (lf 1204243) (lf 3440955) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 109963645616186) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769540) (lf 16712016103)) (node (node (lf 119307280490633) (lf 3440993) (lf 119307280490633) (lf 119307280490633)) (lf 12416606375) (lf 5436465225) (lf 15906676909)) (node (node (lf 8191210140627843104918) (lf 1089543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107765) (lf 6107586635) (lf 141303956185273))) (node (node (node (lf 110512261243017) (lf 3408153) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 15301640209) (lf 97318121824421) (lf 97318121824421)) (lf 1630279) (lf 15772442819)) (node (node (lf 1220629) (lf 3391811) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 136352864600136) (lf 7449468971) (lf 7449468971)) (lf 129206375243971) (lf 9150634525732254580904)) (node (node (lf 120407194837147) (lf 3506535) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 1744981) (lf 16040943847)) (node (node (lf 6644080675) (lf 14228168788) (lf 6644080675) (lf 6644080675)) (lf 8523341855) (lf 745501) (lf 140754468831420))) (node (node (node (lf 1417373) (lf 3309861) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 116558433779736) (lf 58827831894059) (lf 58827831894059)) (lf 127008023060679) (lf 128108474179749)) (node (node (lf 702645114753925252) (lf 3162443) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3288719401) (lf 138552827412566) (lf 3288719401) (lf 3288719401)) (lf 7315497029) (lf 130307900334283)) (node (node (lf 270365) (lf 3359091) (lf 270365) (lf 270365)) (lf 33539064422427) (lf 1540282755446358086) (lf 9372022478413690945710)) (node (node (lf 29139809902627) (lf 17046741118) (lf 29139809902627) (lf 29139809902627)) (lf 4094042145) (lf 6376087583) (lf 17249067261)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 15301640199) (lf 56628003282983) (lf 56628003282983)) (lf 15235342531) (lf 1144036915530088654)) (node (node (lf 1695903) (lf 3260721) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 139649252048936) (lf 3020251173) (lf 3020251173)) (lf 119310502125765) (lf 131407143526567)) (node (node (lf 1253401) (lf 3408215) (lf 1253401) (lf 1253401)) (node (lf 31339638579221) (lf 138555109113976) (lf 31339638579221) (lf 31339638579221)) (lf 14027448523) (lf 13429788191944845393964)) (node (node (lf 6375858207) (lf 3473789) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 136903762043033) (lf 811059))) (node (node (node (lf 73735) (lf 3490067) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 426001) (lf 1384489) (lf 1384489)) (lf 117111747289283) (lf 6913024067)) (node (node (lf 1812127763) (lf 3244351) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 125356808634426) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 7969822186296669536392) (lf 3539297) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416508055) (lf 14027432137) (lf 139104127590573)) (node (node (lf 2214846489) (lf 1187973) (lf 2214846489) (lf 2214846489)) (lf 68723570810909) (lf 50033349713947) (lf 140754200363192))) (node (node (node (lf 237585) (lf 3522841) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 15704342545) (lf 128105521160359) (lf 128105521160359)) (lf 56630151028807) (lf 59930162520101)) (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 61030211084331)) (node (node (lf 102815008776339) (lf 3441003) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 5704818709) (lf 17114718439)) (node (node (lf 6644129827) (lf 14630821978) (lf 6644129827) (lf 6644129827)) (lf 12819325103) (lf 696397) (lf 210015244632126))) (node (node (node (lf 253969) (lf 3309863) (lf 253969) (lf 253969)) (node (lf 10994736881380318609451) (lf 126454038577176) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127008023109831) (lf 1044961022799544484)) (node (node (lf 47830433718291) (lf 3342667) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702697) (lf 128657491050586) (lf 11879702697) (lf 11879702697)) (lf 15906480331) (lf 131407411765419)) (node (node (lf 10805813403) (lf 3506547) (lf 10805813403) (lf 10805813403)) (lf 11584834534455803985946) (lf 1540282755446259734) (lf 16040927441)) (node (node (lf 29140078370853) (lf 10200743943) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969645944864) (lf 8523604047) (lf 3162371)))) (node (node (node (node (lf 1597603) (lf 3178765) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 15704342535) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55530236715075) (lf 1144036915261587614)) (node (node (lf 139273) (lf 3375413) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 14362001460) (lf 4094042157) (lf 4094042157)) (lf 114912455614601) (lf 1071984270166999206)) (node (node (lf 10330428900450345598996) (lf 3539287) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33538930286629) (lf 13893198023) (lf 15906726093)) (node (node (lf 12819112095) (lf 3383707) (lf 12819112095) (lf 12819112095)) (lf 4094124061) (lf 136903761928345) (lf 1851570))) (node (node (node (lf 1122439) (lf 3227925) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 13422362641) (lf 26940786663433) (lf 26940786663433)) (lf 125907840344261) (lf 106993846205060452603936802)) (node (node (lf 82814444134824463330082835) (lf 3375425) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486564) (lf 138550948364346) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829174300739) (lf 15638241449)) (node (node (lf 50031738724379) (lf 3424613) (lf 50031738724379) (lf 50031738724379)) (lf 12819161239) (lf 5704933443) (lf 61030076833871)) (node (node (lf 270361) (lf 11275378728) (lf 270361) (lf 270361)) (lf 138551150198956) (lf 122060489179290) (lf 1153058409375531192))) (node (node (node (lf 630813) (lf 3277083) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 16912449553) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687948871) (lf 1603336999258325028)) (node (node (lf 46732801187861) (lf 3227975) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (lf 1053962173398221003) (lf 13355938164705535475786)) (node (node (lf 837756402579759250) (lf 3195245) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 118761551593620) (lf 17114718383)) (node (node (lf 12013838499) (lf 15436128358) (lf 12013838499) (lf 12013838499)) (lf 140200551866527) (lf 1024029) (lf 141304358887647))) (node (node (node (lf 647175) (lf 3457321) (lf 647175) (lf 647175)) (node (lf 129204227498147) (lf 139648178307096) (lf 129204227498147) (lf 129204227498147)) (lf 8486466157489772093574) (lf 61029808365639)) (node (node (lf 10256777031044682629126) (lf 3342673) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (lf 1062963875027697860) (lf 1071986469458493610)) (node (node (lf 12684861589) (lf 3408249) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 119311441649815) (lf 17248919785)) (node (node (lf 88253503491431971867082756) (lf 425991) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4765294659) (lf 52232909938719) (lf 3227907))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d4014802717fa27443d3897d12fe2054405899d11420c9c5e182fd138a0d0c1e283db18d227b25fecc2b1382312c4dc80f50b22161c2c28525178b2e9c07a8bc490ff30ac4e08c4b137200a40138361137a2ff44e887a712fe202c450832b075e27a43f789ed0be621fa5fecc4b137203d42c885850bce21fe61580f50052009c01287a512fa25fc4c288151016203c4ce88a110fe0c9c5e1824905fa27141098349078a0f6c5fe4cc193c21c1c4ec4bb3805600945d94cbf8f4e3084655cbe712fd31ce220856298e30d943dc4c2b93ca31cc6158c4b137231c4655834b0f7132f63448cbb84260d12655c59d0b2e273465589d09973205448a856e98e30d2c3db4c2b98e627944e08c71069a30aa638c34b189626e463887ba99672f7c4c74ca98b2e1eea652cca70d1131ce4f28ca5189626e465989d106ca1edc3dc8ca90b3a31ca65bc751170932ce62589b90b2e32cc3dc4ca593ca312c4dc8ca518e316746384ca5996627043dd87f3194932d640a899d18d1326e0158029004e326a5e2c029004e0c9c5e182fd138a2f141a14ca58052009c4f483af194a2f8c1954cb398960d944dc4cb18be631a4657cbb70add24664c18918995b267c48a4cab984232a6487880f12823292653cba11275329635786bb1947277464089d898f719844ec48b99062259c45c4c6d88b21a0a62ec6430f3d312e6368c5d13c920d62828c4a9013021c404883498db31ec6364ca1874e0dd2643c947133e238a636cc87037e270462b8c6d075e315a643c1bf190d327e3ce86fc990f27046438c56993b05742e34c9b9142242c1938c998f321562636c39918d9325e207847a992b1d1c3ea4c71939a17646384c938bce1f62648c1bf0249323e0ae8396991b1cb403a48839026220a645c71b0f1921f64c1887c99132f7c49d4c87875e31c2642cc4f0655320e5f58b9e990300ac0148bd298ff11043394c438e62310a63ecb2d114531ee1a789c098f318b43414c7788b231d6316868898e730844e64c718fe627a2637c22b0d3d31b63e589e898d70c2c1ed839098d317cc3ec4c67988a21ea632c46b1761318e3098c618ed61f9262ec1bf18b9317e237869c98bb0d740138025024a316e42a8811130e1e9a62ccbdf1255315e0148027004a04941958c559892213a5f9c7e717e61fa2629c2e501353146406892e989f31244604c4d8bee18a4625c5070fa931264c988a0988f1b243db4c45932624f2621c73300e931064c38c3f926a215261ec6c70f6930ee207855c8d1b1cf43464c39887a157261bc80d130121664c58858986b26044c188c298671f6428987d698630fd4617c3990f9530b60438147105a216e4c6885a98571b244de4c298f4e2f843ec4c278ade14443ea4c25902a26743ec4c2386160d0a610c02b004e307e29d8558983b203c43f4c1b8f36306644f899f12dd305e30484d70b8d305618583908e6f1cdc03a4c138eae1f9a608c4750b15303e4bf8c0d93262642605cbdf113d30262c787ba980f163c3dc4c058d5e1ed2601c58f0b0d30062f687d8975f2ebc1244bd197a221fa5ffc60d0b152ff63ec89ec97f720544ce87d697f313642e348a9902622a25fbc3bb0f992fd63ab87e497e718543af809a97e3202c5f7c97f0f4d2fb64bf899311420c9a488c81112212fae2ac894112da243a5f4c911126a229a5f3c99312152f96193865f17c72d8c4524be192fa2f7e4cf899c97bb1a0c5edcba112f92f665b887a897af182c2c54bd588ae1a0a5e9c62d0cbd2f464b68984979f2eb44ce4bcd935a008c5e5c30f061a00825e4c97b10e92f1e1b988ab902a22aa5e2c9b3135a0f641eb809a97870bfc5e0c029004e0c9a5dfc46f17612ebe5d7887e977b110425c48eb902223aa5ddc7230f912ee622f856f0a261a0a5dbc9191306268a46fc97b11bd2ed631a879a9767116424745fb8a8617ec22f856e976316342c34baf901e26143d44bad902a2eae4be87a897531d5c3c84ba78f522dbe5b788a0974b217c445c96711152e8e17f83a706452e864cf8946973f10a432f4b9d8c5a19725cdc53d0f352e662c78584972f0b0c1394b958cee19d427e872f00e92e1e2938b8697271db4293809a97230a243814b8f8e9e1c0a5c6c62f0e0e1b7a5c5c62f0e0e2cd436f8b89931e254e4cf8952970f0ba404d4b858fe21f925c1c64d00412e0631786e696ff13dc3e34b7d870617025bdc3df07ba026a5bcc7ef0fd12dde323879e96eb1fbc5b9c75d0fc92dc649e8b6f932625fa4a6c96d12992cc6598800c96db0c8c0f6867896d71fbc3f24b698fde1f9a5b3c391035a17025b2c15d0b812d8e407894096c31c7437d4b5f8c22183c04d4b5d8c921e7a5adc6790ce61b0c1054b3f801a07f459f4b5987761c9a5abc6fd0e060af427b807496ab1fbc3e44b538e3a1f325a8c7510df92d3e3f787c6969b134403a4b4b905a2d2603187fd10412d1e3fc80d7168b1fdc0064b438c9e13643804b41801a2cfe03187f71316207a59ec82b131623ea394c7ef0f951c9e394872700e92cee26b8b398c1e16f259bc79d16452cd61d787c4966711bc2c14b31810e1fec4c6882c965f20b40434b2d901a2652595c96f133e25f2594c41308221bea593c36102712c960858586964708ac3504b218d320d2258fc15f001e01d258ec02f018605e40af808900e9) (ReplayFast.packedGroup 6 0x1d0c39e84629143033c6998a610c5e02b4055859d0b2229745248a390f4625f44bf881510162674450893d0cba1c145a78a650be61f5439d873d0f1a29543598a3506b60cac6b9c3990f9934ce31787070bb229142ce8d7d14b920362438d73101a36046998a5c9b0f163c6ad4d3394b218bc2438a6100d2019c32a8739015a02ac32e893b102a251c4ce85d9148a16642c78a41149233743d6878d0fe234ca6c2c1b70c51337603480670caa1ce452c862f015a02ac66e878f0d5e1cec6368a549b0702ac053834b19d5360652c8d7f8c5e35f6669865c96571e6c59587a89af71abc6af8a549af308c43524d6784621a82406c80d1ace1f2a6bbc7a712fe202c49e865c9acf359c3f98a5c9acf359c6b9848714b235d6317865c9ae7203452c87050e0e1f345304d7189ba171a6b7cb4f14c935b61e58d6b837e0fd2406c80d14ba0e64067848714720d5c6b4cba70655359e49e880b12fe203e1ae87a8901b045c03289b7101a29242c780f2901b0e64406880f0e0a34c26b2c6530f3d23264d483f51027204c464480f873220343f9880e9ac7267440a893b0cb935863b78790901f0e64067848714b218bc6b0865d1276250440a880f122a251c45286c71482358c3578a549ac71164341873b0e7a29943f285e70ade1e641948a389ac3121c52c862f0cba250440788a51aae1eda6afc4591abb1cf43414d578732033c1a5832b147120362438a590c5e29843838d3f132a203449f865c9a671cec5328d158be61f52243c1ed090e29746ab8d151a65356e2ec8a449ab306fc02383590249355e2438a5d147207ec1b18a349a2b02ac05386c904c92cb6596893e999f02ac0538d14890f333c2434d5588b21a226a9c73d0d09354611c83f29a9f109c32d4d4d883e11442474d4b8a8a2d126a4c1bf023d351e2ec8a609a8b207c2ed80629a871c143e64d41883a159269fc7070f8934f62ed8d3b8a7e15045a04d398c5e1c24215865a9a6f090c0924d35815a02ac67c4487890e34ce51a80db83f628e2069c9f11366027406980db168134c63f987c69a5f0bf43cd4d2d8b26163c5208429148934ae39d869c9a5306ec06c811e9a4f0f141a44b4b801a21cc3fdc98d0ff521d65a58086890f07b42438a550156029c43a4d25815a02ac03480670eae2ea4690c7390f193476151829d07f521d6359822b04bd121e4c881ed14b218bc2438d1d0f6229743d1897d102a251c4ce8a3903ea3484532873d046e27c405580a7013a1a14341821304be1b2c52084570faa1f5c16881971003021c417880110ea086a691c6e70dc2139c2624d218fde298468fc707166934764c8862f0156029c12d826504261eb452e87a312fa20544a386850e7a29943f78a610e0e346e3e283af1471121e52c84870e0a1c1c3e38a609a330bf417f8a3d07b60d242be87e8983f0364192468781ba307a243c93d03da2964317865b1a2e2974343848690ab1a144a38811902a1ff64be87a28d0f0d4451c448794b218bc0f6841d0d0e29042148a451a2e29743d48987102221544c0880d125e230c4be8815128e107c243873b0e7a29943fe868908b229242c88a310fce0f141ed8a39147a06fc1cd83f48ffb1cf453287410e76072411b88ad114227c44d9821b0fce28e443983c507b61ff451e87fb05fe0e6c1ba800d01660c92243c683089e116424284871492164451881bf0c52048c2f380f50b15345e05580a70d9234561b182648d0f02b405580a70d961e4412f84b304ca1cec109844f06961a1c4a3881512fa1ea41b18a5c9a27097c39d82130d0934461a88d0f85fe0e6c1914ba9815a02ac3f78ba89a1b1acc12f4d0b8d721a72684c81f00c534062f385ed1a01341e1ab87a69a0b10a432d4d0399a6196a680c5bd149933fe1818b4499fb0f141c74b458ff22d1267dc4590add33e6382879299ef265467ac80d13021e9a679c0dd064933c6043874b106624a44b44cef97c61972477c98b11dd0f0620884f508950efe1e0806f077d33b6316862f16161d3c5884ceb8456098a674c4fb09f219ca673c75b045e1a7a672cb7f09b52ff623b8bfc99c711d434e858b0eb61d64089809a99c31d6c3c84cdf808201142c58a1099bb019c03480ad0e721e4a66dc6410ced33661a9804702493356578858f15c5331e2c2849d0b15326e3ae85350f2131ee236869c976716442c3487f976626f4615887f13820d6c0158029004e1e9c4bf880b114224f4195832707320ebc3cb89e90f921c143958c7a97e311bc2c34bc58d621a7a5d9cbb3193630aa5d9cc4b13720d8461589c1178a27245f889d101ea00a401387a7176625fc4ee880b045622841a282fd064d2fc66158c9b189626e46638591139a30ac5f889c0998f03d42c3844f18562f1466389c8978b27046158cd513a2312c4dc8bc50b362734610890b101625fc66bc3510f4d334e5b887a2978b270462589b9009e03d46698139026e05f461583511366070404b8bc499ab312c4dc804f19a6312c4dc80f50b2a04e42c281a1026e05f44d981c099a7312c1b089b890ff30ac64d887e99a3088c1a24ccf901633364bf87a29997268c664cc370f45331e0158025198d23a64b688e8976733145d94cc7891e3316474880f198726143d14c9b86a2270243fcc2b138221fc4e68bf197e2326a5fec7590d3921fe43f8c2b1382)) (q (ReplayFast.packedGroup 6 0x1c141cc8e4906c62a22724c1fb1c9236a272cca2515da026c2b08e590ac9396e512809a9cb3023c2c68615192e1fa472bc1a90b1539563af875d15aa2834726c09b1c8f18541f187e89c8b1d5c3a88e3b1ca61d7c3ae873b1c8a2b7450689cf1486282c4e68adb01362d3c0c187051886058c1dd817b15620bfc5af8ad70a86391a722c7570ea2394c3ae8e451c9a2d3a729c62d0c5e2c22726ce3d0e6215940198e431886392e0bd85c49c8b2d3c71e8e450ac9391e3cd897512e225b44c98959122e1b7c37085fb097a09ac7294e458e761d5c3a8875d169e391c3b88705073238e43af841d0066310c0b183bb1c96391472687b5144a296c51189e516222be455e809b05fe060c3cd897512da25044ac86610dbe1b840fe84c1097a394e13788749057262c4154e4d883a3934728c97512da250432d4e4f86c61eda726ce4f0b32393455e4e4f955e393617f879a9c9710745858ab90f6e0bfc1a58363151e07ec32d8e4997c60c8a723ce3d0e621c142a18565083a00cc6218e430ac205ec2e28e4115ea391622c8e3e9c87104426e4e4195f216645634e3f8d06329e653865a9c7b00bc0bf8c429c7738e43af87510eae2c0c50c89db15fe2c0456c8635169e1dc462187b5077605ec2c78599156e2b9c56482ff08b238ec6c6854315e62d7e5af85c09b1b1e6c6c6856e9c77179c2f485c115e538e63f787f1162d38de01780330ac924565fa8a649023204448a4e3585fe0c8a719c3db069138c63f687e49c5f1fc43da4e2d8d8e2eb2715c2130d11375e05680a7089e11646eb4e2986160d22645c0ad01561d3c6454df38b3237ca486c98312190e361c6879e9c4f1d843f24e2586161e7a49fc983127d388e48e8935134e1f52428c98310a1387e70f89a49b4f18b46d348e79306239a599c58d166538863598a349c3f25343414e1d97961e7a70dc7eb06721a7a70cc6f9072d385e04480651c292f2e4db89f517953856187815e9c27042c5184e1183f60c9a5fac7ef17e9383e22c8e0d8ade1a0c705c94d12352eb605680a713ea023425b84b9086612024a3cbad128d38265f087d49c0f332c3ea4e05815a02ac39d873d0f1e1c7452c4e03815a02ac39d878f1b4a1c74700ca550e7a29626ffcd990fa937f609a8a309bf702b405587050e0e1e343a78a589bf3089434f4df7878a0d026fac6a90d3d37ce3608bbc982b0f141e58c14977b02b40538bbc9be304ec5184def8d7a31fa6f6c72b015a02ac3f986bb0f2537ae22785829bd30f2c3eb4de79326099c45683729bcb0d3c1cd82ff0649378e35d87b69bc31ab4339482f905e021a5eecbdd0f45377e60787a29bbb1a9c3394ddb810e20c44b3884b01f536ce6d987aa9bb31afc51a4d8386be360c51a4933926a24ca6ebc4b1148137563a887ea9ba72e243704dd189b22d0c1c685c68d2719cc349841a9b9f113c07a85769b9b1c1433a4dcb87b61f9a6e4ccad1255371e3658a349b8b29643a8878e9b871d5c3a88a550c6a29626e0c7f50f1d36fe1d08a3c9b7b02a4053810b06ca04e26ddc6350d0536e6185838e9b6f0f143f34d89889e36226dac0cf1b5936ce05480a706960d74518810b0b2204e26d8c10b176536be2278b249b5b10742b14dab9b1e1e7a6d4c1fb1739369e0fd865e8deb1bd41cb4c15982a28f26d2c0ad01561fcc6d1c6af0f213686382865a9b3f164c3dd4d9d81ba0c9a6cdc6c9146936664d1894b9306252a6cbc1fb06462f8c5cf4d958c921bea6c9c10b0271364603389b703be082a6c7c01b003a194a6c6c917132625c26c5c0ad014e02344fa8069136e120422584b29af70f6c1cb4b8393ea26dc3258b829a5f19043cf4c518152029c1a5835d027228c24c0cc51130133760fd832a933b32b44be493d8832136a485c0ad01561d4438e878e902b296431784871216203432e893b102a25bc4a3893d0caa02b405580a700d226dc3f88d250f22295439d8683089e1164520859909662914225853b082634bc3cf493d94ca296448584870c5e195405680ab0be6203432e893b102a267449e87910e76345249ec0ad015601a403387f30faa1ce439d878c9217121c52c862f12162994363893d148219746538d7a92171eb42438a590c5e242c53087070cba24ec40a89470d8e3374520490b8f5a121c52c862f12161974699c7050f8d242e49d88150d8e1abc5208a55121614ec2a18a451a6629326c4c73b0d05360639d87d49a6b113c25948a186c62282699c59d146229043fc865514b20224034806700ca26dc3f88d330e7215943e584470822104c00e85c50f3e0e0c0af4d338c5e02b405587930f1e1b24357873b146a295402384590d06251c40a88e31a82123a641c3c50fb124f652c80ad015602340458705101a1eb4357876f0f1d242e22c87f114b218bc48a89470ade1a0c2f3873b0fc9228605580a719d5207e1b18344901b1c1c40f8a608ff3121c52c862f019e203451888a1148a1fe42cb859f1492290429d84291905207e3f98d348ff3297452c8487101a28c44508a450c5e1fe452485951482202e6698b9e8ff3297452c8487101a28c445085690b42120c52c8487101a28c445080cf1a662984522853b0c5e27c44d9809d0f4625f44bf8815101624544ce890b127a156432e8d390bb6108c382870b00c6207c5a787f914ca236c2f987d50ade) (ReplayFast.packedGroup 6 0x21a412c831010d018e41480629047208c0314807904a018a006c80700192016402800c9007200c00647ff8ffe00325c8c651172138fe3168e3e8d27192c3494ce38032338a72ec0451cb936ae0658daa8fef00a43fb4c538c5a314a392c6430e4938b62cc8e2c9a530d3c694468d8c6a1a323dfc3670f7d39160228e449cdb0c347364e9586ce3a52673c64d19cd2e4e0228b92971f19245c742f381460bca071c02701c5039601380e483ff00a40ff42018052080207fc03901fd03ee01c80fa81fb00e407e421b8076086a10ec03b0439087e01d821e88c300f42304465807a1192231c03d08c510be015842e885b00ac216404b804a012a024c025009114ce0528532809b009402640e1804e03826cfc6c11b3d3a761568e9c89f702b427d4dbd8b2e36f2645c6a71915325e0228c9692171fbc48548a18d6e2282240c045090111e6022847888fb011423e447f808a11fa23dc04508f51126019844880ab00fc02a4539815a14e2077c02f01dd03c601780f085f702ac17d41c38152070a028c03f00a1071605481c480a700fc0294b97852a2e5a5c3c045170d04560208114888b00cc22240f3805e03ca108c0310421070605481c0846b010c11a444b8066112a223c033088d1136019844c841f00c4107420d80620832105c03104153a7e0178e9e9c8713d472143c180660f0276ac6c30f751fde31686370c72003410087f7131621aa769c30b1cdd3b460df834f07e93b3e03983c2976b135c2de4971932625c45da4ecd8a52146c3c8451d8f1614743c94ecb98b218a24acc96d12b13b2676287a69d8f33dc69f4eb5979e34524aac3231147260c451482d93262552410c5df0e86021c416898d10423ad4387870d00c51c9639286fb09ea19ca762c99112fd3b0e0d383909d831c7c39080749d7f0a041c7482b9056021a75ec2b1051939e622c8e789b7711646dd4ebb8bce3ae629686289d6f0a9419144318922124c1ff84309d6b1f141db83b50bba018a759c5f90fb13ac606c83b706493abe0b98324904f018c49488269d5b17f42a1856e9d173a2c2c14eab8c5a2b6245cc8b9010d1fee3fd800c9d53113c3ea85e70b15327e64f838e9d4f018c216882311af25ec46b4ea587323a8e067832491ab263446a47bf8d9a167c3df4ea1889e15da74fc0c302f203c274ec1dd041d3a6e296844f096d078e0f181e1071d3a663ce86430c8e0a341c74e97889e1a7274ac04f0b3e04e24c8c99313221f12749c2df072d1ef636685930f793a4639e87d4967b2cf40434e8f8bda381a746c289071d3a2e2f387d49d131b343dd4e878426098a742c1ed04b93a0e30587ea9d03113c7404e799cf21a0a740c52d096139fe13383969cfb1b0c3db4e7b8a862b5a73cc7950ae939de4d187d49ceb10fc3394e73872e0e3c0bd8b56991b1cbc64648db9316236a738c65d0cc618c42164e6f84560d02736c231069139ae3e58e698b8216f415e817b16fe01d2733c4591ccb1e8c4ce85769acf19346b34e5d88f21464293878c9c8b0f645c34d1985c60a32672c5f10c52140c2b74cdf80e201cc1de4ca7835a0f92629c7a517b61a225aac0330ced13ee27d8538928325045008b5497e70bf43cf4b559cba329c3f88bf307c22d52601c9710f352d566538e5d16a92d7e1028674928339743f88ca70ad2250430587e90fca337c3af8b5587c6026a4a0cc030fe22d545af894114322dee39587c69283397465387f117e639746538b7b1281300e72e8ca70fe21d5c5fa8c050d5e1f9c30a857b0d462e6e0218c5296ab397465387f10e3a1d445aa87e71c8a0df45bd86ff003233925afce5d0fe230646538e531a32163c3da87cb12821b241cc8e631736300c5af4d198fe234cc72e87f11832329c4a08d191cc71d7c730c3dd0fcd34665cd8d1916bd397e3648e4e9cbb184c5ba4d199ca6282450a8d19141939663af8e4d87c21f9a4a0c7f1183225043e54e39805e00cc2b14c198b2630f2601c041008a282460189fc963f1aec33d49418fe2329c722875d0ebe2e6c5a782bd0e561cc43b887b70f6a0d2c2cb89410c161fa42e081a502f62c7a5cdc2fd05fe39324a0c7a10f8238e43a887570732250457f8af314ea2c0406e8635173630641924e51856a0ef2722c399194e1fc43f287e70c26185472887b70f6a163c2cb859306c60d2c1f08e4501360bfc50489fd141a27e402381bf01ba049472acc55064939463f88ca70fce1f94309861507321abc35d86c70d920f84722809b05fe01040228a1d141228644fe862d18070d346cb8c03141934b62c785609a3310a47288b9a994f1fc403280670f960ef43f887cb07322d3c3828ded14a2242c52c862f147234643b887b70f6a0d2c2c785970b2634b42438a451462290433080dd194e251445483249a331fc46e54ca785fe1e5c17e873b0eae1d743af8e4d1a6237b468c8a550e0a29441098429194e1a12726ce4516be01040218e3296bf026c5bd8b5e9c8b28147264b5f8c2a1fa24a0c7ef169e1dc43db834b0e0a1d5c3a88e5307322d7c2148d970cb625044b688a5064a03741b18a6696bf2d3c3af89cb1412310c0bd8b5f1c7717245634e399c721d7c3ae87571c8a39545a787711c7a39643da858f15d21d5c3ae875f1c72391471d8e55169e38f472c87710f6a163c4e98c4307762acc17f87b70696))) (q (q (ReplayFast.packedGroup 6 0x18cc31882ff078a3ca44f68a2b13ae0d341cd889f189222ac460837506e60fcc0a182ef05e21ffc44482749eeb16746384f3b8a863cec5568a81138227fc51b8aab1ee20f2c63489a3134e26a448c889d1266204c2b982fd01ea0d0c1a589fd01f206fc3148ce507ea0fe41ce82ef105613a40ba8d089ee71abc5524f718c5e3dbe7aa8aa69edb050c5a04f3b8a860bfc79d8a971ed623447a04f6b93f626f417f854f0c6218cc1e5839b18d2268c4d089a9114622b440983751da204fc0a18a67168a167441d87b901c60d2c1924f698ff63d5e42380fa9e770bfc2a18f571e753d9e41f88229eaf3d5c7b2cf2916353d8e35787b69ec325a43a54f5f8b323d7635a87b49eb7029405086289eaf18bc7948b151eab1c743e34f378d5e1a72718cf371c623cba790cae70bd22bca526ca4d0032005400b89049c6338c47a28f21150e2b5c56a8a9d15be150c17f83550f4e25fc4688f570fc93c867908aed151227445238a0f15ca2a7c1aa81fb0a7a3d52790cf210a7617247acc9d51426292c5458af903f60d547aac7a71e6a25fa718ce311e8b3d1456c4e319eaa2a1c56b8ad5153a2b842a182ff1c623cec7abc62d0c5e2b6c3b08adc9eab3d3c29d85c915162a8457d82ff1c623cec316862f15ea1d8457b4f538b3e31c27a8c2ff11a13d3e2e48ae49e9b2a2c7948aa09e6f3cdc7974f4b9e4a05127a4c7ff10b90aa638582a89e8f0d943db4f379e463c4c79b8ae315b23ca45434f379e6e3d162e48af29e87233c4d38f149e6f172479b4f4193423c5279fc8d113413cf669986629e771e6c45489d69e7300f42848463001a238279bcf1315fa3ca45454f3585fe312446883271c6a18c431980df01ae0e8c5a28f338bae3422798caa10bd22a7a797cab10b922ad2796cae31e57172457e4f298796275c793cc0b0fb13c9642d8b2e9e472a74790c5c915413c7e2a185729e3b31342eb88749e370d6c78cc35115013c5e4be8bdf1e2b0f2c3ec49d78736275a789cf130bda17cc5724f1395e217a457e4f1184f61bfa787c563081e161a786c5cd15f13c2e309861500313c2628d8525096d3c1e77684170b0d39ce1448e729e0b129c255878c9e07303c69f4f0186be011c1264eff8b9a2bf277ec08d0112187277dcc8d00ea110c33c4ef985c60b9c0f5422f845e1a9277bc2891d821bf277acec10df53bce04c85211de31c0c4c6828a9ddf1ac434e4eed808a01042c34eeb8a4a12026a9c6351aa53ba65488a79037e0d641fa4ee39dc63b9e58a8707160d3b960d3815e9dc72c5476b8b069dc31fe45284edf9ca63b76383865a9db72c5458383a11a7d3b664b389211daf18bc32d4b5580622d5230dc0950c3d185e30d80970c2d3a76049808f0c3d338e3ba877f0df5300e327879e945b06ac08a4a29886612c2512c64b0d39015605380549443057c2e24a1d8b9a2bca50cc1110685285615586fc942317344824a0d80e2057a504c04500861a92502c79f0ac2157417e80c5019e10ec192830d1271280633c898383ba260a4fec36514d127e60fd8ba293eb0d9453a49f38b3227ae35a87ba93af0bfc1a689b783f60c8a4d8c30d061e257a4d6c6430876267e26c841a93271b043dd498d8df60ac4381498b837e0d641fd4983855a082a4bdc1f9173925e63258ce28043274c0104975939e25d24b9c9eb12e525be4f3896e92db27bc4b6496793c6259a4afc9cb12bd24e64e18938926b26ec49a492993be24a2490c9db124124764df891c920f271c483490593ae241204dc9b70135240e4db8902920326d4480403f805a00fa01ac9af006922f601188bc92ef00c474e4055805a0152028c02d00a1014e01680528097027c0254049813e0122026c09f0099012e01b804a809300dc024404d806e013204dc9b10135006600c809a802f005c04d4015802a026a010ca11004125d6506802092e728a4010496f944a00824b6ca2d0041259e510802092bf282401049399402008249ac9f9004124a650e802092432864010491d93fa0082483ca050041241650a8020920727d4010490193e60082048c0910041023e0478020808b011401040438086008201fc03f004100d601a8020917b26b4010409381260082020c0410041018e45e8062801b22f4006481d917a2072043c929010d2016494880491eb24a447a48439252210a412c9671049201e4b388069007259c401489792ce225a432c97b10c91ffe4bd87fe90db25ec436484992f6212241fc97b107d206e4bd881a90d326344344839931a20e247cc98d12bd23c64c688f0910f2634443483d931a20f2433c98b10cd22d64c588b4910b262c4424871931621c2422c98b108922764c1889c91a3264c601440d93261032465c993124122b64c988ac9137267c44d4861933e2182419c99f106520de46588368333232c0cc40bf919602fa459c8cb1165215e465885690c724d44314829926a20a2467c93512390aa64b682a883b325b40ec479b92f21e6a466c9770f3522764b9879a913725bc3cd488f92ea1e6a31fc9390c7d1536483854c90d3240c2a6486792021532432c9050a99145647c8514881b233c206486391a21032430c8cd08190c2644e83089073226c18442a9911e0aa20ecc86703b120de43481d8906721940ec419990c60662418c861033102fe41c80be905320dc05f40879066) (ReplayFast.packedGroup 6 0x2a2c5508afb15f20d547cd8af71f822ccc2c68af50e7a18d43d28985129a37ac3414fc19f362bdc1aa8ac70f4e25fc4c289871892253461f8fd11f822bd27e8cc4905fe292c50989d50e7a18d46a9868311a2085c10a844f08a620bc3ff80bb016a160c1938591047a048453941d99f463e9c58c8b1b15fa2ab47cd85eb0bde2c5454b835514c628ac4f687a712fe261462481d91f822c3a7e7c63b1f9b152446841d9929a0bfc31a88d10a9615247e586850e8220bc3ff827103de07627e5c217042a2cc27d1cfa316f62c6a7e4c52d0f1d3f1e0db8fc59056234a7e0c6a71f813f0e2c8855c9f831904395867503da34427dfc73d1f7b38243d24fa39f4e3e8c5558a951e2e2c5a7d8cbcf1e293e8e7d88fa29f77268c7d9cc371f713ec67d88f15134626a4451894b186e204c7d98fb99e361e9a7d9c39b07962a4c7cd834d16220fcc71a82391aa53ec67d983cb0fb2268c4518c371f62190466b839b15260d343958e3503da19d27dbcb33177e317c29481ab0c393ed633b86730576082a674cce90a713ece1e587d9134630dc3538fb196163de45474faf82160d0a7d6c3a31f5707dc1914fa991b6234a7d3c3711f4b163c7ca4d2b8a9615240a08b308c7b23bc684437186e218f46958ee995c2172457d4d2b9e5a3ba47898d2b15da2a2478b8a9e9a573ba47898d2b1f472a047bfcaa91e9f3c547a1c9a3186e3d061ad87a69a573c4c7748f431f363d0417f8ad715162be457b853b06aa3e343d38af512fa19046568bdf0ade1f542278d2a9e833c544d18c371e821e9c1aa85c9150d32e665c897c9e873d0c5548aa11efe3e6c5534f4385fe3d0c56b8af90a761e8c4bf897d11a232b45ef856f0faa19fc3538af49e873c544d18c370f463d062e48ade9dd33cb47748f4f15a93ba635d8f231f363c4c77482ff15ae2bdc29d8f8d15ea1edc1a5836514e6037478a89a3121a228c2ac8327083a07b466d4ee985fe3e6c78985431e823e347a18acd0f6a167c1e5839b18d23e2c7744f438a860bfc22c856f1b1a246c467862b11d2269c39587d50ce61cec20e87890a5a122a7a0cf131e8632d43db834b0a860bfc3d0856f0ae600f42278c2b1e821cec3ea89a31352228c44e881308160f2c1cd83f51c6a0c9476881b9039e02c47b44fa19006212a7cfc7b706ca168a65ac5c915b518f61b88cb50c7a2aac5778b1b0d761ed42ce83cb073629f47cecc691da23e2e40989a88c7b3c4c7c58a9715e22bf4556854305fe1aec1a6839b14c628ac4f687b50b3a166453f8ad3037e011c7cd8b151f3a2144451889d0246336471a863b0c7a03dc06c81f7168a172c6844f9d837e0e6c461892f1da2262c31483c707920bc42e785cb0a5e21d27cdc7230f8d3e2e7898f8b15022a8454f8543079631a44d189a91232204c2b785731f3628dc4ff89c10f6a1edc2ce8599069629a454d81bf01f211541fc83f50b9e172c14f82ef10e93e6e35486c1154a116454d4f998c6a383a7cbc6bb0ce93e2e7898f8b1e2a26a440983cb07363b44538859d1f2b1aec3da4f8b85fe153c7c58a8b07960d341cd8c691f27268c4d089a9114622b44098f91864a0dd476883f502ca02cc0c28f8f828e038c41f885c9f170bfc2a18f8b137a27ec1e5839b18d2268c4d089a91232227445688130ade15cc1b983751da2102c0eb814102863da27c6c6350e7a23444d087d49f17150c17f854f07960d341cd8c69134626844d488a31232227445688131c6a0c942b7857306ea3b4401481ef016200f42058f5f827e3d7a7c4c1db1ace1a7c7c3c52708f13d0632086a90d3932d61b88f13196a2aac58b8a951e2e2c6a65acf41155a2aa465a8a9e9eff3a3c39e86a715493d0632a8f1305fe3d0458c89ed14562a5c5788afd06aa150c3d3897f12fa31244688cad0c5615bc2b9840b0736344419281ed03de02c44028f831efe2c5431f872308b219e47c2c44115a53e0e39586749f0306342dc4f7f8c6a1a9c5874f419e263d045768f1715113d067898f4115263c547a6c9a3186e335a7a0cf131e9a3c544d18c371e823de457c4f41934630dc7bc89a910263d044568c4905fe153c4f28a2307960d341cd8ed1064a0dd41b98e3507e604fc0a181cb03ee0bbc071883b1ee322145a2863b04e93d9621d841a9e9b0bfc7a68a931516150c666c8d119993d3617f8f4111a2150c78b8af89e7719043394e318a3214e21b8cf130c2e0dac718837115462c1c79d8b031e2a26a440983cb07363b4453a859d13ea1ee279dca8d1e2f3c5c7bc43718c2e0dac7188f131e763d9478983711e993dae32e8b2f0e122d221b8cf131ed62ab44e089ff146e2aa455085431ee21e8c747897f12fa232c4688cad17be0c14183856f0ae61f64288819307a20dc441785b9080e1ffa7bec3d307a221d27bdc79d06853de61aa87a69ed73c4c7b58b191eef2a5c7b7c9d716de335a7b5cf29152632d678d87a7079632d44be4f3b9e263cec7a6caf115123ca454f4f3b9e763d3457e4f5f81c6200c4204f3b9e763d7c7b2caab1eca2a527afc3c50a863dac5568a8118d23dc44d189a5123222742b78305060e27044ff8f5f0ffe28dc2e785cb10460aa47b74f5f88ba11445528f5f15350aa60fc839d05e209ac1544f6b878a150c17f8f6b1136234444f89a10fb2275c54b4f6b9eee3dac54b4f778c5e)) (q (ReplayFast.packedGroup 6 0x14fc31d889ca0230d3c533431f946a26fc7fa831ea01b03747688c4f06493cd6328827f0df90c7e4fd89bd14660bfc18f83cb07361f644d189a113522464456881306ea0dcc76882cf14ce225c1a590150f72165c544853b113a15bc2b981d70a22102c79a48979352204c4d088ad1346228c1cd83cb13f628cc2d58e352016403444b431f863e0f4c3ea89a1115a268c48c9011202b0d2c17f839b069e0dd4533818d0f72165c54490138a7615ca808c31f07a61f54807c9a91026402e1cd81b907e90c7e3ea89a1115a0bfc18f83a30f8e402c135871d152140361d182ff052e402e1e58372912f268c45190091352204c4d088ad05fe0f2c1cd8e6b07e60dd419280850166051c42f889705e50c7e2ed831e9eaf14ec44e431f8faa16ac18f89a1115a268c45189bd14660bfc1e5839b06ea0ca405981471e4b217c2eb8806863f3c941a587d5134222b44d18919137a28cc17f831f07960d3c1ba8a670f72165c544853b0ae63fc405b8f569e4b1f544d188a320123c946178e34a0130bfc1d28f9381be0c92792c9a1115a268c451893f13f626f451982ff0b560f2c1cd8e6b064a0dd41b9808501ae072c0a3885d10be21b44458807040234e413a4e6b9352204c4d088ad1346228c17f83cb07360dd41b9832507e602cc0a382c31e49392e0ec8e4b1cd63e4c58d50078032005402150058dc2139c3734f93952a2c5c2d58f92a007216c443827506f2400605981469fe7190438d8ff29fff011c2494ff98c823fce35386749f270d5452f8a2707963e443eb87d90a2617e47fc4e6b86d639ac4f78a65152e2b8c58c83550f961f1c7348399057a3ff458387231fe60ef2735ce6b1f262b7a7f3c1fb0c5a36a43a48fe69ed718bc3a28f6a9f272a1c1aa8a0b14863e4c2fc85f71ff31e9c7fbc97f13123124456881302cb0bfc1e5839b02c939ae7fb834d1fee1f2c3e382bd073238dc1b58ff91e2a179c73585c10b7a01a40468a5d163a3ff42b28a510e46390a7fec1fb174e38d27fdc1fb0cc53fe62d58f909fef2a4c7dd8e37146a39a42f38f149c9707642d58e4b15c22a5458d8ff70be62bbc2c78fd91ff21aec5824ff98f720f2c4eb839b18922304768836514f93fde54a834d1e2a3e464d48813134222b44d188a305fe0f2c1cd8f90924f018c49385e49c970dac7258a6506e22b8a725ce4b148a273c5438f931feb179c7344c2d859e30b20b2c32506ea0fcc76883f50166059417780e3107e20ba734c7cb1cd21f1a7c9c2ff0b560f2c1cd834d1f261f627c7c0b31f1d392e1b58e4b06e31f2c3e382bd1c6e39ac1b887230e6a01d47f9c17b02fe17142b28fed8a42390a725c7cb0f8e0af41b5806507792dfe217837486e31f2c3e382bd1c6e39ac1b8817f00ea2dfc2e280c31dc90dc615e8e370ac215942cc84fd088e01d42088e4a83b307641b88f229e5b23ec2994f178e8a1f5a4fac74f0d3910be45989a886e3076479681d906e23f74217835513ea17b42fc85f715ae27545098a4b15f63c5c57987a712fe25f46248bdf1fda2cbc7d68ff18bb6175c5a44fad86aa3d6617f8fac9e2f0d543d3897f189231143d082ff03f63d645f2c3270aab1e542aa865e93eb3c5c7ee442f9dd227d478a85ed0bf217dc56b89d51426292c57c8be515e63fb4597882f105623544248f9514e63fc406e835305fe188c2ed85d71a120e8c0fb832b113e229c44d8911187e156466c8405085d3fc62fb85f90bda179c3ca853f0a823fc27cac5971f293fc650989d50ff607bc17f856906a603741938ff1114e164c61f8ac7008e03fc0904fed87a21f5c3a28fec9fe3292c50989d50f6a16142c186c10d5203d42278ac715ea011c7e586890242215c4a84d3b83de07dc69d4fef91d2214a79acb2f016e1fea5f2cbe50bda188c7f781fb1496284c4ea82ff06a6037479a8327109e227c66c889b158e18b42c98f5d15e92f962f682ff17c93fbe7bb8a7297cb1e540fd85530aa23fbc53985970f720d2c5f24fef83f60d4c5f249f593ea2b7c7f5c5c915f127d64d189f50bda2b5c7f58af30d7621443da85970b2629cc56380dd0c4633627f5c9a31146275a4fac9f515ae3ca45798feb1fdb3e6c57b4feb9496284c4ea89a31146243417f8f950b2e29cc1a980dd064e0c940f681ef03ee0e942eb8d091fd23e342ac8af5083a1aa466d4fe98a7e15045a249f59e5226a440983cb07363b444fa85970b9229ba4fac7b50f721aec4fa4fdd950e17245454f7f8bda3c527bbc59718e107661b88f7703b22a045558aa10bda0f2c3ec89a910263dfc2c787b91fba163c3dc834b18613f862a587fe9fbb06fc4fe41d99eee07641b88fdd1fc20d547b78af31f6317b47d84fe78cbe2cbc2778b489fcb1c5c03189629fc33f845798b030bda163c78a87b91352204c7f1c3cb07363b444fa4fe19e5217b457c858f0f720f2c4eb839b18922304768836514e53f7e2c78c049fbb3ddc1b88a8b0bda0f2c1cd87d9134626a461b88131da2299c2c88fdd1f722a4a7eecc7114cd3f6e13a888b10813f662c787b49faf294c50d88749eef07647bb83709fab011c7e9c1bf02453dde55682ff16362a5c5838f771632163c1cd8c05161e163c3dc834b1fa334cc7244fc18cbe3e9e20e855c9eef3ddc5834fa38b2237ae085858483b33e8c2f38fa706e207642f685f90bee) (ReplayFast.packedGroup 6 0x30b2843c5f70bf20bfc1d387c50bba2f1c5a48827165e258484387d71346268445188ad20aa0dd2843c2ff074e1d1416783730e2a22bc45189f8978f0bfc5e350859486273417f83a7210a17cc63489a3114624647ac83250bbe41dc2ee8f679ece038a842c5ab20d2179c841cf910fb1420652189cd0b562b7c1aa87a720ff0bfc1d3897f12fa31244568bdf0bbe0dd43ec85dd0bf2415283ec5770ade02ec07d507b8bce17cc7d18a88a0f32cb43e250778162151c2b95075800e038a839c73d161541c62978628a0df179c2f98fa315d941b62c7859d14e141ae36c8274a0d329bc81c8ad4a0cf110433d5065821604da831c2ff074e296c5218ffd149e027c05287a712fe261462488e9064a033c2b2841d088241862498a3ea0bf11042ae505d9c6a3d6482dc1ef168141662a380b70ae5415e21d855ca0ab0bfc7ac8325100e02cc80ec85f028d405e5d38fac9feb17640ec4bc79eb20a6c5e3889e9ee7037c1944caf929a223a618c62d1b2d309e3028c2686e314442b7431f8c0a32bc64a41d986d6076418f8aad1502270c51c8aab18622a741b88e691552179c7a74c3195562a0480e8aa907962dec5518c3106960d645348f471eee1ee454f859f0be614ec6348a9b134624642b784591ee530c67fa87d91352204c80b8a9f1eee29a40df8c30a02f14ec7fa87d9134624fc80b81f103f21f1c49f8a3713fe28e44e089c30e0a1c746218aa702c618bc69c865b113a34242119053860e2d1280bc7c70e0a1c7480b50518c5e2a9a7faca3913863fd280ecaab146e27fc4e08a81079640743d1897f130a25f44c48c1d11d22f7c40987d70fb231a428985e70bf22a7c78d896903f235c417783f90c4a40b4827c1bf14d140b6824810b1536162c214844f091525a651b89ff1382403c0438969205a413c53481bf07ea0e746b8504fa0922a6a826c429091d412e3588c5ea09316546f5501d94723c6c3d3897d17be1f642f3901ca08f18cc31887faa02f35d45534e4b8be6404a18fc2ff03b2392c18f8a951636405c53e835307963e82822c53f0a821fea821c8a7187e229447480dd008e10a4820ccd9207f189c249503d8c8619d281dc1e10515405e54a834d202d40d63ff818d10ba051a80bca950b5640d458b83cb2076275c5828f9515de17cc63489a3134226a445688132016405a81dc89f17be31a43ec8aef0bce40e62cb8deaa06b297c51387a712fe31241e58405880a344218fce4b063e0762792c0df01ae34244118b4510360854025824888b7258c38b431f863e2a5c1a682ff08b63c9453f8fa18736403269dc53b15e1116e54b845b1632298c51589ed05fe34ec578853b1e4a29fc06e839b078e0f240df8325113e229c6248cad12662304672898b0bb6175c4158f3d85e23422792ca9708b62c641b287b90f6e167c5698f2503f61aec5834f25873638d44528b630d762c1c2148f3c9a770bfc1cd8f7714fe03740df8325114e30fc66c8c1915a5116e53189ed05fe16ac1aa87a712fe262462488ad102640247ac839b064a035c792845b2016051c1ba445b86aa1e9c4bf8c4905fe298c51589ed07360c9406e80d71a2207bc7ac897d195a0f1c1e48d3b1ae22bc42f8853b0ae615bc07d845b1f4134ee1aa87a712fe312417f8a63145627b41cd832501ba29fc06b8d1103de3d648048985129a23a41e283c7079235c481a8ad30bae14bc69d8d0911a22d142ab840b091540d60858bf10b2a2c3c2c3844f08ce225c3cf83490c5638aa44bc30d061e25b218fc31f112e40d478d8a92a06f042c5f85035869a225a819d0310462162c304900697e316545f85031846211dc803502d988a40b45cf502f813e028c126502d8c5e18b43a5502b86ea407e09e85c0a01f0b2416982468c7f0b3c43a44058f4e25f45ef87d90bee17e43eb897f189240244568be703ee07bc0fd802905fe175c7f88d3b104e2cbc46887450e920b3c31f840506e60c842ac4d719fe22cba44bc31f112e407c2f985e705fe0f2c1cd900d0f8e1c148078ffd13ae392453d8aed113e2c2c08588ab0b160dd423a8477027a1c743988d70a01f0dac807501b986e22ba807d01b201d407e2d58f151a1f268c4518f5920120bfc5e089a9102626844568c3707960e6c80583f306ea0dcc71a832505de072c06b87a3028e288c42e885f0ffe222c80a8274912f0bfc2d58a3313f62a4c1e5839b112e1e9c3eb87d912fe17e42fb8c49115a4024192837506e6035c616431f863e0d346874e6b946236f45244d0f863e407c735902b0fa6343c46187cb0732188c1fa502b863e39ac68789a31e2940a62148662a04b164c7ae4e6b9cd607ec1b58f150bce406c80ed00f0f8d406e0328067077a1f2a807d01b1cd12e960a38ba504e939ae73583d3201d39ae2d5901d0bee39aa80fd01f204a37a2813c62f15d540964d18d0f9146343a80fd01f1bd1408e2cb89baa043084c6a9501f863e407c2fb85f91cd70f2c4d188a3201207ec2d587c71352204c1cd83f5014239ac3958a16a03f1f544d48813203e0f4c8054f718bae154c6848f711139407e2d5831f0faa40764d189a1115a26a44099016a0371cac4ed50198b2612e280bc8a320120bfc5e083cb07363ca476883f31c6a0c941ba837305de0bc40f780d7028e217442f888b04ea40543ff89f7142e378e1b28de2a02b)))) (q (q (q (ReplayFast.packedGroup 6 0x1f1414d8372823b204c54e8a3713fe27047ba8a69212e1edc3dc858f0b322a7c54d8047211e42745a48823107e427c8508b2f01f206dc0cc811d20b20392850c6bb0d5e2a8c55284590e9231e284fc3d307a22cba84ec3a90f8a1c4c35d8aa2a13700140ec8aad0bb22a745028f151fdf179c2f986230c422a7c2c78b991fb234b42c187b90aba03d4067844f0696049c20e849914d22a6c08f8fef09154266389897aa12f0d2c842c3cb1ad528160028a05134630dc3d18aa8940b001455481d9155a176454e9085140a3c52849c0eb03012816540835f0f4e261460e897f115a312460685ab146e27fc4e085e70bf217dc2f98a9f0bba177c50287d71e022cbc42d8b4907521f1414d909186e60ddc18381469e030d7c8484a0586be28dc4ff89c107a22cbc5a483a90f8a1c4c38782a1054a2a8c5538f010c862a6c2c68a04a1230b243a482d3154a092c59980471535421e2cd905ea10b29a42ec8a9d1e2a179c2f9907f9f462a7a83dc4f30a7135ae1d08d6a9f2b28e400a8019002e24e2002c1d9000a3bfc00281d920f60d3400281d91f2a41ee2e68a8a9f2b00140ec83cb0bbe17344ea8a13149641fc3d38af91f2a227c4548bdf1336421c3ec4f958b9a292c50989d50bbe3fd42a789f915e63e54539908b0fb2268460680029f2b173483d898f17be31a47ca8ae4a0f717342a78002a0032d248484ff58b9a3d762ec8ad6800b3fd40028a9715c63d741aa835321262c627aecff5000a2b8c54b8a6313da16ac17f81d9074e41ec2ef908116324214452889f114e22a45b188e9115630fc4cd837506e61f1414d85dd100e217c84a8f7514fe3d742cc8ad3008e048c09081b7200142560c680b7028d4216571908116320e9c842899b10263b4457190939eea29fa842c3a705fe0c9406785df14c628ac4f687c50bba34b42b0856515e216742cc841d14fe2b4c068804720ba151422890851eb2209c4468e3503de0bfc1ba837320aa02040c8906b1b1942065d383a705fe0c940678f5915c63ff458385df14c627b42ee8cf50aca208c4578441107e0dd43d38ad320aa02cc4c3818d030a038c61f8047024541ee7fa800515c62a5c2d581d9074e33dc58c907b132a263c45188ab13f22c1c7ba85dd0bbe0bfc451832514fe034454b8e3503de3d645318a2b13da4204413905d06f2223416682750c7622742a28fa515e141ee5718a9719ee2c642d583a70bbe1f142ee870520f622944538b6311d230fc84982930e1e1c4c58a8b070c861aec33a820b03be1e7a849cae314c628ac4f68b491eea29fc7ae8cd50b322b4c023908d078e4246597908f8a5e1154248508d83260624091448d8a5e11542465041832e17c45974f5d8ac215747ae80cf083a2b4c02390409ebb157420e905f1eba2c1c6d38b0ea0f7298c51589ed05fe38d47ac832503de209c067888d1a5a15842b28af10b3a166420e8a7f15a60344023905d0a8a114483d908106f2421645788e712321234310856ea103063c82a507b859a09d483586db10c6233267bccf7074e177c3e285dd174e0e9c5718ffd160e0bfc67a88af14c628ac4f68e351eb20c940f78823104e033c41f888d0aca107422087a715a625fc4c288e920f6038c82e8047091e102c20488d0a0f702cc05a837911a20b34835506f914622ba808cc550249315e40389248c7f2e9c19240059fea16ac0ec83cb000a2a1c31f834b18ae1f644d18c370f462a4c80890638b3a1ee272ac0171239315e1a585f31512315c6038a9298af0d5c5e3d07b14cd18fe4de8a3305fe0e9c2ef863f0fb2268c4d088a3181a22b471a832506ea0dcc14b81cb016617744118827100e21b4446885f0402051c69f808104e918fe2ef89fb14660bfc1d385f90bee18fc4ca898f114622ac5ef832506ea0dcc3eb80b3185918fe2f98a890bee17e42f385df13f626f451982ff074e1f142ee86210c7e1e9c549858f1a5a3f642ae8583019e10742278499064a2a1445288e9091518fe17f897f12fa31244568bdf1c6a0dcc3eb82a50c7d00161a68004911702cc0714865802e25ba36ed06f14f5001684085ab05fe0e9c2ef9063000626544c788a311562f7c5e08e351eb20c944fc837506e631a43eb87d903de02cc16785f9028e217442f883f1116038c13a873d0dba227443280052116291c5278a530d523f62001c5df05fe0e9c3e285dd178e000c3ec89a31342269c42888a3115a24cc5e0832506ea02cc7ad8b49210a208a001c6230be6179c17f83a718ae000c04f8a471f4634b45cc8a2f019e03d472a81228007188c2f985f90bce0e9c3e28bc70bba177c17f9087100e000c01c8037141e217c7d1814713ee0dd40918851115d421682a88fd107e4232831c5ab05fe0e9c8318995131e214445188ab17be2f0471a8f59064a0dd41b98c690fae1f640f780b3059e17e40a3885d10be20fc424888b01c603fc13a86dd113a2194002908b0142027c09150638b560bfc1d387c50bba2f1c83190850fb2268c4d089a710a2228c456893317820c941ba8b49100e02cc82a88fd10824236041818d030a038c3148123008e14ca842c3a70bce17cc311908518af315c4e88fa31371421683f90870f4e288a840d081069a282c52189cd0b5642142ef9083211717dc2fc82ff074e421c4ca898f114622ac5ef832506ea0dcc3eb908981a2) (ReplayFast.packedGroup 6 0x2c6c002839b1ffa2c1c3d3897f130e26246248c3f1026249c2f390dd14fe3e8c53f85e707360bfc1aa8c49064a033c68881ef03da3eb4456872b0a9e29945318a2b13da27bc1b58f1315e216ac85285bd0b8215943e6859b097613d409e817b083a2b4c03a82af1f062c541ba9003078e035482087fb08a2151431d840c9f0729944f7864316ae1dd47c15003827a17d41b58375078e410441e900301c61b440578e43012e057a86ec39b05fe2a5c58c8355064a033c68881ef145627b41b58117037e3b444c580d106d20f141e48243024603d486e856901fe0d0c423889707fa1fea86ec5e71e2642942b284410b4d249e0018a971632249c86e50e185fe0c9486fc0cf0ac1437653f835507360bfc86e85910ac2033c1928b6f1ef143761cd835505fe29fc2a78a2b13da2bc466b897f12fa31246568d11064a07bc06790770ac2166c569817301c620ec5a2908b88a2435a493c35507363ff45838a63145627b417f8d07037e04744bf898512fa261c4c48c4911d232b461f8933102634441928c1f0c520fd44c580cf01a213a41e383c90486249c82e90d1024615244238b2f19ca03fa841c4411f093e4606785649f0b16342ae4f718b2215825e3c2c70495249e2a78a6313da249c27684e90aca3ffc7c2499383ae41aa0b2c59f1325000e7b8800302ca1764543416580063dc43e08165000a0dac1e585cd15160efc7c887d918d2179c5448bc7022e42f27c8ca8b0a9e26fc51a83a705fe268c4d08f9111463034456834b069e1f141ba837314ce1c1409e82670b3a15842ae87bb019e03b43c3832903da0afc03a84f50b89000e7b8816500060f2c2ec90830b9a0d347c887d920d331a42f39068a10717641a985cd21060d4c7c785df0b9a2734505908aa1b71b1c3dd50bb86a633ca63ecc7d06493e3e2ec8a4280073dc41d3816505fe153c85d85ed0bf20f2c86d834d0bbe000c4ca898f114622ac1928f8f06e9436e2f6854f06a6000c1a9899b102635aa85dc54f0796173485d87d8a1b31d1c22b8e1f1929435e2a2856ea1ab0e9c2ef87c50bba1c4c6844fa1869e3e8285fc137027205f40e04f6992320bfc29d856f20b2404c44e840b031a075c7b44f719ee200140b287f3152942262a188d09ee3059400290890fe62b841e5834d1f4229f485f834d07960e6c4f48a5f144e0bfc3ec89a3134226a445188ad10263d648048e35064a0dd41b983f303de02cc1778f70a1a70d9465450cf8a7615ba865c6b518bd27ae2cf89eaa1130bfc2a790892196289c4f48afb0bda0f2c1cd834d0fb2268c4d089a9114622b44098e35064a3d641b9837521820fcc0f7813f02860bbc86750d186a6307c7ac8b48a19f038c41d8885168a3f3c13a50cd8c921ebc34f832f0f3d42262a785ab0796432c85d87d918d2179c57790891f4629f2844c7d90bf230cc3eb8a5f144e16ac17f83530736430485488c31182228c4568c1f064a42241b950cb800a1fcc0b250bf8bce17cc85f50c98b32417a85fd03915dd42f6696909b0b8142be85785bc82cb00140b287c10fe93fae38d867285331fec84f416585323eec549834d02c9343e4c1870082cb059414c8fbb15be3fac14c81651f762b7c54985ab1a1d3f6e84a837490870c3c3cf41658532153c0b285ed108642f20b2c299217e210c5498b1715f2430c8648b0b069a296c511854f1352204c4d088ad1346252c45182ff1eb20f2c1cd900b02ca0dd41b983f31c6a0c94042813f028607bc11c80e31aa63f6a864ca931346228c1cd834d1e5238d458181ed218f1a9c3208f82a18b2c443178b02a18726a440990c1879642e61cd8ed090870a644d18c37217e341c2a790b9151626a440989a1115a268c45182ff1e360f2c1cd8d1106ea0dcc1f98325053a04fc0a182c305e6038c4218898a17342e414c50bf8b56153c14c8f4d217b2a4c85dc34d1f2142e64d18c371ef142de18690b58ca21e7a859c30d16ed0a6614c8f14a163011c2474c2d8e8630b2857c1a70b8942b62748628a15708cc352509b82f2030c0774ff7a1361e9a14cc2990bce17b47fb8af90b8204f41e586dd21530bfc1cd8ed106ea428e45688c09fef428c1ab87a712fe22b42f685e705fe3fdc54585c1027a0f2c84b4ff7a1460d5c3d3897f0bee17e42f682990a9e0f2c8548a1314963fda854c8ad0bce429e17f85c1027a425a852ce370aba15842e085bd019e05e4061815f082213d4192809701120e6426e87270f99428e14c85f30bce2f1c8518a2f1f46291a757c2ff1d5d428e2f985e7214627dc7d18a0ea1470d547bc85f70bf2153c7fb4c2d83f63daa202c2ff064a0dd41b980d7032230b214cc299080a3c5284dc98712663d6a202c5ed1426292c5458ad715f20f2c202429985323c527d9c7230f993abe1d28eae85330bfc2f3909b15262a1c2e0813d13f626f451985f70bf20f2c3eb82991f6622ba14cc37b06ea0a641678d70a14313c45a4509d889e124284dc6230bce0bfc2e0813d07960e6c1ba88ab117e0d341fa509787360dd2202c3551ef225fc6248404a02f07bc1934fef8e4619e260fc2ff074a307a7d0c2ff1f41281613386fc83b30d543d38b6f201104761aa9016800b0764002811d0b9a2a8208ec00503b22ab42ec8a9d1502281484d89a3134226a442888e71232252c60685dd0bbe3fbc08e41998752)) (q (ReplayFast.packedGroup 6 0x321e22c80470d12321c24851318d8e12e2897c45d08be2cc2896c3b9077601d427e87c6a25705542e25129881e1202893c391055e0e5a892c2cb03a209ca891c3af069a44860fd911ca23f18ac7d3865aa23b24fc451911b8cba44663cb8322a22f0f6c1c7511589c610b2889cb470cb54446319830111392cfe0fa8b3e9bef084c6fb49f58c9227d2887c3b50e261f12886c63306022342885c03d1692441a884c6130ed61faa883c50f032e2cba882c22b06c60982881c0d106060c92880c3af069e228c49f832b0646036406887970602197432f87110e26107c5a050ff809e12d2778c79d1de143f621e8f84a1f7005c00c80408533114422a82988c03180464a4ffd86aa3ff287cc74f0d3d43de2a287faa1eb161c2928c96a1e7110c6ee5061814a027c83050f18c021f52877c41d1f2143b606080eea1d7439c1b950e981ba341c5b78324a1cf072c14b8274a1cb073c10050e38a7615cc4ce87a69b9b07b46e650e181ba048286ac8af1346435286ec857123d43561b986d70fad4346459899aa19b050c09f80e299e70d3c6795055882a147c23c4f73929624648544be997d215625a6c0d7208d2d1e5b1888e963b00dc01d8a1703f6092239bc7350e6d27f681781fb149d1096212848a848300f401c857484770bfc1d28f7281ab2d1c684400586d6001406a8aad1502076482a823b0bce17b42fc85f70be62a8454f82410bb22a742c78d2d173215742c180c1217a0424076812702be42042df851f192d09061e58a3713fe09042c987d70b0611bc552873d0e922a9c5978a3713820dac2ef85dd0bb216f42e08b49153a13441498b1d1a5908ee1e583a115021f644d189a1135224fc4a58c0d10261f142ec85cd0e0a2a74550907f14d216742ae841d169a27f48408aa50f761aec11d8aa2a1531164852c6830f2a15ba5a6ca690b3a158407680e90aba28e44e1873b13fa4204552873d154e2ca449c86510dfa1bec13f8b4ca1031abc3dd507f86b24212120c9a1181a176454e85dd07421f142ef89a91026268c4a5893f079628dc4e090c90b322a8c2ae8d3f0e2610745538b49048241fc552823b8c5a2f4c342823904760fca83fc74f20fd09061e58a3713fe1cec83f8aa50e8e1d245e98b2f03720fd412083f6a0ff43344f9506b8bbe1774684505583b21f043fa8004a05b107c3fd5003854a1f1263fc6bd0c8631fa780c70f0f89076606a800515561fcc0ec496986b218960df83f883b303545558aad146e27fc4e08a811552076454e90030f4625fc4c2897d131230744748bdf10263c6c1e58f4f18661f5c63485e70bda17e439d8a9f15423c04534810b0c4a162c552844f0e7a2a9c38e902d154610a46298969047a123a816c6430f3e1bec186830f09b224e2312c73b0bce270c085858b089e11d482a8aa3085225a4816848f0c4a090c1fc50558c821a9c3cf869f061a0c3c0214f01879606fc6b683f9073a3c02801c0d515523c6c06a8a9b15522ab43d3897d17be400c53483cb0fb231a42f39049153d400e06a8aa91556076454e87a71312204c4be8bdf155a28dc4ff89c115020f2c0df8d6d0fb230cc1fc839d0bf23c061778d709db718e410a868483b303545548f1b01aa2aa454081d91db61e8c4c48813130e30fc4be8bdf130a30742418aad07963d3c61987d718d2179c2f685f9153e2a842de8f0114d21644800c55d1f0710447acc4f5088d3c062a78a3713fe011c0df8d6d1e020494091839f165e02c441e80e49db703545548a9b01aa2ab45408f4f0bce17b42f98aa1153e17042c685612092426a0ecc0d515523c6c06a8aa915021e9c4be8bdf03b229a455683cb1e9e31a42f3907e83b31e9c4c4881303b22ab2493d09b0ac907666b683990e561f3206ac003152e03541a68a9703b22c641d38a6313da0bfc4938b0703f627e4452889f114e22a46248b63115630fc499899b1182177c3e28edb21aa1c1442c88851f063d6453f4f838bb22b8c4f7859d0ac21574074841d17a62c3c3a786490f3e2ca437e81e714113d662ec8ae313da17745318713169228ac0df8d6b078e0f245978f5919aa16642f8907115a53d662ec8ae30e2617342b0855d019e107408f90950cbe0de4319906a924f2a5c0ec8b19074e249c45288a7115231244748c3f133623042ef87c50bb22b8c3828a6513de3d6453f859d0ac2157407480ed0876110c4b680750c8e081c7cb4f598bb22b8c8648ad30bba0e9c54b8a63145627b40238f5919aa35ac4c583c707920bc48004f598bb22b8c8648ad30ac2033c0df8cd8924f249c67bc5d915c5249e4938a9703b22c641d382ff0a9e298c51589ed19ee167466a8a7f0bd217d42f88eb10bba434482a8b2f078e42a267bc3a721c1249e54b81d916320e9c17f8325019e249c569854f1eb219545318a2b13da437c2ce8cd514fe3ac406885dd104e41744b0854508a215bc6c689170c76303438a87c4924f166463941d986aa17642e68cf721010356001800516361fcc06a411d837e038a06ac003152e2c647bc897f189203544eb8b0681ab000c58d80d500062a5c58c8f7912fe31244be800515c627b417f835507360c9406b81d914c604745158d1103de07b4395836b0f9a337c7c1892716293e0e32186790cea1dd435e8b290889249e2eb85531046226c31d87fe81ab000c54b8b1906aa) (ReplayFast.packedGroup 6 0x2cd44f1862b1252265c4c7873d12b22f7c6f486e10fae33f448351459aa2279c036803300621fc435d87b719b60d8c8df83e107c60bec04d91451d9a2e126a8c033006235448c551b78f8a45f660688c0a273084c1a44d5180260044007917d123a46dc01980311aa219e4382872b12e61e944bf8c0d166a270a6a8c9c300260044007917d123a46dc3d58989102625fc4568c490c86278c315867d136a26bc0118d5113a6470c4f79139078a0f6c1f083e3138e026c1cd8d1105fe0dd42808373233e0fcc0f788d1017a061416185451661470e4be8bdf130a25344bf864313c618ac0098011001e45f448e89b5135e008c39e87d70faa35746a983cf0ad6143c22e8fcb23830c0c4685139a27246fe0d880110fce1fa48a2875f237b06ac11a83489aa325fc0098011001e24748db8d510e761cf44f791bd0fce1fac3f7860b12e638dc7fa51bd915a30340098011001e0f141ed83e107c6271c04d839b05fe184c1b98b750dae2cd44b94d51930a25340098011001e24743d081b10d0a084c6a88341069246ee08583689aa32624409897d17be25fc62483c50fae27bc1ed89c70736354468851b786aa270a8bec011001e004c49c83510026003c00891b712720ebc4b9872b22f946de8db870522f90b1616882c4a373074c0e48322858b0b141f94fef8c863fba8dbc0130022003c8be872b1d9225ca8a9c42922a634128b4c4590a6545063f98c048ddb273c29d80130022003c3f387e90e7614a42f386ed22d2026c494876922811bb60d8806d002202540d383970f8e1bb41464fab87563eaa8dac3ab06460a7614e83f2817f035c05f51b385e60fea8d8c3ad037a467a8d7c6b30d3d46b614383969c73164471c51ab90da08028d4c50f0d0545a63b59168a34f0a1c38151a5850e0f741cb51a3875e0fca8d0c28d0729416e0fb905a9f270eb47c9519f8f4e30d41fa519d8c0a11542b7519b91220bca8ccc62d1251465e35b87baa32b1fec88351938be241c28c8c2e3072d463e699865a9ed303747b44c7d98fa1f128c6c7431055462e4ef86a719b533f61338cfca313234c40b804b01ba10b28c3c71109da3fea8c2c2df0519460e21384e9091546063d3917f933a15d28bec03300621afc33d517b824a12242995179880213128bbc58b0b1a11ea8bac6110b79402e1e4900aa2bf03d4085915ea2e70f4c759517182ea45be0b783f4a2db1cec3ed516b87020a2a8b4c76d0135459e1d38ec8a2972d240ca8b2e8b5b07f41d583228363003c00880132296003c00880131c6e273c0d889ef12720e6c2d651658796452a8adc2870df92d560098011001e2d528a8ce3712e906c60d89139801e004400987ef211325cc5aac033005e176489c41b1836242245aa916513dd2d560098011001e1e744da8033004600c48a8897f130a25f4606882d129a2f7c5aa89db0cee19e435f86a70e0a1c6c395891d1252278c4b98d530c6a1cf436f87c507621f5410b8d5d0fae0ecc272910a96ab06c48a8897f1892004c008800f16aa25bc1a582fd061624e44e38e370736275c4e789bf21d20d844dd515183620d2c8ad508983620d2c8ad80130022003c84489ef0e7625f45ef8de9229542260d8834b002600440078b5512de0bf43ab875f0eba1d44494809b13c618d43d2897f22a2004c008800f0c2a18444e990891209459619687e6a2c71d3c825515b802600440078b550f4e25ba0d8c033005e003c0098011036244e62b28974974f2e9c19141b180260044007893922b606c26bbc1fb1aed06c6008800f002624e45aa896f06a20bf40d890e9126906c6008800f002624e42d689ef16aa25bc1a8806b005e00b48b181b1004245940999137227207028b2c57d021245143f241b1802600440078b5512de01ac017802d0f4e25f44c48cad102606c409980f52026179c19d87e8836306c41fa83c5226e1fa28b1c0130022003c5aa896f005e00b409b80f520ca274c3d3833b12fa1fa465685e7202516b618589c70796004c008800f16aa25bc1a882fd136a26bc3d3897f12fa31244568bdf20120dd43eb87d9186616b42025161836204ca8afd01313a545660df83f5118630dc40751458ebe1d7404d4b5596aa270a821cfe910d607fa811c6310c662d127b4c1fb20860c9a5aac0130022003c8a289730fe6003c0088013228a25cc7b4913b139e1e748118b550f6a1edc4ed85930b2e0d2c49a80dd22b2457c1b189bea2bf272c17e8be983f610a45cf83270f2a2fa28aec0130022003c35786c91252369c48e50239ed244ec4e7800f0022004c17e90231862456e1cd914aa0473da41a5834f20461ee28acc2fd128a22a46178324a0cb00bc0169064a2af1b244df5155869e24d28a2cf69227645128a9c7950ab130c635d8c3113b5454619687e8a29f04ec09b819d0381453619c86a4a2970c2c48351498d1203e47e54f69802600440078e371ed245144b951478bce1fa28a2c5d9139d30c60098011001e1abc36486c71252247461889caa28710ac89ec42316813da64e9913d13de17cc71b89cf05fa26bc00980110046003c1858939138e0e6c1e58c691f42268c4d088ad06e63da41ba51419f32278a89fc5210b8944f6036806b0fda1f2c18583bca277163c71c5139833e1fa289bc1a1038135d60fe8d74a26b01c40378738a26715d4705ce0b0d11))) (q (q (ReplayFast.packedGroup 6 0x24cc61889350b4a06fc66d895f09ce15bc740862889cf004c007801100da276c48e80d513a63aec832896f0f46261447489e712fe3114618893519b6257c2a785a5006600b42f385f30bd227bc273844f096212d43c287770fc9419606a89d31d7614ec0098011001e2474017915506ca24e449a80dd037e47644278917125a33644af90650bb217cc4b989ef22ae1fb48a35065805e00cc016856f0c52113c29684b10f6612ca75dc00f002600448a848b991720f524f3c02f22aa004c008800f10f630744c287ab13ce0d9449c893501ba4762618c06d13b6004c008800f123a18b4017915506ca25bc49c87a31aee07ec4bf8bd3173e31246184e3985e207e412344e781aa274c29d806d13b6004c008800f123a18b43d18985129a25f46568bb912fe31144c39155136a26bc011857518a61a0c07c80f7042e3f2c597842310c623c432d84e70daa131a66dc459085242c206ac0130022003c48e802f22aa00cc016893901aa279c1b2913b126a273c0df80dd23b2213c4968cdb19b2257c2c985851d7644c206ac06d13b6004c008800f123a24e40fd862d005e45543d087a31aee0da44bf89851c7231145f38c49183a273c5e980d518634764277842320ca00c461851d980da276c0fd8c45189236a45e9832b064e0a9c1d691cea2bb011c8ae51d787360bfc72451d392fa2f7c60051cf80da276c4da802309de471621180311a1145860898348a2bf0edc06c832aa267181464a50898a86473a4e3c1fb17d21e5c5cf46ed8e7a1f5a04dc52d05da1e32035c41f0c62197a018c9af00460c0c1808b44805f00bc4e38011001e004c49c839b05fe1bb44b7806d13b638dc4e79155036201ac4af809b0062470c1a1834112fe31244eb8325137e037411391c5137500c64e38011001e004c49c839b21121bb44b7806d13b645540168031078a1e9c7fe8989137e204c132832185da0fca04dd0890026004400786ed12de38dc4e79155006600b429a84b3089e11ac23689d3125214ec3d3899d23a500be8448033005a004c008800f127200bc010806b12be0c8404d853508d612ca190c0130022003c376896f1c6e273c8aa81b123860d0c4c38c3f19b5026e1ec83d7013501ae84480130022003c376896f1c6e273c8aa806d13b600b401884290f5625fc4c48c4517ce312440980d5137e0984115826512520bb43168d05173e07d40fe914f01ba0c844dd9161226500be008800f002600c449c90890dda25bc71b89cf22aa00b429d87a712fe25f46228be7189232b401789cb01aa26fc130822b125211648e9402f9c6e273c0098011001e1bb44b791550f4e25f4656853b211206c4017844f0aea474c07a89df06860d14119846d07b2026a017c569139e00cc017802d096612d429a85a500d604cc07a810722be392c04d85e713de47563af83d70fd5474e8aa806d13b606c42ba8c53197703d465d51d1842609828e7c5fd0ae5336e0098011001e03d40858cdb1269422684489c2a38b041c04d5089a2aa004c008800f0dda25bc3d5898511d230744bf8c4917ce311403689db1c6e273c84489bf0d961acc4e58929085218b432d8b9f054a07d48a780d701ba037c27889b5135e008c5a48d09103246265a2804922bb114c247514f98922f9c4da89af004615643cc8fe909e23e4c684508980da276c4da89af00260044011800f03f603544af86b1125236a45e9842b084630c41818301168a1ffc832832b07560eb4411506580da276c211842b03f626d44d7802301ba462479282a1049930c603689db03f626d44d78023064e3eac06e8f2481ab01b44ed81fb136a26bc0118429173e3fec3ca87970c6618c427885591f263eac06a46ed8022003c0098e37139e455484489ef22ba26ec832914f0b3e274c4e591c5139e0044007801312721fb43db86ed138e0bfc1cd8c308ddb1fb41ed86eca2bb42244f78011001e004c49c8e37139e06c408b9157068617644b987ed22ba1ee43f4857d0b4545763dc8593145a1fa28abc3c507b63e844e350898022003c00989391c6e273c0d88b5512e642243dc87b722ba24d48e78343068a0f148ab895f0d9a1ad467e5157837e03748e88cd922ad474642888c3185e3b428e7c1bf01ba01b44ed91550362004c008800f01ea047c427884d188a32b472580210b26272c3cf84290c56463a8aec00f0022004c84487b70f7224e403689db1c6e273c017802d20ca167c03589d3139604cc21480f51c96245c622915ca113003c00880130fe642228e6c3cf10e9472e2fe87d8a38f1f343bf87caa38745543d5412b8a8617a42b9406b836201ac09581c1033e0d0a8a7c06b005e00b48a751558026004400791c312ea45544b78351127145561a580130022003c49c915500d600bc016859d229d41962cb9064a26701b44ed862d03620d0c1a080f50216084c4e9853b08b244ca8e1c011001e004c49c91c3069a24728e1d1c313ce1b241a591c6a3931fc43db51c78026004400787b70fe647162ec8972a20b1adc88251c386a2270a8b0c02f005a0f1419f916107ed46fe29d8574a31716f429486faa28b06240c587d89aa31fac3ba87e880db00cc0188d5113ce01b43958b1e99fb0b9411a4cdb837e037408f406da28a27bc0078011002625cc6a889e7127206c4036806b006600c458f86bb07861c1438d867719b6) (ReplayFast.packedGroup 6 0xb5407c80f7039a44ba6ebc08b01120234522853b0ade375c1e091e38b9216f452651e18cbe1e5c1935129896e44a425c51df882a1bea677c1fb19de275a7accb291eb147761a28cfd0685476e1448700a3b317cc3ea856f0a22118a8e7c287071e0ba437e5149974232b4852856f0aee1d1c3ca85450a8e4522852cba1195a42928e2c2a5063a018c68488d112c6195c0e787150c762d128e1c60d02b217028ccc58f0ab93f862a48fe09e9716e40c7816b1e9545ae3e587c70776310a8b2c53d1655456649f88a32232197a8abc6b304521a7a6a7c7111a9d4556311919ea2a31f5c619914505922cba8a7c02b0052198a8a3c9b9145e209a89fc06312c61c5289dc657223144b689f85c0926b28c400b8019002a24d287dc17f01dd236e20e87a7130e24cc61f897d195a26144a68c1d12fe31142b481bf022e153c3d089f1013a022c04489b3011a15942ae80cf0b4e047c092848301f203dc87d8a4d0a8617a42b78ce521ae13b42e7842d11a6236446d881d08c626ec02650fb883a15742b281bf0f4e261c61f80cf023e03dc2b487a1022e169c241897d195a25fc624854f13e226cc87d85e709da435c21688d3168a008c51c50d787fe435a87dc5c1022e249a007c00f2259419600790fa8e6f003c39b4e69801e39a2818c00f2061401e0079006a067003c8194efb801e3bea77bc00f1ded39ce0078e728123003c0484e9d801e3a7277ac00f1de9023e007808e8083003c0204093801e024a021c00f00853bb60078eec808b003c0224a09801e2822783c00f1e0d32360078c8c9d83003c7604c43801e310a5cac00f17292d6e0078b5a80eb003c03a4b57801e2d5a393c00f0e4d2d660078b589d4b02744d98e3781ba06fc75d81251fe2206402647298e5229825f5c8d10bbe100c2ee85d91d4d24160078045007e240c48287051c6e24847529065227616644b787a312fe31145f58565096638f43c087caa27744ec3e591470fe625ba8a3c00f22761f2c4828e37008601143ce90650d4224a44908705007e1e8c4bf8c45173a07b449c8da9123a1e0c12f50659d4a241448190650f96451c2558e3d0ac9451e83287cb227738dc4828903227513f627e8446a2771cc471e84470ac941963bf89049d4b003c48289031886003c482855d09fa38dc2238561008a00fc0bf87cb1d4a1dfc25b4ea58f02241271bc72b120935162fe87d49957166c0774beb801e1e740218045083a12ac32d86a123312fa62cd813496ab13d426d49e3855e45aa482c00f011e010402280930f8e1f345a787f3073225b44b79165120a278c30f8bb3126a2cfe1ae915893c717045be89df82f6057a482c96d22ca24142f687d9134630dc66b893893b718d444e49d38e761a924e7c2ad0515272e32486a4938f10ac2118b3e93871f34752856490c72ee422e84c710c526ee316855501aa26d44dd49bf8d6212ca06acb9d12f603524ddcfcb165e091c1508b48936b085c8078684935f03e42b9818b023d15560fc80d583e22d02036c53b0ab207ec0118423064e0cac3cb830302ea19743ff82a7104500be007804300820bf417f8e33120d008e0fa8301064d004e655855880230374019400f80da276c0098011001e4554017802313760d941b0896f127224740fd87ab12fe03544f1862f1aee1c2c8a88c4500da276c32f8e370aaa037c8e788d0922719243b2915a921f1d843f340238046270a0ddc71307621f120d8c3c51da103560d880d516ba277a018c1a30229008e00780130022008c8a8402d8d6631ba011c0dd00da276c8aa80130022003c01183ab1d763124460897f139e2474178898a8047037403689db022e00bc8aa89b500260044011800f037608dc0fd8369005a243c4898b6311520c9c195879707320eb41d78973137e01b44ed86610e0a1fcc3e4402da2aa03544ef80dd037600bc08b823706d200b40188558806710a45f589c6805b01b44ed81fb0026004400787990a760c9c01088a5005a2d8c5f489ca8063455406e806d13b606ec0fd8e37109e00bc08b823706d203544ef89b5135e004c0088023001e10ac214842312be00c419388a516c600b44e985db1a1200cc3d88b55037e25cc08f80f7168a1f1c31987050cb900ce0dd80d513be00bc08b823706d2004c00780110bb245044b9402d8d6a00cc016846f0b2612d2018c9b5004600c46a24e3780da276c4da802317ce3124193832b0f320eb42ac89bf885647120ddd155137e273c4bf8987187e06ea4e7c0130022003c0178363238625ba0ddc0dd00da276c4da802317ce31240dd83271f2607d48328be7188a01b44ed8559229e1e5432d40d5805e455403689db0026004400780d5046e0d8c1b0896f126a24e43d1897f130e2f9c6248c3f1c6e273c06e8ebb03760c9c0078013002200bc06a893906c625bc1b089351c6e273c03689db22aa08dc3d1897f17ce261c61f8c4901ba3aec0dd8f93188a18b40fa913b229e196a89dc06d13b626d40119065885610a45a48819009a32420ddc0dd00da276c4da80230f3215642158429084600c440b8d09009a06ec0924ebb875607f41954e8188b230c62a185e90add27be089860d0b09279e23d858a89cf084c07a834881ab03544e980130022003c48e806d13b600cc0168ebb0a9e14ec4f3906512de1e8c4bf898512fa261c62288e9195a)) (q (ReplayFast.packedGroup 6 0x224046873b1f2a2cd44ca894b0d05203605680ab011602343c687930fe21dba374cc150f3a18ac0348655101a2954374858f0b32380c5248a411dc21164328864f1206030468b8d250f661b248ee4d17811a022c04486e900d2305432a8e031dc2194432789031f2a030c4068a550b3229042c78a4908b21bbc68b85c5127629346568c309a4b02b4055878d0e761d443418a6512a725344d28d148dd3203432a8c15015a029c0348a4523da1ba452085930d8e362a374cc150c561ba42438815173e292449d8bdf12a634946988d469a4b29644068a550caa18ac03380690e0a1ce44a08a650e7a1f5436f84bb1a011ba63748c150f5a02b405590171a4a1e3a80bc6e9182a1eb43b887c71a8d348629d8e0e8dd3203452a8c150c561ba452488150a761164690873b0ea238346b0c5f314c9348605680ab1ac11ba605680ab1a421ba46b0c78d1a4b1c746a346e9815a02ac37490170f25348640680ad0156022c04685d914c21fcc4a08d60901b195460a862b011a01a4324864b0d5e29642438d251a4213744068a650e76197449d8bdf1a021f52690c0ad0156019c0348da51a41362e6c58417096547c637985bc9a2f295432880670caa083c3828da91a2e28d28f4c3990655380e2cc8dfd0ac930568f48a450aba380c05680ab011602343f88c1514a2190432186670cd245f260ace030fe229943f98a6123d229142ae84130ac201a432a84470d8e1eec1a591f1170637ec60a51f180d247a4522855d0826195422386c70f760d2c70187f114ca1fcc5308561015a02ac0458067011a38b48f88c151206194439c917d8ede1e3260aca61011602240338065011a030c0748a311f2a0f0c0df83af166a30548be83f4a3e302b40558089011a1c14383878d14b21bcc3288903018603042e2861d0b0947be328864f120611ec0888586a3db104c22551eb8116022404680690bce17cc52485830b0a17b46808417149a13742e08651018e240a8f4ce03202f1fcc6a34e9782ba1712701c7b50d7629443da80690d8e29046fe855d148a10a47018d469d1736643eb4e039d2e29946028a550f6a1b1c520862b0f8e380c3828e3f0cb6113c22c893b14922f7c7454e978f6a18ac0348c050d761b1c52a8a51148237f42ae8a450852176453087c712821c143b88a490cb61f9429d893b0bce38866568cfa9b8b02b405587050e0e3712708c75114b137f620984469bb325045248ded102a294261dcc45122d2ef620984fc8adb150c79f91ca8533376452a8c3b0d4e0a62184c301202d0a6671082990ada15142a387990f2a376452a8c3b14a21e8c4be8bdf0be62ef44bf8c4514822f9c4c288e9195a0c2452287d90faa0b540c98c49011602240468f951bfa141c245841d0d66157c51a80cf1c2137f64f8809d13662cbc41787fb109207d483e865f06ae10740118451819e157a14ccdd914aa29443d1897d17be17cc5de897f053229047108cad0fb21f5416a873b032631244f8809d011602244d9808d233a15bc417844f08a21a947ca822b221a28d43ff835503f602c41818326861303d42148dfd14710a6671080f5177a29046ec8a5513e202744d980690c5619043258b8314a2111c05785f30aba1e8c522897f12fa14ec2148c4517ce2f7c656856f11a237f432f87d908a2073414c8803061130ee71080f5177a29046ec8a55015a02ac03491e90f4e25fc4be8c4517be30ec31586410c96294422385f30aba1f54522873b1be2341261dcbbd1482376452a8e2101ea47a43d3897d17be32b44c288e9183a25fc5f38569011a3a5c52885f323d629143ea873b0d3a30ec23c51eb81ea27c405480a7013a26cc29d84290ade15642278451019e05cc83b81351462046424984e90d42084c1158a350aaa092274bcbbd1bb2295471080f523d21e9c4be8bdf195a17cc3ea873b23d6291429d8e970add47ae82b8569011a11e434e4dfd8152029c29d8559019e03746fe51e98152029c8f44e219c4229143d1897d195a392a710ce211bb229542f988110ae615dc3ca844f0f46382439d91ed04561a7451a864123d547b639d86a29c43376452a86a71bb229542f987a312fa32b42b990130f2a291471091eb8f4625fc62291eb0ab938461aa8e10a3d7294420e8d8381b6197a5decdd914aa1ac46ec8bbd0be6294452a80ad0156029c25b84b9089e103c20e8d830f4e25fc4be8c4517be32b42b787950faa1cec32d8df18e0a1e326c1c0ab0152029c0458089011a0d2c6c18a31027204ec060890304623e54131835514692ef66ec8a55015a02a405386ab177a12dc25c8a45089e107429d91eb122e233c5f389870ab21e9c067834b1b0637c28f5c53b0be615ba8f4c34b0272360c5184dd9815a029c2f987a3130a25f44a68cad23d2376452091eb148a14ec2b7844f0d7a12da6ecccad17be27c405680ab013a26cc22c8cfb0aee42943ca85470a8a1cec39e87470fb21a2452c81930e363f2c6ec878ca3d719f42b486bd175947a62f98a510f4625f46568985129a25fc62285690fa20234044861f1bae18b47d3865f147218b433e856903ea07ec51a91e908b229043658baca3d332b45ef89f1013a26cc2b785770d1242942a3854505a61d1c63487ff032620ba8f3c5330c5147963d1897d195a2f7c4bf862d13e202744d985432396422474788d10ade) (ReplayFast.packedGroup 6 0x26be044808b011a06c4526825b14c21bcc2b28a510aba1fe4328864f12063e540748a310dd229741ab80cf0c9229543d1897f1892008c4c38c3f12fa32b44c2894d018202bc4f8809d13662eb48f98a490a8626bc2f4856f225e242c74c874914c92eb60d886f314a2096c53085650aba1fe44e1c90b1df906c612d8a610de61594528855d0ff21944327890301d228c43748a5d011a022c0448f9506ae1e8c4c4881312fe3124061879d0b8a1bbc37c89c30f9a0bfc1cc8a3d03620e5a379c6410c86096c53086f3015a02ac045808d0e561e343c987ef0edd1bce37989a30cca01a404686430c8a137412d8a61169e29946808e010fa91bce61b8cbc8bab05741ca425b8dd22974669806904b61764522855d0de617546fe8a5108261074689862b01160224046865f0cb61c1c52c86490ca2240c06085851f2a2eb40fd8dc68bab157420986e914ba0234320905f08f6160c3d18a49130a25342ea4f258e0e197268bc4291481344e12d85611ab5203605480a70696040c09945d58c822954315844114821164341873b1a2d096e044808b011a1bcc034825b0c86191426e85bd1a49096e37986e914ba022c0448067011a294440686490ca2193c52a89030f4602bc4bf8c4904b60d2c7ca820f1a2647bc52285e10baa29247928a3101ba17445268b65147a0bfc1d383249e4b165408289e68bab1ba452e87a312fe30348878c4917ce44f406e86e914ba1e8c4bf8be718923034887913d01be14ec4c28c1d13e202744d991c50852108c4e385d51e4a28d28e2c0df188a18ac4f8809d1366196c8e2865ea27b14ec4f8809d1366008c2ac85e30bc244f28f7c08d011602247ca8067101a19441078d130dd22974528864914aa1e8c4bf8c0d04b60d2c887897d195a26144a68c490c9e240c05786f30c56159406780c30182008c2e08a4d23e629242a188d105fe28f42e991eea3e7193c3249176a3df1e74315854323de1a242b782130bfa0d241ed8a64a3df27c404e89b308ba45f65a285df1a113a6631589f1013a26cc3418685089e162c52484590a8617ec22e8a41135e1b2c7e58a349a2729443748a5d101a192452a87a3130a25344bf8c450c5602b405580a700d210746fe865b0cbe12ac38281fb146a344c3c645d58dd229743d18985129a25fc622862b015a02ac0538d7d173e1c1452086cb096636243c6425b94a21ba452e864914aa1e8c4c2894d183a25fc6248c451312193c3288903015e1b44379879d0c56022c0448067011a3e5410785d50e221c4c12d8a35046a0d544fc81fb0cbe26d420e90171d32108c522856501820d1274cc9b3013a208c4f88e99223f08543ff501798920edc775c17306553a664f8809d1366208c68487ff110a0c0413b883684b72954481862b0156029c046826504b61b2c1098a4108f61a2422c8a491c3f04442c545d58dd229743248a550f4626144a6897f188a193c3288903015e1bcc31589f10156029c04e808b011226cc0468d7d0cb636a40fe81f5083a13b451a825b04261a241ff8b451a12178c2ea8a45149a159406185c0901b29443748a5d0c563baa379c6e914ba18ac40686f31c3e294474c86491dd7296424387071af93a663748a5d101a299470f8a510bce1f0405680ab14aa1e8c4bf897d188a30345ef87d50fb2325439d873d14b237041e2879d0c5627c404e89b30e0a1bc43e2865b0cba0e640ba82a309da0e3c7be8a3c9c3f1ba452e8a650bce380470346f38de629043748a5d101a299414c8a490bce18ac0468cbd12fe25f46228bdf0faa1cec68b855d148a38045288d050e0e296432491ee9c0319043218e009a2f02b405580691bfa199c334878c997b1ba43d18a5c8de71bcc40680ad0156022c0468cbd14a2190435e8e9922f932f63798a590e0e32f488f8d5a997b1ba46698a5c8de72034532864f0ca2240c3748a5d0532292405680ab1dfa356c2ae8561018603042e28bb10dde1bcc24c878c901b20343e08e1f14aa32f45208e990dd2297452887050bce18ac3d1897f12fa31146068cad0cb6362c52490d71a2d3a6605680a70c8a1af433484b3097215ec7754e1f80ce01a432486410e7132f670f880d197a02b405586650f221cec3748a5d0bce1e8c4c2897d129a32b48548d8b1491387e40687050dd2297404580670fc21e8c4bf8c0d197a1f141cc83a11d3228f265ec6e9090620343e0806700d21ce46fe85d90ca2193c52289031b1630562ae88db8aca03a42d3480d901a30546c585d9148a15742b286e914ba29243d18985129a120c3ce862b0b4e04c407481291706295422c8cbc901b305440686e914ba022c044808d14821af435886cb14a2295451a8d8b0bb22924522855d0b3628c43d1835f12fe31147ca81fb11b62f4a701c8fd0a65362e0458089011a182c692c5cd1499345e2768483013a022c04489b3011a17642ef842d11b23e548878062982b104c20e86e914ba18ac0348c1514a2111c40686cb146a1e8c4bf8c451b053056333880d815a02ac3c687df0f251ba605680a7011a30543748a510c82190c3228d171482164c3608481096619a44064d178dd229446f68a61182a345c6c38a489a2f1ba452886410c861aec52c8a550c5602b405584591a2e1e443f88a650e7a387c68a4d178dd229443208a5508b2190c35d880d0e0a37b4530862b0116))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd943dd4c2387b6308a64cc0ad01561d5c6d14c5199b61164613d14911c52fc60f0839697c303e4303857286e3144c1b84b83995a2f7c6134b2393e202741e683cf165d270e1e687490fad24560658e170622240a406c3a10f891bce26c85bc8dd31ab4591448197c21f5a22dc1fb1f29096e628835d1c2506c60d88a450de6294448a8a41085220343748a5d08b629543248a5904b6298431589f1013a26cc24087ab12fe25f46228bdf1a72196c382870b169e29942ed89bf8fb21f5468483cd079e4632240c48108b629545c186e914ba31441ae810314612456240845b14aa01a437981b123da02b405384b90d1e12c2406c48108b6295412d8a610bce47ac48a448180d2023422d8a550c92192c26e825b14c212042f38d01122912062408a310de6116c52a86491dc220344df8a51090e06c452286e914ba18ac3d3897f188a270c5f88b9f1481270e3748a5d0de6116c52a86491dc21204518880d0f4e25f46568069036247b452280ad014e29242d0853b0d6234d42b749bf88b629545c181b1148a1ba452e80f5020a438c524480d88b629544068b828903116c52a80690de606c48f686e9015a029c08b85a50b5211bc4df445b84b6298422d8a650ff21bcc52886e914ba06c452289c30f4626244098987187e25fc62284810c5627c404e89b30cb634145ce842b0846290424385950ca2193c5188903015e176c0df835d01aa34742ab8823024a206c026445b8de629443748a5d036229144e187a31312204c4c38c3f12fe3114240862b13e202744d985db08b629042ca8a31037e0d742eb8c990cb62e742118557090e347409286510c9e208c481881b015e03540264c998dd229744e1848104b629840d88a450f4625f45ef89871266176c22d8a410b2a28c41ae81bf1312204c4f8809d13661c143e6839907ea0fec1e683cf05423c7222dc6f314a21ba452e81b1148a270c3d1897f188a096c315809d13662e7c68285d7090e0a9422d49c389021bcc52886e914ba19f40d88a4504b62984315808d0f4625fc62289c31482218c68284290b0e1c143e6810b07321ba452e81b1148a1e8c4bf8be7146228e41ab90e901ba32624e1c6e914ba06c437987a31312204c4c2894d12fe31245f389c3090201a48f6825b14c21e7431580ad014e12c422785810d12084c67e87cd1a260d1451883990f3a0d2c0df8d2707e9344e1cc81b1148a1bcc52889f10152029c04e808b011201944d9808d027204d41a580cf1aae3e5407885db064a02bc3cc89c70ab133f631586f30dd229740d887a3130a253403491ed015a029c258844f0d06270c20b81b1148a12040458089011a33f43288a590e7a29943058d038b92293267ec6f30cfa096c530871d0ca5270e24085830b0a105c4e181b1148a022c044808d00d2240c32884dd23c5270e088848090c7105c23d47f98e0a2d3a240c6f314a21ba452e81b1148a18ac4f8809d1366292429d87a312fe26144be8c4517ce23a44a68cad177212045208b9f1a0a10a422c8cfb054a156434186890aea460c0b982d322951206046867d09021bcc3748a5d0362291452487a312fa32b429d806923da02b405384b309621fe407a85730de629443748a5d0f4625fc622825b14c2218c3e387050e3a121c5ce48638fde3582240c41709011fe633e879d0ff20d2c1a2834303ca1b2c67e47f994921fe44e188631471116e03186d108b5218e12d8a610de61c143e6839914a21ba452e81b1148a1e8c4c4881312fe312429d879d0c5627c404e89b310c626bc195842b0846443406f80d70ffe0d2441183c5175b0a841f948638de629443748a5d036229143d1897d195a26144a6897f17ce261c29d862b13e202744d984870cb20a940fa86d10ab213c406f80d7104634243ff88ef0b92218a4e1c6f314a21ba452e87a31312204c4bf8c450f3a18ac32d8b9d06921bcc52884870ca2193c48180af14720f140d88a450de629444f8809d136645c44e347f98cfa022c0f286cb046906c63748a5d0de6294412d8a610f3a18ac05680a7011602240468069036210742098dfd0ff2158406789c30ca2240c06080e914623e541ab87a512fe3114624865b0cbe1c140fd87cd146a0e6419282ff147a2eb425b8bb114920a6453283db197b0d2412b8342975b1bcc528808d011602243fc85610362104c4e1865112063e5431586e914ba192452a841d01d228c41ab87a512fe311432f81fb146a019c10780691bfa02ac053844f0932314c109825e938729644e18a49175a1bcc3748a5d00d206c46fe87f9015a029c25b846f14aa113c65e894d130a36ca65ec25b14c218ac05680ab1aba1a0c532873b0fde1e425d6c6f300d206c46fe86e914ba1b2c51a8bad16c626143d2835514712eb60d8841d0de629443158d8293871fe40d8841d0dd229743798a5104b62984315829914ca2d3c3828d028ff31bcc0d8841d0dd22974528862b0ff2121c4d7c7a316e2197a3fcc6e914ba01a437981b11bfa1634524859b146212ac20e8a510c5602b4055808b011202343248a550f4625fc622865b0cbe1c143fc8a650c3e17cc8f28a4d23e21e323fcc25b121629820d8c6f314a202b4053808d0aca15743fc86490c9e26bc0d884b31f0a12020d8c1b104b62984379856514a215743fc86510c9e240c07486e9011a03042d389c323e5) (ReplayFast.packedGroup 6 0x1fc464c47298c66072432e421d815229943ab821d14ba084c0d886af0d3d08766528a41043a011c0548a6506ba084c0df87ab12fe261c4c48c49187e204c09180f510e60d241e283db07ea28f41cc83a10e5121ce0458089011a0c2c7ca89d71479087610986550156029c0338a35043a0c341078d0c90e32d2c10d421d811a022c0448f95015229941ae8ca51482084c33e89f1136606fc3d5897f130e26246228c49187e24cc4098ccf069203d408f81231a52034469b82d1043a21cc4388bc9208e224445b8d47032e0f541cd8d1107f634741794d47813a26cc31490ad0912208c0fe865e9a6f42e469a4ccf878a0f6c85c8a3c994b06c40548a6504262f12628c1b1015229945e2c757178922863a487d705a23a9214cc94b1c55096e00e80ee8153358c12d80a914920a64450836314aa380453086c91b0e1eea14cc25b015229246de8065146a0a646968b3d81de06c44214299948a096c6b1829904b602a473583591492358c39d81b1219629040238429167a123c2278f36967b096c0548e6b037e23b442b812501ba28e2054cd6304b61cec0548a31167a29046528a351a6e29146288a551b4a351a628c5f313e202744d98c50994b2cf4520825b1ac61cec05680ab014e22841b18a550c5a11643648ccf0f1a098c0f687050426329432e4d3784b62cf452080a9146206fc2f985691ac61cec3e889f1013a26cc51a8e1306b2011c69b8a5508b2368e8a4884d11c60494877848e9a6f06c405680ab0116022404686af0f221a7423c840f003a389408a855d07ca1ec41a14b3d8ad2096c3e88b3d1c5a228489e4b3d9ac6096c3e881b1148a2cf4709879e967b228414cca551c02351a054cd6304b61cec1b280a90532295210fc873043d0a666d28a610bb2291409dc59d210102a612d83650be6358c7008a611ab619f42b480a9014e022c044808d0b3a38b43dd813b02723e5452086c9019e03d41d78459146a15dc1a681fb122e3124195425b94ba387452a87a3130e24cc4be8cad17be261460e87d11ac61cec39e8a591b461d243a389f1013a096c52485f305322cf469b86291e3a045c2d384830a6623ec807882a9e3b096c52485f314ba387452a87a3130e24cc6b187470e921f4439d873d14b2368c4c28c1d12fa32b414c8b3d1a6e18a45ef8f1d201f0f3c6344f1d93e202744178809109223fc8b4907c9a6f27c404e89b3037a06fc0dc882f10562124684907d0d02116452086cb146a0d6c71c4b3d8f46261c499897d195a27c404e90ad037e06e4518882f109241f422c8a410b36175c522425b94ba387452a87a312fe3114316900f0cb613b452e8e1d14aa1e8c4c4881304b628c41ae81bf12fe31148078b9d1a3a261c61f8d630e921d1c4f8809d13662cf42fc87d3010e20ac1fc83f51132342417981711a6d2cf652e8e1d14aa1e8c4c4881304b628c41ae81bf12fe31148078b9d1a3a25f45ef8d630e921d1c4f8809d13662cf478e8d08967b387452a862d14ba1e8c4bf8c45201e196c12d8a3106ba261c4998c3f1ac61d243a389f1013a450459e81bf0c5205cc8bd514194ba1e8c4be8bdf2295403e52e8e1d14aa1e8c12d8a31037e0d744c4881312fa2f7c6b187490e8e1cf439d87d113e202b4055809d0e0a13c43c787f50f822c8c38b895d1e3b452c4154b2385420a9c1fd425b9ac6387452a873d14ba042c591825b1e392c8e0858a5d1c3a29543d1897f188a358c3a487470c5a02744d985950b222904522880b1a0a454c1528ff116453c763d1897f1892311431680a9014e027404580891366023409a8139019e0d847ca8ebb146a07ec6bb8bd3065613bc1d683af1fc9387652e8d630e761f440458089011a1e8c4c28c1d2282292478e825b1c3a1d1452c8da30d6628d422d900e9c3b45045248a5d1e3a096c3d189891026261c61f897d17be27c404e8e1d0fb230cc2f385f9010e22646f585850b0628c407a846f037e048c52083f907ea011c8b8c29f05e5454e21487a312fa2f7c4bf8be7188a27c404e89b322e2454c2ac87950fb230cc5cf85f923070a946b8517188521e8c4be8bdf12fe31144f880a9014e0274045808913660234067813306c23e5451a81fb01ae26bc03586330fb230cc3ff85f9105d41c62fb9070a29745cc69a514194ba0a6478ecd630e761f4478e86b3227b384c6eb4f1d94ba02b4055878d1b461c1452c84871afd3bf66a38a449b8f371c1074ea58c5a1a1274cc5f31c0d358e6b18e1d879634d669a8a3c9c2f17b43ea4dd783621e7a6b1cd6314aa18b46fd8a5d1c2e29242f987db134624fc428887d114624644a590a90d06117c22e8a410fa20234044861f149229546eb8e2d1489375e52085f30caa27c404e808b011226cc046854f0a76392c2ed8dd70b3e3e54518834f17c203dc2eb89bb1d49385e6fd8a5d0ad239ac3eb89a9102634d451e90c1147137ee66587d69ac71f5c4d189a1186e30343d18a5d1ac6298468d86af1bf5358e3eb89a3186e1e8c6b18a5c9c270c2c0028a3c9c0b268c48c90129ac702b40558da50d5e1fcc8a0874f0f26121c52c87050c5e358c3eb4e018fe638126e3c0ab014e09940ed82629b67105423d4da3815a02ac3c8878d0e3a1fd26c1c7f31ea935861e28e289aaf06c421d8e1c9a6b06c47124d138a8617f467d4d018fb233f60c9857299b7)) (q (ReplayFast.packedGroup 6 0x2bba0b2c20b0cf102361b281648117312471a4067878a1f5a032c06714a228c40328a610bb2355c522408991f22cba032c0651ade019c52887d10f8206c40458089011a3e5452e86bf03b228f252ec06714a237b452e87a312fe312403281b10cea07b46888d34975335cc1914a3d9c4a28f259ec3110f3d2996191832b14b30c0c0714a559c8616f2524c70d10e929060238359049928c6518806714a206c4032867294730c2c1ed8340946b15dc5db8c68946301940338a510d7e019c52881b10cf236446eb49f1803603ba032c06714a21c14395806514c101a61d38c7c80cb356c0338a5100ca355c2b2406597522974034806500ce29444d9c6c3015901960328b3c9207240c683490b8bee3252439c55d10e61592481c97f116f303459a48738b2203ba258c3a70f8902b62ce80ab86ce1eea054c3130f3d01a651a806914ba06c43cf808b011202341858a3d1f2a0d548b3409d86163172034ca3500ce2944054858f149202ac52a809d089e02b421d806714a21aa40d8869d0e761a841098df3148201a451880470a9e359c48180af10e6299468a89a3134226a4428887d181a204c0df8359166a04941248d1d116d02b651a80a9015629542c780ac813b28d405480ab14aa019c528858f149237cc52080691462011c645887314b2299404e848f083a02b64398a65149201a4518808b01120234056873b1a2a268460684b0815b0d640df81b100ce2944354867703da37cc52080470d3e084c12485651102033c61f8124813b17cc4f8809d136623944718c0d17be32b468a8c690aee0b540c98821147102ae2c78a4900ce294435d8df3148211640348a31015a02ac4858a650fe21e4439d8dc30d06317c4a4490b86b206fc22c804713e202744d985f31b4502a60338a510152205635d87ba815301a451c8a31037e0d2c0338a511be6290451a8047166a265442890df024901a60338a510b3a1aec66d40678152299403387f1102a29846ad806700d23dd4518481580ce02a453289411492242c0348a31102a31c2623c367188d034e20a8ef080cf02a453280d30fde019a648c59b0ac1019e530808b011202347ca8067192229741a883af194a07ec51a86cb148219643d589891026261447487110e2601a404e89b30bbe209c5a4889910322f2c024903e994b29743d5897f18921c443898069013a26cc80b83230656201c18185d9193321040714c919752297262fcc0d1a3512c659a8f94814f0a2437e406780ce02a453280ad01561c143838e110f19019e0338a350b4a28e2033c0691462195405580a700ce0d846e3826481a729740698a6109622ea60458089011a24567ca83af1d8a1e8a2d2c3af2246121e4ca87c481a7034c52e421d84460d0206dcc451892446a069c0d314aa02a45328ba90d62290405580ad0eae1e3c38286b3146a242c52c862f1e8225fc622865b1a0a197420e8a45090e1572069c0a914ca242c52c862f015a029c3d1897f188a034c52087c70e0a196c32e841d090e12e43658a351b5228e2069c0a914ca242c3d1897f188a296431786550f8e1c1432d8d05083a0874522406981b629840458089011a01a41d78f9480d3034c06d8a61096241e403444b18152371453240db80d22d8c4c280db101e297206dc0a914ca034c3e580db011a022c0448f950732034c03489451152397c51a81fb03622fcc19140d380d22d8c4c280a914ca1e8c3f88a5c80d301a452a862d015229940d884b114c2034c2d287f114ba1e8c6be897f13121c143838c49102629643a886fb14720d74530808b0112019c032808d07860ebc5d18323199e173451e82fd0fd629342dd83908b4b29840548a651b8a1972069c0a914ca01a406984b114c206fc0d8809d011602244d9808d0f3e3e540fd81fd03ea0d3c1d78c5f0bba177c5a488931796230c45185a507fa24542e08d8b0bce24645248cf514ba422c7168a4098bf022c044808d1a4931460df83af17970fd41fd82c705e52d2e1fa83fb16920b1c44982f28963034c0348a550c5a02a4532865512161fbc3e387050cb6107410e40d3948a02a45328efd00d229543168b4b14ba0d743d48987187e26144a6890b14b234e405680a7179629046288b9d0cb6121c20e8423097212c4365844f146a1a244bd81f1047a034c6484c5181521fe45324bcb948a02a45328efd00d2295431687f91a092d2e0548a65121634c46ec87051c5e1b1c68b865a8b4b27c404e89b3069e0ebc881917c81b71fb41a587b706b2366a034c0db14821ac45a58bcb01b629040548a65022e19543ab81b1015a029c034869d18be11a42d2844b09712f2e06d8a41011602240468b4b14ba2f2c52c8c5106ba08ac51a8f9517b207ec31780a914ca02b4055865d0e0a1d5c358878c9797036c520811700ca2f2c00e843301de15925e5cbcb16b92d2e054887314c908762ae8ee10ac9036e0548a6503621d5c06d802d1469036e06d80a914ca21cc52e835d0f56261c61f8985183a06fc3f78a61043a011c71c8123024a092405881fb0bb222de04e89b30bba177c403884101c9036e0548a6510e629743ab80ad01561e443598a3506be2f6405580ad015229943ab87910d6628d43c78705116e036c32e48b7815602b40548a650eae1e3c382887314ba18bc3d48a5912fe242c4878c0d14c20f6c6df87c490e7) (ReplayFast.packedGroup 6 0x17147218564a54f1d4c3aa8e10a54b1e3c3c482d705561afc17d52a382b61702950c30711354a7e3b087ea917722ec1ea529d8c821ab434f4f6d827e3db2926c46f24994a6e30a861303b14a660818368a52f0c3c1868904a52b069c18583971d860abc14652758c2a184c949823324ea1e7418692770d4949d6119834924ea16041175293861e0054119911aa1a30e9c25890d106e94a46186808ea51f056c530528d872e0b7c1a44b698ebe2da281fc58d207d4a2e44c8bcaa513089c1a4528783ea2d12942c3e107c60062941c227068d04a62b281290ab94a0635c8469166d49fe00c8471248d47ee3b591faa4fb0f8c93dc107068d46be3ab91aea4f3136437d527788ea0112924c113249149d68b08349223649249289271008145861f19160a4d70ebc1fa468f88ee39141eb83d90d1d499e933926aa4e7366c35046e98c821ba2938c4750d4949be5df926d82224942514cb330b1a146c514526b835a14a41749269802a00644b652678a5206b41748016a4cb1d643ad8e10856f1e443c482b705f5498e4368822a4c31854089869b0b15497e26c91689e733ce41c7525d88ea11dc00a8044a4b7006400a801700411a3e8fc8a510d1e162a92cc2332062162a92bc0b101fd49563af875d20c9494e5648ad11a7e2b32928c64d0c960102620c35f008e1eac6208120a49f0d7c0238baea49b1ae4351524b8a3211e2924c76b0eda3842923cf0b0b1549161ed87eaa4871d54920c2f70f1948fe37f86fb03d20a2a8c6c7452319109627484249f331cf47cc517f8a7645fc3d1523d9cc61f9c3ae8e10a47708ac1a252398f0e1dfc15f52378b8216f40aa84d100e942861d788c3132a268c8d183f5166a0a848a8816f214148d64c68c5ea4670fcc918cc4f064548be1b2836300a148b62c785829d7f0ee475f522b8d9a1664914c3630f75489e2cc86c71c5d48961f090f2a4471cf46ff8d529837275c3168c1aa4431a7c7c386a0a43f06ac0d68e6ca43b0a1400b521b8eda1f9a90cc3d7002d485e3e692158776484e1dc8074a4231f2c3e383bb0e6d483e25e8874a41b1734572520b8fde0192904c3db14721fac1a483611459374e3178d3f0e0e374a903c4591b1933c63eb8c3319e12eb61538bac853b0a8c14e52058ea61d5400a5203a406193c328891ca4071bec38082e30ea639528b5c0e919210196032916a801f0194007506580ca419239bc0650e6d39a60328e68a0630194818503380ca40ca77dc0651df53bde0328ef69ce701947394ef580ca3bd200bc065002d005603280148033019400c4f0b80ca3c2a646c065191939160328e449d8301947604e3d80ca38f24bcc06512f1310e0328c42972701945c94b9580ca2e52028c06500a1014e0328052970f01945c3407580ca01d25abc06516ad1c9e032872696b301945ac52018a762caa8ffc1fd173a0a9c19151fd8d621d648fdc46d0d4547e603281d9002a006400b80450d4547de316865a9b270d846c951f58e3a1bfa792c62f1e4947ce1b08faea3e30d3c88151ef8c8a191c4b7486580ca00644324e5b80ca183c3088e5aa3d71fec5a483011a3547963f38d9b0691478e1e287eaa3b7019439386fca3af019403a84cd0b79395603280191ca9368e03283450d42368c34f51c58a4616f2761c1ad1d853f1e2188fc70c5145f622b852f092145ee3ed8d991d4945a638086fb05c60a2a8abc065002e005400c8906a2971bec8a586fea2a701943a88ef50dfe1f9c8a5c65122830b84145513d8a3e105426d44d5803e1354146512f8d6e1a7a88dc1110691445e1028ef8a22b025404c8479220f007408a50f38eda1faa709c1a31c2543be3168d04a1d306b483c50df8d4e1a7a865c429091542063178d3f0e0e1d1432e8d4f02ea0a8c5a485f9165d41e60d285c0a07f11ac2c1503b8e7a2a9a803c3e307c23e527ebd125110a34227e5c0eb0199043e087808e9f57145c83d41018202023a7b4c00515313d9615582fa9e73099c3704f379bd232cc4064f1d885238fa77ec2330d3d3bce46889a10fb93b8615c838e9dbf342444282729dbb116439e8e3e9d8b20346598f149cd718bc76e4e2d89b211e2715c7071c7d387655b81fb1505384e063815e9c23019400a90649c030b843814df38bb22b6a6f6c3c10b79376611383409a9303741a78d489baf07040e1817d009e04da6e3c17f078537161b1839703c208d26dfc3e11b7d370e30987670fc936fe3b487e69b7b1d746d9c065002e006400a89729b4b12d425b84f90895368e0d48b869b370b9c0ecc06503b1364603286151e16005c00a8d8b808601041a44d87827a0e5a6bbc3531ed135d61ab90e89adf1b4476f4d638e1635d250cc30f14313576032817900e915560148554938f00a44e34d5b807a44ba001c7d10005355e01d8fca9a8f0d546bb4d3793ba3f5a69ac34d23ad346e1a68faa9a2f1cb48794d0d880e3ce267ac5291de5336e31a8d5c999f1d6c8ab4ca5807a441a117c64d045d322e32891da98fb1d844e544018802445263dc30b222d264e14d899298e319147b24c5f85be40ea5dec51f1b652e6e3348bbc93c7079c4f149cf83ba273a530c065002e005400c892894bb31ec5284031818e00c2528c065002a006400b8a08948b2a4c1158b0a947b03a40664a3180ca2e6a0ecc017200d06c65708b1b1c96))) (q (q (ReplayFast.packedGroup 6 0x4d865b2934d0b794d7e3768ab905fe0e9c86a84b0a6b30bfc868535389ea10442224c3ba6a629543338c3b07ca026472193590f9a17140bd884302bd4d7655e8aa905fe0dd29acca550d764d629adcfa114f94d6661d935307ca0b6c1748099263637029abcb1916222b3c5768b0b0dda116497acd9919b54aae62589b898774d4c52a866714420f1497a843b255e04f49888c3b0fc2183c955879f05fa032c0af809112e600fc020890702ee0e841968375200e04cc456893511823b4297ad2f514aa199c9a9860f1c861f843e38a210f3e171406583e1250a4ce29aad33712e54d4e04b8e432619425e17f90969e7f18d479f86eca6a300145604bc39786271297aca550cce288461dc79f0b8216f4065934c94ab30ec52a8a21255e05749a685bd06fe1f341c483db25ea1e7c2098e9d269f163c77652f58bce0f1420e92f4a69b390c208809294ab30ec8748a550f9a4abc988817b0ac2057c255801d19be111a9a5ce1d153140ee81d8aa4a6932c0c5888b17159e3b765768b0b0e0e3b727b9c73d0fba3dcc4d153478c12006400a8eeca5eb4bbc3ec89a3127e30dc97a52fd89324d1252acc3b21d24bf41f282e905b6295404c931b0c3e1e3c3fa8d2d26224aba990d3211e29295604c8a54a68b103c23c5343818e04529a0c99710194cfe589873d16194c4e98d878f0f5a1fd297ecc3b255e069498892fd0c1e0f8400c80152626057a98dc4a909f214e297ecc3b255e069498885bd09ea104497e4ed98f0e1b2c10683bf057d30ee61d83c126363b6299acb07162a18bc97052f99dda3a7276cca2118764be476c83c10d8e112420985c507121e7a76cced9078a107499a8deca6632dc46b74ed987824c3420e8b39003200546d9844912ce24843838ed916c626143d186c710c94be61eb8c3b87824c345108c3b25f20f941e0930d1672283499885c2a5f30f0498683e507822ce450692f9267b006499dc015267336cc99bc5d912e9283600c8015141a112a99ac5e725de1f644d18c370f464cce56f93298bb22c5a993c9df0f9930ee04a83c10b8a4c9c2de9331265212ac04c8c3b0c3e161c709817b0f994cc63f087c6a64f0f042e293270b794c460619310a64f025499482db05d24c9c3c786c70fc21fd2997c5870c3d4cb62ec8b1aa6572aac4eb8a94a6531124226801d14194c9e25484f9089930ee24c840f089128865108c3b21d24862992c3af15454c5e1d78ec8944330ec874801705c228c451086470cde4c5a991c57b08f14c867c5907e94432884328931894430254510801f00364abc0af9311262701c497ed309088d288661d801f14424c4c323866f2642005c0ad81ad0b86390c26892fca6430c44172931f850607aa98ec3dd07be005a989ca2118760f0498981ad24314c6e3e6837f0b894c4e2e1815b2431288698986bd14414c6617482e10df94c5e18681eaa62b22b46504a21803e112c1e0930d00e22882644cc8916314c4e00f844500e213d4510930d835a06942e14a2180362882978c3e307c2005a61dcc3b25e24c342558097003644b42b0931182f2057a986d0b326194c3e0028abea61b025c61d801f0036111c038815f225935565788b0f1aaa2b4a985cb1b1626488c58653098956158297fc2ff19414bc600f92f125fe132497e401380261e8a078c137027205f407853078c6a1a12982cab9154a42e453b530395ba18d456d5301956614ec55845bf803e006c2df815f00e2111425584990b054bfe04b8c3b01320f949788c3b012e007c00d92f902be01c497ec6bd08894bee2ec8ad8a5e330ec97852f98c1e170a978c3c10132025c59c83e498770c445bb801f083a4bc4363844700e613d427c8b390b7a182429485e7191644b41bf87cd06222cf40f28c3a9abf24fc4a592f925ed30ee3578e530d921b1c04c83c505f61e3c3d7834501ea30ec3ec89a3127e252c97b92f915a22bbc5898d5f16194be67298ee2a5ef2c045738aff15924bce22c8cda9dc7197c6b78aa703f62a4261dcad316362bc458784591dc630ec2bb52f1a25a0dfc3e683c5083a0f6c97985e70a42322c97792f10d664b3c64452f1a25a0dfc979852119160f6c28d852925e14bd63d18b11160639ac58b52f18f9a026400f841d25ba01cc22386b125e14bce896837f07b6007c2de84c909ae111c35886cb083a4bc63e683c525de322478d8fb912fe25f461b8c4517be4bc458986ed16194bc63eb92e725da00a46b78a57143e42845534c8996222c0c5858b170dda32246b752ef96322c6c3d18b711dc54b9e72992e725da26bc839d07316214bb6580873d15fd4bae58c8b1b155a3c6c1d7919ea5d333dc58d52e1a5c22ab2973c7d7134624fc61b865f0f462c0a972cdf316194b6e96d8b1aa5c726bc58252e196322a5c58392df83f626ba96ec2fb1b814b6e58c8a97160e3b9c6a38aaca5b32c6c2f98aeea5af17cc57352d58be62ba2729ce53160218d457f52d38c8e3892968c5f315d94b3e66587d8a59b19343cf52cb844607aa964c62f135d4b1e3268b3ca58b0eec03a52c389f21112960c9751aea24d295fc07509a23bd295ec1a903460e5a95dc1fb069a092295cc9471d494ade32085870b0a4ad62928862a567085c958c7410d0949a600b9268a55f44b472185c4a55b1594067863ea5571f2c3e387230e6e05ec0bf92a9a25a) (ReplayFast.packedGroup 6 0x4d622d813527564dfa09ac135276e1ac424c84ab0712116c5a78f550f9a1dd4225843d0ac24ee4832817f077a135c79a82af23b61e74989861f012a46f2225c44b078201c403985bd0b8a42bc91f8ee5018e026499753c9885e0dca9e3c3a706f14f061a58346a627161c0608eeca43b194490e86fc88b7116c09a93c126fe1b2c038807309ea11249cc85c5277242bc772801b240a1bfc145856101320bdc9894a0da15e134404a93c50b8206ac0668a0d25b94f160a78159141a01d294cc34906824a6402053c188b604d49db86b127814f0e78d8fbca78310740028abd156e4d2c55c8f1b0f4a4efe5b88bd2a77b4ed46d953bb8b0e1e7c088865100814ee62de93b10b894ede7c186cf0e9e36529dac0151caa455c4328f95261324841d08ffca0cb17049848d5d0186283679a808e88b74edc3658a0d08b53b6600a906506912836186830f127225cc48e8921120e0e847fe896e88b70e2409a8d510c221d443f393b709561b2c59d879f0ca2116c506843d0ac201d498885c50df23b62506c3c1141a1bfc2e282df2769116e038844b0ac203b4075836908b54ede1c481350ea23e0c22386fb0dfe171403880730f3a317c9dace1306914ebe67d8ab8a75b2bbc5868cfb15a14d265a2906aa26f2a3c55c92d51e9d12b6575939318d1116e1a18341008208b47084135a6924e6c9d684ab0d62116c3658499095a0e249d983c10b8a112c0388ee50186006c0d38e130bce4d442c3861f013208d41a3834b0f9a44dc1cc93af026a2af453d8f151f1635b29d9d2af0ac24ec60d39310a75f179c20e844b078201c427085c5034e384c2c3861f0a021e8c4be8bdf0fb21f549c9939d0e7a4b245298a1b13ba2b6c5478ab903f2176c7be53ada692111c9d5ccdf0f994ea65ef8d80a74f08cc1a453a5802a41940ec8348a6934e6c22d838926921b2c6bf53498bce10747c1844725de01c427085c51dca384c0d380cb1afe1acc9a48609251245d2644cc890f4625fc4be8c4517be1f643ea9393273a1cf46b78b0ca6934d2472987a312fe26144be8c4511d22f7c83087d90faa4bb44d7865b00520a9499f8d6f143e2aec5758b0922664e8e2ef8f7ca7432af45818b1115262c5c554862f0e0e33ba9cfcab715764d2c317865ea73b0f2c55b539b9e2237b29cccf830b794e5e1e58abea72b1cf46f44c89957a0f2c644539387962aea9c8c1fb15554e2e30786111eb145d600a815e9e2316f498480971c85116e1c4938b1aa21844307939122ea1b2c20e8f1116d2396c00b80151caa259c490845b25914e4632981e9002e07943af87e70f0e0baa788c41d0f3e2884186830f12de02440478f1112e54e3e2ec8adca71b1c1c6b78b63130a4d043d18abca2eb0e249c58f83088e01c42e2917514a94e2e35887571f06111c3f387eb00e201cc2e287870c22183c0af8e150036005414882eb0d221e7a9c4c1fb25914e1e55f8aab217229f28a5c6bb22954e1617082db057d46861eb830b23414e0e1ee860f00314e062098e24a6ff1afc3658446a6fb17cc575537b8f3e0c4c1888eeca04f409c57353798cce1e7a9bbc6ed25a94dd6188820ca6e7182c9b98b870fc94dce305858287170e2c2e35371835238429b5cd1515654da6570853b15dd4d9e048936ca61b2b7457186ed15b54bf60d481a5011e0c3c0664d7f800a2aec55b8abf157a4d2c3838d7ea2971b1c2234f599b66396c788c019002e00544b389210e0e334c76b4cf58c561a947294a559b56057a510c30d061e024a360c33b0f3d0e261e28a2114aa33d4788866726321b0421d90e91eb20e249b2809322953d661c487e30dfa0e1c3cf43898b820e2462e46c194aa3c44333931919ea28841e2930d1eb206b49b292fd0d8210d49b452fd9eb206b467a8a551e22199c98c930d14420f149a9936f0a5200648a5c6bb22813d667888f590b793c468a58f1121d233d49b3937126ca295451083c525fa10cc3639368a5fb43a49b285e7078a3e0c9b785c50e7614a4933838b00321c044af91410c56192453087dd1346252c636934f24b5452e8748cf526ce4dc49b28a55144210743f1860b0c1e2ca49b792fd14623e0c63e8a61124218b49b5914b12414dc61eb8cf4a6cf43a467a8a55144210743798b65246e16f4048892101260a047c1930d26ce1bf431586c7229621929b3c96d0122024c1e2873b0d8e37ec432530d87b633d2788ccf514aa28841e283c1261a3a5c2de8f1126de1f8c29480190bce11243639366a6df1bfc1c585c49e230ba4594809099eb3c448748a550cce4c6467a83e4a28300549b44cf5a1d229547888667263228848a08cf50fc21f8c37e931b05160aac3c75141a63217048f6815f00de450437e875107c94db600a8019266d47b65da80149eb31af49a94f119e2243a41f28a2114aa47b48748f111676006400a89211462011463e8a610c5a107498487e31eb2452c9b5c6c712dd452e00c8015135e1b2c22d891c9eb33d648a58446a61316f42e08f8326224c22788ca2114aa47b4874809905d23c445948f59012212ac24c8561262203042e08bb107c2187a8f6c3c1261a3c4450685bd19ea14a48f6914b80e6452a506c3c1141a1712788c2e91e22452a9b4c96d0bce4b3c4b74c3b9b321bb252aca5526c630ea9b3c96f259e25b29b2c0150a423a5a9b1c6671c49)) (q (ReplayFast.packedGroup 6 0x3034474894d195a1f1483092f70e0e1c4c50f8b0913c22bac5668e67211633ec83580bb16894b6e5838b1528362c6a13ed38b1df604d4a1c8fed0b8a05542f39423223e0c447298389083a1b3c96d9437071e09f403a843d282a504ca0493910f464f52a1bce5325b6179c20e8399283250dc588941b162d50e69c58135223e0c4477d8389273216f49b384a908b609f41c783b9056a3702a1bcfb912fe311472994191dc64e4432f543583ca049aa19c53b1f1950c6111932ea71704d488f8efb071250c45a793e702aa0c4420e938b0ebe0a0c1c783c305ea0bac0f2879ea8630e24832542f96222c5ca0d8b02a23f508c09a838926c2179c7f68e9712de24a44b393c1223e04d477d93611fda3a5c048841d169e4e2a77dc1350cce2cf477d542d99f61e5434453678b7a170427a815500e93bee3378667284604d41c493610bce3fb474b85c5215e25bc49c892912ce05549e086bf0d7a24744af8efb223f3efc4b64efb92de18d448088bd006a179c905860b005e25cc01087a708b24d9c4c28d8d1df625342ef85470a8a0a4c34485dd223e208a9e0c04100864f02a15c3551f79508ea118135284f19247125423a84604d43588f830d663a5c9639426a1ef2cbc2a390f6a8534b2476b87072721509e20e9388a84b149429486a4a8474d8c09a4e7783f60d3439e91591ced4e264b78939124224749c4896684a7094c1755391a7222a5265fccbf139950860219298a83f0a241cb541d9f7a25b25edcb1716362c345778b1315a21e8c31a8bdaa83735bc5968d3ea26f2c5c54a8b0d0e7a44daa0ccb03151a4bb489b541785b21e3aa0ad413135e4ccaa09d2fb16094c7e4508874a52f4c7c00b513786b63ef2224c751257d0a2e7258ae8826b04d43578135089244dc94b86c722963e0c03880732822163c2de85c5215e3b9430f801b1b5602643a9828a8c37026430d428b85161bfaa08d3b90ac1503e1198340a81b4eac8ee53fba7724abc72193cf812e4c4294bc135071244dc94b53c995fe2a3c4eb8aa4a52f1b1c8a587f11aa23e0c03885c50fce1844307875f22e9112609a91370d8e112289bc6bb02693ffe9e78aee9e8717645864b7f8b8a42bc70a49b19b762c4a222c3a1075e2a6209ac1350d4e26c47a184450f9a0e647ff8abd16222c2c58c873d255e04f455482ff16fd3ffe4d88f43026a11143e686bd255e05ec70986bf1e363ffa5bfc3cb16fe37a27ffd351000a1e9455d8aaf1572261439e8635129a3ef466d8c6d0bce113c2c58ab29e873d0c35381349ef34a5c3cf4f43826a26c422286bf0f8e1f3435e83990cde199c1c4841d0eea338c37e84d726a6099c1578efb18be05ec0bf85c10ac2179c7a18abd16322aa41e582ff27923c527a1cfb9130a25f4474894d195a41840028aaf15062ae47a185910afa0da41a34f43958227142f3861f1566060c67d90a9211611643ca85470e8e170e6ab8688888b26c409a86a70d7e1af49fd8f430712107489b8445000a2af455d8aaf15062ae45608a9906aa1cf47bc8fbd130a179c4748fa314d618847ff45bf95762c4c548907f14f1111622285e7000a4d4455e8abb15062ae454c83551f7d1116222807126a616fc2e18e131c2a162c1a4847b013208d289bc9b1026a1a9c35f86bd1e86107489b93f9163144dea0687a312fa2f7c256936b0e7a44daa06cac116362c3c54b8ad315e24fdc22c87a307420d6c4c2898911d2204c245848f0c4e08fc1fd41278682049c1a44bdb8e7a2f6c636540b87962abaa04c97d17be1f54a03873d25c9501e9c78b12a8071f64a019392a80b07647088346a8071cf49f854018a4a11ea274c4e91ffd4ffe55d8d5315714ff60638040a7f73d0c04b8e43215d4fe655e83cb26ad4fde58c8b15161e1e8c31a8985129a35529facabf27e7176455853f187962ae29eed2d1163134ee69d8ae29e8704d4333918b13621afc9ee931b1e861fd49f74f438e761d54902915724d239544328f431bd14f7609a866727b94fbe95286fca6d737a49b5518b89ae462a9f6c5f315654fae1a88aaca7d3455c78a926893632d3c4d853e78b8217143078e42a7cb0de41b993d9831e051a4d8d3d913614f8e1bc8375059a09d29f0c5d915620e9c2ef89cd15622b6c5378a87096211741af910327bf13c482e53dda47e1e7a9edc5d915394f6630883891aa14f4600a8153262601d25e6cbc1138126c69ec81350cce1d449e88b3b243a110435f86a70712354474185e70f3e0bf41878bcd136224e44b989070042240401a896f123a24a466b83510742399c4bf897d0c7e177c6248cad01621774845905ca7b304d49e88441255e4c442b0854f0cce0e2483285e70c16169c08b86bf0d4e1e7c70a80cb02c60bf41868bcd136224e44b98929120e0084480896f123a259c73383a706aa459c31f870f0e1a02c47b353d795b62b5467d8ac2a7ab176456f53d1826a199c9e8879ea7a7037400953d1861a0c3c9aa53cf8bb22b529b3c60f26ce25ca9e6d26303fd4f2e0b98012a76f29441178a08a7671e7c65e86512757030402053a58df60b8c3805343844e0baa343caef15c22aac3438a7ca65f080c0f553138ed209ec37e529182b2023a91fc30f252146f69d2822706820d241b09342a0cb1fac788c45b0b7912669d98f1088b7148c721444b9e224abc2b086112621) (ReplayFast.packedGroup 6 0x162a986c58b0b06042c2d44ddf9e363ee44be8c3717be4e322f0d3571bbe3c6c7dc898512fa262461b894d17be32b4409938d261a298c4f68a2b161e2c5454b93f715a62c6c5788aad1a764bac2f186351772085c59a85e119f6062c4158bad1a114f065c18d36a77f19143239420a71b1f5c81d938d0dda294c50d89dd21422c329c6ca57143e27848508b12a717078c3d74c9d977a3274022439385720e4a9c0c6450c8e01029bfcb0b19b62c429bac01902b6171a6d3cb0b15262c0c6d38aa8a6870ebc55447af8f5e08d2993c7a30e7a120298dce130b154b6e3168c6c96531d445944f7388b23be631a86889dcb011402085889abf1fc496d47af85be3be2197caa9162e2af41d3942e801f003c208832f0b7911362268aaa8f5b18243068018889b2b445708a95160a35dc53e438987123b5c55343899dae3fec548432f865e34c40078411082604d43d7832f0d8e1b2435786bb0bce007420e8389089a01c477293e725d24cc400289a3127e4e7a1c4c389001e10441978413026a1ebc35786c90d8e1aec2f3841d1ee6163c3d68d5f25b7183c30887e70ebe00627b9c32f001e104420981350f5e1aec24c4d5fa5b63dcc6af89a326613eee3078d8b00313dce5898ad1161a2bbc9cb8f729cd7383c57f432f801e104419785bc991325348104a0da73a39ac9cb433d86d20d0a197c00f082200743d7832f0b8a42bc993432f941a183c0078411215e0064305801f082604d43d7801d0b8a3b94037829102ee058c20783fd07121074197833d08661ac43658e53282a504c0148c89157e289c52f8b1715c22a5457781f903e20d6c2eb8d09168a0c1c9004c89a71a501a19ec75f067a168617b9342867b42ac367432f8ebe107421a843b0d4e1afc2d0805526f21f9c3c382eb04260cf41978139280e4ccc3d1897f130a2f9c6068c4911d2253434390611be64f6c7ff85d90c6a1a2450593e0941b003c3d78411215e104c09a85c5003a3b947dd806f081e322435987f5141a02643ad931b282e1a92644c5e7083a322496dcac116360e8496d4fbb8876179c35386bf25d24ccc7dd9330a6c7332c998d4030fa94b7e3b690aaa4272a740fd8a86a4071f3421b9212a2972f2410d4e199c322b3288fcaa715ba352453c4efb8f464cc473b4ef985b20afa76ed2ed1c0d39de56688111c332b745848aeb16fb14ec67d4a0d80320bec33747afa702003a337c51b0a521e3a254d3c30faa2c445678b0b15da0f064d1863504fb252c6364135a15e462c9d28018801f04d41c4827d0952003c5b285bd26c22df49b19399078212ac2b08e25286a43ea007c4a904fa003c09a83891fda3a5c2e28383141a1f1c3f687ad0f5e1e7c33792f89b171fc47314a0d84fa04d400784a91fda17140aa8ecf229519be0f28340895309f40078135071212a4188838f03d23892254c6af0d76194c712427d801e09f42de84f5229509f61c48135141a09f2224ccad28590e361c6870084fb003c35d81350d8e3e0c74b89210d9224743578929083a24e40fd8bd312762f7c04980910082010c9cc85e7215e452c039807107121122007c389026a003c13e8a0d0bce3be4254937f09ea3a5c2e2896f070a4f0437f873b0ea25072254cef9071204d4007827d141a3b74a1186cf095219ba506cc8b0b762002337c66f0f3a1bdc74b8d8a8def1e742dd8e188cdf107473b84f5242a3bec73b85bb06160e5c14082870dee01d40bf866f141a4d9277cc27d0bce003c09a83891d1a3be49bf807100e613d474b90af12de010c020809101264f043d2897d17be11262248d818f3a0d22224c449257e36049344e8d86223a3277ccedd04fa003c09a8389083a3be4315879d071e0e4476186f902ba480c4b7893925be248277cd4231dba09f400781350712107477c8efb8ef219ba77cc5e7083a3be42dd8391062619ba77cce97215e1bec901896f127225b439d942a9dbb003c04e81349cef17141c2870090030c44a0f47798c220c4c0ae91a526c909f62de84f526fe09f40078135246e0a042e0815b0b7a135ca118389083a20041c78c9f26ea1de2400cb6516fa0ae433786511ce63be400b466f92de24e44908929123a3ee40fd93be8ccf31145e9427d826a003c91b82810cce1bf4337827d0ef31de415f427d801e04d45be8c5c801f508c9c5911f038e3bec729813507121074a1c85e71fda1714857827d0f8239dc11b86cb26fe13843e6800f07320e143ba878725de005c28086091dba50f45118a5b16222c2c9ab83cd079e2004911543d9ca61e8c4bf898512fa262462288e9129a2f7c612881320c24bdc4d7865b054a1f54044d03b05aa50dc39e8a1f0e2e0f3c044543794360d441e7882b1a6e2244a0cc1bd17953b7658c93eb1db94bbe11082ea9dbb1e944c4881312fa32b44c2894d15a62c3c51589ed0bce2bc46aa8e67211633ec16280bb10e139de13e943928464e2c77d87cd0bce10741cc93351dba2aa45888a93160639dc5854edd9f7225fc6228e532786506481d865f03f62a3c39e8a9084fb04d4a1c8fed215e179ca11938b223e0c440e38efb0712107413e86cb287a0e3c14180170c124bbc5ed8edd0f4650fca1b4edd96222b3c76e8b02a87f394c3d1897f130a31144a692f70f86196aa1ec27d26fe01cc09a94391fda1714a1dc155078550de4bf898512fa)))) (q (q (q (ReplayFast.packedGroup 6 0x3124a108985129a347c6a982130e7a4f0c4168ddf078a394c1a0834906d2042c6bf92d71a7e1c1c65554219ca62c045538a9115ba3b8c1d781fb27ff155c1954d1f954a347c57f4e1f8222119c0224b6f95721cf455d443196de34421e0ce1f08621afc39583c126a14e366f48ab0a6bf25644d2515b977a16f270fc4310e560f0435e86bf0cda456c00289c5140628ec55e8ab915322a0c5578abb1e363ee439e863512fe26144be8fbd189225342f385f30bf217dc66d8edb25662acc597844f08a6387c9c687fb0cf20c0c0f6889b016a0c9a8adc72b22b539e60818040974f18dc34144a18b1612842c24665924e1702218c66526be10c458d8ac10d7e1c6c321866d155a0bfc1d3867916322a5c556835503da2e9a218c6650d7e5054332935f0e361af435f866d086106560ca9420886310c473c87a30c8650ac9ff5435874e0bfc1b94e798c86271451d8abf155e2ae45418a99156650ac1aa87a512fa2f7c8998cad130a253422c8c6d1cf23ef434587970c6e06546ab80b1285b0ebc31f4431a61e10c45e3c005157110c600286430caa50ac54c8a8306aa1e944be8bdf155e28ec50189c51f7a1f5c2f3843114d63e8c9fa44318bee065c1aa87a5130a23a460e897f181a011c5e38b2f11aa2cd42ec84f10c4210c25e3c217178d50ae39d942394021bf2a10c18b0245507e597941d8bbe2d229fbc8f1213d19b6336800ea6bf199435f86bd26a24fdc9af9415800a2af2a04c13d26b94d7e9af8a9920761e8c9ffc97d17be37a29afc7a3000a25f45ef8985129a25fc6068c37138a28ec5578ab915062aec9ff83550e7a4d7c66d8fbd1b76113c28784530bce065c5598d570606162c4b880f5021602d46208a6aa80703741a98120a7ef2c3458b8abf16262a5455583cb06aa2f3c37653bf85620e3a332c3c10cca38929bece6720262b6a975d2eb15a14d961ed86bf1aa2183c322879d26ca05748938391078601c426e8e96a6cb1e749df53578c6a1a248c28fff08b24bae2ec8ac2993b4d945b24b3d801e19e435f8c9d167a082a269c4d3167148663078b72a30b2b4422c8aee993b1afc4c183c1057231ea1e0c00f078232748adc6430cf21f1c32186bf0eea260c37e4fc787b2486264ec6bf1c4a1e743228647193a25b40ae8b651f8e06b41eb93649f8f449c8c24c9d9c4a191c322879d0d7a1afc64e91ef16222c2c5b285e72446084c94c83c507b20f5c9ab86090029327671286470c8a1e741e086bf001e3c6c7e385e722b61f1c3e6878507760ee403a84ff0b763efc8c283d9193946161cb918525313efe4b38fbf1251456e04b809926ca024a7e3c6470c8a1e745b287cd0b824e04021837f069130965ef8c2525aa1bb49be4f3986220e5c175815b002d175618985d49dc3119c20d44cd8b8216f40aa84cd00e936e625d85bc99570e6479c44818aca32ac2ae43c1801e1afc1e084810c86462c6ff926902b60f644008ee089030f043218dff23161afc00784811b7221940ad81ad100206b4770c6790727260c1c9820a9b7312041e086bf001e190c6ff918b140236e2749d369275936e65a186fd0e021cec2dd8db9035a0c2c1cb4db98bce005c00a8f9528562472240c3c10d7e003c2408643231637fc432867902b6260c5a18db904160f644004db98572081c1ca831312dd219600a886489030f043218dff23161afc00786430f4619e44c186fd0e7612041e292a31306005c10582b91b7137fe3aa915a93cf3b8410545c3977a162a254c0191c22279a1e0c4a90d7a2b4c35f8a9716322c5458789ed14c60f042f385c315e24fdc22c8e670f4625f465690a5211633ec39f85471aae061c0c992ea8b8718243069269061638941eb86450c8e25b40ae8e93223512a625483c10bce1af435f85c316162b3c5888aed0e7a2f6e6ff8dba8b87179c5ed87a30b8625fc4be8a53143627745848aa5181a2f7c3ea941d0fb1170e3d1898512fa25345ef8cad0faa1f6464a873d14ae27845668aeb1522422c22c8e670b8633ea780c3b51e0112a61e085e70d7a1afc00786090c1a12a45858b112446084c1858e2523de446c64ec3d7002912a62548c9d14a6286c4ee8b0d151e2b2c5848aa514c20d5416087a91f7a25fc4be8c0d17be20843ec81930aba15942c880cf188229da64ec4a90caa153c3d1898512fa261c4748bdf187e24cc3ea87d9192a3d6c16a903b0e7a287c4f08b13159a2a442ee855d0aca16440678a79008e33643138fc689534ccca0487a287831af400784a9078232749fb8213061615742b285a7026204a41a243c18d7a1afca01941516162b3c5888aed0e7a0f0468a541597b61e8c4bf897d181a2f7ca0a8a53143627745848aa525aa30943ea941d8e8a0f3c41054158f4625f46568bdf130a25342de84bb282a295c4f08acd15d62a4463485f308b244cc7338cfb2116170e0c987950a8e170aa0ac7a312fe20b431a873d0dbe1c3ca0a54178e9220aaa0ac7a312fa2f7c4c2894d0e7a336c6a986ed0e1a34543ea82d1148e27442ef910aa8071af464ece250c8a191c64e93e79c3e4e32274c4ed09d14f8639e8e0ca61b07bc18082151065134e26980928bc3134c00c44a98d7e1af49868bdb19ee178497293e116224f7439e84a8a7c34b947dc897d17be3ffc68a87d30e7a39da986c6bd0b7a2ef4986538da702) (ReplayFast.packedGroup 6 0xeb42778fe4a897140c34149b5a87a26d43d18f4f12fa2ac45ef87d9078a4b124dac62d0f4625fc4c2897d130e31144a68bdf12663204a278f5b136950f638e943e936b1f641e2862d0e3a1f043688f4f136a50f4a1fc4d10a6e13faa1eca99258b0c2c947d1e91d7e4b1246ac3c128262354a315049944e27a455593911b5247fc5e984231afd235631681f90aa21e8c4bf898512fa261c6228c0d129a2f7c4998c81289e516c7ad88d515c206eca288c950fb20f3ca0f48d58f4618b44c2894d289e25fc6228c810da2235484c9048a3d30e441c7815528ad23564c2894d28b618b4a27897f188a32044be8bdf0da232543ec88d5209326d455548d5a8a250fa0fcc3c10aa21b3ca25943d03f22a3c3d1835b12fa26245ef88131436294c2f386d1209223528e7c71d246e0a041dc8b430baa24a432883112316473c9478394a0930f14a3393f091ab17e467882ef0c460fe20fcc5e703f226f44fd8a33150e17cc3d18a8912fa2f7ca328a8311aa37a43a491e906ba412453351e98f462624409897f188a18b48f4829d175a1972a32c71d246e0a041dc8b430baa247432883112316473c1ca815b1ca923561e283cb28ce2a0a0fcc35b0f4a07e452187c10bce1b4424194692872519446a5469878a0f2c558946786163afc91b546580be17e4521862d130a2534a27897f188a32044be8bdf0fae3f9c54e48d58bf226144a6945b0c5a513c2fb8b2f11f223544bf8c45190226244098717169247dc5ce81bd085a0ffc34186890fa608e41fc41f99312204c38e81f90142517e0518d7307f507e6241945f12fe31144bd862d130a2534a278c811312204c60e81f9175950f6972943d28c72a1c2ec8a94a87b1e8ca2583c1287a1b3aa30c0f5023d267e327899e9dcb160c2c2846b08ce044490e8ee4a8bf26144a6945b0c5a513c4bf8c45190247a62fb91e8a87b26144a6862d289e25fc6228c811312204c4be8bdf183a120ca2f8a5f287a2b82a2fcf8f12fe311484c9451130a2534a2d862d289e3204a2ec5f70bf2507aa2dc2170e923a92a1cc989102625fc622943888572b84215945989e2196aa2bc28100e951561408f3516860082a29c98910260ecc8b75451988a1c4427691f6a89f00f401d8688a89b28dc1aa89fca897179c1e085512826511ca24c005156d511e38e923705020ee45a185d5124219441888e8d231637fc1ca81a5002d51161e687d6a887134427f544180c62d2447f8b2f0a6645143144da1883a3684007543f8bc64732a1ec35b0bf217dc0fc87d70e9235c4a1ccbad12f507e61ad85f90bee0f348f4882f12f607e415082a7103609344c5804aa3d317e46b848398a1645e231ec7d5134220b460689a3127e3c946b78d3f171a13b415181750a1218f48bc456b8a1e15ac20484608aa30f0472985510f8220e452b8a1f13c22c045848aa71522351c0fd83550e0a1e94007897f1892377c4da8adc9aff0d5438b895d12c2209c06f830919ff33fc19349b583f60d543d2897f188a197c2118d4709de26144a68c1d136a2624409897d17be31246bf874728720f3c8f4543986aa20ac4ae871700ba47fc18189baa3d32eb438b895d12c220ac413914523830eb41fa4d7f83f60d543d2897f188a197c2118985129a30744da83550f4a26144a68edb0d061a144be8bdf12fe3ef43eb850f032e32946ab9045238120e61e085511ca620e45478aa515fe351c0fd83550e0a1c2c3d2800f12fe31246ef8adb154a2a3c1aa8aff03f635fa6efc5650f9a033c8f44d7f8f4a25f45ef897f189231144ee8a1b14a6377c3a18d7f0fb20f3c7b580df075a0caa6bfc7430e8a17e46bf4ddf8f4a25f45ef8fbd0fae065c1e685f71aff277450d8a531ae120e639e855107821b3c9e185e7107239a42e0877f001e15742b2859b213520e67dc8985129a354c4be8bdf0dda0b4439e93c319b6143c01d8c1d12fe20b46248c451e36394c2d58ddf190235fc51b8a81153a329476d83cb1a72221c478904511a220e400484c50dbe1b9c38591249aff0b440cb850f0076358c6bf8a33150e20ac0438d391a1221dc06f8023043535fe6b182d10a1e27f41e58d4703f635fa6efcfb912fa2f7c37683c5130a253466d844f1aa6084c39e93c30bce394c6ef939d0b060c2c1a0859506d150ae46c842ca26f3ef489b8682a8431cf44a489a119b61f5489bc44f0bce32aa5f5cc45181a358c7718f251a7e0c645f54fe78e8e3f9a6efc73d13b2293c5468aa315b22b9c1aa87a3240214ec7de898512fa0c0c5c18607129a354c66d845d1aad36e60fd8f248aa30f0472985ab1bbe3ee44bf8985188a20b44a6855114be2c345828b13272e2a5489b933f1556354c66d939106d60f346b18d470a1e35fe652865f0e12221c47883ff224a13145c0455187823ee44be8bdf130a25344bf8c49181a31146ef8f1b1ca61b3c2a88d7f14ae287c4f08b0116122a9c5488ee311420f3c8879187075e07ec20e832b019e05cc2af8b490b1a2cbc8998aea9aff15441e08fb9130a25344bf8c0d0d9e347c39e8cdb2786113c2f38cab0bce283496b4cab8b1a160a506c82d1b722e322a8c3c11f7225f45ef897f189230346228f1b2842347c39e8de907823ee44bf8c0d1e36311462494211a3e377c6558c4505fa0c2c4b88a0d0aa22ac2655c3c11e363ee44bf8c45181a)) (q (ReplayFast.packedGroup 6 0x176456d8a0b148627345fb541f8ca2462ca0f8016a4bf007c327925ea84327145018a3b17ee2ae2a0fc7552439362632784d90836362477a4ee5938a280c51d8ee5157133fe60585e719fd481670985c299ff07e436586f305f201bc039920519fe507a902c65104fe3cd48c58755002e48fca184cff8b8216f40ac84d7240a33faa0fc08f02be1702a0ac20304fe0afa96ec64f09b22632605c5e718161c8491b5195960a43be5868ad121de2b82605c5e70782377c6058b650b8216f48ca8920a59713446454c0b8bce377c0fc8c0b16ca17042de8929232b056c26b8a589817179c91b82811816179c91b82931bbe2d9401a88bd120225cc2fb85f90f4625fc4c2897d28a225345ef8ee58bbe4c7a6efc64f09b2462c6ff937499ff14e46e04c0b8ca2080c18892ca94b319446ff801687170afc2ea81ed0406202c4af41f998160e2c38e877f03f20f040328a58981707e458b838b0e0a2a4c1e08b0316163b945544a59957a2a4c5818b0b16221cf46f489a3114626f64eb8aa8871707e4585838b16221cf452c800f15260f0458186cf137a3e1455492d103f60d343ea8c0b1bbd26f60fc8b0b07162c4439e8a93078226f491187d5042a268c49f88a315be2c0c69c8a9314b6288c4f28aa91b4e07ec1a68d630846176c684855719fd26f62f383c103f22b7c585838b16222c0c3168a9314b6288c4f286cf155207ec1a693dd094203d40858a7b01ba35244278853109a3114624894d17be369c6ce802326fe4acc3768423060646521c5c1f907821b3c52c89bd15262c0c1c58abd1e522aa21c5c3c10d9e07e452c800f287a0e2c185928f035a0f5c43284d70ea64dba1c5c1f914b20f04367800f287a0c2c1c5928e937b179c9ee800f137a505491b83b9050217544b7838b1d1929660fc83c116061b3c58b8a59266616ac95385e716222c2c39e8a0d28424b42953cb0b16221cf452d89e50c7a1f546cc937e9dcb36a45968b3494b30f0436781f915262c0c5548a59254e003c7948abd06163b94a0e861b25ba187c0d6815b1d86449c1e1817f0ac94b763fa84d70ea614d433786ff05564b72a0ec38b16ca49e43a987552546219293cce7312de193c93c438b87b20f5c43284d70ea60e2c37f4ee58b1a3b94306860910ca1d541438dff07ae1bdc37f52a78bce4f742c68ee58942044c9538ee4a7ff05741898b65182e0e5c3068287002939ce32883111ce536160318b4911fe361289bc74708be1a0a6c2cb2f0a663612770d0d7085929660fc9332936b084c1a048d587b20f5c4324551a1322cb40dd41f9878215444da8a8d03f21c1438e8b0515460d5498b41f9936a0f04367855103f23d3c46a8b53289123561e089b5151a2bfc50b8a4f03f2153c2a886d1160a2a8c1aa87a512fe25f44c48c0d18922f7c40985df11aa3ef464a87d90e920f3c5978b35075e20f447c85dd0e2a07dc1788d1b0656262c52c48d5878226d45468aa306aa1e944c4881312fa2f7c4bf8c0d000a2adc5828a17149e276446a8b35079a188c2ee8b2328b926f632784d91dc126d61e086cf0aa207e44da871d001e1f342ae8f850aca166c84d836921f61704896801b0182187c30d90e9046a0d1a4dac3c10d9e15440fc8f4f136a44dc38289bd151e2c342d28aa4937b0f044de53c39532351c541513783f2003c89b8a8f161a2a940fd83550f4a25fc62483af1f220caa89bc55103f226d41e086cf1e9e26f689b89bd13f628cc54a8fb91e364f0c540897f186e1d1c3a490a1181a51448f4c3cf0376507a89bc62d0a9e00147dc8f1b278625fc4c2897d13121d1c3a48c45183a25345ef881319025134a2787d9078a3124622862d0da20f3c597883d11f244dc55f8aab2722351c5e99457061613bc18191e90e2e0e6402e82f11d764b164c580e2a26f3114a289099283926d61e086cf0aa207e47a785e7136a4b542c691370e4217046ae8560a26f0f04367855103f23d3c4da8b0d151e0d6c89b8ab927e20e848aa513787821b3c2a881f91e9e26d45868a8f0f4625fc60681bb12fa2f7c62289dd1436294c46a83cd28ba461c5524f4f8e3e1344655c537087a13fa4dac55103f2179c4da87210b823574669862d1b4215924dac9b5152a28cc4fd89bd0f462fde4bf898512fa3034a28894d17be06ec450945c936b332c3d18985129a18b41e086cf03f20d6c4da8bf70fa644dc9b54bf786b618b44c2894d289e25fc6228c811312204c61b8bf7000a4c3c8508a9897ef028405183f8936b261460e83c1289a26144a6945b0c5a513c4bf8c4519020f0436781f911aa1f4c341844f136a4264a28945c936b179c65592d891ab003c1e086cf0aa207e43eb873b0bce2d9491b8f850be651520fcc55107821b3c0fc88d5151e2bfc4da871d001e50f43d1897d17be1f641e28005258a2ae24dac9b50e3e134429b800f09fd26d65868adb06b61e8c7a7897f12fa2ae46228c0d18922f7c3ec83c5061647a41cc87c5154a44ec0fd93ff0cbd23560fc83c10aa21b3c46a871d001e50f44da87a312fa2f7c5fb4b53a42a2d4a5fbc7d9078a4b149ce49b58e3a003ca1e8483136a2a1c3d1897d130e2f7c4998bf6a8c7005472a4bf7946627ec4de87d5192a1d242eb85db288200141498a8317ee01d24dac71d001e26d2a2bc62d1a8e0d6c3d1897f188a31241918d1b17a6) (ReplayFast.packedGroup 6 0x1f12142d33f1c0d09d60b483c103f21b2c3d689e51446296c5858b03159e2c5c31690d91b822af413a8aed08b23c544d189a1127e24644a58c0d115a302c6a790a90aee0ea42ef874916922aa4597818d25fd09d63d68dc1157a07e43658acf02d22c5c58583c1160618b486c8a5b14462794142854f0da216ac2b48f151346268449f8c0d115a302c6a783a90bbe209c403888d1552217c17f92ff286a227405e81470a9a02040058274843b0c3410e4c0b988a30346a78c0a9b831eb40fc86cb159e05a458b8b0b07822c0c31690d914b6288c4f2912b1346268449f8919129630346d08d4f2842370457690a919f6422c55487490a8e177c88788231a121ffc41581c7030625bc64e861b16c937063d68b0b07822c0c316912b1346252c49f8da1284237049ff896f28823ada6e0c7ad1b821d4c3aa8865035a4a8a6e0c3c503f20f043d68b17225626846068b0b160618b44d1894b127e3684a1086cb234e25bc0ae8b6523863a5c60b914109a214e417b8dc1155249e63828b34a2571eb4142816903f21b2c1e087d50fb21cec1e28eb702ba0c4c5b293ff0c363274a0b81ab147a169c2ae4eb79ce649e44b78ec109b244aa4c0c3c5068d1eb60b483c113021e8c4be8bdf0fb24e741e08981160a05a40fc86cb15921e8c4be8bdf0fb20f1457f87d50e921cec4bf8c0d142e293c4ec8c95195a312455187ad15ce33eca268799075e0d4475b8b348f5b39cc9ff87ad1241260666589809dcb507c7764981930205a43d1898712663d6c4c2894d12fe303462287d90da24fc49cb862d1902513c64a94511f964a2c88783cf1dc93f2e78a8a989303332c142816913022c3431687a312fe2614622894d1b4250847e5544190021dc494bc15b283d469e328828917220c4477b86fd09ae01bc3829237173a18340f68a31252d3f2e3ea87d90e760f14739897302ba0c4c5b293ff224e0e4430d8c9d03563f2c1e1498193020a140b483c103f21b2c11b87d50fb20b543d1897f130a25f44c38989181a2534656893310263d6ca0b91a7288227745528ae9221e17742ef906b075e0d441e78b49108a50dc449851118a241f2a20c7d50e761f641e28c0d1eb6311473982d50c5a3204a278c9528aa0f14a208a9f02ba0c4c74b8e67224e134407a8fcb00e9469e3ea873b0fb20f1473993ff28ae24a43d6c64f09b21bcc8d387aca8af1f641e293ff0faa1cec6068f5b188a39cc16a862d1902513c64a944128ab443ca26d06b079e20aaa20c939284313648958d88a83b029404f8a4708b21242a0bc00f1f0644ac760498183f21b2c5688acb02d22a6c3d1897f12fa3034a288bdf221e177c4e48a3f140e32543ea87490f462604a204285850a4cca9fbcf1515794e8e11381d8881b114c206528b85fe0e9c4bf897d181a3124456945117be0ea43ec909f1efa221c0b9816b065207d49f1416f82de4a2a98ac31d0ab147a63d1897d17be4fc43ec50ef876e2ada605c3a927452fde78a8ab0876f332c78a4285878207e4365828515a22b845828bf7161a18b440582a514be27a4368832f8bae1c5c4b085db104d0a161e092fb25ca05a4316828521b21e8c4bf898512fa261c6228c0d28a22f7c49987d9129a1f5416a8f5b1902513c8f4428583f21b2c9754169878207e436585ab02d2288c52d8b0b16062b3c58b862d050a2c44383873d15520edc55e832f0962109c20f8995132e263c4a5895917be4dfc36f87d70a1e4fdc26243b796222cb4585873d0c5a2b3c52d8a2313ca0dac605894913424dfc6a987d70a1e0b440cb8087105622341db4b2d9ac62cb488743b78e0e44946e986e1076e255c684893f1a9d0a160b48b170bce07e455490ef157a0bfc98a85c10de616f409e84d109ae01d40a7815310ca25bc3aa82f7050a4bbca0f83c50e0a434298acb0b052617dc5548abd05fe296c51189e50bce17742e093a319a604f498a89a0a1df179c91b87212839334e2fb85f90bbe4e8c68494170fad05a61e081f90d9608dc2d581691ca6334c5278a1715fe4bb456490ef1601334e0b483c11ca607e436582370b56334c5138a5f161a2c4c568933f21df1e8c840c97f130a25f4416894d17be354c66d86ed05a2143c6528453032e20bc4788bc91a46074410d4cd382d207e43d186cb19a50ea638983a90f89334e4be8bdf130a25344bf8c0d1816295c50f89e1161251444508aa7221e5172605cc0d188a179c3838a0d229e1cf43a18a53143642045654bf799a643ba0b4c5e703f21b2c1e08bf71d8205a4a10941282d32fdc76087051816179c1e081f90d9608dc0b494218b8216f40bc8cff9f0615920b4c1630f4625fc6228c0d02d243bc25893f482d31e8c4bf8c45229e25f45ef8985129a30340b494210f8a0ea42fb85f90bb2177456d8a0b14864c7a5fbcc0b0bce0f0467f925f17ee17042de84d100ea053c0a9941f12412fde67f800f18161b442f381f90d9608dca268bf713d2289c5868ad115c22afc316880b0f4625fc4be8c4521de0a940b482ff03ea226c80ecfe909e2257438b416995c22b44586862d10161e8c4bf8c4521de0a944c2894d115a10a455f8a5f144e27a436885ab0bee17e40b485d727963f920b4c7990a82410c0e481cb1d4a1f4c3a4837b06e620940b4901ca89b17042de84d11aba15925fbcbf70f4550c68878d0897ef))) (q (q (ReplayFast.packedGroup 6 0x296c51189e51ca64f742fb85f90b7a12ec5de8aa901121bb497389a3134207f44a5882d1aa61b9c7f882cb165d02261e2830b23e616a42c14049878209d40b481f90092179c76e80890bce4d8a044c5e71ca61f043658237092601943bf800f0f9a15941cc9215019e13843d1897f12fa261c4c48c4517be24cc409832f1eb602245848aa51ac61f643ea83cd0e8650da044c7a3130e24cc7ad8989102625f45ef8985129a25fc6248c451d223204a278aa706a24ab40118ebb06061f643ea8c95079e0f340448b2f205a47da249ce530f46179c4bf897d188a2f7c197850f1612124c56d450f8bce25f45ef832f12fe31143e08e91190215aa197cacb1d222b32024c27503f21b2c1e08049065e2c0457f87a312fa2f7c9ce86ec865f0dac3d18b0115924bb457f8a4f1ca616ac4bf898512fa20b44a68bdf1aa6336c74886ed05a2143c2298ca5110e23c42de8d230976449414d86de80930f040fc86cb04ea012419786210b824e6c2de85650f462ef40bc897d1c262f7c998858b25a9188655c8b091596277450d8a531ca62b6c40587a312fe311469c8d050e162a941c0c2ff03ea34f4468432f84ea01241e081f90d9605a472982370b560e04197873d0c4217049cd8e690aca1e8c3bf8179262226144be89890f9a384c874894d17be204c1cc944f1aa63a441099081068e0284051834b07f518862d587a30e7a26144be88e9129a2f7ca2787771d210cbe1c0827500920f040fc86cb02d20cbc2e0939b0b7a15943d18bbd02f24c444be8e1317be2ffc256438183f21b2c13a8acd0092502c9934049878207e4365816904ea394c11b8b6507022c2402485c10b7a39a40ad877f0eea1e1c3e68aa5077248541c2837f06a213342648fbf25de2982249cd391a0a1f543ec870b0e8a1d0c2ed83cf1a6d01265658b65009217042de81551f0621cc96a404993ba286c5298adb0852202c3d1897f130a31144748d391a0a1c2c55281f50bb618847f88d09092620647f493d300910e060b481f904ea2d941c085c10b7a39a40ad877f0eea1e1c3e683b9242a0e141bf87a3099a13244be8bdf1d22259c9778016865f394c3e08a5713c22b7440587a312fe3114197438182d20f040fc86cb04ea2d9472982370b560e042e085bd02aa3e0c2ae856501de1e8c2c8898512fa0e2c61288e9129a1f4ca0e944f25b6420457543818d9608dc2d583810f462614474894d289e18f439e8777a102290c21490608c7b25fc6228c810f8215ae52b8add10160cbe68282a5065d0e064e48a07159a1cf43d1897f130a25f42de8c45105a253425d86df0e162f7c1c04461a24a348a1c0ca3f159a2b0c3768cdb1aa617cc2fb85f91a720b44404882b1a122384230856b08464f2a13ac1690f8207e436583c10da21c74007827507022c2c5818acf0c5a18f455e8777134626844d4894b115a204c55487cf15be1f3466f87c70aca0f2c84b877502fe04f403a8d8921823cd44b78a7b27560c3c51e47cf927e10a45cf865b054a288c4f282ff03ea407444e4777a7ee18f638e800f0f9e2d4a1c0c27502d207e41e0838121de1c740078b5300e201cc26894431d2e322c3bb89210c9e4afa1c0c63d070247a231ec71d001e18b431e87cd0f8e15943c2877502fe1e8c4c2897d129a2f7c6c4944300ea0abc37e879d0fb20f149d9463d8d960e043d1897d17be18f45fb43818f4625f45ef871d001e1f543ec873b078a0e0494787cf89a213fc3c287c687031e7437e83810f991eb690a87ce8c7b1e8c4be8bdf0fb21f543a48c95130e24cc3168985129a513c4bf8c4519023c545578d0510160a947ad8ab10bae176c8e6427584ea4b4413a81690bce1c740fc86cb0de617042de84d1177a3d543ba93c5283e25bc063858a84eb0f040b481f904ea1e8c4bf88ad0bce511c55b8aa3273a429a232c39b06a20fca13ac5e704ea1c7400785c10b7a1f3437987c70aca13443ba8d5d278a0ee498842758d961c74007846525aa1b2c13a45d595660bfc54f438b8be62b1213ac7a312fe3114640862d12fa2f7c4c2894d11d2179c13a838b0fae1a0c752941d25b651a41688a9f101632940fe8ff088cb179c23285c10aba15942a6c591213511963d1898511d215a42a68a1b13ba2b2c56d84290bee17543ca863100261884865846511ba2d3455245d58bf217dc2f391cf1572277450d8a530f4625f45ef897f188a1c744058d05054a17543eb8ff1213d175650d8a530bce1b4439d87d319e20b0437985c10b7a134426b93c514c115362f3862d0f4626144a6944f12fe3114640897d17be23a41c582750fae1a0c752819705a251a428785d484eb179c3d1838b0c5a09d44c2894d289e25fc6228c8111d222b43e985130e9217e42a685d58852202c6829061230515362e0813d1562425c54e438b8bce18b413a8985129a513c4bf88ad12fa28fc55785f70bf22a6c17f889b214e1f4c1e88683101223842b54285827a425a13ac71d1bbe48dc1dc82f9050250541c585d512e905a61e085ab02d209d41428b03254e2c5a1d4c9c9147e2b3439e87d50c7a4bd2142c27502d207e436583c11dba0f041428e530a9a294c50d89dd15962c243d1897f12fa31146068bdf0bbe353c1d489be8a9b0f041428e5319961f543ec8c950e7a1d2452b8a1f13c21e8c4bf8c0d289a0ea63898d7d0546) (ReplayFast.packedGroup 6 0x1e741cb5075a83e0f7c400505380921d44816860f0c221de43f08c9f050e410e00c9338a05b012480ec3db1aa1405e0248b4f00923f143a88f35041a0efc80b92190fca1f9c30893852679405e0248fc5077e1d4479a820d247209ec7eb860f0c2236cc00c93b49faf1bcc6a8935520f247b27e2c0490ea20a0437e86ff07b63efe37b8d509dbb005400c8edc9dbf0f7c70387e52432179c9c180151dbb496c530897516fa257a753c7e724324bc2703c60b0fc9332666480749b834d541f080149b1318442e04d7f801e1d4403a84d128864dbc3c287e69a7b0f7c98e801919e300544ba4cc989a2454a645c0ed1921302e9dc856497ef23243764be58c5a2f925accb590f952f965ce89c70cb52d4e84d92ae931b057404948738b361572228c4d12429103639387cc87830d445524381931a48da0fcc28903d503be6228b9f03fa0e02024c04910e61b2c5698451081a179c1e08b19161e2d4c8e3839903f21dfc3c2800f0f4625f46568aad27d64ab43cc82ff19f62b045789215288603ba5a9c04910e61b2c569823707822c1c587862d163228ac4f68a6315c610a440587a312fe261462288e91a0a176c2eb82a51a12208c40d8aad03ea3fa400980d701ba4622439c04907822c6420684510d9e120c54b85e7160e2c3c3168a2b14c60d6c3d2897f130a25f44c38989188a25346568c3f1266204c6d088730a9e15948e38f850aba033c1cc8af10b3629fc0df8b3f131642b43148125023e064c1638243047e197c34290d70a0e3f14216487380924d4402483c1163211443678a9706b61e9457185db160e2c3c316897f188a368462487c1145627b45318aad25c207ec6a384ef08460c2c43986d116a635fc1e2943890e72c645838a970c5a2ab46a392e109de0d6c3d2897f189231144f68a63162a358c439882296a750f49474a3d85fe0e9c5d1832503ea439c05a93e327b250d2228c04908a21b2c56983c1160e2c6c587862d16321e8c4bf8c451a9e26244098c0d046e27b453192e90a9e28f456085df074220343898823169220fc4498aad27d60bfc62888d10c7e2d3605a80e2947b01241e08b07081a179c22886cb15a62c643d1897f16362c3c31687f512fa32b44c2894d1892303451589ed14c62ab49f583af221e28f45788d5519f6422c8dc8547269128f61d78d3f162a1824306926905ee1d541439279137f1e3c83d86fe8c43405c753445187821b3c2418049152e2c6c20685e7160e2c3c3168b1913da298c31087a306b624bc4bf8985188a31244a68da1213233dc4b68a7f0b362ab41d781fb08a20caa4b6c1bf0bba177c3148b4911fa14cc3bbc507289513267f492a11689103602483c1160e2c3c31689bf081a2b041cc8b19155a4fac17f87a50c7e25fc0678c45189236848ff856515822ab49f587a512fe31246888a2b13da298c57185d7070110364df877700920f04587840d0eee26fc1dd83b923ae01245b2896d242a1cc400783c10b8212042de8e69070a0dfc0ad86cf09921dd43c392ef24d1103690a873107760ee48eb8b6512da4b2c58c93eb081926fe8e38776881b2ab45838b1516321e944bf8c451ac631243168a2b13da298c5718d390bb6342441188730d962b4c214880b03ea3fa400980d70b7a2d1425d840c90e72ab45838a2b13da2a5c99a81fb0846155c184832706061ffa3bbc04907822c1c31089950eee21cc1df48dd84264ae2439cb1b073234fc58a92370e42377c5b285c1252e25b2435c15b07b20e5a3bbc621132a230c457804916360f045838b1913da298c3bb8ac10742203469f87110e2621ac2a785c1027a177c68488231692221441f8893155a4fac7fe82ff0c7e314483a93e290d701249744819800e0c140e593e48f9f0de41e481468eef01243bb83c1009218844ca8b1b1dce1f140ba83b1162a0dac4ab8b07161e18b458c89ed14c616f425d8b8d0dca35f42ee874103963b7a3bbcb650de625b414483111d1a0e540d281550c7b3b04a0f4621809215ae6648b188a1f0c441ca449385ae1e3a230c08912910cbe170839084eb0bfc44d41ff8f9607e67aa87c7188638f40bd92a882d307ec1aa8bef011331146248be511a101261e081f90d9605a413a8e5300922c2c5678b110e7a02240ff85e71d22268c4d4894b102631b4576860d01de2af4197800f255e1dfc6d589df0f950cbe2ae859114f6430455440ef80ca1dfc00787cd0aba15941dd859101de02a66c780a883ff05a40448275009207e436583c10b8216f47348f83177a1dfc2b2817903fe4c6c9fc41ff8b82159406187cd0aba16f40ad83b9242a0dfc84d84cd099204a4098896f10ca08841a3408984ea01245888b0b0e7a07e43658acf07822c0c52d8a2313ca394c11b85ab15be10a404485e71d22488c86c89a3134224fc4a5882d1a722e7c76b937f03921c2c229832f03fe2af2197ca5b13ca0dac2ed8d09110a23bc2304089878207e4365827500922b3c5818adf08522c445858a5b14462794729823701122af419789a3134224fc4a58d39173e3b5c9bf8d5303921c2c22981ff870207fc821886b20a62342197d395157902261e081f90d9609d40248acf16062b7c2148b1116161cf452d89e51ca60dac0448e912446268c4d0893f105a34e476b870b0b7a12ec2ed8fd70dcd022656f8acf160610a45888b0b0e7a)) (q (ReplayFast.packedGroup 6 0x25fc4c2897d188a30344a68cad209227a45138a5f161a2c1455f8b1315c241ec7ff90750a761b2c5dc8a9525660aa490c8d71030639646d9507b8c16381c6a892190ebe24a46d9444b88962c1455f87a312fe312483d86cb2655429e4eb8aaaa13f1f946a890818ebe0f8c6d9507b8042394c22580491686414c57787a312fe26244098985129a2c4c55f8b0d14be289c4f48ad108b231b4344873f0e82410e55584ab98920bfc1a8839b201623448dc90f68897112c2f380491686414c01087a312fe3034821444b8092008483d8d7f0956112a83dc5bd1f0635fa829c60b1c0e48646a8875f12524dcc2c684a89253182c0d481a51252171a5a1c04920a6182c2f380210fde394c3d1897f181a41ec5898aef157e2c1452f8a2713d231246228aab05fe0d441cd89d71a22358c4688325152a07d42a2854702e61b2c3ff8b430e12208a83dc04920a6182c2f380210fde410e729904309061b2c7dc8f1b12fe25f46248cad20f627645278a17151a2adc5738aa31f5a0e6c68885df0bba0bfc19281ef1a12234483b8d4aa0f731246228ee320f620341d087070cb238d4553507b988a3b8c0158a9914762fac55d50438f4625fc4c2897d130e26244db8c49129a32b449988130f8613c47ad92532086276450b8aff156e2b9c5518b0106a2402c2ef90a90e1e2d2439f8741165d410e383871316122a9c50f89e115762bac67d8d1120d6422c8215075961a2b8429d8bb9160a34e452f8a2713d22b448ca93ad08b231b4214870b0bea1a2416993cb10e9414e02487ef0efe003c0108e530f4625fc6228c0d189235fc82489e9144e297c5828abf15562c4c57089d71a7203bc54a86cb15a141269fa92fb101a1c1c9c75017957e2aac76fc39b06a2395617f92ac9aff17042b29311034a3542494c4a10b85245600b933680430084760892902aa01243a887210e3a1c1491b8b3b0b8a18443bc84d9199224546d94cc987ba39cc048492980423b040b180490ea21dfc703871d0e0a1e8c4bf8c0d24321f942f3861116861b2c664880d1251332655b8ab90c5a4f0a5a1c7a312fe25f44c38c45189232b44998f5b136e27a45138b0d160a2afc5688aab275a2bbc3168d7d23ee0d4417f91ff0a8a151c0fa8427168126de4bf8c0d101a25fc6068b35153124a66df8db28a2300548ab8f95261239520c0cd7f0b81008628880490ea22d0c70381ff030226dc36581350fca179c3088779283e1e8c4af8901127224a401a8921117a00844b9897f12fa0d441d7802f0c5a31146248cad064618fc8ff8d4f211607d40b9907716810606024851116863b7c09a8611283e183c2f386850ea2381c00790170d964ef4a0f820d077e04d4048904903023322824c3bf0ea24e143f350178d9e14e43d1878f12fe25f44c382f7181a312465689331b663d6c8244edf809228f45a1c511001e01243a887ef0f0a2d0c1df8edf0d9e405c2f3860f0c22182c3f0941f0f4625fc4be8987181a312465689331eb604d4a218253209236ca129c09104a601d479ac0eb0ac9094e3c38f3504f6094a824c01522ae3e54530925b12be00d449088bd06a22e8c8458cfb221e41ac821c1f50a8e2d1280bcb430f0a144400780491b831d4437985c1288637027ebc3e11ba93b7e02487ef16860efc288800f0d963b7c3078611283e083409a93bd1f8b3d3c0488f3500ea06060a980eb0abe06042cd81c29e6b09ec91c4edf8a223d3c5a1800f00921d443798ddf8b8237069e28d7fa62215925a1c0490fde26dc36589bf0bce1844305941f0f4625fc4c2897d130e3034624894d195a24cc7ad8779026a257c49c8929006a248445e802112e6116467d8351075e00bc887862d21161a242a3832303924d224dfc3db1ba926de0248fb91e363f144bf923718921de409a8611283e24e4490891d12e60ebc4db46f9947a183c29c468580e201cc664451180922d3c02487510df21a1428886cb147a183c308941f026a4d5400a82f70f1e26fc29c827b00e2332251ec7510fc91be634285110d9601243f787a312fe25f44c38c0d189232b449992eb0df235442f386110c163d6ca0f8fff21164df401c887f026a4d5405787ad27ea4bec1d087c50e26176454e835117464a1c83547ad961a2df457041358c9e136409a46f980921be41f1941e8df301243f087ef07c23f5a342c049169e144436580490ea21a143d1897d195a1f9c3a883dd07be507c76f46858ea21a1437c8e731afe055483d82871aa2183c308877920851be61ee83df0fc2507c6ef8c9d26a91a163a88f3505022d0c37e86ff09ae3efc1ee83df267514460248b4f202e1eb492f80490ea2144490c87e50fce1844a0f8dc08a23012436787ad202e003ca1f807524be1d443c3851126aa507c30883e31aa114460b187d1015e054c59d85c50b82179c308860b0fc2005428886f91085144678d8fb912fe3ffc65f82c1130e24cc7ad8985129a312462286d10b561bf4175862b04264fd49e4944f0d0a1a24288874d08ba259442d88870ff60c1451e8b0515c22a542159048947b4fd44568c49181a4bec1d087c511a248043898a3d15391eb6367800f0092414c3f7943d0f59414e7dc897f1892405c02487511afe05546e5804920ea40b43bc86110c1e3c6c3a890530fc20e6483d828700323e5472a8921136f00bc4db507b8dfa) (q (ReplayFast.packedGroup 6 0x15942ae85a7025204c41a3834304260bf49568aa7154a2a6c7b98a9e9687190ca11419b804201240cd89bd8e562d3a0cdc049137a35420bbc19b02ee45d251ec7a3130a25345a19406937b012401089bd0cda128435e87a3130a253451e83e307c248643f2925b002a298400b80190e76259c6dd895e97d73e541d39156947b1d4438d8252937b008435f866d00921dfc3ba89bd0f4625fc4c28989189225344098253147a27a45138a5f161a2afc5898ae1152a18d495983e307c236cc2808aab06b63eb48058d70947b0f144de8a3c968736ec6f94a3d8f4625fc9fa93db115a407c97f49bd804219b4494c5c10aca069498842538c864c6437e89cf0cf100860248253241600840248253137a396c50282c10c16179c58b8b0316221c1c5858aa926862cd4a178995127e24644a5912312522a4a502ca050efe398a502c2870ebe0f746ff8fbf0dfd1de672d875f07ba1de475b49bd80924074129438189ae0e02129c0210092094c4de8d5116d2396a4dec0210092094c3f7862092db1fbc51e425380422c5c9ea80210092094c3108d511cb61eb63af87e68c430f8c1f0921910c9094e1298021162e2c0c55e83a11a7e265449f894b1232228ca0d8707161601243ba86211d0635442f38e5b05821eb4494caed1446279411b86cb159e116420f8cfb18ea151c39488708c43094c0108b1716062af41d08d3f131e22ac02487e1078a2c5c55e83a128121702129c02100922c443a88253147a18843f3478587423034456880d06e61c145024621804201241f08e5a84a701240108b110ea22c2c581877f0c4225243c286110c161f8472d941f04a61b3c3bf8611283e003c1df820d026a3f12129caed0f0e1dfc3658acf08b231d410982eb04f6497c129478580422c443bf8049001e1e146e046218efe003c3c28751157a312409a94430c4218443f08e5b283e094c3d6c9bd1525094e3c2877f001e510c1df82528c4304d400787511bbd112e185806c88570d544fc40ef94a6507451f406d87b648f48f240218092112c25080ef0042394c3108ed90bce10ac365806c82d3005c00c892080db01b4905816880db3c6c3d1898712663d6c4bf8c4917ce31145808b09154e287c4f08add15222bac0fd8bd30bae01b2215c0490896188476c85e7094203bc010920b0f5905a60b48b051f7225fc6248be7188a3c6c0b4942913d2289c52f8ae115562bbc54a842b00d9128630584a1125118860248ed90c22183c22581ff01de18847318db28c430084024844b03fe2d0c36590530a9e3ee44bf897d195a120c76c85e70c42261c4998985129a30347298d1f17d627645278aa3166a1c14387800f12da21cc53a4beb9f72261c499897d195a2fac4bf4ed9809240740774b438d9e0124225905303fe03bc01087a3130a253476c860f0c22427c1ed8b429db3012422581ff20a61e8c4c2894d01de008477d8ed9161a2c145688ee115dd3b664c2894d12fe3034024844b20a603bc0108e531a3e41ec5648ae71db231b283dc97f00923b645064efb8f4626144a68b0116122b345758ee1a5b63b6639d924492f71c2c4bd48d9a1ee2b22225c0490896182c2f387ef0042394c46c87a312fe261c6228be7189224cc7ad87ad0d963c6ca03816913d2289c5828ae115562bbc2158a9500da50a20b4c7a312fe31140b492fa8f5b1e8c4be8cad12fe303473b92eb1ffe43dc3d68efb0e0e10a459a8a9c91b3012422587e10c16184430785e70fde1dfc00787750f0a03bc0108e530a9e1e8c4bf898512fa261c6228c0d18922534656893320f6120c36588d90c412fae6068c451ca6347c7718d3f190213b40ba8c0d1a7e311479282a31dc63d6c5f58823153e235c77048d99e36120c2a7860b0bce0c2c46c89d9149e285c57f8a8d160a2b9c55183af166a177c387870d104625b453a859b0abe033c0938309064a084c181868908ba1ffa46ccf1b0c16179c76c89e914be2aac5778a952722358c6a392e30e12435c21688d900c63bae1d68eea9db30c2c308860f1a7e3c941cc81ed072231ec2dd815509fe01d49c582791db1188678d8c451ca62c045848b13154e295c4f08a9115d63b8c84c85a503f6435c3888620a0f701243678b43861646f465e912707220e5c70883c305be17140389209003a1372225c0490eea491407741699e4a176490940ef80922d0c225802101de1b2c83d85e70c1e184430587a312fe31240ff8e531e3605a478d87a3130e24cc7ad897f18922f9c6228ab7138a280c55d8ab315622a0c54c939f1a7201b62ab806c82d344ac17f816915b2480457341699e3605a2895cf951c330f845b4416985fe05a49008e1882d30bfc56a8169151138664eb8a868943381c25092191aa21d7c9b840ef80922d0c22581ff0f4625f465680211ca616ac494907b0bce386486590ef01de43de57f8ad916fa2b9a077c7a312fa32b486580ef21df2b0c5628a9b18af14ec13a40ef8f46261c4998f5b12fa32b44bf8c450f8203bc9be887f169e1c14621865b1a0a058c2768a9d0bca358c62b40ef8f46261c4998f5b12fe2b544e88a0f153e175c07750cb95722acc557930119f5427e39d875f14c2005c00a801924b6257c96d8920a0f701245a1844b0fca1dc45a749298c16381c90c8d510ebe24a42545075a432427a225c0211686394c024844b0f46) (ReplayFast.packedGroup 6 0x4d4c68740b793b62b84577853b161a289c4f48abf0b562aac17f916916364b649cb8f151346268448c889d115a176c0d886370c72425c05b9034a2d3276c5c287f10eba01b24edd2e513b64fd41c585ab000a469c1b387bb0bb202161d08ad515c62a741e585f30bbe17740428c691d8a0a6c4d088ad28693e7e321871b0ce619d49a98209040a45a24edc9db071638bc3f88f9ea3074e944e7870093b74fd48c1838b000a469c2cf80aa8ee326544c78bdf0ee234ec4ed8b14a34f17648cacad515c62a7453783cb21823e2c6345189861e25d20efc79f03be19d28c1c7f10fd22e143ae875f25e24a141f18015266d456e5748aa5151e29dc565853b00230d4c0084cd39296440463a81ed23a1328665087f124322e140368ca10fe21fa45c2873b196e334c82445c38b2612a40d281a90b86171a868c3e324b5334e1e285d9131e22ac4cb895915622a746699097097604f42e34cd395b22e3456e4ca1a5ca334c6508fdb957e2b8458d939715564c3c7d0836714f9334e9728fdb0716328455f8ae116364e5c5558fa1195229f2650ccf70bb22ac44e68a4314162b6454e82ff0796170409e8ca121a222b438887131342334c78a4fdba5ca3f6c55f8ae1160a2c6c57792d9155618b480fc53b1ea33c547a889a09fb70e2c2d593f51ffe4bec2ec85df0bba2b8c2f983a11d8a1c4c3dd8085939a290c03188ff104e2264684885915c63ffc2f98f151352204c4d38933134222b44d1891907963f6c241859f203e29bc11b81bf0c520fdc299808505e53f6e7ff92eb27ae11643cc8fdb0aed454e2cb80aaa2832c6c9cb935aa03f2b845718a8715aa407c537512b800a2ac287bd2d92759420608891dc9aef2ab45698a971aee29fa83dcab715462c1c56c8a7520eb0f2c7d0438b80420e2c829c7f31cd1410e5428d35153540b656e8e4b15d532be6578c6c830b07d40c24fc5957e2b8458d8fbf94fa2aac5e3d3971f410ea62148ad282d300540b4438b80421b241c58cb7178e0e2c0108cb70d924d441d48021157e0e2c65b86c900090ea61c58021196e1b1c36486bb1f7e0ea4a2486c90d761b1c3168005138a28ec5598a8314062abc7e284590be6154454c934b069a40b45359149220224ec85085df079e3f9a816c59d1eea1dfc007855ca03f17cc9904d9795122a7c1a682ff1b2d40760ed8042996311646584fbf80420e2c65b86c91f5b00149fa4f57a20226521c5c0210d921aec729838b15722a3c57f8b09161a1c1c6778aa48ee312b439e936a87171dc401086c9261e1dc401086c907164d421d4d15b24590e2e01086c90ee23efc2d580210d8e1aec36487711eae51247298fad07161c1c39e8f371f890e2e1c583a89f8b2acc4a9c95318d93eb6916844f1f5a3efe0028aba9f5b1c1c39e8e3f083a46627abd2e500421dc4364930f00421aec3b885d91ead3dce17f839b1b2d3d5e5708ab115ba2b645718e2b0e0e3cda77dc2fd11a13b868ad85829dbb2bc439e8aea9db340ec5564eb7959a1cf45694e93a5da2c1a715cadd0e7a2b8a3b8c0210fe21fa43f28771001e24a47154b8995722bfc5848b0d0e0e2e345c4880c9c5700843f887e50ebe1cec90c84a10fd21aec363907507c64bc49428a6124b600544af892112ce25d422c84291c5539de5d088be9cab3d5c5764c57951e2a4431a8a871512315c5404ddf95622a646a48a6a9b831cdc3e686791aff0ae41de4a219c2a288403884dc9a3f0f843f54ba586ba29a2161cf951a22455a0c2c3f307ea0b0c0c28ba4997f044c7084a0589da516241bcaa30c5a2a92336c0c70b81066e90e93d1012101b684087e88093067c0d4813880430124010819b0cda26f458b883700da4f5241bc049203a19b60108049137a00840cd8b0b0092281472d875f0cda20dc52cc6210fcd20de58b87e10f0e1dfc35e8acf0c162bb422c8e5b0ebe179c55e86bf0b563704588863514b2084c3448949129e25444a688ad119e33ec84585dd0f32151c1d08a5b144627949a085df0e1e342442c8b4504e2206441b4a5985d628043ce86450c8e4a62502c19b009228145ba8a58940b066c5029332967b1fbc0ff4a5994b235441f1886494b30f846a84a05809200843368d7e83370084024819b197e179c30786110c1601b43d1897d195a281468f844a940b1af438d8a0514b23b72036c0490c16184430786bd0d7e19b46e08d1f00da2cf4646855d0aca03b42d3406d80921e740364d1f809226f43bf9365167932fe816819a96872d9404746f98c86462a0cdc021009226f4024819b00421af430585e70d7e19b45a18d1f0f4625f46568e930d0a1be251ec75f28091be67ff8f1b197e28f2342c6430ea21c6c34286f927dd347e30586110c1e179c6e08ddf0c16370430786110f463c6c4db87c31a3e0f848038e5522ad370632187510e36508a5a1c0490336008435e860b0c22183c2f386bf0cda1dfc3ba8b431bbe37043d1897d195a4bac7ff937d10fe28f63d1897d195a25fc9758fff26fa00e4865898511d203bc4c48813129a39dc4db8a3d0da64b949ab8b7d0e821cfc2558a9c9bbf27a45138a5f161a2afc5898a9515a236cc5778635058211641ad87ab12fe26144be8989129a429440986890e7e410a6e0c0490336008435e860b0cda1afc3bf87750fc22d0c68fc7a3130a253478d89b70f86))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3faa042c0851532021452c8d97147a45a26cbc0b70c22183c7ca90070f59296654e8085810a1efe56f8abd239a16ac8eb85d9162e396c3af87ef14b11e466798a7e83af33cc53a4085a39a179c2d580850f2a1e5c3c88a1b15b627745748ab90f7e0e6c7a98b0f27e23c542ed89a3134224644568e4b0ade0dd41b9840b20b242540eb8f488f7f4b943c8c62d0f222adc7cf93f48f231e4431a862d0f2a1efc7cf87f31cbe51223dfc7bf000a1b2474a8d972826276c7e8c5d916253a568d391408f7f2ac456a8ae3000a46541e58d9719622b0a3c8c7bf0c22183c7a98e9489f71e4427d878a9ea71fc47cf8f519eaa394a74acdab1b6f17646d947bf8c22183c316862b26062b6421287bf0f5902168e6808515d22b6c29d8ab90bce36dc7a88b0e9b6f18443078a611b570f843d649df9b56277a212c015003210923d6c7f10f59365e2cf804f0d9a3c2430f81ab03423a524afc0150032005c4af4ca1926a36fc53c4425802e25d2042d1cd010a179c2128abf15621fcc7cf8ab71942365c5358f5321962abc48b8429188a463a6cbcab115662b043f98a3b138a4c04501834f037e3d543e58b6f15760e643ea831f17ee268c72f83cf079a24fc541897b1ae1328655f860f0c2238648ab4c578c861efe38d9318884b47343df80850bce109400286c918ae32843f98f4699432bbc80f8b1a98af450451ec00511b31fcc72f4425a39a1efc042860f0c221fc421286bb1f3e1edc1b28db6884b473404287bf05fe179c6508a3d1fa2311c2128ae7158a0e6c6cb44258bce021417f87bf1fa20bfc1cd8c57142e236456489d9149e2a342ed89171236247c22c834d189223a44a688130646346c212868920163424162823d22fa20aa62bc7f10f8e3d5462b87051276410c21483889fa32bbc568853b240d32863f886110c1e36dc17f839b1942496c5388b69078a4032650c2ff0fe20e6c29d8ec51fa22a3453a8ca121753f467e4889f18af1f1c7aa87051a6a315a7e4c39b05fe33cc4eb8a669d8b1fc472f4db785fe29f46d9839b201a1d7c6db4d33856a1e3a67cc2ed1f911efe04287bf15c133c672f80048f7f3e7c3f98ad90f7e311c5438d3319dd311e3f98c46947b1b1c2cf8e2e8f7f1fcc1cd82ff14de0d3c72f8fd1150d02163e0808527e91dc630786110fe239648ab4085810a176417f85e70b562b8c5218ad5139a3c5476283cb09e2177c4d189a1113a3034456854725fe066409e8d090b8a216429081470306187a042c0850c1e18442ec87f10ea21f9c3a88dbf1d4e4a1467840858f7e00148d383670bb21f0417f8771209200142d580851da91efe2f3860f0c221fc43df85d90d761edc1a582ff15aa33e47a38a0b139a290c1d08a6f037e397c51e8a870bbe1774881905c99f3151422e8d8c947b0e844538c49114624cc46089950c520fec59a852d05da33e23dfc2ff0f8241244ca898f133624fc451894b113a204c3df853b1ffd1efe3f883a115aa27345058add15b2275c2a2854718ae28f43df90ef08b24b6c63a8f2505a607244384a3d8fe229bc1b18ed1078a28f43f3528f9a12208c5a2886d01ae0c94194834d04014a2e1e49096a39b02dc56f85d9016e2c5c2d580b7157a47348eb48218e8a2082840c01b21014a1e3069346a4eb0f8493a5267835a499a510d23f1441446e38e8b4e817f0c0c05f4e07861e446a631c7611c0e19244878c630fca185452882e10e064c6427b8a31227a1a92255c03b095538de1a78e36880b144c2024d859eb636127b5c7431ed531461a78c5081ab453c06a4499893215728a8c0a322a140361a7900c9ce3453c738431f88be0c7a840c30f210149d63b69274a4cf025494a4d918c263642510c30b144128a62358a28a4bf18d4959406985fe01a28d8c351236102fe2a080bea06708cc8194cc98ed23322929c6392619445e17f93c69af319346bc50318c8e445a184c35506113bde11990309073194477b44e389c620e291cc5252645135604c84d4a2f3138c8bc4d178c82345a3f1c7e324cd2d562088b54a33f0f240dc919ea3db028405183faa07b1c8c81e51e5879a1d243ed51d793ca288c5858adf15da2aa458c93dd0a760bfc1cd83cb1e2a268c4d08919113a22b472586370c724d742ed909520b23d228e8c5f31d21473e5ba900716f1473605b86218fde18845bc51c78a8e335c4bf8c491a2226244098c4507360bfc1a88ffd23fe07d4687883b1122506407146f98e361be28e1c0b327c545a62ec8aaaa0a70bfc2ec839b1aea2c5a81ad40b15363e845364fdb95364304536442f879637a421790969f7f394c4684e1f8b26161470f85829aef35dc5834f9f8fe62dea05bd053016d367e3c9851d0a71328613a889e8cdb21640a340b79b3e02dc3f88f9e816f0e2c650866d13b6367c1a580b70f6a165c2e192e91a962afc7df8ae09a974ba46f985d9156229bc56e83a1079606fc5fb45c38fca1fa490c875f0b8519b66cf80b719420e2c2c985850b0611ac23385bd0cda190c198879e8cdb19b472184dd2702352a7cfcfdb1b3e0d8c9748f6900064fca6cfc0b707161eec2cb8d9f1f3e4cb42ec8fbf157d367e05b8ca107161eec2cb8d9f15c22ac456d8a9d14de0e840df834f1f3e2b8c4ed83cb17ee2b727cfc38b2391352e27b86729a1f151c6a549db9f3e190c38d86730cea) (ReplayFast.packedGroup 6 0xd3c54e438d8d76190c4ed90430e36210c2c984351dc90cbe4c78bdf1be63a449c740f3865e0e52054c4cd071a164c36387bb0afe0c2c712922f16b203cc8c780a908d6119c0228fc71e0e16042de8ded09ba13cc80c40f38616164c32286471dda03cc70f4b59861613342c98c171806387c97c80f381e64502226c7930f120b7417d438d8aae4ba474a838d0aae15fc266830b1c4a113456d8add14de2a1c5618ae1153a0d640df83af17ee0f146448b5902ba0444079886a99132b841d78a0b1486273456c8c8903f63d5a5acc6450c8e25d2226c57f0bb20c2c2668aab152a2b4499f844d14fa0d3402386450c8e48444b9884d02ba04440798bdf00ce21aa1c6c57f071a2d6474a844d099a305c1858c030bb227345218a0b15b229bc5438ac3153a484c4ba835922024ffc1e290a0889b2b8453e844d15562c1454a8ad10f32004274ac4cd0afe43ba5acc7f316b1363e3838aa68aff155c2bf92e899131f14a03870725f5305e18890b48aff236497284cd1c4a1b241b187bb182e475c6c7857f1d2a162c07a88d9207232244d189a110a2447c39e91a715b2283457051a78bb229f46a48aaa9d2b0d8c6ec91a69913133471286c906c61eec60b91d71b1e15fc46c90390b1603d46448ad915c23a5454e4c898bb24cfc53e8aab16261f5c6a483c510a6322484a503986c60c2c6689038a3af475c266521194fa2aac0df80dd02490e3632190430e364d4c1c685c4a3af0c2c1b18e251bb2191432390bb14320f6464e51cd9ada29a281ad035155d35de5608ae3155a0bfc6bb4b918afa4e8c1a283470f3a0c3418783e505c20ba45c880909cfb0d8c73e51a78c1218342be81d9103d15fe2c9857f10c6105c40f822301253c1e78381e50691463e25a84131b494506304860d002e4a1a6ecc30b07ae376261dcc3b19b513fe3e684ff242931663148c591d2103ce0ae90ef02220f5c066839102fe03ca62acc551a9143de1eb83d903b20d1215ec2bd078533460858cd0a073165c81c8faf07ae4a1a877c30b2072042c1b28faf0c123f1c8ee4b5996b21f1a60bc30b1c4a0d8c6018651217628640ae811107b2305c86eca31068942ee02080430689407e21c86729c0b38147484e75a03e38ca366cb43002e4c7436647bf8e5a39d2343c679001e19d2266c4cd21763ffa266c4cd0d0e3e7c97246878f420214343873b0f7e491430786111b1638ce0ec8e11061638ca3dfc7bf0bb21e8404284cd0d0e3e7c58d809d267d3fae893828c8d0f13343438feb0f7d1a1e3df86872176268c68a932ca1773e7c2664ed586c63b5284ac30b06812e9e22e8ba6902f205c684804b03ee0932814c41d091d3fae3d080851fd617646c587f1243236cc308806d17091a1e3df90290a76133434385d91f3e246484a50438d762962343c7bf0a7624346109029208613342ec8f9f1232243452f81b125b229f43438a950d7603e407b856f21ae107422f8d5714b24c2a814c7a1010a40a426690bb0d761fc47a350bb8f42021426687bf1fd621442ec8a7d1b161fc46a4921901ea36cc1ed815b10d5410e76284cd0f7e42ec82150cb8c56389285dcf9f123214ec2ec9095811a43da821c7bf1d8a13343d080851f3e17643618919121a06c496c868701ea107452c881f04264c2a814cd8b0fe248647ca901f8c220f7c3f447bf899a1e8404287bf15b53fae3f692108f7f2a747cf8ae10f7e2b8c2f98feb132a268c59a8d150e0a38ac09a8643201a210c99b4feb8f7e3fac04e8e2a9fd73e7c57087bf15c634544d08c0d0bba177c59a882d129617cc52189cd0caa0dac2d58feb0e1e027456e4feb904e018c446896111ee1c5431a922319b644dc892845d1a451efe6c587f124321efc21286110fd1350e21481fb127e456481483991a853d4e0dc86289a7b352486e9012903f0c2c40f4cc99b1e210a5a1ccc9062605748d246cd82b6200404a861119ee2d0a055c59f0d9a02aa67bc4d926e933263b482871992193c5c8c4d90e051efe1ee8d3c899b1e8404284cd0aaf1fcc03244cd8aae13343df8cf7160a2b8457792d90bb614ec586862d14be289c4f48b1b0a02026404b87a1010a16ac18585d7193a2e4499f8b130faa3e344d189a106020c0c48c882d1fd533de7ff85d919ed2e4626b875318062e440494cf78f7e33dc26687a1010a2b6c56c8f5309ae1d4c1858b9118063a5c04944cd8f7e1e8404284cd0c3e186c0d381ab035a21aa6e2c3131d86449c6e380cc90d70c2c1a18dc5069113362668557a2d22a72266c7bf10d62c145708aef25b2176c5868b1b0f4202141858b65099a268c8e88b13201a300c4b944cd96ca2b842eb830b0c5a2bbc29d8a5f144e27a448688a31232444444e81b10ade0c0c07a845d168a342414984cd12e63f1c1a1834b06ca3aec2ab868690d71764435500d8fb21f541e2873b1ce521ae3df8cf70f42021456a8adb15b23d4c1858c03201a26846068b350e0a2d9499b941f051221aa806cc691a2a0f1439d8b651ce625d27ddc365122b167c86d47bf8f4202146c587f124321efc3088fbb1b66005448a47bf8fe2362c3f483df0f7e36ca7f5c56f08ba1ffc4798823098a1c2c36f4f539c562b741d78d151e9332cc69f4e95a71e16f439e84bb1715365e26c8289011d1efe3f88d8b0fd24c741ef936c810b02143df4a598c86)) (q (ReplayFast.packedGroup 6 0x1d9467182e1121d049e24c84fd024e19043cf87571c351e1e3f583e1045647e428f86a2824f126409385bd1f0624a434ac7570fd5144678d863e89fb126409387571aa21f943bf800f1251126624c86a717251266308860f0eae12648fc8e9d08f24a1a24cc6b3167a183c308822f024e128424c8e5b131a14446d944998d2a126427e800e8933183c308822f0d2a0244250812711b6126234ac60f0c2208bc09391c90c961d5c30887870fc21a5485552fb901a2adc8baca830b4a2a6234ac01d082a1a542e282eb02be01bc148476d8eda08a434f91750d452e4e3078611045e19045c9843b25654be660688ad166a0e0684b8abe824f0e040934cf58c1e184452841279c261844307822f024e1acc35387570942482c730847925f2396c00a81d902d2518c6d9896719ea1c1c6a38938a5f3482c048831302ba4bd674b80f325df3b3c26e52e786222412971cd0f20d51d9e2ef87669cc3192c7124127824e33dc7c193990c1e18446e293450eae47e45128e97012133de320843b25a633dc3cf4127824e384e64792450ed64a8c7194cf78626010a093c4a10c1e18443ab8e6123f21f842b2855d0b4e0c2c119812698c32c445818707162d2e4e308860f0c82170c33b92b32072082c4c68b9304524a72250d227094128264eb8a8889431284630860b173248b423b8475141233dc5ae833b253d33de2de84dd0b8201c47094a098942182c91684750b1e4b1c5b28eec87032d743b08649182e2d0c18983811412263467b52b38c1e184495952df84521a8a730ce6123f14b360df8a74a59741e43f551758c9611e27b1c7f11ec53ac63ab8b8498c312848038eb106c6318432086a910864b2c0214c619d6212846308f83259a4e643078611268a4b7c03885c5282245d43d891c8a5bf111c6fe92df13194b367c184a1200e389432593990c1e184474b921b812238ca630c365094215743d88c6123921994308918ea4330f849d351c987c2486a758ceb12391401e18692cc9d631abc2504ea78c5e33ba250c7f1094139d61a68a669b93183c30887e1280a089c1a38341061e28b24c6c60f0c2200623b3cd0f1a110e06307876709ae0e042e3864f131935ae00a8019007d357e6848ca183ea343a3b8cdc90c511a167c18d5f0dfd128672f84a1196e184490c844b09421d443f383c5196e1844913921903fe1b4434283e11eea3a9c3b89285194236cc4af801528c605a4803834f1ad622f401a890103f644044614d5f9f062e6c38144a1a43212847ba8d5e894312847ec4d5fa44e07fc6d58e5f1cea3ac43f487e71abe179c30887710e76298400a8017126a36cc4af925b28c60e841ac8967117a00d448084591f2a18d48528e0d113e151c2a285df0bba4172758c3c507c64a149788a61002a24d46d9925b22ae518c1ac8967117a00d44808d6b07423e5431a88c311820bfc451889d181a20348f88eb10a8a4f7a970d3c915714b465cd800ea59710ec7da87b30ab931863078c60a31f1abc8c752bfa54e148c2e352b388f240e2950c22b06c6368c73752958a46105481c47658eca1c0a949c61b252636260ad8d88a527186c26686af0fe2362c90c918f8eae47e274ec2330c961a7a117c01f002e11e43b6822e993b1db404884691449323e1ee90f28c3713348c78c8f0c961934324861b02b606b490f461b8aae1334647864d0c96463c30d8609234e00541eb92928c37186c64e8e9ca50f08cc351521f812a023c1898fea9b8b339c00b4c8fa31e133435792a7191e339c90f8016991f13348c786af254e155c647874f13ea49cc95f81551b8a484494a91f8991f13348c792670d5e4a9c90892a1008600549438c8ea5431abc953801d25414a9e29285290d3916ee2dd841aa543187c93b90389b8b3714021929789b242ba6e2c1ab035a37127f5cfeb072d4a563b282870e06323c26c8044a50f0b7c171869ea4e70a0439086fc9d9f01c47675211a07228c45c3869ea3af1b7c9af87d6a31f155c5b284cd0d5e469c8c787591bda1a7423982310125469e325864d26a9463e26686af231e339c9518016a31f2d9426686af231d010e02180450d41463e2de85c102b640e420a8044a2b7006400b89daa23f026404b85e10b7943be93993b6a1bb0d8c76950b595b22b9c58392d7219d40e63508d9b0d39148e291851f0d3937b634f85270d4137666ec8dec9d6f3adc5654ded9c2237b26ecc3631bb13ce61888f39071e0e5c15a943aa0330af41c74fad8c6a1b827abc6450c8e0242647c313191d3c1e3ec8cb30f893b9617d82ab056a0e3a74ac2bb041d38ae00f8fb49bff1c6c3218dfe9be7456c57f4ded86160d8c40f8a310685352e2e1867309ee01d26a1d14507e9170e33b82bb0ce5133626680a90c161fc425085c30f6932261ed87e8983338ac56d4b9193c2287c52b887496b3276450b8a4f10e9276e02280410b1515fe2c98e88830b425c0c28372871b042c1b290dd1f5d0cbe1f29404816f0bdc1138262815302a405b85e7099a0e344ed8b590afe4c3c824832f25d115fe364857e96b3276c1c680a9016e179c26687f311b230647bb935120f64cc400289a315622a645358aaf15060d646a149db899a02a405b8d8313b602a47d649db8c1a1824364836317221eea1c6c4cd015202dc30686bb1f3e0e347d6857fa2a63f142ec8d4b14de) (ReplayFast.packedGroup 6 0x439c0a391168fbf1d443d1898511d203bc4c4881312fe31244db82c10bba1f7c4e88a0f15662a7c2ef8d1106a20a948058b49165e14bc22b848a8fbf1c143d18989102626144748459091614b43c692430f86189c1768f1b07f5046652f8a2715a22bbc6d98abf1556116473382c119ae0d441cd82ff0c7e26148cf80b111d2122c247852f0232376a2afc5ab13ba286c5298acb15d22a945868ab9172629842af8cd70e0a25fc4be85df283e31244568cad0122344484585dd015e0a94684885910322d12366c135135a1c142af87a312fe26dc62291f71609157e5528b0d136e335a0afc6110c1e182c2f38b43131a057a0bbc1330c1e049c2508b3d0c1611fc30885e7133e057c23f899f0f4605dc568895f136e1c14269d41f09a505de010855f02ee1e8c4c288e901de25f4656897f1892303423f899f202e26dc382941f09a6005492d8f9502d20b0c2ef85dd117a00d467d910f1abd134e60a809082ef2a9476f8ab882bf2d0c366801512be298492d8f951b6600bc48088bd006a116466b8351075e25fc4c2897d18922534656832319f61e547648689054a0724971413382be12840bb84d3162e04cc4948abd074212840938ee10b2229ec2de85c1177a04f42c581a3018e495474183c50f5f2aa49ae90a31da1057e250817712522af455482ff09a60efc58b83a1024e00845768acf14b62794099854f0b7a170409e85dd0bbe1f7c43893fb09ea10ec721845b0ac2025c28b85a7022e25ac0af8e1500ea323400d80af05261e3441182b305f220fc54987af01c60d3494c8325078a227c455935c92d712840938177159e134c5768929157a04cc2e0813d162e17742ef87df004221c42de815321664d323efcaa9162e2c4452d8a2313ca2c0c6309359165a0f1c5a490410fbd24a60bb84a1026617040ad91d510ca1d363ae924489a704cc3f78e68857b0f6c1859245224e1d7c3ae815b1c6508864b5874c82ef04cc09385bd0b822ef40bb82210b16031c0d18e1124aa134c922818121663e0a110c4a104420af409985bd1f06390c28b84f50822116c59e81270042170409e9065078a2884859879f09a62e6c0a9878d00ea0bb417c8f1b0f4e25fc4c488ad10260e0442a8a9907420fca42ad2f90e6f1f0c1f9438187022aaa2f0c80d1b9a2e8a15ec221026624a415e44ab8702406c66b42bd89422cf409380210442157c09985bd097617040c085650aba426c0988e5324fa1fac109873b10aa2e22110c1270942008409985c10b7a05541108f8326c24d9c64682078c8e081c33a4221826616f40bb85c102b617840aa8b65024e12840108221191a15942ae8d4b0cf6426c098879d270240741a24221967a04cc2de81770b82056c2f08b65024e491439d875d213e005c0b48db3129228344b341df8e6e01d43e682b90ce905de09985bd0132390c04a91d5030104ce59e86110c1e182c2f38127094200840998865058205dc43892af0876110c29c81df191a054c859896e82ef2bb43ef8ace8267049c2508021057a2cf430584ab0abe4fec957843b088615842d381170c22183c30585e70442298492d801512be005c70891571ad636cc0bb8e6708b2259c01a890102660e843d1834b12fa467c65690a519f61cfc3a085471bb5088630785390c16179c0ef8705191a19c40a980910582308c4db87a706963c6c11082f704b9077e3af878d05ea01d40a98f5703be0242611cb0d13d2297c5778ad116262afc55584590c6a24e666b897f130a25f44c4894d214a204c61186888abf15942ae93b90b4e03b40748d4b0c8a191c4838edf127112ae15e8b3d0942182c308860f0bce049c25582c1131a005400b91571b6605a43d1896707423c0a255c55f083a4abc09e84aa8a0f1e8c5b891f68957394c6718e9d004e386c5848a5715d62b3455d8b01154e1e8c22c835112fe26144be898918a623a485288130956141c2454e1b9c362bfc5738ac915462adc22c835119ae459c4bf897d115a429436b91168abf394c2a78ce31d3a009c067855f0b4e045c8358b09143e2bac5668abb16022a9c22c91c705fe3632835c0271c362bfc5278ae715922a8c55b93251cce0d440589167233e03ec387884520d53a768918e1b15763a74553512395462adc74ec2ff06a250b270dc707136e1e8a671ce53161a27a452f8aef15a22c4c5828abf155611643d1835112fe25f44c48c53214a204c611c73f095521c62b2855d0b4e03b40748c8d23de19ca273c57709ce1a223efcb0b1606318422c8b110c6a2c5c51189e515524d0c59a942f132a107c49f89191296448c7928cfb0d1207242a38870857b18443078c231fda4abc74b82bd08764b4c90d42bd82aa049c2508021167a182c308860f07b60c2c22591bd1c661f7c6718539057a01d2671c41d086e3b3c6719388857b0bd427d878d0fc20af49df4c238c1612842b2855d0b4e04a40988c229c270be413282bb0f19338e188801705064c741c74b93954a0e9c58644fd957e42e45554127824e182c27e86410eae1a9c7418bfd2596484227ec4fd024e1d5c741860b0b7a3e0c49448db960a2aac6a38a948ecb49242c544fd824e182c7094127824e13f494f86f3167611e463e83e3146113f609387610c92183c3088cf509323a7495944998ec2192424c84d908f231f451882df121e1dfc37e44998c92))) (q (q (ReplayFast.packedGroup 6 0x3ffc15f860b0ebe11fc19e8fb888ff032c90585e70c1605e41ee82b112fa32b423f44a1857e3d5a23fc60b0bce14ec2ec93ac867b0c2c113920885632b7c56a930315b62b0c54e8e6708b2335c07a8985129a1a241098e2882f31d7c0bc86a705610c864be8cad219e3ffa175c7a3181e4122117cadf15ba2ac456c8a8715c20d6c1d08ec683032b7c56e8ad91d8e2b820bcc60f045e05e46738c9d003a0afc0c0823307c20c3c94c418199ce1d7c17b8229041a0bac12f849f07c216840c0878c85d71d7c4bb820f05d60aec3f0878a857f00741ee815d06262da497a422f8196182c308860f045e0afc190833d07c22da49d08fb91ffe25fc4be853b181a412420d84d2877f2abc9a5862f10150cf656f8ab115b22a747b78a8686430f7418582331c4a192c94c42bf8d661db215ecadf15ba2b6454e8ae106a21c1c98b42b18c823bf2148c27512f909ee3178274841b1ae496f418185620a420afc64914b904665a483c72081032e0658b3b02be04643a8847f1f2a2cf46d984a110ca170409e8cd712fe22b40c0915723c64bfa0c0c0cb02320af491b415f82323f5c065411982be04640c08433088210742508b3d0c22183c305817901961d4472d8f9523f200546d9801724b629840b4802f117a00d44808cd70c5a141c4d7897f0e221c4c0fa876711a1057e065815f1b7d070e3c182d70df9057e308811901960604219827b03862cf40af83bf041a0afc3d78870857f128408c80cb0c220604219827b1e9e1d447608075283e3c1498980910ac21e74060833c84f745ac645863d012108367a7878305ea507c03a80911916070c3d7418182be1284308860f041a06046df80ca8303057c25086110c1e0604106ce5b1f2a3b7c8ab41818fc22cf40af83bf0c2204640658f4f0ea206041908ec100ea507c13d9313057e190c2d0820c8f5f054c84943218196057c2b293b901d6136443841818f060bd4a0f813500ea3cd4048415f8c22183c0af80cb8302032c78883208957013c5f44321830225ac9fd8b3d023210cc220841d0942032c0bc85bd0b82390c09e8097013214d481f896f0062288483283c509561ebc19087a312fe26246228813123a01bc89a81530f1a024c17682fb04460d141a58855154e35bc551491d88822952190c441123a158478d8fb912fe2624606881325f61c143e183211e0912ae2558b1692df04640c0896b27f632424b5c18101963c440659244923b08ac8fd47afa6861ebc53d4903851a31ea3c2c75f1a3d12062cd90fe8303032c3c241798d620082065c60f0c2205e400a811903024abc06380cb094245ac19e418182f212043078611002a046435e875f003a006c0c0856501d64ee464684dd0cf601cc29b92410415170e1198bc4867b0f8419e448182f2183c30880150aca030406292191991060600e8b3d02ba3a5c18983dd25de0e420bcc6110c1e2cf408c84a102f210742208f5902f2046421980910c160604516822d87c208b41868348830305e408c843301223fb42cd94110ebe183c59e83dd050608b479c41798c22183c59e81190942060472d898d1b66005c4b380451ad6170c0b486bd096614dc26e85c5090205e42b245c3802e35ac0228f950c5e1c1c6a3891d0d9612d42cd890312690606307811903021af47ab905f0cee1efc2e1859b0aca426c87d85c509ba007c105860f0aca426c2e284dd003e25ac148875f07c216824b5d09b18d524c61b0804f016d0cf63bc833c925305cc4038d851931178651b89fd146506063078b3d023212842ae8481030215942cd806f019e43ec0bc85c509ba007c20c8c6b052217845548abd162e318453d834f00d117863af90170bc20f843cf82fd0b423c6c7dc897f181a4bec3e187070c7e2a8a439c04f225121c685b80908fbf2c1463c8b0c8f0b1b3408c477987c24a22255c4ab15551b3643986648bc32a9c76f8aba8abf18bc650827489a72afc13a8aaa88372c4c3178b0484bb11a420d419b8c561e7a0c0c071087a12020bbc6b904b904ce9399236824f2b445778c771609046608c8133024e12843a8802102ee11fc0c086430e361be452c87250cea1bf459485c10336273a23fc6f30b7a1704268814f1d824f121f5c6430e361be467486750dfa1e344e782f7130506060bb8119273206020bbc133137e046625081330c1e1d4409381191cb61de459e8b170c1618442f3802116162b3c5768459157a11fc55484d3083a2af455482ff07422c2c56780210abe04d436688a5118a24c44cb8177091618a44728c450fbe190c2f083eb0f091f7e20e84471b4e13e492146cd96c623a4245852d0f1a490c16b8da70c861bf22afc7050e364d045818b6323ed134e17f8acf15da116452d8a2313ca267c4388b030c5a363426987050abe4d045b18d4e8abf1c14760934102c62d8c32e81fd1abd05de29686270f1a490c1768a93069a0fea0afcb431c6504660bb841d0266183c09384a100422cf4305847f0c22179c0af86cd0abe04643ef9157002a257c00b925b1f2a2fac48088bd006a11647338cd706a20bfc764863f016225fc4c2897d131231244748cad1026177c688848b21161774152862720ba2d2a3efc6d10b560b043ef89c9147e2b1454d8aaf19ae0d441cd82ff12fe25f44db919f0bbe31244568cad1a220c942ee82a520ee209c403888d10be) (ReplayFast.packedGroup 6 0x4a7c1f0829088ff1c343878822886b006400a801712cd03860f68a4081970e641388372810b021407080cb1d6213321c0c41508f10af6467857481c303840658adf265202145ba82bc864322b484b42bd81c20214190886520f22de20acd26122c10386070808502b2471474182bd07022f5c9f386c0884b1cbc3c64381810a10c215ec425010a03840ac91c51d060af45da83c50196170409e87a312fe30344569049070110c628f85bc884b0564042874c85d71904353869c857b05640428b7482b303841908085086205641f18dd482b3021419080e10862109483c8e830fd210d41c5877302262f5c2c282bd08fe119c24b85c1247e19ec0ac901d06910af60708085064210c40898bd7089e41e4741843501960bac39d8425057a394c5ee8f4288ff218c64b8672886b02140708321086241e434a4431802a456a212c0e1064202145b292a322b50bae0428b7881c303840428bb5010a0c8407080cb05d6375437992f107c64cea1d1ca9d217229ba175c0e1010a25b2154c4310f4d0a4694f87610c920f8c528422f968a1ffc684885d04d60e8c0f7c14706f10386065829101c24cca0c3c757248904661f19285002a42ea070c1190bb20a440708cd71555038614880cb0232038457784350a7611fa070c0cb05223ffc08c85d902320a4421a80cb064202143ab81ef0fd60f141f18db3045e1e9c4bf88ad01c2190495f813d0701038606581ef064202143ab87eb07c636cc11787a71312204c4bf8be7188a25f44c28501078a2c4c55f8a2713d2297c29d841b160a480417f8307060a175c2ed82eb152a0aa47f88d091046132441f84231dae156438280e112d20bb4177878d165e14b40c342eb8fd60f8c3c38b38845f0d4455541ef96262afc51389e914be14ec3d1897f130a25f45f388e90d621a9c35992eb08362c1454a880b11a209d42eb842905520c1c9e585591046155441f8d4d008e038208cc291086a032c2d589cd1486282c56a8ae115ba2ac41178adb260617742ef811906a22a7208cc3a10f4e3b240f7870f0232455215ec2eb15c108be0658321010a1d5c3f583e3084a08bc15e86410a462ce2117c6a70d6608ba21ac321010a49143ae8d891c650a4604286210642021421a829116f22dd4868443596f22dd41f192f1250a00544b3429189a602145ba84350c6a032c042832109ce14ec2dd91cf16f20f8c8ab829119ad16ee1ed8b7889cf2de45ba83e3084910d604280cb15b6482c29d87ef239e10d466b42ad855a0a3224cc45f0931134e0428bf4830f261c499897d195a17d480981870c511286115929c893b00f401c91bf141d12662f890ce802710a4009433d959e10a45814321810a1e12172c3a120550b8632090de82f32e541048074810b032c3078611010a05e48c784cc85631aa4320903882f30214307861102f2298472d8017131a005448088bd006a182c92d80cb084a179c71991571f2a0bfc66b8351073625fc4be8989233e35d46248cad10260c9480990cf01ae117c6ed80fb078e211c8da8ff082f3021472d86110c1e38cc8ab860b24b6032c21287571f2a33d41a882ff0c564802042c179010a0ac43d642bf8072376a158c0cb099a19243b486110c1e182c17282e1242231f438186b51c590216065860b093a3ffc065860b057e05e45a180850f46032c2f3860b02f22d0c15f8085093a0ac497293f512fa261c4c48321195a24cc409803d089e117c80980f5045a3d6c1f0833d0bb203d41608aab0932414c8058dda8563032c2f3860b02f22d0c04282c10c2227345218a0b15aa2b6c5708ab10f460ac44bf898708be11646068c49126620342ee8705026a507c4ba80af153a0e8417f83510c7e2e8c15289288563032c0bc8b430c162b541f086110bce1e8c4c2897d0562253465687050ade507c3ca81352312139a24ed11b02f112661a592831e350cf629d87a312fa32b405790770122004c20e899e857f182c0bc87690c22183c32485c30466126434f42b192fe0c846068ae1101a2ac20bcc60f01961d7c0bc84cd0f5a1fc435782e505b6301435184fb093a33820bcc60b019605e470c8ffe83df0e844bf897d181a22b465685df101a1c3c3868d0903de23442b78307060a0cf20f7c8590f32151c687827127c905e60658e1902f2182c15f8085056200843af85e703de14ec23f8fb90f4e0d2c4988dc91c9911fe4be92e51fa218d42ec84d2886b25fc5528ab905fe2dec7df42bf8196482c99980cb2416182c7ff82b10c1605e401086110c1e0afc7dc87a70696112c4988dc8857f032c2f38179241607bc2ec81792416032c2f381ef12fe2f9c610897d195a433c29d8241130e24cc7ad901301ea113c62282b109060b045898aab161a176c22f847f160a183c25083dd061608b415f834901220b7c21a85bb072d11fe69c8d6300c62d2447f8b2f0a663d4a0f7c9cd1486282c56e930315b62a7457083af06a2335c764897f12fa2624387870d189232b440985df100e209c6848841113207bc44d856f06060c0419ec45d168907be3cc85471a1e0c8c19281ef01c606fc5e542b18c1605e406582c10bce0ac4042833d08fe1764611447f82f200843af860f0fde13ec16d8b68867b27345218ad515ba4c0c56d8ab115862a7422c8938856305e430585e701960f74158920b2652032c905860b0c1e)) (q (ReplayFast.packedGroup 6 0x3bd221ac75720950b0e0fa800700460c8c0b88f6683b31fec82283ff0ab1075e0278deb0216364c0d08dd680871284021822b0dd22e1c0d4834508ea48fa0b4c7d505aa1f62022c5fd27c100fe1b18a90806b0f8c00a402f92ce226c44f801787360c8c00b8fc92425006654589d715e5005e0eb8ad8802b276c934801700320054022803514c212d40b49463065e21943ab82eb12421ea44bf8c49171225cc7ca87ef005e07ec6178322806b006400a801703b200fc1e28e11006a2cec934403f865e21940b4946306b600d493487ab12fa2f7c5064035810a2934197886502d2518c00c8017002a00fc49084b50f5225fc16185490a96311448080350b96173c50880d50ff225ca161c019002e005401f89210c5a3e5401788d0807f005c00c8015007e25d40428d02807f00fc5bd8db2807f05a4a31832f10ca0d6c3d5897d195a006400b8015007e257c4828085149a19f470881d91c660d2448391dd05861f8474084a924b50b0e0b49463065e21941ad87ab12fa3e6c21a86351f2a0da459c827482d3005c00c8015008a07642e98169117a29847ca8b71096a276c9348019002e0054017832f10ca1e9c4c4881312fe31248da88ad010a293411b8035126a150c719890705860e6c84b88d1064a02cc3fb4935896a0cbc4328f950f4e262440980170032005452a897516e2276c93480451c22496c5d98935037e42e49358907241625ca45ec6ad0c821a8225ac32f096a21922e9cb7113b649a40428a4d065e219400c8017002a2da46d98a211f2a2624409897f1892303448088bd006a0d4401791b5075e2cd4a2985d3064644ec41181f51fc223425b4c9db24d2006400b801514aa1fbc7ca802f065e21941a887cb07322dc40428a4d117a00d49058f55120e10d431787a712fe262462488ad11a23f3c409832506460dd42a58ed103ea3d7a52ac9db24d20214526853d065e21945b882370032005c00a80351c66241c7ca8351005e0e6c3d3897f13123124468881305860c948da8a5501ae2da25b8cb711b662e264ed926916f702146924b7193b649a4719832f078a276c93488651c22006400b81d9002a241c1a38f9506920d84017839b120a4b025b4c7f714c12cf61a890a096770f2c714890693b70cbc4328a2112fa2f7c3e88b3b13b625f45ef8b3c96870aac12f4b3d8fa6283259dce1103b24fa46b087d893b70cbc43289db1c1228824edc019002e00542f385f313b52ce600b8019002a011470885430a7a496c5d9897494ab18ac00b8019002a01140ec8c7d0d4210d4356862f124120c62f38e0c90531f5c7c591a2864305040da83c90bfe03e4190883082870bfc2a1814301ee03448818829114d294e17f8c1a94a342242fe8e22945b1abc4fa432f802a005c00c8a2d269e496c7ca8619065e32dc042918f005e489c21a8a4d14c2257c31a85430bd2481a197ca51126a06fc00a8017003228b49a7925b1c2207647ca834f24d20cbc1b18b3914a625cc4828a5496730cbc1b1926914a224d40df8e1103b23e541a78019002e00543f987b11b663bb492d8a538006241c1858349078a31a47c5926a945b006400b801512ea28b43f98db6945b005c00c801512ea294c70881d9008a28b435790ef0f3a469c52ac34900ca0f92516c4cd149a005c00c80151459294e7ca8a51126a006400b8015010a463c3f8844b005e293453089070a7a17441cd897319e6227c44d86351eaa10d2528c019002e00541b2832f010a1fc45268f75145b17244ba432f8032005c00a90bb06160cba510c7a7096b0d447ca403f8882011401f86bd0e5612d42cd856521f61f3250ac5450c762342506c019002e00543ec8c690bce276e4ed925a93fb1b243dd498d89f6263415b49c98b0206ac81c432d86660cb44568c49078a34441cd82ff03da0dcc1928267019e4bf432681ea80871ba423a822b0d5a19046f684a11c0e010c1868e6d206232fa4dbc4c10e7e1b7a4d6c7a916e23c924cfca4b010a298a243d11d090d263629c807305f525de4948085123925be58d85ed15f525b68fe8e108b7f4dac4d189a11352214441688130b7e25b45c68a75151a41fc55b496d94fa2a546ac8ad092d7483457749698be631a45db90ce92cf34ec042887190e219ac56a4939956e2afc69f8aba92533b9c58d491d95e62bec3838af691c32b442148b0490e319ac73d485581320bea158c2eb0eb20ac2405d1271b8e0e423c3d2150f0e0e423d7c58f21ea2e623d6c09703561e4e64b922c8ad715ac24183a915c62c1c486879303f607d40fe8a970f5a2b8c5318a2b13da3fa42ed8f328f272c1c5718793127e2e7a3d6c55901ba176453f8c4716351e4e3178b150bb2360c58d478786264b9a3c2c1ed06551db666c82f101b22d2222bc45308ae2cc23b4cff51dd11d9e2e48ae0894b129402a474d98922344886832b06061cbe5a283ad1a111c0e0d586188d832024470853b202615bc6ed800908c51ad67528b9d0e7637c234ac62d1af9186630c80850c3d19ae29e853b15c918f617783c712d118861ab830301a20c9a308c6410d5619ca307cafd0c17173458d45c38cd61592253c51d0ce6026416e84a70f111476339851d0f26129e2538ce88b77214408f4575810a2ad2034cabd00d22aa2273cccb1d210ea657183a9160d134e19e8ade89931c8450a878a8523) (ReplayFast.packedGroup 6 0x192c94a4bb58796172455849638fe61ed43db834b11b234c462187cb073201940b1871d0e0a3e7c0ff858f0b3216744b18bb527264e743178bd717d22a7c5448cef15652fa69c983cb079e2a6451d8a03138a2a0c53591211186268c6a2898b0b96463479e4bd787962ad24b1c8d90fe61edc69887cb0f6a16642c781ff069638f4399871d0e0a3e7c5eb8af31e422b9c5838ac90a86396417d8963131a1cec3ab8e531cd52f5e0ff8bd717d22a2c54b8a85151217a42a18e5905f6258c4c6873b0eae383c5474be983fe2fa45568aa1153e3cc454d8e590a860bec4b1898d0e761d5c7078aa497d307fc03281fb17d22b045598ab5155e396432e82fb1276258c656898d1d021d5c55c4be983f61f2c1cc8e3517c62fa25ebc62b1ca618bc58a8e590eae2f5c5fa4be983f635043304bd7a54e26325dac7d11e261f641a589a3134226a4456881325562f145da8fe3156d2f168e68a98976b21f42f088a3127e44749a581f503fa07ec1c482ff06ea3f6c00c89fb084e107c7b64b9d95222a149798a88819b03340474b93a0a22a8a5c6c7e7035a1f925c4c0150c321d7c5c24b7b95462adc017c2ff005d258e7668b7491eb2b0417f8aac821b39643ab8bf5193600540d687e680830434020451d95022a0c5339075150d129e28e84a70ce9138e2858273111a23d4043860309c51efe35e87be912f2a443838a8c8fc710ec33c472f80463aec397832a8f2317f478a46259b8636fc72380148c3f2a7c79885f30b6b0214556456b8c8e082a253c4a705660bea28ac6411bb9128e17d878c8937258c38c4313892a4b0a15ed2670c310a3e22786e884bf14a430c42038c861c6c7cb41eb8d6e454a0bbc313011d031e29281ab002903063598b07120208ac58a862f0ad6225c556810306960d8c0bb834901ea080c9288111021a031c57892650d46113c0608ac105fe07ac2a18afd0b82149430f40c184561acc2b5889702ee0d24480810306960d8c1b0820324a2043493286a3089e2c640888af1018e030432680f51fd6449c17b9115041e097c251849b0ac6259c8c04203912e0d2407a8b190d421a7c22788bd0226068c0d58af12302150c2da41eb857a23320bbc56b112e040c1b18b1906c20d2c5838aad12022c54317822b0d660f140bb86a10d3e37b466792110e7639143f181a515820bfc1cd832d0c4a145468883250f2207b40678ae325fa07ac147820300a6128c24d855c8a2b113c58a862f14c628ac4f688a5113e2564455837506e609c4135826f0a2a16d62e08afc8a2b34ac2a485b50b6e14547b684eb0dbd18961cd82ff078a227444d88af113e0dcc688832504ce07b406781eb25f90cb61a5832c82ef0f142b5889702060d8c58c836114fe0d2c5838aad12022c54317822b0c9a05dc8fe8625002a0f5c560839b167d189697e83d9034a06b40678ac10b820bfc1cd8afd064a227c13a85430a7a2bc45998ae282ef15ac44b810306c62c641a58aad0f5225fc0bb83d9065a2b020bbc56b112e040c1b08a7f06c62c641a587a91312204c029864d078a08ac35988bd0d4605dc12f82ed0c4905de359820f1d2a09640398e5d0f1a11dc29c410384561acc737923b0352368c93292510c9a1a8c088810302ee492c0298e130df3083c130417784561acc35191fd002a0bdc05b8177093e3a543c6456b8d6608ac32586a108ea1a7c45e840f199e007c4808b07155a1be4359822b0c961a7c45e8b070d4211a45bd83d915822ab4569890111b2397c1b187bb163624a43be880d19d62654029859d0ad52dee55686b30456192c35084750d3e22f42078ccf003e24045a58a7f0df20fac46c92e88df31be458c4b4b86c249ea37ccb150c5e0d443d4897f12fa312437c8ac105fe09d41cd89671f220c9237cc30b1c8a0d240d18fea8b87007c326922087d7045c915805311b22c6c2ef85dd1dfe06fc1d7854f0d920d8c3dd8cd50b1e48ac569834f16962dec2e188a5113e31244a68cad11820fec176826319d6084c5878d5508b21e5431a856f0d162c542f3873b0df20faa2e1c1ed17460cac56080cf0b8638925bdce5f06c61b24882826504c20bb43c1821307f619d4461862b129635525a5c1bf075e0d8c5318a2b13da2c1c5a5910504ca098458782ed042611641fd8e7718e92d2e0df83af046e07b488088c31da20f1410e820f05262d2a5b8c643182e31747da83130876023a072c123024a02c40724b699bda1a8491093451c552d963a987550029067e32f8b63130a153c3d4819f16311d361a681fb0c5a31146248da90cbe3aec19384ef08461e643a64b4388ce2c920cfc4cd1e5506760cf819d069110863fd842116912cee3d8858496730f5c8d64a61966e48ea52ad1a1072128861e28ed294230f7c1ee80148c2b185400a40eb81d6023a506c6f313b72d9404749759d3e202a287c2890a1d1be632186f90e3637fc37d86fd002a2d946cb49738e920f443eb495f8c6e3f32101c20316864cba257c469086612ba49ac5871392160a490d2a720711bae32484f7227a1baa483d2770d4a024451840938b16161423785a8812306b472b408f811e024c04880148dd71bac34e4905829e1712480c22b0d66174a45ec75b0eb20052432c5fd15f51fde2909425246a2e3a3f0c46d1ddd174e32490f8896b29c45448ac515aa004457344a98c92)))) (q (q (q (ReplayFast.packedGroup 6 0x15742b092af087a35723fbc59921b51fce1b189fc8f73163c914479b837a18a201fc0850b3e3adc0088e93267e1b2472981eb0e7a1d1c3a4903b007e02b453c403f88b217cc11b803f0bbe443c3cd89a3127e24646a7857701f22e423cdc9e114ae287c399d44d18d100fe2f98995131e24644a58bdf0aee1a2463480f5007e084c4c0461b96122b344a98aea8b473a4466d85e7089e48b22cfc1eb07cb0f942c9c51d0b32014c2c786b70b3d15fe45e86a28aaf2ab44948b3487cb16741b3919683d713342bf836713d615fc1b384cd0d6e021430d85a303d6164c63783e50aad07ae35b8099045244bc351864b03d611e22d1c57f099a021430d875b117a164e042822b1696329c83c457f899a164c107c6b706c615fc8038053220a083c675459f86c608ac8828ceb0b86083e159820e8b270044042861b1f8a17648ca8ab08aaf1e74737451d86c6465a1f8c22b0d450ea623a8a24864305fc6bf421f8c8a38920ffc3df0029067e00887688287046473a8a6882330d3c1ac8a80821b184c5b940a98bda3a42022c4c1241d00be324890f0ec2389c0d687f70c3100462ab87f3008a0044086802f0d8e1abc3648f9f0b26163c3dc8acb0ab901960028a82808b1fcc0328011021a07fc01786af0d923e7c3f9819f02322adc51d89c515062ad455c8ab1156618b47ba8a6b008e0d6454c934b008a1ccc05487cb17120e6428085e9037e3a0400b8917123e3114624885700d647c45bd4045808e11644e28a03147617f40228e0f22922aec39d887911c61c745208cf909210466008810d005e1abc3648f9f0b2604340ff802f0d5e1b247cf811915e62a2c57a8a53154104660cf87f31eea043401786af0d923e7c2d1811913ba2bfc50d8a8f14ee4f24552804703f60d4c45288a907360bfc60e879b02864aec5208633208e0bbc10f41199f3e00bc36486af021a067c2d187f31eea1b1c22c8a3d0f960e640548b890a021d745ba87e70bce0f1467d89171236247c4678c4911d2253442b881301de04641d48aa3151a011c1a98321037e173c24883f10a620bbc1788b58875311643168c75047a2a044e0804706b206fc6a68125024602c44b1423d85fe233208cca7514ce275c53440a988b22e341f1873b0ea22de47298830802f11647058cfa8023004401787f31cb2005c6a88b750069005e008855702320ea44a0854f021a00bc36386af0d923e7c2f380170151046600887f30a3a0ea40088941021a00bc35786c91f3e1fcc1b2823d0232168a11ec02f0d5e3e7c3f98f50823339642cf845902321cec3f285e71b1a08f455182ff156d04666908caf0bce0bf46a88b7525e204622cfcaa515fe2a3c55c834d1ee51476644836506160f6c1a181ab24790ea63f98065033f00bc35786c7021a1b247cf859e802300bc36381ff1c76153c0ff8f9f1e8a1fcc0cf8f77021a07fc01786c90b922a2c550801114e5067e2a7810d03fe00bc36386af0d923e7c438851d155a2c1c54b8b0f075207ec1a6862d033d21c65798ae515162bd4550842903f62f4c49d8f131c4114763f98065005e1abc08686c91f3e168c2fe9449047a2a945478f291571005e6f9854f19f6245c624823d15462adc53a82ff069e005a11eccfb123625344748917188a1164214862d11b231d42478b9f047a2ed2086c1ff0a3a04340ff851d0fe621c47bb8bc5005e1b1c60d8f9f182a1b245f487990f2a0d4c0fd8c23173e2f8c6ce4c23805e1b240ff851d0fe621c44a080652255306e563853d15853056579853d15b12fa6545853d150d2f16537853d14e5147628e858f0fe63e7c01786af0d8e15742ab87b915971ebc19887cb0f3e337c6fe4ac595d2488c575451d8fe63dd42ab879503fe00bc36386af0d923e7c56589d115ce2b945238a0f158a2a245748ab314e22a7c1a6804703f6275c0df88a5114e2d8c60e8c3f0cbe4aec5208125084e085417880d90a392b2e2a185450a8e2bcc5638a8b13aa2a845398a4b156a2bd41a689d7008e06fc45288a7183a23a461f8aca96f7258c0914acb82464aec8be896381f2355a488caf10a862bf246cc62d240d1cce5568b0715822a5c5298b0e8b472b9c5598a9f1512294c574459f95922a6c5578a8514a62b2a2c9cad915622a1c56d8a53153907fe01786af0fe607fc266451d9fc2208a25ac9d7189e4302086caa10a7a2a72054c4b5153d00be7cf87f31a621c7403287cb073223643db87b50696258c05485930b3e00bc3e8944917d6043454f8003156504363e8800515324c045588e1d1476280c4e28a6b0be634f406e80f701f20cac44f88a717be32b444d8b83122205a4867830103b22cba017c8d90fe61edc69887b50152167c2c9896306960194399871d0e0a3e7c01780851cb20bec0868e5316f63cbc7918fdd1a6a32d457a402f955a2c1c58a8ac10c5e00ba054c9630fe61ed43db88d900ca02a41b285a31f3e25046bb40a992c61fcc3db834b0f6a236469887cb0732019438e87051f3e1f440548be90b2e305483d851d178a2a7456e8ea715612f162148389128a22a44098bc51da23f245354c15a06a2b0a5f4c7f30f6e0d945f44beb972618bc0018aba97d31fcc4b185a30f6902a64b187f30f6a34c462187cb02f60194398871d1e8e02a25daca8305fe2a02054c7d10b462ed45eb80a90b8a170429084dd0c1a) (ReplayFast.packedGroup 6 0x146c8c74a618f820d945308cf599ea34c2530c13b15fe394c2ce87c120c6129448a87f10d9234944948e9312a62b9c00281c109ed25de042929303d61e0e00284f6836f2c04386870f149e27643e085df00c6342447f81b70a66140c41a8c3112ed06de5278a1716021f0431485cd036e24740428929231a34522c1c8bd0752044222ac47508ee1e0a084c36108a904162c385830212041449044558216298491d847502a1046e2f987a709e2261c4998f5b12fa2f7c3ea8cad130a23a42ef8d3d01061d0c5c18c4d08aa278458085470aee1c4c411908f1092046c07d4d3d8f4e25f45ef8169201e34ee6808b010e262e42680c70f0e0e2d62303c6071a0134d6575870715cd34c656e870715b1349656687071591340e6818a95069a2aaa690c4cd0ed134164a98ae69a07225c1a68cf299f3153c67ac4cd0ba22472679cd8f1545335653c870714e9334e35885350f11329e8e987a6994332840d1801a99434ff40d1801c98c702d408e4c0b992a1d1c8d44b7f88521e544d78d0503fa07d47f484f11a110086356802096b71d1c5ea46038c060f3c3ec4b3786c6010a017cc63005d210e32488428b7f0d9409d45758352045227bc011157e173455a85750d5e329c55884f70b1e34b48cc838d217a450411985d327f513de6538ab10aea004455f85cd156a021456084f7002232842ba44f7a00e0044357879f19a605445bf806f181613dc25d8411082a2d6c2b2855d166e1a7406780ed0b321cec2df4b7f96fe104439cc5650aba167412d44f78f3e05448038c0b0822105427b8b371f6a1ce2605d0af181616f4207892099a7210c37984d9254e42bc30c4caf83b6082a653c54f00224fd2613c5f91ea51e0e08881131b8903c62cb80f08aeb15d4653457981ea15e22baca9919a62abc3c18a8300222afc2228c270b3a163c5358ab30b9a33cc2ba4c2780222afc2228a99195e1aec3c18a83069a2ae46698aaf138a28ec5018e2f0f762b041b28a6b008e06fc66a8c27038e33cc559855d0f5e107407a8123109e214c4288c4911d242848f8917d22ba0f3c1e68b3099e706fc55c834d138a28ec50184590be645244c7892b117e177c2ee919307ea0f3c65c4c27955e1e0c5418047157232bc4e28a3b14063ed420e843b19c62acc22c85f3184e123a671c1110f5d33565578ab90c56190c323864516de254c5598111256d334e8648cae8f0732bc3618ab91daa0d8c9158e7d1366163c5578053156611647628ac10be6334c3ce8151087619cc38d8abb1d22268c4a587831d0e1a32669c58f15662b042f98ab9155e11646578cc918ba2aea664ce91134624644a5857719761a3265cc34f166a49ac59183cd10e932be6578085156a004465a4b418c5a31146a7806b188a312484c915f22062d02657ccaf1566004455f8ab91582329c55b862d138a28ec5018cb90b3a16645358aaf00a617cc22c895321b21d243998919129615bc2bb908b18ea02ec07c8d5715062a64364836319a51cce4ca81bb13461cca65cccc9197133466588df717d1332655c8ca7158232bc5598011157e2adc2a88237138a28ec5018a99269611142d2834d0e2232fc45191591b6a0caa65fc5f31346177c899900f02d221d2657c011195e32d455a4cb98fe62a0a65ac5cd157d32be653858f0fe6329c2c78ab700222afc55c8ac10c5a32bc55d8b6f0e0e466420e865b1c7e24ec5ef844f0b06179c7484caf994e163c65784d9282132be6538a99216e2adc541858f00222afc3b0811117321824306914108f62d942d28f4f0e0a1b1c8cc8d2d092a03ac3c682f500e9329e2668ab5156217440088abe99432afc3208ab70c922aec3838c9d15322cd44ca8c3719ae2af42cf85cd156932763208ab70c922aec3839174984707d4611910c993708ac0b08348993317dc2f585758aea2b02289c513059220aa645d451263d31de0df8c4c93a7179c2c089d30fa9313e1aa8ffb0cbe4b247f282a72275311e1b0859503ad30be18180d7064d308e3ca879901111086823865d0cb607d42104c1b8c9619349d54c158082052c0664be98c5a005a202d009080903c61c680f097c71f048244a3582a24a624dbc5f314691d860a893ba85bb18d44db415f8ec2057a0e1c2dd03852f161868cd0970f055c90f44a98e9e12a25bdcdd102ed2ce61858b38861f1d846ca4161a50205461868160811f0544047414b8296023a0abc157011d0446088808e81cf039c04740e981d2023a0aec15d011d0316062808e8193032404740c38186023a0b0c30f011d02be057808e803b00740b0401b8036058208ac01b02292dce54a924f15a12c9e2e68aaa9597026404a86191fad29de0278b2694cf2bec2f48aee94bb163c76a4a3d837e29f250cca191087210c85b808e82a7054c0474a1989b210ec60549eb8a7632e43d3498182ee31724b1c53b170505de18881768f0b1f3433d83990f091d8e00a876314b9250685691e6921f1e741a281e523b903c6085836500aa4204078490782161eba252c59d0f750706085836506162c9402484a5195101261a18139026e012407681c0919b0d944f54105820a49421c6c3650b2e37ac5928477119a06b4483879d0719233650c88cc920f165c59284771bd606b41c68b87061a0c3c48348d9a42237b4953833f24b1233693b85811cd921c60d692109063)) (q (ReplayFast.packedGroup 6 0x1ea44bf8c0d19e60ebc1e58b87127105b618481a5065a11d40a88477089e02ec3e08ef7002a0d241a082c101ea1154085834b0d5e1acc66a8c61112e011c3d48c41130a25f44c388e917be30fc2488123211a13ac41a816c86130694196847502a211dc22780bb0f820c2477b801506920d0416080f508aa042c1a586af0d6633546308897008e1ea4620898512fa261c4748bdf187e124461987d9024613ac0ca816d82da34ea184c32d08ea05440d2811306921a64184846d99e635041f1ce2509ed0c263e08c61065a11d40a881a502260d24115889706860d2c3d4897d17be30cc0c189891026514c3e184f10611069619684770f820f14257801507c624a40d286af0d66318444b8d030c0a1ea4177898910261cda0d2c32d0f8211dc257801507c60f6415a80bb09060694115898d08da1fd20d2c32d0f8211dc257801507c624a40d283d9035a044c1e2847502a20d141a585c1123a17b424f44af865a0f1423a8151056a1c143e082c104660f8416d8929095e181422a878b068a2cec3fa46058f821acc30286af18c118163e08d030f5225f44c4945317be204c61987c309e2350c69d44af865a1f041f0892907ae08cc1e2847502a2179c2c083450696127e3e08c2918c211b627b8d4119e50cb615a87c107e2340c23683c501220cfc2c585e7093e0cb435186af18c21e944be8bdf095e0f841eb89291e2a3272257c5e70f82005430987d912510cb624f8705056a11b419f85870b1602443e082330d2228c494d851b0f120cb43fa449f856a11b419f858b01220f143e083f11a06236435290ab0d5e40cc94d8c61123a329c494433f9af2044419f864b0d4911b615a83f11af21c143e0846d18c21abc67983a90d3a1a8c6a0815102223dec64e82330b0e3b943d8878a88db0ad423683f18d660fc2236c0bb056a1f0444b8d030f52261c61f846d0b160af46af8d4e88db03d40858fd519a90cce3ce914c857b08cc6c090aa856b33cc3e082bd18c21d5c49488bd056a34d4089873b06a217343d3891d12fa2ffc5ef84750d361f5c0a88d26865b17642c78d30856b0ad415eccf30f821d6c45e8d4109ee0c2c1ec85cd123a056c9638fea856b1f043ab89290e763a64630420d8f8231840db8759013224a43d3897d17be403c106802d1bda1a7444b823108e60ccc0a882b4841b1f0463081b70f4e2624409897d195a2f7c17680990f3a1934325820d112e0ad4199420d8c9619343ce87590f8208ac3518525041a03d49fe908905790836115834919e60f148d141b786a233ca05dc7051a4a02ec3ac8cd3036e083215ac2fb056a0aac7728395078a05748e5891c841b1f042c187c10fa21fd20dbc0bb1a4a14d4236820d0d62233402885d9096e166469840bb9a4a127c1968d35041a1ac43e080bb0c9611a451290390e761d5c49481b70be6001468a84f7134e0c2c1ec893306860d9466a85d9037e34c431485990a5a12ba0dbc7c108d21ac45128757125231841968d350e7608346818eb48177349435880bb036e22f49438014836f06dc66a87c119e629445f18c610c0a341a5f1cd4109ed29463588d6710ff0f645c3460583060cb469a87c1041a340c44b83330b073554494433392fe303427887c31312204c4be8bdf0f8224e478a83cb0c0a514c184c3f305de34ea15ec5c1123906de24f81b70d62359c0a887c119e60af41a1834906ca08cc63080150f82335c4bf8c0d0b9a2f8c48e80e92522033215ec32d1a6a083435887c1078a111415e83e3125231a400289a1181a24e215ec8bd14621a8a0dbc151036e43dc1a141b78d62359c0a881b7069208cc5c38014836f0ccc1ec857e8177349422781b7065a34d43e0820d1a06225c46681170f8231843d3897f12fa31245ef8cad1862247404289290be631a44f585df0aee15bc01c80bb10fe064c07d8545108e20f43fd8cf301c60c220dbc44f1a4a0cb469a87c1041a340c44b8cd5057a31843d3897d130e2f7c656893318624aac48e8085125217cc4f585df0aee15bc0db8f5b007202ec3ca85450e261c442aa8063285626ba15ec32d0f8233cc6a084f70b9a2474963815d057a170224fc32d0d62127c23684690b0600c43e087030b82353a4bbc5f31251160e0838dc51cf1127e19687c1041a340c3588d67093e01043258a250d421cec3ab833701ea34d43e089290be6382452887a7123a31843fb8976893f1ac46b387c1117a1a8c512823327fa00548968d4e865b1ac42378d67065a044c2c1432d977e1764698420d8e0a1f041158161041a0cb469a811308de02441a4432d865a1d5c3e089290e761c14106818303520d8c6308cf306c233541a587a712fa261c2788bdf187e1f5c3ea83c5079a181464d8d3b01ea34a2196c7c10e0a08340d48cf3075e0d8c630834b02c208ac016864d0c9601043d3834912fe0f64606832d127108360d48363045647f43588015117a0bdc3c5924d0fea186491241a9845647f40b086b11cde48ec0d48015117a0b6c05b820d093e1e326afc60d0c1200526a0c7c11a9e350404280049a972bfc3838b089a831f043648d591252352c69a8d41123a1ee40f54d598f8235560428d4f8b9a24726a5c5f30bb234c43e085cd123a167c364836b06c6129466a90c32661350636485d10f7234c269ec705000a1abc3f891c90eae3ac4609878907c6) (ReplayFast.packedGroup 6 0x82c12282930566397415885df03062cd41778a4881c31aec58a804715e211646dd8491091e1cec296841d0f1a2c7c17680e0920f004458d8a9700aa29fc1a98ad3008e03c45788a631456215c40981bf075e241c935898b058e00148478596920f238c5d088a90e4e1aec0088b1b152e015453f8353120e1dec7fc81ed174633dc27b49079026215c0088b1b162a2a5c569805514fe011c0788af114c628ac5878dbb24be001439f85968e4f24544838a9715a6015453f804701e22bc448888eb0e4e40a48214911914e241c3218a9700aa29fc1a9820303da2e8c1f14907952e015453f835315a6011c53189ed14562c1c0fd80111636241c4a18881114e01ac124915f042624446d48b0f0d5e174a488c7110e26208c1d7910323721ffa483c8cf15a603c45788727120e3c4c488856e920f1bdc9a848b98f3e0c2c9a84727889e11645168b0e8b2f0ebc49c8ed101f222e22abc5610aba03b4393920280ab23941b280550b3a21fc00886bb163602ec9a8830b1806012460b8e7881e3155c2cb80f115c60e34483855c81e3155c2a780f08aaf155c472c01125d1155e54b8ad314fe011c53189ed1456163c472858701ea044c1ac8939109e214c6068c4911d2004458d85570bba2c3c2ef91991a5a1074067915d155a0ebc19591f120b5155e0088b1b05621abc4fa855691cb2a5c5698a7f008e113c8cc841d11ca1ebc07a8977891e23b442b8939837e0d6409148e5a332103c0a8841d089e2a5c5698a7f008e050c5568d2f160e07ec24788e51a5a311462480cf23c124de0748560922b004458d48d9871e0f641eb8014919b03e407b8b30912f026404a8619191d21fe1b284a490d7430c7bf4829a01e2edc5f047e9879e06d493546f78616300c71290b7141a057459c85c5225a005487486f68ef71aa479d449f8b1e3fd42668597041e127c7fa475b8e9e1bf2107cb37041d1cde211865e8d371a6c07987358b82171429080148d37056c5b343b5876a400c88c461b869a0bbc1e6874510511856301882b231a43c2302d09b101517fe0718007238512de5df846f096e0cdc3bd86a28b073ed433b867303b61dcc6fa4505988232ec927416580e61cd40b244af8bce2daa24fc005252613da239cb8d1c9a0052236ca7301ba2b5a184c6b718dd0b4e3258110856b394c57f8e931592341458341ff8eba07060ff87e882771cf44a940bb8b3a003c1b28f7502761eec48a87f11ca61b2405d82b50b3a3b645528f69155a254c0e08a9e856b16740078b35132a252c15a8b0115fe2c1c97b8daf19b50ad659a8995129616742d28a8f00ca2a5c0e08b9c81772b2454285a51535003e3e0800f1a4a06dc63080bb1f76335205dc11705a634c405d87c1036e31842e68d2d23322d4c48e40bb8f8206dc63082d31a6211b40df800f1a4a489c494820d0176394c66083091a6a11cc91588971a0633cc15a852d18b218a450f8a57160224bc496892b126e07ec451894b181a2f7c4098c0b22be403c65c42b58f8206dc630800f1a4a0b4c698922b0d8e166408b8051017612dc89485cd056a2472236c7c1036e31840078d250b3230f2169c7c1036e318405d8cf8842f150c2ff80f90ae506de3e08583041a06dc4be8bdf13860c244858331042d06de0db87a6801f35643e08929001e31843d1897d17be0b4c198c3cf1d650b4e10687c11ab224a44be8bdf138602ec7298985129a2d6c18482178bbe34ea0cac68905a61a0a01fc3cf1a85003e3e08d4f007e34d405d84cd233200fc69a8483017613342c78705001e1eec3d787c1010a1fcc1988335000a13dc71284131bfa044476781e9071d00fe6798195041a15a424180bb1ca61f0410b87071ab224a430d803f1a9d085e0ca84af1cbd065610687c1112e340c0ca803b042a085c66a846d041a02ec72987c10b9a2474042849e895f083405d8e530f821fc424fc9291d26254a236c047075e083422c80bb1ca6330418487050f821c1c38981fb14ae44045a0887b11ca2524126849118da0bb4296873b0f1e1fc465f8928842f225c1068195042e00ec05d87c11a060ebc7298cc114c21c1c0fd8a5708da3dd43f8847312524364399847991462464191879919f511b605d87c119e9065605d820d08b2394c3448949188a11b4239819519aa3dd45308d3108523b8a0cac0bb0f82340c44b820d08b2394c34489511106253c61f8309008e321c95d81950496141458082ef0bbe3402239c7c10fe225da236c0bb0f82340c44b820d08b2394c344895111062c742f0894f119e252462483af19820c2400b908b0f32151c191832502e6416a233c1a710d511562338433090110c63098614865b1c3c74886ed2216336a106c0bb1a9505b62a18b2a8237167460240bb82da34d43e08d59125202ec0d28d03041a046c63043098e221c3458042b58a4a10c2106c1a51ab21e0c10682b50176120c0b681a51cc21abc23c8d790d4634f411984f710fe0052106c6af034a1f0415a820d1af2289469e84f71a9e0574896420d834a1f046ac84730a4a147c00285cd09ee24742e392c702b906966ac816d1a6a0ad405d84830e0a1acc01683f10f3a192c72e8479041a0d8c081416d856a1f04196847502a206940b689290fd649d46c8416d865a11d40a881a502da044c1a486991cda0c24236815102260d0c1a587c118c2))) (q (q (ReplayFast.packedGroup 6 0x2d40f7870f053606641bc818f0b62051c42e883f01c60d5c5888adf15f2190c50c41ef816a154c0b984f1004e201c42083d2836f312417f83a7065205cc0138e35036e154c05a81ef07a70d3c07141ef981a0e9c25884f10806008445682ff1076210442c8807221e0a6c0cc8b0706f20f4c2d88146836f312417f83a7065230340b984b109e2009c71a83eb004223440db835701a2288c5819023286106de17f88d1181a12c400786d118920e9c194817309e2009c71a840307d6008445681b71606285c583913f06aa0a6c0cc8f1912020de457f80b30c7218dc401880510be210444681ef07a3174407141b7981a0e9c0b984b109e2009c01088ad05fe443c8868807104e217c420888d0bfe4f8c2e88c0d0bc612c445682ff0aa6035c4688147031e06da0f7c3d107a6264c0f741b7a86a4bfc0db899290df439ca1a48679446279459848198c862d42307c5e70b71129622085648857033c2a792ad016a1074220856101c62b1c08b8d070b4e26142b488e910ce002c8ae82008807173404283eb1e1a0d44042842b181a177c4ea83a7096213c40108c4917460a946848859104620fc413886f05fe0c940f68a1307d63c343e08769143a153c38288ad10323fe4100913f15ea08dc4b88fb9016a261495680e311d211042018ac6885702141f58021115a312460683a705fe173457c89d50856177c258910f1a7e13c42ec8b49104e208c449888d107e0d4419285ff0f4a30d462843eb87d6129460684b1001e22b430787050f7521d6152926312211eee3f89227196e1d443f383c5035a50d413386ff0d0a14848cc8b8887d70fac0328efe8c1f3fd41f5c4a500ca0fac04280c100a90fae2528065010a2c1c6248c45074e0bfc58784cd0c5a0fac2ae8da10f750fae032859d07d629fa252c60f010a019425287c125d2167453f808507d70fac02a4871a54e21c2307c0650f82183c35d87f11d8a1edc7a3834b08db31245d181ed04060e9c17f8325178212940108c0d0f8217345458a1314e62bdc23684b10bbe13c48f8858f20ba28544b544a58d76019476a8e2f00a90b9622c8cc8836f02040a341358c861232032c8ad181a0bfc59a83cb0e0a50d497f8267094a195400785d9102a019456d84cd0c5a04d456b4065894a31244eb87d106d601941e588ad181a2cd42528655001e06dc17f82e50bce4bfc09e912d0b561c14a1a8267102a05ac27881990042312462283a706d61b243dc8f151352204c3dd859d0c324c140c1862d1902234468480bd0cd91eee3dd856106963a8a0dbcc0d166a1c1445683cb286a099c2528655001e205497f88750caa312417f836b003206dc970487590ea1ee636487b890eb1b2417f8c0d166a1c1445683cb286a099c2528655001e205497f816b09e206643e88021188a1f041b58f1312d63c544d189a91232252c409887f24564c147ed84591a2618b40ca857721b232045098a7301f221d240ac6490eb512966068b3505fe22b41e5819909e2008497f816b189212945e08827174650d443781cb04021dee11b8002894b0d2c1a685d9094a2a1c0a18a8d0b3a2052252cc0d166a1c142ec834f069622b41e592ff02d613c4a1a82ff033200841d387c10d92245465480ab094a2b643b4877b099924568a389f714de29d44dc8ed512c23424836871504e2435436c8d0f11391dee37484a10ef6103c7c3402180421a1e2e6899e80431764521802114b6028c0508c49181a0e9c17f8b3507961c141fb88bf17be1a1c5198915019e0c941a78a2f141b16743f949159a5a31a45234687879601ec03c807700b6028402b8059074e275c1a68a4f174607b41018ff917222fdc69b402198920e9c17f8021019e0d4419241b78c5a04d62d888d08043303448a80210b9a292a010c0210bb2290c60685ab133e12c40db81350ac2159420e86870ac201ec03c807700b6015c02c8357145e210c64885911a6e28fc662941c8d0f1e9c4c2898711d224cc8308f5b0b1a17cc52340218f4217645218c49181a0e9c17f836b0b9a292c4cf84b10e0a000c01086870aca10741a884410f4e261447490608d0f033c19481ed0d0e19ec32193fa922b1c1425849118cae4392274c0851425100e4b884e90ffe100c8ae44e989d2208a2b1c43304b6158a483c3eb155924161b0803091db05741ca4881a6c23fb42e2446388c63ea421643058c660c1444d47278f3a0bf45b6459782fe241426c80cc8a6b03a42b1432d8e1a0cb2246c1510f3d11460ae85c508a21a6a158d45b0e920f34745420b939e02645aa40558022082c02a90c925d1082e54b8aad00220ac4105935085632c6c58389290b49082e00886f70c1d03c618585630972426c29a880b16720f6400a40e182ee1e7a02acaad11ca015453f8ad301e22bc439380111636038400782b081c3004402a8a7f15a603c4578820b01c21c14158cb1b152e0d4c0238a63145606fc1d78b35132a26644cd88511266204c8c9926b13160b1c002859684171c9c0088b1b162a2a5c02a8a7f06a62b4c02380f115e2298c4f68a2b10f6220460e8c0d187e24cc46281bf075e2cd449c85df232649ac4c5870d0e1e03e4163887481c31c9c35d801116362c5454b805514fe0d4c569804701e22bc453189ed1456241c4cd895111da038458786410ef62da47fc841d0876084c0ed81ed091a) (ReplayFast.packedGroup 6 0x39642184121944604841a889fe8243288c0a68a0f024228ac12287a7130a2534a2786350c4a287a1afca2305770d74125c037007206fc15d4121849604845038245007600dc01e87a3130a23a44a684910d1a31d4345852d143e285c39d871b0d7e1e22125c24b13f5075e1b08bc4824304840a68a0f0b2a092c4fd836103ad092e1ad824a824327dc09089fb06be092e122803b006e00f43d48985183a23a44a6824b0d1a31d434582ed143e285c39d871b0f161e3c35e8a070a5a1242090c9f713fe0d5c01d8037007200f46298d07142e26144c388e9129a30fc3468121143e037435f86430e36282c6f78a0720522962122c24513fd0b6e2c68c72848b0914515808514261fbc16d42458fa2091401e803b14460d446298a170fea1cac3d3897f130a31244a6868d143e190c24f80051c4a280a24fc6bf0cea07b47128d11140509164ff87f1048a285c0088a27029a283c01d8037007a31d44a888832576127c3f989fa848b132425880110fa2001427b814d141e289c33e849f0bb20914505919920ae4b4c67144c98fe228aa258c14d141e29741e8ca0b00220d9e2ec8a268513289c2ec8a0a829b0a24509814d05b71734513414d829a0044511414d8512284c2a1814c851300e401e808514560a2451185f31cc90a260428a2b007600f42f98289123624644a689a30d1a287c78a86f709ed0a260428a2b0be600e401e857684834aec4fd414d90220902091c6470c8a14d2077c6b119c20b6c60940a585120a040ab814d099e01d2050c01115f1016e4328aee80af016c52d80a1014a292c2668123148e015c51983d11eb624bc473922b01dd029605285cd14bd048e02b8a3300b6296c1b1805b14b6015c51981230d923022091c0a100b6296c52184cd0b92292a050ca3700b6296c02b8a330a3a12c45238123014a297c3e88367014224b41e2806521ba28ea258c0a500ae28cc02d8a5b0a3a297c02d8a5b0b1e3e3a052c05b0961028605080a507a23b2c634412380ae28cc02d8a5b0d6e298c3438a5f0fda393a069c02117dd028e0478074813f0d04482834880b728dc06980571466028c04f80a10f4e13244c389890bce0f4461f8813148e47b41fc805b07320e6c1e28a5f14760c2c1c891f3213628bc091812501ea037452185650ac21f343cf858b092e2e6a264c0d31fed0f462f485f3133d0aee62d812281a70d4451b407b81a6054203cc67102a1015e02b8a5b06b6015c52d807914be1e944c4881300b628da03cc237014201e44c28989183a204c2f0872b28bd01e602b87ab14b5015e02b863680ef179c7d1405b875e47b202bc057146d0166042876880af08dc1a683af23da230c43e85e100ae295c1d7834d23da230c43e820303da40ba02bc3af069a47b446188e710fa1f0403b807900f6015c02d80590ba21c146808245205e07b41e88b1e848b4324690405980f601e403b805b00ae01641228b910bfe0bf432b8a370576296c0088a5f075e17448f684c9118607b44aa46718866157232bc34d146d17fe32b8a5b057717fc0f6835b0575195e122805900b601dc03c807b00ae34bc5c8801114be34040088a5f0ba228da2ffc05900f6016c03c805700ee09145c88a370bfe296c32b8a5f0d2619c4527469386aa07ec6dc8c67205d19c62ff8a5b146e0d5432b8a5f1ff21c1498b4657946e17fc52d835500b201ec02d807900ae01dc8638b5903f60aea2ffc5ff0c6f004452f45ff946e091402c807b00b601e402b8077172213242e8c3af069a46dc8f644c980f601e403b805b00ae1c1468086410d5219d2258c01114b50f4620e906086cf298c7ad85f3093e291a15dc4b10f49091615d82451fe6293a122ca3707a2297c1b385d3042609141d78c1d118a0d348f6424583f6028c04f834d04890aee32482371306132410882bb0eb5154e38d8814899308dc4c1836714b219c440a44b197a240ba1e8c01114b60d6c1b380a3013e1e944c28c1d0496084c2e942d78dfa1e2c26482d705f50d9e1b386af06b6296a1b3c3670d5e296a1b3c0a3013e1ea44c28c1d11d2092c1098649013e02943a786b10d4a427451f41ef96364cfc3ef41a99cf203320c7c64922c5015600892e900aa06a40c7836713f9063e0c7805483530154472859d031f241c53f40bd891a02d620a8773081e1a4a010c403000a063c11b80b5005200844568c0d074e0bfc2e684b1054a13c4403887510be23440d480bd000e072c3e741b788ae31d20c7c403031e0fac58c8c4927d63aba0d4c0b5115a50d497f81cb0b6202f20c7cc0d096213c405a82a50052008445682ff079650d497f81cb02d6209c4b0818f11a216c43bd80bc831f0a9432b86d90e2902f605a8c0d09620a941d384f1004200a4413888d104621b4403885f115a0bfc1008d3f27c602f40a38081031e21ba05acc4905fe0e9c19480271c6a00844568c0d096213c40b981b70caa02d40f78807227e217c42081a906ae234436c837306f2063c05983d1028d06a620183eb1632288c0108c0d074e12c42788c4905fe0ca401381b70caa05cc0f7913f1a1202d43828e35069622b41e5834d286a4bfc79f8a9304e202cc5858a450d7e2d140d480430c820ff491041ef9892344417f88ad181a066420183eb07962c6205ac1b718920bfc1d38329181a05cc2588e3507d60084456836b0aa6)) (q (ReplayFast.packedGroup 6 0x100c53985d9109e230449681bf15ae402c31e898b215a18a4720876d0a5e0aea503c7a10141280e0508afa8443092c11049ff8132025430c49fda2960a224fdc6411f1219d24e4d04b16662efc3588759139127de0df83591272495c092404584de09ac02249e59c620ada4e3c8df051100f6186803c93770e5c16f8fea9373054408891dc8f5b1eb43d749ab9a5a466406794610f5d26363f88b85131a146c15b499f91de046a3c9c61d0f25264e4c9843b2331264e8cc90b319c526060a88348894702643ae84a292ef09647964965887605da12ec64b04b91cc63988caa90ab179c2f685bd15f11cb62268d9f10aa14e22e1c4430e59089611285c2866f054419b80cc884b01bc21282b31729160e320858292ab113c175403587c200d24a8c3210cf124d654b8f7f1505247e5fe88bd1dfa005248ac6bd20cd24467e58aac9103057444045978616165c00a472d8e5a19ea483c9ed13ba1cf44f044dd920e4a5c26e490789ba007c0ad80950616165e1ec8fea89bb056c2e084dd02ee06b40d58597215d13760bb8097254606b485784dd00e2056c1cb8b8703c2056c957855d0aca06ac0d689f102620d1a482cb171a7e2c0a2cbc15b0722449c26888010b2e01d2473d2d313022e1a472c10f01992336387870d0235231657693dd0bd2021457c48938b721a342e781a48cdb19b408d487b95ea33ec5634875875a45ba437ca9f0a862a82433ceab15b506de1af811a80af096408d4037806e015c0db486580ae219a42bc057227d20be01b805716fd20ae01b805711990cb602b832c8c2b00dc02b8614808b015c01b8044904f015c627442180ae00dc210451380ae00dc289473380ae00dc399482580ae00dc645482380ae00dc65f44e3806e015c27141d9806e0762161c05705851cbe02b80370e5d208602b803720b51d3601b80570e99115e01b805708ad205e02b803716791db602b876c8d8300dc02b86c0901300dc02b9142845f015c01b822e900f015c9e6455f806e157a23fc05708fd0afe02b82be900b00dc6874803806e015c94747ff80ae3f923fdc057102d1fb602b803717c91f7e02b8e368f9f00dc6c247bd80ae00dca2e477b806e015c7b6474b80ae00dc85046d9806e408a35bc03700ae4632352c057006e47aa349c03700ae3d2a346c0371fc11a1e02b8037229119de01b91508aab00dc02b85548caf00dc02b89c68c6f015c01b89ba81ab015c01b80d48bff015c65245e180ae356a2e8c057221515d601b90448ae300dc7f4451d80ae3fc2274c057006e3daa264c037208d101602b8037080912c602b80371fcd127e01b80571ae1127602b80371ef9123e02b80371859003601b800c87d700dc40143e3806e1fea1e8c03700ae34aa1b3c0370ffd0d7e01b8b44857700dc02b8b2e851300dc02b882e84b3015c01b882a849700dc02b8808841f00dc02b8824810f00dc02b8086841b015c403420380ae209a031c05700c5069602b88228243015c5a4411b80ae3422084c0571aad041602b8037104101f66cc92da80cb3c945828ae10836238432f403d868a15d41a0403b957a2acc4f58ab08073192c326810e806f0194511803913f60d6c08d8065144601f4507803913f60d6c0908a1b006e00f408290370c82281c3d4803b130a07b4474848f083a1a9c33b403b80ca288c01d8037175d04160328a230f4a261460e8b1d13fd00e601c810900fa283c6d8810513ed01f6032807d144504260328a230072048450d810913fe0d440d289f706c248ec17e830b02a2280c207839b255906960328a2306a2092a0a6cb3512020692084c0651446042415d89f682130194511810b141e01f63d1897d195a01f2082c06506bd00e60328a23141604144fb835d0f4e261c61f803913fd04160a6810513f6282c0908a1b130a25f44748cad093a01fc5038203142e1ab40844203806e00f4826414d80ca1e8c511411b849627da082c06514460d6c0328a230f52282c0908a1b007600dc4c28c1d049207b44ff8b1d218e0d9a01cc0370072438203fc6b908de1654082407d807200f42bb812b0be60532032c3d100ca283c0908a1b006e00e401e807d145602143f88f631426046c1a585430bd227dc2b8891f10ae3f4a03ec05700ca283c0908011144e01fc03e8039135600f42f98577122e246460689a30bba34541018a170bbe27fc8878b49075e259469f874a840700445138121143619044ff83eb07c505362748a2a80cb048450d8037007200f40a68a1700ca4094503820313ee08344fd820f141610a44bb420f8242286c0328fde841b080c090820f1435080e090838d1435019600880650b1e0a22032ca270242286c032851d13f501963f88a2b029a285c0908a1b13fe1abc01d80372576169443d820d00ca1d3c32484f707524dea0a6c14d04061ec40908a1b0d5219045fe8245926a11d424642038242286c3548fd907a105360908a1b0d5230241e841218242091401d803d029a18ac31a862d143e285c38d849f0d161cec35d82030f161edc3da8259094d09063f387e5263210c20a6c03b006e513c4a88883093e285c4ff8241289e127c50b894f11d60484122814d141e00dc01e8363180e1ef4505904d140d127e4ff894f187e127c5058121048a0534507803700723ddc73e89f7280627ea24fc121048a05347d28a0e8923) (q (ReplayFast.packedGroup 6 0x2c340468b0516362bbc02d85430d8e3344568408d848a2bbc0468ad108962c6c96c86a1161a18f41858c5d16264cfc5ed463d848a112c31e8a7d25b219a458d46a18c7a112c1228a7d25b22c6c3208e250cd313dc9cb8f151352204c27e4665811e03322cfcaab0b3e1da231ec44b0d763d1c43f8d21016a18f22d1d2930ed102d632092a118de1ba405a8150848b168c3328a7d1556190435d82450b3e163c4f7891e8b3f112c58d859f15c109163b485a30d7619045fe858f048919961c685a38d76434c53e808d0b46264c26645a38d7602345688665152a2c342258b1b01421da48cc87af155603d4435848d157e214c4268b71129a2f7c2d18b128ccb1aec59b836318123482046d0c9011a0d8c225863d800a160e3b49293157d02362258583011a29f458d89f315c22aac3b4859fa5262f1c27b45838b0616642668ee88b07417c26690c90ed1112e22580850b0616643b445839c5e1b1c225447387b639ca225cec508962b442398aef010a04ec2a18a670b062c349d6891b129a36ac4c6873b0ea226c22c1c7571d6227fc4c6444b88e62bbc042813b0a86299c3f886c90d761abc54a8b05161a18b48c28e0d0e762e1422584f714a62aaa246c047127111ce3f884730eba1d7c218806c88e71fc40868472882302541ef8fea871719142088672861305ec65040ad815a3c4c3f8838a817b035c06f81b6815b02b404280550b0613dc001861e815b021402a858309ee0f2c1c586c9015a1334480822b0b3e19a489780bd0d4102b61b1838b010a1b2402a858309ee0f2c2f380ad2456014c05b8309091a190c9cc86c9015a1992246d0b709ee021402a85e70f3e12345fc84d90c3e04f4778873b085d0c2636480ad2456014c04280550d4a19a4184863d25a90c261b186c919d61df418446698d4a021402a866925aa19042cf4669810a015431ec6ed1342008430f4583a526160c31e861f0d5219a231ed2931c4a13742f386c9015a37642e08031103e079488f815c8b0713742f3923716ca305c390828125ba1bfc0ae84d7167200521c5c5e7071618f43528cb71e261ccc27b92930f6a16642c147338c7a1a942f38cb719e118f672f86690da2187c31e86a9810a015435480850bce001427b830b0f3e4b4c361c64513b51aa696b800f0b4919a63348a888d4b2bac334c5f30bd20154042813a871719a402a85f31e26179c35786c70d921aec1c584cd15122b9c2c18d350b4a187a334c0850c7b173409d461b808e18f413089f68b07137491b8c1716ca1c8414092dd16f61bfc4768fab1a651546599846f0c1a248223cc79706020c0c32f800d2855119e22081231bdd0d561aa81fb17da1e921d8c3611cf20d1215bc3cb0ad9098e101889884c321241444207875e0cac88c80cf1b5a197a0ffc2610566098a09ccf090e0618640d0813882870ec45918ec881df1ac43ab80ef056d04ee0a18a8b02762bcc0088afb154207fc0a18a8b154204ec579801115f602843f887510fce081c1ed84f6840f0d344fc85a5113e3fd438288ab0f7503c60bd8b388143050c3c187a101422bec09d8af302862a2c55080f103ff24742d240f18f42028457d8aa100aa04ec57981ff15ae050c54589d50616081c2cc87f70d8e0d9491780f1083a0b9457285dd08ce2d7457a4467875e0d340fd855122b2208a172c5990616300c0c78761216e11ac70f81110c3a02541ec8466840f0c2c601814315162a841a6813b15e607ec57d89d5158e16943898711284e389457a8651040e2b942c78ce30ab9081e1d785f308f2208a0a1c7a101421da40a18a0d14e5050e72f8aa1022e04ec0a1859315e9050e3dc8ae502762bcc31689d500221fc457d80551e260ebc7ce8363078a0f345eb8143212a116486c82130e66252c63a41438f422b1c7208e88827704ec0a187f100a9050e17286bb10fe050c09d86bb05ca081c320858308db10ec246420785ca281c3e886bb14e606fc0a18a8b06b22bec57a8aa1075e001427b830b013a2bdc39e863517ee0f14103864708da129c8338ac71326254c57244a79306279a236c6450c8e323433480eb0ac9081e50381430fa22bd400284f715f62a8404e8af7040e1c1459a8995131e252c5ef91d10b462b92103caf5037e281c57d8aa1075e050c54583590fa2001427b809d15ee2fdc1e786350e7a186c35d89d51bde19cc56384430876011c4a98ae519c61eb43d782070f2603d403a85011272058c12c884f119a22da0a1c14305cb2b5c0ffca070bb22bea0a1c143158e1b0c5038afb0fa226cc539836318122a845728f13075e3e741e28bd70616317457b8ed305ca2bd20a1ca0715f648ac7ae413b8f42280c73e86bb1e8e29cc55086bb0f6a1edc1a58a8b028601543d089d50bb22b5c7208fd915ca3c4c0ff8b350e0a129c31586410c862bd409d8af683ff0ebc0df85df0bba26544c78999114624645ef89332206422c0b4833123261a9415d414380221aec0a18ae51fb21da20a1c01115f6050c0ff83a11bc629cc0df86bb0f6e0d2c71787a113aa39f45458aa10bb211b456b884f118224b47208cd91316402c31e919301b20bc412c85dd023507fe27b8d8b03fe1f920a1c1430c821aa44388c128287179c0a184f708970f6c3f385291b56112c0d58466828739f454587a113aa004435d8e2f15f63d1c55081430742) (ReplayFast.packedGroup 6 0x275417f83510736335c8d8897f12fa26246228c49102634448da83f305da0e34382872b0e3a2bcc57b855f1dae13b408d456796f22dd401a455592fe312409d8af906a20bfc1cd83251312204c805897d195a22b4572855520ee15dc2b387e7078a00d476883730a0209bc15f45678e761d5c8528af48aab04ec57c87ef15f6335c201897e87030f6c1c0453582762be4579806b158e18c432f865d15ca15142cd8a7306ae1ea44bf897d189232b486b85e71e2614d448e827524162ad229ac13b15f21d449228d111569148e56b910f02762be44ea911906560c8c69f8ec9019e1e641808af709e2046c1af865f0a460ffc572856f0bce26fc78945238cbe01ac20e8ac70b1a159a263c97d195a26144a68bb908ba131c43044b782761e9c57c43118ab22b5a0fcc31103f10c36320830d02c21e7a228c5e70d9a3c4a186c6ab0c821104697830d1f690e1e2ae8561087a03ac03a425382ee11420f3c087117503263cf87eb0dfa0e1c37e86fb04a6079c5de843b0192162a23cc9650e4d119e3168c75032a27f2225c213249d0f9e2cd8466821b043401a438d8cde2dd21bec3df07ba00543ae871d16ea148437f837d0f910e063ae825f0e06069c185926717e20d221a9cbf50eae304c1f88525006906261f9818907f50096012802904990cfe043889885cb1594067878485632eb414e86948493242c3a18b08848b18142b041ff860605120f7c20920cd06d60da83cf17ed07ae1b388f28383148c1c0417d8dfa3d943c7412788523b5a08cce63021a10c40e04109a4ea10c2055c477067e162a046c747008d01960a3885b0575016e0be81c4807b004400bc03d00b629f4055844b1636005c55580030b05016e00b859e80a7055c1c840478c0605a415d403d807a005c3b4403d802e2b840468b05099a4a4c27b8aab05fe07ac54a9391008e2c4c0328945115200f41c68a7d06a6367201ed3690079011e0468b050896005c0f58a9527224a4c27b8aab05fe133457088e1163619249cb834d0736275c8ac88a5115e2d8c1b98ffb04ce1c143ad403d960a2c4c20d8b4700c9005e00b8aef007a0464586808d0b1e112c3f9805b00a228f458d86c7048a011c0298109162607bc74d8c5882131bdc17240538fe6016c51e8949129e31144998eb908f1011e225805b0bce42f44b7403d802e2bbc2c787f3152a016c53e8ad1008e00f42f3922d173203d449c885311d2113c5688a950b1e016c53e8fa7216100f602d8a7d002e2bbc2c7844b0fe62a541ac8a3d02322c3458d80531d221f6401e8b1280a7268c42889aa807b163c08c844b16364e5c1858c170aba300c671401782322c340468b0505621664568844b163617cc31690d90ad2461402d805314fa27a40848a950d9200f41098016807b0d8c2b4803d03fe1be200bc119161a023458282b10b322b442258b1b0be615a4316930b024e005c4a68543134a2bec63486f7272d04260df85f306b2011c343892b10f2213447190ad091a04946a680f701f205cc084855504910ac62258b1b0be602345828119161a18b402d8a7d13d228f43f98a9505620d641f384b7125e24ac43e894b17be1a1c89b91d118d2403c3ea868116260aec71c888715564e5c5ef836b0616403460180af04ee494c2f044b780b629f422587f3152a0d6408c8b0d147a2c6c2f9856913d218a4296847915a246140238687109a238c0928db5216111e602d805102322c340468b05226210749c88bd287cf17cc49d894317be1a1c499900f08b211e208cc3e702322a5225ac6b702350f9e02d808d0b25046602d8a7d011a2c142258b1b046e2aac9c884b5157e04642c790cb1f82016c53e81190b1e1abc604823700a23f6425b8ad1155628f44a18c3f19b2033c696411988962c6c02d8a3d25b20f9c24181191276250c5ef893302d20cc423cc629215a167208cc9e9011a2c1402d8a7d046e01442258b1b147a2aac08c939125b22bbc1f385990a9e11e429a8bdf090612d455f830b0faa0cc42df806100be13a45ae8b128b7f0cc43ea81690b3a18a449788a31a360c8c1d681a509d2235c3ff8e708b3b20d44bb45359256227c31490ad1a360c8c193852d075a0344898811b083a1b6432f447989061e5c3cc88290a6a197c32e841d09de44c423c852d0ee2435a29ac93b12862f7c5c1893302d218a4856897687cf016c53e8aef08962c6c96c8aab011a2c1425a8abf046e4e4451e89e915a214d407b90cb07ce1e64180859d12762f7c6568b8302d2422c415459d80b629f40238aab011a2c142258b1b096a2afc11b9391023228f44f4806b0cbe0d9c21394271626358c0d280d920221cba1f3caab011a2c1402d8a7d08962c6c25a8abf21962bbc51e823727224b64568853501f227a41f380471286251461f88eb1266220c4548cd9211e42b40b98a411a36048417782ba87cf016c53e8aef08962c6c51e808d046e0464582939115562b4432f841d07ce3e4466c43e7909e214c4268c49183a2f7c1918a4107ce31a229ac047011a2c1449c884f109a21446228cad125e38942bb86290c56121432f405b941a0d942df82450616016c712890f02162bbc586887f0b3a112c58d86c7230a4b4496c8cc91626300c85b8534848b112c987405b8b7e0d9443f859d00b637ac592810b1f5e14941a280a1835a28c202dc44b0142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec57c8aa1095625f45ef833112fe31245f3835113aa0b3c871866b12c6443412c82890b06212406b80dd01f50b3e00c813b15f22a84255897d17be1f442298f130faa2b940598ab507ba0c2c1e683c50662261c4998cad12fe312462287c113aa2b5c7128b5d0c9a192c57b82cf015e1d0c47d892305761154563847f00c2138402f848f0f0e2a2c9fe8c9a88ff14cc3cd85e488ab0d4484583e31ac6008c0fa817309d1114e1ee80b3156a0c2c1e28aa1095625fc6248c450f8204ec57c89d508a629cc08591f306922a2c81b8ac71a5e2bcc22a8ad717661a64712445583f6176c2eb8429104d114e2b4801907ba0f3455084ab12fa2f7c1988987126630fc4bf8c4913aa06fc62682bb051221242168aa1095625fc6248987187e00644be8bdf06620f742b483cd126606fc62682891092114c12c8923078a02cc55a87c107de179c85685e488a70eb469491f101fd10b66a4851d01fe0eac8f843ef861638945ae864d0c962e1c088925906910f7609d8af900322a84255897d17be0cc44c48813130a23a40598ab506a2275443a8c690fb21f5c6198ae50bce0cdc53981bf1da20fe41d5851302360fbc1ee926d1c490fbe09d8af913aa0f7c56b433782160c2c6f5858b08ea1a3c7d783491cda04c419b81571ded0f7e1a881bf1da20fe41d582c9093d0f76599858b158e113c29884ed091502ce0598aa087ab0f2c33b83ef10b6048414a909086fb0f2c5e791551e29006600c8aa0847306e42c983f4823313b421640a58f9a0e64956401980322bec57e81190149081e32287e283d727fc68f418983d6131208cc6d101662ad41ed87ef16f204641c087e6814b006457d80b3156a2bf457b87510fde0df43f3401995fa062400c813b15f20d4405287a712fa32b44c2894d12fe31241d78ec90e0a17742ef8af70f8202cc55a87510472081c04c828707ba327c37f86fd1d9e24f211ccaf70ea202cc9228ab4840f04ec57c867d09060d444ea85e708622b9443d908b08b21e543cc85470d120c8c8dc82a5036d006657e801915e902967fa8af7075e1f0409d8af901662ad41a88ac7014a25fc6068c49166a1c1411c8751040e2bd432486b10fc20c3c48987630d3a0f7c234913d1d9e1512103c13b15f23fd457b8ac7014a25fc60685df13aa1774579910f00c623dc1018899034a235c08d8351166a26244098c49188a42dc31683d5151631443658a730b36081c0fa865908a62b9422a893688a720142638ccd08570c0c1b343d595e62b1c2a7813b15f20d440fd8bd3040e10b42c68534847311e462e4189814a04ec57c897f181a17744ea85df166a1c3c101889908fe20fc46688b51fea0ebc57e801915ea26244098987126630fc4c2894d1892153c1a880b303120c8c195830301c606fc7688bcb24be0f540418197032612343e7418993aa04ec57c897f181a177c59a847f10da20fc2ee870f024223343828989102626144a6897d075e16fc57986351fea0d440f6842b06020c0c100835f24be245456384530d063be439f823903120aea215caf31fea0ebc09d8af906a2226c215863e8b7f34fc60780a48b3f167c2fb82ba8b3f25fc4be8c0d17be04143ea45459d1a05dc1c8838f02ae0a1c52642d195ee18d457e85f715ee1cf43eb90050dce336c98382d1080e131447885fe8a47166c1c344118aba1da2201c4770afd0e8663d9245050e10c2167caf70d6e1f52166c2d505990a466a88674803705ec00d4187834e104200cc1870bce0424572813b15f200645508afb075e0a4455a830b059e1e9c4be8cad12fe312460689d50bbe17741d080f50ae61e642a38545166a34bc1918821123a240454543a1830e179c0848ae502762be400c8aa10ed2153c57d83af05222ad41ed830b059e1e9c4be8cad12fe31246068c45069208ac5458d2f15e607ec66e90770a450a4609d8af900322bec16787a7074225fa00cc0190fde304a00cc1870bce0f6c00c418782762be4148822b15160d6c5fa813b15f22fbc57d8187156a0e862018aa08523061c55a875717ea0b8457d8af3059e0e8425b897f181a34fc4068af70e0a0a4463e851f061d164e0c981972025160e75d855909da108c08d836706063e4a2bbc6411c490e1e338838683df1b140f7455f81d20da22abc55701d114a618588d906130c241cb450b8a8e2342272c0710886159412d909b018a0e4226ac2e9035a14a400a42cd859a1392052c2cf096d028e1438281014a005426584d50145139637086e30c761394285899f098915563888120871b18b46058824859f04ec57c835115410646184838e81670e6c17f836b02762be41a8838d15fa2f5c7a68de91e2a30cc03283f507e64514289883b095625fc62488ad064a101484b81bd037e222a032c39b05fe230c46088a3115a0c941b99097059e0644059816700c912ae09d8cd715f10e361b5813b15f20d441c685e70f4e25fc010856715f50e3609d8af906a21e9c55a897f12fa00845ef8afb1e2a2bf400ccab50fde04ec57c89d51cb2159c2188ae5071a304c3f38af50ea21d7412f8af70e06068431a8aa105fe0d441cd8cd7240225fc4c389890aaa2b5c62489331026116422f8d11064a2b1c06781730abe29cc2cd84ab18e600622afc1bf2172347485683c70f9d0e365508567006a0f1409d8af90fde39642188ae5156a) (ReplayFast.packedGroup 6 0x33ec22e813b0a66347447d88fd11fe09641af883d103a18e410c82691066013418080e483331d5c1f840f986a22e9205ace250616020c066815d02ae00541eb8349046618748bb8584815b29fc2c88fa31b62042c7128525082e24dc041c30b03ca3f1c1a440558f4e12f201ec083028d00c622c85431b19005e1e58f9c802300f401884f7000a015400880170bb200c427b80ad153a00841e588c1134243048348f14815b02b435783e5016a397a056c011033e00f426e8a0d00aa00c400b844509ee1fcc915858f015a15144e08aa514d22a6c54f8911079632c422c89a10b9a1e642a389b7181a22b407c85df03320dd42ee866c8a8b00c422384f689bb00f40188782899b021400c419f899a067a226c5cb1125011637080450dbd111e78a802113410d961358802807b021401e43638bee4362156c0850b4507760ee82ac865f223489242b582ee1bd407040bb96aa1592018c03d0dee00f42c9830b002202ec1b282b50c0a4aa401e80110616164c3cf80bb06ca0ad43028d2d02aa00c41a481e50cd50ad605d803d065e0ad41b283630616164c3cf84dd07ae00548968155213615842a285650f621ecc2238b9b00e613e4226432f856a00f418585930f3e19044c9832f0c8a191c0ae8feb13fe1b0a197c03d0b260c2c3cf86450c8e057426e83d70e690ad601e80bb0b260d942cc883100de0ad44f88560856b02ec1b285930b3200f4418806f0ac60c2c26e815d065e449a05dc5930fee0c2c01e85930f3e02ec60492d1233102ee01e830b0f3e0d8c05d86470c82191448793ab110215942c940bb807a0c2c2c9879f09ba02ec326864b02ba0ad4197c3d7225a0cba15ac30b281e3faa05dc363007a004400b830b0b261e7c26e890f056a0f1484a81e50ca602ec88342b5807a004400b8085056a02b4007830b0b261e7c3158055184a3c1c49d83990cb610742b2812921361a6a1b1c59306c600f43648c09061613746ec887f0cd21e7c40f81e5225a0554335c54502b919a6018912c8c7b3fac650806f02f6240a31dc1e10612078a01ec5a30079178642c811a83f319440fc45bf8616300c60b81108b5b14ac00a45a38b9a0062145c28b15b5167e32789b88b2700442d145838c02011a2abc1b9079e0fd22a2c79f08261ce229ac0e30651142e27b8abc897b015458c44b7898612f40db408d8f4e25f45ef802903fa07d40fd8935096e25f45ef808d113618b458793f1180102364c4881312fa2f7c4bf8c490a7a1a342a4854b112a0f8c1f58841011a2b041cd8bcb064a06fc0de80e2811b17b460087d5011a4fc225bc97d17be25fc32a890104561acc06085ed180205a43ea83c527261cec31787430d3e23443ce864d0c96150c3468349051204448b98ab28963155c2b044ab8eea2eea204c3510b590c463ff871710ea06f44b083cf079a41c404342fb910a23bc13991790dc50b3e856811b02e60eb4192421b8f36281408d413b8242380a059c58d0ac100de2189244803304ec57c8aa106a200dc57d82cf15ee086c57980b3156a00643e887f513aa177c2ee84b712fe25f461b8c0d17be1d2c59a81bb06620f34382811b0f7a09647de87470e762bd4168c6491202244c93986fb05f605f43c586b11f550b3e550803715f604ec57c801913aa09de1d783510f4e3b242ef85dd12fa30dc3878bdf0e96048419883cd0b3d086e059809d1569059638d86430dfa37bc37d8fab254900de09d8af915420d440598ab5003212ac4bf897d188a31245ef8331059e2bd448589c30576221c0b2862d05a21b4410d92b90e761c740538037060207d441991ff04ed029e32880a6806f006409d8af9154212ac4be821b13aa25fc5ef8331059e2bd44e181650c5a0d44629845315ca02cc55a830b089e0b4448582bb130a25345f38c450812226c18183e3006e0ff41ff8ac70222197c5d8831d062110264ea840907c6300c05744538bc20c0c285421b85a21b4409d8af9059e2bd40b28019154212ac4be8bdf0662270c4858289109232b44bf8c49188a1f044ea821b0fb21f5434084b108a627f457284ef8d0e41f2258c62d06a20c0401181f50e5247fc0b989af09de1ffa10dc13b15f20b3c57a816500322a84255897d17be0cc44e1890b057625fc1a885f30436001c005910d184621a210dc0190fa23c4c09d8af9059e2bd40b28aa1095625f45ef83311386242c1448bc9057626244098985129a25fc6248c4506a227541ee845310ea1f5c258821a88a7084c55084ab12fa2f7c09d8019059e2bd44e1890b066202cc55a83c5061627f41a48341046e46ea1eec62d06a247fc15881fd06061f4c4d783e307fe31e2168c2cf15ea059400c8aa1095625f45ef83311386242c15d8887130a25344bf882d188a02cc3e88af71d22358c6a9912505a1059609d8019154212ac4be8bdf06620b3c57a89c312160a245e482bb11e226144a6897f105a02cc55a87d115e6059478983dd0fae0f14185809d15ee18d4229848b0a63354c263c21b03a2002c691448b846e0da44da8d5288a7042c810834887bb006457982cf15ea02cc55a873d013a2bda0b2c2cf15ea2a84255897d17be02cc55a80190fb21f5474883c50e762bdc185900d0e3a190c37e8b6101460e4490a84f50e4a1afc0b242cf81662ad4167857715e50b3e00c87d108a63c4c57283dd079a)) (q (ReplayFast.packedGroup 6 0x18a468e811b0eee0962073c97f13123034409880d270d0326312875122363b043ce86510c9e043c37780850f020324309852b08d604445cd858501ce15943b440e7802203ac07385a8821f0214087814b019a03ac3b440c98de218ac382911b00e21d4400a82ad00222c5c1f085a111b5031e760875101923b04063879d0ca2193c378808f1af5031e08a80f12236021400c812d0b9a446c38280f10ea249142398acb018e372c3c0877f00e22c1458685070c5a461420e81990966013c026412d8b9a076a063c3db0616031c29283490686005411a834b06c23b0c02683991d9104560788705223601c43a88897022a04b450891f90fd6069c0d5830b18d624041a1839906963ee4764897f160a2aac9c880da825b1d4408a812c83b72bbc4088c30822b1d443bf8dca81e3004488d81e0819349141d080f10861028e365887280e303241ed80c900e21d4438d80a70c861bec051811514b219e435f8392822b03243a8871b0c861bec0428b550a424912064c6430ea21c6c37d8071010a032435e867504162962064c7510c861c6c37d80c9022a3eac0ed8071254a1fbc0ee87a312fa32b4042801912d6150c2e693ac83bb021400c85cd14cd03263a881dd0fd60f6c3a881dd0fd6315c38d86430df601c44e786750cf23fcc35e80c926a5077638d87510c86090437d8071010a10c430981c316aa077435e8a5883bb3eac3c686bf1401076e32187510e361bec04281db09e6145c7d584db0d7a0e2a0edc1e300e21c6c3a887ef2549045617586a7038101c638d881880b30d84365804f0271007604280190bce10c478f8aee803701641ed830b010a006c04a8071069208b416f8233071e0e5c6b2817b003901c600d809907b6021429482e30506491403881111c4a15f4209841080e3006c042809907b614a417181ee80370c2c04283db0036045403881e90f3d06460088b1716222c0c9a1941a822b3fac08a81908037006c18583db00b20d0c1a4822303ba095465e81e524ce10c41c081db0c31077689a81dc83cb0c2c1ed8349045601640428019248a173458282691619078e00881e1810a067e7868b1680370c2c1ed8349010a067c0f181e100360e5c0d392450ee632220f1c059033e44d418583db03bb3af480c419f86160f6c1a4879f03ca08d4348864b0d2e2e1c92291f90a363b943c6406d8b9a2c3202cc06d06160f6c1a4805903c631ec16f8ebd051a01cc03782ab06160f6c1a4819f197a05e432288e7002a1d7492281db8a361e3202cc30b07b601b41a4805903c20b7c1c28fea825b4a9c922405986160f6c1cb817b00da0d2402c8085191a04b40ee821f033e10c400f8e6d03b6006c6a8867b012e162c2c2849708f5087e02c806d025a05ec646830b07b60d0c1a480850132025411682e705b208cc00e84a7043e1af423d8011010a0da46d88ff4843f1e3433d84f9043e14e424a8586843f13e4782853883bb0c2c1ed834903ba067c17381ef93fe49120eec30b07b60e5c1a480850c8e076c00d81a70521067e11a875705d61a9c922852524ce47e2096c01102f6323418583db06860d243bc822b197a0d84128867b078604b40cf81ef0b4e09120cfc0851fe904b62188585248a162c24b875d192d01b61ed830b010a01b4184838e80db01b41ed830b010a0454171924513fe087c08841159fd60a340378ca080db0f6c185808500e20a0c0364071a57a006a036c05900da491403881130eba0052038c059061602141ed863b14720d2c03887a712fa32b44b580f5010a04ac00c407180220214786406d80220c2c04283db0c7628e41a580f50bce10c4786808500321e9c4be8cad1e3e25aa02cc01107b60c2c0428019162e01b40ee924500b2006c14181e108620d2451c8aef022a03d41b0812b133a3ee202cc3db061601c41a489bb06160f6c038834903ba49140368085025a0b7c1c7817b003a030c185877907b60d24119809913fe067c23d82db00b1067e008830b07b60d0c02c8db106d104b618583db00e20774922806d002a149428d812d071e05ec1758c8d033d04b60ee924500da005428d852506160f6c0388ebd05d6067a038c3db0616021431e801101ea077492285e700da2c5c1ed830b010a026429482df04f228e41a583e514aa4ff4650807109be1374577910721c604b482b8ae089bb021400c858118e21d9a1f2c08507b602642948279078607740428099248a01c426f808513fe04442c08c710ed1077603683db061607741f284dd23223faa26ec085194201bc0bd8d1918f50f961ed830b06921d746cd41dd80da0f6c185808503ba006e1c7801b072d077603682e31b79061e18184b680db0f6c0428097012a061c0d581a30a524914036859703ba07a43b987750ce9061e1ed830b0692061c9229267034e2fc20c3c01106160f6c1a1834b0692084c58b8b130e76061c5c38e6d161a251c98341878eae025c185801f030e01b41ed83430692025411a87731aa20d84128804d0cf6103c923405382ee014a134c0110e762c5c1a183490696237210cc6fd01461bea0cfc343069208d465e82550f19066600888db162d04ee14383d70b4103de51e8940809b004458b823714fa0d7457789e9010a00642a18a3d14ce1e9c4be89871312173c2e585c9195a30fc4998813042e15cc6728c310c5203dc2278199161a) (ReplayFast.packedGroup 6 0x3c6c048822706ba29a419c91f302a2075c5568f0b0fd5075e78d835d14d20d2c08581d704a60f040488339198625348f9830b1532089c10983cb1aa60da45538bbd1de10ce678d821306960d74534810b04a60f041e2833906d2113c3d18985129a066c34443699e36089c085858b2536357c3d193eb23a60062048c34b1e360d74534810b06120d1c185815106b60da42c580910bce1e8c4be8bdf12220f8493f4369878a0544185879d06963c6c1ae8a690216075c12983c1089e11c45de803527d630ec5538e011de10d6e1e2835d14d2042c39d84d50b16149c3d1803512fa2fec9f54253845648ec1a3879d02a211d493884d50b1502161a585690c3e094c55287fd0ad23c6c1a58bdf195a02142b78573089e03d41a3923b0616054419989110ed64a12042cf1b069621bc04293eb122228843ec42538ad21e8c733897d01ea2f7c656834719f60f144378c690b6904e62b4861f1e36084c11583c102722a6c22c87a3130a25f44a6844882733c6c1158138820f0d441ae8a69020e0d2c93e834706a20f6409b413986ba025c53441338b8e0062051c7a308b225f465690a520fa1d1c3a48260812f0d2c78d81330782094c1f293eb009e1b2c623861f153e04e41ad83690f4625f45ef8cad23a22a9c38e8393153a104405184b9012e1d4c21990bf014e39e2208c537242d0e4e2a785c9219e006422786f31b490da61c9836886b7311c1ad43e58d96013c62381390acd094e2cd8a9d04a62ab41d0c0850b920062129c5950c3e094c1b4c4e7154d094e2ca8a9f0b362a7430f8f1b0d9624c41a583690f4617244be8019195a404c07a83a10ca2193c12943a186161c748c5801507b20d0a1c9c71d0c861efc90b43698fa216541adc61f026f332c4884133867604cc2cd93da8267332c19e801d27d604cc54c835b1efe0062099c33d003a4fac78d804f0d960d2c6238a9f02723454634873b078a04dc3278b27026600621adc085199624442f38deb0c3d04de0a8834b1ce639e409b80e912e90cf619e8b2700310cf6553835d14d20f0404293eb1db20cf454f8ccb23a10cf608587a3130a25f44a68bdf1d52336a081c6b304560fc494e8c6f082e1e74081433b95560d4409643358a4e366c3b782e906910c3e2c58519198e11ea184c10b06c20d12171c79d0c9a08cc32582aa85b319143238110813706fc1ae862901360fea155c11106910046008848a85230044839428d8022157a141c011118909e6008885484d3004448240938022024a128c01110c900ee008803a848b00448624069802201a2120c01109a508b6008833c830300440c042238022318210fc01111a9082e0088e5483df00449a141e580224d720f0c011146907760088a4483b7004436e41c1802233b20d5c01106d1067e0088a9282bf0044588414b80221fd2096c011162d04560088ace821f00442d340f180222bb206ac01115bd03260088aa8818f004453d40bb80222c2a038c0111605014e00886ce809b1924431404980224cca01bc33102d20962017c169057d0076042911b0ed2007401b802f223601c43a8808500321b44024864f16521bec20a81e30b9a02144b5801913d22c3405d8053009a1b2c2404049802200dc00e911b00e2021400c806d0092067c3d1897f188a328c04280190da225ac15680528093446c01b8049055a0132024c011010a446c0cf80850032446c00e803700da1e8c4be8cad12d60ab405d812b009e166c07a815106c2012205dd18503b5014e3d1897d195a17ec2a18989102626144a68c1d12fe31145828a950b9e172c618812b0c5a0d6c22e8ccd017218dc06a8193175a1ffa01bc05301e200dc00e911b00e21b4411b808500320ab44f48abf160a2c3455582ff073618b41a8863f0f4a25fc4c48c45189222b4468895f102647fc688853d0a9607d4346835f1112225441d93e3179606fc8664053806e1d44922813b086100de017911b0ea2021401b8099012a487402982870dfa1bfc3ce864f234a030c05d876880e7004458b8abf160a3dbc54a40538022021400c8071223617340638b16806f1d4421887eb006e00d4008801d005e01c43a8846b0a3e146436786ff0f1a0aac251403788621d443f5801d0b160cd419d879f0ca2167a00ec02f0ea201cc48980370022446c042819f0ea201cc017830f00a6415463e89130c920324359924504260dac25d911b00e2021400c82ad13d22c145778a67152a1e8c2a1835b12fe26144be88cb183a32b42dc8e39003a172c2e7818d20b2039e2f0814480a700bc03989130ea2029c1878649223602143f086b11dde057c2348a11227a3b3c02940c983821a72039c02f061e1d4432486fd223601c404280e718be01cc89e89f50d6603240f140e78022192488d8071010a46bc0cf80c9810a00642e680c7957e2c1454a87a312fe3124853402f810a1c8406380c9005e1dfc37585d318be2e3a064c011010a0064038911b018e03240cf85cd157e2c145778b0d0a8618b466682ff15550326760911b0192039c042810b0f3e05443b4859101da3c3a073c011018e1c1488d810f055a2c5c55f8a7d01ce203a087c0c72236021400c8cb500221d441e287eb08620b042f3807122361c147608163010a00641e482ad13d22c5c5828b0d147a29f4316835d0f461a542e58985130e26244a689331026))) (q (q (ReplayFast.packedGroup 6 0x67c365878c89230e6409e81e484f312f428583cb0f9a0e6432a8279095e125c2ae84b908f604f42a680f1092231a225cc521097222f430c80150b2215f42bd82bd04660fc419981ab068912e60bf84bd0a1611c407884b9025e04c472880050d6633aa25cc399018e005c06444af81224ec400c44979fda390c9e7847a84f312f43e683990aca15841e98019027a09e428583cb0fb212464d0845b915a07921e9cfed1f06116c23d8f0502f639420ffc7cd073212f432a921503fe031c1b780f1073e045403e83c90aca15847c184370122006491c815b02ba22f46bc43c99c4a0f06326864b01d101f60af80bb052201f48e8439f8b3630e21b7c6550b2243f47b8855d1f0610dc04880e908c60bbc64b8db085df19349bd41ff897a045c0ff83c5079e0f3404082ef134502060af830504da02ec0408e90860b0c2c0af80f123a20dbc05d42ef861603241a781171146252c8f882ef01e20c141b7ce250c9a192c0ae83099fd627fc23d430582be18bc05d829123a24b6c4d08115105a1cc421e84bb0aca1b9c84d8e7e85df30ac87e811504da02ec1488ea518f246e422b426d9c4a0fbc32682e30c96118c0ae859683ff032408b84bd1da222fc5ef87d90103179c13c847b09ea249a003c15f05961c2c38482ef060a02040034187a5b603c475282130611020625e85ed079a1f6c4d0882d1196268c0af8c2b0b9e08340d280c910be173c31780810b5e44440c3889c81030204373826d0d1a11340ff889c800f0c1432a822305de0b2c25e85ed02be1c2c384862f18561c141b784c10faa268c4d088a3105a1b9c2e787cd041a080c1cc80c91082223413980070602072c19183d306510dbe18282cb097a17b432a822302be1c2c384870506de02ec74889a910260e7202bc1bd0372015a1cecc2b0b9e1f3410181210732032444c82bb079e06e42ab83f7069a0bca1b7c65504460b2c25e815f0e161c24382836e86db0c2c1b6436f8bda30ac2e787cd02420e6415d8183079e06e445e87db060e23221b6cb2502162c84712430582be0b2c25e874505221d0c39d865504461c2c3848c2b060a0f3c35b8296867b33745e54305897a17b438287d91352204c61580c9060a0c1e064834b069a040c0cf430590ea048415d8d730aad0bbe16584bd05de0b2c25e83cb0caa088c0af8705115a0c1436d85b30f9a0e641bb4305859612f41e585ed1856057c384870b060e20b4465836b0c5e1b9c138844d06de0c12183c8cb115a17b43a187450dae1b542e78121057605042dc879906f50c1625e850b079618bc06482ff060a22b41b990970dae16c47794305897a142c177c9a11efd0b2e32a87f9044502ae01a876b021202aa14bc5cf0235056608491090fd643cc0ac801483170f0453e413f95de04b44f58ae0821b0a5c266801d0192062c042813f0b9a2aac39587ef1726304c0b6810d153d0a5e2668b4f164d062e2668b27027e0324042818b1312204c4be8cad052e13343f7920b18261f2c54c829506a60f141cc8307153e2a041f98b3f233e04ac17782be852f04fc2668501164e1fbc01a8c1283171e9c064413f803a133459384cd027e150c182413f83160324552849715460cf43d2897d195a25fc4658c450fde2a9c41b8971052e1cec39f874105760a2409f8ed70cba07341658dcb15310b2e4e084cd060e0d9c14a83ff18622a7a09fc4cd13821c2438586d50242482c54c813f0c1e159a14bc0c9154a125c551833d0f4a25fc55384cd12e2062c4c2894d105a311441b89c1257231e40e982970e121c2c165920b15310b2e4c2894d154a27042668307052a2a7c2e78ba7036d0a5e0e98ed70cba0b7437083ff05960a5c15d888707c60c1c139418b81920cf43d2897f105a482c0c5433d810a0322182ca9f052b1fbc24885668367482c00d418b95320f242668141154e03244e087a512fe25f44c488ad1196204c0c5839d073e06cc3cc854b06f609c425b85ef089906ce54c839f073a232c24b8aa3067a13345538837154a27044b88305060e0db425b86e70b721cec257418b879205041bb837507e60fd414a82710f320c1c0d9818b096e16e219ecaa701922aac19e84451d8d12ce31a82c52561128e31a873f17a9125e4de82ad155504060808014845308a42bf44038d6608ac20140018602000224ac65517d50866053821886a71fbc1a9448b8b561872240c5ab0c2d00662e2801888f7170400c4473a52200620aec15d0031054e0a98018829f053c00c415582aa00620adc15b003111c6306801888d7135c00c44638c120062224c4d900310b0e2688018845f0bfc1174025804a1fea000c0010585108600f89fa882b453c21044118b561da21f2c5511f6d0f861a787e887832dcc09641798d7e05e205ec02701790ec60a883b08727054460a436987fe118a1aecc4b10550d6e015880886a300a440343398f4612f2189c64b24e10b8618588d884a71d6466941d78d9624c2050c361014104e63ab82e0820f4fac25e40b7881e0c4a050c10b04a5025e8f980a1061102462de8018810b0d4478d834b06ba29a40488a9f0c3e04e408380851536013c04b81610d7248ec05b896c810b024454f8139010902461ae8a691e360d2c0858c4704a60f040488213044e075c39d835b23e6330c1858151129a2a64345844f06d2491c1e593ea83af) (ReplayFast.packedGroup 6 0xf0c03a8d1701762fdc1e284e486ef1c3438780c7037e30ac0b188cd04060d7c44c83fd179603ac04788c3019a246407a811101e20a0c2b9431b8d7e057c10389151ff219d42e180bb0c8e367c5fb82f905ee0f1403a808f1fd50b9e091802f000e01c4382812d05ce02060e884bd018e03241a786bf037e057c3e68399242a110c68b82e50176227c5fb8bdf078a02a404042e7800e04b401780c7037e01c4615870501aa032417f834f01ba142c17381ed0f9a0e6490a832b09c2312446085db1646018a173c0d505ce485a18bc15d01990b9e2e486bf0cf619d421c84f50c8e057400c42a18bb6018a0f5c4cd03c7172406a412383c6482c0e8402f800e01c401780d50542048c0f542358b9a04b20f5c2fd03a20f6c3cf86410c8a191c73c834306920d8411a82e703d5048e17e85911b623e8c0858525019210c401a82ff0692142c16f801b18f6389490a844302450a860038071005e035417e83170542164408592b70f3d0c5e01780d5000e01c438283e6854303c408b802f01aa12f40ed8799000e01c40af81151f3202ec2bb81d18922142a017c79705fa001c038815f18561c1401781d1097a176409684f10b92176c3e68d2f01760a4403182a1078a0f2c8f9850b0216389485983490c8a08d416f815d072d0a8614d83990dda26844d488ad105a204c3738bad09760d2c00c813d06ee142c1bf8fae84c3099c90a838e83a317640178295025900be08b85d90192001c096828301e21e6417e80710e0a0bfc28581d111f6257416584bd09e21c640178261134626a44868919102615bc2818533090a1564313831716450986078833118d21f540b483c50e760a442ce84a10d4e3fe42418421094d00be18182ff0a160b2c25e802f050603c42e48c270f9a48541308919134631a41e2830484c30c0c1808799185615bc2b980fb108e0f8c845845d022a02ec21f8610805f03c43cc892f125624645ef8b830c0e00ba0e8c2ff0a160a0c07885db060604b43cc800702be07441d582a104c212f4165c7ef0ace0e046e54261847622fc13083cf03720fda130c84501f61adc7118e4a84772f7c5c1803683a330ac08fc4f100c7018c24d402f8f3203c4141802f0ae5032e84d856508764b4c0ae400d89760242003c0cb0f320034003815f059612f43858709023e0324180830303a2268c486823b06360c7418b80df06b6456211dc5db06b615620e8cc2b0a3a061e3eb8745066230cc15d411f897a057c0648c2b06020c0c1e783cd093e1d0c2fb87d5134220b42ed8203023622341af8273097e2e02065c00d0a16001c0af82cb097a1c2c384862f1856032c05d829103a2150429d80f1030e0f141e683cf061608ec06380c9037e0dec1a780dd109e268408f890b04c203fa11dc10b23e63ebc1a4819f01920d2c10981fb08c23a920c3c00703a214fc2a0815f0c5e0b2c25e800d019602ec14883d30e1630ac37689a313422434451894b105a061c0cf8edb1d4a31e41b3888911e644945c085091a45061e006850b0616001c0e8853b01e20b2c25e80cb052202ec11d8c47030e045211dc00702be1c2c3848c2b018e08ec06441d1859612f406580bb001a001c0af870b0c5e22744d186ed097a057c05d82911f1a17dc2fc862f11a2252444e895707a60f3415d8887093a09cc0e88d52893b0aec478862f1702348c2038cda87a717b429e8f8c8197001c2e480ca874b40dc06380dd0191032e003815f059612f438587090c5e30ac06580f1050614ec44e89a3201e176c25a87d48197003428580cb047b0f1413640cb800e0b2c25e815f0e161c2406480cb1186268c11e437b97ce312411d423d819230ac3eb8c33047a1cec3a2805702360c1c8e0423d86621adc3eb40cb8e161c24615890d1146032c063823b81ba0d3c7c98d9d0046046c32c85710ab1032e49f862f206e0454050819f03f62e7a01ec09301ea3522006c00702be0b2c25e870b0e1218bc6158491007a179c2f685f90bee03241e5823d1146032c28e82bb04de227431785410a7e0034031820d11ee217c691814707a6256a006c53f0a8218bc1d2823b06e607d4458800d12b223dc69140cb914618bc3a2889d202a1504065423d8192057c61588af12ae0dec1b9823d074a12d21bdc15f185609bc24f423d86f61b9c09e84bb0265032e61582bb04a204840fa823a807b057c16580070922032c01e80c8844711c42318014807b12f438587090c5e30ac268803d0e861d1411180f10a76227411e88af119e176c8098121093a0aec0c6837a84470f2c79384b8807b134425e870b0e1218bc61583cb0b92134c2a0853f04461f740fa89a31342228c456882d04760dec031820d11ee217c01e8d2289a712f43178ef289a312f41e582710dae12f438587090c5e088a25ccfa113ae031c050819e844730ac77985710bb6046a065c6550446057c38582cb000e1c143848491017612f46158f8d1d22150429f89a1115a0f2c2ed811b0f9a032c1af449185fe03221e9c8b306f5001e32a822301aa0b2c38280070f9a07fc13c84910aca15841e980910032069c4ef4491897a142c1e5815f01761bb44d48813134222b41cc84af092e1574248847b0a4212e42c880c72182032225cc5e7097a0f2c0af80bb0dda26a440980f113fe01f43b781150b36031c0df8d6d07ee31641ac82ed0a5a)) (q (ReplayFast.packedGroup 6 0x3a443cc830315d2181c26d445589b2045c04287a7130a25344be855d025204c41e48c25078a0d1c10984dd01471e9c4be8cad17be26144a6897f1892311465192f7158a3ef40b48249201e3adc76c80a305764ab4584830308a9137696b92d50fa63a9226dc2bf0ae51366087909b0862157211ac155086215942ae80ed021d03e607c823489af2a7c54c85fd076d13563d3897d17be4cc42fe8ab315d23b746f444d3954e2a6c54f8aa50a8617f47cc42b7897a0324078850b048a0bfc15b44b595122ed40b6443f953e17f448840f981f21e9c4be8cad17be25fc6248543087e472c2fe90891706502c9ce908b02d22444011835c846b175454f8235096a2aca0bfc17f02f615947c1801889971f341dd92152136156c8768b3909fe132c00a83d9035d13467c18dfd0e01103680080908773158484d840d02fe0ee44f88386881b1034287806f070d12fe84d8430896b0e6c31f44a782fe05ec24dc4310ac9125e1e58491a7da4cc2230d3772661116e29785eb0c5110fe5388a6b0f2229fa210c4210ac110e65ec8662886300647f6847a884312bc24b855c881f17a42f68af087fb2b245738e8115fd0fde2f6933087c32c1c2838b0e87b725442b243d396ca47d21e1cc430f990ec64948b3516350e2e0cb8cfc870317b47de437b959a278418843778cf207b46b443758bde0aea1acc1a504061a3444c889b06322f2a1abc0750ac205fc3e6425d88660972194c5e5041a2492190c46b0121070631581c10df90c6e37286e10e861312182c15505d220e40ae42e98892193c37d42b38c9a37e2153c6411bc10a8637d9273058601d214dc0cb023e07aa146c14f08f509be39d91da84c3055400c424f8a8635140b4860723b20dc44e3423581e20d5c538401b80362afa104d2150721080640580cc83d7057423d40b78d4e190401682eb1dca02dc3c6415982d218520a3c6410d4e247a091c151051a5032070c7cd00630c842b240078506045401880f08007000c25e84cd000e01c44de8234818b36c4a008fa280c7000c0f584bc808310943c6824f195d00be055815880070324091800700e21a9c320815f005e0314020819f0006142c0a380d500c614f4070897908e2247a031c0710d4e19040cf814700c6179c4bc80e080c7067c03180d4828f035407882830a76018e2788147113e176c61585d91a36018a0a3cbdf11361b4c3ea400380060106382800700e2031409180c90d5a190406a84a1117a047c339822b0dd2103c0a8804107620d2406383c51c8a3e842854123818a0354017800700e2057c38280bb0522048c100814702d60824121c6350d7e047c10385e704463a4417b89a1105a08fc3e68019242a12ec1c584f30dce05dc3c6826705d20e5a11fc15d0f9a191480f9214840f1afc08f847b02ba06e61c58090828f142c003802f018a048c100823702be02ec31a829101aa30ac6f483cb134626844d49015113a22b440982090f82051c1cd80c8828f15041b9837504de0a6c138857106ce22444ae885d05e61c641fb805f0372051a100c15f01760f4c06a41238176031406a815f005e001c03881230a1605ac1e9830b1c4a4b4c32282d902ba11ec2318223043e4a320b5c0f1050650ca091c7d10009047e3238b5e8197191421d8672818b001c0af802f0196031410080bb0522048c4d38933134222b44d1894b0c6a031c09680710e0a076c08f850b07ce04543e6921508863f0c63680f0823f0f2c0968c2b0e0a1f341cc837506e60a6c08f84eb02d6018a08fc79b023d0806065812d000e01c432087050d4e19cc21d8f7883a3045461580f12116172c3bd41b589c2098480240c5800e00bc06580c9069e13c40df812d00e230ac38282a7018a018c152923116450316064834f037e045c0af816302d61f340da92150886345c2b280bb2136096c87689f1018a2fdc1e283971fd60b7c94481e0836b032428590c10796116c46040cb800e01c4017815f18561c14387870d0f8617342ef81a50236080c41f886d113206d40648117037e1f443e0814b02be0d3c0e880cf0aca110421d8443022a080419181ed1ff202ec5fb83c50796142c0a880cb06364de4893872c840306fc4538c491266230483883e11da20f3412c41d1869e06fc0af8325114a227c4538c49129a2f7c61f88c1024a42147688bcb07f608fc28583c51aa60c1413680ba836b153c0af8071018e03240da80bb0c6a048c4d189a111462274010850b169a0ca419281ed069a0c2c1038201038e03a40ae81a8836b031c1f387d10f82052c3208d170d4e3fe43398d9f08760acc3968075049e03b47b892208247076c748402f800e01c415081d1033e048c25e802f018e06fc3cb815f18561c14064800506020c0c28584f1048602ec17381b50bce17b4065847a85cf0e641d787cd0259090e0e88123000a142c003857700e106d61ac873d1d222fdc0da89a3134226a41e68851114620b44098b2307f6090c06c81a502360d9c442825904e612fc3734243824a090c19542a787560eb403142a1805e031c0e8819f06b206fc00380d50192037415384f105410a9e15282a7190a2c8a150c5d918560a82104c5d90259074617381d1040b176406a41d1800e01c417381d102461f040a58237097a00bc06381bf0f320bf40af8705019207bc1808303069e0c6c102820906ee) (ReplayFast.packedGroup 6 0x204c499897f188a153c2e580e50263389418580850f4e25f45ef87d9078a4aac2b081310afa0d0c1a4822b03550266185839703d2499c7f58099091503962e592ab154e29a40ac85cf037e20ec08d80e50c522c8c08040a3800e022c08780850f4e25f45ef87d50fb20f14712830b25560fbc76c85cb014604c604287a712fa2f7c3ea92ed0c561f641e289891026261c499897f119631143e08565083a104c4d7865b0ca607d40fe837b0daa07a46c3844c81470c2c84d80a3072e07a47f5412f8686100c0d5410f8bda022a081ce2507de192c1eb83d9022249742c540f989860f8a051c30b213602641eb80f305c6218c1dd90ed0b15022e1b580070a9e1f0402d85e708e2088c16080f901162c5455684bd13da041c0568b0715a6341c0df897f130e26246228c3f1266204c6b18629016a14bc69488750326079a045c00700b611c411180f90bce1f040518c2b022a0324038800302be091404589a3134e24fc4288933021e040c063410f9ee203b41e1836f2429040e2a7834f037e18a40808125019e05cc2b280b5083a07f4330410189123b5a045c7d50fb2022c14840f9850e0f4c38e82c3242d02d685683288147001c02d8463014615842b2857d1f06098462192030169028e00380a30b223f0c07683c3242a10dc07482ef0189028e02d85e7010a1e9c4be8bdf0fb20f141118463213610c400c855d0afa0c2c712826d2512020c20c812281170f141718e2480b7103423d80910b22426c67f4007800e016c0518aad097a041c47a8ac1160e335c1cd897f011a022a051c05b000e028c38e80f9019203c4038850b05060bfc1cd83cb1e2a15b44d08de7038103e6051871d00b6001c04284d70f4e25fc4be8c4917be32b470b8c0128164e743e980f9011a2ea207cc2fd0f32175417f8b5d275d028e003805b056e02143d3897d17be12b426b897f188a30049ce862f1c2e1cec26a80a30ac21594087841d0cbe07ec25a83610205028e003805b056e02143d3897d17be135426b8e170e76033c07c80ed07820f0c016879f07320bf4288405b800e028c02d8aad097a27b408388f515822c545838af119ae0e6c317919f12fe4ab4666863f188a31244568a15083a151c688865b03ea1c240b9822e8147001c7aa871d0f9a0e6466f817f077a394415782b909a215942ae80cf095e043c224812f026203a43288b570eea0994002934b0a162a640428d6880b7001c210810f00b6045406480f100e2142c141839b07963c5403e89a104f222b462181e501da04f424d405b800e108408780850f4e25fc4be8c4517be016c2b2841d1f0610c404881a70bce186412f93310fb214941f8939d000a12549a5865e80b70214210855b01da310c02d933112220f045f980a480b7187c9f682ff0149001e051871d0f9a0e6490a83bb02ae016c08a84bd019203c40388101019e159420e8f83095202ec740862d000e245c18e8666820303c42a18283019204541858b5d01763a04658862d063e2fa40038917079e0f340e989fd18920d3466e405b82ae120404287a712fa32b402d8ad315e23a04a138b0e80b702143d3897d17be055c6008e17078a1cec73981ff02ee016c2b08565021e3e0c27c868509520a1c1c2847d019a14ac080405b9ce603a402d41ff8c9e133c37d405b821e016c84d825b21da15740d78f8309f21a14254828708fa16b20abc2c3003204a6182815b16c9028e0518115097a0324078807100fa04a4240830b1c4a192c326816d0ac215940878f831bfa2e6c73c84f90f9a03341bf8157117a0e0a0b6ce250c9a192c18583c9183603ac06180c718860b9c7ce83c5069208cc7f54129814601c411a8c4303fd028e04287a712fe26144be8c451892253465680a3155a27b458a8b0715a62bc43178d63043a103c2e5812b0a8605b484580b9221a0d9c0d283ad02e604a210ec0a3162a2ab404287a712fe31145838ad31ac618bc57889ed12fa32b44c2894d1892153c11a83c3073248542708129019e15842b2810f1f06045c04880010bce422c0b99077036d04a65838023064a33743cc8a9701822c3c67d8459177217d423340a3810a1e9c4c48813130e24cc4be8cad17be25fc62287c1043a120470b8c010e761f4c1e280a30ac21594087841d1f06045c09487cd07324854270843709f20e0c1fe8e5309a6092426d865f0cb60a9418e837b02da02a45744383861638943268b871cf20d2411986990b5904a65cd8e24814702143d3897d17be08746008e170fa61f040678383022e03b41e18399242a1384051841d0792092426d40a3822e02143d3897d17be30041e28e170fa61574094813107920d1c10980a28707033c04287a712fa2f7c10e8c01078a385c3e982d50e7626244098987126632b44bf88cb189231141b587c1021e426c2ae841d06160e441cc92150776138421b89f121da3fac0578099268a0af41fe8e5309a6092432f865b03fa0dec19286d50f321a4a10ec23518860f0c90a84550ac215940878f830862480c27c809106fe0e0c0ad815d247227fc12f8d79043a3b94029878c843b0d8410e4455846a0f0c90a84e107321f0406784d9022e115420e8f83086202440ad85e713fe005428083c909b7394c04287a71312204c4c3893312fa32b45ef8985129a25fc6248c4525ee197c7de81690cb60a9476c837b064a)))) (q (q (q (ReplayFast.packedGroup 6 0x44444099427017618b404c82e7018e085c7688ead079a114a07cc71d0fb240341e2830b0f9a3afc90a83bb0a4604bc1c340ad80de0a0c078807101920dac003800302be091405689a31342232c41680f90a86444444e830302060f341e781310986130412841318d261d0c36f4103819202b44d1815f01e203e42a1889d06060bf488889a910262684416893f000630ac1b584830a9e040c14886e10dbe130c1b3835f1112234c5cb84010cc20c6418a83f2820702b44d180c901e203e42a191111342232c48c828309063894326864b0cfa150c6158ead2112343407a85b9027a05b406640f99352204c4d3893305060324615854f0f820264063834f037e0c2c04183c51da221d404d40ad82be0a0c07880c918560dac0b487d90faa0cc41e2873b05221d0c15d828906163894325864d1092020c057854301f2245c7569089089e03d407d83f10686045c0d5406f810a2f3c05680070206163460083c500de02641dc406fa1fa48542c6830b1c4a0e3c0f4838700de04c43298b430ac504c61698bbe820702b40428007090612043d3897d17be300470b810301320ee438e87cd242a0eec097c43d0a6e0714265856482070b543e987a7130e24cc4be8cad17be25fc4658c4906d6040c09789d115d62b9c76e860302b21d0c57482bb05123894325864d015e03e43cc868d081207d416783e9064503e6465910d01f21a4a097c2d50fa632b45ef88cb0a863ab41c58b830512237c00491d90cfa19fc9768907221a114a004c009080e1a4a081c2d50fa62a7c55391d10e86150c12780090205043e31684528207130c34940ad800e016c04c80ad0b1a03967c284bf0ac102b60038085009a1e9c4be8bdf0616320c041409b875602d204cc59b073e158490a80ed0785020e02d8083242a0eec21e839f0aca426c4f8830881070f0c0aa839080f7021c7b0405b8e3a1f340ab921480a705744ff8fea809b179c23d81550786485421e8450800f001c041804d155a12f408388f515822c1c1cd805512fe261c31f8c4912663444204808d13da2ab42a787c10136016c53f85e7037e036405a404d8106001c029804d019201c4285807b06960d341a7819f018e02842c88b25021637ac05d844f0a4a122c7bf862d035a268c14c834680f7045403d850a812b0284063407b8bda0f2c06482ff0a9e3ca44358f7f000a031c4d189a90b222c9405088a31296204c22780bb236a172c805862d21b20004233404d8106014c042804d1f622aba026c0070106014c04285ed0f4e25fc4be8c4517be3dfc48887d50b96271455b873b01162aec04c8a6b0b222c946f58525009a122c04a90b700f61e7a04cc7a712fa2f7c7bf89c5130e24cc2e58989102625fc624809906060234310408b82b2358c14b40538106001c2a787c100b6179c04d8053018e30ac06480710a160d3c0df839b2182230c46388a31266307c71a81fd0169014e042800701061e9c4c48813130e24cc4be8bdf00b6022c2f3847101363c540298a6a81373dc47e18f83095d014e85b81bf16ca1c7417487cd02a204441cc8b5d07ea026c1e28cbd00a5022e04282230bce10842be857b0f4e25f45ef93310fb21f541e2873b0579020e003836b0116020c55684bd020e02b456981171a0e06fc4c2898713122534499881308b6039458a871d06163894a1385bf0c562c3c08187cd07323b441fd83c5058e3dec1a481e70356095c0c18b650135040e2f385ef0b16113c34181950441039604184bd000e02b40458ad3037e2ab468389871266116c4c48813187e26144a6897f188a25f4583810713da18bc6b1830b1c4a173c2e58203024222640728b0f02061c143e683991da212cc5e582bb03261232081cd471afa07d41ac40e5822e2c1c25e8aad0182192c32681ab152e04441a281fb0895028e712864d0205020e04580070106028c03880e51c4a509c32780c481cb17b406481150e3a15a4063834f037e0c2c71294270b7e18ac3278651017602bc86c80e51346269c4d4893f129624cc40985cb0c5214b41738ed107f60f141e682ed06920d0c1ce82130356095c0fe86b481cb0c2c0df85ed0e3a05a43ec87d50c060a241e2873b10921f341a4834301fe48540d5825704aa1e3429684f90c52159449780cf0b75028e041871d000e0214051859100ee3ef439d80a70961028e04280830e3a022c1b580070f4e25fc4be89871892232c5ef89332556043c0b487d90faa40341e2873b0f9a0e6490a84e103fe05dc05785bf06920d0c0d5825704aa1e342e7852d09f218a42b292cd228a033c82780231ad207f4106811b10be09640a2850d089902662e781bf20e200dc023811b099207f45918d7c8107022c0038099014616447128fa3164a042c29284170916020c10f8b868147022c04c85ed048a057c00180710192045400380c7069e06fc71280a31346269c4d4893f10a224cc40985cb0c5241c40808125019e159420e8b9b0cc20b9c0fe8ed1079a0e72051ce25061617b40af80a90176192c32681030222499c24587d9078a04ba04cc085179e001c04c8591021e1f641e28e251f462c941b692b48133043c042808b000e1e9c4be898717be24cc3ec83c51c4a028c04c909b034e122c28081c10b9603940988aa283832b345368159037e23ec0bfc5cb23cd039604287a7130e30fc4be8bdf1312) (ReplayFast.packedGroup 6 0x179c238822308c64cc45b28c570a72487432186fd05d2070c16f878d0d7e0782041c47b012205ec902406f810a1e9c4bf898512fa262462488ad129a2f7c656881300de155c78a8ab9155e2acc8f28e6708b233ec854908b0f2a151c3a38689057e46e41ae4055860210aa026c031000e1cac02080850f9a0e6490a84430aca033c6b4837703da191432385c30d7e048a018c085155a013454c8fb1009a001c39580410f9a0e6402a84410062245202acaad15320f2c04287ab167e25f45348bdf1222179c30f847b012216447b8931103462ef42c4404d800e0104042804d155a17b43d5897d17be1f5404e8ed8809b001c3958041154a2ab4042805b0f9a3b645538399009a2a6c6f783e701321e748278083078a2fda026c635155a1eac4c2897d129a2f7c6dd86830faa2a7c22785e727ce3892020c085000e0c343958d17218e07b4026801f008a0aa43538641010a2b042f687a712fa2f7c3ea873b0d3e1a747188040809b001c0428aad003e2a641e58ca7008b1a9c39580cb218e345c320830d0f9a077c15c84a702f60d5c40a874f08f648e462f86a2803f15dc003c007099a0434026801f185601c428582ff00aa02ec316801d052a000c0af80f10a862d3c468889d111e310c48b88af12ae2d8c0b185fb00f201143a082bb2226358c276812080f305049454055800e007c02a801d04890156003810d003e01342858071003a000c1a98cef033d014617b84fa803f001c00e8007021a007c0268085099a153c14a8050803f007c042804d000e00740868e530f4e25fc6248bc300aa04341cd8ffd05fe13342a78c4911a2102468883250a9615240fa868d07d6210401a87a7112a0e6c4c488131795015672984cd15721e944bf805511a2150c14a8ab280ab2aec3d2897f188a358c4c4881312fa32b44c2894d119613343cc830106061fbc14a85670f962acc2f38399186204ac2e784b3096e3e042294035837a318a00fc007003a001c00f802f805e042405581510fd611d43b2401f809a0214003810d099a153c0288035003e19347bc40518f4e25fc6248bc31312204c4c3893312fa32b45738ab7160217a42e7854305fe34441cd8275142a0c940e7907706be20ec07181bf1a3a0b3a01ac0850f4e25fc624804d000e043426687ef0ace0d4c60987570bce00d4292851b066603bc3cf819b0c9602bc0288a091565014604287a712fe31245e1897d195a31142a1910d11a20bfc5578abb0b9e422c2e58d63036d01369058007800e01340288b0711ea041c5568ac1073601544bf8c49064a033c05988f5020e2ab4560839b00aa25fc6248325019e12f42048d111312204c4c3893326a208dc578808d20160e6c4f6854f0f8215842cd8a7f037e42e460f80b517960f1c2f8833e80a301340038051019201c428583cb013601e42f687d9134626a4451881313ae43040cf8c47018d01e6003809b0b1a0144064804d0a160f2c03884210ac2033c257846b015a179c3ec89a31146275c6f2819f018e01e404b40ad9f0a10cc2c68561084243f423d813d2622030c6ae814f085e194413f826e81370144064804d0a160e6c1e582ff00e2001c14180f1000a3c547ce89a1018e22b40f2813d01360adc2b6862d017605845ae409b8b36108400c847b08d6186438181a114ed01460428bcf000e013404d80ad0bda04dc04287d90faa3c54198939d0e7601441fb8ab90c021e944bf89851892253485b858d1f0a158421980cf02461d840118237089e119a028cbbf166611bc81b926f022635e4685848b0222014451440ad815a001c04d804d1996039a074c0850f49039e11185e71f0a10cc2c6856108421f641e2876100f2039c85b85812512048a056c007013616342b0847b1bd6426a04dc085009a001c24187a712fe25f46248bdf195a026c21f8c011c2e2f0c9ce82d50fa6232c78a8603156630c42a18371221a0024087824e813702143d3897f189201344be8bdf115a01bc4888bc3000e32b44c38933015a26144a687c10fb21f549ce873b01ce4fc4316871d05d21f640b484830a9e3c541e78ab3226e026c14481170b36212483e856108a6071c07440e796ba0544072c44904b902b6241854f0f821084256859b00de1f543a1809b9e2a00dc53588fb124606fc856847e80df179c30f93ed08f60f2c142404d80de12f4026800721fa48542c68f850f9a15841e1841d08661c1407582ef07c1026602d80e4809b01bc0838b0700aa26244098987126625f4656897f155a0dac00384830a9e2bc402685431862103c04d8b15284e2c3c2fd845d0c5a041c02a8987126625fc4be89ed155a120c886889b060602641f18a7f11fa06fc0bf409b897a3c7c61885431196311458389ed0c5e4434468830301362c3c2fd845d1ac60f8c1af88fd11a6086c08c85330e120f8204dcb0713da19f468685b91ac6172c2e7818d01cd013625e89ed155a153c3e0804d013229fc0df830b01060f148d8809b1da101be00380ad21fa163490a806f0e3a0d5c14082e10b7e3192037c007015a43f490a858d00de01c4064800302be091407285ed01f2268c4d0893f105a0c2c712926f01760a446d486e1033e099c62383952136158207cce91017649bc71240e58b1a026407240ad80de01c40648c2b000e03c414180ad00b612042a1871d01f2268c4d089a91232)) (q (ReplayFast.packedGroup 6 0x2964be8bdf005200f40038e530086026c58491e5130e24cc656897f15d640b429d849916fa175c050c33111a2167405c8629037e0afa04dc5db12fa2f7c4bf8c451d221f5419889dd0d6e0134552404395ba139c56d403d81d200a401e80431602001c4be8bdf1e2a1f643ea816906622adc1e2873b0e8609b45518085041e212c15d897d17be3c5455b830b195a25fc62489d915ce026c85a8e4b022e113c15f83f1185e2a340fb849e80871e8c014803d12fa261c5ef8c3f1e2a028401480070fb21f541e2873b0086088c11982e30626274c4c040a1805225f433e80a115d62f7c3ea81690662258c03d40a192fe2f9c04685db12fa2f7c78a8cad188a18bc3ec87d502d20cc41e2873b0e861adc10782bb10960214050809b05fa0c2c9008ab2814318bc08b80a1009a2a7a050ce4b240202e407d409b92fe2f9c046897d195a026454f809314e1026672590cf01ea113c1a183f10355024e4c38c3f12fe3124216403d8052001c56e803d1996001c78a87d9047a2ac201ec7a3000e2b5456c87c112fe25f44c38989188a31245ef8cad1266204c3ea8169201e1d0c107884b010a2a7435b88910e861cec31789cd0cfa358c10d803d20fa113c1f88a872426123c964805f090a0da201ec1bf016a05d40b9833c805317b40148e53015617e42fb85e7010a1e9c4bf898512fa20b44a68bdf007a2c047498aff0fae270c1e2939d010e092c185887711ee00465ee9307089e131c008858a807b001c01480850bee17e404d87a71312204c4be8bdf130a25344bf8e53007a024c4f08aa701322c22049c7a712fa2f7c6f48985129a25fc4168c450fae0f34043824b10ee223447b80a101264ae2050c3cd05120f143d3897f105a31244ee93f1154a0c2c2ed81b5015a34da01ec0850f4e26244098e53120e1f4c01e87a712fa2f7c0528186807b00f4584409b810a2b7456c8adb1832011454e92b906d61e944bf89851bf63114416894d079a358c043832f0939024e263849d12f64492014c0ab0bce001c04980850f4e25f45ef80291bd2028c55b402995b21e9c4c48813130e30fc55189d90bf217dc2f387d307be29d401480a12891024e05585e7000e026c04280af0f4e25f44c38bdf187e37a4021c0a30126028481b80428127024c07a8dde809b34e402640af800e1e8c4be8bdf01464e3204dc67d015617e42fb85e7000e1f4c04280af0f4e2624409809b13c201ec55382c907be119453c83371575026e3d38989102625f45ef897f188a1f4c2f381870146026c0509037000a010a04dc62f2556026a057c7a31312028c4098ab1225602841d140ab8be62bac81385f313a2001c56a8ae70bf217dc042861f0f4e25fc4be8c49105a2f7c2ed80ab1bd21f5c9f683c5079a0a2412c830b036a046c056c4090e161e6402a8423010102ae04287a71312204c4bf8c450be627442fc85f70e8a1f4c04d82ba814b1e9c4bf8989188a204c04dc51d0e160a7432e40998c5a2f746248c4518461f5c4e185ff07ba176c2eb85d0807b1d243a385f90fa60ac424f402b8e461bf437d898326a63fba014c337007a29d2013c02b004e00a48f089c0811b30844e8408383fa1ffa040cc4517ce234498a866080f30bfc1cd90eb1a21002614482bb11963124622910d08120f74233800900a901be181835b262a197a008c10b002101366b1811a808b2a7460c8f4d2719010e1df8aba80831acc0be403187f245c41fa401f880a37a200bcc4517ce234498a8b9e800f001c4de8007002e007c3918c7e803f00c40af8031000e005c18680bb088212f4064872b0d7a0f9c0639083069e03c48e889a311460b9200bc01f000e005c32187231f6611b41ed401f800e027400bc031097a0324001815f003e142c17f83cb002e02ec1488de90c6a10bc8eb89a3113a04f425d85b70031005e018801f0a1612f406480070c82005c020804506960d34021819e808b17b432080c90e56345c86386a703da2ff429c83cb07360bfc1919233113e0bb45ef916d0f1901060228006802f00c425e801f0a160f2c064839b05fe057c00380f1050631a400b89a31342031c48c88ad03ca0dcc09e826b04e20744218856501da370200fc031097a057c0018115000e1cac00f80bb052218d4020804d0152268c4d0894b105a1b7c25d806f006202ec31a80070d06113c1858db118e22ddc0d589b880df00c425e8007003e0a44001815f017618d408a872b009a02a44d0882d0dbe17b402086bf0196031404085af1f190136003803101760a44020815f04861f3490a83bb088615947e190ed0356243c712404182be18d407891d104fa268a018c031169e1cac0034035819604d2018c0070e560134018844101c22452018c04d0062001c3958041010a153c037808313da2b4c560935111ea2c3c1cd82370d7e047c3d1863f019602bc4bf898513123124456895f129a204c688807903da40f458a89710966128c1448087107e0d9c44c803503e646ca041c0851756001c395808517be0fdc62e82fd02a210ec052406f809a00c4003872b0082021432a87cd0732337c3d3897f130a26240378c49115a25344098ad315824d4447a8b0f1a22402c11b86bf014a07b481e84a708622c5403a813d0966128c14983790512072c8d5406f808200c402680070e561f341cc806f19be1f1c4be8bdf0106) (ReplayFast.packedGroup 6 0x1e8c4be898917be204c03180051e2a45cc4b98c33046e096444886230061018e3d18ab71312204c15889c512fa2f7c61983311386127a00fc045001a016c04287a712fe25f462488ad17be01345528ab90736007c78a404d8e3a1d3c1748842808b003402d8007156200ec56d86d10f4625fc4be92cf189222b45ef85f70bf2270c043888d00f22a7201dc901000900ce1cc80f2805318b43d3897d17be25fc4858c23199a15d415d400d8052001c06a85c90052057c25e800701aa30ac00686550066142c1e580c905fe0e6c01d80bb0dda268c4d088a3202a22b41b985db0bae09c41b2403b897a00ec0788005051e25a2019c02902be12f4003806301aa30ac00680c90aee02ec14880450c6a03c4141816b23a214ec4d189a1063e2464416856f0dbe117402a88f30bae1312014c029000e010c0198029000e012e2e48ab10bda0eda019c029000e00cc021c5c915c500ce01485c90052001c0198c191d1d00ce01485ed0616003439580070d4e190428a80850f4e25f45ef8c010faa0f1439d8efd016d00a60148b1500662aec9c98043095a1f642f3804b0009010e7a68aa6806700340228029000e2b7458a89e1001a1cac57585770be62c240428aa70f4e27ac4bf897d1312117c22e845918922f7c6568813159a4794046804305122a4402a8d1b093d00a600680290c6a00cc026803b161e2ae4552800527e23d34649804a809b00cc0148635001a013458792d523d1013639590c703da02143d3897f12fa31245ef87cd07324464556861f1f9500ce865802980520034019804d008a2b040428aad11ea4d4402587a707361afc111897f1aea0bdc1138c4914fe34441b08e84809b00cc0148af1009a00cc0148081161e2bc44f6800d0e56021455687a712fe26144be89891892253465688130932022c4f58b7d08ba2b4c0218a9724be023415d828900aa346c28e408d9ae608e2021c6bd0e56047c0219267047e1864290801881171e9c4be8cad093225fc4c2894d06d627b42f385f500862a5c92f81e724020c041818453093e45fc1d58b3f057d0206578800d0aee013647a8085240100ce014800d006600ec04287a712fe26144be894d17be011499885e7009600145418b6f157232644e285f90fae0f1476d89c3002320b415d828911e22f242ba8efb0021012e006872b0d7e012c0dc815080970034395847b0d7e00ec02290b30f3e191416c93e7061e054c23983350f1a39443e64045a1660c2c712864505b205740f5822307ae4a3201dcd2f028e05442388113182100ce014800d000e00ec04287a712fa2f7c022830b0f4e25fc5f3808d12fa32b45ef803302d23a443ea833115d20a2c5528743240227ac05c82bf05760c0406e81d880671e9c4bf8be7011a2624409897d17be26144a68c1d105a31242f3861f25aa010c39e86ed13860f140cb81b50be62a242fb85db05760a240908cdb1db6206c0194045892e118201dc007218e07b404287a712fe25f46248bdf0aee01143ea8f1500761cec4aa40458c3e34449f640438e56081a019c3ab1a3607dc1788303049a262c22b804a8053001c571800d00522b6c04280450f4e25f45ef8e910bce3894859864503d500a600390c70c8207b40428a9d0f4e25fc6248d111c4a2ac2006c029000e03542e4800c8047001c0f1400d805212f40198291017601c40af800700c6035400687990a7e14ec2a0816b0192008c063804d0bce3a444d1893f0bb61fb2011cc2b037e0d3c06e804300463a4462c89a3134224fc42888a30e9a049408087de804717dc2fc802280870d3c0df83cd0dda2fdc4d183ad127e1fb2011c0dd069e083c128884b004603fc62a400d805212f40198291017601c4122815f000e018c06a80430ad2032400680c7009a179c2318e911f1a268c17e893f012e36a40cf404d821637ac2c58595089e3c7408a400d98560374045800d1d22268c4d08851114602043a6804c81170374468889b109e24ec484889f1b521564026c4290fbd00362fc85f70bce01341e6800d23ad0136180830305120944424842301fe02044278d48808730ac078828302d638148e8831f0172268c4d08919105a175c8678fad0dbe11740ea8188806700a400380d5006614ec07880430a16028c231821f04d9010e06484bd079600147d0809480670134014824502be001c03184bd0066032402189a11e2a1f6411e850a808701c406a8c451892234488680810086176c181824106b6031c1d2834f1d7500ce33e84bd00e2001c06a80f10192022c48b89a10c0e392c86787d51e2a1f640b4844f0e761d0c28583c5041e0c1c1f8830b0132212c0cf811701f61b0405880328117176c62288d101020c0c32b865c809b00a414185e700e2091400380d5097a0324051850b079609d444f84b8808740dc0938114805300a419c897f000e00a45718b07162a27b42ed8085155a00f6622804d1ac62f9c3178c230ae22344181835b0ab20c7496440298f4600f400380290b922b62014c03d0052001c02185c915b9010e2e4897d17be25fc6228007139a2a742e5808a807b1e8c01e802912fa2f7c0218b011d222bfa021c0a50ad225f45ef8029007a001c729804301362c248f289e10bb63c544c2894d131225fc1988c0b041e0a2415d8085154e217c42580931846052407e849f017e07f41b38423135d))) (q (q (ReplayFast.packedGroup 6 0x4005814b000a2afc3d2897d12fe31144c3893315de4b64185802315a226244098985183a4e4454a89e9004e01ec278831080f71e944be8bdf0faa0cc44bf8c49188a3bac247402380022f7c3ea873b18d20f1454a80130a9e120c03d87050332008c3ca823b11a501ee00086b10f121e2c2968ee505ea18a467385231479019e0008ad127222a544f481ab14fa062c28280d9042613a40338340808b000420d8b130cba196c6b1804503ea107c21382bb110e23c4139831a80731acc4e48b3308de2efc01c8229044501ce5c3925c80df1ac42c683e5177e306c2b0403d970601ea014c97f181a24040254017802e03043d38029002e002c01e897e809b3eac37d403d981a0532014c0170f4e00044be8bdf00522bbc00086b31efe30041c08abf078a1cec185822b07520acc1554029800232b45ef85430bfa35148e5873b078a4e5c185822b07e20d242278578802f005c00085cd1609005e00b80258002182a00bc00b004a4c5c0008025001619f4009854f13d22a549c881990f4a10e43cb862f0c6618c44bf897d06aa311462480db073205c427680730812046c0d2830b06be235c0688e7114fa005c57783371b6211dc761848a804b1734000800b27221e94039897f130a25f44c48c49183a2f7c40984f1004e3bac012402780022a5438282930e162eb471c821116260f1410981f90c921d3c4e591df03c10096000860313d21ffc08d86b7288a1852005c001155a2a8c4e08aab0f4a25fc4be8c45181a20b40dd8025046e24045538b93001e3c9469f8a0502ea046c1a888ef001607340e5889b063616bc3724025955a2a8c0028f69004a009ca13800115022aac553802903e226b2014c00115561e944bf8c0d037617744e085df023604844be8bdf066220b46228aa7071201140c386b7079a0bea013c0011556509c007402580022c9a00bccad17be150c8e58d450c0e467416a807a8027000402480850002004c54e8ae115b2009456187a312fe00845588c0d0bbe443c4be8bdf189230dc4e6804d003a2b8c2ee8121166a1f0c198881722760f3415d8363284e2b6a009c0850002504c01280930bb200043d3897f189231144f48ad111c2176c611882f0026175c00b87970c62102405e4025810a00040128ae115b22a744e687a7009a25fc4be8c37003a30345ef8ae3221e17742ef81210662205c1e680810f7a0aec64a8ada804b0004a0983a1012600942ec80010f4e25f45ef89e916362c344e18331005100962ec80010cfa1e9c4c38c3f12fe3124049848313d2009c012803d046e01fc3ef8a7c804f1e9c4c3893312fe25f424187970f32175c037818f004d01be0008b1b195a2f7c96c8aef036205a44b180a0807b000458d87a712fa32b45ef897f25b24da457781b1027e05a488688d112c6181c205835d0d81009600087a712fe31245e68985183a2a549c88c2306aa0c8c0448d9d185e037c31885d70db2009414f80bc804f00043cc87970f4e25fc6248c45004e01bc01e8b12812700048b4408d869e031a037cc4517ce303461188d1221e178c037408b80020cea041c1551d8204a2040c74f0c923bbc234884280c7003c98b404d8002013202dd3251d91013657083af0301012e0008b05001e2cd2023c6730ad619ea01ec5db007901162fb87431f7900362a4854b07c60f4425b800d0899010e2f989eb0f4e113c4be93a90d3900ae1118008804707ec7fd84ed1ce1007e224813280130c8423d815b0029001e0bb84691a15000600389bd0001001e00084cd0046002400380010fa2007c14a8966803f007c0038867010a1e9c4be8001021a007414a82cb04ea2ac200fc001099a172400380010056007c56c402b8fa200bc4b3401f800e02143d3897d000204343f7801d0eae372c56e827b156100362f5837480130e84000c007003e078c00f80070086001c04287a712fa2f7c00f800d0e3a000432185ed18021f541e2873b0012012c18582190411002632187bf0e4a1afc0154001810a1e9c4be8bdf0b922b6454e89cd0bda261c499897f119631242e785cb00121e642d885af08121134090800118ee011a004c5cb0b9e1e9c4be8bdf1efe17245588ad9153a273430185ed0faa05a46008989102626144a6897f1892011456d88670c02160c666883d02420c0c75d83ab00120bc4962404586160f143d38987126625f45ef8985183a1b4433e8901122601ec54392130a022e0c626801515aa0fb40899139048d00ee1c98618803f003400f8c5d00b6190c38e815105d211243aa87012306278c255903c803f003436880070f82007c61584bd01aa01c402d850b0796032417f8fa1018e011401d834d033e240405d87d90c5a268c105893f188e08b42eb85db0cbe020c32d403b80b6142c1cd82ff097a0f2c368803b01761f6431689a3134226a4451889d115a204c2ed91b5064615040c24045803e12f4006805b0a160f2c00380d501923e8406385e70506042c6f5858b0b2a00ec5de80908077016c01d850a803f003402d86d1000e1f0400f89ed15c62c1c560803b0f462c3c4bf8c451892021447a8aad08123e4c1cd832501ae1fb42eb87fe803f003402d8007003e0f2c9ce83cd079e271455880851532013455c80298c5a1e9c4be8bdf130a25344bf8c45181600a4144849f00aa07f439b401f801a016c022801f010a) (ReplayFast.packedGroup 6 0x1c40348013015a142c05780030b4a067c01685e70bda2ccc028402d8d661f643ea83c50e7600b41f882b307520b8c03940af80d2063c02087050b4a24040cf40418e9e192448986fb009a3eac02040ad80d200841e58f15118242e40ed400d801601a40f784bd019201c4009854f017600341b580af0006057c14880ad166a121c5968b8b1ba626544c781f512962f7c45084e31d2102be03485cd00c901263888713121600dc2ef811a801f443c2ee85df0241003606480690a160034383800e80030004024406d800201b2056c001032102ae0008410814f000430240a5800209a204fc0012309026e0008a3c81330004405409780024da204ac00125d1024e00084fc8113000496c408180024c3a03fc001267d01ee0008ffe80f300040d84077800227a2037c001162501ae000814a80d30004096406380022aaa02fc00114f901760008ae080b70004586405580022c6a025c00115a100c60008aee8053000454a401b80022afa007c62d05fe00841d38e49129226842438c0b1aa622848b981f513f90036000862d019204b4615850b05fe00841d389491342302c45091730512021c15d883f111a003c00687c500d2121c4ca898f21ce2274455911702ce2d32006c5df0019003e000812d0192142c1d38c2b0bbe00343e28069090e265406881fd127e1052006c7130aa9002e000800d160a002c00e800f00b5002e000800d160a1734000800d160a4c94583800b154627640148ae70f4609dc76485df1d6a25fc4c4801b0bba0df43828857054a1cec6248813156e2c8c19580a705d2020c0bb92cd019e06a2014cbef181a012c0008b050042019455b401b80022c1c5828aff12fa2f7c485897f181a177c41689d91d262c0400787d50fae177478085f9059a2d62006c001001600c4266806d000200c400e862d021a133400587a512fe26144c48c45189225344098ca30b9a2c4c0118d630f3200341d681bd09660c8c1fd81fb03ea00a4179400d800213343d2862d003a008c4bf8c451626358c4c48813130a253441688cb1892006c1cd8d11096607d4006868d05ba1c240d240318002002c0188b0d154a2c3c0318bef00022c346068021166a2ae42e68065001d00c6000800b00261e944bf8c45181a328c0188b1b155a00841d88ac10b9a020c00c847b089211ac0bb80550446005438181ad1002080202ac00112fe2c6c0108b39158100c600087a512fa2f7c4c2894d12fe3034622862d00622aac01783310bbe0e32018c03100d61e944be8bdf130a2534450862d18160cc412c8891057623e41448989102625fc6248c4500ba017c1d681bd179607ec6d48bd306461c5c02a83ff19b501ae3d2897d17be26144a688a10c5a302c19882bb107a2624409897f189231142a7806b075607f48ff8ebb01b60c0c08e8b2280d71e944be8bdf130a2534450862d18160cc415d897f188a2814090401780024e5c3768016806301ac3d2897f189200c40fd8eea80d71e944bf8c0d0c5a3114017897d17be26144a68c37071a0f3c40b40678e3e055a015cb390055019601580831671018e4ee92d515d21e9c4bf897d181a2f7c2ef85dd221e05a403187990f4e25fc62485df181a443c2ee811b100a07d419187c3262d018e6568bdf0c0e4f02030c001161a302c1448bc9049623dc589933f007b02a429840318f4a25f45ef8985129a22844bf94510c5a3114606802f1312204c01e9145079e514c1318030807b18b460588a1071a021c1d9816e805f1c4c3e282a30cb900a6346889480470004014400b80460ab400540238002002c086801d0836008a014c97d04ea006a011c001003a006c00087a512fa133413a8543005e2bba00bc001157e4e5c03c400b8002002c00b8b1b00462b4c3d1897f188a303462485df0182000458d8b07221e27b454b81fb230e01ac0d28055075e0c8a011c01709060304000801713da2c1c58d800b0026153c54b81fb0f4a25fc6228c0d221e177c8c381a511ae00f473840178016008c00b802919ad005e011800b002e2404031404d809a1e22028c6b30456019445e840300a20052022c0e50e9e192412982a10432029c23d80eb0e06033201ccbc304ee240425640178002008c11b80170016004c01f814b00722b443d1897d17be018448080010f4625f45ef833112fe20b46228237007e0dac5898067008a0f3478b40678e0a1acc1158065117a100c3c582f700290196185815b022611c41ec819d035d018600086b315de4b646348fbd078a08ac480830b0e76027c7378349044a0fc41b091151fd500e6000848300722bbc96c8cd712fa261c480830b17be24cc589833118d21f541e287430d6e39bc47d836101ed00fe00089e9157e4e5c17f839b1e9a37a478a8c3300ca119401f83f50592144c44882f300ba01848da906f07a9008e0008023160a4c947648001160a00f60a5802680470004005814b00464c5c013c705001e19243a786fd0df60b5c3588fab092605f2011c001002e004c0058a9527221e944bf8c451892008c01381991ff61e5c20e8f91064d009e00087a51312204c4c28c1d000a2afc009800b0e0a009c037806716260c2c01e4067922600aa01ec0010f4a25f45ef833112fe31149c88a9513d2019c03b807a804700043d2897d17be0cc433e8aef25b21f540b4802303321e54317803c8047)) (q (ReplayFast.packedGroup 6 0x133462387a712fe3124156806d00de006c31a839b05fe0c948b280cf00ba1644002cf0f018900060028001000a12f40648007001600642bb850a800b00140558005004a001c005830d1a2e001403586a70c8217b43d3897d17be1f5439d84a11dfa27941754005801e001c0058641000a004445c4005800a1904712801a8023001c005800f0022190471280051ed2271413b8aba801f005404a8015000e002c3538641001e0174016800b002a003c0318237007e001c3208016801f1e9c4bf80070c82003c00b93db000e24043d3897d195a2f7c4bf8c0d0055005e66782230145003e00b85d9001d0056003800b0c82345c0bc801500aa2ab448083af1d921e9c382897f054e00840138ac0802b001c0058237002a018c2bb803e802b001c0058d170c8205e418680150f4e25f45ef8035003e08d201ac7a712fa2f7c4bf8c490072005a00ac0071a2e19040bc86a7002900b60218030802b2ff46678223051a0052015c5d9271e01ec4e68eb50be631a439d810505d6064c75040118aa6260c7f9400b801600040058095000e1954005802b006a1e9c4bf898512fa261c4a68bdf195a24cc2ec80770102016c014890b0b92270c198803700ca01bc03f86350dda3a4476d83c50bce0042015c00b0002002c04a8007001600b432a87a712fe25f44c38c4917be32b461f8933006a176403b806300b6242c4e183310576083c42580370ad200ac03786ed078a0c2c8f9842d00bd00ae3d3897f12fa2f7c65689871266270c01b85c9010600aa01bc90b0062022404b8079219e2df43ea85d70cfe0282015c5c9005500d63d38989102625f45ef897f1892303454e805d139a2b6c59a85df12160ebc13b89c30662177412c88571076050c15281bf14c900b611b87a712fe005c00785c90bb200fa007c05d00422ac2005c007001e01a406484bd017600b4002850b00d600d4078800b00d205943a98755043e17340418801001900d601e8068805b02ec25e80690032142c01680f100670274005c15f0006002c8e8402d80d602ec25e8069210600b40af8003052218d459a85cd132e263c4ac8bdf0dbe3a4425d85e7012100b635f871b14b2032c221802c803301a401089a10159003e003800f00322c3c02a89ed155a2a5c9a883af1e8225fc4c2897d0bbe17342ee8c0d189225346568b350e0a00dc5788033162a497c466803515a611642518ef904b208542fa880519f500d622086bd20ce15940f680cf1ad100ce02a8b350e0a27b403586550da2190c0b288571bde1cec1da8c6d15a500660078005000e00cc02087a712fe25f46068bdf003e00d419880490032242c4e1820f109601140238cad13c22b3457584590be613ba022c4410d7a0112024c9dd154a09dc58440459216270c12c895d008a011e8e88a9f13a209da022c655154e2cd42ee87050e2a0a4c023401f80d6007a020c00f000a00cc00387a700d625f45ef801f007a016c03780a9006d00f62e6803786163894969864505b2048c18b401f82ca1cec3ea87d70bce17b41e28083003e0ad2019c0070caa2a6400d8445138a2ae45418f4112fe26144be85df0bba31244c8894d17be270c1968abb10ae190c5f98d1a80332a448e88a88801f001c035800f00322ab454f8eb50e76059481d4019801e1e9c4bf8c49181a001c35f803300aa00841d78b3515821734382829b023e032c23c815d0032148430c8703035a02640664033801e1e9c4be8cad17be08dc0038033006e016c04f8031006a30c404e803e806f003c3d3897d17be25fc606806b000e008401b86bf0616027461283c5166a1734382829b023e032c029403b81d60e4a01bd36b09221cec0b24033801e1e9c4be8bdf12fe001c35f844114b200cc01ac05b01123a4403740338d7e110452c802109220c2c843844108a21f641e280a70949003e003800f155a2a943d1897f130a25f4416894d17be242c4e18331010e092c43b88f7002e2a94485823706163174553903b0c6a00f200bc063153211141be400f800e003c02a805b0f4625fc4c2897d189222b4416894d17be242c4e18331010e223400b805b046e0c2c62e806f0c6a0182016c1770d7e190c38d804d02f2047c5b2808f01d62392007c0070d7e034c3d3897f181a003c560830b166a1734382829b023e032c111811107ae4a22007c0070d7e01ac84180d3005a0c2c62e800f088610ec0198c8d0b9a009a019c30b0d7e047c6cf811105f201d40758664801f1afc18587a712fe303493c811f019619ec0f685cd001d00b622289c51d9209dc38280351575009e0aa8430801f05742b2829b019e088c0198d68801732cc59a4007801601a41568006801b0c2c03380830132449c03a800900321124235803a800f01ac005806903de12f406480711856004c006828301e2003c05d802d1342303401080a50f8a142c0af87050b9a19243a78041004e001c022402d817603c4141806b097a01a468a8c691e2a1cec1e2850b061600b42d28b35033e07744ca83f1069224646e7402d8e0a0b44001400f8c5a00b44d189a11352252c6068813226e003c2ab82bb079a1d24162917a805b242c0b48049006e169459a84871122266c0fe82f310260fec2ee8056801b01ac005806903de03240068051134200b2028c07100d2303401080a50a1602bc0af402d801601ac00684bd0192) (q (ReplayFast.packedGroup 4 0x3240468007000a0a0c07880bb097a03240348009088e00cc2854009822e001c002828301e202ec25e80c9185601a4000801300e2153c3168009022a11642ee807d12a61cec1a681ef033e173422385df0a1604ec00589a3134224fc4518919129630340178cfb18ea083408d87990a8e20140e488410a69002e3ec900d078a0032004c07100260a0c07884bd019201a4000859b069a07bc0cf81d700b2111c285800902be3d248e840098b9a0022003c001000a03240468005019201a400085cd00d208147d18db10a4a1644085834b08e20d3485f819f009e325c2ae4005810a000600084cd000a173403440058002133400380050eae0bac227800b0f4e25f465682ad186200c2005c0070002001409c86a70c821d5c266843517fa0ea400785c900ba345c674842500ea051c118803a800b0004086801d000a1e9c15684cd006201bc02d85430c6a008a002c001021a00740038005001e026c02d805f099a1e9c0378635004614f402e89891026261c61f8985129a25fc62487990ad206cc00d80930736402c68883c7064a0fec68e80cf05b6012c25182590c36466a002c001021a007426680070366042c005800f00de016c00d8029073618d417f8f41004618fc29e80cf00ba164416d8004801f0ab4000400b8216000400e81b3021a) (ReplayFast.packedGroup 1 0x80070cfa022c00280c9060e0d341a7873b0e9e1d5c45e819f03ba031c00184bd16960f6479b850a800f001c26680010b9a022a003c001000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h56 h58 h59 h61 h64 h90 h91 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3322,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,(R Z3948 u90 90),Z868,Z868⟩,(R u1 Z1647 1),Z2396⟩,⟨⟨(R u7 Z295 7),Z3514,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,(R Z4032 u90 90),Z1039,Z1039⟩,Z1798,Z2613⟩,⟨⟨Z501,Z3697,Z501,Z501⟩,⟨(R u57 Z1225 57),Z4148,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1958,(R Z2751 u125 125)⟩,⟨⟨(R Z682 u110 110),Z3860,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1459,Z2214,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3373,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z3970,Z925,Z925⟩,Z1699,(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3564,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),(R Z4054 u90 90),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1833,(R Z2644 u123 123)⟩,⟨⟨(R Z551 u44 44),Z3735,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1286,(R u71 Z1999 71),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z721 71),Z3882,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1485 32),(R Z2270 u112 112),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3417,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z962,Z3992,Z962,Z962⟩,Z1733,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z396 65),Z3615,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4089,Z1110,Z1110⟩,Z1866,Z2687⟩,⟨⟨Z596,Z3780,Z596,Z596⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2074 57),Z2819⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z3907 u90 90),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R Z1530 u90 90) u96 96),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3158⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3462,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4012,Z1001,Z1001⟩,Z1768,(R Z2566 u58 58)⟩,⟨⟨Z442,Z3651,Z442,Z442⟩,⟨(R u71 Z1150 71),Z4121,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,(R Z2722 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3816,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1409 91),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2843⟩,⟨⟨(R u65 Z830 65),Z3929,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1578 91),(R u46 Z2346 46),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3328,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z3956,Z884,Z884⟩,(R u1 Z1655 1),Z2419⟩,⟨⟨(R u71 Z301 71),Z3521,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z4038,Z1048,Z1048⟩,Z1812,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z507,Z3707,Z507,Z507⟩,⟨(R Z1237 u27 27),Z4153,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u7 Z1971 7),Z2759⟩,⟨⟨(R u7 Z694 7),Z3864,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1466,(R Z2221 u123 123),(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3380,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z3976,Z931,Z931⟩,Z1707,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3570,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1079,(R Z4060 u90 90),Z1079,Z1079⟩,Z1837,Z2675⟩,⟨⟨Z557,Z3756,Z557,Z557⟩,(R Z1294 u58 58),(R u71 Z2004 71),Z2788⟩,⟨⟨(R u71 Z729 71),Z3886,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,(R Z2275 u112 112),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z162,Z3425,Z162,Z162⟩,⟨(R Z975 u52 52),Z3996,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1743,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z408 65),Z3619,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1120 7),Z4106,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1880,(R u120 Z2691 120)⟩,⟨⟨(R Z604 u5 5),Z3786,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2081 57),Z2824⟩,⟨⟨(R u1 Z795 1),Z3915,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1537 32),(R u48 (R u46 Z2330 46) 48),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3486,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1005,(R Z4016 u90 90),Z1005,Z1005⟩,Z1775,Z2573⟩,⟨⟨Z451,Z3656,Z451,Z451⟩,⟨(R u71 Z1156 71),Z4126,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u46 (R u6 Z1920 6) 46),Z2727⟩,⟨⟨(R u6 Z641 6),Z3824,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1427 u90 90) u96 96),Z2170,Z2847⟩,⟨⟨(R u65 Z837 65),Z3935,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1590 32),(R u48 Z2383 48),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z897 u90 90),Z3960,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u65 Z1673 65),Z2424⟩,⟨⟨(R u71 Z309 71),Z3545,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1055 u69 69),Z4043,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1824 u44 44) u52 52),Z2624⟩,⟨⟨(R u91 Z516 91),Z3713,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u121 Z1260 121),Z4159,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1977 7),Z2770⟩,⟨⟨(R u7 Z701 7),Z3874,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),Z2253,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3386,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z939 91),Z3980,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1718,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z370 1),Z3594,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4079,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1847,(R u120 Z2679 120)⟩,⟨⟨Z569,Z3761,Z569,Z569⟩,(R u91 Z1351 91),(R u48 Z2022 48),(R u120 Z2793 120)⟩,⟨⟨Z739,Z3898,Z739,Z739⟩,(R u32 Z1496 32),(R u46 Z2283 46),Z3097⟩⟩,⟨⟨⟨Z188,Z3434,Z188,Z188⟩,⟨Z979,Z4002,Z979,Z979⟩,Z1748,(R u121 Z2532 121)⟩,⟨⟨Z424,Z3629,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4111,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,Z2700⟩,⟨⟨Z612,Z3792,Z612,Z612⟩,(R u32 Z1388 32),(R u46 Z2122 46),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z804 1),Z3919,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,(R u46 Z2335 46),Z3211⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3498,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z4022,Z1022,Z1022⟩,Z1783,Z2586⟩,⟨⟨(R Z472 u90 90),Z3663,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u32 Z1174 32),Z4131,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u46 (R u6 Z1925 6) 46),Z2733⟩,⟨⟨(R u6 Z650 6),Z3835,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1440,(R Z2192 u44 44),(R u120 Z2886 120)⟩,⟨⟨Z849,Z3940,Z849,Z849⟩,(R u32 Z1608 32),(R u48 Z2387 48),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3966,Z911,Z911⟩,(R u65 Z1685 65),(R Z2430 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3550,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),(R Z4049 u90 90),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1828,Z2636⟩,⟨⟨Z529,Z3719,Z529,Z529⟩,⟨Z1274,Z4166,Z1274,Z1274⟩,(R u71 Z1991 71),(R Z2779 u56 56)⟩,⟨⟨Z709,Z3878,Z709,Z709⟩,Z1481,Z2263,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3410,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,(R Z3984 u90 90),Z952,Z952⟩,Z1725,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z382 1),Z3610,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1100 70),Z4084,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1851,Z2683⟩,⟨⟨Z578,Z3773,Z578,Z578⟩,(R u91 Z1359 91),(R Z2059 u112 112),Z2804⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3903,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1516,(R Z2302 u61 61),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3441,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z988,Z4006,Z988,Z988⟩,Z1754,Z2560⟩,⟨⟨Z433,Z3641,Z433,Z433⟩,⟨(R u71 Z1142 71),Z4116,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,Z2707⟩,⟨⟨Z619,Z3806,Z619,Z619⟩,(R u32 Z1392 32),(R (R Z2141 u44 44) u58 58),(R u120 Z2838 120)⟩,⟨⟨Z814,Z3925,Z814,Z814⟩,(R u91 Z1572 91),(R u48 (R u46 Z2341 46) 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3508,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4027,Z1032,Z1032⟩,Z1794,(R Z2592 u122 122)⟩,⟨⟨Z481,Z3682,Z481,Z481⟩,⟨(R u120 Z1202 120),Z4137,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1944 70),Z2745⟩,⟨⟨(R u70 Z664 70),Z3841,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1453 u61 61),(R Z2196 u59 59),(R u120 Z2892 120)⟩,⟨⟨Z858,Z3944,Z858,Z858⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2392 48),Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z872,Z3951,Z872,Z872⟩,(R u1 Z1649 1),Z2398⟩,⟨⟨(R u7 Z296 7),Z3515,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,Z4034,Z1041,Z1041⟩,Z1799,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u91 Z503 91),Z3699,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u57 Z1226 57),Z4150,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1965 7),(R Z2752 u125 125)⟩,⟨⟨Z686,Z3861,Z686,Z686⟩,Z1460,(R (R Z2217 u105 105) u123 123),(R u120 Z2900 120)⟩⟩,⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨(R u91 Z926 91),Z3973,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1701,(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3566,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),(R Z4056 u90 90),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1834,(R Z2645 u123 123)⟩,⟨⟨(R Z552 u44 44),Z3742,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1291 u58 58),(R u71 Z2000 71),Z2784⟩,⟨⟨(R u71 Z723 71),Z3883,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,(R Z2271 u112 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3418,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z963,Z3993,Z963,Z963⟩,Z1736,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z399 65),Z3616,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4102,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1869,Z2688⟩,⟨⟨Z599,Z3782,Z599,Z599⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2076 57),Z2820⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z3908 u90 90),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R Z1533 u90 90) u96 96),(R (R Z2326 u110 110) u125 125),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3467,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4013,Z1002,Z1002⟩,Z1769,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z443,Z3652,Z443,Z443⟩,⟨(R u71 Z1152 71),Z4122,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),(R Z2724 u61 61)⟩,⟨⟨Z633,Z3817,Z633,Z633⟩,(R u91 Z1410 91),(R (R Z2167 u105 105) u122 122),Z2844⟩,⟨⟨(R u65 Z832 65),Z3930,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u91 Z1579 91),(R u46 Z2348 46),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3331,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z892 u90 90),Z3957,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u1 Z1656 1),Z2420⟩,⟨⟨(R u71 Z302 71),Z3522,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z4039,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u91 Z510 91),Z3708,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4155,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1973 7),Z2760⟩,⟨⟨(R u7 Z695 7),Z3866,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R (R Z2222 u105 105) u123 123),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3382,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z933 91),Z3977,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1710,Z2488⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3589,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4061 u90 90),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1839,Z2676⟩,⟨⟨Z560,Z3758,Z560,Z560⟩,(R Z1295 u58 58),Z2005,(R u120 Z2790 120)⟩,⟨⟨(R u71 Z730 71),Z3895,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1492 32),Z2276,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z163,Z3427,Z163,Z163⟩,⟨(R Z976 u52 52),Z3997,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1744,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z411 65),Z3620,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),Z4107,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1881,(R u120 Z2692 120)⟩,⟨⟨Z607,Z3787,Z607,Z607⟩,Z1375,(R u57 Z2083 57),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z798 1),Z3916,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1538 32),(R u48 (R u46 Z2331 46) 48),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3488,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,Z4018,Z1013,Z1013⟩,Z1777,Z2577⟩,⟨⟨Z454,Z3658,Z454,Z454⟩,⟨Z1158,Z4127,Z1158,Z1158⟩,(R u6 Z1921 6),Z2729⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3825,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1428,Z2181,Z2849⟩,⟨⟨Z840,Z3936,Z840,Z840⟩,(R u32 Z1593 32),(R u48 Z2384 48),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3961,Z898,Z898⟩,(R u65 Z1676 65),Z2425⟩,⟨⟨(R u71 Z310 71),Z3546,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4045,Z1057,Z1057⟩,(R (R Z1825 u44 44) u52 52),Z2626⟩,⟨⟨(R u91 Z519 91),Z3715,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u121 Z1261 121),Z4160,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1978 7),Z2771⟩,⟨⟨(R u7 Z703 7),Z3875,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2257,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3388,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z942 91),Z3981,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1721,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z373 1),Z3596,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4080,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1848,(R u120 Z2680 120)⟩,⟨⟨Z574,Z3762,Z574,Z574⟩,(R u91 Z1353 91),(R Z2034 u56 56),(R u120 Z2794 120)⟩,⟨⟨(R u32 Z742 32),Z3900,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1497 32),(R u46 Z2285 46),Z3098⟩⟩,⟨⟨⟨Z189,Z3436,Z189,Z189⟩,⟨Z981,Z4003,Z981,Z981⟩,Z1749,Z2537⟩,⟨⟨Z425,Z3632,Z425,Z425⟩,⟨(R u7 Z1129 7),Z4112,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,Z2701⟩,⟨⟨Z613,Z3801,Z613,Z613⟩,Z1389,(R u46 Z2124 46),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z806 1),Z3920,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1550,(R u46 Z2337 46),Z3231⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3500,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4023,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1784,(R Z2588 u122 122)⟩,⟨⟨(R Z473 u90 90),Z3665,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R Z1186 u56 56),Z4133,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1935 70),Z2738⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3837,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1450 u61 61),(R (R Z2193 u44 44) u59 59),(R u120 Z2887 120)⟩,⟨⟨Z850,Z3941,Z850,Z850⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2388 48),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z919 u27 27),Z3967,(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1687 u105 105),(R Z2431 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3555,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),(R Z4051 u90 90),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1829,Z2639⟩,⟨⟨Z532,Z3721,Z532,Z532⟩,⟨Z1275,Z4167,Z1275,Z1275⟩,(R u71 Z1993 71),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z714 71),Z3879,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1482 32),Z2264,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3412,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z953,Z3987,Z953,Z953⟩,Z1727,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z383 1),Z3611,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z4085,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,(R u120 Z2684 120)⟩,⟨⟨Z579,Z3775,Z579,Z579⟩,(R u91 Z1360 91),(R u57 Z2067 57),Z2806⟩,⟨⟨(R u32 Z751 32),Z3904,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1517,Z2317,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3443,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z4009,Z998,Z998⟩,Z1757,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z434,Z3642,Z434,Z434⟩,⟨(R u71 Z1144 71),Z4117,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),Z2710⟩,⟨⟨Z622,Z3809,Z622,Z622⟩,(R u32 Z1393 32),Z2158,(R u120 Z2839 120)⟩,⟨⟨(R u65 Z821 65),Z3926,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1573 91),(R u48 (R u46 Z2342 46) 48),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3509,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4029,Z1034,Z1034⟩,Z1795,(R Z2593 u122 122)⟩,⟨⟨(R Z495 u27 27),Z3689,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R Z1210 u96 96),Z4138,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1947 70),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3854,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1454 u61 61),Z2201,(R u120 Z2893 120)⟩,⟨⟨Z860,Z3945,Z860,Z860⟩,(R (R u32 Z1613 32) u64 64),Z2393,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3325,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z875,Z3952,Z875,Z875⟩,(R u1 Z1650 1),Z2399⟩,⟨⟨(R u7 Z297 7),Z3517,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z4036,Z1043,Z1043⟩,Z1800,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z504,Z3701,Z504,Z504⟩,⟨(R u57 Z1234 57),Z4151,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1967 7),Z2753⟩,⟨⟨(R u7 Z688 7),Z3862,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,(R (R Z2219 u105 105) u123 123),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3376,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,Z3974,Z928,Z928⟩,Z1704,(R u48 Z2444 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3568,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),(R Z4057 u90 90),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1835,(R Z2646 u123 123)⟩,⟨⟨(R Z553 u44 44),Z3746,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1292 u58 58),(R u71 Z2002 71),Z2785⟩,⟨⟨(R u71 Z726 71),Z3884,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,(R Z2272 u112 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3422,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z3994,Z972,Z972⟩,Z1741,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z402 65),Z3617,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),Z4103,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1874 u5 5),Z2689⟩,⟨⟨(R Z601 u5 5),Z3783,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2078 57),Z2821⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3911,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1534,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3477,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4014,Z1003,Z1003⟩,Z1772,Z2568⟩,⟨⟨Z446,Z3653,Z446,Z446⟩,⟨(R u71 Z1153 71),Z4123,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u46 (R u6 Z1914 6) 46),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3820,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1411 91),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2845⟩,⟨⟨(R u65 Z834 65),Z3933,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1584 u96 96),(R u46 Z2354 46),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3333,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z895 u90 90),Z3958,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1661,Z2421⟩,⟨⟨(R u71 Z303 71),Z3524,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z4041,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1821 u44 44),(R Z2620 u59 59)⟩,⟨⟨(R u91 Z512 91),Z3710,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4156,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1974 7),Z2761⟩,⟨⟨(R u7 Z697 7),Z3868,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1471,Z2251,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3384,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z935 91),Z3978,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1715,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3591,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),(R Z4062 u90 90),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1841,Z2677⟩,⟨⟨Z563,Z3759,Z563,Z563⟩,(R u91 Z1349 91),Z2011,(R u120 Z2791 120)⟩,⟨⟨(R u71 Z732 71),Z3896,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1493 32),(R u46 Z2280 46),Z3095⟩⟩,⟨⟨⟨Z164,Z3432,Z164,Z164⟩,⟨(R Z977 u52 52),Z3998,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1745,(R u121 Z2529 121)⟩,⟨⟨(R Z417 u105 105),Z3621,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1124 7),Z4108,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1883,Z2693⟩,⟨⟨Z609,Z3789,Z609,Z609⟩,(R u32 Z1386 32),Z2086,(R Z2830 u56 56)⟩,⟨⟨(R u1 Z800 1),Z3917,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1543 32),(R u48 (R u46 Z2332 46) 48),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3491,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1017,Z4020,Z1017,Z1017⟩,Z1778,Z2579⟩,⟨⟨Z460,Z3660,Z460,Z460⟩,⟨Z1163,Z4129,Z1163,Z1163⟩,(R u46 (R u6 Z1923 6) 46),Z2730⟩,⟨⟨(R u6 Z644 6),Z3830,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1433,Z2185,Z2850⟩,⟨⟨Z845,Z3937,Z845,Z845⟩,(R u32 Z1595 32),(R u48 Z2385 48),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z3962,Z902,Z902⟩,(R u65 Z1679 65),Z2427⟩,⟨⟨(R u71 Z311 71),Z3547,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4046,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1826,Z2630⟩,⟨⟨Z522,Z3716,Z522,Z522⟩,⟨Z1271,Z4161,Z1271,Z1271⟩,Z1979,(R Z2776 u56 56)⟩,⟨⟨(R u7 Z704 7),Z3876,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),Z2258,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨Z947,Z3982,Z947,Z947⟩,Z1722,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z377 1),Z3606,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z4081,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1849,Z2681⟩,⟨⟨Z575,Z3763,Z575,Z575⟩,(R u91 Z1354 91),(R u120 Z2043 120),Z2796⟩,⟨⟨(R u32 Z745 32),Z3901,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1499,Z2289,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z190,Z3437,Z190,Z190⟩,⟨Z982,Z4004,Z982,Z982⟩,Z1751,Z2541⟩,⟨⟨Z427,Z3633,Z427,Z427⟩,⟨(R u7 Z1130 7),Z4113,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1890,Z2703⟩,⟨⟨Z616,Z3803,Z616,Z616⟩,Z1390,Z2126,(R u120 Z2836 120)⟩,⟨⟨(R u1 Z809 1),Z3921,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1560 u27 27),(R u46 Z2339 46),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3501,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z4025,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1786,(R Z2589 u122 122)⟩,⟨⟨Z474,Z3668,Z474,Z474⟩,⟨(R u120 Z1193 120),Z4134,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1938 70),Z2739⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3839,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1451 u61 61),(R (R Z2194 u44 44) u59 59),(R u120 Z2890 120)⟩,⟨⟨Z854,Z3942,Z854,Z854⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2389 48),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3359,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z923 u27 27),Z3968,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1693,(R Z2432 u112 112)⟩,⟨⟨Z315,Z3559,Z315,Z315⟩,⟨(R u6 Z1069 6),(R Z4052 u90 90),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1830,(R Z2641 u123 123)⟩,⟨⟨(R Z549 u44 44),Z3722,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1277,(R u71 Z1994 71),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z717 71),Z3880,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1483 32),Z2265,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3413,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z3988,Z954,Z954⟩,Z1730,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z386 1),Z3613,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4087,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1860,(R u120 Z2685 120)⟩,⟨⟨Z580,Z3776,Z580,Z580⟩,(R u91 Z1362 91),(R u57 Z2070 57),Z2817⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3905,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R (R Z1528 u90 90) u96 96),(R (R (R Z2323 u105 105) u110 110) u125 125),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3445,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z4010,Z999,Z999⟩,Z1760,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z437,Z3644,Z437,Z437⟩,⟨(R u71 Z1146 71),Z4118,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),Z2713⟩,⟨⟨Z625,Z3810,Z625,Z625⟩,(R u32 Z1394 32),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z824 65),Z3927,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,(R u48 (R u46 Z2343 46) 48),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3510,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1035,Z4030,Z1035,Z1035⟩,Z1796,Z2594⟩,⟨⟨(R Z499 u27 27),Z3690,(R Z499 u27 27),(R Z499 u27 27)⟩,⟨Z1216,Z4139,Z1216,Z1216⟩,(R u70 Z1950 70),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3858,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,Z2203,(R u120 Z2894 120)⟩,⟨⟨Z863,Z3946,Z863,Z863⟩,Z1640,Z2394,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3327,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,Z3955,Z878,Z878⟩,(R u1 Z1653 1),Z2401⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3519,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z4037,Z1045,Z1045⟩,Z1803,(R Z2617 u52 52)⟩,⟨⟨(R u91 Z506 91),Z3703,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1235 57),Z4152,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1968 7),Z2758⟩,⟨⟨(R u7 Z691 7),Z3863,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1465,(R (R Z2220 u105 105) u123 123),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3378,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z929 91),Z3975,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1705,(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3569,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4058 u90 90),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1836,(R u120 Z2674 120)⟩,⟨⟨Z556,Z3749,Z556,Z556⟩,(R Z1293 u58 58),(R u71 Z2003 71),Z2787⟩,⟨⟨(R u71 Z727 71),Z3885,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,(R Z2274 u112 112),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3424,Z161,Z161⟩,⟨(R Z973 u52 52),Z3995,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1742,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z405 65),Z3618,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4104,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1876 u5 5),(R u120 Z2690 120)⟩,⟨⟨(R Z602 u5 5),Z3784,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2080 57),Z2823⟩,⟨⟨Z792,Z3912,Z792,Z792⟩,(R u32 Z1536 32),(R (R Z2328 u105 105) u125 125),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3483,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z4015,Z1004,Z1004⟩,Z1774,Z2570⟩,⟨⟨Z448,Z3654,Z448,Z448⟩,⟨(R u71 Z1155 71),Z4125,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3823,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1421,(R (R Z2169 u110 110) u122 122),Z2846⟩,⟨⟨(R u65 Z835 65),Z3934,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1589 32),Z2382,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z896 u90 90),Z3959,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u65 Z1670 65),Z2422⟩,⟨⟨(R u71 Z308 71),Z3531,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),Z4042,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1823 u44 44) u52 52),Z2623⟩,⟨⟨Z513,Z3712,Z513,Z513⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4157,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1976 7),Z2762⟩,⟨⟨(R u7 Z700 7),Z3873,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),Z2252,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3385,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z3979,Z937,Z937⟩,Z1716,(R u57 Z2493 57)⟩,⟨⟨Z368,Z3593,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4078,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1846,(R u120 Z2678 120)⟩,⟨⟨Z568,Z3760,Z568,Z568⟩,(R u91 Z1350 91),(R u48 Z2016 48),(R u120 Z2792 120)⟩,⟨⟨Z735,Z3897,Z735,Z735⟩,(R u32 Z1494 32),(R u46 Z2281 46),Z3096⟩⟩,⟨⟨⟨Z187,Z3433,Z187,Z187⟩,⟨Z978,Z4001,Z978,Z978⟩,Z1746,(R u121 Z2531 121)⟩,⟨⟨Z421,Z3623,Z421,Z421⟩,⟨(R u7 Z1126 7),Z4110,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1884,Z2697⟩,⟨⟨Z610,Z3791,Z610,Z610⟩,(R u32 Z1387 32),Z2117,(R u120 Z2833 120)⟩,⟨⟨(R u1 Z802 1),Z3918,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1544 32),(R u48 (R u46 Z2333 46) 48),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3495,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z4021,Z1019,Z1019⟩,Z1780,Z2583⟩,⟨⟨(R Z468 u90 90),Z3661,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u32 Z1168 32),Z4130,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1924 6),Z2732⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3833,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1436,(R (R Z2191 u44 44) u59 59),Z2858⟩,⟨⟨Z847,Z3938,Z847,Z847⟩,(R u32 Z1601 32),(R u48 Z2386 48),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z3965,Z905,Z905⟩,(R u65 Z1682 65),(R Z2429 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3548,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4047,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1827,Z2633⟩,⟨⟨Z527,Z3718,Z527,Z527⟩,⟨Z1272,Z4165,Z1272,Z1272⟩,(R u71 Z1988 71),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z706 7),Z3877,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),Z2259,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3408,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,(R Z3983 u90 90),Z951,Z951⟩,Z1724,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z379 1),Z3609,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z4083,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1850,Z2682⟩,⟨⟨Z577,Z3764,Z577,Z577⟩,(R u91 Z1356 91),(R u120 Z2049 120),Z2797⟩,⟨⟨(R u48 Z746 48),Z3902,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1500,Z2294,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3439,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,Z4005,Z986,Z986⟩,Z1752,Z2548⟩,⟨⟨Z431,Z3635,Z431,Z431⟩,⟨(R u71 Z1139 71),Z4114,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,Z2704⟩,⟨⟨Z618,Z3805,Z618,Z618⟩,Z1391,(R u46 Z2135 46),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z811 1),Z3922,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1571 91),(R u48 (R u46 Z2340 46) 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3505,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1028 u5 5),Z4026,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1789,(R Z2591 u122 122)⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,⟨(R u120 Z1196 120),Z4135,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1941 70),Z2742⟩,⟨⟨(R u70 Z661 70),Z3840,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1452 u61 61),(R (R Z2195 u44 44) u59 59),(R u120 Z2891 120)⟩,⟨⟨Z856,Z3943,Z856,Z856⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2390 48),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3372,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z924 u27 27),Z3969,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1696,(R Z2433 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3563,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),(R Z4053 u90 90),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1832,(R Z2642 u123 123)⟩,⟨⟨(R Z550 u44 44),Z3724,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1280,(R u71 Z1997 71),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z720 71),Z3881,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1484 32),Z2269,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3415,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z957,Z3991,Z957,Z957⟩,Z1731,Z2511⟩,⟨⟨Z391,Z3614,Z391,Z391⟩,⟨Z1105,Z4088,Z1105,Z1105⟩,Z1864,(R u120 Z2686 120)⟩,⟨⟨Z590,Z3778,Z590,Z590⟩,(R u91 Z1365 91),(R u57 Z2072 57),Z2818⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3906,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R (R Z1529 u90 90) u96 96),(R (R Z2324 u105 105) u110 110),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3446,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z4011,Z1000,Z1000⟩,Z1763,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z440,Z3645,Z440,Z440⟩,⟨(R u71 Z1148 71),Z4120,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1902 u69 69),(R Z2721 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3811,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R (R Z2165 u105 105) u110 110),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z826 65),Z3928,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1576,(R u48 (R u46 Z2345 46) 48),Z3245⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3512,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1037,Z4031,Z1037,Z1037⟩,Z1797,Z2606⟩,⟨⟨(R Z500 u27 27),Z3696,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u57 Z1223 57),Z4147,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1952 u110 110),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3859,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,Z2205,(R u120 Z2896 120)⟩,⟨⟨Z866,(R Z3947 u90 90),Z866,Z866⟩,(R u1 Z1644 1),Z2395,Z3321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
