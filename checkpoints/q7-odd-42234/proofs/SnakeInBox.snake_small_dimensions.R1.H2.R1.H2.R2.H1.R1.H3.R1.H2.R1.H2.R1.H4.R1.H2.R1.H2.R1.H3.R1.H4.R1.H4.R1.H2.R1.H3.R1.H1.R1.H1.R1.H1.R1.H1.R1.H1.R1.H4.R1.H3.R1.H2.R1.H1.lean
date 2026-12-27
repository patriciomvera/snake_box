import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2156231 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17248952545) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 109963645616186) (lf 29139809902627) (lf 29139809902627)) (lf 35738356260897) (lf 140202833862871)) (node (node (lf 385055) (lf 3178801) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 16643981418) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56629748359235) (lf 1062977070777794724)) (node (node (lf 47830836371475) (lf 12483338298) (lf 47830836371475) (lf 47830836371475)) (lf 62126769446953) (lf 7315529805) (lf 16175177957)) (node (node (lf 10537361557) (lf 12483436602) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 5839044630) (lf 16510632114))) (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 125357211287616) (lf 99517413531813) (lf 99517413531813)) (lf 7121298999747529801888) (lf 9371950412022486253726)) (node (node (lf 401425) (lf 3211591) (lf 401425) (lf 401425)) (lf 102266125508770) (lf 127008023060679) (lf 131407143526599)) (node (node (lf 17593863929864) (lf 15436128358) (lf 17593863929864) (lf 17593863929864)) (lf 12550824099) (lf 6375989323) (lf 69826572574799)) (node (node (lf 12819112095) (lf 15436226662) (lf 12819112095) (lf 12819112095)) (lf 11658630518499585654812) (lf 119311441764553) (lf 136904835801273))) (node (node (node (lf 1630343) (lf 3260687) (lf 1630343) (lf 1630343)) (node (lf 56628003266595) (lf 123159530176596) (lf 56628003266595) (lf 56628003266595)) (lf 15235375299) (lf 141302345441441)) (node (node (lf 1220629) (lf 3342685) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 43985364615176) (lf 136904835915977)) (node (node (lf 7969714099905612644488) (lf 12080701492) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 62127843434569) (lf 1144046262788341966)) (node (node (lf 53330676293661) (lf 123155503644696) (lf 53330676293661) (lf 53330676293661)) (lf 12685058221) (lf 123709622395033) (lf 17181802684))) (node (node (node (lf 630813) (lf 3244321) (lf 630813) (lf 630813)) (node (lf 26391030841380) (lf 1785962) (lf 26391030841380) (lf 26391030841380)) (lf 117111478853827) (lf 7248584740)) (node (node (lf 99516339658901) (lf 3342715) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 8560262138234951729288) (lf 9150634525732254580904)) (node (node (lf 102815008776339) (lf 15435874311) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 1744981) (lf 132507192107217)) (node (node (lf 8265006124671624741008) (lf 11275157544) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 8523341855) (lf 1567303803253391388) (lf 1153061708850118846)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303956119745) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 123157785346106) (lf 55528894275619) (lf 55528894275619)) (lf 35738289143840) (lf 122610245099727)) (node (node (lf 1433745) (lf 3326257) (lf 1433745) (lf 1433745)) (lf 8560118009301034123400) (lf 47834057990211) (lf 7382818854)) (node (node (lf 87421443301523) (lf 13422862408) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 14027432139) (lf 16175177901)) (node (node (lf 12684861589) (lf 13422960712) (lf 12684861589) (lf 12684861589)) (lf 855787295844221082) (lf 122610110881943) (lf 17114783975))) (node (node (node (lf 1122437) (lf 3260681) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 139650862661696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933327044768) (lf 53332689952801)) (node (node (lf 1450129) (lf 3342663) (lf 1450129) (lf 1450129)) (lf 3288703013) (lf 7896134315035445444742) (lf 9076870068535266394278)) (node (node (lf 119307280507029) (lf 16107217008) (lf 119307280507029) (lf 119307280507029)) (lf 33538661720085) (lf 14027448523) (lf 61030076833839)) (node (node (lf 14966579355) (lf 16107315312) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 136904298930391) (lf 1121531562716496056))) (node (node (node (lf 79791760533807327459983364) (lf 3195157) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 131955623329876) (lf 96218610196643) (lf 96218610196643)) (lf 55530236715075) (lf 1153045214564843680)) (node (node (lf 46732801122323) (lf 3178861) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488486564) (lf 119311039013063) (lf 132506789388489)) (node (node (lf 7969822190145161560200) (lf 12886007872) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846776247694688404) (lf 62128917192781) (lf 1144045712428351662)) (node (node (lf 87046201075363972919820304) (lf 131951596797976) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4362592315) (lf 9150593986187843240088) (lf 8523604031))) (node (node (node (lf 1417361) (lf 3227941) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 126458870415456) (lf 101716168335525) (lf 101716168335525)) (lf 125908377182403) (lf 130307766132963)) (node (node (lf 6641530511650192507012) (lf 1106053) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452267) (lf 1486230763086635074) (lf 7449960523)) (node (node (lf 837756402579759250) (lf 16107044871) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 5704810516) (lf 141303419347153)) (node (node (lf 2886000675) (lf 105565196386356) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 53332690001951) (lf 17249067257)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 131953878499386) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421857) (lf 140202699612319)) (node (node (lf 1695879) (lf 3277119) (lf 1695879) (lf 1695879)) (lf 10994520702001000833058) (lf 98530627489893313900199942) (lf 131407277777123)) (node (node (lf 963857191877664902) (lf 14362386518) (lf 963857191877664902) (lf 963857191877664902)) (lf 132504104607913) (lf 15906513101) (lf 1957999)) (node (node (lf 4228128799) (lf 14362484822) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 135804116066455) (lf 2039929))) (node (node (node (lf 1105927) (lf 3195149) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 123158724870216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5033730115) (lf 436900847076114464)) (node (node (lf 14295127719955) (lf 3178833) (lf 14295127719955) (lf 14295127719955)) (lf 7315234853) (lf 1646665) (lf 9076870067985174806694)) (node (node (lf 119309428007063) (lf 1187847) (lf 119309428007063) (lf 119309428007063)) (lf 32988905898004) (lf 13893198023) (lf 110621361578709332567638062)) (node (node (lf 8191210140627843104918) (lf 92369177608216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107381) (lf 136903762043033) (lf 876603))) (node (node (node (lf 7379382255801213173892) (lf 3211543) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 783718705347707014) (lf 125358687682646) (lf 783718705347707014) (lf 783718705347707014)) (lf 46734412161093) (lf 15369789635)) (node (node (lf 46732801187861) (lf 3309935) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 128107132035269) (lf 128108474212521)) (node (node (lf 1270031589472165906) (lf 14228185172) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 507926) (lf 101553901350691461298487312) (lf 62129722499121)) (node (node (lf 123708011454623) (lf 105564391079976) (lf 123708011454623) (lf 123708011454623)) (lf 4362592287) (lf 14899962058) (lf 141304358953183))) (node (node (node (lf 1679493) (lf 3211559) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 126459138850916) (lf 128104984289447) (lf 128104984289447)) (lf 125908377247941) (lf 130307766132933)) (node (node (lf 7822230220957885309060) (lf 1187973) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8781505959783715651750) (lf 120410282221763) (lf 62129722712165)) (node (node (lf 4093878299) (lf 17046757502) (lf 4093878299) (lf 4093878299)) (lf 1116994424494424216) (lf 14497259668) (lf 9445818464107210014896)) (node (node (lf 12013838499) (lf 14631206964) (lf 12013838499) (lf 12013838499)) (lf 140200551866527) (lf 69825364418591) (lf 141304358969585)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 116561118134336) (lf 125905424130211) (lf 125905424130211)) (lf 141300197744817) (lf 8265145767599913156766)) (node (node (lf 927837191354318982) (lf 3227973) (lf 927837191354318982) (lf 927837191354318982)) (lf 102815948431523) (lf 118210990497987) (lf 131407277777095)) (node (node (lf 18143619768329) (lf 15033475168) (lf 18143619768329) (lf 18143619768329)) (lf 8855301943827363070096) (lf 5436465223) (lf 62129856929839)) (node (node (lf 6375858207) (lf 15033573472) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 1108004270018969750) (lf 136905775325369))) (node (node (node (lf 581639) (lf 3326221) (lf 581639) (lf 581639)) (node (lf 3154452519) (lf 131954818023496) (lf 3154452519) (lf 3154452519)) (lf 13624713411) (lf 123710025179297)) (node (node (lf 10403111059) (lf 3178845) (lf 10403111059) (lf 10403111059)) (lf 12684992683) (lf 43985364631620) (lf 128108608659625)) (node (node (lf 101715094446217) (lf 10201653272) (lf 101715094446217) (lf 101715094446217)) (lf 103915996995749) (lf 16040714439) (lf 140203907735759)) (node (node (lf 53328528793625) (lf 109961363914776) (lf 53328528793625) (lf 53328528793625)) (lf 106115557138589) (lf 136903762026697) (lf 17181802684))) (node (node (node (lf 630801) (lf 3195163) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 139652339056726) (lf 26940786663461) (lf 26940786663461)) (lf 97926090784102505085681668) (lf 1035953273856082082)) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 128107668971721) (lf 136904835670185)) (node (node (lf 120407194837147) (lf 15033171975) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 8265082710607389065360) (lf 62129789599792)) (node (node (lf 123708011454617) (lf 14631108648) (lf 123708011454617) (lf 123708011454617)) (lf 4228341807) (lf 122060489179290) (lf 141304358756543))) (node (node (node (lf 918828892453732484) (lf 3195179) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 15435907174) (lf 128105521160357) (lf 128105521160357)) (lf 8412670172895966150788) (lf 1062977070778040516)) (node (node (lf 2080579607) (lf 11275378728) (lf 2080579607) (lf 2080579607)) (lf 62126769446959) (lf 1679437) (lf 59930565189677)) (node (node (lf 4093878293) (lf 11275477032) (lf 4093878293) (lf 4093878293)) (lf 279256166205571098) (lf 1761367) (lf 9445818463007429755056)) (node (node (lf 15235080355) (lf 12080463924) (lf 15235080355) (lf 15235080355)) (lf 1144019871287591070) (lf 123710025195727) (lf 141304358904001))))) (node (node (node (node (node (lf 286739) (lf 17248952513) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 116560715481146) (lf 55528088969251) (lf 55528088969251)) (lf 35738356162593) (lf 123710025162911)) (node (node (lf 647215) (lf 3211569) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 17046683754) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 47834058006599) (lf 1892455)) (node (node (lf 5838659603) (lf 12885426181) (lf 5838659603) (lf 5838659603)) (lf 91880723694654925561987088) (lf 6241755205) (lf 132507057823949)) (node (node (lf 12684861595) (lf 12885426193) (lf 12684861595) (lf 12684861595)) (lf 105015911276699) (lf 51682885550102) (lf 17114800375))) (node (node (node (lf 172037) (lf 3178761) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 126456722931776) (lf 125905692598437) (lf 125905692598437)) (lf 9445602264933595545776) (lf 1843297)) (node (node (lf 663569) (lf 3227975) (lf 663569) (lf 663569)) (lf 1417261) (lf 127007486173379) (lf 127008828350631)) (node (node (lf 88520954929301) (lf 868357) (lf 88520954929301) (lf 88520954929301)) (lf 12550824083) (lf 6375989319) (lf 69826572574767)) (node (node (lf 14966595743) (lf 868369) (lf 14966595743) (lf 14966595743)) (lf 11658617006051033448476) (lf 136903762043093) (lf 1153058410315186392))) (node (node (node (lf 1122313) (lf 3293455) (lf 1122313) (lf 1122313)) (node (lf 6912532515) (lf 125358553464916) (lf 6912532515) (lf 6912532515)) (lf 1017924579749298371) (lf 1153045214564909264)) (node (node (lf 29138736029715) (lf 3277151) (lf 29138736029715) (lf 29138736029715)) (lf 12684992677) (lf 119310502125765) (lf 136904835915945)) (node (node (lf 7969822190145161576596) (lf 12482723847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163571364) (lf 62128917192783) (lf 1144046262788341934)) (node (node (lf 53330676293657) (lf 125354526933016) (lf 53330676293657) (lf 53330676293657)) (lf 12685058205) (lf 136904298930329) (lf 2089087))) (node (node (node (lf 630829) (lf 3277089) (lf 630829) (lf 630829)) (node (lf 22542538801160) (lf 16107913328) (lf 22542538801160) (lf 22542538801160)) (lf 125907571876035) (lf 6778552356)) (node (node (lf 117108525703317) (lf 57349) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 8560262142083443769480) (lf 9150666052579047833768)) (node (node (lf 120407194820755) (lf 15436144742) (lf 120407194820755) (lf 120407194820755)) (lf 106115288604825) (lf 51132995510293) (lf 132507192107185)) (node (node (lf 1335331) (lf 131952670539816) (lf 1335331) (lf 1335331)) (lf 96114251527134608856825886) (lf 1826911) (lf 1153061708849987774)))) (node (node (node (node (lf 1204357) (lf 141303419248833) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 125356808634426) (lf 29140078370853) (lf 29140078370853)) (lf 35738289045536) (lf 140202699612375)) (node (node (lf 1695889) (lf 3195197) (lf 1695889) (lf 1695889)) (lf 8560118009301034107016) (lf 56630151012419) (lf 60480052314150)) (node (node (lf 118207768879251) (lf 14227767301) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783081) (lf 13758980293) (lf 15906676941)) (node (node (lf 846764701413228692) (lf 14227767313) (lf 846764701413228692) (lf 846764701413228692)) (lf 855787295844155546) (lf 135804250415303) (lf 17114783959))) (node (node (node (lf 1220741) (lf 3293449) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 116561655005256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602263833815416992) (lf 53332555735073)) (node (node (lf 1712273) (lf 3162443) (lf 1712273) (lf 1712273)) (lf 4094042157) (lf 8486430125394151096454) (lf 8781695141208057757862)) (node (node (lf 101715631349911) (lf 16644087928) (lf 101715631349911) (lf 101715631349911)) (lf 4026966052) (lf 14027448519) (lf 69826438291535)) (node (node (lf 12819095703) (lf 16644186232) (lf 12819095703) (lf 12819095703)) (lf 12953559227) (lf 123709622509721) (lf 1153058409375531192))) (node (node (node (lf 79791760605864921497911300) (lf 3227925) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 139652204838996) (lf 127004935774371) (lf 127004935774371)) (lf 46734412128323) (lf 9445746397715736690848)) (node (node (lf 29139004497941) (lf 3309933) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 128107132035271) (lf 132506789388457)) (node (node (lf 1269787) (lf 13422362631) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 62128917192777) (lf 1974385)) (node (node (lf 106113677910173) (lf 139648178307096) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244511) (lf 9150593986187843141784) (lf 69826438225983))) (node (node (node (lf 1679505) (lf 3309861) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 15033253984) (lf 92919941079177) (lf 92919941079177)) (lf 117111747322053) (lf 128108474425541)) (node (node (lf 7822122132367603810436) (lf 139269) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226791) (lf 1486246156383649867) (lf 7449960491)) (node (node (lf 981871590655615122) (lf 16107233392) (lf 981871590655615122) (lf 981871590655615122)) (lf 864792845361676440) (lf 50583239688212) (lf 141303419347121)) (node (node (lf 23092294615075) (lf 109963242962996) (lf 23092294615075) (lf 23092294615075)) (lf 140200686117039) (lf 69825498701903) (lf 17249067249)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 136351925076026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197744829) (lf 140202699579599)) (node (node (lf 1433759) (lf 3350935) (lf 1433759) (lf 1433759)) (lf 10994736874783114616866) (lf 98531217785703672605851654) (lf 128108608643271)) (node (node (lf 963857191810515078) (lf 1785861) (lf 963857191810515078) (lf 963857191810515078)) (lf 7084346957107568115856) (lf 15906480325) (lf 62129856929895)) (node (node (lf 6375612447) (lf 1785873) (lf 6375612447) (lf 6375612447)) (lf 35738222026805) (lf 1108007568621101254) (lf 141303956300009))) (node (node (node (lf 73735) (lf 3244301) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 125357748158536) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 53332622835744)) (node (node (lf 10134659219) (lf 3211601) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 44535120453701) (lf 132506789404901)) (node (node (lf 88520954912905) (lf 1105937) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447603) (lf 14966972619) (lf 140203907735783)) (node (node (lf 1318945) (lf 98966247473176) (lf 1318945) (lf 1318945)) (lf 12685107373) (lf 123709622493385) (lf 207816154234938))) (node (node (node (lf 7379454313395251101828) (lf 3227927) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035923583082487942) (lf 126458199326806) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55530505183301) (lf 15369789603)) (node (node (lf 83417800140907063963435012) (lf 3342703) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449485359) (lf 128107668906181) (lf 136905372803273)) (node (node (lf 1270046982769180699) (lf 14362001415) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 311318) (lf 114912858317001) (lf 62129789829200)) (node (node (lf 106113677893785) (lf 109962437656616) (lf 106113677893785) (lf 106113677893785)) (lf 8523358271) (lf 14899962010) (lf 141304358953151))) (node (node (node (lf 1417373) (lf 3227943) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 15301689444) (lf 128105521160359) (lf 128105521160359)) (lf 7822338331541218279556) (lf 130307766132901)) (node (node (lf 1237015) (lf 10200743941) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 120410416439491) (lf 62129722712141)) (node (node (lf 2214830101) (lf 10200743953) (lf 2214830101) (lf 2214830101)) (lf 1116998273120665752) (lf 118761551593620) (lf 8892402629997261095088)) (node (node (lf 15235063971) (lf 123157382692916) (lf 15235063971) (lf 15235063971)) (lf 864796144299262110) (lf 12913288357932668928030) (lf 141304358969569)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 117660629778496) (lf 99517413499043) (lf 99517413499043)) (lf 141300197728441) (lf 9371954918371161194654)) (node (node (lf 1187857) (lf 3293509) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 127007083520195) (lf 131407277777063)) (node (node (lf 17593863946260) (lf 15301640197) (lf 17593863946260) (lf 17593863946260)) (lf 12550840499) (lf 6376005711) (lf 69826572574823)) (node (node (lf 3468267126628559306774) (lf 15301640209) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 33539064504349) (lf 9076798002144061472918) (lf 141303956185305))) (node (node (node (lf 1122439) (lf 3162383) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 139651399532616) (lf 56628003282983) (lf 56628003282983)) (lf 15235326147) (lf 141302345490641)) (node (node (lf 12013723795) (lf 3195229) (lf 12013723795) (lf 12013723795)) (lf 15906218155) (lf 360328107062231048) (lf 136905372803303)) (node (node (lf 119307280490633) (lf 11274616839) (lf 119307280490633) (lf 119307280490633)) (lf 103915996995733) (lf 16040845519) (lf 140203907735727)) (node (node (lf 53330676293663) (lf 116558433779736) (lf 53330676293663) (lf 53330676293663)) (lf 12953559221) (lf 119311307448473) (lf 2097340))) (node (node (node (lf 237573) (lf 3277083) (lf 237573) (lf 237573)) (node (lf 22542605918217) (lf 15034171488) (lf 22542605918217) (lf 22542605918217)) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 117108257235091) (lf 3195259) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 8560262142083443769540) (lf 9150666052579048063176)) (node (node (lf 102814874558611) (lf 15033491552) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 8855378520966094717072) (lf 62129655382064)) (node (node (lf 7084274890716363292816) (lf 123156577386536) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4228341791) (lf 53332555767885) (lf 140204310388959))) (node (node (node (lf 253969) (lf 3244331) (lf 253969) (lf 253969)) (node (lf 128104447385737) (lf 131956831289446) (lf 128104447385737) (lf 128104447385737)) (lf 8412670172896167501956) (lf 1062977070778040484)) (node (node (lf 47830836387863) (lf 12080021509) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605737) (lf 5167996997) (lf 62129722662989)) (node (node (lf 6241361941) (lf 12080021521) (lf 6241361941) (lf 6241361941)) (lf 105016045559987) (lf 52232641372183) (lf 2023651)) (node (node (lf 15235113123) (lf 131953475846196) (lf 15235113123) (lf 15235113123)) (lf 1144019321196232862) (lf 140202833862875) (lf 17249018097))))) (node (node (node (node (node (lf 548883) (lf 17248821441) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 117660227125306) (lf 29140078338083) (lf 29140078338083)) (lf 35738221944865) (lf 140202833862863)) (node (node (lf 9961593105864873607174) (lf 3244337) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 139654083887216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630151028807) (lf 61029808136231)) (node (node (lf 5838725143) (lf 12885991488) (lf 5838725143) (lf 5838725143)) (lf 91882494582086001678942224) (lf 7315497029) (lf 132507057823917)) (node (node (lf 10805813397) (lf 12886089792) (lf 10805813397) (lf 10805813397)) (lf 102816351084699) (lf 122610110881991) (lf 16712130791))) (node (node (node (lf 303109) (lf 3211529) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 12885770304) (lf 125906229469349) (lf 125906229469349)) (lf 9445602264933595545760) (lf 53332690051153)) (node (node (lf 1187977) (lf 3260743) (lf 1187977) (lf 1187977)) (lf 3288703019) (lf 127008023044291) (lf 135805189808295)) (node (node (lf 84122774184073) (lf 1089642) (lf 84122774184073) (lf 84122774184073)) (lf 837768498751226002) (lf 7449731143) (lf 69826438324327)) (node (node (lf 10671579287) (lf 1187946) (lf 10671579287) (lf 10671579287)) (lf 106115557187765) (lf 119311441764505) (lf 1153058410315186360))) (node (node (node (lf 40134926082057) (lf 3326223) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912598055) (lf 126458065109076) (lf 6912598055) (lf 6912598055)) (lf 1613893) (lf 1013431976446263456)) (node (node (lf 46730922074131) (lf 3318163) (lf 46730922074131) (lf 46730922074131)) (lf 15906218149) (lf 128106595147973) (lf 128108608430249)) (node (node (lf 7969822186296669536392) (lf 12483354682) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571348) (lf 53331750395977) (lf 1080995317645164718)) (node (node (lf 87045020344130017658339344) (lf 126454038577176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 7084401006900703232156) (lf 136903761928345) (lf 8523735135))) (node (node (node (lf 9887797121271134814212) (lf 3178789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26391030824968) (lf 17047437438) (lf 26391030824968) (lf 26391030824968)) (lf 117111747289283) (lf 59380406452260)) (node (node (lf 117110136316053) (lf 1105925) (lf 117110136316053) (lf 117110136316053)) (lf 11745452199) (lf 8560262142083443753096) (lf 9150666052578913616040)) (node (node (lf 120409073901723) (lf 868359) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184553) (lf 6174711876) (lf 141303419363561)) (node (node (lf 2617548835) (lf 139649252048936) (lf 2617548835) (lf 2617548835)) (lf 106115691405487) (lf 53332690001999) (lf 1153061708313116862)))) (node (node (node (node (lf 1335429) (lf 9482770504547611443392) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 126456320278586) (lf 55528357437477) (lf 55528357437477)) (lf 35738154827808) (lf 122610245099679)) (node (node (lf 1302663) (lf 3277117) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 56630687883331) (lf 6912786470)) (node (node (lf 118208171548823) (lf 14228168788) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849705) (lf 15906480331) (lf 15906676909)) (node (node (lf 1302559) (lf 14228267092) (lf 1302559) (lf 1302559)) (lf 846779546229620890) (lf 122609976533143) (lf 16577781975))) (node (node (node (lf 1351813) (lf 3326217) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 117661166649416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1597507) (lf 53332622934096)) (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (lf 7315267629) (lf 8486466157489772093574) (lf 9076843046387410583718)) (node (node (lf 119307817394327) (lf 17046683653) (lf 119307817394327) (lf 119307817394327)) (lf 4026966036) (lf 14966989007) (lf 69826438291503)) (node (node (lf 14966579351) (lf 17046683665) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 136903762043081) (lf 1040491))) (node (node (node (lf 110512261243017) (lf 3277077) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 14631485526) (lf 127005338443943) (lf 127005338443943)) (lf 55530505150531) (lf 1153045214162190496)) (node (node (lf 46731190542357) (lf 3342701) (lf 46731190542357) (lf 46731190542357)) (lf 3288719403) (lf 128107668906183) (lf 136904835899593)) (node (node (lf 17044376608787) (lf 13422878792) (lf 17044376608787) (lf 17044376608787)) (lf 4228177943) (lf 101553310987325458780586000) (lf 62129856946225)) (node (node (lf 106113677910169) (lf 98967321215016) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956091) (lf 9150593986187708924056) (lf 69826371108926))) (node (node (node (lf 1286277) (lf 3326245) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 131956428636256) (lf 128104447402149) (lf 128104447402149)) (lf 125907840344261) (lf 130307497681093)) (node (node (lf 7822230218758660702340) (lf 1187845) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452263) (lf 113813212455107) (lf 495455339819909162)) (node (node (lf 981886983818403986) (lf 16644104312) (lf 981886983818403986) (lf 981886983818403986)) (lf 1116998273120764072) (lf 119311307415701) (lf 141303419314385)) (node (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (lf 140200686117023) (lf 69825498701855) (lf 17249067233)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 139650460008506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197744825) (lf 140202699579551)) (node (node (lf 1695903) (lf 3178821) (lf 1695903) (lf 1695903)) (lf 10994736881380318609451) (lf 98531217821735768159698950) (lf 128108608643239)) (node (node (lf 1253401) (lf 1785989) (lf 1253401) (lf 1253401)) (lf 8855234388183685070992) (lf 1062963875027697860) (lf 69826572574827)) (node (node (lf 4228112407) (lf 1786001) (lf 4228112407) (lf 4228112407)) (lf 35738222026797) (lf 999917878962077846) (lf 141303956299961))) (node (node (node (lf 188423) (lf 3260685) (lf 188423) (lf 188423)) (node (lf 2751782947) (lf 126457259802696) (lf 2751782947) (lf 2751782947)) (lf 40686628405315) (lf 53332488618016)) (node (node (lf 10403094675) (lf 3244369) (lf 10403094675) (lf 10403094675)) (lf 11879686315) (lf 40136939708425) (lf 136904835916005)) (node (node (lf 101715631349909) (lf 1187975) (lf 101715631349909) (lf 101715631349909)) (lf 101716973740197) (lf 16040714443) (lf 132507192058063)) (node (node (lf 53328528793629) (lf 102264782405656) (lf 53328528793629) (lf 53328528793629)) (lf 12685107357) (lf 136904298930389) (lf 17248919741))) (node (node (node (lf 237585) (lf 3277079) (lf 237585) (lf 237585)) (node (lf 1035923583015338118) (lf 14362165334) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55531042054213) (lf 15504007363)) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3154468903) (lf 119310502109321) (lf 136905372803241)) (node (node (lf 87421711769747) (lf 14362402902) (lf 87421711769747) (lf 87421711769747)) (lf 4161060886) (lf 123709085556937) (lf 62129789829168)) (node (node (lf 123705863938201) (lf 116559507521576) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956079) (lf 122060489179290) (lf 141304358887647))) (node (node (node (lf 1679517) (lf 3309863) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 131956697071716) (lf 101716705222821) (lf 101716705222821)) (lf 8412634141899923931268) (lf 128108474179749)) (node (node (lf 1677910035) (lf 10201636888) (lf 1677910035) (lf 1677910035)) (lf 35737416622121) (lf 113263389532354) (lf 62129722712109)) (node (node (lf 4093911069) (lf 10201735192) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 14295793812) (lf 9445818464107209818288)) (node (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (lf 1144019871287689390) (lf 12913288357382309134366) (lf 141304358969537)))) (node (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 14631305280) (lf 125905692565667) (lf 125905692565667)) (lf 141300197728433) (lf 9371954918371161129118)) (node (node (lf 139273) (lf 3342661) (lf 139273) (lf 139273)) (lf 95669055742114) (lf 118211393167559) (lf 135805324288167)) (node (node (lf 13745371906056) (lf 15301910628) (lf 13745371906056) (lf 13745371906056)) (lf 12148170915) (lf 7449747535) (lf 62129856897103)) (node (node (lf 10805829787) (lf 15302008932) (lf 10805829787) (lf 10805829787)) (lf 35738221977645) (lf 1108007568553853078) (lf 141303956185273))) (node (node (node (lf 1237127) (lf 3211535) (lf 1237127) (lf 1237127)) (node (lf 6912548903) (lf 117661971955796) (lf 6912548903) (lf 6912548903)) (lf 13624729795) (lf 123710025113761)) (node (node (lf 12013756563) (lf 3244381) (lf 12013756563) (lf 12013756563)) (lf 11879686309) (lf 40136872591368) (lf 132506789404873)) (node (node (lf 119309428007061) (lf 11275395112) (lf 119309428007061) (lf 119309428007061)) (lf 99517816152213) (lf 1712209) (lf 140203773452495)) (node (node (lf 35736342732825) (lf 117657945423896) (lf 35736342732825) (lf 35736342732825)) (lf 12953559213) (lf 136903762026649) (lf 17181802684))) (node (node (node (lf 368645) (lf 3178785) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 15302606948) (lf 26940786663433) (lf 26940786663433)) (lf 97926681115943859833552900) (lf 59930162274341)) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 7969930299079227113608) (lf 9150666052579048063144)) (node (node (lf 120407060603027) (lf 15301640199) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 8855446076609906966672) (lf 132507192107241)) (node (node (lf 8264866511433774596240) (lf 125355600674856) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8523341883) (lf 53332555767837) (lf 140203773386943))) (node (node (node (lf 385041) (lf 3309867) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 139653412798566) (lf 128105521225897) (lf 128105521225897)) (lf 1630279) (lf 1044961022799544484)) (node (node (lf 5838675991) (lf 12080685108) (lf 5838675991) (lf 5838675991)) (lf 62125695672361) (lf 5436448837) (lf 62129722662957)) (node (node (lf 6241624093) (lf 12080783412) (lf 6241624093) (lf 6241624093)) (lf 105016045559963) (lf 6308945990) (lf 2023603)) (node (node (lf 8338730055520019054755) (lf 139650057355316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1581121) (lf 123710025195679) (lf 17249018081))))) (node (node (node (node (node (lf 548899) (lf 141303956250849) (lf 548899) (lf 548899)) (node (lf 55528357404707) (lf 14631256122) (lf 55528357404707) (lf 55528357404707)) (lf 35738289143856) (lf 140202833862815)) (node (node (lf 1302673) (lf 3309873) (lf 1302673) (lf 1302673)) (lf 8560118005452542083208) (lf 56630687899719) (lf 7382818886)) (node (node (lf 84023517438318590189256710) (lf 13422362629) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91882494649641645491191824) (lf 7315628109) (lf 16175177933)) (node (node (lf 12684894365) (lf 13422362641) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 135804653084887) (lf 16712130775))) (node (node (node (lf 565253) (lf 3227913) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 131954281152576) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595480224) (lf 53332690051105)) (node (node (lf 1319057) (lf 3293511) (lf 1319057) (lf 1319057)) (lf 3020251173) (lf 127008023109831) (lf 9076870068535266394310)) (node (node (lf 101715094462613) (lf 16107044869) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 7449862223) (lf 61030076833871)) (node (node (lf 12819095707) (lf 16107044881) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 123709622509769) (lf 1153058410315055288))) (node (node (node (lf 79790579942186610048679940) (lf 3178773) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 14227947604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734143692867) (lf 1153045214564909216)) (node (node (lf 46731190509587) (lf 3342687) (lf 46731190509587) (lf 46731190509587)) (lf 15906349229) (lf 110514274869385) (lf 136905372803301)) (node (node (lf 7969822190145161576584) (lf 12885426183) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828761849185206420) (lf 62127843418185) (lf 1144046262788145326)) (node (node (lf 87046200935750735069642768) (lf 10201415704) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1564735) (lf 9150593986187843240136) (lf 8523735103))) (node (node (node (lf 1286289) (lf 3195173) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 125359358771296) (lf 97318121824421) (lf 97318121824421)) (lf 125907840311491) (lf 59380406452260)) (node (node (lf 117110136348821) (lf 1089543) (lf 117110136348821) (lf 117110136348821)) (lf 12819226795) (lf 1663051) (lf 7449976939)) (node (node (lf 120409073868947) (lf 1106026) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184537) (lf 6174711828) (lf 141303419347177)) (node (node (lf 2885984291) (lf 102266661453876) (lf 2885984291) (lf 2885984291)) (lf 106115691405471) (lf 69825498701911) (lf 1148553160883421374)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 12483117114) (lf 55528894308389) (lf 55528894308389)) (lf 106115691421881) (lf 140202699612367)) (node (node (lf 1433735) (lf 3309885) (lf 1433735) (lf 1433735)) (lf 32438613270563) (lf 56630687948871) (lf 60480052314150)) (node (node (lf 711652314142883974) (lf 14362001413) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751766697) (lf 14027432133) (lf 1080994217999302828)) (node (node (lf 2214846487) (lf 14362001425) (lf 2214846487) (lf 2214846487)) (lf 855786745484361882) (lf 135804653068439) (lf 1144050661371723990))) (node (node (node (lf 1613957) (lf 3178765) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 14631370824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4765294659) (lf 53332622934048)) (node (node (lf 1543675923) (lf 3342667) (lf 1543675923) (lf 1543675923)) (lf 4094009381) (lf 8486466157489704943750) (lf 9076870068535266164902)) (node (node (lf 119307280507017) (lf 17046741118) (lf 119307280507017) (lf 119307280507017)) (lf 3557064724) (lf 16040730831) (lf 110620845065368920025317422)) (node (node (lf 14966841503) (lf 17046839422) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 119311441666201) (lf 1040443))) (node (node (node (lf 6198790635083801870468) (lf 3326229) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 123159664394326) (lf 127005338427555) (lf 127005338427555)) (lf 55531042021443) (lf 15504023779)) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (lf 3288719399) (lf 119310502125705) (lf 136904835899561)) (node (node (lf 32437673615379) (lf 14227767303) (lf 32437673615379) (lf 32437673615379)) (lf 507942) (lf 101553901283135817486237712) (lf 62129856716849)) (node (node (lf 123705863954585) (lf 102265856147496) (lf 123705863954585) (lf 123705863954585)) (lf 4362592303) (lf 122610245001371) (lf 141304358953199))) (node (node (node (lf 1417349) (lf 3162407) (lf 1417349) (lf 1417349)) (node (lf 101716705222823) (lf 139653010145376) (lf 101716705222823) (lf 101716705222823)) (lf 125908377215173) (lf 125909316706469)) (node (node (lf 7822230220957683957892) (lf 1089553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040583343) (lf 120410416455883) (lf 1941613)) (node (node (lf 1286173) (lf 17046683655) (lf 1286173) (lf 1286173)) (lf 1116998273120764056) (lf 14497259716) (lf 141303419314353)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 69825364418639) (lf 17249067201)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 109964048269376) (lf 99517145063587) (lf 99517145063587)) (lf 106115691323553) (lf 9371954918371161194702)) (node (node (lf 1695919) (lf 3195205) (lf 1695919) (lf 1695919)) (lf 102816082665643) (lf 113812943986883) (lf 135805726957799)) (node (node (lf 18143619768341) (lf 15033171973) (lf 18143619768341) (lf 18143619768341)) (lf 8855301943827497320592) (lf 1695823) (lf 62129856929871)) (node (node (lf 6375596055) (lf 15033171985) (lf 6375596055) (lf 6375596055)) (lf 35738222026781) (lf 1108007568621101206) (lf 136905775456441))) (node (node (node (lf 319495) (lf 3293453) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 13422641224) (lf 56627600613411) (lf 56627600613411)) (lf 13356277955) (lf 141302345490649)) (node (node (lf 12013707411) (lf 3342673) (lf 12013707411) (lf 12013707411)) (lf 11611234469) (lf 44535120437257) (lf 128108608659657)) (node (node (lf 119307817394325) (lf 10200743943) (lf 119307817394325) (lf 119307817394325)) (lf 101716973740181) (lf 14966972615) (lf 132507192058031)) (node (node (lf 35736342749209) (lf 105563317338136) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138605) (lf 123709622493337) (lf 2097388))) (node (node (node (lf 368657) (lf 3162395) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 131955757547606) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 15504007331)) (node (node (lf 86321931657363) (lf 3162491) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 128106595131529) (lf 132506789159081)) (node (node (lf 102815008792731) (lf 1785991) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703145) (lf 132506252353737) (lf 508967238280806448)) (node (node (lf 123708011454621) (lf 117659019165736) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956063) (lf 14698496154) (lf 141304358887615))) (node (node (node (lf 1679533) (lf 3162411) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 139653278580836) (lf 128104984289445) (lf 128104984289445)) (lf 8412670170696942895236) (lf 130307497435301)) (node (node (lf 47830433718291) (lf 11274616837) (lf 47830433718291) (lf 47830433718291)) (lf 62125695688745) (lf 119860593524939) (lf 59930565189709)) (node (node (lf 6241394717) (lf 11274616849) (lf 6241394717) (lf 6241394717)) (lf 4228341803) (lf 118761551593620) (lf 9445818464106941382832)) (node (node (lf 12013854883) (lf 126455917625396) (lf 12013854883) (lf 12013854883)) (lf 1144019871287689374) (lf 123710025195735) (lf 141304358904033)))) (node (node (node (node (lf 1089541) (lf 3326211) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 123158187999296) (lf 125906229436579) (lf 125906229436579)) (lf 141300197695665) (lf 9371954918370892693662)) (node (node (lf 270353) (lf 3162439) (lf 270353) (lf 270353)) (lf 102266259734699) (lf 127007486189767) (lf 128108608413863)) (node (node (lf 17593863946248) (lf 15435874309) (lf 17593863946248) (lf 17593863946248)) (lf 12148170899) (lf 5302214727) (lf 62129856897071)) (node (node (lf 10805829783) (lf 15435874321) (lf 10805829783) (lf 10805829783)) (lf 35738221977629) (lf 123709622509781) (lf 141303956054201))) (node (node (node (lf 1368199) (lf 3244303) (lf 1368199) (lf 1368199)) (node (lf 3154436131) (lf 14631469140) (lf 3154436131) (lf 3154436131)) (lf 15235342531) (lf 141302345490593)) (node (node (lf 801725406134829203) (lf 3277149) (lf 801725406134829203) (lf 801725406134829203)) (lf 12685025453) (lf 43985364631560) (lf 132506789404841)) (node (node (lf 6789122479188201341064) (lf 12080021511) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447573) (lf 53331750412361) (lf 140203773452463)) (node (node (lf 53328528777241) (lf 14630977560) (lf 53328528777241) (lf 53328528777241)) (lf 12953559197) (lf 136904298930377) (lf 1933500))) (node (node (node (lf 368669) (lf 3211553) (lf 368669) (lf 368669)) (node (lf 26940786647049) (lf 15436824678) (lf 26940786647049) (lf 26940786647049)) (lf 112713432342723) (lf 7248584772)) (node (node (lf 117110136283283) (lf 3309947) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 8560226109437932765320) (lf 8855486620552901755048)) (node (node (lf 120409073885339) (lf 15301927012) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 8855446076609906933904) (lf 141303419363565)) (node (node (lf 8265006124671624773776) (lf 126455112319016) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8523341871) (lf 1567305453124812828) (lf 1153061708850118878))) (node (node (node (lf 647185) (lf 3326251) (lf 647185) (lf 647185)) (node (lf 128104984289417) (lf 16107044970) (lf 128104984289417) (lf 128104984289417)) (lf 47833655337027) (lf 1062975421309026468)) (node (node (lf 2080563219) (lf 12482723845) (lf 2080563219) (lf 2080563219)) (lf 62126769446957) (lf 6241787981) (lf 13429734148749316948012)) (node (node (lf 10805813403) (lf 12482723857) (lf 10805813403) (lf 10805813403)) (lf 103916399648923) (lf 6308945942) (lf 1859763)) (node (node (lf 1351717) (lf 105565599039546) (lf 1351717) (lf 1351717)) (lf 35738356260913) (lf 123710025162959) (lf 17249018049))))))
set_option maxRecDepth 524288 in
private def p2156231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12f428c84c0960711543314b018f061fcc2e187a695ff168c2cb4afd8cfa19ec2898472957f14e455f4afb8e7e14e404c4af384961b0c3564aef8f0a1e0255fc2ef01312a8e3c187f10fbd21fe32b801c8fb7143415d80788f9f29ac52d87cf10fe1f6c2e98a5a8f9f1f6c52d85d314d60ed44cc8919076601e455187db0f9e1eb45378a5b12b60df40b387e70fca1dec3c487eb0ba229a453684f10e262afc00e4aa38fb6296c57b8aee8fb71f6c551837f15f52a8e5358a5b0fb6057c3d68a6f12b6266456483ef0f9e246457d83b1076601e457987e10f6e1dec3c487070e1629a45368a670e262afc1178aa295e729ac57d83b113e60e4452d87db02ce1eb4537895b12321fac3e88a6d0f020cac0ff8aa314ce19445794afb94d6296c3ed887f90fe1efa57ac29b071d1f6e53587ad14de24644cc8a5b0f9e256c56483ef0fb6182c52785e30bae2bd43df8391076a0ec41d989f300f213c419680c10afe03cc561838f017e0a6c00e4af589ce29ac3d68a6f0fd629b43e88a5b12b6266456483ef0c1e1f3c37787b50a1a0e2c1c484f5051a0b943bf843d0dda1ac4565c71314d11f6e56587b7076a0ecc03c850d0bad1f3e53587ad14de296c4cc89190f9e1f543dd83b5076601e43db850d0fb60dfc2eb4ab3847a1a223edca6b0f5a29bc3e787db14b61f744ad899915920ba41c787810faa1eec1da8919076601e43db870b14ce0ec439d8a6d15462acc11747cf94d61eb45378a5b1332256c3e787d715d614d42ea837d0f752bc629a85d0957f0e441d88381157e27ca3e7ca6b0f5a29bc52d899912322bc457783b500f22bdc57a87cf0ba22be628687b695ef0dfc2e94af594d61eb453787e315de1fac5368af1133224641da807914b6174c1d889f307220cac0ff8a5b02ce256c48c85d10f022a8c2788a6715e7194c00e4af187662bbe5358a5b0f7e21fc2e94aed852e0e2a575c3f107de0262574c6570f012b9e329878095cb1ce43f587de95c704140818ae184860914547ca8f00112b7e40881051076021256ec1ff0cfd2b6e05d878095b31e2c1f886150fcd2b5e060832e95ab06bc2e94ad382ce174a568c0fd06a12b3e22a8564959b08f41a74acb87121df43f04ac98c22183c04c4ac790260022562c67f0cf21b3c1144aad801208445564ac386420c8c00e4ac18fd21f8a55fc689065608cc0ff81fc957b20f455dc065157320544184aa38702060c1be816502ce2a8c1c8899912b6246455c801d14d61eb43788a6f07660ec403c89f309e2174430780990656197c107844513b6145429e87530eb61c4438982f314d209341784ab9956607f4535823307220ec44f9832b041e276c1258ab794d22ad638986889567078c1c889991232265c4ac89170cae29a453587130de20ecc1d8807913e613e4343832d0cbe1d4c21784b30182111428c854d0aea22c4520881101922ac640780089547060c4cc8919058e01e4286851309f2059c1c0839112b6265c4ac8917076227cc551832b065a00741048211018210b42ba8a4101920344557c009155b01944078aab91b220ba551ca6b0f5a29bc0f186ef132e256448b865f0cc22a8c0fe865710fe174453483910762178c305871313e6293c19680c10aea29042be8753089e1154064848f0a9a002445888d9101d2a8e4cc8a6b0f5a29bc0b2895b10fe17441d8860f13e60264107824913b52a7e1e3834e90ff2a7c52087ad14de057c0b381650dde26644ad891910fe026428b860f0ba214c427984ef003a01e419082990e1a0b14384838714ce29b41e38aa2954b1e0c3f487de9547265c4ac834f06a2197c11980f308ae11540fe877b0cae16745348a4f0e2609140828753010a1534555883a90ff2a7c52087ad14de057c1ba86ef133224644cb82cb07de2a8c273850d0b9e01e415182bb0e1a1c241c38a6714da1df43f387110e7e29a434486870dda198432f875303ca0a4422b84550a3221fa551c7ad14de0fbc0af81671332256c48c85d10bc6182c5278aa3070e1dfc190831b0f7600744f987d50afa2a9423e80790a26110a551c6ef1332256c48c828d052e0a6c03c801d09f2144c3838aa314d92aa63f487e09547293c2be842d149e265c23e84430caa29a43898aac953f1eb4537815f02ce0594377899912b624644cb8a9f01321eec1f787eb14da2a8c2e885e30c161f443ea8a4f15520a3414b8385053601e43c0801d09f219542168a690e2615f4556c6ed0ea6123c24384e90a9a22ac555c8d911612aa64cc895b12320e1c3bf8321063600744f98aa500f211942218aa788fa15f2552c6ef0e1a0b0453382f10cc2197c119820f088a276c221824d08fa1a345344aa39332256c0b2809907de057c0b389190a1a173c03c84f5057610e41c3856f0aea1df418d87e701d21c4439f85a50b7629a45278a311543121c3434a9f9332256c48c89970a2e2a7c273853309e613bc53585d30f5a1ec45378a0902ce057c00e807903c60c8414c82a307660e1c3dd87bf078e1f4c3f586ef0e1a1e045368a670cae29a4389834f0d0e1bb432f8753048a0a4427e84b310ff21fc2a68821116d2a7e2e8860f153b29bc54dc7ad14d52a6630785d0952f0c6c1d28388952b12842c94a93892e2a462798442951f021440988dd10792a3641e80849517030405f4a8981ca15ca543c2250cf9) (ReplayFast.packedGroup 6 0x79421784fd096614641548281106225f4109835d10ca219c43589751022205440e8bef101e209444d800900961164062811c97fb152c3a9483184ae24c4476809b0d121a1c3a98755085e13f4259851917fa20544098831112e00240328459018e2ffe196817d0acd2ff61678931013620f444188a1010a0c0c2488bf787a204141a8468b934a2fdc3454bfb8f5a26ba5fbc7ad17ed2fe60dd83d108152fde3f589ae8d171a2c5fac6ef0f6d2fb6065832c97d7033c2b4468b8cbe26940ff844517d6262405480a50d160a0411986890d1a1c44392848717ea26ba5f3c1c30c651a2e4d281ff088a2fac4c48455131a1a2c2248bed0e221c944d78be70d1a121c5fac9910f162fce54f87e097e30e4c2044be78e4e2f9c1e38bf106c625d45f7835097cf1a1439289af0e4e1c4449888ed01362f9c3f2878b0bc62644571858297e3022404383c707e62fc45d0897c97e324c4476809b064e0dbc1a885a515c626425f6c6870d12121c25a84851322167c2d2899912ea2fbc08f8bed038625f41ab898497df24c4476809b01ea03e45704bed926223b404d8351023e04740c880c315c11a2e05580a9014a168c36a89910eee0a14243871104661a2a5f5c0ab0152029436b8777050a137c388823308fa1a2a5f4c39306552f9e38887130fc21fac4d44b09815602a43f58b0897cb26245f1c6f117b12f86417806497bf083c5814bd78bc62f5a5eec28512f12f6e1f4842697b3115432f4bd78ba22652558c81115612f562fb899497a7121c2be4bd1819e159a5e7c77913512f36067832c915723644554bcb8872142c23c4bc990061c225e3c0bb021d0ef61df83bc978b144428786789787093c3564bc18e6e093c3544bb197622efe38587b697632d043db4baf8fbe1f8c1f68abe9757129c5d84ba58f1a006c25286a70d5a1cdc1284b978e6e1dda5c9c03d008216744aa4b8f8f6e1c2c3868b8e9723193c33e47098f6e1c243838b8f80f22d1e1df87ba961f01140904b0594b2168c5254adf86c607640a348eb87760d12471c49f0d4d0c1e5d68b2f11e62d1c4878b9311ee2e944838b49121603cc00f88e511da014c587890306b203940a285b7122e017447580250042238c1318265160a2e0c167830715be2202587cb2f11e6007c47288ed17262ebc02980f311ee241c5a3890f1692242c58e88fb01ca2e3c09f81b3004a00841328301124e009c25e847d161e247c1318233069a2e4420486b107221dfc1a24b8f971e2e4c47b8baf120e2d1c4878b1d11f6009401082650602249c01384bd08fa130429e8b0f123e0bcc1318233165e23cc5c886af0eea2eac5cb4b47975e241c59788f301e6009c0118021097a11f45a38bb98b4a16625d7cba517592a262dd8a88974f1af43544ba5965e23cc5a4890b0b7603945d24b918e662e425c9cbad165e23cc1ae8b93121e2ee44838b49175e242c07285b7122e2d244858027004a2c3c48f8b83124e1afc5d388e5003e193c11283470cfa0c7c18e846900392ef61e4840897272eb459788f3177a16ac48b8bb9120e2e3c5c18b93124d2ef65d78bac9777118c33e4bb9975a2cbc4798bb90b762e6a5cbc6ef172d2ee659788f306ba0134079814501ca2e6a5dbc30f05152ed610b8bb384920a1a5d8c7350d4d2e3e5c78bad963a23ea5c7cb2f11e6009c0118baf0ad2242c2db85bb122e241c5c78b83175a24b25d7cb2f11e6009c01185691732242a5d6c7eb124d2eae012802106b20d7448188f704ca098c180823d124e1acc48f4ba984660d3a587c02700422c3a5d2c027004a2e945d3c66312352e96237857297470eac3dd4ba187621eea5cfc3610f4d2e761b087a497372d2448547578dde1d5a5ccc0e50ae12cbe07e8b2e972f199448d4b959082233c448488b91ba222a5c9c8ed003e1eec3db8b8d87860f045c64b2f81e6243c5978903004a008c19788fb171e2d0c4964b2f965e1e2c5c8c92d171f1eb44914b2f804e008c01085690242242c0e18b2f122d2e3638380789707009c0108b82908b0c6c1d2834290430214410884497171d3c3194b898a9618ca5c3c1670bb12e1621b84aa8d471a8c3c04b838a9613025c0c54b16ff178c3194b7d87621efa5bdc167071d1c0e381807896f30eec3dd4b778bd61f325bac46f0cf12d763838b5c96e71c6c3434b71890e1a325b7c71b0d112db63098b6b8e7a1f7a5b4c4a10d4d2d9e011802102412cce3f08b330fc52d96175809896c71aec3d14b6188fa1a1a5a1c3bb16852d7e2fb859696bb1c2403c4b5b8f0e2bfa5acc6010fc52d5e36987a296ab11ac2b7485791b2215a5a9c1af07f12d461c887ba969f0c6c1c4485991ba21625a6c3b107112d2e1a0867e9693009c0118568968f15a44854b458bee174a5a1c7ef0f752d063868078967f1b0c1b287a4967b1ccc3f04b3b86b61e9259cc5e30b2d2cde306859c966b1c443544b338c2a1cec04c43bd877a01e2598c35f0f512cbe2cf85970bee244a596c7ed0f712cae48d8b29804e00943314b278c161672592c4850d0d2c8e46a88729643021428b8098963f1fbc3db4b1d804a008c1974b1b89422c2a58cc46f09c92c5e35a87a2962b123c2be85270d0d2c4e25086ac962320fc451c8d511452c3e24384bc961b123c2be4b0b8b421662584c7330eed2c16013802116092c1e1dd842a960b)) (q (ReplayFast.packedGroup 6 0x2ac05284a10d8216b42714c698b5a1ea2633c0cf065d31962a5862c98c7083c1954c6182e618ba62fc2430d11317609e8131017d316e00b80190cb130c6618868c98b310fc21d84de90ff24d4478865510fd315e0e1862e98a3083c3314bcf934a1a2c62886610de22f3c4d44c5586021d52629c5fb0c9131463cd868b17ea1982627c47d09bd31361bf8168989703f42bf4c498dde30d25e7c7fb179d311e5818988988b269434586610dde1bc44d48bfb986a2fea621cc0b066131060cb8632987f1fa43dd4c3d83862e2261dcbfb134930e63458660986f1fac3dc4b278f162c9a61ac7eb0f6d30ce27a85d6986308f44bc4c278e4a1a1a60ec3b10691306607e8974981f09643aa4bbd8a961d6a417c3c707ba109c1d58980901f1c94344468b8d1625e4107897d101e20bc1dd8984905f26943458979181e20bc4078bbd07fa0dca5dec20f12fa0ccc0ff8c18901f1a2c4bc880f041e25f40ff89a5177a25d40728c30977b1a2c4bc820f12fa07fc4d28c31177a1a2c60e89789827114c32f481b80ca20d440d88bf0bc120be4078bbd0af21a2c4bc820f12fa07fc417897518260d2c60ec0c101fa306e1a9825b0239304e4078bbd0d1625e40ff820f12fa15e4417897507760ec44c28c051301304607e811c980b03f45f2482f814e0294043893501ca0d1c09f831f0225203e6078bbd0d1625e4107897d03fe269403388f1131a1bdc6028c13133220bc60d83470686115406083911312159c2e0897501d602b41dd880f130920be4d2868b12f2083c4be8c0503fe022c035806711e23064417834901d6006405a84f50bae2652417c9a50d1625e41078c1112f9204640087b6901f080c106893111da026c22785630012203c408882f00ca06f460e4c138af207fc31185c9180a304c60cc13d18312ef63458979041e25f44d28991177a309c3778c110f7d30ae40087c0977b303c3458979041e26445de897d0cb630ac03580690f761efc1b988030e1d30c66028348985f197c616c6ef0f7d30ae1dd8372985308f43464c278b5e16944c48c1f97b226325dec68b12f2083c4be81ff177a25d42d785a51312263422a8c1f184303042b44c1f814e029409f834b01e630561dd83b1130a26045f2c3c906a12ef63458979041e25f40ff89a517ca167c4cc8c1507220eec1d889851302070c5de4c15934a30141a14be5822a083c4be8203041a07fc4c68c1507220eec4c286f7184e307c61089991352169c5f24c27926a23c40608c17068e10b4612c31d063e007237bc6f71847115c32f4c218156029c60f899910022f543244c1f83863076206825f0241305603388f106860d2c18f80ea981f303c4d2865f0dde1bc460a89a8983730142b480c1068d2f3e05580a90dde1bc45e74c0f8d1625e4107897d040608340ff89a5126223b404d806711e2303c4c485b90b7e17144c6899912ea115c2278c170ace1774032882f1022203c00480ad01d6301460ccc110691305e49888ed013603140668aae982b1fec3db4c0f8d1625e422a898d0b7a25d402285b513322aac4c8820f12fa07fc4d28c05181e304e1a18c118762300a607c35b0e9e30260e18984980b0c6c601c7b113012fbe3f487b68e9f03f408f468b83fe196c05480a500d601a434589a10e9e26ac361828b0f3e301438787b6955716b42d1898908aa26323a7c68b13421d3c4d28aab16fe300c4d44b7f8de2197a555c6bf10e7197c37889a88e9f1a2c4d2865b00d601a460489a90e1e1d3a40cc4b5023920560de80cb02351d3e32e84451342095c49888ed1556266440a878d103221cc4c48bd90892152c4c6875b0ea616943a7871912ea079412380f5158f0024438881391ba204a439c0ab014a1b1425084de8e9f0aa432e893111da026c5ec84530a9626343a985a50e2e1c5438c8975135e0d3c07c83c7010a20ec408882f00ca06fc3a748199556266440c8352907b070c20648198cba268412b81ff126223b405480a5013608cc0f282850d8a26245ec84530a9626343ad87530b4a0aa41698975048e21bc408882f10ca019410980cb037e046a40acaab133219743c889a104ae07fc49888ed0152029404d8991107a08cc0f2828505021b144c485cb08a611242a583630eb61d4c4c282a905a61c5c123886f10e221cc4088815103220bc409883f00ca0024042814d8382040c0a685e907a2066a41ec99103fe19741a980fd12ea040c08280f313321e4449888ed01360d3c1e38bef06ba0d8c4be8985041208441e983cf135e1e246058c0f08061d3c3a9854b0a86262404285bb107a263440a844f158d1d3e388874f16fe1f9a607c7550eb6103438b84fd181b070455ecabd0109302e1c887be97df0f1c4cc80a9014e0294145813f0d8a03044c485c70a9603943ad897d065a0e441ff842113092aae32e89a104ae2fbc362898917b2114c4c685b70b3e25d44c880fd06a603f449888ed013607942c084b3096a1d6c3a9811d023e0aa41698173048e0194555886e97df11140ff80ab01520294142823317dd302634589a10d7e30125f7cbef08aa26242e085a709be25d44c8847d180f03f42c04c05934a300e5848bfa98030abc154840c97df26342db859f12ea20c64c8881d81fa0d4a345c9a50d1626a4378871304ae07fc49888ed0152029404d865f0d121a1c3a987550466) (q (ReplayFast.packedGroup 6 0x34c40e981cd00f20264236855309be11f429c87e11496179c2be4d31884a35741c88ac981820cb23e5c4231aa20a2a352cd611a761a944dd80fd1a6a0c445248d7f06160bcc3aa8ac9149615fc3e58350912f237444b46a59aae290c6b0804d1abe0bcc1888a491afe360469b875b0a7a19840ff82870d4a324c26f4d29809a34a46984d37948a34dc3898a469b0334ec2bc8d611aae35ec6af8311149235fc18582f30d8a1e3c3aa8ac992a226343888ac90fc935ee36c85c50f55355e5218d611af60bcc1888a491aae292c6b287551aff1bbc3dec3ab0f7935ee69d8d7b137603f46b08d35884610a41c883a5036627b419583530e9e07fc69a4d7d8db21e926bdca431ac2357c17983111492355c6a24d7986461e026abc7e10e22355a693cd61009a34ec4a8898d121a03cc6938a4b1ace34a62e081d9029234a42124d5f809a358469d83fd06ea262c4a7842307220e944f6832b03fe0a2c14086c50dae08cc5228a4906a62dbc1a781051abd322664487549aef02d40c080ee9ae707bc1174d5d809a04fa561c2330f8635cc368837512a2262c4a7890d050e08646ae8a450d5a126c5618d709abb35743ac86870a7a11f42714d5d9aba1a140cc85829aeb07dc0fa83869ae71dfc3298d71853a0e1a6b7c47d0d4d35b602685c5028d2b265648a3e9a9f353c1454d6b81fa26ea6b4c81d13751d3e021804d0e9e26ea694c0b31a51359e6918a409a5b0d4c0798d2c9acb1c545234d2d9a5a16726b1c23306a535863f78d449abf1a246aec71d0e3e2e560428b9507c5356e69983889ab330b43aa4d2d92a2263469680990c1a28fa6abc7551aab1bc45234d5386360e1a6a8c3911a9f07fc1954c698f0e31a26a6c7870f51352e23186789a9308944224d3b9a7635126a3c8031491351669f8a4a99830c8c6604d43888a198a6a0c71b1a6d34fe3d68a469a7b12642c94d3b947a1e2c3f787058e0a1f8a69bc6610eaa1a240ff8d369a73182c3f34d3785e634d611982809a571e1c6954d33833a05fc0ee4d31809a07642e081469a5f1b3c3d24d2d8c1228fa695c6d918d134a61d283a901dd349e3f087e30a7606b404c4d258e221a22405c80b0aae1dda691c5e70afd348623686789a3f021467888228e0b182c51f47038e0a1c0a68ec4911a37220444fc8d9113d346612c86609a2f01d4039870e9a2b1eec57fc5d30ba20b1c0c18af900f10fde0d581af15fd0fd61fb809307e9344e24385829a1b0ba414e4d078bca18cc67fc5190af9320603a807707892e4e1a38343031203aa57ecafd16af00bc33e4b338a221562332cb9312ae19923aec3c9069d19963c38d070cca1fc459987871a0e1fc45ab86650eba1cec1708ca10c0233fc36a8b931a1a297c5c989d9047a1fc43c38c80996f086433d475d8f0e341c332875d01312bae3d88a008ebb1fc43c386150fbe1c440d58aff0cca341c5758b931a1a2d5c65b859d08fa12ac21f87810eba30dc19987a50daa297c34789d88ebb1c4437787010eba1e941af8d1313b21a3c5228bd91469344e538868f13b92e4e3c38d070cca1fc42bc860b0fc61f7c5c9873b013234460d385d29a1f1c043db4d0d8f0e341c33287f10e6632645b186bb0fc218542c286af16cb00fc5b24d0b8e7634261f787e09a0f184c5724d05861a1cec3bb4d03805600bc2b94b578f0e16b45ab4d0192ae026267fc7710eee1c1c2ac4cfd8b4615c2332c7f10f0e02a40558ca5186a26743778cfd0cca1f843bb86d512f233fc63a897c99ff02240438b0707e5199637787f10f0e199267ec7f10f7630d43778ca5133a1e1c1d8897d19fa19963ae87a315561a2c3324cfd994a267405580a90fe21ddc36a8c7512f133ee3d88a5499f31ec45014cb7996e167267bc01b196933d60c185d699e729843d88a0699e3236441d4cef887213d2676c02b03122d72675c7b114152e3648e8b8d13e933a6015802f0ae9339e1058ce5873a0caa671c6fd0cc133862f38c6e99bf1c6c6374cdd8f061fc43d14cdb8dde3366180875a992b02ac052847d090e3252347c23d0d1d335e1f987e6984b23c449a8c24995b16e46564cd58f5a2692669c7f50f4d32ee2d08cba99a31c945594ccf8f5e260264bc3dd192e0f244d787ef130933360438067199702f40b44cc98f1a0064252810f0b39331e3888752998b23c449a8c250f01330e1b18420998302e41c44cbf8fc60f1c1a84cbd8e26269265dc78d152932e6107832e99331fac3998c98996f12ac00c801b087e32d6192878096c71e145b1482f8152029c4174cb386021bc45de4cb1828225d2657c24b0d5131c61ab8c70995b1b3458cc0ab014a2c62655c7fd0c9532a62a584b8994f1e2c2c94ca58e0202ac05487fb0d8e1de2651c64f044a1ae433e4ca18f161f7a583c0a9014e0d6c5834c919922269264fc6b90cf132761a88ae3069d20fe41f808499370304079813e99331e243ef4c978152029c1e383c90852261264ac4dd1311324e222865e99231a2c647c6f10cc132360798350991707fc3304c1998320d42644c6ef0cf5321e2f18c4a990b08f41a94c838e261a1a63fc3c718fe1d52640c34f0d120f1c63fc7110fc131f606f834898f70dcc1a34c7986da03941b94c7798b61e0263ac20f0cc131ce22284dc98e308941454c6f87a61f32636c6ef0cbd2c46588808498d7) (ReplayFast.packedGroup 6 0x24d400e48c592660072047c08f00390236046801c8083010400e403f807e007201dc03b003900c6018801c9127239400e40918122007201ec03d0039019644980648013224c004488991262222436c89310d920b6449882c909f224c4274085918a0212453c8c5114d20ae462882a906b233c41a481f919e207a452c8cf114920a64678828902f235440b486991aa21a2429c8d510a5212e46a884a904f235441347b391ba1eca45dc8dd117522b646e88ac90f3237443c486791ba219a424c8dd1091210e46c884290ef236443b486f91b221ba3d9c8db0f65210e46b87b2908323843d9483991be1eca042c843010920d6420808480cb20e403248339066019240fc83500c9002640f8008902f205c0044ba5802a2e92571c03515c52b8601b8ae098ef02f463b4cc9802a33225d7c041175d2e363808b8c9acf1c4c5504d6186d235ea59ec7891679357e1b48d6c969b0c6c5a64bc18cae2f025e1c65717852bee0208afa820f00d4083430581420c120e2c09f0389071e04f81c681ab008c06a430381420c0a109c025042508560128214848f00dc12344918072124224ac0390929124e01c849288b7009c22d4459804e116222ec02708b91536051854c95e7195c579404980420122023c021008d154605185508a9f028c2a7404b8042012a069c02301a531a63668c689ab70adc6b943f78f0e0fda6abc7ff0f7934ee0548d3a9a930d5c6a44b078ffe2c1a599c0ab16652e160208b84978f00f45e34b1b8f1a2c6a2afc0ab0abd12be02084ae8953010425444ad808212b2255c041095511de017847680a700ec0294559815615622aec0ab0ab9156e055855a81d300ac07440ed805603b2075c02b01d503be01580ee862b02a418a431381520c4a18cc0a90631076e05381da83c3029c0f0404f8076013a028c03b00a1077605381dc957f010455f410f807a043a088c03d0221094e01f825284a300fc1284113807a044a239c02f08e503c601580f0862f02a418b4231805a08c20efc0a703bd095601f825488f300bc23c4475805e11d223dc02f08f508be016822e845700b4115422d805a08b2114c02d045134ce0538d329aa300ac6bb4cef8a1633ba5e5c02f1795353e36787a89a8f085c110829c9a770ad418b4d378386102269ac04d028d20264048ba2881f103c3dd41c983920fa46a24d2d893a164a694c4370d59349e026814897571e345d54b698f1a2da268ec78d0f0133c61918388967f1e1459f4c898f121f82643c7830fc12ec60d48388839307245d14b9599e202125acc2bb05392c863c58b58839307246a34ac38d0a0d3a41dc4bf098210bc22e483785b60b641a741c9839228ac3f78a4b07562014520854b1aca202e61687528e9f30b43ad470980ca231441b470585e60a2a214c1a308511a963ff8ba284eb0d3408d426f8f0e16c43d341d7846603cc1a941c98d4a0d8c4dd835713da358412b83fd09621c1452581d701fa0d444a7890b13160f7c1f0857f0bce17bc04288411076233c46c88631046012c08e811f019607220ebc6a506c635841d58a3d03ae291436284a10f1a09bc13a85a7158509be185830f04de1ab43bf86571ae109d63c6898d084e3474699877f07161a9c35682e9046634b20ebca3d0d4a0d8c6b087090efa075c52483110dae263448683ab1a3a155c590877883af1df4405825707fa12c4352836313760d5c4f68d610e0a292c4c683ab0e9e290c3688275084e075c68e42758ef60bcc13a8c8883af263448681d717611d3e5b98b6f1afe091432f842f190d1c266b0874f14922634486870896430eac5ae81d7084d1d3e51e880b04ae12c4352836306ae27b46b0874f0b4e2c84343474f87fa26ec3828a4b14822634486874f171e290a3a7c98b129e1d3a590c47d158728fc2fb85929017095c1fe84b10d4a0d8c4dd835713da35843828a4b131a1c445618a4509421b143c686af0d4e3594137877f1492202c1d58d1c95871c94523470586ea262c485894f0f862b0c38280fd06a60d4416b8b210f12291462f8687091e123469381911729349e08f811b0096030c41288139026002268ecd5b084d321e1fe898b121635fc330865f04221d543a9830309fa221c22c889b918a226a590cc870fc51c1651e878b0e092b0e38887e10fca1e2c3c485e3147a291407e83530d0a160a3a7cd550e9d2ae618180651572220a44cc8d511311d3e5b782450e9e2dca3e5c2d1059e0d3a3a7c6610cbe1d543a98211085e0c0c2a18d1c8d4b263448686a50da235244f68d27061e2b0c3bd874f07220ea4195807903fe11b433e474f9a761f2c4dd80fd0d4a35843688d27061e2b0c1a982330efa0c2c212838703661d3c143821905392b0e6b08d3b15861d3c0d983ab08492b0e25882571316253c48587cb137634ec3528d611a9227b407e86d106a608cc14381ff06560e4421281b3023e012c41188d910760d4416b8d2706222924187830b05e60ff44a8898d1586292c6b383e103a22c82561cd2f0af21f8c56186390b91349e3528d4913da34ec3688d61084610a41c881b30e9e353a3e5c6a51a9227b43688d61131a24340268d270ef61df43e5830b061e34a403c846d0cfa07fc10c829d065634c61c883869a530ea40e984249a4f24346b08d29148201343528d4913da1b4469d8951131a1f2c185830f1a4e)))) (q (q (ReplayFast.packedGroup 6 0x205a76dc2c707893b66262843708e92c5e3c28b169daf083c6474ed591621532749c0a31d252d063858b409c433884107899a9da7114425c4ed1805600bc2bb890c9d9f029c055864c9d9b00e401a85809d9717dc3234ec98a9a019445b4ec788ae1bec6fb4e698c9e39a254ac5a71529117622e889910653b1617e875a9d87070c2054ec18dfa1d5275fc2370d113af62b78ebb8872142c23a4eb98ba63ade7358574879b0f3469b4eb58df61bf4759c82710653ac62a485050ea53abe23f857c9d5b07040bd862e9d5711bc7504ea9865a11c47514ea787223a961968ea3818215d2750c5a10add3a7e2d285709d3b39bc0e34e9b8b8a257a74cc0790a16175a74bc54b13a53a5633d867f0d9a11ca749c0a10eb13a460518da89d1f34040e286329a9b16c46a649678f0a17144b34e8d8a961d624b5c78512d53a2e1c98dd29d1314ac2ae4d5987223562743cd910bad3a162dc8e4e9d0714c427a4e719ce21742740c5dd1cff03442b34e7d831e0d4273dc6b30c9e1c0433d4e798a9631940bb86329cef151c37987529ceb0e446164e739cd6175a738c1a90bad07160e28e6f906a218a736c63309fe18ba735c181016a03a26f9c045097e37cc2604033807200cc6e3894a9cd31adc5b44e679bea2a32732c201065d2fb61cd8bec9cc716ec7274e6188a2130272fc97d0022005400988e09cbb14fc24184be9cb706642f28a8c9cb3207c45f4e57802623626e5cdcb01a93956057857e9ca7008c0108b2f0239394626089869c9f11bc2b74e4d84022aba725c4690add39260e28d069c8f14942be4e37972a38dc5464e458f5e27f268ac7b70f76345457f4e438f0a1ac2720c9fb0e3627da71fc9f90e2a27ea71ecb95151a37d42b3856508ae113c5f080c7102538ee35e8b689c732e545468df50ace03340628e3797c2112c4094e35832e0d42719ca6d0e2a29aa718cdf517a12ce60798b389c5f1ebc716c7b1150538ae5fa8c749c5301241314e27872634da706c5c51c1938962d784a10b31388e22a85689c43027405082649c3f0b4c16c82609c3b2e545468be11bea115c2b54e1b972a20fc5468be11bea112c40b8e198192159a225c44b0ac936f61a888371b7a041a70bc0c90ad1385622a86669c27247438089250e2a24a2708ca750e2a29ca707ca250e2a289a706c6cd0f4509be48888f506ce09ba705c5ad09c938261c98e0783761022702c39b1c0703441964e01802a004401f4dff91a21d2c3974dfd808a13026fdc6fb0a921d4a6fbc20f0ccd34561df83bd15f2144c2eb8df70ae92bfe3dd8aff0f6d33d63dd87b7058e33a468a8cf50e1601e40c181890bae15d46fcc53319dd33d63dd87b7058e33a468a8cf5031201e457c85d71bef02d46c84cf5858e33a42b885750b72144c23a8079087233d26fac5dd0bb62aea6f2c5db1bc9233637f8065119937ce21784949be3152c38a87529bdf168c3c387a29bdb267c4b08abc9bd708ec11b8a8e9bd30e4c1964de7972a22526f2c5450c59378e0ff867a9bc307fc3404ddf8cfa19e416282289bbb0e64105832a9bb7227c44a4dd986021d626ebca7f0a9628da6eac569065e11140ff8b909ba70c042034dd18dea2aea6e7c2f70eb1373635d87a49b8b1e146e24dcb909620ca6e4c50717c1371e2a584be9b8b1b043d14d018146027c3194995932a34026e1c45b001222726e0c7830fc536fe3d78a649b7b214c41f4dbb95f2110c28987b69b73071440f88629b6f176c6dac4570ac936ce6d78a649b630e4c6314daf8f5e281a6d6ca6514b6179c5264dab8a5a14dc2714da98a92150c55e4da78afe03f44e34da581ce0ee41a2458381fa160a6d1c1a902d536860d181dc8e071c0c03c84710cfd367e17482ed03f9367612786b09b3714dc29984429b33023404886189b2f010401e85989b2b14b42af4d938a6e12ba6c8c1a902d1363e32f8a769b1b022c043861e9b17197c46d4b57805a2d5a6c4c045097d361e4f28c2914f93616049861e8c370c743c046178c36025430b4d838122023430f4d81835a044a6bfc6550d4d2b2e5658a6a9af70c743c081f3068535de1a2834b063a08aa029c0a500a535ce0b485d69ae3002c00683249adb03f44df4af3802e0c7c5794d5b80ea05a269dc02d00560d2a5d2c041007e1ac24adc1ef12b52bce06f8971868e0d14161822a92db11d42b7496b8b72259e36087a892c70f24203495f8d9a1ea24adc2b70451255e1e48acc92ab083433049498caa2e9200ec929003925164888948928324344a2493d920a250249cc919127924d64958938926724bc49a4915924a24ca472c90911c9238647e88e091bf23d446f48dd9242237246dc91d11b5236647c88d891af240446b48d5922a23524a8c78515e502664788098919f23c446748c591de231201dc029007500c647380309127007c449494d805a356a474c2dd1a75014e0148052809f00a4027405180520142024c09d0091011e04e804680970274025404980660122023c033008d012e019804a813323a404c4015802a0262009c013013100460088098803b25ac00e494992aa00724a2c951003925064a4801c927b256c00e493992da007249ac971003924ce4b3801c91cb253400e48e19282007246fc939003923764b1801c91b7257c00e48d9927a007246bc945003923564ab801c919f) (q (ReplayFast.packedGroup 6 0xc4c4708905175624bc3be806d005600a42088639128a16ac580813f197f3ca479381de96031df42c4810d16021f7a31cc411120a1df4036802b005218e409f80f30afe178c65f46398efa06cc20483c70fc618e47944411920a002c036802b005205240a2819f03be044c59083c708212eae5e688f5005600a41e9835108122d5e07981b3027d10460158029029206cc204431386263d3c4974313862634ec1c8877d00da00ac014841116ae184c30086151232026439d87e107d624147948d3711ea04fc2c48e9496af1044007800d00161df4014802d0fc61f7c38887330e761ce446e8255013206ac2cb859d08fa12ac26682870d1e2362208c00f001a002c3be807108221f8c3ef873b0e72026427a81a70bb22352208c911062634ec3be806d005600a40058d8106b62b4447a8145027e18e479484110fc22c0639d873901310d6e007800d00163d72189c31b1202003c006800b0efa0f1c1ee892f0fc21f8c39d87391eba0262137c26f11fa0c4c69d831b16023d34497431384de23f418d89011e5a003c006800b06c20d7c1ad88df11b224141e48e890b5224645ab8f2d1d1216b43bf87a1001e0034005826f11fa0d7c46c85a90f3e0c6c480835b120a0f243be806f00e22b344908bab0ab23d943bb86a905be0c4a7b2c7331ec93d9e35386ad0e6e0942744ce890f3a09bc47e8ec386661eea744c77d0f461ff43be87a304de23f418d890106b624141e4800f001a002c1af88d906c2237c3fd8919001e00340058b57803a2ce61808ec284df3cb413787fb0ffe1ff459c88f50b623a543ce8e8916ae242274ac06d005600a40a48145021a077a5abcf2d1e662434005800d001e12c459c88f50b621df43bf8b570f5224741b48f6711b12ce6005800d001e09bc3fe89191e5a3ccc48680cf0fd224bc3fd801d0efe01c40168f7b1212152c59c891d1d2a1bbc709875296733cb4799890d00160034007826f0ff61ffc0678b390f3e1e6c7bc8f7d80de00a4016828705160b7c18b4b399e5a3ccc486800b001a003c13787fd1232033c3ff890503861fec00e8f7b1212152c59c4c2f865a0e446174b398efa046c59c86329ef7003c006800b0b5a3a2436686d9123a3de665c88d884df3cb43be826f0f46003c005800d0b62237c7bbcf33121a033c7894f758dde362a137c00f001a002c137891d0d9e2364363801d0d6a23744928f738e262aca7b8c391065909be13789091e5a3ccc4868bf588aa2fd432f4f6f86d21e9a137c00b001a003c36686d90d821b4c48e88d911ba0074107826e9edb0c04130426f9e5a3ccc4868579065e033c13789051ed70c0411e82609ed31f8430a861307d602627b3cbdf12113d8e2438c289ec30c044b14f3b8fc624ba796cf3b12221df4007800d00161ff47b187a70b86237c3dd8f6111fa0c6c4808f2d1ecb1ebc4974f61801e0034005832718960c942f18f609ec7003c006800b11aa3d8c79d87fd0f76002c0068333064a0dfc00780710bae17e427a4f638016003479d87fd0f760ccc192800f1ec32bdc46a4e89805e00a403884e11d1213927afc31b11f93d7630888d49eb708f446c4f59801e00340058f578c1e23527aac0d11ea7115c2278aae9ea319fc48e4f3b9e761ffc79fcf350f753cee79d892f001e00340058f4f1e7e23827a7c31b1e9b1ebc4804f3f9e7624bc48889190bce312c47a806d005600a4007800d001623547a48f4d027e05043cf87bb07223cfa7a6cd8102263d2e0d285d29e93077c0ce8f290ba53d1e0d9862e9e8b2f4c46e4f438a66175a79dc7e90f760e44488877d00da003c006800b1e6a3cec580831b06f623843f18d811e523cfc7a0cc4b11bd3cfe3bf802b0052003c006800b028204fc3d0836916ae236479ecc6312392c0679a877d00da003c006800b1ae20ccc5808f2d11bd3cee3f487bb1e6a1df4007800d0016178c55287e311aa0dec1778f398ba6069c1f94f3791fa0c6c46b4f35801a002c1dd83ab06493cce2d18d029e63182c46a4f2d9ae234ec1dd890512020f241c8877d0fd21e9c7968f2f9a6e2462796c5a91e572b444884f2783421f8a580c7e90f4e00ac014800b16023c9c2d88d81027e3ca60d181de9e4f2a943f182ef07e606ac0d0813e9e4b167c2b84f2384221982790c0e506893c7e1c883488f2f12342478a8e87830f041e1807885ab1e544d7892f05aa111478f89cb06d21e5c53b8a830f6e2d043dd87b1076a285278fc2d50f2a111478f8beb14953c7e4d7892f14ca3c7667a87bb1e371edc1d983b50a2601e278cc15f0bad3c3e21b84ae8f2f31444f242d58f2e1e543bd82d513ca3c3c78bc7990f753c563dc879987220caa16ac7950f320da416a4f0f83fe083c78742d593960b54789cb5106593c4615d838c9e1f19f453b4f0d94520f2450a4f0b87120ae41c742d58182033c2b98a4a83d30b540f482909e132d3c1c682e716b13c1e112867a9e0b3b8c32f4f0386a23bcc1e88b949e03068c0ed4eff9332004c0088938955b08245564efd80722aec77a4efb86b2211277cc1a5021d3bde32a865712293bd6291819915193bce1a882d706a53bc623f85809ddf030c1964eed8da201342704eeb8ce619d428a4ee988d63a82773c013002a00f2772c5990a6e2e12771c4450add3946051809d1ca13b862fb8afe9dbf20043dd4edd8192) (ReplayFast.packedGroup 6 0x3d967ad840902ee05cc2b34f5b82fa05e42b34f498efa3dea79bc0f30efa003c006800b020a03e47bf480b9d2a0ff4007800d00162c041a880f3069e2eac189801d0efa239c00f880b0a96239479f8f371d22041407c894511ea16bc2cb4f379602003c006800b038210241cb839f1e6d3cfe119806f005200b41658239048a0c5c47c89210d8a0a12405cb01001e00340058313003a202c3ad8e759cea101a405c06d1e7e188c1fe800b001e003446a8f4904de33a448688ef003e3a546fa885116020d3c119835101e605c4189801d11ce00ac014802d05e61f2c18088f9050a202c31981bb03862a3447a8107028215e42be85c7091e1b14490480b9e7e003c006800b19d22434477801f1d2a37d458083510626007447381970c4e2a3420485270722202a79fc00f001a002c674890d1d2a2c041a880f3069e05c4189801d0efe23bc473802f005600a400f802d0c6a18b40d981930386070447a813f1eb61f2c180840511f20d74470832b03ca38dc29385e50ea6041c3778f3f10a13d6e007800d00160c4c00e877f11de239c017801f005a1d643ad88370a4e1bbc5468f3f8cfe2aec37d891c9d2b2c04007800d00160c4c00e82ff1f16101a580ce95001e0034005802f00563d3c580892f17561df41e387e30fde24141e788ef11ce0f44007800d00160c4c00e87ed1232150c54683c911ae0c6c47087e70e221dfc017801f005a3cfc3aa86ef0cfe247437e8da91cff37d473f4f3f801e00340058313003a23bc473801f05fe0ffc7018da89d2b2c044978bab0efa0f1c3f187ed12321fbc48287e70e22003c006800b062600743ac8e1308063e043194e138eb2100c31a4d718f7e1bbc007800d00160c4c00e877f005e00b448e8e130cfa1d4c492854b11ca3d6c35b880f11b92eae007800d001635c4007800d00160c4c00e877f005e00b45d586ef0cfe2474378891497573d9479f83c70fba2eac4828e9516a2101a74ac7dd17562414007800d00160f1c1a7823306260074037806d005200b4179830111f20a0474a87ba97573a2479a8bab1a753cfe7b2800f001a002c2f18313003a1df43f087110eaa1d4c1798f4d12323e347c48f3f12793e26007800d00161f2c189801d05fe3e227c6c00f001a002c7c681b3038224f479a84269f1b003c006800b1f193d96007800d0016178c3f787ed120a24647b281c11f1b18bc2ee84109ecb003c006800b062600743f789051f0e1fb448c806d1e523d9417f8bbd0eb6150c7c5840d0c562354007800b001a239403185e302e223bc473802b0052007c308860b1222044c625857f0afa23d40828141151a20fc2dd8849112e24342b3856501a610bc1958817040e116a7c5c00f001a002c1ca839d1e6d3d96007800d00163d9446a4f89801e00340058313003a23bc473801f0a8615247488be11e06041479889449f0f0be441b87549ecb1fb448c800f001a002c2f18313003a23bc473801f0c22183c305809912220b2c2bf857d020a36a43a9862d0a4a2a346748df512193d7e39f80989e7720143dd48578a9618d23e3c5a51a0505c6007800d001605c4081894501e61df40388b01125e2354305859d1d0617420b8c7c712323e14007800d00160d441e387c7123233a44868f3b125e0f741f088d70636238406480b10ad20cbc1968171055e3864477801f0a062f8442b81529e771df43f18b210bc63d923e3c00f001a002c3be8f5f06a20d4c1e387c71f1223947c389411a061684488857f0bc6179c79d4f879ebe0d443dd87b71e6a3e1a7c4cce9121a11542b480c911fa1edc5bc8f878dde3e1c48247c7801e00340058313003a1dfc017802d123a19f47ad89090a961dfc017802d123a19fc37783c7001e00340058313003a1df43a987110fc21f1c4974f5b801e003400586b70da23d6c46e4f87801e003400583c7062600743be83d3079224bc46b87e106361c44470875501920ffc1964f8596021fb44974f5f99d22434007800d00160d44580892f1f0a15fc4a288d50c161fbc2e9890502960f2405888d701923d7a7c2c00f001a002c1a88ce9121a2c044978f811c3223f418d890107923e0e3f7893c9f031df41e385e30fce1c44007800d00160c4c00e862511aa1d4c3f786ef120a1efc1e48af711ad3dfe4a288f51ef716ac2cb4f799576065c5464f658afe24427aec8fd11ea3c9e1ac8d3a9d871c3c3df4313801e003400583131ae310a44974ce584223392189c7eb06263c9c3be8b01125e1f843ef81af1eba184c04c8d0b1d8635c27aecf270efa2c0449787e1078e0d3c11983510fbe178c007800d00161dfc47788e7003e244408181050afa11f435888dd048a090c3cb4f4f8aea25027a6c00f001a002c2fd88d49e5b0f4c1a74f279e4e3cae580892e9e4f1c44007800d00161df447788e7003e1ccc39d873911ba02640c686890d0e11f41ad87e3078e06ac2ce8c5f048a0d4448881030f2d3a56199837b07892eae3be800f001a002c3ef87e1035e0f1c74483eb06b2026446f86131e551d8e2b1832e88531eb448a4313801a003c0058313082333a44a0431386261df42088b01125e2eac74487e10fc61cec39c876308520262744c3e91ae12eae2088b01125e3cd461b4b018f5a2492208cb51082118e6250892088230034005800f062623842088bcd11bd1046006800b001e))) (q (ReplayFast.packedGroup 6 0x2414014802d03862c3c1a7840b04660bcc14088d904ba371c0904b0f801600340078411062624141e788ef11ce0f445878c57038618d428d883511860f4c7a085f4961f002c006800f062624141e9892f07a20f3c47788e7003e01c4674890d1e822f342ed85dd128a0e7446a8abb0c162a342e8851709e90dde005800f001a3d244a28f370b5a24247a8837712323ccc48680cf062624140e18d3707221eec007800d00161fec3cd879f1efa2c3c46c4f37862624141bb89190016003c0068f49128a3d447ab8d37073e0e743fd801d0f0e070c79b80f301f223bc473800f001a007c00588d50b32165c29b85e30c1a02641658da90c653d5e005800f001a3d247bb89449ea31e1c189890502e201b4007800d00160f1c1e483d311ae24bc3f487e10fc6182c30986151b47368c04c82e9071d3cde1bb89190016003c0068f49128a3ccc79b890c9e9f070c08d4f4986ee2464007800d001610447a0c0fd1e6f0c4c4828f358386033c08d4f27873a3bf21bbc377019e0cb4768c3910ffa1eea74ac0cf19713a2612886b086270c4c7954e0984162aea6e3c0cf082136f61f080f906a1364e22984ff097134ee017802d0d961a02405c3a10863207c446441795c615fa1bbc00f001a002c4a085b51da10d6e21884e886270034005800f0626105c1bb89110bc60d6c7a043778fde1e2c7b4435b801a002c007880b11c21fbc20b85e306261f0c6de83c70fc21e243c588dd1b2624446c08f5906b6026416583fd11de239c0178029001e003400f8071001615fc2be8bd3020a040c1a6848f11ca1e5c41a80851a76317c44888d107c61ec41bb873103d61d2c10082090aba23e448e86d109bd36f6006800b001e1fbc6de87e107d60fb47ab80989b7b178c47788e7001e003400f800b0f121e2c46e8911069e0d441228243020a040c3cb857c882f0c4c0158029001e0034005802d0fde1f941e383eb07da1f7c65087891222044c46e8255069e0d4411e80fd11f223d41b18281082e04fa620c1050afd2ebe30885d09757003c03884f4924b059446a4313924a0ba4189492580de003414e8313924a05c41898b2d87d22c061d58386901705c4015802d0c730eec1a443cb874a0e1a1bdc5d111a90c4e3d8890084df0f2c7044171801e0034005837b127a3cd479d800f001a002c580835111e21df45d5837b127a03cc59689450b3a09bc4978171031e11f4405834f0626007448c8b771d2a045408c86390e3624842508dc7121109be3f78bae82e32eac007800d00162c041a880f30efa2cb44a285970626007413788f51e9216bc48c890916ee152c620817096ef1c845bb426f801e0034005837b127a3cd408a8f3b1756003c006800b04de2c041a880f30efa2cb44a285970b3a0c4c00e86390e3624842508ce90b9918e6007800d001609bc580835101e62eac3be8b2d128a167423e859719d21a1c31c85cc82e32eac007800d00162c041a880f30efa2cb44a2859702e20c4c00e88ef11ce23d40838dbd1e9216bc42a8919121220d42a587cb0eb12cb6405800d001e002c1bd893d1e6a2c041a880f3069e2eac189801d020a03f447a8f271d1224bc6b88b2d1d2b23d4006800f001624f447788e7005600a40d981c5027e08e41b188f89ae31c842f787cc965b2eac006800f00160dec49e8f3516020d4407e88f51e4e3a2449788e1020a202c47788e7003e2cb467487bf0f76243437788051232341c6b885e70cbe19843e68563042220dc70e4b2d97560034007800b06f624f479a8b0106a203f447a8f271d1224bc0798ce9121a159459688e51a7624642f3862e9d131df43f78e890fc534ee015802903b217040a04b2d801e00340058b0106a20414405834f02e20c4c00e877f11de239c017801f005a114422a8447123a19f44928d6712421ae446c8239046a2ac440b8be1107e0bf42a087170eb1202e405817d02f233a42b3890c90170034007800b06f624f479a8b0106a203cc1a78bab0efa202c674890d165a0cb447e8d3b06ae0d6446c88df047a248407e89450b3a0484250804512112cb606880cd1eb9202e007800d001600bc015817702e6159c7a7437b960233a4486880b1eca0dea0bac40b02ea101a405c00f001a002c189801d1efe2c04674890d069e08cc014802d10161d4c3ad82f3060223e41428b2d123a1ae446e871312492cb6611880b801e00340058313003a1dfc017802d0dde1bec7a8437b801e00340058313003a3dfc7c08bab16020d4440589191e6e3a541a782330efa23bc4738029003e00b440f8be110aa22fc5ca8b2d05e60c0447c82811f161d4c3778f8d125e1fb43f187b906f60ccc1924f8d975624647c5800f001a002c58083511e6e33a448681710f9a1ebc2f788d7020e177c18d8bd111c13e2e007800d00160c4c00e877d0e221c844978f898fda1f7a596cf7f10162464580800f001a002c189801d0eb21d6c20387210dde0e44596892e9f030be441b87589eff003c006800b16020c4c00e8f7f1ceb0be473a8f869eff2eac007800d00162c041a8880b12323cdc674890d1d2a03cc189801d0efa23bc473801f1efe25142cb8f490b4e237c48485470a822a3455d81bd019a1024090817d096e15aa7bfcbab16020d4440589191e6e33a44868e9511de239c00f8f651ef62f845ca851b19fd3dee27e84ff0ac9) (q (ReplayFast.packedGroup 6 0x7c1a9857f0b02396c2f28859107e054c45188a5124a15942178ae109252496477801f0c4e37d41ce890198020caa23fc8ef003e0cb423f8566914b0324058485780be0e7c196840d02f6215c18244bb8366077c0d0819d097520a61cf81c1081118f62258911025624641bb88f50626241447788e7001e003400583c9072618f44a088a50b76242420481c103760cac196834f06a2101c05782590f960354423884d172a20a40238e5c8c7b18f4452c313064e01bc0368375078a24141c983c9089624441bb88f5005600a420481b31eae050242ec23d12422e4479e463d8c7a0c4c193806f00da0dd41e28c3e8c7b0c4c48283930656112c48883c9069e07941198bf71c0604ac48c856111de239c014800f001a007c005802d0b8e101c17982a90f96096470d88f90bca0a142be86c5091e2372225c313120a112c48083c907262eac0d9863c8897003c006800b08962494225800f001a002c42e81af0ba6235242ec44b012605c4037800d10ab0a741c744bb862624140b8800f001a002c2048bab07223d42225c44b1e5511fe1ce8df48897003c006800b1e621e2c189812b00da077c42e839108fe112c61f892a88970c4c482839f073a0ddc47a87c7121a04ac48c8327005600a4016879108960bcc2028351069e03cc1198141027e16bc1b684bb050921467598046897703cc3e5878b02e223bc473800f001a007c00587810b3a1a4c23e84ab11ba145c57282430d0e386c00e81971715112e3c88579025624641bb88f50626241419388ef005600a400f8351069e102c07981bb028204fc2d7836d1212095c2258003019238642b4832f0bb6115441988690429112e47788e7003e041c42888551bea2aec41488a50a8a3794228844b008e204c25d82430a46125242ec78b062604ac03681df12320ddc47a890511ce003c006801f001618f41e383cf07a21f8c3f387eb0e22166c00e88dd06560cb462f885d1a062434701892f0eaa1d641588e90925f23bc473801f08060bfc6d48e1b0c662186291868690bb23bc473801f0b5e1694484890d0a96380c70987590ac60bfc25c84851c3518f62bc812b12320ddc47a8313120a23bc0158029003e0d4407981410b4a2434195832d0812101c31e82a9015e06ec6fa8851020d18f609589190626241420481bb080e15e41bb88f5064e00ac01480f3028204fc2d885af0b4a0db4484890d04ae3864083885106560d3c43382a903ca2b3c10a459b8e7a3d7a23fc313120a05c4037800f001a002c1e383c911ae0e1c68687e6825704ac79541cf85de0fe2095c37711ea002c007800d08fe25142d5878b0c021fb43ef87e310c20bbc31e81cf02560434587864a839f16ac478802b005205042cd81cf157d18f61bb88f50016003c006847f128a16ac0158029191a051223fc37711ea11fc007800d001615e42e18f3706d2236431e885d125d2186189890502e201b4007800d00160f1c1e487e30fc2235c30286070bf6368a42ec7f30f063d343f183c70b861fcc3c180710fbe1f8c1778acd12422d8c39e8dc50132156c0e78caa8c7b11fc3fe8313120a0f4c007800d00160ddc47a85790b863cdc1b488d91da20d3c11e892116c6374c00e447f9e822434311837711ea0c4c482863d0b82242442e892f1c062fdc72683cf0f96102c0e3885f10c2209c23f4e4d862624147a0890d06ee23d431e85c11c06242419388ef11ce00ac0148e61104a2a34241857d0b02146c0798103097212fc2288447008e095c1b6813f0c823c5c47788e7003e082c7264e61862624147a0890d06ee23d431e85c110ba24bc701890911de239c00f847f1046209c5ca84830afa160428d810309721144223883310260e74102832a9c070e7c701447f88fe38261c88f5888ff0cb419580c911de239c00f847f1026080410280471cc111fe477801f088e11fc2b284b9097a13fc70480469b8f239c00f834d03ca371a42ec37711ea18f42e089091e8224343118313120a23bc47383d306a23d94082885d1cea2d442048407038e1f2c7374e758bde120c2be485d864e0c4c48283d31e822434007800d00160d44079802b06ee23d4014863d0c8204fc1b68257020a17044848623100200746b88e751eca23bc473801f151a2e54411885d008e071c204839d1cc32aec7bd8e6097e306cc0a0463d864e0c4c1bb88f50af23cdc1b682571e8224342bc837711ea23bc473802b0052007c005863d028203cc0898f571de60d4c2bf8581031a0e44291832d065620fc06481e516461e5c123463d86262414007800d001606cc5d5863d11ad2eae1e48bf08c7b0ddc47a81cf03660c4c482817100de01b4006800b1e660e4420483c707a624bc3f68bab02d60e3c31e8d0d0fc918f60178029001e003400585e30c0a18f42be809908fa0ba426e8c891212121c46e4bab8fda17ec2e886430fca14bc5d54f598fda1eea7abc579062624140b8800f001a002c0798113034a0d440d583c91ea30e2446b4f49903e22fc2ef4f4186ee23d42db8d029e6f00ac014800b028a05240cf81129de31b0c3d44dc79de2204a1bbc3771232371c1c88f339f0a1eea6e3c8ef11ce00ac007800d003e002c5e689411a063c942d98911121203f4777832b06a23bcc1a985811de2312c0f288131de92c3e297809886ef003c006800b06ee0c9c189811506de) (ReplayFast.packedGroup 6 0x19742278263046a205a1aac12b0626241447788e7003e03f40db8c4b06aa16042918235172a372471b480780e20c4c482800f001a002c2d785a711be070c48c47c78256003c006800b00e20d4407a810311ea16bc4a2459b82560c4c7b289048997003c005800d097623941898905025611fc20382f3022e24a426582330aa2346446c4099813201c403688fd062605c4015802d0b7631ea2a8c029005a1b5c14244bb8aa2166c60984ba8c7b2c8c442459b88fe154418989050256101c154866089770c4c482812b08fe101c2a884cb059e102408b88ef003e166c0bb8abb110612ec182890d04b238522a8c12b069e23bc31e8507003e0c4c482812b08fe101c156840902ee2aec4598883022e0b3c25d8305121a097422a84c1097a18ac28c85508c7b0c4c482812b001e0034005847f080e0ab4204806d11fa05c4015802d0996166c22985010982097447c834706ba237c08c83508b37003c006800b08fe132c1898905025610242038acf09762502265c12b069d12ee477801f09962aec4418171005600b403688fd068e045c04c807106262414167830504ae0dcc2db84bb03762462265c071062624140e081bd123216dc47a44bb82e200ac016806d11fa0d1c08b8099062623bc473801f17c22aec5ca885f11060c1412b825d06e604543e381c71cba244223fc06d11fa05c4015802d1e3d104631a851b0a9d045e2088919001e00340058313120a04ac038806d11fa05c4017802b005a0d1c1a4839106a2101c204830111f20d7446f80fd023225142cf85a7121a242408b89211946247422a8bd90ea2130208bc071001e00340058313120a104448c806d11fa04ac1a88171005600b41a383490722101c18088f906ba237c07e89450b3e243420481170b4e242407a81bd05fe0d3c12188ef11ce007c2b385690a06111c557441186262414095806d11fa00ac014802d08220e44203840905e60c040d981c311f223d41ae813f050203cc11983548257002c006800f0255112e3a8840c813301b447e8313120a003c006800b08960f2404c88d68897003c006800b00da23f40b8802b005a0d1c1b088df06920e440388313120a112c4a285a91e5d112e007800d001601b447e8171005600b41a3836115a2237a208c06d11fa05c4015802d06910dde46f80fd06a901c6007800d001601c4095c313120a0f2446b806d11fa02660b8802b005a3072038c34f00da23f4189890502e200ac007800d001600b404c892b00e20d1c1a4891906c20e4469b88de81331e441a8834f046603cc03688fd062624140b8802b0052003c006800b005a0d1c1a483910812101c0d982f30282237c1b980fd03860a144a28919001e003400588d5005e00b42fb8b5f1d961654322877b0f1a20043da84cb0cfe1b6a038c06d11fa0c4c48281710056003c006800b005a0d1c1a4835f07222364203823d06022484494880716c501b60368f2a80df0c04746406d862604ac038806d06ee23d401580290132050409f879f0f760c4c095800b001e003431e88d700e201b4015837711ea00a404c813f028217141b488d912121e843cf844b122200bc016839100de0f1c42e834e80df1e0c007800d0016321c3f185e300de166c7a2406f82e201bc00680930352215204cc0710f06002c22581131b0206ac560406d8f0601b43f48cbe80e3002c007800d082218f4189890502562464225891100e212ec04c88ef11ce007c70188d106a615fc2c0892f1cb611fc49280c90aca371c2288f270655234622589110016003c006863d11ae0c4c482812b123201c425d83c701322fdc1bb88f502e223bc473806d005600a400f80f3069a050457281b303be0674683862f07122a341c889011be912ee095837711ea0c4c036802b00520d4407984bb028102661bb88f5062624140158029079e1f2c779840b01e62fc2038c44b122204ac48c8313120a0ddc47a832719d22434038825706da026446883cf04720d3a468c313120a112c488812b1232339c7018bf70016003c006863d11ae23bc473801f151a386c6fa8abb046a3dec1a7835315ca18b204cc02b005217946838b570afd01c6225812b19d2171c488800f001a002c18989050c7a235c47c8099079e0d3c11982451e7e248403885e31931026647c8313120a112c488812b1232003c006800b19d2243470185c717ee18f446b817100de00a4016809906a20d3c08182330e6223440f28243065624841c886c5050a01c42f18c9911d20c5c563c3ef070d01c636287890afa11f403886af07e2166a468c8ef11ce007c70d85e50afa1e5c420c489158e091a398c39d06560a5615484068133112c0958ce90b8e12c418989051222003c006800b121a2fdc31e88d70f8623bc473802f003e00b41e3892f02060d34572857d08fa01c446e8797091e2a34042882110f2234404c88410fc21dec3448731003a1c4c14a8209123a1b4433e4295865607ac1ce82948e6300bc016874b0dae1cc433e86eb123a08240f548418e22317a04cc7c3001e003400587eb003a1a24389884080e300bc014800f001a01c400587890d8a137c46a8b0f0c22183c2cd8099049a1aba587c7890fce326439e855c95cb0f1c0b8806f001e003400585e30af6235434689210f121f9c2cd873f02ca2152497c313120a112c488812b1232380c5fb88ef11ce))))) (q (q (q (ReplayFast.packedGroup 6 0xeb41d780789c030c743298347068619ec33e81890a26372616380789b8f0d7c1b0804e87530ea46e2c15f0315368e30681630ba536662d1856e9b2f0c6c7904d8382fe05aa69dc7bb0f6e0ed44944d198aea19dc1a44d158fde1cfc1f587e09a0732ec58d81ad021d33a601380250ccd32fe06f80e702d532ae7a185d2990f25d400980150022237a403c5490bb6201a63dc1c10bba18ba629c18901d1304e38989f897e327344fb89e912ae279a5e4c6d500d201ac367870e977302a405282850f420a0220fc7ed083d2e960e18c0b08112e4e17f8abc91fb111447e4b8f885e15f225ac4450ac23a8c21781c3126223b408d81210af603dc25a8c570a06116444a889d156220b4101804a971b11142ba80c102423a8425a898896bf1bbc3a687bf072210325aec0ab015202945ae8b5f13421a3411982850d0e07fc38886610dde1dcc47c4b5f961223e25aec0a5015611f426f844516af1a2c331400b80163c725a0c00b1e350f0600583c0961f002c7734aff80162d0257bc00b1dc12b960058afe958b002c7004ac180163452381c00b0e05023e005808e955f002c6c1408d8016023201ec00b007902460058090807f002c01f4aad8016365a020c00b008124be0058ba49257002c5c9492980162d72492c00b171d0ef600583bc921b002c5e447db80161f6a484c00b158901e60058078920b1b5c47ccc911351235604288388ed7026c4768769819e070c09581211c622094025456d8c16265220fc0ab014e314a1bdc00b008200ec46788f90dde0dec46d8905083e15b400e8c930aea137c67687690f7515b6005837b11b60104482841f11f21bbc01d890d1926137c288856c8c43121c5b9441f801624243dd88f906f624d42ba803f120a236c377808f007619840ff862100e6039c4708c7511b20a14143876b083e0c5a310c00b007e01043be877f120a1ab446e862112121eec47288f90dde233c5ae801d122a23543898637124a1d4a484c00b11f20dec49a857511ca00fc020877d0efe241435688dd007a233c49781890676007407489151772359c4a249058c420dec47c89090b7216f43cd8935120a1eea484c62106f623e446789290f7624ac269857519da2422495c9290f7618841bd88f90dde233c497892b127216dc49a89058aea062448249358a2611d2497c70719da11d42ba492b801623943be877f007e0104495801c9253002c310837b11f21bbc3be877f007e00f40208767003a235431b89391252251458588e512571b6c2a58cc70d6124a6005862106f623e43b388d50c6e24e43be877f0af2360c3ea87ef174a24f436d85bb09a6237c47ec575038603041aa48f1803a2dfc48a462191f215bc1bd84451ee915b600588f901221da42ae863b11a90dee00588f901221c2c27a856d0c420dea2b6c00b11e224d474288e511fa251447c89150e0200744678b410e1a1df43bf803f0082023c01d856d0aea19c435689219ace23722b6c77f0ada039c0c487bb0ffe1e7c3cd83170512377a478c00b012223e438584f5119e2d043be803d0082248431088f1161611bc2d985751b3206042eb46218016024447c870b09ea233c5a0877d011a365c2b881810312175c3dd8d990fda1882478c00b11ca23e4380801d122a1bbc3be877f007e010447885750ce21ab446e8d670e2625143a98f25124b152c49c48f1801623e43858701003a24843c8809109ea233c5a0808d0302038c0c485d70f7618dc49c85cb0c3a23c47c14921801623e4385809109ea0dea46ac00b11f2024446a89190ba1247664985749233143427a49118b7603a2486c65b0e9623e43dd8909858e1c3c68b846b0ade15d42dd8905867603a247ec00b0efa23f247cc8f911a9240615f831691f3002c04687bf11f2233c4808575120a0c941e083c30a163a1a482c00b07660dfc1da8e9892030e44060833b065a238247ec5a31b2d23e62e98af711eb060c0b448f180161df401e80410b3a2ee458585e311be30f447248ef96f21fbc473c429126523461a2834906be08aa442c5e7189521763c686b090ab17c41eb87cc900f179c31647f38fda1eda3e3c457089e2ab22cdcb15091a13ac21a447f897611fc2a8859a8ec31604291857e88ff19844aa847e8b3737ac5468261055a2aea2a8c23b1c3e1a22265c0fb0afe064c08d44bb841a11fe1018aae86ef0824197435581fa046a189c7eb0fc10b5e3b0864882e31bbc330412b873a084419841178956167204cc3c70fc501c65588047090212f2036c1bb157900be17c8e90805b16d43f987a680571fac3f140298ffe1e9200fc7e70eca1f8a006c2d70019003e0f2832a801b0b3c203400b82e223c4015802d00da23f408b8929003e24741a4800b11f22e3469d400b801e002c006802911ba04ac5664029803e247408b8929005e00b43598b90803f003c006800b022e24a4095806d11fa0c4c4828029005a11fc203840905e612ec47288071222007c36b8551051608cc1ae8376803f0c4c482812b001e0034005807108fe102425d88e5100e24443e3840709960ab447788e7003e236404c82f5121a166c1aa88f50b8224640dd8855107e20cc2f285010a0e18b242ac00f001a002c1898905025611fc20484cb080e0ab425d88e50f8e201c48888d905ea0264486859b06aa01b4473801f104e212c02480d30ad2) (q (ReplayFast.packedGroup 6 0x9827afcabb104a01227aec23103f93d5e0eb87809ea31bf45f04f4d9ab2101a7a2c3d315993d0e05480a5051607b41444f41887a12aa79bcbfd1e371bc44d24ea381820cb4072897c9cbb0c6c3c04e47814e02940338149028e02cc0774ccd8d7225e264ac931013623b45c9c2f9172531fe17f8754918f029c0528c950ace160406080f3028117ce41088c70be5311e2938e469873087c1a44c1583ae174c3c0831b19992f5e19088ce97ab03ac1a44b358a36149c3a9441f883e30ea47cc04b024121fe63f840690e70c04206441f8112021c045841e90230f4c5684749819e25d221fc3b11859075e72e898d0e9226740eb898908aa21cc4d243cd93122f8c4d241d7879a075c4d0806b0e92397475180ab014a139434984dc879b01ac04581d71342195427a843f17ae0f3221fc749133a1a2c33089a50e92267437786f1102226a21e6c3cd12ea1d240eb89a110fe26743458e5d131a1dec21f8e25188d10fe59a874903ae268421f89a900d6397475180ab014a26442e386bd189e15f243fc1d7134221fc079810b0afe264221fc749192226721e6c1d7134201ac3a48e5d1d46267459a80ab014a04542e485cd0942137c35e88f883af075c3a4899d079a26bc21f86ef186a23e25abc44b0c6510fe3a4899d1872075a20dc8330242209c02543cd8e9226740eb8c3903ae2d5c72e898d079a26242d789750112021c04586ef0f7e0e443d7898107622f3472f43cd8e92267472e898d03ae1a2c58141d796ae10fc0eb8bd51331075e21f8b570e92267459a86831cba26343bd80a7014a0224043806701163c6c4c48d9316062f642cc86ef01e61edc3df8391079a042c60a8e5f01de083c0a4897906a2106c0eb89850db60f4c2b6cc35135d0f361c88e5d131a2d5c0448087011625d45e6897d07620eec4c08985079a15b278dc7491cba01ac75180ab014a137423e8687087e2d5c044808701162694392856c887f2d5c3bd8593087e3c6a6c9c43f09552d5e3a4899d1cba2634498809b11da264458a8b5713122c0c5ec8455090e2f4c15885650ad21a1c34685811b2605ec16c8f7896af022c3418f370e9239740358ea3015602945ab84dc9e7b02e42e94f37887e12ba5abc749133a3cdc79e897d16ae3cdc3a486ef0f7e0eec4c2899d1cba26344c883b113020f2458a8931013623b42278c9c9e7b1bbc3df83911e7a0caa79fc2ad080d3cf63a4868b1339166e4198be1102e22ac2cd4f378e9230e44ce4f2b82fa0cb23a6c6ef0e9a1efc1c884069e3b08cc1424e5d934a39742228749133a21ce66a89af10e631b461a48738e9221cc4ce4e5d8e922fee4ce8c450add1d26035808b0ca213d404480871cba269432789a11e5626443a4866917f626a478e8d6712f21b444c447498c9e3cac4c885e31342269404d88ed0e9226a4799c7131e6315f4797c48d091e105c3444f2b8112021c0458cd50adb15b44d747798fde1dce2b68ca08e9302ac054808901161c043b987790fd61d22793c7eb0ee92fee5fd89a49e3b193c4d08f7313493b9e0b3838c9807036c2e54bcf9166153a59ac087011601ac59a8bcf133a194432989a509ea233c77389890b5a16fc78e86190bae059c6014f1d979e26743288f1b811601ac27a8089010e397278bc5e31cb93b9e66a89af1e2e26a477389990a962f3c4ce864f1342269438987e90f6e1bbc3a94ee7979e267432789a100d6022c32884f5166a02240438ee70c6e397278bcbcf194a26725e7cbcf16693b9e05580a70b5219244c885e317a53b861d88cce9c5738ac4bc4b35966a3b463f48c3a9d9f18742cb4ea3887611e274cc1670bad2fd612a8284966b1dec3d1806b166a26a436386d3133a2624743856f17ea2632743c43b08e92f6e05480a717b52cd63bd87b700d21d2c03587a30cd21c3a56dc43b1269107e20f899492c70fe41c3439b9aea09421ccc08b0112021c2bc8e87066e26141ac8e5f1d3225e466a89af0f1224c405480a7014a026c4768b090fde26a4767899912c60e4421383c707d20d3c1a88981046608e4079810507320e6c0a08da901820cbc1078259133a1d643278b3492c7029c052808706560cb410780c1133a05043278adb02250cde66a89af1da23a644bc8cd5135e2c244d483010f2215e474383fd06da0cdc4b1898107623b8219bccd5135e1e442bc8e871d320ff41b68ea313320e444bc83371dc22602742c1130afe02e42f185d313290cde2bc8e8719aa26bc3c88e9907fa0db47518999072225e405380a507920d440798141066e3a12770c31b1d0b33544d780ab014a01a40358b0913521efc18086ef177a2624272870f088a3a1433b898d18420d2274cccd5135e3a64768c9991d471fb47674e9999aa26bc0458089010e15e4743835d1cbe0d8c4c281d716120e7c1ce839117ee01a40358ec3161226a41c887890c9e30b449888ed1f0e3a443a9875b0e220ffc5d486a883af02a405380a506560cb40ff80c1050a075c0a04e87814e02940438e609d0b1adc58c4e6f87be1c8c3e64c438182310a658c0a7014a15a406080cf19611abe3bd86ae9cc3051c0a480b3022539762e889949c9b138c78784e49aa70ec46a94e2986a6040c07e834f032a1a2424388370f2e2e5410188231c51387e50a8cd1141d385600c80ea9b930d1c1a181891b91384e18d8343075f) (ReplayFast.packedGroup 6 0x198422285448d1702ac05283cd13121edc377865f0cc2111434584dd09ca11f436b8c308ea306ec25ac3d108110f3632d87b70dde197c5ec844517f62632131c409081a0b44182425b84b60f344d48cd5135e196c3f587b70dde197c2228bfa84b7107c4cc898d079a26a466a89af04c626844d286f70156029425a89890ea2198432f868b088a113c27284dd0dae11f44bc868d18ea2554101825b12fa305c0908b4318111d4666a8c49135d12d64c683cd135233544d78c4917b10f3666a89af079a26ac3f487b70ea22d0c25a89848ea31bbc08a8cd5135e0224043808b1cbe31d4330865f12f207fc3a8876b0cb602a4052806700d60a145dc86d9131211544c6857112da03a23b5c44519aa26bc3c18263134202ac052808901160954139801b0f462aac4c884af01fa137c2c0848713111d463c18bc90f4912d620f8999038633544d787e90ee61eea1e6c41f1332098c4d08cd5135e0f343a88b43130a070c3b58687096a1bbc3df877387220ec420483c9130112d633084b50cbd1dae1e6841f1332098c4d087910cb61d2c05480a503862d7c330865f03fe111425a868d046615d42b788fd0182264409085a104b61b6c5ee44b5883e12d44cc4751883e266466a89af0112021c0458e5f0ea21dac37787b70fde26140e18b5e8ed7022c04480871cbe0f3420f899904c626843a58c750cc2197c4bc81ff088a1dac3468773130a12d60e184b5171a26423b9ccd5135e1fbc75387ba8ed711140458089010e397c131841f13321e4466a89af0cb602a40528233050a1b6c2ba8ea10182264447e89850fde3c4a3a8c3cd0ac2107c4cc8263134224c404d88ed0d121a1c6fd875118ea198432f87530eaa3e7c108842f0a96150c1678459112a22745588b951112019407f881506051d4620f899904c626846fd86870d1233544d7809b11da1bbc37e87bf0f6e0e443f7898503862d5c0068d371dfa0d3440a43cd8112021c045898d079a1c443a88e5f0ee61bbc3b5477384c6268420f89990d122f643a987550a860b3c418476b98162f323a8c41f1332098c4d083cd0e2237ec3438689131a33544d7809b11da0c9c3b586ef0dfa1edc3df87ef072226140e18b57001a2e942068efd0ea2177431a476b84c6268420f89990d0e11f4344898d0f22045405580a50cc22f6432f87530eaa3e7c4c48445089e150c15482590426137443285c9113e15e424843cd931a02ac05288f90ed625f41e687730cbe111460f477399aa26bc20f89990dde1edc3df87ef076226144c083c917491dae4c680cf0ed6388c4c4476b883e26644c688f90f2233544d78115015602940448087011612c478d8c750cbe1dac222898509ba1fbc3b985c891f3098c4d0847d197a1a1a418c41f1332033c1bb8931013623b463a8661042238c471c8825037223e23fcc49919890b662be843d1e2d098e13189890ff22fcc36286bd174e0b644d48cd5135e1e240eb86b1181e31aa16cc26313120b64250883098d702ac0528c1f99221372607c65b011201ac6354ba78d361a645d34bf3983e1fe4131898919aa26bc3c481150cb602ac0528c0f0e6626a45f989a498d711e400d8250983f098c4c48c6b13220b6440e4c0f883e075c05580a500d61a9c5b4849b0b9211e42724bf38de2197c6488f94953f3de427247f984c6262416c8f9306a5098e20f899904c626a42a582d919aa26bc3c487f9130a1fbc78d87530e222fca3fcc26313523c6c20f899904c626a42a581c30c66178c66a89af05b21e243a987110a7f2a7c3f3426399aa26bc3f58262897b3004330426399aa26bc39984b105b21e2432d81d7015602a4044806b0eee1dd435f86ef12f2011425e86b104a2006c23a82630a7e307a25ec47d008a0b6413184bd088a11542a2c98d0a7f1a2c2b742d999aa26bc20f8999181e2624119878903ae02ac0548f370d621aa423e82d90d7e25e411a8239008a12fc25e853f0a8a11247d0811f038636244c286ef0ff21dd27d0c931013623b407c80f5151d362620f89991262026c47681b9037e2a344aa8aba85b308cc0eb8cd5135e1e2479b86b108fa1aa420f8999181e2624341865b013623b44d4854b1b121b9412b84b908a626943788c8f0ea61d6c7cf82a905b2091c438886f10ce2aec4408213037e215c1814f9f83ca19826c4c9a9083e266460789890a9608cc0eb8cd5135e1e2479b86b108fa1aa43618d8912f13e763778bee9e6f33544d78c0f1312107c4cc87110e663cdc4d44f998a963b8e3788752974f075c66a89af174e26a405580a5134a32446398b7e981f3b8c66a89af03ae08cc5d389a90f1203f44c884a10d5a1ac4362871112f226943788c0f191d3e5622284e49dc7075c66a89af04662e9c4d487890d063bcc771898d1f2a3e644c884a10d5a1ac4362871112f2269412c8f9b8de21d527ccc1e5083e2664498809b11da15fc3b085e9107e38e4591820d048d3b8e0eb8cd5135e2e9c4d489a519223b8c5bf4f978d821fa43d14f9583ae33544d78ba71352323c4d24ba78f121ccc5d34f9381e603f458d89909f23150c39087529f1f14144054c8b8dde322a7c6c3bb0f7d3e2e61686609f0b116444dc89b110d3e0e1e38ad092db00644b64f7f803203a27becc6712e9333e1d58cce9ef3138c21b84789eef0ab4159840c9eeb0aac1824f698806))) (q (ReplayFast.packedGroup 6 0x1de45d3c9a91ace26923bcc39713222684243825b133a1b2c6184397872e1de2417c01701d11de612d899d13521acc4d086cb12f208f41a78779130a231c58f8803105e26ba463c25b0e0226723bcc25b133a26a435989a10d9625e411e834f078e3cb44d7878b1a4a1f843b389a9015602a4793439784b6267420f89990a961de44d586cf0d6a36644bc89a1118e0e5c4c28301197a1d621cbc9a1083e26642a58397160f1bbc4d289098e261d4a1cbc08b0112021c72f898d04b626740eb8069121219fc00b81ff18ce0e5c4ba48c7934225e420f89991b3226342a58b0712ea231c20f89991262026c4768301038633643ac8bf90c6a3ddc38e871f1ccd2c1e3c3825b133a075c05380a506c216c40a48b07130a3364377867f067a1e02463cb0713091de620f87910e961de437788c7174e2f2640687b6974f1de4377825b133a075c3c587bf0cfe2e360ff839103ae0224043808b0f020ce447e48c78ef21bbc58f8c3a8ef3107c4cc854b0112021c04587530eb61c4446389a50e2a1de44d748c784b626744c2830112f21ae45e4433799aa26bc0458089010e397c5e88975118e26a45d38985171a260419b825b133a107c4cc81d7011225e41808bbd0eaa262438889a50e2626843c489050d6e21bc3544bc9997a2682463c41f0aca11142bc85610f22096c4ce81d70e0219e435986c91342171c4634bb9883e266404d88ed060233645de82651ef63d7a19bc565088a022c04480871cbe2f444ba85790ac21e4412d899d17721c044d2833713512ee612d899d083e075c33c867f0da209e42e38e46866f107c2b284450af215843c8825b133a075c05580a5177219f410c8bc91342241419188cf066e171c24d84de9793107c2b284450af215843c880ab014a231c6418c4f0b8d2ee612d899d0da21ae44c48bab9ace26825d3cb61174b26045c6c7b113492d863f783ab17b50e5e1b3806701de029c05280871c8e0e5c09f4b5f85123d0c12a4b5d84b6267405480a5043207dc1424b0986ba0d1a56bc67d03fe2b5c2ba497d86462f5a4b6c22506ae0d0a48eccfd01662d6a482c7890f0123f61958e5e90df07dc128483184a21dae0fb87808e9f1ad43c287a8879b0e6c354425b99aa26bc12d87e907990e5e2d8811284b70e5c66a89af079a1fbc4c2865b00d21d3c12d83c7079226043b5897d0762354c18d83430ee707bc115476b99aa26bc1e687eb13521d3c4bc8ed71349096e3a78979072e096c4ba80a7014a0224043808b0ed6397c107835119360cba3b5ccd5135e0f343f789850fd626a43a789790602101c1c8840b083e26641cb865b04b625d40348d770f7e030407286ef131a336431585668e9f20c4119834f0ed626041cb874f12fa0ec418d877306851d3e66a89af079a1fbc4c283d1079e20c411983970fd626a412d8975083e266449880a7014a026c476835301e604fc060812b065a0e441cf83ff1b521d3a418c76b13020e5c32d80a9014a0224043806901160a040ff8831078e1dcc72f822f129a0cac1908d308ee707fc3b94831814a02a41cb828103fe1dac4c0825b12ea029c1a880f3027e0304197897d0ee70ec47c5476b99aa26bc1e687ef130a0e5c12d89750152029c0528c97069e0d4411980f3050204fc0ff8be912fa0d047c5439799aa26bc1e687ef130a1fac4d4825b12ea107c4cc80a9014e0294044808701161dac4c083c9069e0d4411980f3072e25e41ae8e5f17d20e4c5d581ff04120cb400681c1050a0304057814110de1dcc418898890df0f3466a89af0fd6096c4ba865b131a03542dd88470db621bc3418246872f261420f89991262026c4768f61060208e41c88395072e2fe43df8da919b51dae66a89af079a1fac32d806900d61dac4be83b11d8510c621883a28ed70dd466a89af079a1fbc4c287eb1352196c05580a5064e0db412b876b131a380c62288311312241436289a1123a25b432f88fd088a1c4c54fcb6109b9247666a89af079a1fbc4c28e030fd626a412d89751262029c052809b11da1bc437d86fd11fa20cc5f080c10192050407983531e06090c38e881709161a1a482c0ab014a01ac54f4831883e26641e68cd5135e1fac4d4825b013623b422a854b09822f6475a80468ee733544d7890516b91dae66a89af079a1fbc193836d04ae26143f589a904b625d420f89991262026c3b5839106563a8c2b885a50b7626444c48bf70a963e043b9865d097213042418d1f008d1dae3df86ef0ed61dce12d8975027a24723b5c7bf0dde3c122a2c0f3164d0f361e6898901160224043876b1cbe38ac3b5825b12ea1dcc1b188310a8a2634555c5bb0ae1151666a808b0112021c72f85451352261404d806900ce23b47018aab0f820e441e2832b065a0dd4108896d0de21bec47c4aab8cb601a4035870e92db24c404d88ed019225b42b287c70cc125b62b1865e91fb380c20f899919aa026c476812b0ace176c47cc70910711dce3b58773106303040458089010e3c4c72f477381160224043825b12ea029c0528d5d029203cc2d78e8513211dae2a289a919aa26bc5a187bb130a0e441d889811ec225e412d897506ba260405480a50ed60d0414082330eb91dae053825b12ea0d746ae80f317c91a2e1ae85bb01ca349a2a2c68b134233544d78b090d7a262405480ab0e661dd4377865f17b2) (q (ReplayFast.packedGroup 6 0x19e426f81ff0dde231c23e832b066e26a42be839d0bb637d42f28627192a2a341e7840a919f022c04480870ada397c034898904b626740eb859188de2b5a1ccc56d12ea022c04480871cbe096c4ce81d7019e319c0ff867d022311142b44067879a26ac0458089010e15b472f80691312096c4ce80ab014a13942718b19088a263403384a113220e640888cb080cf0f3412d899d00d2262458c80ab014a139422287491256022c04480870ada397c23184e307fa02a405380671e1e26141b7859102820304077832f002e07fc5fa459183ae042c2c888cf16ba1e023a4c92b01160224043856d1cbe26341fe836d0ad2391c3a443cd925615b4034898904b626740eb8cad194a26a44d281ff0cf626bc4ba85c51c8e0da44bc8301079a0e5c4d043cd935e25d42b6825b133a01a44c48cad0b8a391c1b481d7134a07fc33d892b194a022c044808707fa1e1458b87e90f6a0fe47178747079a26024d7c1d704b626744d281ff0cfa11140458089010e15b472f8069131232b45f5898c934b096c4ce808b0112021c2b68e5f00d22624656898d1efa096c4ce8069131232b42b685c51c8e0da44bc89a513423b4458b49a584b6267465289a91ed624aa4c2c25b133a01a44c486d1015202940448b5e92572e944c28b6118751fe62f2857c8f3311bc2ba47798e362aca2b6cc3b0ada2d0c4c2458b81820d122b6c25b133a01a44c4856d0ef22644034898903ae02ac052879909ca137c2c587f88f331de44c880691312096c4ce8463184a3d5c3c58c3a8ef31de43be8799125626344d284450ad203044d7834907622e924d7c25b133a089433b89790f7e0e441d889810f5e3d844d78c351351269612d899d03ae19e433e88c7044a26a44d289790f5a0c044d783970f122682495c799083e266412d899d00d226242378b190aea16ec060897511fb070c1aa47798f3201a44c480ab014a23f426f847d0ef123f612d899d00d226240eb846319891e6612d899d00d226242b6c6d10d921adc4bc89a913420c041cb87bf07220ec47b08980872f1bbc65e87548667005c10f892a80d301a4463856d00d2231c1998ee10f7d0cce12d899d00d22f744c28089010e022c72f83330d961acc4bc8f4513410cce12d899d00d2231c0eb82d98cf607fc035c7990f7d01a612d899d072e01ac234833305b22f7420f81d700d2019c3df87b7101a23f43c286b50cf61e0466281f1078a0c8c46748fd93520ccc4d0808b09620e5c5c2841f17ba096c4ce82d900d61edc40687bf08d226642a5844511fa26442d18cfd03ae01a403387870b321e0466280b317ae0f125c6c3210f0101ae1cb806b096211cc21c8019083e0ccc16c81d70112021c04589950f7e2e343c08ba70f0e36342e84ba786660b6420f8bdd17912e360438067189a175a199c333134923f624384b886670b643df89a905b22e9c37986f5083e266412d899d17ba26142a581d70112021c0458391066626845c689790d7219ec78381ff11f92e3620f89991262026c47683011bb2103438c871712fb06ec6064333883e266412d899d17ba26142a58397088a075c03480670e26359c4c8878b1bb213043448233066611a45fd8c2512f90cce4bc8bdd130a0e440eb80a9014a026c044808711da022c4c68781171a0a041998e5f179a380c4284ba7883e26644d4854b174e24244d04ba793520b643df8789083e26642a58bdd04b626744c281d7171a19ec66c8ccc85b3107c4cc89a90a960e5c222825b133a075c3778671134a2fcc16c8bab0f162e9c3888713097235bc4d04bab84b626741cb84690962022c4c884a9083e26642a581d71ace26843c48cc70d4d0b6620f8999134a096c4ce83970ce21bbc2a584b1181e264416c8baa981f0e5c03584b108e610dc20f89990a961e2c3a987110e2635fc4d04bf397e626ba4bec97d078930263ff87b697f71e2c3c04bdd97ba26bc5f989af199e1efa5f9c41f13321bbc46389a91be226925eec25b133a107c4cc8397088a075c58f88c70ce22e9c4d487110a9612e423e89a50e2626843c486a6974f107c4cc86ef118e2ff44d44b0781860cba1cbc39704b626740eb86790dde231c4d489a5160e26845d38ca317ba25e25d3cba713222c1c4d0878d03ae096c4ce83970cf2231c4d4841f1332152c377867d03fe029c0528089010e022c72f87530e221a9c35484a503da233c6ef878104d202ec05b813f0aea25d4633898c960f075c12d899d072e19e446389a9083e26642a58b0697b70c045de4ba7883e26640eb825b133a0e5c33c88c71352152c5d389a109620b6646389a90dde15e40eb8089010e022c66a89af0f121d4c38886a708fa0b642544ba7872e096c4ce81d70cf2231c5d347798afa0224043808b0bc630544ca4397872e096c4ce87790d721acc4d48bdb0ce626940ff8979083e26642a584b103ae0224043806901162fcc72f8229003607b425487ad135e1e2435887111bb226143f78f1497e726440eb80a7014a021c3d689af0f121e0418d831f067a0cd44c08113027e325c60c4bdb872e1de412d899d0d7225e435989a91322075c33f86ef17b626925eec41f1332152c66c8df1130a2d0c4d74bdb883e26642a5893101361d4c38887150e321c5c4d78cd90f1226143f787e10fbe0f1c2f18e790c662b441a8818f03891de61cb89911342) (ReplayFast.packedGroup 6 0x3f3632b8aee9f97121c52a4fc59f8a29627e4c7ad14f13f1e53d848714713f1651d8bd314f93ec65e58fb09f871eb45394fc193ca374c5144fbf84a607f27dec9e314ea31d44fd4fbb9f2a32aa7dcc69d03f93ede2fc8fb58f7e1edc1d5880c9f67179c5334fb19f2a175a7d7c78f0f013eb61a1834906ba03aa7d5c69d0f013ea65288a5716fe29527d3cf950ba93e9636d8fa38f122ba25b5c78916d53e864fd89f916fe27d27cac37d0f7d3e4e18d8e6a9f031e342cc4f7d95c20d3a4d5c3af13553de60d280b902253dae191838e87b30f641ed8a8c9ebf08941ab834a9b27193c2cc85970a6e364a11dc23b1c531ca4344473780261cda60ec31b18392c4611e86890a4a38a41a9834f106e12440ca8b109eaf32ac67785d69b1336241a44f458f761edc57f818303123d0e65585d719de15d27a0c45f09be14242214b9f80f20edc5cf4f3f842e260279bc5b31c9d3c9e3c0831d063e01021a3c77f068d399e327824b1ccd3c6e32786a70d621ae41284f178c9e1ae410c8afc9e2b16945cc4f1384420d2a780cca70b2e129c08688ec90a307040e188509df320940234ef591020c0a778c6b10cda193c3724ee18c9e1ae43544dc78942371a76fc2eb04a13b4e5e584de9da31fac68f4cc78c9e331a761c39f08190c4e39d83129a5b16846964ec1910e098a75ac6370add305e3628c169d4718147c44c178e7a305a742c4a50081399e35c86ac9caf228c4194e47894a1ac271cc7b719ea3b7a39bc011002a24ca17dc29505f60992062c0c509751cd639a873711d938c643488329c57129425380110081389600a801100262512709cc1501121a4c2ce4e01972a37b6411804a857b0a2414382bd062d37ae32b865500793726022811c9b8f1b143364da98a5612a26cec0530b8e0512320c053028a04fc32085c69b1b07dc0f882849b130c7c18e89329aef3dec7694b9f81c20d121dcc3b116fa0d140708928876f0ee41db8078973b2e745cf85c50dbd35be3c385a30b252c863f68b208c9b193478086429a77086433e4d25842e0d0a68fc7bb0f6e33d638383c099db1bbc5fe4cdb809e137266ac6b10d521adc2544cd38e7e1f82667caff0f7d33361c681a702d5331e35b808a998b1efc65ec3b519630ecc03c4cad8f761edc654c3b515fd329607f8f0299371fac6224c79868631e41a44c979002311264ac9f7148a277c4e2868b146932461598f3e852b0abc14a4c6b87660a641c34c4f93f21eb44fe4c4d81b62aaa033c0671b8d31260338e12988b019c69d4c3b80ce3802005c06700152d060338b408783019c1e04aff80ce2bfa57bc06715ed2b960338ae49863019c67a4ac180ce2b02381c0670e05004e03380128023019c008401580ce0052612c06719d924a60338928924b019c49243bd80ce0ef2486c06712192bee0338afa8fb7019c3ed404f80ce013a028c06700a12afe0338abe80f3019c03c4c1f86560cbc33181790a0a20ca60cc2110cc20acc1954c17893e19b260ac06700d2004400a8013008219b2609c2c50691303e2898574981b019c1128f070cfa144c6e44bf5950a0f4c51343af80ce0eba5f9c2c7058a0d2a5eec6550cae23625ebc0670d82137c26d85c5009d2ee62c9859d0b5e043a3afc06700f213c42e842d78ebe0b5a5d8c067002a395a5d5c0b3021d2e9e0d78bb0974b1df43bf86ad1afe2db6176825096cb198452e4b6185fe3b025afc0670026004400a88d696bb2c5458cc3c919392c5e3c28ef096271e0c6694b0f8cf21a042728653009a08a256dc6c516252b5e39f87e6926306944984ac5835e34424d7c6b70d5126ae0af838c9353013414049a5962a32724d0c5430ea5267611e8243042526665f08f871729264602685c88e731ce43ef498d835e19224c4c0fd13652616084808c9303092c1434979815a2ac24baca0b041e273a498c0b902d11d2603387e30e921f7a495c455195123b60338011161d238e4fd8c1313ed233e29485090ab9231e17787448f8f12bc3cbc4e109c6143c23c474983562afa3a1c04d05151d06176806980ce01a2357c6f91e451aae033818100f119b635786aa8adb1d0404b87428977009425d441f804a1f1a200c0390f2d0f3601b8dea838b027c0e24399923e37b21cbc78b16d90cde01c8ef485ab1e34712425b8cae3672016c7830059075e3c182d4815714c47a040a98cda2b6a053c0b91df1029603380130022005446e409b80ce004c00880151279022e471808980ce004400a8013125d021e0338b6480d3004c5624067925601a44c4825b133a075c03386cd0da21b2435b8979135226841808397047a09840ff867f088a11bc269874880cf24ac1fe808b0112021c2b68e5f00d2262412d899d083e26640eb80a9014e02941e68067119e26347018399022a16bc4c88bf7015611142b485650182176c19b867b0dde231c4d4809b06521004313862b0afe03cc09f836d050a08cc1a784030eb51006495841f1332341c64a840c8137022c04480870ada397c495841f13322fdc70189310152029404d88ed06560e745dc8df512f20a14119834f079e10046838a8c866f022c04480870ada397c12d899d03fe19dc03540ab81160224043856d1cbe24ac1e689ab083e266403380691312233c4c683990b5e26445fb8e0304b626740eb89310156029404d88ed0cfa)))) (q (q (ReplayFast.packedGroup 6 0x25c460490db0f5e387a86ecfc714ad436e50a8a7d13ca255c51450d99566273286bd06f1eae33bc86ac0951fe5434e5128a7917df255c4f0497197de1a520f9c1f312e143461a4834306c203aa867c5d71ce2332a866c9cf1566283234ac6952021432e2c38780a19338bc70f50c78f5e2822862c5b71731430e49885d2a1832a145418a7d1ee6279285fc7af141d42f605c803ca167283c5008a0d2166284285dc1a50b3942e63d78a02a16f05fc66550b58c4a1d627f4c18319951a5634a866b1fee1edc3df8c350fe62ebc858818319961e043c587d10ba2142c1e08789088a3fa47e5cfcb202728443d88a7e9f9742a47e587b1202542ce6b38a049f9729e451b8dd71f9612e27f4c4d309ae11bc3688fe8a163174c2eb860f19dd3fa61c88bf103063fcc7bc81df1fd13fbe028836f05013fa60a08fef1fd2422c84b8bcd13623d844db50af8f6242aa856ca5318962712855cda714a942a650487b114d5429e62589b8855b1d641568752a14b29044f98beb1381428e511887313bd42864eb8a5710e6286a84fccef0ba12ebe04a8cef175d09c61388420a13b0db409f509b948a28f45e98a2a956f2adc5354d019a02265a84cc6630cbe1bf4718ce310425425e1e48a26a12b15a40bd8564a007400c4ee50938f6229ca497c08904b624ba34ac695012a33bc738509194b2423e62589ca931326244f7508d816600f2845c3c9143142261e490699436312c4db4695a0c61a542fd85f90bee33bc2eb906f211611e48348075211205a2845d0670c6e1eda834c47908ee01d403b84d309ae1b1466581691262005c3db87bf100a18fc1e281411f4b0dcc4b84695a0c641a434a86db09a6419c23c8bcb00ea175c7d29010a1131e3c63b4fa59f4a05a2827d04f1485415e3d889c69f4b415c3db4695a0d2111434a8d5ba01e3fea34ad06320d2104c307860b0f1233bc2eb906f0d2a1efc2b887b7163e060c26985cb0faa332c82e84750dca3e943c0824d00ee3204150835d05e209dc1a34695a03a1e2423c84771ab601d403b86c51a2a1cfc665831904b61a52843c7af142142163d78a0ca10709240fe5081865a27d283fc73f049a1ac283ec7e720ea174283dc3dd141d41e61108342a0ef17dc3c7505ba0ce416a83ac53519dd41ce1e989fea0e316640598aaca0df174483285d6a0db3fcc1a4506b940228145e98a0ca0d330d480850679eae15c4832c1a91fe5418e2e8905b17954186505901f0cc5417e75d85d0a0bb00440b4505b8ba23e9c82cc09519dd415e3e88c768d2b0a8417886950f0141561e48a20a0a7414c38d871514f1414e53d872514fd2e1e5c38090a0a315945218a49209f2dfc523504d8d2e1e02825c78d0b2541261f7860f0029411e52a85e714d5411653c9043959a2782820c0a70b29329e3058ca69fc30c6c7f0503f835623b281ec7ff124940ee0d7878d0c12021c00a82ef0d6140e63be831d063e2ab281bc7ad14953fb604a8fec9fd73fac4fd50358f5e292a540c7b115013fde3f789249feb281456889b49fdb025c1fd4fe1875e0d227d3c5d10ba63aec7f98fec9ae70cb44fe44139ae6104c33a8ff51fc23fdc3db87bf07660ed41d580790a163e9c3ec83f8a01b2b4c7d885d09fef025c17382e119de3a642eb808f06fa057c233900c9fc33f847fb5033950628ec5428a7d1ace2962818c3b718fb0c7c63e502f8b3a164c2d880a69c3f283470f89cea05b1d1c0444e3f9c7e27f2815c50b087211ca7fbcff707e9403616480789ca7394c4794ff79fee4032814ca3d204f28ac5228d67149140965028c4b1369408e50d8a171446359c5134ff5812a33bc7fa50218f5a2892806c5d30ba2069c6779007812e0fca209d00708253ec667784390121104e7d88ac50f7e3d5c3db8ff3082615c42698ebb201a174280fc97513cd40762629018a037282c3d78a76a03310dc2545013940a28346b38a009ffb283c5058b7f142115661ae834489a3134428785589fc71eb47ecca371fc629e2744c6c30f0a3a227d8cfb1202502be72880af1ffa1f343d68fd9148e289432f8211202f380c46640af806a29dc5258a8314de28a433186af18f608245f08ab1015e15a280ac7930f01356e00a80111ab611e2809cfe1179617447fb83f4a02338b4807c7af0f5a283a716ce2d14293fce05a8ff2a01b1f641fa500b89a2143c23d5009898a10dc23b4d739ae6401e7ca8f56a00b1614254500386022882800c29b03f93ffe1f783f100253ff63318fd90f993fee53b8a8316fe2a127ddc7ad14fd35ce7dd8cef1ae53fa61968fe91ff6033c56689d49ff72b344d84fef94062f344da4d739ae63fbc2eb4ff993ca2b3453e4ff78fb21eda6b9cd731feb06bc0d385d49ae7005c6b94ff3830205a25b8ca5914fa2dc451d4ff182d23fbe0c187be9fdb134c2b84feb93ee27bc4fc8d6713d51dae3c4876b0d613eee7dd8097012a0fec58f83f2828f05140a3818501dd3fa65348a0d144627dc71389c49fcf29244fd8beb13913f961de87be9fc72f4c52a4fe18f7e104c3db4fdf812e02541fc4c2794e629445388a33090e309a7eec20f13c13f6e1ac8f209fb329cc3928a709faf1eb43e78a251a6e271a7e9cfd313f93efe04b8fbe9fab198c53b4fd393ca314453b4d2586be34927e8c35f06853ece7d98a509f9f2a1452b85e714d9) (q (ReplayFast.packedGroup 6 0xebc18d90d09fab08f44ea426d9fc20c6c15b826c9f7f1ad4360847a9be327545238a431dae27b26abc2b905e1334e307861104620052576ca2912ae28520f9c3b315d902be0f98019087210ec057880f8f7e1edc2eb8e71202a0dfc47a47938a761d1a34bd0231449135e52b8c4b1391134651b89e113f22f7c52340af83e610e405785d0882723d483640af83e610e400c80af0bae39c47f842318f12334a116d055141502be0f984390bae057c5be8019196203bc3c9843b1ce210dc00d8413088a02bc307860b0bf6005464d82310f121cfc68a907f0d623ca4372822d05ca0b7c26984d708be203c26880788463326c36d86dd08be01e41d983090f821f5411840af815e1a5c7da48f18de237c234bc41303e610ec21c88f10bae057c3c9845f015e1efc1c0837f072211146588b7d003203bc73885f90bee005436d86e5049a2df43db87810c6e18fc34b82f104fe203a057c1f30872175c0af879316fa111405786bf0f7e0e447e98d138f5a3eaa685c9ed041e2752658c7bf08ca32c2057c74b03e610e42eb815f0f262df4216844511e213e422f84650f7e0e441d58c970bc602bc4d6892d12de2a0c5258a7713fa28a45378fd518f61abc1048c6b90663b7419640af8f5a27e44918a2507a602bc1a84b7196e23f62478c1f3087243f42eb479388ce43ea335c78920fd13461c882c884db0ebc1c34231852e09b416441f383e61efc11883b31f7108c63df823103e6432c20985e31bf23a642eb8e7102be0dfc1c08d5707661edc3f487930f361e743fd87fd202a19ac2688fcd03f215b4478860900260bc417983190db21f3c68587ad14fa31ac51d4d0b9506375c53f90530eb131ae542854b0e261d62478c3b300f2111408988f108ee03bc26b86d9028a3f4c3d690aa91e311ac4788b7196e21eb451d8c2797a629625d7cc2714ed2dc67f18a7c965b1bc486e48f194f22a0c51b8a5520a62a823bacab313b919ae33587808ceb1e0c3f88d0a89a32ab455744c58faa1eda129c46d197908c63ba8231098a13440f984130cea178c6fc85d71ce2094c36b87bf16820e0464b87650ede25c400986091fc623c24b8c24905e123c651d8a7d125a26b42f1861f14b22dc428b8d131d5e2b8a129c4c504a6432c22290f48ceb07cc2688321082619d23bac7bf03e6104c865823104a6134426287751bf2175c0af86db1ce20ecc03c846b07560e041c884d709a615b436e84451f6a005c07785f90bee004c1248f7905e209f40a381db101d131661a81f32162057c0b284d10642005c12982312196104c22286db09a6135c2628ca70eea183c2fd801305360e1c1c883b3165a01e40ef846b01de203e7bc8fa102823f9c8278bcd138e2dfc4e14775864219d66358fb889a307cc8068df91d32245487f81f304a630d48068df91d32245446d844516fe0072129c23103e6432c335867511e2005c19089710d961b2402984d1121a325c3df839107660ed43818fb91e5240ac07785d71ce20e040fe823304a60c8430f836d200205243ba8fd721ce203c4fc8a47179a271a3bac9fd14962f344e544d183e60c843c08baf1f7e183c2fd87d109a21dd27dfc3210ba23ee467782991f7d25c60f9866b11e20c843c0823112e23ed43df83b320ee3ee62e885d30a16057c03c4fb787a628924b8c1f30cd623c41908781082625c42e887d10f6d25c6858815f0642142c635807891e307cc8068df91d3224544788c9b21fd23c60f9900d1bf23a6448a90ff03e6403411890b10c16059c0af8945003a237448a8d6711ca11b487d447382ca0e3a118c1f3219611cc47886bd0d7e3aec23a8f571d3201dc11889710642195c3df878107023ee27d5ca7313f2318c4f04971888a43c2478c47303e6104c7db8f5702ca059c47888e71f561b1482f89711f69402629b853b0d6125c61258657064217e40098971053609dc82682f09f57195c1908f5702be1b94235807905320e1c1618fab0d3923c6222878920fa182c307901d11e2195c009873f125d3ede23981f32196111423c84771796402403b86c51d32175c73885d1046243dc4738fb722030c844b8c65712e2093c00950ff8f5a24ca87bc7890c1e43fc3bf90f6a1ff23c432b89710d3624ba239c1f308e63d5c23890fd82be43ee03c83b30f7d1a7614c81fc88e71adc35c805303e619ac3598675219611cc81580751d32175c2e880ef0bc643dc87c87810f1a1a743db87bf1f6a18dc402863f07020db40a481fd11be312c4a250f98efa0c8487450f7920a0dfc3df50f59fa63f0c3d689f918a22782347c4870d1d43ce3d689f8a1e3238446d8c5111b109b613682f091e323c446d50ef91c2236c876c01d11b243ae76b8914a1d3023c048808d2059439e1e98a22a1cb28dc53c8aa114a9367e6cf801ca1c729543d68a58a1c311b4662487394fe289443989e0874b0c6c1d28fdaa1972df40f95001a196174270fc349027a0d0a129c09704a5367e6b3891497e31c4c62a4775802625c46cf82df0ee92f560b285fd0ba925c680080128d2b0c6c1d28efb17a907ce222869512e2387c3db87bf0ffe07cc64084750db21b045f88e2f068f282c62889ce83e71a543db879b0f7e0f0428590df1c3e1a543df83c30782142c86787b70f3a11dc36c901520de07cc1a34d85812e361286fd06f0ae1387e34a86cf0d6a) (ReplayFast.packedGroup 6 0x28ec12b82370bc610a453b8a7d12de24b44d68a4b08aa1c1c5378b0317b231ec6f282b117c220cc413883d13fa08242b480c9019e01c241ec47f20211c1e2f185f7184d1b864868505085208dc37088b314de12c44f285e314ee29f44b789ad1452310c38385610aea148c750856f01820e4452c85bb1396070c69b883d1cda18cc090811b032a0b4412f825d0cc61a245c7851d1bce1162383c5051c5a141421486e1149612c423f870713f922ce4f28a77116624345144971984a1eda459c55113fa20046d88c45142908de48682368ecb200c3e0842b03a624a2383ca7713ca083c53e8663089e25bc49689ad0e0d1d8e2dd8b988e0f2c446c34237a022148c282842914fa08dc29183b507661d7c2828ad3126632f438380af076210a42e989110ba22b941c0837d02ca1b8427787650ede25c439b4237876228a411b8c9714dd18c65f08abb172a22cc0dd90168a471eec3b387be846f27f453b8a830d5e25bc49689ad14961bdc11b85dd17c2148c36b8a3b08aa2c0c10485690192174455884e7222d148e4fe8a7713ca3f4c1078762846f2a0c53b86f713fa1abc4b7892d135a1d2c5678e19046d11fe5be8767188908de51d86d713ca3f4c107823b089e148c5a28be1157611fc44f8ab1116618c42f482368a471c9c3438523220d1a76190869c85cf0b9c1c45127852e0e1a892c7bb1e871edc4948c2503063d0a891c9310b393bfe00a8efea243005c07548cb86ae088414046ff98b635e2282c4290a0a232c7e190110dae1bfc6228767015e2df43df83910f5a3a944fc46ff8e96178c88e87ad1652268c5238fd916062f642fb82b10dfd232e2148fc32242404237fca6b1bca1bfc56788cb0bba1c22890c4290a0a1b5c56991210ba617445728c9702be3aec3b3856f0aea2df407485a51fc5448636b874b223a325c3d68b29134629ac5238b0317b20ac489085dd0bb62332890d11d0f5a2b3c523511f904a443a88ec7ad146d446e2279094a2330e4c203409d814602744c78487097d445e2408434a22b09143445113875a088418d8342a223024427a510f808e1302886c36303b210aa4d5c31b135601e2885c3c10f75441e63d91058c5a2aec28c88b30c632a342a781bb0c6143f64f38c75139d43d604f80a108152ec60088bb0a1cf146434350c987821efa80bc54f0c693b76283865e9c7300e401b868c8a0b14143d68d1f0ece1ebc5be8a0e9c0f16cc2b74c43888a31b40574c1f957610c47038a8c8ee70adc3b948c981e6165211bc007046e124434647bd9bea070431a4551900238e2290c52106b510ce21984e88a0b10a43a587ad134625944918a7314f227e44f08c75041e1bbc0578663188614145238551144a200c4648ddd0f7a283a464c6ff11961c24068832e8aa3083c3318c750a0a154460f872b11920f5c648901691932e544648c190dfd307e1078663089e31d475f8ce7183e3b741974c43988615d25a2c0d1073e0cc2576c5750b7639aa214d011168a2bb44868a8514fa2a0c3898925100a29bc21486ef21821b443a9854b14753f5e06f857495db2d147eb86d1147629f45418aed150a1c4c8199011168a10a43778aff0ea6057c2a585d30bee29ba7ebcb4514522bb454289e5060229f454187130eaa1bbc7eb4aed968a1c042148a7d0d962bb44f2507794fe29ac6eb8752a09b1ebc4f34b45968a4042775c7af20992d162148aff02be3bac37790770da23f2482987ad14fe28dc3a9854b0f9e2a845a28a54a0ef3bac823d0530f5a41164f08ff9956629e27ebc42920213bae38084290d964322614c59d099a165a56ec6ef15b92dc60738574952705742e9476d81860f3239cc671015d0e9e1d382bb070d18ee8738a988b0f183c39c44298b0e10a43b686510ca624cc31d86d11f6a2b4c2f185f71f891db621480af0cfe07fc5be858e8c7710a42c390c08853161c7da876d0c761b442148ad30bc617dc5b844298ca61944214476d8b0e3ed43db88050ed918ee057867f16fa07fc2c38c290432088c3db8fb50f7e0e441da80790c762a4c1918ad320ee1e0231dd10309e218ec7754c29815e19fc5be85870ada1b8c4ad9105043a07b43db8fb50f7e20141c883b5063201e42aa851509de44241e387ad204229fc6e989e08b0f1b2c364890d0b0e1dfc32886531fae2df451d893302ce43f44fe89e5150629f411d8933015a28a44b7892d135a0e3c14690f51ff208f461483d10d1214942408a8e9faf2434365876d8f5a3edc8224587815e19fc0ff8b7d0b0e163e03589fc8b0f1b2c057867f16fa256c64b890d0d92014c8838017064208740f687b70f7e1db43b2876f07220ed403c851509de44241e3837d0ba606bc30f8ae70b0e163c1b6856f028e3f5a7f1cfe30f5a411a884c321071e0bc40b28012a20f1b2c05791058cfe2df411482c30f7d3b9e1918ee6a207174c2e8815f09e201e2549c32b11c124462ba89110add191e549809089b3192426c8646a1fb0f1c7fc4b9f86b22e7a87dc0ab0b39045e00a88ed022d43de2b7857501ca172a87ac201046e07aa873c4f3012143762798014a1972d3c1c682e7053942763288653007941fe51d8a6f1d1a2a1283ec2351c3541b67e18a76a0ab1e1c2ce504f87ba3c32826ca0f0f5a2852811c053213940561e08e1ea003275c5598a529fe329042a58a2a9fcf))) (q (ReplayFast.packedGroup 6 0x282c4a18a1112fe280c50789e713fe1bc470c8f9b9c0611fa777c9f511c63e6c4fd4edd8fda2b920a6c3c902992bb6576856e90f7140c76e414d872644640a682cd06f105365d690f5029a0a5443d89f513ee24fc4f989ed13de36dc58a8f651dde0d4243dc29521ea44641c98409065a0de40b981e7052621f443d88770e1221a44408215060a1bec32f8457089a29144a78b5d1479053687a8be913ea27dc49f89ed13de0534331510794fe27846ec8a24a1fb14e429a8443012143ee04a80930e89433605385d2a00f0254803509389322ee266dc5c919b541ae8668a0d14221c4c50748b3891e22ca830c357042e0d2a81fc30f084134b63c58d2ca0731fac89245238a46016c80bc70118693f4e0ce817f20b938165f48ddd04de38141008e1a9f4f174c2ba81a71fe53d0e3c58d388a472434291409d933e02744c34eef820a2af2765c57b0d19379e009801511b5148e02d8c9b0a45007e305801f1bcd255637c895499eb33d45194d419442299c52888fd138526966a08a548a47016c4d28523188717ec572452380b6269477784b10dae3b2c2f1860b224a1d2c29184291a02282c47f8943141a283c4ff8a09140a280c62189cf13ce418463d86f7162a1be411d8cb90ac618c2214d0930f6227e45128db113c1007e3c584291852161c00f873b207d3bbe02d89a51bce3b2c2f18eeb9dd63f6267aca7117a62942291cc3519ea148a775c7b120d53b2e4d28ae49d9329c45198aa114a1379e305878b0852161c00f873b022e35ce30581ab034e322c2ec4d41944a29ac47e89c69a7b0e4c7524c8b8f1630a487d4c43a1fa282a612cfa71793174c7f98574934b1fac02d46e18efa0d12265c35d028a09ec1a544298c1632820a6c44f134901c6085803c80b701c402d8a85085229dc53e86dd04ae1b6c2658a6f029a0ff45418bc914961b846128d1718862dfc22285751cd603a465585d700322462621c5bb184f15bc2228ffa984b016c370842900e21b7412b8a7d099629bc0a683fd1792292c05787bf0aea0e440608d728dc3016c21480710dba05343708a7697932a14541871314ee1bc44b7892d135a323c57b8ffb0eaa2ad422782a90606079444088831562219c6fa8e1904252bde38f8689059e1d520a6c05b099629bc2148a7714fa01c4542896f135a1b6c25886dd04ae28a44068a830de21c4c0a689fd16fe19843a984450412084429e85490a861d5464182f908fa10bc57b8a4b08b23a8444a8a5917332fdc5ca4af792de24b44d684b104ae38f43b489cb009a13742d78bf714b105365428a830e2629dc378896f125a26b419388891496323c7fd86f70eaa1d4c6418ab5089e0be417f854303ca084c432886b113e2ac45ca8709029a124226cc0c9083d132e214805b14ee29f40388a8512de24b44d686db0dba188c5cc84d9100a2de44e58af713fa29646218e071496033c5e884cb06ee2a0c378871319062ad4065875502fa0b3c77784009733188c214805b14ee29f40388a8512de26b436d84b114522a0c378871316fe1d4c27e875519060be421785190a9a22c444f8b9517ee12425a2cba3158122263dd87b707620f04289850d107b41bc2ba405b8852016c7e1470785560aa4195450589ce175a23fc661083e197a02dc05b1f91032e330865f042211fa02dc42900e21b7436d84b10a0a1c1c5a286ef04ae414c8798fbb1112158402d40618ae230942b7405b907a016c3d68061138e197c5b981bf019610bc0908459009620b6416889c9113414c12b883d00b62e642ee8d3e80b72f2402f805500b6018432f87550ea638e45b98b6f059e14642a6842f116222dc44f8b951112124418183d1193930967358f56907b1c6c5e48b290cc2197c74987531d6238e45b982110a860194217889d1152116441e849097931c6c59486610cbe3a4c3a98b73042213f45e4447f88ae107c032847f1c312f2628c8ec8968b1c1c282842900e21b6c0578b451f6a40425a2ce0721e61efc1c88b45179a34fa5ccd0f3168a2f4469f4b458f5a271a54fc5d3185202e447a483d8cc2107c0818d228e0f1c1c7e447678206107a383c42900e21b7438383630db601343b3883d0dde350241ec83d0e0d22ce2468ae2907b1efc1d590108ecf01c47dd44d986c6013440281d90b82136476585fd1cc11c1e7e480710e0e203441e839108521b7436d85051f76414c02688b30dde0b1c68b83c500f22be42898e9921e6198448880250412084481087670d121d4c2d78037001a028c5b987ad14aa14645358a4710aa38f2459c0710e0e2f223b7c5bb0add1c1e7e4842900e21b6c2e0883d0dba3eec026876f0de21c1c3d78555197a283a41ec071107a1efc7e486ef00e21dbc7dd483d901a1eea3b7c42900e21b6c2e086dd009a1d9e38d87530a7a1c1e38d8c43153d141621480710dba1414370c3bb06ae1efc6458845202114160388505085201c436d86e11886381a370c42900e21b7437083b11dd51b863df86ef1a2e19840ff8eeb06363eb400b81671e1114164068ba1202111fe46085de84931df469e9038846f057c7d64071921a1414038852307223d0c3b380af046e3a944fe423780e2148c7a18767015e15d4400876f0dc21b5c11b850508fe0d047eb90c921ee039419f906f0c121834028828109e21cdc124803e80e3141451486e10dae) (q (ReplayFast.packedGroup 6 0x416c2b750f98efe43e2865c31b2195419e833856e90a30084428476b8cae1daa780c78d1e01384e4768e1287730c6c1dc4f0986363c22136c07704d940ee32a903aa05f1e1c8174f1780363c5a5d2c01b1749232e18788caa2771a0c89d5049835e4122692c31d1a492a563c68a949b271dec6c949af8c9e26ba56bc78915ad2b6e3c68adaa09f0dd4827421d8ca60872290c5fb1db913ee27d8520a00b14dc802435b89f60d6a68ac7891a293fa61bf8fe8a16f067485b4d83833a360a120cabb17c22a341208ab0a31317a4620518786c61d0a8c2ceb108b5460e15482b1180218a43ad51819c3a20fc10388168143027c050840c95271a0433e8aff0ca2194c5498914a2ff17a40dd862e84831c7c120868898332bdc70e44eb97c222ac558848d086a15f42f284ea8b371cc470d44d9819236dc60c820909b2166a8bbd1771832000c0808e1a8e5b0f5439687cca2fb36dc60c8b1517c22e54394c729222945ee0d08a80a2f31ec452351779b6e45d660c88cd08fd45ce5149171980a28528b7ca7114d229ec53c8f99146945b66b38a3aa0ab17142e888cf20a9455e52b89c91f9e312a8a7ca3d143230144dd513da13a1efc0c183c4a13b14343874ff5943e28947cc8a169d2b29d44fd89c91d2a278a61ad14f14ed26263fd8d0e83430684808466592ae275a207d15713dd0b5e5208a1913da389c4dd41a181621e0c3f481a10f4a3704207913c83432a943f48dc105de24341f9866503420b5c61a4665921a347c33280b10f061fa43d187a51b820f1c687898906d217147fa842920af282c4f389cf18a211545004ff5a13a29124c4cff5131235ae3d88a2493130d444c490571c4e2b445274ca19ad628f208bc787194237042c3873b022d45ae61d822505160a1c18582549877087c61d516987262f328b3c7af14b1459666c82ff10a1458e1b487a4a00f401c3f35161879226da74dc3691d3541565e584db087a14c425741178f0616b408b81a7035641542ec515f816a0604075515d86d21ea28adca291e1a272c71389fca13b427450151598ae2435c2b75157940a293c50d8e271379455650687b114f134e669c8a10a28729444f789d71dae2952363c9f50de227e2149c293139902c605890110fd22b92347c6c70d9e1b348a191371c5a1c6c717868ea2a71eec5df83c0a29f27f44f28e9513952ebe5d7914f14b228ec5258a6f22a3121c495514f8e361ebc5028aa11401430e27a8075218545263ff8b7897e70b145f991490685453652a8d2314d51de6537877913b5436e8a6877921b545363d789e4a2971ebc5424d1f8ff6347a8a4c0b701d5451e00888daa28b1e1c2e985d1015640ba8a1d087150945061758254a27f29d438d8a76a0ab02ac82a513d8f0637043ef9007118d44ee8298713150516d62da856e8d1f28144e7868f14010cce18e8332a273115451d4de78022379a89bd08514f944d63d78a00a26707b401f4bef97de283a898c5930156174284eca192133255c4ea4d738f1632843f18af1118d329e2b38c8b81a21362584c86d042524c60818350843b1c3410e867e852731544f440b18a46016c76e80b1052635ca339c9f917d22892153c7b113c10a4e02d85231dba02c439c82a721f62f243888ff70cb6095c36885d30ba2052c7f985350e8a1d04171867305260894498877f0cfe1bbc83b87b1216524c65848697079242ca339c6d100b6174405585d31916329c49885cd026204bc0c182810ce61efa831c53509e90a9e02d85231dba02c41538d729c7b15d45b88aff16972d2c3df4d739fee41ac3d890d29a7329ec513895713c52fbe5f78a2489972bfc3df867f05860f12153c05b0ba6052c2918edd01620a9c5728ff70e72196c12b86d10526089426587e70ef61df433f8aff0f6a06041a444cb8da21ce4291865b00b63fdc0a58257052643dc2e382251ef20f1c5628ff316123fa426590b30f6230a652a8ad1138d2c26584834907221a5c20490b30f620b3653581c3138d0a4e34b90b3079242cc7f5869707262fa488c829506f21ec40f382cd042a0a4c43b886496bb006c3288cb4854f016c7fb878b1a7235cc2e985d11fe6322c49880b9200e029c03a8183213a30a427a87bf0f0202ac00d8673194e0c94098834a8163016c058814d8fde2b92058c523016243ec36e82570db6016c2e985d10296139c29a8c29184a05341938b5c829b05341534c298f1630a449880b900ea2ee424c84f4953f282c6478a108163148c36e82570db6016c05883271686174454f84e720c62d7615387b114e629fc53c89a3124629ac5238a2516ba0f2484a8db7069e090c84c42a7941628345088a0f0de22dfc64787131c7a0a9c3765063a0c644be2ba87631f3703044d287b11f35445e529871314ad3e6e50489ff140a23f44da4b5d804e29cc53c89a312ca291c5128a55089e2d7271ec0271416250c5068a1112fe28245018a0f140a1bc4227871318be2bdc55a8b151c7a2b8c2f4857e8163148c36e82570db6016c8318ae50ba61fbc0a58aed153e445c1c887bf0dde053450589e7140a3e6c3308329020602c288bc14d1406279c7fe9117225b158c196414d8f6244a40a68a249f37282c4a18a1112fe280c50789e713fe1bc47cd4a9f8ba61e2c6148d7312622a7c895cd170f7d44a63d889f89ae71e2c6b98d38a22f) (ReplayFast.packedGroup 6 0x18d45b389bd089621fa5b3c6d920a9261e5278a590bd617b452b8a530e3637ec4a9898f121e2e4c3ac87550c521bf474883d5081523ce52b8a5319be2962439c09910e623ca49bc1bb0c65241e3e684030eb123ce7e48a7c90e71e4416b88730f9d21f6710897690e712d443980990f220b5c1ba887c90ff1d4c3128bd090fb3b3489d8e9310fa179c3d68c7b12461cb243ed13b1d2637ec766892d15061bc46d04873966602643a8cfbb150912d65998099147a291452084b51495135e0e08ec2896b292438d85e718de286204ccb330fd21edc377809914e629c45288a2114ea1c4c6b38a33096a31544ee44b58fd235843a889c281331e4416b87e90f6e1bbc59983750132238c4fb89ef13da27cc4f490d913ee238c55089eb13f623ec49f89f91ac226cc7778dfb0ea60bfc17c85430836177460f83d11d21106e8bf8e91014703342b340998f220b5c3f487b70dde2ccc0518a1b144e289404c8ed713a102665118a27144a1c4c5508a170fd21e0c6b08099136d028e3e78ca10fd2028c487895314a6295c52a893b222e28b48a18d61137a070c3aa875305fe0be45e885dd0f763a441c884b4814732843f4878306ea135c0518a790836277c1808b5110fd106e20d8be31469106e3f4841a8ea32b4462583c70bc6370220dc7831ac2271404cc0991895028e3f488f308361d4448385430a92028c31586250bba1eec1c888730e263b5c3aa857d11ee0bfc43e4751920e3b343c1917f0ea20e741cf89371f0e3a4249bc02718a223da483ccd90ea61c4c4f0475190fe0bfc17c830111ee33ec4f0441b9d9a1fa449b85db0bba1eec1c8841b120e1d424b9c2f90ea923ce6d58bd28ea317742ed8987146e1c4c3aa875305fe150c3128d7c8837095c3c184b11ac221fc17f82f901421d4406781c316ce106a3a8c8f30ea2383249bd15122fe24dc6b08907129625cc51b4937a2fe24da706c9c719f71c4c67d8752926f2d245e889c7126e25ce38987550ea60bfc17c8cfa89af1fa453d897309ae31d44f1497392e628e46d5c5e315421c4455244d78f0635844e484d701332b442f1809899431fa4522890b129e290450c8a49148e1c4c6f887550ea60bfc17c8ff11ac226ec65087bb072234dc1e888151d2136863aa875305fe0be42a18cfb0bd231ec6bec57d10fb1c24032848d10fa22bc27486ed03d21a2267dce811d2133761f78fff07e200548a34c0987de0fc404d4baf8b8a1b648ae4b9d8d0e2d842478b9911292d8655086871bf6123422c472d8afa123c403872d10aa2e545b08be096671e4416b8b138ff63112509c73117c12406645832a8eef1ddc0d0468f85160a1c16f825485af284c16b89010d1d255e62589c292034524369d12913cd1a3e8aa82d70d1e279c4ff81a10bc6347c50886d31a3e28440d085e31202273c7b98a0e92031e0c5028bd314021fa4599468f85ae255c8b3868f05ae2c4c4ab90db22951a3e16b8b1312ae39145ce835f034236143478225187609541418901062e0d0c160877f1e0d2e7616b81a11626255c8a58baf03461ebc8b989ca92af2c4c0d085e30f061fa44ab89ef149e295c8a98a5514a21c4c49d8a2d1566275c599c35f1af9255e599915318122e746b58c4b12ae26c2604c35f0f4a1b6466e4bef8afe2d1e5718ab4966727a44ab89cd189626cc6b08bd313d52c4e68f912895032fdc1a7857d0486100216bc2d714272a0450942d7a1f20b5c3bbc5fb2021075e3d181d70f550ef63bb8b330ee10b5e16b915486cf1ec450642d7a1f20b5c80886110c1e178c5f78a0516be0ef41b38b130b8a2f4c50043bd8fea0ef45a381dc97df178c5f78cfb06ce2c4c2e28cdc97df1fd4308860f0bc62d1c6d083bd0cca38921decc09207a1fd43c183eb0fc20b8c21383bd0a1a175c63b88f48ccb312c64344eb802200545f743478fe21cec3f042d7a1f2178c1a382d7142227fc27586650da7337c50a46659422178c3e1860f0c221fa45af82cb140a25fc4a18bd3140235844e78ab30afe1c4c38e810511a913ae2f1902485af0b5c717440f801e31aa0d1c5c5009a1b646d5861f035a068c6af42d7a1f20d1c16b85e30f06103c2758a5714361fa470686d30cc9383652887e9149e255c4eb8d61145a24ec52a4d2f8086130249dc7131f3113ae6b584eb0f061fa470686d317a6255c4e949318022005400988e489d71fa4697895713b631ec1e48957126225dc47b893b13ba1ec42754d2f9ac233723a6c74d0cbd13ae6db8393065a0cac6458209042213aa66ecbd30f6228da4b9cbd31471103e87c85e3064e25cc50d83c9081d25ce58e8c4b12e645842be848f091a3df216bc2d720691b4e1b48d2e85af178c16b87e90da6426a5f7c01312811b4e50c8d6121310d1e87c8bef140a280c4c4901114161e0c307861116be0c4c1e38ad1136a1b4c66e8a0108aa0d1a5f7d01121f21e0c8578cdd0f622fba857c5e3215d36c66d889d499bb1fec36a91628da71b4c2e28cdc85af0c9c84582d6a327006400d8324a32314442ae518f861e088c8c3518d9b6e462c73fce7f1575462e37e8f22a2f71c7c88a50f9834245ec5094851864643e204fc09f10a1384e3c68e12a077129481d513b8e9644ea5dfc8051e762efc1de4f7d86a204140818f7c933333a44cc4c1fa1ea307a42bc1c110ad45960109164a0b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32b2463c643003d1d2632486790a1a01e2324c67d058a19e2321c7fd0f761edc5d183b5197a144457c86490c862f542e181da822f1fa43a4401f81321e1c220860b118e1fc400f81170f45231e04c84410c16068430587870fd22a943f18987118e2afc29a8d7c888311048084ded924625944d18abc9b57010401e859c88831a940c141e184aa0a220c1c1e11a3e02646d581a10c1207843c387fb0f761edc64089290306175c27a80190036110465a4b8d8ca62e32173c2e7071936ae58981e09b27194432989409afb40bc2ec4d4d846607fc142455d89c61384287855c99bf0da46a64cd1a2b628520f0c1e1202131a65338a6d14622f8c53545b18b62421466f90868b631ebc4ff45ad940201bc4e7458980d20af20f0c0990f0e078437f85b10b5a0dac2c48c6899431bc449d8ca098d33a6c04c45b181321e1c2d88c690bc61834087859908fa388453e8a8522761a1a634d0cd0b2d26266f88a4892bf138421d8796923329ac53f8a37187a271a2d8c5b1208e4302473c6f118a916c60f0809906d2353436c85b106d5237e3df8515197923665138ff514411b3636389fa8b6302641b48d4d0db21e1c89885898bc638821b5ca7d14ee29bc5428a3b12762a0a0f0c1e106d635120f0c1e10ca619443bf8989013216c4473816715a63a64304858909ea02fc03a80f086d707843298651131202643c38aad11b2178c46f86cd06d6257c6c980f31c4227f44f28a3b13960114067811c8d9b1e1c3288653155a059c46c86090efe042c6c980bf18d21b3409c8e9919de233c70548df81321e1c0f086510ca62ab446c86090bc626243678e9912323a643df8cef07221a040ff8e21065627f246ec7ad1f6d236679e859683c302643c387810646262446f8dab0b6203b474d860d03c223646be8dec91b30c8c190891511b224cc66888dc9d3716b48a24dab91be02643c3878106460c846d58e458bc638848604e419ee62a0a710d0531c1b31bc8104ded88ce203e40787bf1b8b13c465e4dab8f0e2ab42c98d4f887a174246fc0990f0e1e0419189890d9e353c2d885ad01da237c8a2860d03c2119c6becaff076a3712233c6790f7e119c65e48df80a21b3c1918321127200fc499893d011e237c1e982bd1a6e1e7c5a84d4f8d9e1e1c3c083230642353c3d18aad06d203b46be860d03c2043c2cc84370cf22bfc3da8dc49afb164c2cb843d014e176267dc2e305113386289847a98b716b4586c6d90f451e4623386788ef3351c3b942d78fea2e8a04cc0990f221a9416b41a3a1561eb484740998f220b5c04c877921c6026468f81a289d313a427d8b0c83471e4416b809903461de61d88c3e8347068c3c882d701320ec469290c119c2068c04c879105ae0ec46928779002e0c6c5be8d1721a207bc6a983c71b55068e670879105ae026418d83b119f6316c0d18d7c9b57179c6d041a399c233ec32c879105ae02641d8831b06be3f441a282212196440c8af85e31b0a068c6a390331aa6414c1e387cc99f71e4416b809907620c6c67d81671dce1e048658f09056e1ee43ca834299f71e4416b80990762338418d8cfb1afb35f40af90d104560b145be477994d21de45364da1a0a61f326bec31b21960e3403b80730ee63f9a67dc79105ae0ec418d8fd104422f148658b7d0a2614340b285d1155e366c30f4ce18f220b5c4c48098994331544e94bc5875e01e40af90ca95ab3dcc4d849ab86360ebc6248345044e038403c498991e608761d88b7d15fe1c2c386815f13562d34784829b15aa0fe204cc79105ae0264479821d21c51d5e3d68a54843b02643c882d7043a23cc5118a7d0eae2624829475794d2338453e452b880e102c1c8862b0eae1efa10ec79105ae0264295821c961f0e74748452b931223cc2959053150914ae479913a843b02643c882d7043a23cc439444ba1c219e210ec21d1941106e785829c843b1e4416b809911e62a84295844b01321e4416b8bc519c22794180896f125a28ec62a8759043a272c84781c30c4a31447bb841a843b0c043ac853d18aa1bbc36685c521c22c3c33c868109ca0b0c15b821d0ca23b9c01d4b578dde18ac3df839116ad14ae04c879105ae23cc2954c51879e0be4205452b8a5633844fe4bc593122a147e78bf50f9914ae550852a905b152c5e2452b8f220b5c04c844b105a23cc67086cf14763a6c2e2877b131214aa5e2cb930eb120b64798bc517a22fac2ed81c3019e095c32d8b33105a04825e2cce1139514ae29584450ad20304628452b809a3bb4272852b178a1572650c7910f9e0b5a411c82317c20124105826498a30da402681a30b8a174c7bc8144905b012c416845a96cf37b408f4b33891a1a1a4c3c61107e21f8a225c0990f220b5c522844b166628645208ce1130d2cce38d898791e6292a483c1ed04a923ce3f48cac88972624524409996660264225897b127e23ec4fb89ef13da27cc4f489f513f627f472085e718f61cb2225cb330132112c53b8a7114423ecc89f8c6e8897112c04c8873a04228a23dec5dd096b06fc317444b896a2ccc04c8873121e263c4a98a53149e296452b871b0896152c5fe86fb0dfa1d6417c887f0bda17ac54687bd172521fe483863288972ccc4398a5714a6026452c871b096a112c55989d68897293c52c8a2d11e6178c52b8a530e36261c0e085dd073e) (q (ReplayFast.packedGroup 6 0x7c3c28b131c4a005468980410076257c2e2866496271cfc047849b1afd203e045801f1e163f444078e951626004a74ac01f0d821ad40458e950d222a9274ac0f11fa2007c0458f0b0f0a3a5400a8eff0112379c498801d0e223e6448a4fd1803e022c7858b1300213c2e1f78ad6901f203c0098e95803e022c589c73d154924660af8d5103be0502407c0f10116007c3c286430caa193c77b801d1272010401f808f0122379c33687111f3240d447246439a2616144a88ad70029161639e84a30d4d03c604585fb0c85022e00f808b101e195432b80f102ca06bc6bc40f196261a9400f80f10d82203c32785851fce059c32b877f01163f446c282e7003e1b04407864f1fce1a4c361808b0bc61e141d88cbd1d2a3a641e38af91a8a1e6c2cc810b186a35143e689191c1d3a5600f86c1101e193c7f381670efe3c2c34986c30116178c3c28e99213a1edc3cd859902163a5461a8a4a9d2b3fd47078d6512333a5448c4ff591b21eb448c4585811617e400f880f0efe16140b3801105ce1ff465e8e8995f23a622c2c6570caa43fc77b40f1803e203c32786570caa1dfc04587851d123fd435085370082305430f81670b1a161417380bf0f520e4419f818901e20da484c4ff5803e203c32b86550efe022c7d980970122059c7e8c3f908353a2600f880f0cae195404585f70bf23a242548fb39f66021c6be866c9f673ecc60a866d011e0b945bd4fb38f260ba47d94e89803e1e142df87fd0f4535e6049808d0646106a407cb13101d20c629b853b0d4d203e00f8479003e1e146bc8831101e024c04687471fea3f447444ff59062203c00f87851af2023474d8fd1887a39c27dfcbd5148d390e2be8a56901f007c04587851af21e047e890e9205a402430f8e852076390c407838b1fea32f2407c01f0f0a35e42e7880f0886144c7df50098ffa1eec65e8fe91feb13c42eb4fd18f0a344c7e88ba50ffa10f43dd8fe90bad390e17282e91c853f4630f8e851749106e20d838e9f9b0b9417486a89063022c00f8785012e402429b853b0d4e1b0c418408b8c86022a4e1ca5115a2270a5efcbdf13f53d768a18a5697bf292453a89e317be28e26b2cd651491384622a8bd1137135a66b48a3c9c1728e438a8a369b53384453b408b9626022a692c489156125465d28087157e1aa2045c9510116349400f4d7d85de1d1a692c7850f020e0c2e9408b9626022a689c03f00821ab25ebc5d10ba605945d2843d0081022e352808a97ab29ac53f8fd114e52a462518a9095df0c6c577495195a6007c32a86570c9e41547f386c3206911e61908fcc829300540098daa8117007c0458ad30ba61e140a484678caa195c6d541498f0a1e041908e85205d022e00f8d7d0116195432b8ad30121022e6be801f0f0a025c04a81490d82022c29785390466127c2338ad30baa02444a88bd708f2144c5be90850f5a3edc1a741499afa05242eac097012a43742e84149803e35f4569846710a2024423b8bd51b5214c446f85d502920ec46928e0a8293025468b81df1aa2344c361869f00a63d743dd879b0f3a05247fa4d138f0a14e41258d750722344c4fe89e518c629da5eacad31afa0244233801f12a22f546be809515a6007c42880910226426c4a8805308ce42bc34d85350baa057c6a881df1eba411c3dd4f5d87660e047ae50af9afa2b4c00f809112a2119c7218d750722344c5258a3b13fa27945ef8a76a137007c5698d7d0122254423387850a7235d41c883b12133344c842ca8513fa2a0c4f28ed714ed3a6e35686a705da1d1a6bec4671d3635f482ac01f0cae195456985d1201a3f9c02088cf17ad411e3cd81411fe938ce7198a6e9afb007c3c290470d8235f2239c6a9049e07d42398c14a08f3a6c233805315a6007c3c2878115ca174c6be831b0f36057c7bc879d01de05147fa4e95986a1c5474a4ff5931213443d68c349d37007c3618e9b1fea195432b903595a6174480680410076233c26f4ff5803e1b0c3c28d7d8f0217442e98d7d10a13a6e233801f1d362b4c7f3c6570caa3bdc499801d1272236c47888e49d373a6c00f4fd1925628da74dc6c30f0a2b4c0d085d10ba635f621e8165174b1ab43a086a683431b0c3c284a912a20682233c01f0f0a193c35a8467171a1e041918dab1d0a1ab43538d7d174a093429a87469953006c8064467803e1ad4327878508ce1744404c5350a621a9a29cc6a90a721ab23bbce9b195219e2326c64f1e2e2b4c2e985d102be3ec43a44467803e119c35a864f0897174c0af8aff0895119e00f86b50f0a193c56985d302be2bfc33d867908ce406489986ac834312a401f86ac803f193400f85fb0341193600f864d0bee068632181a08c9b007c3bb801f1012007c64b801f0c9a1ff45d04bd58762382a36fc4f10a29193636f801f0c9a2f5400f86df0ffa1edc6b086ef208e29dc4fe8c7513c919362df87fd0f760ed465e85550c993f3e3288653011d3ece5bd808e9eef32dc773c64708c602425bdc32316f53a6e33e8ddf12b63a6a36fc01f0dbe1dda761ca51146629c47b189dc89a313445394e9b86420e1a36fc6df192e007a705c31b169e0e1c0af81670ee643426f8cdf114b1231e569829b052e440c04746df803e1ddc00f8809118e178c7108fc48b87170c7b786df0f452f565ea801e9be32b444e54bd58ffa) (ReplayFast.packedGroup 6 0x15bc2e580e3097f2bfc3df8dc511bd01b630781a100161b94036901d015e434449a866b21f101b60d0800b0dca095c2fd87890c22183c81d85e3097e43e46f380111dfe24c400e8915118a224c018854b191e319437890f71cbe21ec3ad87531cf218cc10887cb0e2e01b455c44bf80161e24308860f207617ec25f808f02ce4154601856e897f002c2fd83ef21ee0684372824d0e7e095c6ca85e30f1210b432a866b08fa10f42eb8d150ade1e0446f85cb070a1bbc08a82f105e60c2438784f90f4e12fc53a8a33177a299a3d3ca27143e2ef450b44bf9a022eb42b084c51d4a0e7c25f8a6b146e2ef453f44bf8cbe1abc41988271132011c22c84bf1c86152c3e744c593e627ec5de89ea83431e240d08589098a417a2c4c64f08d22e343d38780898b06843c4860f0c2237e42399019174a19540548e99011e131460a41a18f12068478585890e661f9c1f8886f982a1fd62e88ad30f4516163c486550b0916260d087890fba162478585d30ba22b4c0b290dd0f4613d43f68af88f471e243d147dd8c9e2e34324878122061e9e1918d128b130684785878900162b942b785d30aea174456990f70fde172c0b2813d027643742c487a39012195c31d45898f1211cc6f38e5f0b1243b21d6c1cd198506863c4860f0c2211cc11481a10e661fac1d642298bf6184430787890016193c324867d066a2e9487b822921f22bec3d0c24d1dc106860d086758fde2e8a0d0c5fb001615bc2ba85cb027a002c2fd85cb21ee1e24307861108e617ec2ba80db027606841d687dd0e8219d20d0cd950bc61e243ea8c150596023c32a90090d52237c12686ef007f3ef401f8a21144a274476b89e8807f14740d0803e8b0f29ac51b8bdb13c114765198a6717b627720d0c5610342045c47b897713c227347528b7f073e140c2f088bf073a207a08bc301177a31d44f5403f85de0fcc01f81a1022e083464743f394d6319451b42ef94663194533403f83422ca401f41a193e631d44ed403f807e045e63289d2807f0c04680862d0c5e31545de851d0a9206ec0e0894b1579002e3c1800b0b723e5c177400b8f06002c3058b5b022e35ba016d0c30ba1002e17787f50f0600b4005864f0d6a1e04479803f08d20cd457985d3203240bc05e86ad0126068443743358c1e1844817403f8cfa0cd40f88575016e0c92005c58720be00b42c3800b007e3aec17787f50f06183c3089019174a3a1c7ab90df00ea1e7c82e873f07e500fe2c3905f005a161c00587a105de11e475d860f0c22406474c803e80171e74005403f8f061e8c5d287d50caa00fc33647a18b0e00b43cf800a8b0f161c2b7474f849a19b22c3c587005a1e7c61845b59c4a026c6438c0516bd0fce82387df0fc218441f982eb127225422c3c2ef0f0616d43f885870d761ccc4c383ac8b6b16d42b7802d0f3e2b922dac02d0b6a15ba33accd321dd16d6308860f05de11e42da87f50f0616f43cf87a1075a1cfc0088aa2875b342460a41f786363f841d682b7071900b617787830cea00b432786b508d21e047ab80bd1a2607dc29c90190d5900b63a786751d760bbc46d87a70b7a00b423c900d1532406461e47a78f061fa43d34c3d85de11e475d87f50f063a64551873f07de023c669879b1afd2f7668887e695e71cf48034aa98caa12a246dc7830fe2373233ac6750e9d203e0e08e908e9f1fa4618467585de1fd43c184790cea193c35a874f0f022bbc3d285bd0646377c75c87f10faa0144770863b0c2209342c4467585de236c3078611155219d44074aa9a1b2236c01686110c1e0bbc3c18af300221cfc1f78aa895e70bbc23c87f51fea2a8e308860f0bc643e4643809b1dfe30f449849398cda195480248db85de236c3998aa291b743fc1778479005a1fd48928aef15e6195477b8bdd12720074472893d1966236a892c7e9224944a632a8090a24b0bbc7858783208e261c6e08fff15a6379c00a8bb11cbe245476b801ca1ff0bbc3c186c30fd21e9286cc5bd0add3c3e86c8e60987b30f400e4e97a0ee1d4c3aa829320063b5c74b89da8abb3c3c2ae50f98c1e184400a42ef8fd20bba870ca7b19b2277a86dc011002a00ea86cc1df030a15c267dc011002a00723a0c5890e8233ea427c84f11810bbe177860f15c93dbe2de8f6ea15f0d7c88942ef8f060bbc89287450fbe184485780112131434605480ae85df1e0c17787e107de30c2177c2ef215f16f4842c00b0add0bbe17482ef210a426284dcc530715426644487bb0016314c2ba508596f630c2586c5b9161941568588574a08f183c5b547f58fea0b5c560480f8d76203a817c4a917494026404843d174903c600f8785011603c43f4898681e3022c00f878501e21aec3f886750b0e203e3998c1481e3022c00f8785101e182c30780f10d8240ec804902ea077006c00984a90e7e096a817c08b101e007c07886c10d6a183c7fa902ea06b274c10789eaa05f00542758de712620074816cbe3122903c6045880f0c1e007c3c2847301e240260088ff587de3f9e3f482309fa30d844b344738cae0c840098fff0e7e11ca078c08b101e183c00f878501e2193c6898ba515de005457d84370d523a561268dde81e3022c407860f01e2007c3c28e950fd23f441f782309fa3005477f8c151bce24c400e8d130e223e6477b4e958116203c307860b0bc6))) (q (ReplayFast.packedGroup 6 0x8a6811821903fa08cc3ae90b283f32bfc03c87bf058619ea09dcebb070902a601f8ae5001612fc2e985d100da2b4c0af816521ba252c47282290fa60df43c087bf01521bbc57f90f70aea15bc34b86db0cb239ac0fc813d02760af454c8fbd0bf61c4c3824229a1ba0e1c65e84ef014a08a471248e587021f6c3df44bf807e053425f455f8f1644c42ce85a5014d12fe81c80970abe00fc2e88cef0126174c036800b0aea15bc5e480c1030202d41f788c71aa603a42d2813d0276239425f8aff1f9e023c33f867904321b8a472c3ef0126025c36d86970e0a239438887410d0e2a647ae8ec30bf61bc47e348e58fce1df469881a48e0b28d453c8a6914f629c43788c8f0a962ef487081ff0e09238604e891f12c228d453c8a6914f629c42a586f118ca39e4771875b0c6621ec38b88d783762e4a01fd039007d230687b85750ade41bc2e580e301b61d24328865311ae24f469e88e0917b183c0af81890bae0b9c87c84f48bf729e452a8a371ec62782232c32100260a6c7ff8386807f002c30585fb007e11947fb90670b9622f4222806d1f9522f687b857520de038c06d84cb15fe194432987bf19024442232c03f0bf63654305806d00163d143ec87d1171a11946fc84691d32245400e894512422392232c5750ade172c07180db15fe12fc46f894b011e173c20d403f807e184403684651eae0bbc3d187d110df1edc3dd88890fbb345c76d47a398ee1a6647a912b1b21119601f85fb0c1601b400582ef070b43dc8598feb1a7a1a5a177c7ef158100fe005806d0c1617ec01f87d10d2243dc2ba80c103f71eec1c881a5865a3faa01fc00b00da11940d2877f03f600fc21d865905360e1c1c881f91d0e13e405484450c1617ec30785e30ac2354c5a08b1f0faa44241798fa11f52027434b8b1d0656103419680c11caa05cc2b885cb022a0354426884b103e22f410885e105de29d201fc06d034a07ec165800b08ca17ec30586110c1e178c2ba856f0182172c09e813b21ee1b6c01f87e117461edc38887410dde2a6201fc7ef007d07ee308860f21f2004c32c403fa1ee1dfc36d8feb065a0cbc1c881ff0f7e0e1c37781fb0d1e00fa0d2c06d08ca0e143ea81a50d232d043dd41a580da0694232c6110c1e182c82483ef1ffe029471280111b3e24c21c2c1a51eae057c6fc8e99088a01b43c0894b19620e1487c84650dde1c3c16082f10466197c5388a75156a29ca114c9310026367a0d2c06d0c16183c25685fb00161e042ba856f0dfe172c4a580e321f2110c2e784f103e601e2036c06d034a1a4411487890c16193c3c085d10ba641d44bb80bd17923a1485d42298f12193c3c0860b171a0c8c6d5846904521f72348c1a500da1a447a187890c9e1e0430585d10ba622e47d381a7017a384c39c87a28d2308a4348428f8f122bca0d2c28f00da182c3c485d10ba63aec5e48da3034a119c59b8597094a01042d28781063a3ae2147c06d051e182c3c486910e7a2b4c23387890ba62f5c0b284728d23182c7858ad910dd0a3e036860b0f1217442e98ebb04520a3c34c90bb18490a3e30586908453182c2e985d11e16261a036c2291dba2a8c327828f045201b43c4800b1fee1744460880919dd2a8e1148edd001608a403685d11d7643dc2e88ebb0ba61e2464c8ae50fde15d45e4913d016a025403b84f50036195465a4a999d2e3ef2147c28f0e721e243278781045201b400585d10ba602f47d38bc90fce25dc0468edd153125de00d81f120c6143433f48c18ba643dc5e48159099522e62e88097012633bc5e4428fa07208a476e828e8d231e247d387e6851f002c11485d11d7643dc2e9806d0f122b942ba87ef184a3e9c05a913d012a1f9c03b869119ee13d2114d03912ee08a4147483d8f121cfc12686a9155219b2114c7890c1e184481d864f045211a419a428f92ee1e243078611207620f432a828f0bf618443078eff12623054008801d122a152c551428f801617ec03690670b96183c41e8655095225dc3c486112076178c2b0873f011e345433680ad01b608cc1268575088a11d449a84f90f7e0e447fe8fa915220a3c84b834e851f39440198c3d18ca152c2608b831d5e39e431985e1117223046438ab100ca0a3c15881ea990f1d6c8b2900316fe289261eca171ec2274a548c75d143d20f64bb86110c1e01b43c48335174a402421b883c92ef002c2fd87890c1e184481d806d152243e477f89310022007448a854b154625dc86890f70aea23848378ea509ea0e44601c50d0f7d2a8e30786110e221f547718f451bcd2a463c4860f0c2240ec2fd806d00162a4432a864f21a2416c0478c030ae92a463c4860f0c2240ec2fd806d0016419c3c08a910cd61b9454c837b016e02f482a4a99803211a487b83249523401421b843d107925de3c4860f0c2202220fbc0df03ed24e632a8a91002901b664d806c8343195422185d70d3e0e14178406d83421e2403689390c9e2e343c4878106463c2c2e885d30c76059400a8976927301b482f8938930f2b4c0b290dd12ed24e649c806d034217442e98ad312ef1e244a589050cae1a4488887e70a1a3e524a5c32106f524e60368f0b0caa2a4400a88db82ca174a036c7890c1e184481d806d0c9e1e0419188db21f20dea46dc78900da193c3c08323001617ec308860f2076365404784690aea) (q (ReplayFast.packedGroup 6 0x41a428e8be3206a323a06ac0d50f121f4465686da81ab1844307860b01aa40ec1908ae70db503561f78d950016182c30785e3034202bc662807709f2145436f85cf0952023c7b5832311d20b9417383910f020354240c09d0d2e3fac7ec847b205231ec42780f30afe294c4878953145a295c88b8ab51906152c0078481055a31aa427cac9017d11ee5348a3117a6293a06ac64f1de208bc19180d482f728644dd8ff117cd03560568fef022a248423d80c1017e03cc06a85630afe3ea206ac17b01aa213c2f0447b88f6244419689eb17b227d249ecc691481248633480c1017e03cc2bf8a3d145a2b3c5284911865a1b32334c56708f70cb44f641a187de1f843da81a102ce33c20d0c3ef0fc21ed4005808f0cd22bfc48886db00ee07cc160882b08f6173c0d04669885a1bbc1f7800b0c160b2c2f18d1702be19a42eb838b09ce10f414682e50d621a5c5d6809d1fd63f64376911717ee409c2bf857d188e3b347e38a8d159624840818df510260e74102800f03d524862b380c11e8e062a488c6ef0c16002c2e383ef0c22178c57f80790dca1b6c84e8513053612fc2218113034211f4179827d04fe051c721875b1fe224442a590a7145924465188a6708aa4292213c427026a108a005d039001522e63c48d7e90fb0934290c04d05090b1e35e8522853f1ccc35e866c851f21f44bd417f8da234ea0b4cf45058d002e290800a807f34cc210400b807e05a4237817f053e002c235828e89ab0c7c1a2428fa1ae174c2e89059118105a601f800b15120a7c0bf814d1d423e6c2ba400b807e2444237829f21ae11140bf800b0ba605342b885d111722aac2d084d509a633bc89e809500e605a400b828f06de09547fe886d057a34e45bf90d2851f24440bf85d119de0a7c0a6828e8c931adc3278648922305fc2af803e91eb0d8c69a455f8ede3ae214fc03f0abe0a7c2378b7110cb2bfc5be429f8abe00fc14f846b08c2111418d817f029a2df42e887631f721bbc27a87a31a5a030432f8d4090570fbc893476b918e2b1a14fc00b02fe157c3b5803f15120c6c1938375096215842e9814d07622df475085750ba2059469986ef213a0aec16280c109ce0a8c1c38c7907de095c86e829f1a8226942da866103c6084c432886b10ee20ac025881d14ae30444e4481d8e262bdc14886ec8ed70c6c48286570caa16d65be85d11fae1434888455f82fe00fc2af846f0ba62b4c0af89108abf05fc2e8803f15a6174c0af891120ea403467785310ed60c8469685171f720a64222855f197a0e1c3df83c70dde197c7d48a7314ea246c4cd895d045329c464e8713166505fe0bf85b504511a6632789048b6b182c01f8e4f0b7611bc7eb8b710c22183c7fb8e3d15fe3f3c5be85b4845305fc01f846f0aea393c2dd8e6b0bae183c7a287d104521a6427a801916b91a663858698870b1adc5c889af03da23d2114c17f1e8a1f443ec803f08de15d472785bb1cd618443078b8d045243e4008894b083508a601f817f08de3fdc2ba80c11c9e16ec3058385045226921c2ca6d070a295a114c03f02fe3d143ec846f103a0b74172860b0aea393c2dd86110faa1f445c688f51fee03042f1800b0f9e0dbc490893d0452312c800492188de15d40608e4f0b762482114d1170e2608a249ecad5138924863688283051207fc021832f13de30444d9481d96f6207247ac6b70c9e26bc74a8cc69183432468b870f19961e8a45ec1b91d2105fe01f817f0faa0b1a28fc51f06b520762b785750b7639ac84d42c791121edc3dd821f058e1c3a15cc29b057d05fe308860f02fe0ae487c801105df004c5af87b112290ae601f82b905de0c7c7eb80df08d63d5c0ae80790f4743241e08c1285df0ae40bf8611007e222483387d105de11847ab84d30986023c5e187a285df00fc15c817f05de182c89747058a0613f431645fb8d8a093458986570d510afe24d8442857305fc01f85fb189a1c14222846b21ae3d5c2b8815d09a6135403c860b00160bbc1b78fa11f5221b432f86ef0f7e1edc1c882bf05860ae43ec8c6305e20a2c119881d136121b611689c28e0b0064307857520de13d4286869985de199664087be8bf705fc30885fb0d323d5a32cc8f5225517ee01f857512220624895455f80ea11ac488417f8c22183c30585e3007e05fc87c8011002638946f3801d122a1bc46c5855f0ec619922afc4450c22183c00890f9007e252c2ba891100ea22f225fc9050537195432b808e82ff05fc305803f163e2df43df8391197a0ed423589110aea3134060832d13e627bc4d988fd13d10a5e362828282ff0fbc305803f0962002c2b086ef1a2e05fc193876306362d0c6a983b1169a222469982970536059c3e88079011e1e0427c842d0caa303c06089a51a82198425f81ff04ae31e225fc29f0cbe198422c889d10da0df452b837d14da0e164e488fd144d0df63898ab50eaa0aa44ce429f94d23254529822991fa288a0bfc6110c1e00fc0bf821f09ea32f474c8465011d087e235850d15da175a0bfc01908c2244209dce791d1d01b675d8574807f00fc76e806c815329545508a3680db40e4036803f0ba202ac2e9855f007e053400584bf007e174c2e8806d015202c409d88c121ae41d46778571012a335c2e5850b0ef61df47bc81f900e605740bf829f1f621a5c114821f2029) (ReplayFast.packedGroup 6 0x23c2b4816706462a2a21dc8a1115220848bf81950e6237d21c2ca6911662ada19ac00b0bc63404305890b147a3ccc52241f385960c9480986d31a0207cc523892312ca29ac52a8a2514e629e450786731d020e4c26c832c83e734040f98ceb191e2dfc19a8953140a286c6458de8866b3b342bf90a91d021d9a192cd0105960c245248969124e29b452b8a7f144e27ec53a8a7b1d0236dc58a86af17322f82184cd01061227b44fc893f11f627cc47186c713d227dc4fa89ef1dde1a246fd8b330d0e31ec247857f05fe2e4c7cf8be102022ac2184c3751a021f0c1848a47124629ac5398e81231636dc47c43099a0207cc13e891b14a23ccc538427f91662ad213ec6f116fe1abc37b8ce9089e06945298a4f222e286c6418ee318f6150c5f0889f0921069664782090de233a437b86af16fe0dd4766857d0afe322c3e78e81083e2f840808877115638741488717034907ce4a78a41147a28645218a4516fe1c4c5ce417382e61cfc3c4809d0016182c308860f0bc607cc35b89af0c9e08cc126824f174a0db458983850f02131c26180b701760d3c0a29089204907ce0f9901284df1ec450841f38bc6340439f81f304fe1b4c165827d1246259452a8a2514e6283c3398e810afa0e4c10482111b6e2f8455d826f065a2a340648d2484fb0b2c13e86c5049a19b423e857d05731ec4502427d84fa246c4ae8a0b1442277463d826f1bba381474887171bb109f664787b112e907ce165890b129e29045238a1913da290c501827d0d5e09bc317880f0c5905ce04e81730f12184430786b708e62c4c191869882e7002c39f809d0962182c16585e31a0205cc5248969124e29b453f8a2713f629d47218db71d021abc23e910504020a844f141738016178c3058d010e7e02740b9827d04fe07cc52a89f914e615f423e820113c20a86362874e8403083c65c85630cc507ce00585e30c1609f42ee83ef0e7e1e24308860f03e611cc58980ad16f60b94336847d040215f47d442018afa0ae20f9c00b0bc6182c13e85dd0bb61e2439f84b10d8a07cc7d48b7f173615fc2be895d13ea2774801856901e611f45f58823018203241008167064602fa100c25b053643c4358842d04662ac4100826083e71b1400585e30c1609f41f787890e7e11142b181f3054212fc0b382e707220cb436389e919b22732150c563004e1774165860b0bc618ac2a184bf015a059c173839121423b342bf8b8f2102323c082918084ff293c05486c5049a15f423e866c84fb1cfc3c484b11216253c51e8a4713da290c5bf8ed710f6323c1048b8f13aa11642fd8979112905ce00585e30c1634041f787890e7e0274308860f20a209f42398b13015a2dec172866d08fa09fc150862f02e615f452a41738ace15f40b982b992a627bc528841f191d0a864ac8a6b14ce27cc6538c8e84ff15f451e427d813a1e2439f83ef0016414422281f30bc634043628989015218bc38284bf04fa059c17383911f5509f6005860b0bc612fc056816705ce0e44334827d02e624fc4fa89cd191e113c25d427d8cd20cac06080bf01e615fc4a98c8b14a107ce3bf83230642023c24d82b90d62173c27882e5197a0e2a054ca6b14ce27cc76b89da813b182c2f1809d01523baa06aca3917b229d2054c60f0c161e24308873f013a035405487d905d6068435c864f0f763bc43c08fe9095210f42eb41a18f761f743db40d58e7e183c30587890c2240ec41e80d50c9e1a9c80c8dde81ab182c307883d0f12184439f809d0016178c06a80530b8e1e0432a84a90cda08cc1b681f31cc206820f9c1df030e44aa0d0cbdf09a221b437881a081ab183c30587890c2240ec3bf833500320c92054c60f0c161e24308903b013a02a439c864f09961e0403a8325003202f461940a98c1e182c3c4861120761cfc04e800b0dca093405480d5049a1e0414d86550f7e320427a85d702ba0f141848d5681ab1b94126873f0bc61bbc68b8f2901aa0bc415d82a081ab1b942e382f304fa09fc73087a710da4094262865f0726453c19685631c2102a63bf86b1095210f400c85d70cb2433a04ec2cb0c16178c00580d50e221f5439f83750f7632b41c88cbd22de13e449e809d0d2e3fac05486891d921a1c814800f16521abc63d8be110ee22ac1488b2d034b1bb428f865e81ab182c2f1800b01aa1e243e887bb0f6e0e441da86ef15fe069434b88e1013a3fac71c8fd919ea0cac8148c8b0cbd0356005860b0c1e178c28a80d50032059c1918e9909ea0b9c27c83910901035628a80d503e6182c28a860f07de1f846ca800b0c22178c3bf8fcf127a027434b8feb1fb233d4470902918f612b465e87b50876237c36f85cf15ea023a21dc43b08ed12b659486af0dee2f84455887706ea1efc23286ef011e197c3308bd9085a08245168a3909d220720f9c4ad0bae42c43c084e707de07cc30582cb0bc60c8404784f1197a01e4662870f071605bc377867d051a1a5c0ff8bad1fd63f6423d8d0106560cbc376839d0182445c0c58bf7036639b46838ecd157912b6305860f095a002c2e7815f0f020c841bf808f0f7e110c57f8ce08a2b03541f7860f0c16145400c8b7b09520b9433645158c1e182c308903b01aa20f402983ef0016171c6ca85e3011e0a6c45c86a92012406411985d7022624643bb88df09a22f7c37781a19ad2)))) (q (q (ReplayFast.packedGroup 6 0x27630580090c1e027423d84d18016147c82b87b109a1147e50c8a03148636c44f6447b8f1203ae1f78312813b1afc41e4009801203ac00580f1202611ec005800901e2007c30585e30a3e29ac52a8a25013a19a47e88da68cd3283c512878313f219a44f09169175e271a04ec60b0016007c3078a37013a27841808f9d177919a61808393080e0f1c7f3451f8012002c00f860b01e211ec28f85e30a2a3f443d890248cb30abc21845fb9d22336228fc5150f62279c50586f10a3e25d4330451f940a1e0c2f18c4b175e26d228acaeb0f6213a65f18a0a88f7002c00480f1081d03ae005801f0f06184430786b50c9e25447f3409d8d8620f2004c60b0012027400585e301d611ec529890f131e254c51e8a4f14aa295c88b8a1b190613645168a5314aa254c487865b2002317c11286d109d21114382842f0cfa370c0568fce89d315a40608c1d0571136663d854b1bca3a3424284d888f70274075865b00120c9c00582cb0bc611ec5238965134629ac51284e914f111ee075865b00120274193800b0596178c23d8a49134e25a45368a2714f613a658a857f0afa2f4c63d848d098f312c0828103151a212444b80d30ad21c1422d447b8c16002426385e31a022d24075809d059611ec13fc57d0afe2d2413f84b1064e29a451190ad18f6132c2a187171bb21d644ef82f3044a1b441ae8742899715fc081810518963b342be8a8d107e212445180d309262e3c2b4447b9d9a15f42bf869708f6041413f839998f628d46f2848309ce1bd41cc44c78012002c2f18a450e261a1c232c48f091a262c4858bee81d7182c004800b0bc634040758a53121e28f45278a5514ae445c50d8a511f52090649d8c7b19063b8c6fd86f1089e150c3aa849105fe395a075c00b0bc60024680809d064e0b2c12d8b490afa15fc76680eb14fe29ac5128a7914e631ec58a8db7040f123408281030482100437e82070cc103ae004860b0bc602742be847d017e131c1378a750c22183c1f7831b07622d345be846510561eec0b386ef178a1f4400e866108be07fc07544c78012002c2f1809d064e096c2bf857d16923404263827f14e1131e004800b0c16178c04e832704b615fc2be847d169202fc6808c8f16fe07fc222844f098e1ec425fc4bf1419131e004809d076203ac3e887ba897f2c545a340eb87de0c6c307800b07622d3460e86ff06861efc0af80eb027a04e48c884dc84b729045238a191492291452186f1191e2dfc3898ab516c231543aa8f9f113a0bfc58440bf9a021a5c67a88e11fb22ca42be857f162a3f1c2468b468013027425f873f0f12002c30582cb0c22178c0048a4714fe29ac52a8a25141e31ec2be857f08fa03cc12d83c9215604141a782330d621dfc14d864f01b229cc05f8db7118201dc2628a37054227841158f1f1ec113165818483052a37b2004c09d097e09bc04e84bf0c160ae404e84bf0012130e3d889fe8013027425f80090bc61e2439f857d08fa3404308860f098a193c2618ba50cd61ac43c0873904660c7c497844309e2432437784c70eba132a273c54b09062ef426cc8d70c65132e5008bdb139d131e5488a08898b15fc2be847d1d9a2d2439f80bb18f61ec40bdc2cb14162a7c3788be316fe1bdc500844f0542273c25d8cd9041a040474840bb8f622822004c00b0bc6182c68087890c22183c5208a3d1432280c0048a430c9e130c515817b0f0202ec6c044c38c9e1adc5d2849b1e4d05ee327800b1406290439f87890c16184430785e30962152c2e3903b02f618cc0d9878121160c7c1a7894104661ac4770843d00a641bc0a0400992161bc45bf8705171e130c22c889d0afe253c48583c902060d3c7cf80088987319473c8bbd0bc20bfc72c44bf87de0c6c5a68167097d05ce246848f1e06090c5fb88950802461470b409d8c1605cc2f1809d14da295c53f8a2713f629ec2be857f0c16295c246848f0016249c4b489a714920b2c2f18ae3040a1bac3444205891e31ec5fb810308022a340f582051bea2aec240cf7b0c590276305809d090212b615c8a54890302740b9800b081e178c5a4857d1d9a34042408a2514f2283c254c48f091a2c62240c5e308e715fc21dc27f06cd103e8bc8a02813b182c0b985e31a02027447d88e313ee3cc44f74385891e105a04ec00b0bc6182c6808173013a291c5358a55144a29e4740857d0afe123c3058a5512ca248c0058a4706ea0b2c3e18335908620e4042917f032a176c509409d8016178c3058d01013a12c40b981f30cb60b2c19a838514a6243c4a98a4f222e286c55a8c8318f632b43e88b8d08763cd44de84730902150c316840f0c6511ce23e83ef085a11cc04780b9198202ec858839120023bb419586d1009a31740ff868e8903124445088a9112e20848c281bb0aca18cc6fa8b5718fd10ee2f18c7b171a03cc239843b0a86090c31686330eb20ab42ed840518d511ce216842f08e510ee25882cb092222844548243104203fc40943858016182c0b985e3013a12c40f983351a022d242be857f070a10ec23bc27f144510ee19a85e30afe15f45a48d0104fe3a042f1857f0afa3b345a48d01096232b43e8843b08ee150c38b8d07091218b4207c759055a10142ed840e88ef15fc21d85430e2e341c3ac8403069d10ee079857d1d9a2d241658b8d0876124c2168b8f08e7) (q (ReplayFast.packedGroup 6 0x3a0441a86871472216c2bd833502a622941e689e289933a4c5998ecd1692196c1658aa1162a1f3c262c5e910422a3444e91850aca18941568df489530b2c4cf8a7914d229ec4fb85e90bca3a042328a35066a277c23dcc551bb21bd474844659cee20b21ccc03b040e3b345a480a107de00241fe80bf05d22dec7e78d530e2215f46808f2f1a0229a453d89f717ee31ec53c8b4905960e6419a89df0633339c7488dd8817f32b41f780970fce1dec3be8ad30ed60ed43da83b3118e3ee43af867f011e07b488482190631028610383ef07fa00ec00582cb16923b34050871105d2354c05f814b162a0ef4225c9a314d629fc53989f90bd2463454643bd96923b340a5868915421a1c58a87cf0bd20ef44d3844a877b17a47668e93010a2a344358e930af63b345a48f7318be0c940b989f4864b323c8c691830425052e4cf8a7914e21bdc19240a19d9a2d241f7837507fa0b2c004800b0f861f9c3be8ad30ed60e4465e83b1076a0ecc2e988c709f21d7c0a580a1011e078c05f8325162a1f3c2f48a8d0f660ef4225ca7513f610a6740917c877b0b2c6418ab50af6100411988a505e20bcc777432594f229a453889f70bd217943578e81157902fe2bc80bf09620c92103c03b00160b2c5208a45040e28644868ff7148e0a5c52442078012081c153c7eb15c9081e00582070076290415385e5001629245018a45129e262c4858a470e260e565998b18870b17441bcc8cf1da5081e165800b0076291400483ef040e0c340058a4707de081c52487131ace28ac344837905d22dec7e783351fa90de61f7800b0fce3f543bd83358da2112a186ca45148e29243898a41129e262c52186f1173a197a153c00b00760b2c1868a19121a0a9a186c3350076002c522857905960ff418643358076002c522800907de081c5248a470e261a1c1f7820708ca2922183c48d0709081e39d87eb0fc900ee0048f0b1a2a00ec0bdcd6b13fd00ee3c4873f00122b5c1758f0b068e081c64c8335007605ea0a8cdb7054900ee2f285e9012e15e43c4873f05d600ec1e382cb060e02b40a842a59eca10a20a8c5e50bd22d247668f6521ea20d45468b9510b605441de834f054a301421d8be0854b0e5420382a506f110ee41a884d00c6176c2b38e3701a607945f44429a1ea2e4c55d8395080d0ef65088a0b1b6e2aec8c18ce2860f025c2bc87890e7e0bac1e386830596024c14d808f0d62078c81d847d096216041838035020603f47b290f5010a2a3441f8875104e01241a7824705f637d471b43478caa353c358417b866a081c2bc800915ae0bac1e38d1519321cfc7858789012e0ef400c80ad00761cfc5a48d01202615f423e857f020a31ec7668683059605ec1a783470f6229cc6db84c5146e132c15085430a4a441a0bdc17b141d0ef656b82eb0e7e1e2414d8aa70d610cd60048f0b2151081e0048f0b0016103a01dc64f19a900c635a864f17490026004860f0c2200ec0528eff0016183c30884eb0c16389400990f90022231444980310bc6081c00e8ed11cbe3a042bf857d02060414247848d066a026c7fb8de71b6e45f48ba4335801613ac7688e5f1efa041474087c316320f3c80b833522fa379a103d0f90c22183c0088013118a224c3058e250bc615fc081857d091e12340828ae1156a2452034c103091e12340828ae11b6e081c38f86888077002430786111dfe43e4308860f0022004c48a803b0f622d7a01dc6110c1e43e400880130082245401d8069003a0ef404d87ef1fee23bc1f48de71cbe322437887110ea631d45bf8f990a7a2ec42228931053f1b1426f406980d2004c0088041001613ac768829f0e66405c4988c151bce115435f90f0877b1844307860b1c4a002c27585e30afe041463d90f90022004c02089150f12231401883bd0e221f546568de70de21bdc77187550a860bfc4cc43bd8afe040c0098c151e36379c6478be30dee2dfc4988b8f0d8a12ec5d8436f8afa123458a857f040e131a186c30d14790d1e01c83930e623a2c00788411c350c4e01c84a914d10c3650182c79316242c845834f06a2090c0818105080215f2075c3951d21002630580eb14aa002433a82b881d7002448680090cea404c00480eb0bc60b2c1538ff70afe34042be8ecd16920b1c5358a7914e62c546db82070bba31842b342c7801203ac33a843a854f0ff40058a41148e29245228ff7052f1c4c52186f1191e2dfc3aa8ab516c20aa412c889b060503ae68a8008813b0d5c185824d052d0026307800b00121cec04e801f0f060d1c3f886bb05d60b845b1866d077a13245cb409d8012182c04e8523058e03ac189800b147a281450d8a531da227bc1c983c9179a2b344de82a7009a2fa41a7830d1a990c4e04e80eb0596178c18989231346289453c8a0f0afe0f240818a808627002c2f18009013a03ac3f58ed1081e0b1c258874b1a020d9c05d84c31a1e15f4246848f1d9a2d2416583131632279a189cc7b0f62282c37b86af00ca2aec45b8a8d0a9e24da163c0091da203ac004809d0a461cec30787eb077a0c3468784d081d7326c004409d801218443078789013a1acc3278951062502760048ed10f12002404e82c701d60dbc21489e71416407c4e78c7506561bbc1c88c3686df1e245e0830d049a11ec43e836f052d11ee39d894d045e0bc416287d90ee1) (ReplayFast.packedGroup 6 0x10c213ccd0b069e08cc60b409f82620fc40048c990076027c388873d01ab004405f409f80123264005809f082e11dc0048c99013e04c41f8803b0896002c20b83b10636171c01d86e504f20e343bc8c1d04f60d0a04fc0d5001604c41f883c70012326401d82a711b20d1c5368a75147227ec22a8b0320a215a410782110652176c204862b013e1302242cc8f20ed11de53a8a3908e71154581856903fe030460e40d581aa00ec09883f10897305400487f484f70d74060827a882f29045238a191492290c51586f1079a2f6c4ea43db8cae092c29c40d58016171c09883f10012326401d86e501aa0c6c1d883cd04f20e343bc8c1d068603041ae827b14ea388c51c427b927a26946a0831317c628b447e89b884f30c6c0af816703be3eb413c827b068a39848af43cd87620c6c5208a3d148e28645248a43191e07fc1cccc1d068603041ae88fd137503560048c99001604c41f883c700760a9c1a38a7f0dce03521a3c00b0076002464c8131078e0fc415383470ba50e0e2288abc868f059c1c183470baa3e8c048434787e23ffc00a8cdd205a24c2153c90b1316253c5208a3d09d6291c50c8a49148628ac4f685170de22dfc4148bbd08a62fdc5c9429f80260a9a149ce9317061154495882d09063ea2098c78900122b4c0988293171a1adc3278e5d066a344c2318776852704c43c480090fce2b4c64c803b11b6007204dc6c70525007639e871101362bec00a80131bce436c48a801d0de22dfc62a8753088a2ec429e829e82631e2400487e70e7a2b4c3888c99007604c45c688db054f193c04d8eff002a24c4817801d0a961ae46ec8bb082630024569803b11b602fa097c0330c6a31442a58e911d0227aa05fceff002a004c4988de7122a3e6400e403b8012002c01d801f0e7e2a9201dc009054e00ea058cbcb119e0de44c884da807702fc80980bf007600241a38d730fde02c43c58097025e29ac5078a79144a0f2456689e1069e0d4411980f3164e165c6a785d3095616bc26789c7059a389c20589f905e60a14112821718ee023a097c0bf00760d1c004812f0f620e64506412f9ae61fbc3c583c70fce1ec438880b10f16024c04b8a0d19062acc23e89cf164e164c79e810f025e04c43a043b394120f2450f439999060d4423e8544868f00ec3c580bf0126025c004800b15ae1cfc68a82eb068e00b42e98b270b2e3fcc23e84a10b9a0e64809840f0a2a3efa1ccc64f1dc21e0479390b720450c4e50b8be314410b8e2748a00807702fc01d84ac817f0b8c00482a706261f3c05f878b15a60e645c6808f220601dc3868cc487330fbc7a18711012e0024569878b1e16024c343847d164e164c5dc810f11b21b6c097813115661d044f087751942278a05fc00907320c4c1e6803b1e160a9c17187cf07de0b2c487898f12a629544f78a1b14ae445c34390011c0602fc1748b7b04fa29447e78335145a152c26c8e77090a0ab477e8e3508c909f63788be31dc611fc13e86251c3102fe1538a57073227bc52a8953131e0c4c1f780bf0fce3ea4528877d191e1dac6458f7085c70f3400483991e160a9c18983ef0076294c5348a2313ee1e2c7a1871105d20b8c5698a7914f60b2c0498e0307b62e340479093146a152c3a986ef220601bc1d982c90446277a1edca7b12c2267c48f8a71191e2dfc3578ee31bf6107c5f08543194a3a421e6c00b00120e6478582a7062600ec5208a3d148a291c4f68a1914921e2c3898ad30d0e11f459380f30e261a1c23e894f1316242c165809317722acc1a88a2b07a212145ca84651102215a1b7c5810d0a0d4a103c6f70d5e39fa050c4c5060d00ee00482a701420dbc01d8ff702f500ee1b78009054e404c01d820706de002415380a1079a0f6c5a18a2487b73b345a482cb01760d9c58a87131ace320c55a8e93166605442628472879b3b345a482cb001242a41e689a3141e29cc53c89f9231a2c54546810507b60d421e6c14d09850dbe004803b054e028410382cb07320c4c5118a1f1306251c4818a27144a01a43898d670cb62c546418b3308ee13142bf431387de1fbc1d587e30efa1daa034cb491d9a052c58a87cf0626268c53989f908963a042bf80690af90c4e7668b490e26359c55a8b331d260544152c4c5082d05467498c8f0de21bdc0f2875504b20aa41818ab911063a04433821282973b345a4899f14f229c44fb814b034902860509013007602840a882a5001202c41fe915506261ec41b781ff0ce60894869436f812e002484f8a92862715e401d82071d9a2d2432d82cb12fe42cc50784b10e262c5459984c5097e15fa152ca6914da28244cb891714d60c4c64141f396920a9454641518142404c01d800b040e028476683fd0596455458a83cd134629ac5078a731b6e45440f9836f0bd22a345a483c902a10dbe19389a31d9a2d241658c7b06dd07ce2bc8b151d9a2d24165844b03e50f36103800b007602841fe9155162a3b345a482cb19061c4c74983cd09520c9c26485e9010a21ac3d88a0b153e1bc41be44c98e263a4c6418ab516920c1a254c5790e263a4c6b38b151d9a2d2416581f30bd22a343d88a0b231a279a1e6c31314110e6618d83b10ed5028605083ef00120ff405f82e916f63f3c6a98711040e0dd401d82cb16923b341cc84a9166613244d38a6d13f617a42f286891542))) (q (ReplayFast.packedGroup 6 0x1d2c00e80b1005e288c0298068805f002c01c87cf173600ec004802f0a2e026c06a8e9301d629c44fa8d6719062ccc55a83cf028f2b8c0b940eb8e961bc45f1875505f20ef418440d585b61c4c0a5409ba1ea08a4040d0f51eca0dd464786f701360a5404085e9034a307a017c8db1bce029472f91890d5e1c4c740802e81631d2c5228a19061a014e3899114803b00ec0048789003a1fbc3f18b6b07d20fb4029409f9d221d62019c7191b9d007600e80091932404c0a380331ad502265ca8ab102061d82019c01d0066002401d8c990f122bcc04480d5028e0f2404f871102ea03ac854875d031a02c20bac18d026205d43ae80b19eca1ec4058417593e63a2c4ed4147803a051c4ff40898c9e1e2400880130112190c38886b7053d051e01d801d00121e245798b5f031a283c502894311fe282406a803302ea3d941a7814701d6273c11c809f0e2211ea0a3c34f1eca06344bf894311fe279c0988731139e08e411a8147188e386a0bac18d141e250c47f864f0f120f1c1e787e70e22051c07589cf18aa37642d686ef0dea1adc33c8e91088a4252075c64f0d723c1c07585d2828f06344a188ff13ce3a040988319139d04c632786b90ba6056457f866503f103ae0ac8afe81ab002c00e840e813f1e240048bdc806700740048c992026002c00e80090f122bcc64c803b0066103c029818d013e25944d18a6b14aa283c5128a73079236dc1a78c291eca08cc0548293146e02c402686c506ba0af2058ca250792259449189e1220e374c11c80ea81530f2441b8c4703e5027e261803b00121e245798053031a00cc193809f0e2233ac3788c8f16fe3b8c749803901761d5462a854305520be441f882110d222bc109835b03ce1bb204fc03b00121e2457980530fce33ac1e3818d007202ec15c809b991e0a543788ce90dee43d47b2802f15761c646238a8c8067002c004878915e600ec5d6840f01361c440198053031a1b4c04f8a0f144a0e4c7d586c50161027e2618e03013e1cc405440b182f62eb4701809f0e6202a45078c290ce644641a7804d03fe0bcc78e40a9817600e4675802f8de23b8c0178754813f0ecc1168039013e0f245074039807200d42c08952813f1bc477186af0eaa0b447484053802200541774033881e014c06a818d00660f241718a0e81371e2401d80091e721f9a019c40f127a014c01989eb1f4211544fa405386262892019c03321ea145452a8a0f17aa29cc51b9119090636dc17c81f2803b002464c87890076002c09883c707e20074656864f0fae02246638517013639741b68053013e295c56889c880a7014c2e38e6103be061456981130c81027e2e3836d013e02c487a80a9124625945358a5513c227e42c38f6517ee0d3c648823920f902c61b680530b8e286c5688351136e03cc6ce8e61028e035c0ef40a986ea43d405489f313d623ec4e68f6504f62f6a054c0a90e320be47a640a9a1ea014c3e7803301520c0459c8dd3081605d41ce81b3037639845468e5313722aec3798bda815343d44eb89d311ee3d945fb8a8d0e6237d455d84510ac9027e485898b129e290451e8a4714323fc451589ed13aa37644148bf717b61c6467386f31579026e35c864c803b04c41f88009193200ec04f809b0e7a004400e409b801600ec0048c9902620f1c1f8809f04f212c41ba80b10136269c4b4892714da289c53f8a7513c6112c28b86f71eca12a437b86af069e080411c863081370a3c0048c9902620fc404f80b1001600ec1e3827906ea026c19380a9133629cc48d8a2113ba3d9462a827b9ba61bcc37a843081530c9c1e383751d260f3428b849f0152248c4b28a6b144a27846fd8f6518aa1bf417a40a987620c6c6478ee316fe07fc29e8445183a0d0c66d8139027a137204dc009193204c41f8809f01620a3c1e38f5d01362574533891b144227744fa882919ce37641a78bf7054d026e1478009193204c41f8809f0162002c01d83c704f23d745a480a904f6026c8c48ecd068e3a047d58a2513c2441c1a7839d054f08e4748428f8012326409883f1013e02c4005803b078e09e41ba828f134e25a44938a6d14ae289c53f8a7513c61bdc7b28c47054e0c9c254c2f508ef1be420b42f5983e10c417a840688970fc47ff8cfa854f29fc3738fbc851f002464c813107e2027c058800b00760f1c13c84b106ea1a0c1478327054e379c528899b12ba29cc5338a2113ba400c28b91890e32374c0ba840b09960214314888f0eb61bd41d142a7851e0c9c0048c9902620fc404f80b1001600ec1e3827906ea0f341538923134629ac51289e11eca374c6db84310dfa105e14a8660854f127c1d8831b0f12323c5bf81ff088a30741a1837301b20a9a1e6c3f1078e0dd46048fff00223bfc00a8bb111263d9446289151ba636dc32c8c8e851f002464c813107e2027c058800b00760f1c13c828f01520f346f38a5112ba29cc48d8a2113ba27d428b8f6517ee1c64673907d069d0f361e3827b0a2e0d1c52a8fab144a27844fc8f6517ee0e7476388371bd90d1e5bf844515a6127c3c482a7854e195c5d486b0854f44a4323427b87e23ffc00880151cbe43ac5d840b18f1200ec004800b0d8a30542c2849f07b602c45c3427986ea242c4c58a4109d6291c50c8a4914861bc4647829504f20c9c1e689d50602374c66c81750a92) (q (ReplayFast.packedGroup 6 0x1eec2b785750dde0e4465e80c115f239c42eb8e9906fe0e0473585a51b0a24e4557865701aa07fc0fe824b153238cc71f80eb13a2083c6d440eb8b0e147438a811713c9035607580d5090903ae19589f481ab0cc471f40c7844e19ea008c0150022004c48a40bf966a33fc3a940bb8da23dda01dce03019500c618082391d3a102a015c7890e7e1f7a002c02b18860012015c7ed0009002e3278f268013322c1964005800a00243f48dc11a2200ac0058005003e002455287110fd22dac64c87830076004400990db006202fc36083848057002c002801f00122a943f48dc11a222bea002c02b000a02ec1e380c7191a2c9a063c0090a62174205dc02b000a00245788f42805b11142b5402b8012001401d878b018e344401d80051e8600243c5802b0e8a1f8c3f787110176031c00580d5005a174c59385971fa6058c0ac847d09421a8474285cd0c3603bc811813101d61ec47df40eb9412283c5088a0b1f32280206ac03b000a3d0c004878b00561d1406384a51e962cda063c011029102ee002803b00122b4c05d878b07e23ffc00a8daa8177002401d80051e861e2c015874511b623b457d8b26816324042b240a983ea0942044c907230d014e4198be1102e02240818ef2800b00240a6800480731ca414b401d885e15a2007c2b70539001600e800b000a003c523892312ca268c5358a55144a29fc53c8ed113f23a040528c9b141e405c3ae8be514e609148bb400f800a003c52b8c9b0571003e002801d00a6003c05d8367169200e48c4826f1da21ec44bf89e7202e130c701917d1415014e01d801d000a014c00787cf007202948c48b490e5202a451389831da2405c54689e9040e2882054c0a523122d2400580a90d122ccc5598c9b06ea269c4f18a8d15c62b8442c8351015a0f1c05889fb06360ec46a98b4d1a8e08da058ce8102a62292054cc9b134e02a44fd831b0762269c05489fb014a46245a4836f0dd61ba407e89c9016208f43428ae313c610d41ae844f0686089453a40b1820603f45ca884716921a3424684870af6100463d81eb01a6460426340a9814a46245a48e8106de1bac0548243069a166a054cb490d1a15ec1024053993629ea007c00b1492326c67c4005803a002c0078a47124625944d18a6b14aa289453c9189014a014c50783c9072a30141a78b19106e3d9405480050875029624787f880a70dd453c8a2514d61f0c02980a1848a0f3c1a74053a312268c4b288d4801f0074005800f0572014c01c80bb06ce01a63898e93162a2ccc55a8d67169246241228ae3151a15fc43384c50de2323c8c6837c80a7242c4c5894f148229145018a190e260e5404185e5058d003e3a5801d001600ec004800f121e263c4a98a3d149e286c88b8a531566275c6418ab50466091401780690a2e014c4f7831b076202841128c1d068603041ae89bd0386046c07c8a8d1bea159a050cc830e9629447d486f1191e2f8c227837d09220206453886a80a7286c3a5911714a6293c0058a3d005e317c55989d712a6263c487803b0012380c13e8e1b00a62942034c8db1c49014e0058a3d12a6263c487818d07a22fe4712835105e603e40cb89bd09b228b4368852115a6086431d402f85fe1bd43aa400f801e1d2c00e800b00a6196c5cd808100721f3c0178a2313061a5c3898aa116662ad458a8245098a09fa017c00b173602043e780690e262a8458a802e80d3002c5cd80810f9e0c9c1ba803b0012267c03491890a2e02840528f6501361bcc37a84311726101a052c3b106360f1c0588b4d02de07047ad8167214608947d640a1a312267c1d8831b064e0dd438c8a8d107e222c41380a1078e3d940528dd316720e8c15982fb17b60122052c9df044a0d0c568835d138902865a6815f10c902061d8831b1482291450c8ab51faa08941cc4053801e0c9c3a5801d0016096c3e780391692014c5118a210e262ad4122815080a7002c193874b04b6014c28b8b490f9e02046b3802f8e263a4c55a8b33190646247b98c5f048a0c1c546802f098902065a487cf07620c6c4cf8a712312323c04081ff078e0f3c60e8b4d151a03040c081670ace3eb46fa820d13bd014e5a487cf0076002403488db0e26320c55a8b151bce3a4c1838ab318be09140408e5b005f219c192400f803a0024017865b00a62d2401c87cf001e288c4c18d670e262ccc55a8b15048a0a92034c8db0149003e00e8009005e014c3e780391692196c01d80690a2e003c74980c701aa27dc6b38c8316662ad412280a081ab145c7b28e9316924624232809b0e621bcc5c980650eb2102c295889d0c5215945c79184818f3a4c5a4918901621774740856713ee031c5998ae1156902c67498b4923120f3c546809b0de6374204dce9316921d543a98f7b1725003e004803b003a00bc32d805300721f3c034851716921d2c38887130e32238c4cf8bf71d022a3441f8b230dce03544ef809b146a02c43f383c7069e1cc41238df51d22003c31a84050eb5026e7408bf716922ef404d8b9306a237942bd8d7681ab339c2fd40b18ef61b4456985d31eee057c57f409b89622ef417f84031bea04ba034cb4911b6004c0088015014a397c4628d670e26320c5998ab5162a09140a340538e96002c485898b148a28643898c8316663dcc55a8bf72052123c4ea8ae1015a364c19a402f8016) (ReplayFast.packedGroup 6 0x1d4c3ad87110e2e02742168851202102762bc86330d06027425c847d092a21744548233104206441a740ef800a2a0c2f180ef14b104ce00283bb1c7a1efc2348df91eae2bfc33b8d8902be41ba077c00514de25bc4fe80cb1476152c73c8633231215f46258483038a1c643e5907e8197193c35b8590813f1bcc37a881a813b1584222809d05563a9204ec70508b9026e0048005019602743a8800520da026c002805b07fa178c07790530f5a291c4918965134629ac0988a7907562acc79889e114aa1834304917b0d1236840088233078e0f84185809f13f20d5c18d8b4d08420a2447581331a65027e6fd918b1d022ae404f40ef800a29f44b78a8314de0dac525913b15661bc4258868700d2323c771854315ee3fec3aa844f05520c0c68d8490813700143a8809b1f86026c82980050ada178c3d68923134629e455989e11e622954306860900220c2c07783bb0f7e1bbc83b81178cbe111475040ef800a1a24119901107ca3ed417886ef057641dc10f870e8137178c0028a7d150629dc53780ef0135032e0028751001202b44028b790c46032c4028ba3201d032e002892d12de26b45418a77149627f47fd86f1191e032c6458bfe815b20145a2409d8012045c0a0809d1f860274002868302961e34304860d015a1eb4098801107ca0c6c5a681490f0102b604e80050d06052c304860d07fa178c3d68a47026200444fc83ab015a1efc53589f90596268c4b289230dde46447c88151138e324c0a6415198ce033c6de82110f7a38720a6c4a10b5e136c362812598ea2782056c2cb14d6268c4918a371bae0fcc22a8de50bba30b4333875b1bee0aa455c409d800a1a0c0a586090c1a178c5418a7714de292c39b8c8f03fe3fec37b8445089e04bc250814d13fa0eec04e89e50f7e29dc5418c8f03fe292c53789ad12de345c8c8812513961ef425d80ad0d2a4042092c4a10b5e0b541ac84dd024a0d2a0a6c6f705961bc44d6892d07fa1abc76b89e50d8a0c2c15091870e22272c3aa87bd1571052e1fe85e31a02052c80787ad0756291c5358a7314aa45347378c4b020a42ac0a689f906b20c6c5d388eb0c3e030428b85690ace11542ee84ca829b201c4918e81029a1bf455d8ded10be39220a6cf911e4637b20a5c96f150629dc5378a4b14b23fec647857f211e07fc081814b13fa3bec808414b9d02107a08bc117028329fc00287ad1509045e2f18009022e04ec304860d0276001480787ad1cde3ed45358a7300221bbc7c881408293059c14d414187ca00147da86ef134625941d585790ac21a0c1fe8141138e36f4546883f010a22ec451888702922c6c6608d02829329ac51b8dd707e618cc3ad8df3037e0c0c03185e082831694782413b87fa001480787ad1f6a29ac5398a550dde3e448c487ad1e0a39bc8558a6b12ca04542dd911d1bae04ea08bc5e3000a2a0c53b8a6f007603be30686090e6e0b2c06ac6f1000a26b44b7892d16fe19842228ea10ade28ec2d2854b08a6272c3198ee30eb606fc0dc871705522af201dc00516fe11142b7857514b229bc1fe803b13fa0394847403b96fe2e3c38286f10ac21abc76b803b1dc61d542a587cb1f0a0c0a01dc705135a24b441b803b147616ec847403b8a9639e455c875a801300143a8803b001203bc2f180d481df00144068cad202100ee00480050ea2178c01d80d58bee38842f1800514fa026e49689ad14b244ec798403b8076178c002809b0af238842f1800514fa292c49689ad150628a453b8a6f1ff644ec120409b9c4229f4525896f150629bc0348a58807700144068117111205a43dd8691197a15bc2ba8af90182175c0fd85a51cd5002600287510012051a018c6090f1a128474d40098012193c01d8005195a203431f86370c4617dc2fc85fd043a00242f180050136291c4b289a3150628947db80ef14aa2b446b8834f0e222fdc119857d1eca11f4018866d0d72278204dc65b0bc600143d68a4b125a25bc4d68a2914b21cdc4fe857d211e0b2c5fb8e0301361bcc37a80651e922aec44e8565151a2e3c241845a813700144b780d5017e026a06ac5e30afa11f42bf80f3000a1cdc16589ad12de24b43418711188e2a3441f88bb1146035451d84930d6e10b4336824f1f65035606a85650ad2177c0608f7b1a5e050206ac4b308a22e4c3ad403b800a3d1440686371d6a419c2388f570e72057c0fc4009800a1d440a3800520da035400485fd0bf217dc31186830bc6001401d8a4712ca268c5418a251f6e03bc52a80110e221c843918ad11eca15fc2be810508fa0d3c41f80311646278412382a103ca2c0c51b403b8f5a178c0028a4b125a25bc4d68a291ff604bc52c8737088a323c0ff9101211e00ec4fe8c1d07622df406c8f09053624cc2e782be80771bc401d40098012051e00290108263403c54140eb83762e2c5fc4009800a20342f187b70dde1eec1d8880d0f760e440758131148e25944d18a7313f20024195413182621eb453b41318cc21eb46808a4b12de00244fe412f949644e453b40d5800a03548084117800a419c437863710190356002875101aa045c44486910f7615bc2ba8cbd0b6e2be473941178bc6001475a844501d73fec0758e0c81df31bc51240eb9ff636a470783d30e990356002880d01aa222434887bb1d4e27ea06ac005101a05a444486911f6a))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c04388ed021206ac0468deb0842126c13386ac829b154c26f404180820d8c09485af025a0eec3f7842507da1354089404186c604a402083bb069501061b18129029a01040ba414d8efe23aa020c217029a00f42d78129009a0eec08981ab075a09dc0208f40829b04a40a641758b5e3de41108129025a0edc0c5807882e70784043c09701260c2c14480870841058e1b1804d1a4e138c27081d30a1e05661db8f1300f101061b1804d0082042c24e8499021a00f45da88ec80830d8c02680410512461c0f6815184aa025c049815080830d8c1888163083a0d2c7af906103fe056418f831b1b02010421e85d1026229740b4cc8f2025058e1b1804d02b20c7c18e868f02260ce40d581cd084905661b188ea82a70d8c3be88ea82a312bc00c8112829b0d8c0a5c31f11d5050632786b70cf104ee297853b0c9504ce3fe87b681330d94532835f06d227f451489cb1496022c8b48a1480d32a143118a7d12de02644068133149601a45414133995a00c204cca290386188c07e8579013216e42b880c10235045e66887ff207a30c400f8a4b167e30d2065ca150af20f246f8409f9452272c3118579019645c468f8a8513960ec404587bf013e03541af8b3913c9035618d83451892039c1628078813f022c1d887bf0af2143428985d10ade15d42f185b9013e3f12065cd1f078e3c3418d8d53169a0ec4045815f02ce219484c88e50f7e174415d8d850e1e1de428983430f3e15ba04fca650116037c57784790caa24ca04ec1e5059e0aa4123863d0605026e123887110ea204c04285e5091215f201dc64f1a3900c60a0800915ca174c2e88031015a00ec04d8a6b14e6027c2f38a55013a3a84222850b18da3f9204ec0ad0ba2174c75d856f0aea169405a8eb9014e0eec3df86ef20ee414c77b878d0139027e5398ae50ba6174401880ad000a403c7da86ef013e045c056813a813f2b942e985d1006202b40028fb50dde05945698ebb20ee15bc8298ef702761694664878d1d72186c2da409b8f5a00ee0048ae50ba6174401880ad07fa00144b789ad150629dc53786f1191e3fec222856f0aea030401d8b35013612c475085bb14b2272c2f480fd06aa04743148ee30eb61c6412f8e008137001454186f1166a174c2ba80b50ade323c5378a3b0a963b8c3ad913b0e320aa453e809b0f1a16942338eb9014e027630d8e850b39026e53789ad12de296487b85e913fa2e5463a8ef48077001453b8ffb088a2a0c0048ae50ba6174401880ad013628ec750803a8137001454180ad14de26b44968561013e1c6406a803a80630014406809d0ea23aec2b7859f000a00c45418fb70135027600285b31c0e15c4677850b08c2435c0c080b5012a025c65e894b11ca258a04dcebb0ade16dc614403180621eb40028623125a25bc4d68a2914ee3fec3788445166a381c2b78575147616dc2cf80c108a6272c52c8355036e06f42f98b930e321d52018c7ad000a3fec2228e070ade15d451d85b70b3e03044e58a5901fa20642c140098282026c0048bbf013a026c0188008817711b40fc40318bc6032c09983bb0176403c3d68d49146e278401890531ff104ce05d85e30196001480787ad1cde0eac523892312ca29ac4fc8a370062414c6d083e11d023ed437787530eaa1c1c74840318bc6001432786b70062361452a87930afa11f4353866d0efa08cc5d3834f0c3e0f1c6ba838902ce3b9a05dc5e301960ff4002896f150629bc5258a3b026602ec2b68a7d15661a2403489e50466296430686090e6e0c2c002901107ca3ed417886ef15fe0a340af85050dd902ee0028a830bc6193c35b80311b0a29643c9857d08fa1a9c336877d04660d3c1e387b1142a0eac5d3838707120e6c6ba861f02ce2d6405d4031800a00c20a4d18914b104ce51d8a83135a25bc388913b0e2e1c6453e86b71cd229648c4857d106a11f4448866d04660d3c3d883e2819724941fe800501960eec099900f06361efc57f870d0e16057c5e28b9f152e10541994133877612c46808a8314de292c632854b1bca177431987bf0dde1d4c3ad913b0e2e1c6453e813305e625bc4968115037201445ca8be105fa279435c8c70826725bc1fe80ef0389032e2588133201e1eb47378a4712ca29ac4fc8dd707e6379431985dd01de032c7da87210dde07146f6875b05562f32099cd01125a25bc5418a6f149627f4632854b1bca177431981330ea61bbc7da8e2c826703bc41b8717038a2e545e68c67055e2f82077c1911cf9027604d8009013a03ba04fc54b18ca1d4c3198177013d02762f1809d20a6001454d80cb1d261eb488e892314f2393c79885a114a9032e2a58753201e1bbc7da409d8bc6193c04e83bb1c7a1efc23884691bf23d5c33b8aff206223bc738815f063a104a04ec0051536193c32d87ad124625944d189f90196403c7378a371bae0fcc7da86330dde2bfc38581b302ee41dc7c8875b02be0ea43888f571956175c071856f09ea172c216809c81df026c00483fd0bc6001453780ef000a29f45418729000a2a0c53e913b156626b4496813302923aac51d414998ca152c7468e770c660ab40bb8ab8826700148198a591c9e16ec0d140ef800a002404d864f026627f45378a83135a25bc49685610cb60ff42f180cb147631942a5863302ee03bc30686090f1a1cdc3c082cb013e) (q (ReplayFast.packedGroup 6 0x6b45d241fb8dea3b12059c31d178e3a1405941f396da1ab20f6c2d51c76043439a41eb8efa1dec1ab8c0c83531df40738d18834703040728567149506768ac8a64830f0d5c889417b932600144d64175859a28920b9c655086e3d9a0b4c38d070e069c0e741379e1a413c83940e99ada293205bc187033a077a059c1ad0b2502be0b980af19be05ec3f485a30f0e1ea43fe81370166014459887ff02d2366467e8ebb034605d40b68437094e11d403a807701d2247405b861d01260c5c351828482db16640b6859282eb09a40ba84751d0e34a20bac07500ee03a400b822e82e702bc66f817b0fd2168c3c387fd026e02cc0288b310ffe05a46cc847108d233f40b98b5b1f0214dc0ba8223043201e406e8aac82eb11a4327867b1bf22bfc38681a301ba00ec30e8aad1b1a024c18b4173a11a2eac1ed824b01261d1c7704137815e337c09b8d9908de05ca09bcd99015e337c3c385a3166205ec0b481eb02ea1e1c585849d0fd22d6c3fe81ed0c3a06a41fb846b08c21ffc09b8131997a04c41c4413796b6178c0ba85b10f0e04da0f6c5a31bf2068a09bca8514de27f450a8f0d026d07ae0578cdf0f0e168c598816903d607b467e891d18a644aa0f6c1eb123a168c074857083d7168c0b6c1ad02d907865148be5142905d62d181730add02be0bd81690d9e1b6436181750ffa1fa40f08d9919fa038c03c8513015e07341b541e18fd21ff43ff85a30f0e07842c985e31c420daa0f3cfb706a1078603b8ed91b3107363d68a6083630f4c50e41759b321b0c36c817382e605d20d2d07900f1068e739857082eb168c3c3817482f7168c3c38b0d1bde3dbc361856f02e605d67728b5a82e7168c0b68095035a2e146b7416d975615c20b4c6d50ff637ba059cd03163602cc2b841638df63d420a9c01f14c9052e6428a7c826f28a41c98e271f822ebc4e541318646252a094c42f0921042633087551f3e0aa412c8e3081131e1436187a480b710f440484f4807b15a452540398936118c26f401580f22bfc69040138112005403c801306c601343628f3f025a054c0a580d911de126c22f84de802b004c362803c8027022401c85af0b7617042e2801306c60134091805b0da2134c266801502b201e406c8137119605448a08128802b0eec1b1801511d6418418f88ef1806053200ac3bb06c604dc00a830b08420bac1f283eb050207fc084401581b20544477813702ea0eec1b18255002a058c30b8131108a0d0c140816d0efe06c420c8dba8263058c0ff827708420f9c084c13102d2406a00ac0d902a223bc09b807707760d8c00a816b09da053470f8277021210820a6c77f088504261dd836304ee10ac3f790cb07f5016e1dd8089007216bc2dd85c506c6013402d830f061601e40a580d9026e0544477815318b204240a68faf02c71fbc1f68424829b0cf4347414b8776004c1b1804d11d63574830831f039a0424477405b8776004c1b1804d0512052c4758d5d0dc20c6c0e6805b2021052e8c3821706c6013414483bb007204dc0438254828b0364477412387760d8c18887648213117c00a84970299016e01c85af0b82016c04b82ed05d601043f3408980260d8c07081d31ab9016e1b1804d01120a2201ec221061e461a01cc01311ea07340268363028a0364072817315be0eec0a888ef0072016c01e807904420c3c8c386c50db205ec0ba8b430c39016e24c849700831864002861e807301341b18013028a0364072817302a223bc56f80390936010400284410ebe016c110868e8083004c0268363028a0364072817302a223bc47a81cd092e005402083eb07ca4042020c04d06c6004c0a280d901ca05cc0a888ef11ea073424b801506160eec21387ef1b06058a01cc04d06c6004c0a280d901ca05cc0a888ef07762b7c2ca803d00f208844658fad1df61df418791870d8a095417682e505d61b5c16487e7009a095404b919118e603041fe91870da204c42b48038807b117c27084dd0dae154c8c887be80270d8c02680410212004c36886d902ea048c3b1810b021a05cc1dd8151007a12640d1824917720d0c3bd822100f2117c0a584dc8347010408480130db205d4091876302e6042c0a8803d09322d0c1dd810d009a05ec476861d06162014886417b812e14b412a84dd1196117c03c417386c603840e98d268297402c22185090a5213da091c04106c601340b98e610226048c0a54175800a016a0b9c1ab1ef22d0c0b1cb4d202100e651e8a45149200e452041538a223e320a8c217063a0eec7d64013821201041b1804d0026025408681cd22d61a2c0a8801b0f8d054602083630026073469380e1021a042402680951c9a1a3c110834100f214443df401380820d8c009816302a223b424e817482a301040b1815302120d8c026830b230e0a2410b8151021612642c68daa802704240208363009a039406c80e10246004c846817309c2126408940138036085c61d8bb30026044c24e879682e7423422f83b700f20c3c0b9410980820d8c02686c51e7e04b408488ed093e058c27184e101ca0364846852f08c6257c5b4811282131b141b1804d1e7e010408481ab039a0234693849b01c2138c270850f02530edc81f8078808304a404a83bb008104a61b181290b5e05d60a58112825b09341858288808304a402086c502a60d8c0268f3f025a) (ReplayFast.packedGroup 6 0x2a14537854b0b7a15bc53e8487088a12e200fc6d900e627f4120801f149602bc2dc81d70ff61ffc045896b00d2013478780950aba15ba034c01f149616e436c808b12d601cc4fe81d70ffe28a43fd80af14b2090453789cb14ca01a4065408b80e627f400f8a4b0db216e40eb87ff015e29641b489cb01fa07842b7857108d611847358ad1078e04c200fc5610132158436c807313fa09045378a65003e022c4b3811680e71b641af8067142a01cc04487ab0b72007c6df4073813e292c2dc807316aa0f0204fc7fd14de1ffc1af8d2b14b2158411b8dad0306259c04f423786be158411b815284831ff42df81d6846f259c69590908213462c37e8108834f0e341c381a707f108ae68b87b8843b0e5c10e83f107de004210ec3971b8208c40fec615002107ae3c38c5a81bb0374046417f88de05fa0cfc19f0315077632a84a5209617fc0b5cf8103fa412a0acc2c5045505464188ba4828b33a448d412387ce0e1a059c3e7002102b6059812306ae02cc0a28013077600a45bc87ef015a3d7c37081dc815b2de43f783570166051400980ad077600a407080d902a22bfc0ee877d06860b1484e81591e1205ac00485d082d708dc0b580930ef107763c0831b02b106ae35390fd1d3505163bf86550cae051447540b381662de20accd5b201e04ba059c0ad00520d5c40281590d8a17340ee878d0166005c00c831f11d61e04349907081670eec1ab80b303560d0c10b8e851f0106ae3c6831d1d0a1662059c78d07760d5c08781ab033e108413b80b3068507763f781590d7220141ab86ef03d636b412081ff108a07720f5c159100602b41dd802906ae07ac1a5915f043907ae35c82c5001242742e84159900a200c3f783bb00520d5c37781590efa1e3437081eb0686457c0ff82c5048242742eb42419b5a19840d2c95714a1056640187ef07760d5c0ac8d7b04821dfc18f81a51d0a3a6c04a8831199109061dd83571af61fbc01486ef11d60d0c01d915f03fe3c24330901a83ef16742cb84a10b9907766d7909082b3056440288030fde0eec014835703a207743278c0c83bb328c3bf831b034a077423190191d3507763bf8809106217446d6900f2121074668b8bf30e1d056601480ad0e161444286851300ee20142e487ef10060eec1ab86ef02b2136c24d81a511d60d0c8af82171e1240420d2c77f063a0c7c874415986ae014479f812d053a056418d901082b30eec475834322be07fc1c6906f16c902b63c286c303a100a61ab8029015a144c28685111fae0eec1a18f21042e023432a82bf088615bc02884a31d0a05640968011034a43dc3c281d18ffe2cea0d2c80503a22634212415986ae0eec79086c31e76172a0a6ca5d14c2323c53140ad86ae36941db81a4805302b43be831f063a1dfc6898357121a00a40ee8ca31a2e05343878159058a03940fb414d8efe143415f814c83ef1c3c187828b05060144126849b057e1a9c4048747000a13da0eec35708d2144c68b870f02b20b1407281f6815b0c6c35f86b9015a11145a18d5a815b1b0c36280ad0a1a053618f831d0efe0dec5bc8443100a3a1487b40ad8d721b0c36286bf063e0c6c18e877d06ae0edc68b870f06f6056418780e500a2232c34f869b029a09040ee84f7015a002487b91230ba5077604a8fed0842108c40281dc84831df43bf80050fde13dc6cd87de83ef144c230807900a22eda0bcc1371be1056e15a8314817341bc7c985d6816b16dc2b840378412000c1bb832b02f2372a01ac035006e0d4a039cc3f00e5023e230856e80e74044033c3b106362e843fe87ff0fd21fec03980170032023c341815b016a090406f80b9068a2344033879d0f3e01dc2b981f708ea05842ae809707f1056e0398017049e01cc0ad8864849f0c6c1d8825e811f094418d824f0f0e1e04047864f14bd023e127831b00e6005c04783b10172096c8af825f871a432c15d8b7c84b701cc00b831b0762234412ac0770f4502e605a80730f0e09445d087e90ffe1ff418d83b118fa168c05783f70ee60fe41c6809701723b3a127c251149a023c5d087fd0fd2093c128c07317421fa40458ad31d3237e47eb40b580e6005c18d83b1169a02d413688d0849f296c5328885137d01ce039824181e22e843f48239839a2992039cb7d17420ec40398aff0e16039c06a8c1d0f3e19dc2bb407380e608e41208ba116fa1fec38782458a2615ba120cba10ff61ffc474808f06360ec43cf879b0b720d0c02881ef0ee60a74172828884732e840398b7d0fd21ffc3fe831b0762354c1c681a704720d1406a8cbf0a1a144c2e88d991b0a0fe211cc31b071a1e7c048c56f0ae2144c355407396fa2e843fd87e90ffe1ff4047831b076201dc03982bb0e1a42bc06a8d53071a08dc027879d0f3e1e540b280a70ade0fe43c08e87012e0a6c2ae8e4516b5023e1d887bb06360ec41b0834501c2365c07880d9046e0d0c0f782b70ffe1fa404780930539023e18d816b05ce0fe45a7408d8122023c0468010846f0c6c1d88ccd1aa508be51986f1146d08b66aa8a4284530cbc19581790566202a113c32b0cc2198c197817905663e3a10fc7890d72193c356421d8012174a008c21d00221cda10ec005132900463d68010840f2fe46288b0f081908161e983510f9a03cc2f1868708fa1652100c92901ce3c920fec78d0b1a))) (q (ReplayFast.packedGroup 6 0xa654280170de22a0a00bca850cb60a5c53786610cbe07fc222801700c614f42a58a3b018a03fc4fe83bb0052272c0df862f0bc6064c08080311b5904062d0810083270a5c1dd80291396028c525414f8f1a07da080c24906860d5c02784dd09ca128436e40ff94de3a041938a3b088a29bc5258a650ade157c2dd85e3096a272a062c65b0189018e542865b00c603162ee8a650062292a031c7530eb60b4c02f866103fe0ff44d6896f0c6a18b40df81b5166a272c0428887060631d44fe83bb00530d640d1834a802f2a14330865f052e0ff453789ad125a25bc00b80630a06113427e8dfb0e0a18d43ad8b3503260b4c0e2883f010a221c181820304b2205c07a8352802f2a1432f84450cc20a5c1fe8a6f135a24b44b78017041e08444f2827f17c220cc55d853d0a96150c44f88271476012c0148a4b089e322c20f85670c4a18ac0628a59092203fc53e86c50942137c02682a681ff2bdc6418b951086053c1ec80ff033503162be857f0202306424940298a9628ec49689ad10662264222856108b215d406080290ede272a014c54b147624b44b7811d024203cc0dc86291d222e3c57b8a59163629f200bca850cc207fc32f829714de27f41dd80c5005210b4224842f03c2362451d8fdb068602344e583571b0e005c6038a58802f32ec58d81ad002d00a62b089ad125a25bc014835706b227944e5820d097620cc07a889906a6116412c8bbc805307fc1dd856107fa26b4496896f069603040728029139620cc44c84590a9609fc25d80f51b9100a61dd82a9041a1d544f287bf00520a32062c9fd052e0eec542866103fe197c32d812f018a08344f2835700260d2c1a181e11c2a01d40e890c8818b197c525844f17b2196c09789fd0cc226b44968833104e0eec52580c507fa29bc4d6892d0ace0a944f2827f0096004c31582a78242272a152c3bb149603140ff89ad12de12ec15289cb1df6051a152c0f5183503160ff89ad12de03041a5835706b2279406289ca853f124c6ed84588537150c38b8ee2852f38b4541880d052e32b453b4297950a0a5c5d089fc852f1bc44d6896f16fe19842228b51065a03042ba8c8b149507d6161818900f105a635681f503e503ee1c38169034e0bac35440f781f603dc547425184a22792149c6550cae0232147ca630e2a2982146d13b14f90a065ac838a84ff1d4c3ad82a905a62ae20d4c1a904fb2bfc07383c30aea19dc2348160835309f40d48b4b040b194c102427d8aea06a623890c8813f0c6c5be8aff0e16039c0d48fe1013e1e0213dc9f1000a313a0fec61303f909e62ff86030021043630686090021042e3c68f810b260434085815084bf18b4317850112f9022e031850709fe022c6fb911e843b159c2b28e191ea90816328808c83d71b5c6824147828e33ca0efc87b1b6905ce0688bfe82cf1c6c102416183c20d22045c6610cbe0824045410980c60422087c01b02e5037e0878d78811b037c046415582aa0232087c1610119035e06b808c81b7036c04640d981b20232076c167011902f605e808c803300640764017802e043a0edc1b114c906ae2228565147d05760ae808c8307086484140cb8642032a09dce671e3504ce1ef88370f99044e32786b9015a3c1a085c10b1bd50226044869302163e02074c1af12a102e64f483d313f902be5168a51149e29544788a568113195432b808c80cf01d468b90c880c312946bf402b83120b0c1a083c4803f00ac002901104be03c42b086a501121ff43e78873003e168c2de85b900c2019c3d68a85160a45b453e406794fe2a0c52a8dd720a6179c43f401f8056001480886a500ce02243fe80f104be15bc2b884451eae03040af816702ca39ac0ef80b901d202bc1b48b17003e1eb453f8a5514f2188451b81131abd03a662780e914e632e44f040e9989e1eb44f28a8514ee1bc46fb40b988e22bfc66240618056001480880f100ce01840158005202203c423c878501121ff412f85a30f3603a404686550f0202e421b8fb1195239c40a840b9811a19540028575035610f405c40e9800a059c1918ad31956361430f8ac50835022607890850f7616f465e8e89213100ae67982390fd204cc01585e3043a097c5318a61149a04ec044836901d215fa015cdc116d600ac1f880108277276403389f111e63b5c52e413394c233cc11c878304be1fa452f8a6304f232b452e81330f9e24ec51781eb1ac2060c52641338f06097c3f482d7026609ec68b89bf0276370459085e31896293209dc9bf0fd21e0c1e383f107de076c0088ea302762b442d48a4c84f72ebc2e14183937e3e0c0c142799ee6276213bc2f7070637f2137c723055909b65338a6b0de229b212dc9fb04b627d2134c24b15b508763f4821c84cf1eec4b8857084bf1fec62290110ff631140028cf284b727ac5f189ec84a300144ec424f88d219fa0f9c1f30d4d090631788bd0c5908ae1e1822a846f27bc4f885e7000a27f2005c4a50015078618e831f0119075e7ac83c315fe1fca063c70d018d045e3028116823f047c08e81b90ed9060e3f48dc10fc243ec0a9c53b008104c6212842b05c20c5208bc6070021032e191808c813f19bc2ba4099819e1bf42b480cf06ee1974583833102fa3d4a04ac71d21ce1d4a045c813089a2aea039c31b071901a67358388803f054c52c801f1476) (q (ReplayFast.packedGroup 6 0x10844018012836f33cc33a8238836311542a58b030cbe083c1088565098202640fe8ef8822f17d40d188c281931fac59e407b83fe0532025c2ed140e08e403d81171e1606c406489bf0b56012a08bc117047206c43a5807b019226fc2d5878b16423e2487d83c7157e23241a840c983a227c411c81cd1c122f32045d18b08aa2fac2b485650192022c16340f9836e03e408d41b183b627c40d881d714b906c60d881cd022e1bec61141b183d61bbc0e68a4d0666287408b81f914ba06c47b280bf0cc20a5415f41eb83b627c43f981ea83f3076c4f881d783ae08e20f5cb7d1b65076e11c81cd0666287408b8a4d03b606c41a881031eca1fb419b8a5d0df60b0a0edc1cd0666287408b8a4d03621cc45688bf71eca1d2c311891302b60b1c42f8567038e102c20482cb065235c453287ed066e05320d8c33303621fb40ed41b18666287408b8a4d078e01ec3118913036229943f287f30fc61c4437787890eaa02fc52f82f90d121a1c1e881ea83630ccc0d840d1a12a034432e832e83d70b8c175412b8ac604ac16341cd83a227c451f81cd14ca3d643f6839105da281c3488ea483a307345328f59035f0ec40a34117867a298a047c08f03f10236047808c80f701ec53282310f5e0ce203dc28f149a01ec11887f7035e178c59e81d080f70ccc50e82310fee045c2ab81eb00f6276452f823d0eba0ce2118c1cd14ca045c531828f149a06bc2f189130fda08c452f857d05d62ad4530428f851e0cf61768339992e281a147c60114ca0ccc50e85e3051d06be2f18333143a0ce40d78a65051f0a3c63741af867a06ba19cc1af06720cf61f7814686730ccc64b83f4835f06bc199811707f10cde6568cf2866b20143db433381fe051a059c3e5016508de0818236864b0f440e542ed86ea051a15fc26b056902fe62380be84d704141a881990afd034e2b4909501a500760f884b11496299400e86b70c9e1e3473484a10d5a0bb408690cd0b3900764e58a5901fa27f406786831be23bcc84787610b0206640df88a3003a124a09fc36301ae04fa10fc7890f42331c1f8814683e307c40bf846f0d6e193c3248799043e037400a421f828e1adc3278e4f0b7611bc0f88ca30c920c943cc8e6b02fe2e4424d82bf1efe0ccc19b833504d6343429a838b043e35f219bc1f10d6e11bc5c8849b066609ac336433583121e6214ec5e30abe36b20f8c6b70c9e2dd438081f083eb3f3414e41f18d6e193c72785bb009e11bc5c88b7506662bfc2ba80dd03e2241435b864f1c9e2dd457f846f0aea1c2c2dd804f06662e4407380dd03e2256c0fa8e6b071a4042199cf3708de1adc3278b7500720afc2949190864b1adc327870116e905fe329817e840f086435c898083f315bc2b8846b01ba01e206dce4b0ae215bc06d80e308e2194c0fc40638d66018a0bec62b081a05f410343239922105a190c9f9019e271a12dc25b13f10c7e7bf893485cb06d445b40a985ca02a218ec01b09461e2478d43198ca210e433c4317863a30e218ac0c901a20152056c3bb015a1efa189c7210395024e18d83ca8083025c04980408403080461543118de22882187c31d15d10236046857084ff09fc5b3430d8caa0afa185c1b91da90c26071818a835b06b45e3430781ce0582181c21701d10bee3448a7c83a3297c5e98a2e80ab07440aa403583720552018c03500aa00c217ac0551b71022e01a8055011503de01a805501ed097e01a805504bd087602a8035043909de02a803504ed042602a8108813300d402a8098823f015408f416380aa058a01bc055006d090601a8240844f01541134207806a081a178c03500aa3d4a04dc03500aa026a114c05504510bbe02a8e3085d701541834053806a015402942e3806a01542f940b180aa00d405842e180aa00d427342db80aa463216bc05515710b4e02a88cc85a300d402a872c859b00d402a8428859700d402a8b928593015401a8c8a858f01547a442c380aa00d423f42bd80aa1da215cc03500aa327215bc03500aa2c4215ac055006a2662159c05508610aa601a805509750a9e01a8055083d0a9602a8035194d09fe02a80351e05092602a8336846f0154200420380aa3bf20fec0551be907de01a80551c35071601a81c483db00d474841d9806a015472d41d1806a2ac20e5c03500aa2a320dfc03500aa20fa0dcc055006a2e520dac03500aa20820d1c03500aa20d2042c03500aa02120cdc055103d05ee02a870880cb0154032416b80aa20ca0adc0551575055602a8be0826301545704017802e29da080c357020101c62d781ed094225247c0865700e100265a1800880270b740ad40098ec608e400983bb00120d6409887af141e0c6c77d88eb03fe03846678f8b14e504c611c80130f5a0026537890d0012051a009c8050776004c1ac81d90aa21ee421582c10261042e0e580dd02aa062a03fc6c5094216bc085407d8d6e193c2508b6909b614bc0b5407b8d7a2e5c1708b3c80b308dc4f940578126069a025c1fd1e01008602a80211d66012a02ac05700b201ec03e807f00aa37b43d6817a83272b0c3e641618aea11c423483c102c10406368822506861dfc5dd81e081ff20145d140f1882218ba074c357108903165aa807880c720c407440319c3215947408f5280531c9c559400981e2188c0148a7700123ed457f815f0ba5) (ReplayFast.packedGroup 6 0x32f217fc6cb05fa0ac40728319049d0bf63298cb685e3457c039c07305ce003a038c6bd00e1028e2ee80a285df093c832806285db37e467790d505610b462dd8b54806b07040dd8034859b289c1888a24858729543788a50845b08b452442bf801a38a213bc7271649099e2db826682130bf413b405f8bce042202ec05f00b904ee3d0813a84e71e3413940638bae018a158c5d300c505760ae8062853f13cc031429b8b9e018a0afc15f00c505960b28062852f13c403142958c1a018a148c5f700c50a3e304806284eb13bc031423796520b32084c71b05a1017602e8108806f1d2c83b4001800200da058c0b10acd074632a81d0820b041411b407180fe01c2133c80104cd03162d980c480171e34005402380460c52091c42f053d015e091805681ef2cbc07b4027804e0bc20cec0050339009601282ee84e7195472341838ca6060a138c6d1231d00e635b803884d3195c13440618f1a0182130c4631dd9093e2e88062821b0434031424d8bb2018a123d0530d123f2200fc01f1f49090e00f8296829f007c0a74017803e005a11cc01f204508be00f90f6843f007c63c420d803e3ed2102c01f0b8d07be00f837283d3007c40641b7803e17220dac01f06e106b600f85ca8357007c2e64199803e1e3a0c6c01f0dc5060600f86da82fb15c42ba85a11269035e00f80dd01ae17320abc55509bd05360da88d282631bbc5148a7d13ca2a0c4948bf1150904860908a8513963c544fe81310182038c1968929181504c674f89ca8243007c4e585a50e9604c44fe812114ee053414b83ab0ae2038c667414d9e4a0304071832d15fe302a098c01f074a431414b41218cb61d2c4e585a5184d027612c809c81db08bc51c40a9a09606b47c0400f83de003a010c0a91dbe0e2a002c005004103ae78c806281cb03b403140d5875e035206fc1bb07ae1022064c023004a0cc204fc2cb081a31441ce803480f708140b04063804208e2025c39f10520cb43e48eac80573a046db8bd908aa2c0c56782b117d6083c0fe82d3104a152c887402185da281c0108c9b14c500860158a5d004227c40db8a1d0096296c1768913231629845bf86f10cc208240358063013e03240aa829b00f603ac0dc40c98096296c3828b7e813f00844f881b7143a012c52d839f1d5a0cb203dc87711560a441ad86ec80c7018c0158a5d036e287401089f114c21bc459a85e300d619841048ed716fe462c17681cb010a21e44568875052213ec37687110e26297c12387890a7d01ae38c897280c7065c0cc8350805729840158a5f00c627647b9901714c5018e1768a071936298c12b8a610056297c031802113e206dc50e804b14b6244c3898ab5005e01ec51f824300d61bcc2a4890880d73a0432d816b10d20854035407b80c600844f882ed140e01be3df83911d5232f2031c1b7143a012c52d82ed12261bbc57f870102de298c641871303f2242455a802f0a92055443b88ab03d210cc376402b80f62bfc0b781b7143a012c52d82ed140e1c2c65e86ef14c2018c531802b13b21ae4327891300de1f2c17f809f046609341a9834f032a0f1c0f687530e2203241258b5881930e1c1c580cb02ae0c74008409f8f121ab43548afb0e2206340f6875280f7298401089f100c6298c01589d90d72193c16c406f94c200844f8806314c600ac4ec86b90c9e01bc37782d880df29840258a5b05da281c0318a630056276435c864f0f121d545de8711145e3b843d086a7043e092c663849b01bd00ae01089f1036e28740258a5b1226339c1808bf900561b9c38c8cd909ae07b2015c1b7143a0c0401089f10096296c4898dd918aa01bc0be86ef145e07c40d58140804306dc50e8021047200ac4ec809f14c60c040a3831b183a07fc130823d14be1a6404f8021028e01ec60e409f9da208e2015c1af005608e401081b7143a0f245038c1d03fe089464d814c8057051c04f8a3f036e28740258a5b00420c9c4898375063630742ac8225137e29740e18db70812102c1558f5b0565008611c80c10096296c04f8a3f036e287406485db0bba15a40988a5d08aa00ac37781af0cc207fc0a3831b01ca0d0c12b835d137e070c0908c01004100ae04f8a3f0182012c52d81b7143a15a40988a5d08aa28bc5be87bf140e0e4419f833b00561d741e480e50466102420381c305e626a44df413184be2bfc38583c30302051c885831b1e122d343e98ae681cb06dc50e804b14b603044ec80e5035e1eec1a181310fd607fc0708a63137e2ce47b681c304e904c63df834315fe24a403d40e593b2007c04f8a3f036e28740258a5b018203242ee8913067e0dcc3df87bb01c21bbc3f58aff14c6053452e830119b23e1c1068bf903d9032604f8567147d027e13882391da2298c0db8a1d01ca293478a89bf0096296c06480c1122629840a3831b07622df45fd809f049e0a4c52e8a5f05362ad464180f901ea10bc09840e584e203946b680c884e315d42228161049e097e5be8146849f31b452e41618aea05842388677219108c60ad8bce83f31c744d041eb8c5a15f428c825e83af0c1c57f81d683b7146c08b40d382d60bc442580d280932b3c0788049080a0992064c1b7143a012c52d80c101ca3d3c4df40638c9e1e2464c80630191075e328824e83a312943c686b100c209cc13841cd83da0bd43194013884a)))) (q (q (ReplayFast.packedGroup 6 0xb442b88cbd01c6025a05bc05710e61eb452a8fb70afa2fdc09987cd013a064c29280851bfd015602b8a9a809701442f182b102be025c65e846b053900060a3800100a2015c2b080550bc6012c54189fd125a28a40908a7714de315c0e186af016a3ab4795404b80a2015c00080550bc615844398c4f0f9e1eb44918a7319ca012c05a81751d3e038c0608097072202e205ac62f1cda066a036d09d0419015605a82b1049e1694735806c8003051c05b8a8300a227f402b8a7714761abc52c8a6f145224b42b08181012e0e4465e84f9065a03042b88575035a3aec08a824f0002178c7578ead1caa015205bc05100ae05e40c08929012e06bc2b88575035a3aec0b68cb1049e02dc0b280e5200a054c7bc82391fc61afc0d341af80ae060404b839100a2030405c41a7849619b20d0c1ad1cd605b42b7418182be05b42ba856f01c606b20bcc17900ae07a402881a082f3014402b81e90f760e4414f40b38ade11842358e6b016505de0af8afe81730cb46274057800a02e41338056816b3af41274057817216dc05a805701b715bc06d84710ce2331205ac0b90b6e309c02880b90b6e02d42b780c1088a3e843d68c2f14e502ce65e80cb01663c443df40b9817216cc028856f028b15c4735816c817302e464b8146826f345c18f40b980a202e40bb8146817302e402881450f761efc57f817902be04da0bcc2b102da3ad205cc051028a02e409b8177997a05dc57c8b411d6e018a05cc051028a1eec3df80b9026f04dc0bc87ad030229520a2cf25052239ac15840b990e6438c05c89b9102228ea05cc17f02ee1c3c1518d170dde05140c083c7017203bc7358ea5053615c20c0c18102ff271c54180fd03cd05160a2817f03031eb46f8417f81722fd41ff839f0eaa1d6c38b8547018b056c08c4051835e014203dc78d061d015e03b857080a300140288057018a01ec3df85750dde111423081e1069207fc0c08d8e82db018c6fc82b0818b16cc2b8405781ce015c04bc17f12521efa046c28f16f9015e02885b300ae01de17782ed0add015e5be827d192e01442d9808d01ce031400d81e100ee086c14c8057034e025c27a91010ade093c22285e31c423fea00fc34904360d24110801e80a300140b6805110e61efc2a886ef04fa43141008a77139624b451d8a851ff62a0c52c80fd08a6323c5f281ff142a30740608355023a03e40de84b70ea61d6c38b82ca8403237417a41818cc23f0a0b6c05100f61efc3dd81e912520bdc117405184c2167c100856f088a0c4c7fd8f150626167c2b7820100a21efc1228935016610dc16282c102da1df43c6821f03020a14119824686273c940738cce84c301ec3dd87bf03d2098449482f79d7603ac0a3407b8f7601ec0f442618aea15bc073859f04c10a6e31b8ebb049d067e2f1859d02c3029c0cf8bc680f71c04864816100f61efc03a807706821c0a147c7bb04c324a40f441898e961c5c8198ee30ea6376453b86ef04c227920bbc1771cd6018c158850b1d6905de2b885750c6e142c127413f8dde0cd44868a6b013a1f0c377820d20f5048e13084711fc904661e7832481671c3c03c857103121efa04ec2f7013a0eac807409d85ee1f0c2b087bf0dde0c743e687ad0626403c04e84b11b4229fc34181f116ee345c6d4811901660a3c09141198f7e03bc14d81191602032c230830c82330aec03c82d11dd20bd2077c0630fb60e2a04ec31d0f7e0bdc2b087ad0f9a1bbc1fe8da11c1629fc4918dd70d062ddc5c48c650eb605dc39180ef06a20d3c09f81c50232027444b84c10cc21c1441d431d8f7e178c2f382b1063a1d5c199833115fd0cce158824f05ee345c75d87db0ade15d42d2810d1cd6354c807431d8f7e0ac418e824e8663057c807431d8a1a0c443d6900f14aa057c2d08ea100f2164c2ca8461058a1dec07990bd1ac61a72189c24f0f7e143437782b10f8615843e687ad201e057c57f80791b52414c53f82a30d062ddc18984b11976048e52a865f0afa1c14091431394fe248c7058b8918ca05dc43d819b8bc2066c45f42f78f8607a43dd8391035e403c14fc6911d4a313a086c7c3201e035610680b307ca2e8c20a810d035a15c412280d51cd60ac42998062821b043412782b104ea0a7c0af80d5062a2bfc417817c85eb1eb461441f38c9e1adc25081f28507195c657427b8bba176c1d0819b111909be2ed8eb10ad509863278c9e840f08641258282827f1c8c189412d8166108201cc6b9009a170409682072322004401c8985027d09760268d2711ea081c846849b04c107360af82b083230f1c2a583fd0f9231945c481b302ee064421082f30eb61d6437e86fb0e4607320fcc3bf0029063e40385e70a9639e45c48b9b1cea15fc0c782f504de071208fc11f0dde3cdc0fc86ef0f5a083471641f99506083485f411f81ba07c45df811f150629fc52a8a79138e29ac4f090530bce2ccc0fc8ebf0eaa15fc17b80f6823f047c3d68a7c823f047c3928318823f394c3d68a6f13ca2a1452c89cb03f23afc3448b330eaa08ec07b825d023d05fe0f487ba81bb1e6406e846f0da219f40ff8a8701820cbc13d40dd82fe1e6432880dd15fe1efc1c886d108de1a040ff807b01820cc413d4319851a2a1218ac0e505610c4621e8e82821f193c359810f0cf104fe0e9813e860f03943df86510f22) (q (ReplayFast.packedGroup 6 0x90c627902104ae33a454d87ad00560af451b807f138d01ce00881e9195a00bc00881e9048600040448b7d0f820e447e188730486313c341807304da022c06f8d230bce03241958f2d0266040c107820901350226017801100021bbc68b807d00e7090c8798873163a41b43ab808900e63eec6db8e81231602fc8c482b4811324f488e8fbb1b6e3a0449585e705c101f600883b1011900be0088243003f000469f401b8d5e0552008c147192e051c03e8011012a4302008c07d0036007c00886d1012a29f418c868708fa169c148802f01120ac43bd815f01761d2204ac8731f7601f4008801b0b4e059c7e4407d8022006c2d3801f0d6e01f40ee846d019632f435b84a10c9e1e3405b816901f5006e4398147012a24b45418a8514b2006c1468a7d19061a2458a872905d6188c5fb82e28037025400f80110d6e00045258cad013e006c57f87b513fa00740af81d5031603046ea4095800202548298fc90eae38845cd8b330bde1f2415c401b86360ec405c8b7d07120b9c00d8f08812b007c32780110d6e32b43118001012a027c57f87b502de057c3d68c4f1246291c52a8fb70e6205fc0ea818b0182159c2b480b18a060b1a04fc7bf04a6050204ac31b0762031c05c8b7d169a432c173801b8e162d4c7ef801b09ea0932044c2910b2502062058f75081101e60e581b902b6058c611401f828e004425886230002007c2bc80891506292c5428a770de201e44fe8c751ff6279422b80b7051a29f43a98687012a027a03cc0891452007c2bc801109620004193807914fa2a141468a8314ee1bc43308ffb05f6079402e88e70d0e02541098081025102260008011003e02c404485a71f761eb4512816714f102262d384a1016e030c166822d0d9a3eec3d68a7313c20c041078f6d04ca08cc02180890e22376429e8d4309b90226336885d01120c8419740c38f5a29cc09289f8816f12842d38a9504d21b14301827903ba3e0415080cb217a0ba40e7838e816310fc0008011003e01e48298fbb0af212c431180010f5a291c5398a790cbe1d4c5b9809508ae027e094854d114622d203cc3b106362df468b8079183a0d0c033812705a901e65be82c5213a00ba00fc0110c46000400f807300f22a0c54286f114ed022e1618a5680f3007c0008623002201cc366822d1f763f0c5a486ef0c461bf437d80d1058e302c058407380e624b45148a4b14ee27f47fd866108ae0b242b38e03025501ce3ab88731f7612c483680731a7e1d543a9885505f23dec04540739736359471f918b03be05cc330865f058e0a9200fcb7d003e0ec418d80011a2e01cc5418a8514ee04c464781ff183a0d0c1ae806680e7007c008800110e612c47dd875720a6345c377862300e60f1c1eb83d51aa60aec03c84f90ea6022e05f830a80e7414c3118d3f0ea61d5442a8d711ef60be4185401f96fa000468b86ef07620c6c008801f14522a0c5428a7714b2323c0ff8c1d0686197c0338135027a04e4222835d13ca336429e864509ba178c553401f90e60f4c37780110962188c0008fbb003e1d5c5cd8d3f017e1eb48368f6513c231540378cd90e463dec0dc88b10115007e68b83b10636000404f8067183a007c039821700f2427407285130619027e362831b06ba156402683431e7e01cc16280d90d56126c22f8156812f0f3c0dc408b82c61534165875a80df17c4620405784d620dc02ac14d0e5d00460088146805f0a441274011805e000402b8055002229ca02ac00100ae291c3a88a37144a248c3118055011627e202bc02f0002015c008c291002101ae0af8cce8023025c3df824f056232f41da837f070240ac0b28275052e00ec00883150ca6060c0c6874880af00043d6806e80ab0c6c1d8802f00020a445be824f0562143405c870f04aa0b148af83430b560152017c06b0002015c4fe8a2915062a1451d80b714b2292c49686231c0609ac0618e77005e027c0ad82c710be2f440e340c38e321b9c0d181bf05c6218c4138c4b038e027c2288f7b19b2443a05bca591476120c2a084b9088a062202bc0c300ae193c000806b0c46313c3d68873124628dc53f8a4714aa380c05b87bf072232f419584f903fe19fc33d84450d7215944f08ce7058d02de0008a471c0639d465686ef15fe1ed40af8fb702fe1cc41358f8703aa37b40c584511841025e0e68afe80d7015c04b8a85206629640008a3b14962a0c51483b116fa02e4377870d15fe432c03581e31e2e0c5c12880c101c202fc2b480b71395025e04b80c3a0a61eb487240b982ee2df204bc09700ad02de22380f71b91025e000831b07622df43868aff02be432c0398f17062e0d0c07081ee80af188c0008057012d02d63308b0301d9025e12d806f0f5a21cc5d68a73146e29fc523808b9c06022a037c12f1ff5019e890915f1e11015e000906d07621efc377865f025e1eb451b8bd9148d015603383b10f7e000402a81350c8a14442ad8529049d015670a9121062900060028001028d014606180f502350006028800100aa1c04037405180a2313a02ac0570002012e0f48cad028d000600281470002015c05b805514ee000452c805714de28a4496805113fa158402580971396070c07e8ce5102a02d205bc5a100a2025c05b40558002015c028809700aa168405bc1451d41015602b8001009602dc02a40978b76) (ReplayFast.packedGroup 6 0xff40e4802b0052096c00f800d0bc6009a015c93d22ae447405785e71896063a014c00704b62eb449e800d004e178c15880a7029d009e0768fbb0f5a31945398099138d00363d6800d14e5008e0568000803f093c15880ab2081003e807800f000e000400f818701d20c0c03681ff011e08342d086ef049e19842f181a4803f003c003801f0f9e1eb404e87c92155007e2d080b30ae1003e00f800f000e06b42b88077041a15bc09b8570803f003c80780010756001c10686ef0f5a29ac6eb9077013a1f24319871120a60f1c0d981d102fa032c034400f801e001c8078001041a02b437790530f5a00da007c00106ae0eec0038a6d013a0f1c1ee8a1101d2024c5a6800f05ba00fa00dc001077625b2008c113000100365ec8a36800f051c07f8001800a0002001c5db090100060a38001002200bc3a58a8314d63edc0018a55000e003453c801b13f200a4821400d8e0200ec3c68b7d019627e4014810e8007179c03787cd0afa311c41b819300a900060008007005e00443d68a2914de003400f89fd1d02009c0a3857914fa02844968023005227940a58acd19ce2acc1e88727039606fc0fb81fd10a6315c001810680531c0436582fd060e1efc1c8832b02da3782011ca7d0bc6008c4f2814b1566065c2938116804f29f453780a1125a1c0452c8199014a051c013857f0afa2f4c246810514760ae40f186c9078e00a43c0865101ca106c020831480531dfc6a580ca804f29f42f1802313ca08f4765814a80471c0417f401f828e006e01780070e022df2006c02f000e1c0473d81ff04be163a000c001206d001e000801f149600445378a77150628a4496802f0e96006c63d802913fa001c53e86f70d5e05ec0ad8887001a012401389cb13ca1d2c394830517f2072c39382770d0e317c51d847d09161b5c2d7804d004604442704027819e388c15e400d949624b463d86f70d5e1d2c52c8bd3014a08c431981bb046d001e00f802913fa00440008a4b145229bc00d8c7b005e001c5258a771b6e24b4672815b104a05ec443874b0092279400689cb008e01fc51d812f159e2c0c71184c1065218ac131400d8386014463382a717d5001e00f802913fa00440008a2914de006c5258a771b6e31ec4968a5919ca055444f857d0afe1a0c0a4800d000e08241bb8663160619842b18493010607aa006ca59020624b4672815b02aa292c0298027091200f433181cb012e0ca4006834e8053006c000801f149600445378a77150628a4496802f0e96051c6db8473005629f401481c31396012c4f2895504762acc39380348057000400f8a4b002229bc53b8a83003636dc0a38327145231ec496802f00e629642bf857d211e040c0a48c4b009600ac4f284891a0e0aa403e834d1ed100a61ba8a4b14ee1bdc1938c7b125a18cc02f8065005208c200dc001003e292c0088a6f14ee2a0c514892d005e1d2c02c8a7d0dee051c0388c4f1d021abc00d817b0092221c394830517f206e4393886080e300445378a29005e00045258a7708e61ec453e86f7125a1d2c03889cb009627944aa823b1b0e2b3415b911b040501c61938a4b14ee29f437b892d0386028c038805f0566056c52c82bf03b234da038c375064e15e45258a7714fa070c02f86f7125a1ca4038806502b6095c56682491b0d01c60e185dd019a18d407c81da80cb0acc0bd8ec080bf1be425e40499b6e3a0465c820f00ca05ac0678663065622dc413804880b3000400f8a4b002229bc53b8db7028e28a4496802f0e9601640398c4f1d023394032816b116e209c02f8cb9041e033c331832b0093158c024405f925a017c51d82bd00e2272a02fc455159e2fac312910e80b3007c5148001149600445378a771b6e051c4968a590292179401580591d0233940aa815b037204643e5834f081608fc313821c8057007c5148001149600445378a771b6e2a0c496802f0e960c9c18d83b108e600ac4f2805f010217740e08f6501e20f3c172408192aa031403ec351069e11dc081823501a5017e08a88fd03de162a015c2570056272c025c35d077100ae0e180fd04fd007e8108001002201f400f802f0e9634fc0a387cf0f5a31ec4918a731f6e29e46db87cd064604cc3958acd02f6020200fc8731f8601f402f801f009600bc3a587af18f61eb44918fb7141e1f34039871113f236dc6728f2d00560b4c1198a3718ea371c4f0404b8d0600bc3a587ad14aa3edc2be804b0f9901f6439808b00fa00bc3a580011a7e17b42f587c50f923f0c3d6892314f20c8c55980a11b6e0214040c035110e0202045cfc3011601f42f1802f00220004046801f175a1eb44fc8fb706a200ac0798a3700e2053a00dc6f7003502360178073028d022e03e80898bce1d5a03ec011153901ce03d8b7d076224a40af8f0880bf004454d4057a3162dbc2f585ed0f5e089c740820900f200c416790b48097149402b402f805e0044025402f90e6051c008824300e6414c5958fbb005e15e454d805f0f5a29cc53c868900ba1a1c6fd807d13f2380c0d882db114202241eb83d50f9207b443f40899b422ddc2f682cb0252102c313856480fb00440f483b10456023202fc0011a8900be008824300e63eec595802f15361eb452a8a7314f2179c63d805e80e7051c00881e9195a00441068073002200043778d1700fa090c0618d3f20da))) (q (ReplayFast.packedGroup 6 0x460f88010801f00340018a83001227f40038a6f150a24b400083fd04ae0d8c0078a4b002629f418c8729156a08cc00a8a3b0da20134143828903fe0bcc6ac832a802b152c7468e77055a3a0416b4013800200341b180090c9e1ae40098271002a07e40e987bf04ba00e40a380eb0a660092009c0090d72193c00189fd000e003c525800d150629bc542892d1476004c52c81491d02005c16c811500020ff43778bfd017e1c6400f81c51701005e003800314de2a1451d854b001200040068363041a00041d586ef15fe1d6c0e980eb004a0bcc299812c80271ae478b864f00761e34009919315fa02f40ff82b106560a541c887bf00c60544385805a8027193c00083fd06ea032c030871117fa39dc3778de30451003e000800d06c60024001800714de2a1406e8a3b0022152c0ce85a520661ae409186ef15fe1d6c1df81d301c60bcc1848575040e11a40ae400d80062a0c00489fd000e29bc542892d00020ff44e5800d13ca38bc71681b51ee629f400e8a3b0a9637f40fd84450026003c525401380020eac06a87bf0aea2bfc735818500260e2a006c007000629bc4fe89cb0012196c542892d04ae00345258bcd019e319c0ff82af002e29f418c8c5f04de08544358e8102f5005e4e589fd1496033c35c8b91088a00f2006c257000e000c53789fd13962a0c0048a85125a00041fe80dd1476152c0068a7d06321ca44848e8d055a39dc37782d7041a2fb450a400d8012037400180070002048c57f800d035a06040ce400d8f1a002435c800301ba28ec0038a6f150a00043778aff17fa0efc388813b0f420184141810b1c5500260018a8514ee001c54186f1002d000e001800d0012001c807801980020d644d5870b041900267dd900f00020eac0048019000e006c717800d00060ff41068aff0f5a074c0af892313f22784523818b01820cb4197820b04f6159a00dd00f001a0004001801b009a1b441b18007075632b41068aff03a6057c043818b01821eb44fc832f03fe0a2c14384191aea0a0200dc01b201d007e1b1864f0d723c5c158824f1aa240ac3a481d302ba464c01d82051ef2050a00dc001003207241d58375000e2eb40048257001a000c1fe820d0dde2bfc3d6816f03a6057c4fc8a371bae062c5fe875b01820cb439182ab05ae09ec228856a803300340018e630006001c006900f0023083406d8aff0b4a0602006cfbb0006001c0068011201e00041dd8ba1003e0c6c20a838902be2bfc106400b80761e34005807b003100460068e2f0042008c0448021001a004471780230bc6000c00d802520d5008e3d68027148d006e0068011000e000c01d81470f1a006a010c007001a00aa00dc0cb171a129400cc1f3035602a2006c0030352000c000800d0032047c6274019801a001c0d681a10ae100360018007001a414c011400d802206d40018007000207c4086900f00761e3400083ab171a032c106800d0dde09cc3d6871120ed00460018007000200641dd8011003608947af8d490202078482981d71c2a01d486490c719da44d200cc007003200a40158089004100ae5d689c113e6429452080cf179a319c2b38f5b055e02c2014c0070032000c06e900f1fc6000c06e80070002048c0c08afe8033002400c80210bc6000c0a3802580020eac03582b08043008400040198032414c001800700473aac3d68001027e41da010d00f0f5e009c0e440198042001c3c680030d720024000803b004641344f687af07560834065802715fe0064252819e8047001c001802303fe00ec3c6864f06560cbc1c880c10f7e2bfc3858161029e0a540a8900f062203aa011c64f0cf62e4457f833102d900863c680030d72193c0048007013a0f1c0108219044607d410c8eab000200ec0918aff0cee0efc2b785751cd6035c1c5919280432e442c4900e8007000c0a34009800e2a6a001cfbb1f86000c00080210046002477d83a503fe323c51b8b03148d008e1ba8b2900020ff43d68c4f1fba089a010c003000200840048efb074a07fc05a81c88043000c003837515360004594802103920ff4627822704120844018827b225a197c377820c804300041b183ab022a001c04e87bf0f5a0f1c0c88d1701de28dc2dd856f0122118406583a68007403c0108003000e008c3d68a6b138e0094014888514a900a618d800107562df468b807b00ce056431c40238006001c010831b00022a6c04e83c7152e024c3b9863901ce008c2f188e5049d008e3d68025004642aa012d0532089008e1498d1c8043000c00083ab189e3f0c3df87ad0dde0492007cbcd04f62f42006c39b05be00fc01040038052421c00380290006003c0068023218e17ac2f690b90f5e2cac50589b5141a1c6c8bd868900ba028c03c40038052421c0148007001e431c0068001077642e419382570f5e000c50589b50f7a008c89b871b18be1a2402e87bf004a05c2014c001001a0d5c007801e801b403c007800700020dd40e48a9b0052179c7dd8757000e003c1ba800103922a6c01485e3001a2eb43d68c4f0f8a00ac00083fd14e6015c53c402b8d8a12840a780f3014e09341bc80430f5a271c190811c80533eec013cbad00020ff43d689c713f204cc5e68c670f7a0abc13d8240801b003c000800d06ae403c00fc00107760c6c42282f111d500360a38001000e003c5d6893d0356) (q (ReplayFast.packedGroup 3 0x3c0038a8514960034537892d1396013c0058a59029206dc62580fd0146178c2f2858108fa004c51d86b709c6233c12740138a9601146fe8109088a1d6c56e826480230024000800d1a92051a007c00903520036004800313fa001c5378a85125a0004541800d001e27947178e2d07563dcc53e80111496004c35b801501821efc00083ab15fe074c0af818a802b00041fe832f065a07fc105827b005a2e42009c00700060024006800f1c5a2a1454189e513fa3dcc53e8011149600041d58a6f125a28ec3df854b03f600cc00083ab0dde2bfc5fe875b02de074c0af8717031603041978e6504b207dc1a7819506a5) (ReplayFast.packedGroup 1 0x890d000a000c542801113ca001c7208a7c800f001c004800d001600640a3400b8012193c001801113ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2156231 : (runProg 6 (evenMask 217) (s2156231,get4 s2156231 0) p2156231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h27 h28 h44 h45 h52 h58 h59 h61 h64 h91 h105 h110 h117 h122 h125 h126 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2156231 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 Z3304 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z4078,Z847,Z847⟩,Z1590,Z2414⟩,⟨⟨(R u7 Z295 7),Z3545,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,(R Z4159 u117 117),Z998,Z998⟩,Z1749,(R Z2593 u122 122)⟩,⟨⟨Z487,Z3912,Z487,Z487⟩,Z1181,(R u6 Z1921 6),(R u126 Z2790 126)⟩,⟨⟨(R u70 Z664 70),Z3988,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3328,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z4095,Z882,Z882⟩,Z1634,Z2434⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3644,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1055 u69 69) u117 117),Z1780,Z2632⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3928,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R u121 Z1260 121),(R u7 Z1973 7),Z2814⟩,⟨⟨(R u71 Z720 71),Z4004,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1505 u62 62),Z2251,Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3386,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,Z4115,Z911,Z911⟩,(R u65 Z1685 65),Z2480⟩,⟨⟨Z421,Z3749,Z421,Z421⟩,(R u70 Z1099 70),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2681⟩,⟨⟨Z575,Z3948,Z575,Z575⟩,Z1312,Z2017,(R Z2853 u117 117)⟩,⟨⟨Z755,Z4024,Z755,Z755⟩,(R u126 Z1525 126),Z2267,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3471,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R (R Z4135 u45 45) u117 117),(R (R (R Z973 u28 28) u52 52) u148 148),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,Z1721,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z459,Z3872,Z459,Z459⟩,(R u71 Z1144 71),Z1849,Z2697⟩,⟨⟨Z618,Z3967,Z618,Z618⟩,Z1417,Z2117,Z2888⟩,⟨⟨Z790,(R Z4043 u117 117),Z790,Z790⟩,(R u27 Z1553 27),(R (R Z2354 u45 45) u62 62),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3309,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z4082,Z854,Z854⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),Z2419⟩,⟨⟨(R u71 Z302 71),Z3551,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1002,Z1757,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z501,Z3916,Z501,Z501⟩,Z1190,(R u70 Z1935 70),(R u126 Z2794 126)⟩,⟨⟨(R u70 Z676 70),Z3992,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1477 u125 125),Z2203,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3355,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z4101,Z892,Z892⟩,Z1638,Z2444⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3651,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1069 6),Z1794,Z2642⟩,⟨⟨Z557,Z3932,Z557,Z557⟩,Z1286,(R u71 Z1988 71),Z2819⟩,⟨⟨(R u71 Z727 71),Z4008,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1510,Z2255,(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z163,Z3413,Z163,Z163⟩,⟨Z925,Z4119,Z925,Z925⟩,Z1696,(R Z2485 u110 110)⟩,⟨⟨Z431,Z3810,Z431,Z431⟩,Z1105,Z1830,Z2685⟩,⟨⟨Z579,Z3954,Z579,Z579⟩,(R Z1320 u122 122),Z2025,(R Z2858 u117 117)⟩,⟨⟨Z763,Z4028,Z763,Z763⟩,(R u27 Z1535 27),Z2272,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3491,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z4141,Z979,Z979⟩,Z1727,Z2568⟩,⟨⟨Z468,Z3898,Z468,Z468⟩,(R u71 Z1152 71),(R (R Z1874 u5 5) u45 45),(R u61 Z2714 61)⟩,⟨⟨(R Z627 u69 69),Z3971,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2899⟩,⟨⟨(R u1 Z804 1),Z4050,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1564,Z2389,(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z4086,Z863,Z863⟩,Z1616,Z2424⟩,⟨⟨(R u71 Z310 71),Z3610,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1025 u5 5),Z1768,Z2621⟩,⟨⟨(R Z525 u91 91),Z3920,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1207,(R u70 Z1947 70),Z2806⟩,⟨⟨(R u7 Z694 7),Z3996,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,Z2216,Z3052⟩⟩,⟨⟨⟨Z88,Z3373,Z88,Z88⟩,⟨Z897,Z4105,Z897,Z897⟩,(R u1 Z1647 1),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3689,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u6 Z1076 6),Z1799,Z2646⟩,⟨⟨Z563,Z3940,Z563,Z563⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u71 Z1997 71),Z2830⟩,⟨⟨Z735,Z4015,Z735,Z735⟩,(R u126 Z1514 126),Z2259,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨Z189,Z3424,Z189,Z189⟩,⟨(R Z945 u91 91),Z4125,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1704,(R u121 Z2522 121)⟩,⟨⟨Z440,Z3824,Z440,Z440⟩,(R u7 Z1118 7),Z1837,Z2689⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3958,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59) u155 155),Z2035,Z2875⟩,⟨⟨Z775,Z4035,Z775,Z775⟩,(R u27 Z1540 27),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3243⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3500,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z4147,Z984,Z984⟩,Z1736,Z2579⟩,⟨⟨Z473,Z3902,Z473,Z473⟩,Z1158,Z1883,Z2754⟩,⟨⟨(R u6 Z641 6),Z3978,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1425 u91 91),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2907⟩,⟨⟨(R u65 Z826 65),(R Z4054 u45 45),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1576,Z2401,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z4091,Z875,Z875⟩,Z1622,Z2430⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3635,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1035,Z1774,Z2626⟩,⟨⟨Z532,Z3924,Z532,Z532⟩,Z1215,(R u7 Z1965 7),Z2810⟩,⟨⟨(R u7 Z706 7),Z4000,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,(R Z2220 u105 105),Z3088⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3380,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z903 27),Z4109,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1673 65),Z2468⟩,⟨⟨(R u65 Z405 65),Z3742,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1091 70),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2677⟩,⟨⟨Z567,Z3944,Z567,Z567⟩,Z1300,(R u71 Z2003 71),Z2840⟩,⟨⟨Z746,Z4020,Z746,Z746⟩,Z1519,Z2263,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3443,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z4131,Z952,Z952⟩,Z1715,(R Z2537 u117 117)⟩,⟨⟨Z450,Z3866,Z450,Z450⟩,(R u7 Z1129 7),Z1842,Z2693⟩,⟨⟨Z610,Z3963,Z610,Z610⟩,Z1413,Z2059,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z784,(R Z4039 u45 45),Z784,Z784⟩,(R u27 Z1545 27),(R (R Z2328 u105 105) u125 125),Z3247⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3519,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,(R Z4153 u117 117),Z992,Z992⟩,Z1744,(R Z2588 u122 122)⟩,⟨⟨(R u27 Z480 27),Z3906,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1172,Z1905,Z2760⟩,⟨⟨(R u6 Z650 6),Z3982,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1449 u25 25) u157 157),Z2170,Z2911⟩,⟨⟨(R u65 Z834 65),(R Z4058 u117 117),(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1585 u91 91),Z2410,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z3305 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z4079,Z849,Z849⟩,Z1595,Z2415⟩,⟨⟨(R u7 Z297 7),Z3546,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,(R Z4161 u117 117),Z999,Z999⟩,Z1751,Z2594⟩,⟨⟨(R u27 Z490 27),Z3913,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1184,(R u6 Z1923 6),Z2791⟩,⟨⟨(R u70 Z667 70),Z3989,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1466,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3351,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z4096,Z884,Z884⟩,Z1635,Z2435⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3645,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1057,Z1784,Z2636⟩,⟨⟨Z554,(R Z3929 u117 117),Z554,Z554⟩,(R u121 Z1261 121),(R u7 Z1976 7),Z2815⟩,⟨⟨(R u71 Z721 71),(R Z4005 u117 117),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1506 u62 62),Z2252,(R Z3099 u122 122)⟩⟩,⟨⟨⟨Z141,Z3388,Z141,Z141⟩,⟨(R u27 Z913 27),Z4116,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1687 u105 105),(R Z2482 u110 110)⟩,⟨⟨Z424,Z3754,Z424,Z424⟩,(R u70 Z1100 70),Z1827,Z2682⟩,⟨⟨Z576,Z3951,Z576,Z576⟩,(R Z1317 u122 122),Z2019,(R Z2854 u117 117)⟩,⟨⟨Z758,Z4025,Z758,Z758⟩,(R u126 Z1526 126),Z2268,Z3211⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3472,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R Z4136 u45 45),(R (R (R Z975 u28 28) u52 52) u148 148),(R (R (R Z975 u28 28) u52 52) u148 148)⟩,Z1722,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z460,Z3895,Z460,Z460⟩,(R u71 Z1146 71),Z1850,Z2698⟩,⟨⟨Z619,Z3968,Z619,Z619⟩,Z1418,Z2135,Z2889⟩,⟨⟨Z792,Z4044,Z792,Z792⟩,Z1558,Z2382,(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3310,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z4083,Z856,Z856⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2420⟩,⟨⟨(R u71 Z303 71),Z3599,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1003,Z1758,(R (R (R Z2617 u49 49) u52 52) u179 179)⟩,⟨⟨Z504,Z3917,Z504,Z504⟩,Z1194,(R u70 Z1938 70),(R u126 Z2796 126)⟩,⟨⟨(R Z682 u110 110),Z3993,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1478 u125 125),Z2204,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3357,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z4102,Z894,Z894⟩,Z1639,Z2450⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3661,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1071 6),Z1795,Z2643⟩,⟨⟨Z559,Z3934,Z559,Z559⟩,(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),(R u71 Z1991 71),Z2823⟩,⟨⟨(R u71 Z729 71),Z4010,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u126 Z1511 126),Z2256,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z164,Z3415,Z164,Z164⟩,⟨Z928,Z4122,Z928,Z928⟩,Z1698,Z2486⟩,⟨⟨Z433,Z3816,Z433,Z433⟩,Z1110,Z1831,Z2686⟩,⟨⟨Z580,Z3955,Z580,Z580⟩,(R Z1321 u122 122),Z2028,Z2859⟩,⟨⟨Z768,Z4031,Z768,Z768⟩,Z1537,Z2274,Z3231⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3495,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,(R Z4142 u117 117),Z980,Z980⟩,Z1730,Z2570⟩,⟨⟨Z469,Z3899,Z469,Z469⟩,(R u71 Z1153 71),(R (R Z1876 u5 5) u45 45),(R u61 Z2715 61)⟩,⟨⟨(R Z628 u69 69),Z3972,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1422 u91 91),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2900⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4051,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1569,Z2390,(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z4087,Z866,Z866⟩,Z1617,Z2425⟩,⟨⟨(R u71 Z311 71),Z3613,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1027 u5 5),Z1769,Z2623⟩,⟨⟨(R Z526 u91 91),(R Z3921 u45 45),(R Z526 u91 91),(R Z526 u91 91)⟩,Z1210,(R u70 Z1950 70),Z2807⟩,⟨⟨(R u7 Z695 7),(R Z3997 u45 45),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1482,(R Z2217 u105 105),Z3083⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3375,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z4106,Z898,Z898⟩,(R u1 Z1653 1),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z396 65),Z3690,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1077 6),Z1800,Z2674⟩,⟨⟨Z564,Z3941,Z564,Z564⟩,Z1296,(R u71 Z1999 71),Z2837⟩,⟨⟨Z739,Z4016,Z739,Z739⟩,(R u126 Z1516 126),Z2260,(R (R u61 (R Z3129 u45 45) 61) u62 62)⟩⟩,⟨⟨⟨Z190,Z3425,Z190,Z190⟩,⟨(R Z949 u91 91),Z4126,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1705,(R u121 Z2523 121)⟩,⟨⟨Z442,Z3825,Z442,Z442⟩,(R u7 Z1120 7),Z1839,Z2690⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3959,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59) u155 155),Z2038,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z777,Z4036,Z777,Z777⟩,(R u27 Z1541 27),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3244⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3501,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,(R Z4148 u117 117),Z986,Z986⟩,Z1741,Z2580⟩,⟨⟨Z474,Z3903,Z474,Z474⟩,Z1163,Z1889,Z2756⟩,⟨⟨(R u6 Z644 6),Z3979,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1426 u91 91),(R (R Z2167 u105 105) u122 122),Z2908⟩,⟨⟨(R u65 Z828 65),Z4055,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1581 u91 91),(R Z2406 u45 45),Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3324,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z4092,Z876,Z876⟩,Z1626,Z2431⟩,⟨⟨Z315,Z3639,Z315,Z315⟩,Z1041,Z1775,Z2627⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3925,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,(R u121 Z1249 121),(R u7 Z1967 7),Z2811⟩,⟨⟨(R Z709 u143 143),Z4001,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1487,Z2221,Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3382,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z4112,Z905,Z905⟩,(R u65 Z1676 65),Z2469⟩,⟨⟨(R u65 Z408 65),Z3743,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1093 70),(R (R Z1821 u44 44) u164 164),Z2678⟩,⟨⟨Z568,Z3945,Z568,Z568⟩,Z1301,(R u71 Z2004 71),Z2841⟩,⟨⟨Z749,Z4021,Z749,Z749⟩,(R u126 Z1520 126),Z2264,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3446,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z954,(R Z4132 u45 45),Z954,Z954⟩,Z1716,Z2541⟩,⟨⟨Z451,Z3867,Z451,Z451⟩,(R u7 Z1130 7),Z1846,Z2694⟩,⟨⟨Z612,Z3964,Z612,Z612⟩,Z1414,Z2060,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z786,Z4040,Z786,Z786⟩,(R u27 Z1546 27),Z2340,Z3254⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3521,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z993,Z4154,Z993,Z993⟩,Z1745,(R Z2589 u122 122)⟩,⟨⟨Z481,Z3907,Z481,Z481⟩,Z1174,(R u6 Z1912 6),Z2765⟩,⟨⟨(R u6 Z651 6),Z3983,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1455,Z2188,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z837 65),Z4059,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1586 u91 91),Z2411,(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3306 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z850,Z4080,Z850,Z850⟩,Z1601,Z2416⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3547,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z4164,Z1000,Z1000⟩,Z1752,Z2613⟩,⟨⟨(R u27 Z493 27),Z3914,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1186,(R u6 Z1924 6),Z2792⟩,⟨⟨(R u70 Z670 70),Z3990,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1471,Z2201,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3352,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,(R Z4097 u117 117),Z886,Z886⟩,Z1636,Z2437⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3647,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1060 6),Z1786,Z2640⟩,⟨⟨Z555,(R Z3930 u117 117),Z555,Z555⟩,(R Z1263 u91 91),(R u7 Z1977 7),Z2817⟩,⟨⟨(R u71 Z723 71),(R Z4006 u117 117),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1508,Z2253,(R Z3100 u122 122)⟩⟩,⟨⟨⟨Z161,Z3390,Z161,Z161⟩,⟨(R u27 Z916 27),Z4117,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1693,(R Z2483 u110 110)⟩,⟨⟨Z425,Z3756,Z425,Z425⟩,(R u70 Z1102 70),Z1828,Z2683⟩,⟨⟨Z577,Z3952,Z577,Z577⟩,(R Z1318 u122 122),Z2022,(R Z2855 u117 117)⟩,⟨⟨Z760,Z4026,Z760,Z760⟩,Z1528,Z2269,(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3488,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R Z4139 u45 45),(R (R (R Z977 u28 28) u52 52) u148 148),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,Z1724,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z463,Z3896,Z463,Z463⟩,(R u71 Z1148 71),Z1851,Z2699⟩,⟨⟨Z622,(R Z3969 u117 117),Z622,Z622⟩,Z1419,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2890⟩,⟨⟨(R u1 Z795 1),Z4047,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1562,Z2387,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3315,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z4084,Z858,Z858⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2421⟩,⟨⟨(R u71 Z308 71),Z3602,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1004,Z1760,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z507,Z3918,Z507,Z507⟩,Z1196,(R u70 Z1941 70),(R u126 Z2797 126)⟩,⟨⟨Z686,Z3994,Z686,Z686⟩,(R Z1479 u125 125),Z2214,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3359,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z4103,Z895,Z895⟩,Z1640,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z368,Z3663,Z368,Z368⟩,(R u6 Z1073 6),Z1797,Z2644⟩,⟨⟨Z560,Z3937,Z560,Z560⟩,(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),(R u71 Z1993 71),Z2824⟩,⟨⟨(R u71 Z730 71),Z4013,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1512,Z2257,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨Z187,Z3417,Z187,Z187⟩,⟨Z931,(R Z4123 u45 45),Z931,Z931⟩,Z1699,(R Z2487 u110 110)⟩,⟨⟨Z434,Z3817,Z434,Z434⟩,(R u7 Z1113 7),Z1833,Z2687⟩,⟨⟨Z581,Z3956,Z581,Z581⟩,(R u27 Z1339 27),Z2033,Z2863⟩,⟨⟨Z771,Z4032,Z771,Z771⟩,Z1538,Z2275,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3496,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z4143,Z981,Z981⟩,Z1731,Z2573⟩,⟨⟨Z471,Z3900,Z471,Z471⟩,(R u71 Z1155 71),Z1879,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R Z631 u69 69),Z3974,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1423 u91 91),Z2158,Z2902⟩,⟨⟨(R u65 Z821 65),Z4052,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1570,Z2392,(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z4089,Z868,Z868⟩,Z1620,Z2427⟩,⟨⟨(R u71 Z312 71),Z3632,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1028 u5 5),Z1772,Z2624⟩,⟨⟨Z527,(R Z3922 u45 45),Z527,Z527⟩,Z1212,(R Z1952 u110 110),Z2808⟩,⟨⟨(R u7 Z703 7),(R Z3998 u45 45),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1483,(R Z2218 u105 105),Z3085⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3376,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z900 27),Z4107,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z399 65),Z3691,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1086 70),Z1803,Z2675⟩,⟨⟨Z565,Z3942,Z565,Z565⟩,Z1297,(R u71 Z2000 71),Z2838⟩,⟨⟨Z743,Z4018,Z743,Z743⟩,(R u126 Z1517 126),Z2261,(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3427,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z950 u91 91),(R Z4127 u117 117),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1707,(R u121 Z2528 121)⟩,⟨⟨Z443,Z3854,Z443,Z443⟩,(R u7 Z1122 7),Z1840,Z2691⟩,⟨⟨Z607,Z3960,Z607,Z607⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),Z2048,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z778,Z4037,Z778,Z778⟩,Z1543,(R (R Z2326 u110 110) u125 125),Z3245⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3505,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z4149,Z988,Z988⟩,Z1742,Z2583⟩,⟨⟨(R u27 Z477 27),Z3904,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1168,(R (R Z1901 u69 69) u117 117),Z2757⟩,⟨⟨(R u6 Z647 6),Z3980,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2909⟩,⟨⟨(R u65 Z830 65),Z4056,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1582 u91 91),(R Z2408 u45 45),Z3297⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3326,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,(R Z4093 u45 45),Z878,Z878⟩,Z1628,Z2432⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3641,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1053 u69 69) u117 117),Z1777,Z2629⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3926,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R u121 Z1251 121),(R u7 Z1968 7),Z2812⟩,⟨⟨(R u71 Z714 71),Z4002,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1492,(R Z2222 u105 105),Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3384,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z907 27),Z4113,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1679 65),Z2470⟩,⟨⟨(R u65 Z411 65),Z3745,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1095 70),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2679⟩,⟨⟨Z569,Z3946,Z569,Z569⟩,Z1303,Z2011,Z2849⟩,⟨⟨Z751,Z4022,Z751,Z751⟩,(R u126 Z1522 126),Z2265,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3469,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,(R Z4133 u45 45),Z957,Z957⟩,Z1718,Z2560⟩,⟨⟨Z454,Z3868,Z454,Z454⟩,(R u71 Z1139 71),Z1847,Z2695⟩,⟨⟨Z613,Z3965,Z613,Z613⟩,Z1415,Z2061,Z2886⟩,⟨⟨Z787,Z4041,Z787,Z787⟩,(R u27 Z1547 27),Z2342,Z3257⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3524,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z4157,Z995,Z995⟩,Z1746,(R Z2591 u122 122)⟩,⟨⟨(R u27 Z484 27),Z3908,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1176,(R u6 Z1918 6),Z2766⟩,⟨⟨(R u6 Z653 6),Z3984,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1457,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨⟨Z840,Z4062,Z840,Z840⟩,Z1587,Z2412,(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3307,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z852,(R Z4081 u45 45),Z852,Z852⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),Z2418⟩,⟨⟨(R u71 Z301 71),Z3550,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1001,Z1754,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z496,Z3915,Z496,Z496⟩,Z1187,(R u6 Z1925 6),(R u126 Z2793 126)⟩,⟨⟨(R u70 Z673 70),Z3991,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),Z2202,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3353,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z4098,Z889,Z889⟩,Z1637,Z2439⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3649,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1063 6),Z1789,Z2641⟩,⟨⟨Z556,Z3931,Z556,Z556⟩,Z1269,(R u7 Z1978 7),Z2818⟩,⟨⟨(R u71 Z726 71),Z4007,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1509,Z2254,(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z162,Z3412,Z162,Z162⟩,⟨Z921,(R Z4118 u117 117),Z921,Z921⟩,Z1695,(R Z2484 u110 110)⟩,⟨⟨Z428,Z3757,Z428,Z428⟩,(R u70 Z1103 70),Z1829,Z2684⟩,⟨⟨Z578,Z3953,Z578,Z578⟩,(R Z1319 u122 122),Z2023,(R Z2856 u117 117)⟩,⟨⟨Z761,(R Z4027 u117 117),Z761,Z761⟩,Z1534,Z2270,(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3489,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z4140,Z978,Z978⟩,Z1725,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z466,Z3897,Z466,Z466⟩,(R u71 Z1150 71),Z1852,(R u61 Z2702 61)⟩,⟨⟨Z625,(R Z3970 u117 117),Z625,Z625⟩,Z1420,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2896⟩,⟨⟨(R u1 Z798 1),Z4049,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1563,Z2388,(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,(R Z4085 u117 117),Z860,Z860⟩,Z1614,Z2422⟩,⟨⟨(R u71 Z309 71),Z3603,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1009,Z1763,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z521 u91 91),Z3919,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1200,(R u70 Z1944 70),(R Z2802 u117 117)⟩,⟨⟨(R u7 Z691 7),Z3995,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1480 u125 125),Z2215,(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3372,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,(R Z4104 u45 45),Z896,Z896⟩,(R u1 Z1644 1),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z370 1),Z3670,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1074 6),Z1798,Z2645⟩,⟨⟨Z562,Z3938,Z562,Z562⟩,(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),(R u71 Z1994 71),Z2829⟩,⟨⟨(R u71 Z732 71),Z4014,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,Z2258,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨Z188,Z3420,Z188,Z188⟩,⟨Z937,Z4124,Z937,Z937⟩,Z1701,(R u121 Z2516 121)⟩,⟨⟨Z437,Z3823,Z437,Z437⟩,(R u7 Z1116 7),Z1834,Z2688⟩,⟨⟨Z592,Z3957,Z592,Z592⟩,(R (R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59) u155 155),Z2034,Z2869⟩,⟨⟨Z772,Z4034,Z772,Z772⟩,(R u27 Z1539 27),Z2317,Z3242⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3498,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z982,Z4146,Z982,Z982⟩,Z1733,Z2577⟩,⟨⟨Z472,Z3901,Z472,Z472⟩,(R u71 Z1156 71),Z1880,Z2753⟩,⟨⟨Z633,Z3977,Z633,Z633⟩,(R Z1424 u91 91),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2903⟩,⟨⟨(R u65 Z824 65),Z4053,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,Z2399,(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z4090,Z873,Z873⟩,Z1621,Z2429⟩,⟨⟨(R u71 Z313 71),Z3633,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1032,Z1773,Z2625⟩,⟨⟨Z528,Z3923,Z528,Z528⟩,Z1213,Z1958,Z2809⟩,⟨⟨(R u7 Z704 7),Z3999,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1484,(R Z2219 u105 105),Z3087⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3378,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,(R Z4108 u117 117),Z902,Z902⟩,(R u65 Z1670 65),Z2467⟩,⟨⟨(R u65 Z402 65),Z3696,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1089 70),Z1812,Z2676⟩,⟨⟨Z566,Z3943,Z566,Z566⟩,Z1298,(R u71 Z2002 71),Z2839⟩,⟨⟨Z745,Z4019,Z745,Z745⟩,Z1518,Z2262,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3441,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z4128,Z951,Z951⟩,Z1710,(R u121 Z2529 121)⟩,⟨⟨Z448,Z3865,Z448,Z448⟩,(R u7 Z1127 7),Z1841,Z2692⟩,⟨⟨Z609,(R Z3962 u45 45),Z609,Z609⟩,Z1412,Z2054,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z781,Z4038,Z781,Z781⟩,Z1544,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3246⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3517,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z4152,Z990,Z990⟩,Z1743,Z2586⟩,⟨⟨Z478,Z3905,Z478,Z478⟩,Z1170,(R (R Z1902 u69 69) u117 117),Z2759⟩,⟨⟨(R u6 Z648 6),Z3981,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u61 Z1443 61),(R (R Z2169 u110 110) u122 122),Z2910⟩,⟨⟨(R u65 Z832 65),Z4057,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1583 u91 91),Z2409,Z3298⟩⟩⟩,⟨⟨⟨⟨Z35,Z3327,Z35,Z35⟩,⟨Z880,Z4094,Z880,Z880⟩,Z1631,Z2433⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3642,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1054 u69 69) u117 117),Z1778,Z2630⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3927,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R u121 Z1252 121),(R u7 Z1971 7),Z2813⟩,⟨⟨(R u71 Z717 71),Z4003,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1493,Z2250,Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3385,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z909 27),(R Z4114 u45 45),(R u27 Z909 27),(R u27 Z909 27)⟩,(R u65 Z1682 65),Z2471⟩,⟨⟨(R Z417 u105 105),Z3746,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1097 70),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2680⟩,⟨⟨Z574,Z3947,Z574,Z574⟩,Z1307,Z2016,Z2850⟩,⟨⟨Z752,(R Z4023 u45 45),Z752,Z752⟩,(R u126 Z1523 126),Z2266,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3470,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z963,(R Z4134 u45 45),Z963,Z963⟩,Z1720,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z457,Z3871,Z457,Z457⟩,(R u71 Z1142 71),Z1848,Z2696⟩,⟨⟨Z616,Z3966,Z616,Z616⟩,Z1416,Z2062,Z2887⟩,⟨⟨Z789,Z4042,Z789,Z789⟩,(R u27 Z1552 27),(R (R Z2353 u45 45) u62 62),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3525,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z996,(R Z4158 u117 117),Z996,Z996⟩,Z1748,(R Z2592 u122 122)⟩,⟨⟨(R u27 Z486 27),Z3911,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1178,(R u6 Z1920 6),(R Z2777 u62 62)⟩,⟨⟨(R u70 Z661 70),Z3987,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1460,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨⟨Z845,Z4077,Z845,Z845⟩,Z1589,Z2413,(R u126 Z3303 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2156231 ok2156231)
