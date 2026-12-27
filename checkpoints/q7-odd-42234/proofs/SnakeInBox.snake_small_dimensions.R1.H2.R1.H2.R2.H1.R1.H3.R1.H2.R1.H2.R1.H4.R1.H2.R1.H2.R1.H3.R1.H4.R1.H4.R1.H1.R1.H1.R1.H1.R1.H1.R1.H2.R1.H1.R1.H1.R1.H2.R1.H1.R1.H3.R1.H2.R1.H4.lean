import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2472160 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227913) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 16107044881) (lf 1368103) (lf 1368103)) (lf 106115557187765) (lf 14967054497)) (node (node (lf 647199) (lf 3178809) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 136354877866086) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595480224) (lf 131957033582760)) (node (node (lf 31338296188951) (lf 3424613) (lf 31338296188951) (lf 31338296188951)) (lf 3557187603) (lf 120410416439491) (lf 61030076833839)) (node (node (lf 6375596059) (lf 12482723845) (lf 6375596059) (lf 6375596059)) (lf 12416622761) (lf 22817570836) (lf 141303956300009))) (node (node (node (lf 873787397950718084) (lf 3227925) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 138548666662936) (lf 26940786663461) (lf 26940786663461)) (lf 7084401006900703232156) (lf 1153042465383121056)) (node (node (lf 663569) (lf 3473729) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 14161633475) (lf 130307900334283)) (node (node (lf 7969822190145161560200) (lf 3162479) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834789) (lf 14027432139) (lf 1080995317645164718)) (node (node (lf 1318945) (lf 16912449541) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 1558296054712582170) (lf 1711436585126035516))) (node (node (node (lf 1237127) (lf 3178785) (lf 1237127) (lf 1237127)) (node (lf 128104984289447) (lf 128654940913716) (lf 128104984289447) (lf 128104984289447)) (lf 106115691405471) (lf 1053968771877191842)) (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 1630279) (lf 7315742797)) (node (node (lf 120409073868947) (lf 3252619) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571364) (lf 6375989323) (lf 132507192074449)) (node (node (lf 3422855203) (lf 589831) (lf 3422855203) (lf 3422855203)) (lf 11584825526706189451290) (lf 8389369947) (lf 7382745150))) (node (node (node (lf 630813) (lf 3522857) (lf 630813) (lf 630813)) (node (lf 10994736874783114616866) (lf 131954281152576) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208974138999439392) (lf 128108608643239)) (node (node (lf 99516339626131) (lf 3424599) (lf 99516339626131) (lf 99516339626131)) (lf 91882494649641645491191824) (lf 1477220814650114056) (lf 139104127639725)) (node (node (lf 10537361557) (lf 3539325) (lf 10537361557) (lf 10537361557)) (lf 1107989974287171734) (lf 1712209) (lf 2023651)) (node (node (lf 1351717) (lf 11274616849) (lf 1351717) (lf 1351717)) (lf 68723839311931) (lf 6376087631) (lf 3195139)))) (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 16912449553) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 103916399665325) (lf 14832836817)) (node (node (lf 1695889) (lf 3359035) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 138554169589866) (lf 7315234853) (lf 7315234853)) (lf 4765294659) (lf 61030211084363)) (node (node (lf 10330428896601853558792) (lf 3359079) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1482931) (lf 981897982156300482) (lf 7449927727)) (node (node (lf 86441664369572614550798358) (lf 589829) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953526425) (lf 22952001606) (lf 141303956054201))) (node (node (node (lf 303109) (lf 3277079) (lf 303109) (lf 303109)) (node (lf 31338833174537) (lf 11274879016) (lf 31338833174537) (lf 31338833174537)) (lf 9298010295745849426076) (lf 811075)) (node (node (lf 1712273) (lf 3391811) (lf 1712273) (lf 1712273)) (lf 7449485359) (lf 4899512387) (lf 129207851638955)) (node (node (lf 50031738707987) (lf 3375473) (lf 50031738707987) (lf 50031738707987)) (lf 31339638464533) (lf 14027432133) (lf 62129856946225)) (node (node (lf 10625612834976808796176) (lf 1105937) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1531963) (lf 121510733373595) (lf 141304224522429))) (node (node (node (lf 79790579942186610048679940) (lf 3195173) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521225897) (lf 105565599039546) (lf 128105521225897) (lf 128105521225897)) (lf 12819325087) (lf 7315431461)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 56630151028807) (lf 8389533805)) (node (node (lf 2214830107) (lf 3449251) (lf 2214830107) (lf 2214830107)) (lf 846777897163456660) (lf 7449862223) (lf 132507057856689)) (node (node (lf 6644097059) (lf 15435874311) (lf 6644097059) (lf 6644097059)) (lf 103916399583387) (lf 8389369933) (lf 17249050873))) (node (node (node (lf 1417361) (lf 3260715) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 15435874376) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744829) (lf 9076870068535266394310)) (node (node (lf 810733705035423876) (lf 3391835) (lf 810733705035423876) (lf 810733705035423876)) (lf 132503030849705) (lf 58829979623499) (lf 1135039063399415980)) (node (node (lf 12684894365) (lf 1089543) (lf 12684894365) (lf 12684894365)) (lf 35737953542169) (lf 12396716465226540220432) (lf 1859763)) (node (node (lf 29140078370853) (lf 12482723857) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860077) (lf 6376087583) (lf 3260675)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 102264782405656) (lf 127005338443943) (lf 127005338443943)) (lf 139100906021021) (lf 14832771233)) (node (node (lf 1433759) (lf 3178813) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 6644359235) (lf 61030076801067)) (node (node (lf 119307280507029) (lf 3506535) (lf 119307280507029) (lf 119307280507029)) (lf 1532083) (lf 6241755211) (lf 132507192090799)) (node (node (lf 14966595743) (lf 15435874309) (lf 14966595743) (lf 14966595743)) (lf 16711622809) (lf 16711884953) (lf 1153058410315055288))) (node (node (node (lf 1351813) (lf 3490073) (lf 1351813) (lf 1351813)) (node (lf 89462576903014139050622984) (lf 131952670539816) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4362592315) (lf 6913024035)) (node (node (lf 3422724115) (lf 3227975) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 565315) (lf 1062978719843958954)) (node (node (lf 102815008792731) (lf 3482023) (lf 102815008792731) (lf 102815008792731)) (lf 11363464596172608782356) (lf 15906480325) (lf 1657386792662171696)) (node (node (lf 10805829785) (lf 11274616839) (lf 10805829785) (lf 10805829785)) (lf 33539064422427) (lf 120410684874907) (lf 140754468700348))) (node (node (node (lf 756683911430455428) (lf 3227943) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560118005452542083208) (lf 128655343566906) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260913) (lf 1603340847549022244)) (node (node (lf 3556941843) (lf 3375445) (lf 3556941843) (lf 3556941843)) (lf 62125695688745) (lf 98531217785703672605851654) (lf 68727060930605)) (node (node (lf 2214830101) (lf 3187075) (lf 2214830101) (lf 2214830101)) (lf 12416508055) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 11208532131) (lf 16107044871) (lf 11208532131) (lf 11208532131)) (lf 855787295844221082) (lf 16980353243) (lf 17249050817))) (node (node (node (lf 1417373) (lf 3309873) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 16912449608) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744801) (lf 9076870068535266164902)) (node (node (lf 10256524826167014998022) (lf 3178845) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132504104607917) (lf 12175328513094859710530) (lf 1957999)) (node (node (lf 14832607389) (lf 1089553) (lf 14832607389) (lf 14832607389)) (lf 66524279119897) (lf 16174948557) (lf 2040055)) (node (node (lf 88253503491431971867082756) (lf 589841) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311925) (lf 14967070879) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 126454038577176) (lf 15503515811) (lf 15503515811)) (lf 139101174472877) (lf 999920078052524192)) (node (node (lf 1187857) (lf 3309887) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 15235326147) (lf 13355938164155175485482)) (node (node (lf 7969714099905612644488) (lf 3457387) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824083) (lf 7315529805) (lf 131407411994799)) (node (node (lf 12819095703) (lf 16107044869) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 52233044189211) (lf 68726792364093))) (node (node (node (lf 188423) (lf 3244315) (lf 188423) (lf 188423)) (node (lf 10920724719606218145800) (lf 105565196386356) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 4228341791) (lf 15504007363)) (node (node (lf 10109040946669330530323) (lf 3424585) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 11879702695) (lf 630853) (lf 68727060930667)) (node (node (lf 120409073885339) (lf 3424627) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447603) (lf 5436465227) (lf 1657386792527724592)) (node (node (lf 12953329817) (lf 12482723847) (lf 12953329817) (lf 12953329817)) (lf 32439015923739) (lf 990912328639266970) (lf 7449862207))) (node (node (node (lf 237573) (lf 3408169) (lf 237573) (lf 237573)) (node (lf 58827831877675) (lf 12885491776) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568176) (lf 1612349146651181126)) (node (node (lf 3557007381) (lf 3490133) (lf 3557007381) (lf 3557007381)) (lf 62126769446957) (lf 126457663250566) (lf 139104396091627)) (node (node (lf 6241361941) (lf 3416479) (lf 6241361941) (lf 6241361941)) (lf 855785096216887446) (lf 14966972615) (lf 9445818464106941382832)) (node (node (lf 12013854883) (lf 16912449543) (lf 12013854883) (lf 12013854883)) (lf 1548349) (lf 16980353229) (lf 17248952513))) (node (node (node (lf 253969) (lf 3424565) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 136354072559706) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115288670369) (lf 136904835915945)) (node (node (lf 711652314142883974) (lf 3318163) (lf 711652314142883974) (lf 711652314142883974)) (lf 8855301943827497320592) (lf 129206509478091) (lf 7584211023)) (node (node (lf 4228128799) (lf 11274616837) (lf 4228128799) (lf 4228128799)) (lf 66524279021593) (lf 119860928987282) (lf 25233924152)) (node (node (lf 99517413531813) (lf 15435874321) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810909) (lf 17248805085) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 16107315312) (lf 56627600613411) (lf 56627600613411)) (lf 106115557187757) (lf 17248805073)) (node (node (lf 9961593105864873607174) (lf 3211577) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 138553901154406) (lf 4094042157) (lf 4094042157)) (lf 9445602264933327044768) (lf 136355080093864)) (node (node (lf 18143619751945) (lf 3457381) (lf 18143619751945) (lf 18143619751945)) (lf 3959840803) (lf 129206509461699) (lf 7449960527)) (node (node (lf 4228112407) (lf 12483338298) (lf 4228112407) (lf 4228112407)) (lf 12416622745) (lf 186923151294484) (lf 136905775456473))) (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 98967321215016) (lf 31338833174565) (lf 31338833174565)) (lf 9298023808194401697964) (lf 1859683)) (node (node (lf 1187977) (lf 3522881) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 15235375299) (lf 130307900334251)) (node (node (lf 1269787) (lf 3285391) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 13758980293) (lf 1076488969238724782)) (node (node (lf 35736342749209) (lf 16912523388) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184537) (lf 1558297154224209946) (lf 1711436585126035516))) (node (node (node (lf 1368199) (lf 3211553) (lf 1368199) (lf 1368199)) (node (lf 128105521160359) (lf 131953475846196) (lf 128105521160359) (lf 128105521160359)) (lf 12953575599) (lf 7315677253)) (node (node (lf 14161207443) (lf 3195211) (lf 14161207443) (lf 14161207443)) (lf 16040452267) (lf 4899528771) (lf 7315742765)) (node (node (lf 837756402579759250) (lf 3375481) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571348) (lf 7449731147) (lf 132507191877809)) (node (node (lf 6644080675) (lf 1105992) (lf 6644080675) (lf 6644080675)) (lf 11584834533905444192282) (lf 6241869853) (lf 7382745150))) (node (node (node (lf 630829) (lf 3162411) (lf 630829) (lf 630829)) (node (lf 10994736881380318609451) (lf 136352327729216) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691421881) (lf 131407277777095)) (node (node (lf 99516339658901) (lf 3473751) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 1477224663142154248) (lf 139104396091597)) (node (node (lf 12684861595) (lf 3383707) (lf 12684861595) (lf 12684861595)) (lf 1107989973884518550) (lf 62127843434569) (lf 2023635)) (node (node (lf 29139809902627) (lf 11275477032) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504365) (lf 778331) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 3260685) (lf 548899) (lf 548899)) (node (lf 11342766243) (lf 16912621692) (lf 11342766243) (lf 11342766243)) (lf 103916399665309) (lf 17248788697)) (node (node (lf 1302663) (lf 3391803) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 136355548954736) (lf 7315365933) (lf 7315365933)) (lf 5033730115) (lf 61030211084331)) (node (node (lf 10330428900450345598984) (lf 3408231) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550840499) (lf 1053955576194228418) (lf 110620845065368920025317422)) (node (node (lf 10805829787) (lf 1089608) (lf 10805829787) (lf 10805829787)) (lf 16711688377) (lf 22952001558) (lf 136904835801273))) (node (node (node (lf 565253) (lf 3408153) (lf 565253) (lf 565253)) (node (lf 31339370061861) (lf 119858042454056) (lf 31339370061861) (lf 31339370061861)) (lf 9298023808193998979228) (lf 811043)) (node (node (lf 1204243) (lf 3457347) (lf 1204243) (lf 1204243)) (lf 3154468903) (lf 4899512387) (lf 1071986469458690250)) (node (node (lf 10404224882845128286226) (lf 3408241) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661720085) (lf 14832771277) (lf 62129856716849)) (node (node (lf 88521357631641) (lf 1187975) (lf 88521357631641) (lf 88521357631641)) (lf 34638710399019) (lf 122610245066955) (lf 139104127525053))) (node (node (node (lf 79791760533807327459983364) (lf 3227941) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6789194545579406164104) (lf 12482838586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 864796144299262110) (lf 195720318304324)) (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 6912811079) (lf 7584194637)) (node (node (lf 1946378261) (lf 3473785) (lf 1946378261) (lf 1946378261)) (lf 12416606375) (lf 14027448523) (lf 132507057660081)) (node (node (lf 3422904355) (lf 15436144742) (lf 3422904355) (lf 3422904355)) (lf 105015911211163) (lf 8389369885) (lf 141304224751809))) (node (node (node (lf 1679505) (lf 3309867) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 15704342600) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389105) (lf 9076870068535266394278)) (node (node (lf 1237015) (lf 3440987) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 58829979639883) (lf 1080994218401956012)) (node (node (lf 14832378013) (lf 1106053) (lf 14832378013) (lf 14832378013)) (lf 66524816023605) (lf 14027448525) (lf 1728691)) (node (node (lf 3020234789) (lf 12483436602) (lf 3020234789) (lf 3020234789)) (lf 68723570860061) (lf 778319) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 105563317338136) (lf 15503532199) (lf 15503532199)) (lf 106115557138605) (lf 17248788641)) (node (node (lf 1695903) (lf 3277117) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 11880144576919061954627) (lf 13355938164705535475786)) (node (node (lf 119307817394327) (lf 3359083) (lf 119307817394327) (lf 119307817394327)) (lf 1466531) (lf 7315497035) (lf 132507192058063)) (node (node (lf 10671579287) (lf 15436128358) (lf 10671579287) (lf 10671579287)) (lf 106115288703145) (lf 16644776088) (lf 1121531562716496056))) (node (node (node (lf 1613957) (lf 3522841) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145828) (lf 136350717116456) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 4362592303) (lf 7181459523)) (node (node (lf 1812127763) (lf 3342663) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 5167980613) (lf 1071985919098699946)) (node (node (lf 120407194837147) (lf 3539313) (lf 120407194837147) (lf 120407194837147)) (lf 11363446580124630417428) (lf 15906611405) (lf 13577312605488510795824)) (node (node (lf 12953329823) (lf 11275395112) (lf 12953329823) (lf 12953329823)) (lf 34638576115755) (lf 999920078253867210) (lf 1153060608667254972))) (node (node (node (lf 237585) (lf 3309863) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 131953878499386) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356162593) (lf 195720318058532)) (node (node (lf 29139004497941) (lf 3391829) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446959) (lf 127007486173379) (lf 8389501005)) (node (node (lf 4093911069) (lf 3219847) (lf 4093911069) (lf 4093911069)) (lf 12819259559) (lf 13893198023) (lf 9445818464107210014896)) (node (node (lf 11476967587) (lf 16107233392) (lf 11476967587) (lf 11476967587)) (lf 855787295844155546) (lf 14832853149) (lf 17249018097))) (node (node (node (lf 1679517) (lf 3277107) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 126458467762266) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171377) (lf 9076870067985174806694)) (node (node (lf 10268893331) (lf 3195229) (lf 10268893331) (lf 10268893331)) (lf 132504104607913) (lf 12175328519692063703115) (lf 62129856929895)) (node (node (lf 8117414157133615939732) (lf 1187973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 1080978823360118928) (lf 2023655)) (node (node (lf 95119098552483) (lf 1187912) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311917) (lf 122610177917086) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 128653061865496) (lf 15503581351) (lf 15503581351)) (lf 139101174472861) (lf 1153043565163249824)) (node (node (lf 139273) (lf 3350935) (lf 139273) (lf 139273)) (lf 12684992677) (lf 13624729795) (lf 131407546245347)) (node (node (lf 7969822190145161576596) (lf 3195245) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482805) (lf 6241755205) (lf 1080995317913796814)) (node (node (lf 14966579351) (lf 16107217008) (lf 14966579351) (lf 14966579351)) (lf 136901614280873) (lf 1558297154291458122) (lf 208915598770268))) (node (node (node (lf 319495) (lf 3277083) (lf 319495) (lf 319495)) (node (lf 10920724719606218129416) (lf 12080185396) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11732417495893935505438) (lf 15504007331)) (node (node (lf 10134659219) (lf 3457353) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 13222035588) (lf 62129722712141)) (node (node (lf 102815008776339) (lf 3473779) (lf 102815008776339) (lf 102815008776339)) (lf 99517816152213) (lf 5436465223) (lf 132507192107217)) (node (node (lf 7084274890716363292816) (lf 12483354682) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11584834534455804051498) (lf 999919527894007962) (lf 901214))) (node (node (node (lf 368645) (lf 3424553) (lf 368645) (lf 368645)) (node (lf 58827831894059) (lf 119859653066816) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779568160) (lf 1612349146651181094)) (node (node (lf 83417800140907063963435012) (lf 3539285) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62126769446953) (lf 40136939708425) (lf 132507057873101)) (node (node (lf 6241624093) (lf 3441021) (lf 6241624093) (lf 6241624093)) (lf 1107989974287270054) (lf 16040714439) (lf 9445818463007429755056)) (node (node (lf 15235080355) (lf 16912539772) (lf 15235080355) (lf 15235080355)) (lf 35738222026805) (lf 16980353181) (lf 1157563659344281792))) (node (node (node (lf 385041) (lf 3473717) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (lf 7121298999747529801888) (lf 136905372803241)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 120410282221763) (lf 7584210991)) (node (node (lf 6375612447) (lf 11275378728) (lf 6375612447) (lf 6375612447)) (lf 11511056563710483300376) (lf 6241689621) (lf 25233924152)) (node (node (lf 774711505958748292) (lf 15436226662) (lf 774711505958748292) (lf 774711505958748292)) (lf 95507501207548606221221916) (lf 14967087265) (lf 3383707))))) (node (node (node (node (node (lf 286727) (lf 3178765) (lf 286727) (lf 286727)) (node (lf 56628003282983) (lf 16643981329) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187741) (lf 14966988961)) (node (node (lf 1302673) (lf 3227961) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 131957099724906) (lf 7315267629) (lf 7315267629)) (lf 9445602263833815416992) (lf 136355549880488)) (node (node (lf 31338296188949) (lf 3506533) (lf 31338296188949) (lf 31338296188949)) (lf 3959840787) (lf 129207314800843) (lf 7449960495)) (node (node (lf 6375596055) (lf 12885426181) (lf 6375596055) (lf 6375596055)) (lf 16711622837) (lf 186923151294484) (lf 141303956185305))) (node (node (node (lf 73733) (lf 3162391) (lf 73733) (lf 73733)) (node (lf 22542605918217) (lf 102265856147496) (lf 22542605918217) (lf 22542605918217)) (lf 9298023808194401697948) (lf 843875)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (lf 3288719399) (lf 8338874188302428700867) (lf 130307900137643)) (node (node (lf 50031738724379) (lf 3309935) (lf 50031738724379) (lf 50031738724379)) (lf 29140480991253) (lf 14832738507) (lf 1974385)) (node (node (lf 35736342732825) (lf 139271) (lf 35736342732825) (lf 35736342732825)) (lf 136901614182553) (lf 122610379350171) (lf 141304224653533))) (node (node (node (lf 1630343) (lf 3277089) (lf 1630343) (lf 1630343)) (node (lf 128104984289445) (lf 136351522422836) (lf 128104984289445) (lf 128104984289445)) (lf 12953575583) (lf 7315677221)) (node (node (lf 12013756563) (lf 3244363) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 56629748359235) (lf 68726792478797)) (node (node (lf 981871590655615122) (lf 3408249) (lf 981871590655615122) (lf 981871590655615122)) (lf 828761849185206420) (lf 6375989319) (lf 141303419347177)) (node (node (lf 2886000675) (lf 14630469639) (lf 2886000675) (lf 2886000675)) (lf 105016045559979) (lf 68725718605901) (lf 7382745150))) (node (node (node (lf 9887797121271134814212) (lf 3195179) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 138551351017536) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421873) (lf 131407277777063)) (node (node (lf 702645114753925252) (lf 3490135) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030849709) (lf 1477224663142137864) (lf 139104396091565)) (node (node (lf 14832345243) (lf 57349) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 62127843418185) (lf 2023603)) (node (node (lf 2751766563) (lf 12080021521) (lf 2751766563) (lf 2751766563)) (lf 33539064504349) (lf 6376087583) (lf 3227907)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 92369177608216) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021045) (lf 14832836769)) (node (node (lf 1433735) (lf 3440955) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 138554572243056) (lf 11879686315) (lf 11879686315)) (lf 6644342851) (lf 59930565173291)) (node (node (lf 10330428900450345582600) (lf 3424615) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12148170915) (lf 1679437) (lf 132507192090855)) (node (node (lf 10805829783) (lf 14630469637) (lf 10805829783) (lf 10805829783)) (lf 12416524441) (lf 22951804950) (lf 1153058410315186392))) (node (node (node (lf 1122437) (lf 3424537) (lf 1122437) (lf 1122437)) (node (lf 26940786647049) (lf 126455112319016) (lf 26940786647049) (lf 26940786647049)) (lf 1564735) (lf 7181492323)) (node (node (lf 1543675923) (lf 3490115) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 5167947843) (lf 1071986469458690218)) (node (node (lf 10404368998033204142098) (lf 3441009) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 93089501971846011145191444) (lf 15906513101) (lf 62129722499121)) (node (node (lf 10805829789) (lf 10200743943) (lf 10805829789) (lf 10805829789)) (lf 34638710399003) (lf 122610245066907) (lf 140754468831452))) (node (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123428) (lf 119859250413626) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1581121) (lf 195720318304292)) (node (node (lf 1677893651) (lf 3211601) (lf 1677893651) (lf 1677893651)) (lf 1450033) (lf 6912794691) (lf 7584194605)) (node (node (lf 4093878299) (lf 3506553) (lf 4093878299) (lf 4093878299)) (lf 12819308711) (lf 14027448519) (lf 141303419314385)) (node (node (lf 6644129827) (lf 15704342535) (lf 6644129827) (lf 6644129827)) (lf 102816351084699) (lf 12839492372788972978204) (lf 17249050865))) (node (node (node (lf 1286277) (lf 3178801) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 16107044936) (lf 129205167038635) (lf 129205167038635)) (lf 106115691323553) (lf 8781695141208057757862)) (node (node (lf 1677910035) (lf 3490139) (lf 1677910035) (lf 1677910035)) (lf 106114751766697) (lf 58829979607107) (lf 1135037413930401964)) (node (node (lf 12684861589) (lf 139269) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 132505178595533) (lf 135255098540210)) (node (node (lf 3557105701) (lf 12885426193) (lf 3557105701) (lf 3557105701)) (lf 35738221977645) (lf 778271) (lf 3326211)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 10201137176) (lf 11745419427) (lf 11745419427)) (lf 106115557138589) (lf 14564335777)) (node (node (lf 1695919) (lf 3162431) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 13356277955) (lf 13355938164705535475754)) (node (node (lf 119307280507017) (lf 3391851) (lf 119307280507017) (lf 119307280507017)) (lf 1466515) (lf 5436448837) (lf 132507192058031)) (node (node (lf 12819095707) (lf 15704342533) (lf 12819095707) (lf 12819095707)) (lf 106115288703129) (lf 1794139) (lf 1153058409375531192))) (node (node (node (lf 1105927) (lf 3162395) (lf 1105927) (lf 1105927)) (node (lf 10920688686960707141640) (lf 138549740404776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 4362592287) (lf 7181459491)) (node (node (lf 3422740499) (lf 3375433) (lf 3422740499) (lf 3422740499)) (lf 7449600047) (lf 5167980613) (lf 1941613)) (node (node (lf 102814874558611) (lf 3359091) (lf 102814874558611) (lf 102814874558611)) (lf 11363464594523139899412) (lf 8707854109071898132676) (lf 13577312605488510795824)) (node (node (lf 10805813401) (lf 12080021511) (lf 10805813401) (lf 10805813401)) (lf 34638576115739) (lf 999920078253867162) (lf 139104060407996))) (node (node (node (lf 368657) (lf 3326247) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 136351925076026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738221944865) (lf 1892455)) (node (node (lf 1946361877) (lf 3424597) (lf 1946361877) (lf 1946361877)) (lf 35737416605737) (lf 113263053914246) (lf 8389500973)) (node (node (lf 6241394717) (lf 3375485) (lf 6241394717) (lf 6241394717)) (lf 12819259543) (lf 14966972619) (lf 8892402629997261095088)) (node (node (lf 15235063971) (lf 16643981319) (lf 15235063971) (lf 15235063971)) (lf 846779546229620890) (lf 139103053766861) (lf 141303956250817))) (node (node (node (lf 1679533) (lf 3375413) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 128657491050586) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728441) (lf 136905372803303)) (node (node (lf 10671562903) (lf 3277149) (lf 10671562903) (lf 10671562903)) (lf 7084346957107568115856) (lf 113813212455107) (lf 7584211051)) (node (node (lf 1302559) (lf 10200743941) (lf 1302559) (lf 1302559)) (lf 66524816023593) (lf 14698569923) (lf 2039929)) (node (node (lf 99517145063587) (lf 14630469649) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311901) (lf 14967087321) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3490067) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 131951596797976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139100905971885) (lf 1153043565163184288)) (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (lf 15906218149) (lf 14161600707) (lf 131407546245323)) (node (node (lf 7969822186296669536392) (lf 3309933) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638579237) (lf 7315497029) (lf 1080995317913796782)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 136901614280857) (lf 1558297154291458074) (lf 208915598770236))) (node (node (node (lf 581639) (lf 3490077) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 119858847760436) (lf 97318121824421) (lf 97318121824421)) (lf 12953575611) (lf 15772442819)) (node (node (lf 10403094675) (lf 3490121) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 112163408068740) (lf 62129722712109)) (node (node (lf 120407194820755) (lf 3506547) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 6376005711) (lf 132507192107185)) (node (node (lf 2617548835) (lf 12885426183) (lf 2617548835) (lf 2617548835)) (lf 11584834534455804051482) (lf 1810525) (lf 901182))) (node (node (node (lf 630789) (lf 3457321) (lf 630789) (lf 630789)) (node (lf 58827831861283) (lf 126456722931776) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238779502624) (lf 1612345298024710182)) (node (node (lf 86321931657363) (lf 3359063) (lf 86321931657363) (lf 86321931657363)) (lf 91880723694654925561987088) (lf 44535120453641) (lf 132507057873069)) (node (node (lf 85837127663781805736280084) (lf 3473789) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1107989974287270038) (lf 16040845519) (lf 811059)) (node (node (lf 15235113123) (lf 10200743953) (lf 15235113123) (lf 15235113123)) (lf 35738222026797) (lf 1135028616763637916) (lf 3162371))) (node (node (node (lf 647185) (lf 3506485) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 128658296356966) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595545776) (lf 136355549880550)) (node (node (lf 13745439023113) (lf 3375461) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 129206375243971) (lf 7449960551)) (node (node (lf 2080595991) (lf 12080021509) (lf 2080595991) (lf 2080595991)) (lf 11511308765289616048152) (lf 22817767492) (lf 25233924152)) (node (node (lf 810742502000967812) (lf 15704342545) (lf 810742502000967812) (lf 810742502000967812)) (lf 95509714830349899919622172) (lf 14967054545) (lf 3178761))))) (node (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (node (lf 10846892702916925472774) (lf 16644186232) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 139101174472891) (lf 17248805025)) (node (node (lf 1433745) (lf 3309881) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 136355146301546) (lf 4094009381) (lf 4094009381)) (lf 1597507) (lf 1925227)) (node (node (lf 10330428900450345598996) (lf 3539301) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11289668610479358230546) (lf 129207314768067) (lf 7449927759)) (node (node (lf 6375858207) (lf 12885991488) (lf 6375858207) (lf 6375858207)) (lf 12953526441) (lf 6375923735) (lf 141303956185273))) (node (node (node (lf 172037) (lf 3227927) (lf 172037) (lf 172037)) (node (lf 26940786663433) (lf 105564391079976) (lf 26940786663433) (lf 26940786663433)) (lf 9298023808194401632412) (lf 876643)) (node (node (lf 1450129) (lf 3359043) (lf 1450129) (lf 1450129)) (lf 4228259887) (lf 1613893) (lf 131407411962059)) (node (node (lf 50031738740763) (lf 3342703) (lf 50031738740763) (lf 50031738740763)) (lf 33538930286629) (lf 15906480331) (lf 62129856946257)) (node (node (lf 10625473221738958618640) (lf 1187847) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9150449853405299277976) (lf 121510733439131) (lf 141304224653501))) (node (node (node (lf 40134926082057) (lf 3522851) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 138550545711156) (lf 128105521160357) (lf 128105521160357)) (lf 12819325103) (lf 6644342821)) (node (node (lf 7748434236364146507923) (lf 3293515) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 5302198343) (lf 68726792478765)) (node (node (lf 1286173) (lf 3424633) (lf 1286173) (lf 1286173)) (lf 846776247694688404) (lf 7449731143) (lf 132507057856721)) (node (node (lf 3422871587) (lf 14630838362) (lf 3422871587) (lf 3422871587)) (lf 103916399648923) (lf 68725718605853) (lf 141304224751857))) (node (node (node (lf 1286289) (lf 3244331) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 14630469704) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421857) (lf 135805726941383)) (node (node (lf 810733704834072708) (lf 3359067) (lf 810733704834072708) (lf 810733704834072708)) (lf 106114751783081) (lf 1663051) (lf 1135039063399416012)) (node (node (lf 10805813397) (lf 1105925) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 12396576851988690042896) (lf 1859795)) (node (node (lf 3557072931) (lf 12080783412) (lf 3557072931) (lf 3557072931)) (lf 68723570860085) (lf 6376087631) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 98966247473176) (lf 11745435815) (lf 11745435815)) (lf 139100906021037) (lf 17248788689)) (node (node (lf 1695879) (lf 3522875) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 138555109113976) (lf 11611234469) (lf 11611234469)) (lf 5033746499) (lf 61030076801099)) (node (node (lf 88520954929301) (lf 3457383) (lf 88520954929301) (lf 88520954929301)) (lf 12148170899) (lf 5167996997) (lf 132507192090831)) (node (node (lf 12819112095) (lf 14630821978) (lf 12819112095) (lf 12819112095)) (lf 16711622825) (lf 188022797156374) (lf 1153058410315186360))) (node (node (node (lf 1220741) (lf 3473689) (lf 1220741) (lf 1220741)) (node (lf 31338833158153) (lf 128654135607336) (lf 31338833158153) (lf 31338833158153)) (lf 35738356244511) (lf 6913024067)) (node (node (lf 1812111379) (lf 3162439) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 5167947843) (lf 1071986469458493610)) (node (node (lf 10404369013426501156891) (lf 3457393) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11363464596172608782372) (lf 14832738501) (lf 1657386792662171728)) (node (node (lf 106113677910169) (lf 10201653272) (lf 106113677910169) (lf 106113677910169)) (lf 33539064487963) (lf 122610245001371) (lf 140754468831420))) (node (node (node (lf 684626317392527492) (lf 3211559) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8560081976655523119240) (lf 126456320278586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260921) (lf 195719646969892)) (node (node (lf 1946329107) (lf 3342673) (lf 1946329107) (lf 1946329107)) (lf 35737416622121) (lf 6912860231) (lf 68727060930637)) (node (node (lf 6241361947) (lf 3539321) (lf 6241361947) (lf 6241361947)) (lf 12819308695) (lf 14966989007) (lf 132506789224625)) (node (node (lf 87650737709102135901454371) (lf 15704580202) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844221098) (lf 14832853197) (lf 141304224686273))) (node (node (node (lf 1417349) (lf 3211569) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 16643981384) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744817) (lf 9076843046387410583718)) (node (node (lf 2080579607) (lf 3539291) (lf 2080579607) (lf 2080579607)) (lf 132503030833321) (lf 12175256455500821782594) (lf 1135039063399170220)) (node (node (lf 14832345237) (lf 1187845) (lf 14832345237) (lf 14832345237)) (lf 66524279119913) (lf 16174948559) (lf 16712130791)) (node (node (lf 3557138469) (lf 12886089792) (lf 3557138469) (lf 3557138469)) (lf 35738221977629) (lf 14967070927) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 119856968712216) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472885) (lf 1153043565163249872)) (node (node (lf 927837191354318982) (lf 3277119) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685025453) (lf 13624713411) (lf 13355929156955920744490)) (node (node (lf 6789122479188201341064) (lf 3441003) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824099) (lf 6241787981) (lf 131407411994831)) (node (node (lf 14966579355) (lf 15704563818) (lf 14966579355) (lf 14966579355)) (lf 136902151184565) (lf 52233044189259) (lf 2072701))) (node (node (node (lf 73735) (lf 3195163) (lf 73735) (lf 73735)) (node (lf 10920724715757726105608) (lf 102266661453876) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 4228341807) (lf 15772475619)) (node (node (lf 3422773267) (lf 3408201) (lf 3422773267) (lf 3422773267)) (lf 11879702699) (lf 598085) (lf 7584194667)) (node (node (lf 120407060603027) (lf 3391859) (lf 120407060603027) (lf 120407060603027)) (lf 11363464596172608667668) (lf 1695823) (lf 1657386792661942320)) (node (node (lf 12953329821) (lf 12080701492) (lf 12953329821) (lf 12953329821)) (lf 34638576050203) (lf 999920078253801626) (lf 1153060608667254972))) (node (node (node (lf 630801) (lf 3375401) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (lf 96716463925156082222497824) (lf 61029808365639)) (node (node (lf 3556974613) (lf 3473749) (lf 3556974613) (lf 3556974613)) (lf 62125695672361) (lf 126457193447558) (lf 110016824881924623630434348)) (node (node (lf 4093878293) (lf 3391869) (lf 4093878293) (lf 4093878293)) (lf 12819161239) (lf 16040714443) (lf 9445818464107209818288)) (node (node (lf 11476983971) (lf 16644104312) (lf 11476983971) (lf 11476983971)) (lf 855786745484361882) (lf 139103053766813) (lf 17249018049))) (node (node (node (lf 918828892453732484) (lf 3391797) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 131956025983066) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557105825) (lf 132506789404841)) (node (node (lf 10671546515) (lf 3342685) (lf 10671546515) (lf 10671546515)) (lf 8855234388183685070992) (lf 120410416455883) (lf 7584211047)) (node (node (lf 2214846491) (lf 10201636888) (lf 2214846491) (lf 2214846491)) (lf 66524816023577) (lf 14698569875) (lf 3080313)) (node (node (lf 99517413499043) (lf 14630920282) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810925) (lf 14967087313) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 136349643374616) (lf 1384489) (lf 1384489)) (lf 139100905971869) (lf 1153043564894748832)) (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (lf 15906349229) (lf 15235342531) (lf 131407546245291)) (node (node (lf 7969822190145161576584) (lf 3342701) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638579221) (lf 7315628109) (lf 1080995317913600174)) (node (node (lf 8191210140627843104918) (lf 16644087928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288604825) (lf 12765570287955624935450) (lf 208915598639164))) (node (node (node (lf 1122439) (lf 3522847) (lf 1122439) (lf 1122439)) (node (lf 128104447402149) (lf 126455917625396) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405487) (lf 15772442787)) (node (node (lf 14161191059) (lf 3539273) (lf 14161191059) (lf 14161191059)) (lf 11745452199) (lf 13691822212) (lf 8389501035)) (node (node (lf 120409073901723) (lf 3539315) (lf 120409073901723) (lf 120409073901723)) (lf 6936804533563976614036) (lf 7449747535) (lf 141303419363561)) (node (node (lf 2885984291) (lf 12886007872) (lf 2885984291) (lf 2885984291)) (lf 11584834534455803985946) (lf 6241869901) (lf 770110))) (node (node (node (lf 368669) (lf 3506473) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 128655746220096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238511067168) (lf 1612349146650951718)) (node (node (lf 99516071190675) (lf 3408215) (lf 99516071190675) (lf 99516071190675)) (lf 91882494582086001678942224) (lf 1477224663142154308) (lf 139104127639757)) (node (node (lf 10805813403) (lf 3506557) (lf 10805813403) (lf 10805813403)) (lf 1107986675349635222) (lf 8781650092566125297862) (lf 24831082546)) (node (node (lf 8338730055520019054755) (lf 10201735192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738222026781) (lf 1826911) (lf 3187075))) (node (node (node (lf 385055) (lf 3522869) (lf 385055) (lf 385055)) (node (lf 7315234859) (lf 131956831289446) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545760) (lf 1117024664621465768)) (node (node (lf 31337759301653) (lf 3391845) (lf 31337759301653) (lf 31337759301653)) (lf 3557187619) (lf 129207314784459) (lf 61030076833871)) (node (node (lf 4228112411) (lf 12080685108) (lf 4228112411) (lf 4228112411)) (lf 12953526453) (lf 22817767444) (lf 25233924152)) (node (node (lf 810742502202318980) (lf 15704662122) (lf 810742502202318980) (lf 810742502202318980)) (lf 95509714816837451367415836) (lf 17248805081) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p2472160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c5bd899d15b226845c3897d17020fc419b4b8f8bc61efa5c4c029004e0fc419b8877171221e25c6c6fb0f792e2e1098b3b967626425c4c7f10fe622744ad87bd08b21ca43ce4ad981d600a401387c917022e1c4be8333066e0bec17e83d9130225bc0118ad8970f00ac0148027004a2bdc4c4858111a61fc442c88b7046e2e1627089790996084c4c84b838ade1d5a5c0c02b004e2dfe5a9887c96fb1dc4184838506b92dee0808b798056009c5bbc77b16eb25145b9c7f111a616025b8c3e10f3d2dbe3fa885c96db1d7c43a896312692dae33c83a10f1d2da62ef87ba96cf1e7c5b2c94516c725644ab4b618056009c2c04b5f872e1e3a599c30906fe0d7257fcaff046d2c46588885c965b25b44b287bf0f7a15245af4af98bbe1efa428c2f309090a96378866a800703ac0be8101054a25e410081a10052009c596899d071e1dc457b835f06c225f417d8311085a2604428833710ee1fc445b8af900062642580c5070b752be601580250cf22a442608b0090a325bc01183d907ce0f6c4d089850f961ebc3d884850a660bb43f3c5db00ed000e02c896d0052009c001800112ca0cdc43a87fb111223741dd82ab040e213c42887e30fce20dc40a812d15f2020a596c97904022ccc3ae8b2c96bf1c240414b338052009c59989910ee62d545af487f8ff221fa5aecb5d11a52d7e5ab897c96bb1fc45adc9450ef52d6620c807696af1df44a2895910ee0cca5aac30907020d7a5a9c58116a31fdc46c4b4f91fe193a5a6c7cb0f212d2e3278b498b022d1e481893111ad2d162c0833311b22d0e47d887c968325644694b3f87361e4a59ecac910f52cee3e98b36967318b437e8658966f266459ac6f70f792cce3128b2c96631964597caef12852cb601580290c9e2cae568877c96531cdc593c947129224b2592c4c90cb12c8e312864e963b22ec588c93112952b663d883d50f5e176c2998ad895fb10c422c46ff9282214222ac7cb07630e2c3c742a587620804080817d01d601644b68029004a00044b286ff133a1dc4152823b10b21fc443b8455130204ac1888afd106e0d8c29b87e3085a204c04182b30f79115657b8b1d12f90cb617e8332854b080458882a515ee25f402c896d0002259422a808310261f8c41b812b05fa2c5c1968b1987762c563fd888896231dc458c44558ee214dc57e845513012bf61888b2306c5115629b8afd130a11542298af712fa0bf4196896316212bf63b8896f12ce0e2c1b084450886025a37fc1010052009458a8101034205f409180eb12de259c02c896d000600044b282a515fa26040958311106e1f8c409884f0efe020c10489430a6e1fec46e890915f21bfc4c6899516460f5c13980970be2067a591c96f12ce1124223809695fb0a941d8810102fa01744b6802b004a259457e808310221f7c42088cb0efe252c3fa88bb16460b6c2b484e513112c8e02c896d03512bf60be8b2315fa114c22a877f12861fec44488dd12120eec3ae8b0295fb2bf40be805912da000446e8af9025a20d43ef884103512c8e1528059000600044b28209109e1f8c41b877f025a250c2f08b218ff6237458fc5890a8e1eea58ec2fd163700a40138332963310b422983610716261258bc2cd03420f6422a83e7130a26841c587cb09092c4616681a111120eec1ec8455130a0e2c5888484962b08ec57fcaff10b92c4e2708b0b10bd2c463ea8999161f1be43de4b0d89c22c2e3fb88bc9607133c2c485490cb12bce37887bc91630e5c3f5c7d50f1d0ee640a83b7928222c21d8c17d05562bcc1d883b9076e080408080eb00b601644b68003000225943f5812d16060cb43fd88dd126a2be404188130fc621941308b098c5a1d7a583c9890996138257cc5e1099e1622196c029004e21d44a1832d15f225f2582c37f10d12c0e155896d0006259410488510fce205404185e10f7d2c06270898895ff1fd44a5877c95fb1fec57dc9430ef92bd63be8acf959e21da434c41709091fae1558201020203ac02d896d0006259441b883b0fc61fac409884f10d2020c1308af512fa1bfc48487fb12862be657b877f13392bde1848771070a0d7a57ac101005600a40138025065a21dc3f888b71312138429d84e48dff000c4b28209099e18b437f865895e7016c02c8003000204ac12f883b124621a2578c2fd07ce0cba577c96312112bb625b864e95d718943264ad58a4a2b5256fc55b15bd2ba613a86b295cf189c35b869495cb1c343594ae38ede1db2570c6270d7e1a4a489c96312252b7e164809695bb189c34c4adb8a4e2b66149807695af24244b1885695ab149c3d64ad38ed60f1c2da4ad191fe2b3e4ac8944921f24c44874a9b9536003255fcabf0b752b360a085b4959712c43254ac98fea240a560cac111b92b1e31b876c958b1f840064ac38fe2234c2bf4ac18ff62342553c00d03de2a9a55fc5770aea008255ec5d500ed2aee2088aa495731ab4359829f0a4e01da55bc2c503bd201e03281a7100e254c4214ab590262ace03287e3100d2ac6379865a955f1f7c0688aad8fba0032555c63d0a0e1ac2554c00d154f01943ee895110092a9637086df00ed2a8e185840107a12a463b4876515212a863648a9f87e21e7254ec50109492a6e04187e112a6204a54cc81301052a5e3cd8a958fe6256a549c93512c6250a548c2130cdd) (ReplayFast.packedGroup 6 0x25d42c883650f212b66100835e88e31fec46e858884630ebc4ce82310ee211c45e7836712f219e433d89911332016448087f312b62a843e489a088e30d9400089750b221e4a118c97d075e0d944ce800112ea03ac4b7896700462cec3c28ad9130a2df457b823108e2014408f4ad9967603ac014802515ee08043e98999046225e416d823515b221621d7c99d075e2e225cdc7fb121219725c4c771000225d41c88b7b8b221e421d7c99d075e25f40758b9b0fae1f243e98985134226645c4842d086226043b88b7a973700041c88974966f25244704ad78cba2b5c11b43af875e261459b8b9b0ee22eca5cdc0010b2225d25c5c96311b92cde5e783af875e00044ba839d10ba03ac5f585910f221dbc4c88b6111ae1fd44818b0d166d21763b8878e875f2cec0758029004a2fac3e983af133225e416d885d04752cee0008975073a03ac5f585910f261dbc59d4b8785b608ea5c2caef11f92c3633a896580b226421d7c679167500060758001133a2c341bc837112f225f44b28b5504260eba44bc0830876205c491889696f315ac29a4b4f8c5a2c5e2658658961b00045bc899c960f14f45da485187262e5240dc39310a11fbe173847a88a70c2c2008340865b020c3f7881a80031dc40758001065a2f544c2845312fa0db44bc802b00522f6c5b588b713221fc43128b4e88a703ac4c48b7d085a00ac0128b6111a61fc445b8452917b1dc43c8488987ce0ef2196c32d12fa0da45e7432d96fa2bdc5e7842d06e62e2c4bc42318056009433c8b0c8003009401380eb000208c45c3898507161dc45e98981065a043445e897d07161dc45e9898105fa00a40138025066621d443b87fb0fe2222442c88b717362f6c100897906c208ec2168b17077922f60758231170e26141c58771004a00a45998af7160e10b410087fb12122fa44bc823710bb22f44c4432d8052009c415882f0fe21fd443b885d11762e141964b878052009c5c3897d16c2235c46c87f50fee240c43e833706660f641f8875d134200ac01487af0d6a194245ec02b004a217c3fb88bd08a71efc2c384e084631f5c3e487d3130a26844cc8bf104622f5c4be42318ee200a4013802507e20cdc5c48877085a10c422987f113022164188835d06c60e3c100823097af1f4c4cc87c9134200ac014802516fa2bdc2168201171625e411b88590fe223fc5eb4bf1804e00940868ad910552fbe3b486ac97d710b45be4be3870a1e4a5eec14107ad2f0e20b87b090c31fe44304bbf8e0e1eea42dc94910b52afe162844a875b2fb43cf400396922bb2000c00302fa03ac1d6899d000210b45e1837106ee25f44c28b3312cb1dcc1d7c9910eee25143f888ff00b300ac0148b228003048c1d7898517860de41b8897912fa2afc3b9899100b225b400089650f7a1efc38487070bc62c8255fc96f12ce2ccc5aa8443088a082c10980971322259c01187bd0f7e1bf42ef85e3132a26342828abe97631b8c5d443af804e00941bb8bb0875b000c0758771075e10b45be897d17d626141c58bd306c226043eb83ad177e0db45ee89790ff624245f14bed952a21e25f5c42d02460da45df83d9075a26045ecc31107a12f56015802506d20dcc4be897915ee084c586c99113122f8c2658b0d12212c4e54a88d4875f03ac0be8003075e0d943b88bd517b226145ee87fb12122c4c4be836d12f22fa63c78b6b0cf626444c4899917cf132c5f2c6f71797189432c4b1381d62bdc1008be312f226240be802b005200943df8bcb0b0e2c4c11a4be38402084c4c8898917c3132c5efc6250cb92f761b28771116a2c1c4be836d17b625e2583c8fd116a215c3b8802b0052009457b82010f1e2f6c4bc8235160e264433a8989133213943968652960f00ac0128b0697b700ac0128b6b160e26425ecc3650ee20da41b9897d12f22bdc109878f132219ec59b4bd597aa2f3a5ebc6c90ca52f561d7836906e625f44bc8b8b15ed2f3631286f70cb50ebe0128027021a20bc3fa885d11762e144be8bbf10561fc443b877100522f344c2838b17a626041d7833297a710f45bd4bd1842619aa5c2c02b0052009457b8201046e2e144c44bcd804a009c086882d0fe6227c5e64b8795ee08045c34bcf8fae26125e6c45f179701644b6800112ca1efc3de85eb0bc60aa45904bc9975621625e3c7090f792f162ad87589787009c0128bb0865b0cb44be4bc18dee1eea5dfc029004e00940868337177b2ebc4154bbb858a025a5dcc6750f192ede1c28790976b14fc3dd4bb3872e1e425d8c10d10621fdc4a6877a975f256443b4bad916e2eae4ac88fe97531b9403b4ba7929a2e9647d883097471de45d0c7f3128d20d64a88834973f251c4a4889e973b1efc2a487bc9643020c09688130203254c41b400382fa03ac080800316412e6e0158029004a08dc4c4897909c2132c5b5899097331b245754b21834201644b68001035221043ef8811106a04ac0968b211703178c596c42d0f7d2c864c28029004e2c844ce838b0fae2df423f897d07b22e0419b4b2192da259459685e3086e020c3bd8b2112852e5e37c87ba965b2cb44c24b57882e0dfc23f4b2d96ae1dcc5968990972b0bcc2414b578052009c599897d05fa2d5a5c9c5ef0a0a16da118c23112f12e4620683d096f70c441ae4ad98fe2234c5b040038006040409180eb0052)) (q (ReplayFast.packedGroup 6 0x17e62fc87fb140e31542de8c9313be1ddc05380a5128a1fc446989570afe035c4f3837f090a0f6420b879f1415324e05280a3023e04641b280c919232d742bf47fb8bf21fec45e4c8587b21e7a3fdc5df0b7a17e43fd839113bd1fee5db89e706ca035c2bf88d111a61fec3f888dd10b21dc41c5838f13de278c3c68c850b11323e0f68336990b32144fd867513e6280c643c04703da2e1a642c4cb13e531562de85df01d6162c46e87fb11a2300e623857c976f1dc45db485d9716250a3fac0851356030c07c47f385b61cc23efc4b70af91e2642e8c85190e093c4ff8627015202942c889df13e6035c25b8aed13ce23f448089030ff61fcc3fa88dd126a256c46b87df0afa16f46478a030dea300c2ef861d0f121f241a18c551415323e05480a7014a1f4c3ac861d0de2177c601c7c50b1610b40758b7c90bb300c3c2824f13fe189c035806913e612dc57688fd12061fec3fa890911ae21742be86eb0b7a1eb2601c9ff0f0a093c31380a9014a282c35f864d11fa24043fd87f31212256c6018a030dea1eec3cd85df0b7a1872601cc0313e532361c78c0a99170e3c6454c8593e627fc1278c849917029c0518c0a99130e3c1af4c858c4e3212643c24f13fe189c06489f3190b12dc0014c8397d22bb2640c39b0f1d300e03580690dda27fc31380a9014e300c3ab86750de22c5c4fd4c7f8c4e31f65f4864c95271d7c549877c90bb19d442e4c7b8eee281a63cc2190ce531de10c866e98eb17443d84c738dea31c621887bc98df280c636c6f50f7523fe3bd89450fe223fc3264c658c4e193262bc50b0b7530f657a8336982f0ddc3be48a3985a12dc5a447f98ff2228a42ecc3d13f51f763f989010c99093e4ff86270152029c035806903c2093c3f8882b12162f5c503885d13de305c63289e303da279c3ee830b068a0d04064840d0dda16444ef837318ae03ac3b8835d085a1ef437886f514061f4c3ab47a196261e823eec62703c231944f181ed13ce01a40338c6d019231bc4ef811113e612dc2c088d10ff624d43ef83410ee20d743ee842698df27bc4f18c6d0192021c042837318ae0c24075877108960d72636c1e11769305e5eb8a07182e31ae1c289e698d32a544184c1783da0e3c4f1485d97ae281c42e83a1072e278c0f689e690bb2f5c5038c170fae217260bc9ff03c2189c12787f112162f5c5038c6513c607b44f380a7014a01ac0348785090a120c20b8a0b0dda305c33a8a0318cf1bd461a4c1797ae281c3c2824f0fe224ac48589ff0152029c044808718ce305c5014c6793f61afc4f186270de6196c110873098cb029c051824b04aa080433d867914062ac44fd4a95952a2402631c385189d2f5e5eb824e98c3132c32e4c5f93c6029c0518213049531761bf848498b712d43254c598956130c2704c578212011c4f94c3b8d6a20163e687ac849f093c4f181ed13ce24dc46981e113fe20146238c3a900b093c4f181ed13ce20141c1859298ab0f644184c538862116a628c0c91769313e1848340989b0c3418780209897189c36084b90c953126033897306820d2418780e4900b23fc4ff8627188e192c35a86bf0d6e282c4028a029877189c3ef858110ef03241a248318d7e1e72402c0a9014e022404387c70eb61d5c33a87228fbf0bec3af47dd810e021420684170895093e0f080a7014630ec4fd87dd140e19e412747dd987627ec47f81e113fe029c05187dd0fbe093a3fbc6270d6e192a3efc6270cee192c35b8a028fbb30ec4fd887703c2269c4b780a7014602643b9821304960d941c38381071a27cc3bf89ef13ce277c25a84ab1286251c4a681e703de1fec3f987f711ba227c4188c491896019440287df0fba0034065858d09b60422625c1a501a6041a624c9a712de026407580ed001a1f743ef880500ca069406983ef0662116c17d8ac5885a0d8a3f0c9530fc11f8e3f184b115892ad655a8082849f084c1274c3b93fe189c61d8a030d6e23fc3258c47896e27ca34cc6990d2a144c2774c4381a60cc261fc0d70b0130ee0f089ff0c4e029c0518c3b140e30fc1b2824b0402310c32d8c4592121fec4a1877698871bf44ff4c418dfa196a61fc9ff0c4e07844f98c3b140e1df44a187fb121230f637e8b169877029c051867b071e095261cc36b05fa0f6c1974c37900a019261ac42d0f7930ce1f8836b1863307c3cf4a97952e251a617c0d70afd30b625b864a98570dc43bd4c29855e097a613c7bd085a0f3a612cb490c952ab63ef8aac9847132c2c44c21952e235260fcba312b530763cd8c1b97ae255a60cc3f10f3d305e3918756982b035c1984c13896e30463258c0f952e2402492c4b70c9623065a3857c8f83020c385881911f22492291c4310f8112f64a888c0884b125c29184bc88471094038842286a307441a88344981b0e1c605c21304a52d6620d8b5898131c5410b866a980f0e1c1ad4c058a6601dc2ed86ec980701a403580a90dda1d6a600cbfd0dca1b8c55e807717ff106c3d84bfd8f5a1ebc20c8abc97f70db45fcc04702192af62eb8abc97ef105c1a14bf58bbe2fce37887ba975305ac2998ba897e30bcc23e4beb86d61dea5f4cad10eed2f6e174875897af1fc45eac9450eed2f3e5d08776917724c445d4bb586120d125c4c6bf13292cee5a08944875f0e743c84231933a0ebc11887710002) (q (ReplayFast.packedGroup 6 0x36a68fc28f1a3d34863e58d2099170e5c22948698f9621a226cc6791915135602284d489af011426b44bb808a1362019c0330975014601f80508ae702a42b940e5805e0392073c02f01cd0bde05382f685eb029c17a41bb814a06ea027c03f009d2b7e0228ade81f3010407c40e9805e03a217cc0a705f107fe01881fe843b010c10e44bf806612fa0fec03103f907ee01881fa884b00cc2124d51862234326a7c0750855353637a87bc9a9714142d94d498a0a1ac26a3c40718e92c2630e86170372164a49bc959126e2c226a2c6d90f5d350e3a985510eb53506282855e923324c448c4d3b9a761dea69fc32f10f3252443c491592b2245269ec15f08fd2dae3b78b6a9a77255c4a24d398ae218725d4c7af17521ec269bc6db0dba01da69acaa50f5d34ce13683ce9a6305643cf48119022020a697c29304f134b60ac8330901b019447c880c9a57178c2c44d298ed60f42693c6b90f39185630a875a9a4b06dc24047e18fc200325f7cbef079d348e13983ce9a43101c3d748e1929223842c54d1f83a607f20ecc1d903ae0f3a4abc95912ae1e7268ec275079d346e33d878e9a330f643ce4d178d921e72494c6c91a29242649489089a2b1cc43ce8b631255344e1008d1181d60d62687c3d7079e058c55c46e9880211ea373c6e700ea1ba2457c951115d3436109835a9a1708641b14d0980e601c437543618b660a7c0b18ad500ed0d661b0876506b12f463b98bd09a0f132c3bb885d0b1d34162f687be98ef18ec3b98c769a0713542a6855b0ea934062248ade8fcf17643f34cff8a761622234c47508d20d6a67ec07300ea108267dc6b90e5d33e63bc8b2f0cb933de1a2834102da039267ac44501ea0d72679ca5107c2297a492c625124933c633d8c8099df24dc3af4ced896e299a5d6cbad09c12eee0218bba99d712dc674c75f0c962b2449d44a18b6a16dc250850a99cf18943138a7c902325444084ce58cb22e143254c978ebe325c2c44ce3879a281c623c5bd188d24864a88920988f311c46e4ce185fa0cba5a3c57d168e193a1e6c06b0ba20f32481c6bf0f35234e16d8738879b282c1e689fb0bea02a405285bd19c2187c2c889df13e6132c05480a70c4a12dc2be88d111a6235c4b189591262242445b89030cb2138466086f1008e280c4f1867b0eb133863e989f3079a27ec50185bd09963362626c31106c524be4b989ab18990f364f985f5125e01ac2e88a0b19c2021c03489ab011216f41e6870d1842280a46ac94911a90f3631b876f0cd2135400f85750a0e1acc2dd8277079a1db2670c5bd0cea280c4f98cdb19bf282c610c6c9096e30842be45f98e5e17e4495492f8b7a27fc4978675140627cc31386b7124933762c384e2925f1e243b7878d0fa627fc66d8a0b14061ae42de879b0fae25744f789310dea24bc64587f313c5336e2e8806a92032524480482d929220b2651c625194533663648be519621e6a45cc9491171335e05480a70d6a1d5c38686bf13fd1aa635483d699ab1bdc37a89fb0c6e27fa669c3150285330631286c918592f5e364879a960b0c443b647a9896e16123d2c39f08f517e64ac8cc08bbb30d423d406b8bea02a4052806700d616f44fb85f90bba187c5eb87a90f4a2c145034cd18996333e2c48659199b243c4714ccb814e02942168cb497731dbc5dc4c1d8d923072664c11913bd331e106866a96cf0f645b34cc5885a0d6a661c7730cd133064ab879a960b1ddc2f18945128625644b188e91609328642e877e960b2c142ce87bf05f6048c21683b5194132fe2608588989324c44974bd78f92187a5a1c5e318d923763bb8b3b0af9236646c8b43066117e64fb806900ce25cc03585bd0bf2281c2c885dd13e612dc2be88d111ae258c49888dd11ce240c2f185890b362b0426084e713f61dc45f987890c6e19a4339878b0cf208644f181fb0d561ad43d5865303da31244f34b318d6e3192434c0a7014a0e5c43445798036007c2bc494785fa0cc22fcc9f70bc617e241bc9ff0d6e2f5c6324815902a020a409c4cb0b191a3e59887768bf327dc4d380990b7a17e43bd8945128625644b188d311d224dc46e859b0b3a1eec3df85890b160ad42a38183091e02cc041881312a620dc461857f0afa052c287812b09e20ed4347875e8bf3182c4fb85bd197e0d9405380a5128e2524475859d0f7e048c216848313de0dac2fc89e68fe30ddc1b889ef0fe2279a65fc06700d6177265ec0eb022d20a60418817124620a40784947928e1dda65dc6fd0f7532e635c879a98af00740a08c56996f1adc3264cb58716120a659c3e70f3d2a5e3bc86c9152d32c657789549253258c4944caf965a120a656ca970ef132ae21e89ea99530c441e74ca783da2baa652cbf30ead328e0f6864e99430f444f54c9f862209da1dcc3b90105327606b833299271bdc3e2490d9292243262ac1ed065e2cf45764b5781ae3242582c8e7126a166c3af87bb09ce188c34786f10d5627fa3fdc4310f7d1fc605380a5160917e618480a516ae27bc3df8431172227aa2fac5df0b7a022404285f30bea17442d28c550ff617e45058a0713de324c3bd89450fe2255c3df8c190f3e10b421889e707b227ac64dc30907a1326600d801d0c81325e46f8959126d325606b8c6a9583132c25b8589158215f2649c0a501460d941bb811f13bd) (ReplayFast.packedGroup 6 0x3846707883d0c9e0c0c3f14e0f8c5618a43f04d798ee235e2706c36707b610c417e887510fa2ebc58a8b51113a0ef41dd87bd0f7e116c22c8181055e15240a482d51022210461b81a701ae382e2bf851b0b0137d62a485ed107a18ac3148df49c13075c13b4d75887235d2703c0d901a230dc4048aad1002080c02582369c0b0ccc3138b6c9c0723642bf4e01907a23f43264dff865a2054459882701e203442688dfd896e16026fdc801009537e604d809f047537de15482b3046537d63f487e51076205409682af078537ce0688c90895b12b42be4df19bbe09826f7c0d10b0137b635a8de10ca6193425b862713162a945354deb8c6e1ab26f4c4b70ca5379e37b8a5c9bcb297c37a8a609bc72fec4984de18bae2ffa6efc633107d377631f826b0d59376e17e83e51bb303641984dd7803200540214dd5808e08e26e9c10110ca09841e080af0259374602384e49b7707b43128ca70e1236ea6e7c1ed15ea33826e6cc6d1515372e0f686529b932a3437b8a8296430abc59043618f621eb41b085b49b0335dc2ea85d71b0137162f485e71b6618d43f08dc51531363e3bd8945168222a42be859d0b361efc3dd81270a1e150c6c74dc78e1a19a2562cac50f79371621b8dc38e0a1ef26e0c36f1b570bf46d5482f917620ba6dfc0d7141936f63fd8a389b77193c54c851d1565247e36b8065123d36e63fd8a269b6f10e43df4db593f2272455a4db38c6622aa6d8c20504062a6a6d7ca331b3a2a2a6d6c2db08b136ae1f18da983d20cba6d3c23b047206f41044da5871629626d1c471128536865468bc11505367e3168cd09b3b0b6c1b384589b370e8c3ca4d998ee21e321d8c7710761365e2ad84d49b2b22ac5ea4d9385a21cda6c8c4391b1f10dc55a4d8d86de1dea6c5c6750f1d361e3b88d869b131dc43c8838b0722284a6c3c3910f213616075835c9b0704a455443b9807a10dc3dd8547077213426c0caa516b21eba6bfc9f70032005400b88ec9afb0bf44554d7b87461e426b4cd69025535e61c8878e9aef1eb43d8841b154935d621b88289ae7080411c4d718d6a1eb26b7c4b90af935b631288aa9ad718945394d6982022a626b3cd6706ea0dac5114d67944e0dbc51c496387b6258a6b2c2751a1d358e5b288309ac30de4023823a9abf0b0c16381de9abb085c3394d5b84ea34dc3564d599a6e1aaa68fc6b312a209da620c62d1881342e0cb814299df339c35f864a97db189c32549db8d921afc54249d7806200bc1a249d38c7e0c343b649cf833603e24e5c6390cd1271e1a18349061a07ea028c0a300a1270e31e863f004126fe14686ac93771a1433549b787ce1b244b589b397da1e724d7c04100860d624d5c073028526a6018802f0691268e02280430ce525ce35589510ddd25ae0f68af092cf0d141a1829b03f5258e17e836712b307b419749538a0e12924a8c6ab05261aca4a4c1eb15d500864cd8020927b261c49e493b934624ea49cc99f127124d64cb89349263262c498492392fe248a48dc977123523ee4c988fa91f325ec47c48f3930623ca476c98f11d925063b98d0a812f25cc04b48e992e623a2473c97111cd00fe016803e806b25a401a489b8046226a49fc0311a3d01460168050809f00b4027404b8136012a024c09b0091013604d804c809700dc0254049806e0122026c0370099025e4b580968033006404b4017802e025a00ac015012d00864e98020927b26fc010493b93b6008249cc9d7004124d64e780209263270c0104923936e008248dc9af004123ee4e5802091f326cc01048f393760082476c9c7004123a64d5802091cf26a4010408d811a0082045c08b0041011602280208087010c010403f807e008201ac0350041226e4b38020811f023c010404180820082032c89b00c9003644d800c90ab226c42a408391f2020a463c8f9118d200e47c88029017248c40547ed92461fb23f4c9230fd11f964a087e4910b2504442484b9282212a413c941104d20864a088209003250440048e592a6246a461c95311e522b64a988c290cb254c432484992a6212244ac9511129218e4a88862909b2544426482592a2209241fc949107d22ae4ac8cee9033256440c48a992b223a2445c959111520f64b1883c901f258c40748a592c6239a0e7c8a5039d06264528188911f22944474833914a20ca40bc8fb102d057647d815c817323ec05c48a791f623b2439c8fb11c9124e49884928ebf24fc3af4847927a1d7a41fc9390ebd20f649a875e903b24ec3af44939156124a40cc8a90925205e4568492901f229c249430790e60c1a0e7c847039d062641f818882bb20f40ae40b9903a02e2041c8190105202e40b808280cb203c0324809901201923f6c80b00c900363f6800c8fd31fa400647e58fca00326abc53300ed2ba631f8ae89aab189c6754ce58c4a33925d4c0a51751340e0228d0296af0dc45ab4c578aee315a600c7cf180133e63128cf886a30c4c1a84d538de62d3a680c0451a01342e1898d0a9aa31dcc6a84d0d8ee6343267ac38919e92e461858b90981318ec60442e1813e0b82572c63715c90b7e04f82de835302740d441a7813a069a16ec09f05b907c601481f081e300e407842078076081a104c03b0411134601e84d08acf02842b3404b804a012a024c025009115a60508568809b009402640db804e)))) (q (q (ReplayFast.packedGroup 6 0x383c5a08dee9beb12cc26f43b986de1de44a187bb0df21bdc3df843708722e2c4a58b6f128a2ebc5a082fd0772162c2c48039098607b46fa8df91bfd17d673c80a5015217d43104e7595162a3473a8a8b06de1de44a18b8b128a0bf43dd86f114da162445584c10996188c53f87731d113b4e6bb8d3508321f9a73cc0a50152187a0e4c36f0ef225145d78dc105fa2c6c4a18b8b1296312473c8d4d0bc617ac2f6836f0ef225145d78dc105fa2c6c4a18b8b12962dbc624888b168239e43de86fb03913ac628a8d909ceb0dbc500899913a20bf42f18a770ba207b46e78d8d07b225143d98bab175e22ac35a86290c56372c25c8e749d1701944674e7b8b46166c09481250b7e2aa271dc2fd07ca38ea73ac2fd1b56376c1998aaf955e30da42ac4b90d96372a1dcc7bf086e10e44558589092213441dc88b30136027c42a8da69beb0db417e81ed193936ce17e8e8b1bf636be76c8db31b5e37d44ea8a0514c610c473d4df58ef225144a58943129e2d045d7888b18922e2c3fc8dab1cea36b45ce87bd14b21bec4de89ed05fa2c6c2f685e31532376c55984b30b0203446fa4e75886226f44f682fd175e2c6c73c4daf9b6637ec17e8eb113aa28145318a6f08620f6c16d80471b5e227c44e885b10f2222c11d82391b560ef41dd8b9d0f7a078c15981811ce93ac617e8779128a252c4a6894f175e312445d8ba50ff236ac58d8c431d6236b44f689bd1da62962758c43113da26f452c80471daa3ac26d9cdfb05fa2a2c4e889991402298421883db0ef225145d7888b1b5630e419883bd07762e743de81e3030202bc157808315321f844358db304c13b666fd8ed10ff6298c3bc894317161eec63686f10dee297c52e8cbf997e3b5e3b986371d113b463fd8a609d1711343e88a8f151a39fe7688a71128a252c4a1894d175e312445d8b8b174a3a2c76b836f175e36ac5d58a8d14e2268450489d90bda17ac76c87bd0df62a646ed8ab3096639fc46e4ed9934228244ec8e789daf0dbc4d08a0913b23b4a76acb070a8a138a769cc43008e36ac2f685eb1d621ef437d880b1532211474f81a90aca337666e810a9d631ee46c885650e5e14746e84e8b9da2250c5c58a8d0f7631b437886f715061dcc54486371d1537ee1b7836714c5072640a8dfb039139ee6d783db1ce3227c44e8879111636ac67083bd1d620eea6d6c3db1b59382e0e2826083932a6443281011b820dbc17e8ddb164220f45598e0b05fa0cac0688237025a07247384e798bd62ebc5a082fd1bb639e471a8e7a9b5f298c1ed8dae9da336345474ecf87d61e7a766c3e91d971b443ce4ec985520acc11c4ec79022205443686ff1b4e3b16170828507d21e72761c6c70f393b0631882030cb53afe26584de9d7b130c2c44e839d06069a346c1cd0d193aee1f38d169d7321e41984eb781b212cc6c84eb58b92172c7568d909c8307b47208e0e9c87203443583e705fa390a759c3e710fe25843dd8cb30f3a1be42e485cb0da23642758cb9d0f7a078c0c082af1ceb2a6437a8e7483d30bf44aa8b1507760abc041880b10d620ec0f44ea586da3052721caf11c863a92757c22b0e6d3ab616b86d10e613aae013802906693aa604f87369bd7095c37886fb04c221ac40689fd1bd627e2753c05f05fa05440a483351d4b0f040f182609d470d641008bcc9d431fec5324e9f86da310c6d58ab29b3b10c41ed8d9c9d3b02bc1e14e859d0a16ca74dc1ed06693a663f08e689d2f16242658a6e9d2b15dc18a876c9d27189c54346bb8aca1aec3974e9186263a3e31f876c9d1b167428885a29d1716242608e898d0a19a2743c04709c13a160cb85b89d07202c4224e81843619ca73fc51f1b9534b617e8d2c9cfb18ac314851f15512c8617e8331077a0eec0688181164139e67348e790a2e2aca73dc43708722d047348d751c262054559800b076e1634455857d0c6212cc2684d2d87ca34b273cc7b91cd21cbc73bc51f156539d643282609ce7130427189f09ce309841e14e6f83c60cca621c2fd07ca310a736c36f0ef62b3c6ed469186de1a42735c3e90f3a09fc1dd4d938df6364a734c439086e2a624a4c6d51291399e1f48e658daa1e72731c9e7002a006400b89229cc3251444583bd0b321efa006c4f1119201944d2800c82fb05f4059812c9cbf060c0bc810a9c8705fc7214e5d820204b257acaf50661396e00b88f89cb3005c49c4b1985fa2c6272bca950f39395637e8a809ca70e2c45e468d8d1a0982000c027004a00040844e518daa2aca727c0ad0b15393627289f09c9721f45d281089c9333846d58e4783c62aa2722c0b30b15390e17e8dab06621fb4057883b02591a4657a8dc083d30bf44ad895510f220fc58a83bd07760734348826100be07a40968e4181a20cd271fcb9d1c730bf41f3880b102220ec71c8cb30f3a17242e58c37163336ac13f8b1910e938e617e895b12aa21e458a8e39077938f61b78dce9c77036419a4e3985fa376c19880d1025938de06c857e9c6b03442bf4e33921e2072718c5eb0b1538be3128c54963f17ac58f4e2d8a8e1622715c5eb177d38a613083c09c2720447098a989c4f1dbc3394e2589722ad2711c6271481388652186f7147d387e52086f51485387606a810c9c3712dc26084de9c3312dc2704e178c4a2bb270ac0d5019a384e61b84ad0fc1) (q (ReplayFast.packedGroup 6 0x36e428a81cd0b06377c31a80d10fc936e617e83e71d563ad47568dd2839b018c0e64d2d8f7210c421b83e705fa3acc7578eb71632256c4ae895510f2312458a8ddb15e20cc46d581e301a234b46dc872f0d9e1ae46c885e71c8536e646a843708722c1c7094d2d85fa0f9c43c833101a236ac6ed85c10b92390c6ef8e48963310c475b8eaf1d663a6a246c65713a22664500848d1a5a164450e836d163134b6500899913a234b458cc3e705fa2c644ad895510f22c5457883311b560eec1de87bd173a078c0688181055e205404187e510d637c258cc3e705fa32cc3ce85c90b962c64559896b10ea2c541dd83bd0f7a2e74470c181055e2a62246ca011332274432b83e705fa10e421b84311b72164450e8a6d1d4a035c2f5848d10fa20444ad8ba5108232cc5fd85cb0351195e72385910cae1efc17e83e7177a26dc1b689ad12ea23825dec09d13ba2ef44f84231804e00941188b1b1c9625d232bc3e705fa27444cc8a01143a29b41b68ea5091a011c43d8875107a256c5b78b8b0f7e1eec2c48439086e10c432b85471d8d391e3df87fb1d6e391a768c6c90e71391e72387fb1d5e3aec3dd86f905fa0f9c4ad88791d56240421b8439153207b43648e410c993ade76c89ec9d673b644c24eaf9db226f2723cdb90f7d34b61b38d2c9b7310c4696ced914c130560e483e7182a36e4696899d13aa28147578e3f8bc617b42f58e471c7d3abe50289d5133a1ee453785eb1b5a256c4ae88d518923ab475a857d1d6e15fa74fc0d91b213a6e2f58dac977b035c7528bbd17f5391e0f487bc9c7f0f9c659879d1d9a1b3c2e58ab31dbd38e62f68ed51c7d38a61f382fd162a0ef476a8b9d030238e2706cd911d5e38ea6e9ce371b21073608082fd00c214542c180d11ba604b40e683c09bd71b243974d758aca1cba696c3e705fa0dbc3bc894512962d8c5d7888b189232cc3ce8ecd1d560cbc76a8d2d0d6a1b3c35c81e31aea0eec3de86f71bd535d669682fd07ce3aac3dc8ea9186e390c43185991c5130560e48db90f7e37b450289d5133a26dc1b688e19d661eec37c8c151b5a03444ad8d7511c137b61f38e3c9b730f9c71e8a8a9b5b32cc7668d778b9617246c84c1587ce0bf474d498f8b8a171c6c843b992aa22942cd43ab9b461de20e4c2fd075207241d58a3513c625ec3e483b90bbe263c2c88a0d1452035c2f18a2b0ba236b46bb8a2f096e189c4fbc581138b2d44423498f8bbe1f241d489c5131e178c51549c58f92394a1dcca31077236e2416c36918290ee63e4897b13c636cc6368a2e8757072417e882d075627144ec8a09151a299421883db06ce0ee24e2c5df07521f244fb89c51b5b17443d687b119fa0a7c210816302d216dc30e854b0ae5271617e85ed0bd6178c52d89c513ea10c41ed83671b5a227c44e8879111633841988dab077a3b543de81e302962a6437a8dd293ef0bf44e88999140229841ed89f70b2228747068ea493ef1f242ef83a9131e178c53b498f8ba2186c3d687b102d220be14f8420875711341d58a8d1db2268450489d90b22288453880d70bda17ac76a8a9910162114417887d16a22e946178bfb02aa06a2417c0d706da376c74f81a90aca12cc5fd882f1ba10eae7238ed90b221f5c2ef82fd0bc627dc1d5836d12ee285c0f68db317fa286c6f686271db50eae4c783ab10f62b2459843ab8dea1ef40f68b3119c223f41d5891315cd263e4c7887d16a23b4450d89771b653b467688db31da73a844c54ed194d63a8606b8dfc931f263c0f68e7187b233824c7c98f18ea29d24c7cdb30f6217444c74e478fae0bf4501899b1b662a1476c8591143a29b41b685e314ee17443d883d90c4e31525bfc6fd0f7920b60e48e711d423b443fd898513da26f47698591142629641b680d70f7e1eec37c8e69096e2dfc76e448d808e035c1b682fd11aa20b443c883f0b0204241998c431b5612cc24680ed1c8d3b8624d855309a93b4e3fd87c91b123b443fd82fd06da07b43dd8a59008e035c25b833310f62b245b78dcb0e5208ea738c1c905fa39c476981ed1db216445108e7f14e13b663eb8e529da73b4c76c4b3183da2cc276cc7d705fa31b45358e5303da164473f8a1a9da71f5c17e87bf199636cc4c581ed1ca616444bb8e7f86da035c5a2c4b7168939c654687d71336280c6d98a8514da0bf40f68627197f20f447e8aec839307245188a331ce228cc518877712862e2c3dd8c6d0de21bdc5178cbf145939d646585669ce326c44bc89e105fa17b42f585e30eee25145a08baf11563b5454c88c31c1e034471a85810972191c71d85cc9b6735dc2ed8ed29b5f03242c041c9839237ec17e8dae877339c46d641c99b66113473a81c91cfe2a3a0e4c2fd0772072476c4edf953239a45c64edd83da0bf46d58ddb06662acc06888551c1e3b6e564881c9db3281c4cf85df0bc629e42e88b090ac235dc54386f50c4e1adc40e8c490e5d3b5e01b803b03da08da754c0a11d513b5621b8b8c8f6712dc3fb41c98f660722744c1ed1bf139e60dc838908fd1ece1b78779128a2d045d58dcf096e1f7c1ec8dcb0b7a1ad43d941c986de1de44a28baf05fa27044f881ed0666035c0e449f7814a02a44fb85d10c390ee663683b9150e29bc25b8a0513aa267417e87bf0f7610e421b86f10dee1be454c8a811dae13042c48c9711be) (ReplayFast.packedGroup 6 0x1d741974191832206ea6e3c3f106d20cdc4278aa783ce2a9a662cbcd0f7a08046624dc58c6e371a6d6c3f71cc9336631582ff1155242636486250dee242432c8ce519b2242c486802b0a362eac5b1892d15d61e74754872f02b60a1c0328b07119e12dc2b349098dee1ef4484842d0f7618943648dad125a24ac480890d17422d8c575864b00b22f343cd879d0402146c0ad82871b561ddc41f8a0505f60c844f287711b730e141ad4dab807a36aa6d6c6f70f761514265803d0f7a24240c386250d923aa43978811119636b43258ac912ba1e6c28b85669b5b151428a85669b572acc6c449098dee1b2415882a7179a24243984d8f8c7218ec49a4d898a8a347e0c38a989943130c2c64ab184260e3c128484f81960c04198474387e20da443c8901066e0cbc06980cb0eba0bfc326864f0da61b542558aa8845718b455841e38ed2347a035c06b07ce1e5c21b8439085a072417e83a903c6108c3ec8ded133a267c50389d5140a07b44278ca103720e240288a6f090612dc14b82eb085205c40b6811701d603d40798743198623f443a85370456193a661c017003201023a1ca6f0fb22e2c41e858b0b1a188c2ef84c109962c24540874f0e86330a665c1b9024132962f38bbe994338f450f41e98e1a19aa0f1c06b07ce10c40f18dfb1b9e298a0f1c1c90fb201ac1f3842d1942078c6e781e899430724035884f886210dc392884f06da0f9c17e887b10ea21fc5b78b1512c2253c659879d0a3e1df44ce8a0514de011c0f688310daa08dc11d8ec510da21bc4318ab3029e382c1e0484f86da25aa0f4ce79143d078e1b2836f08fe06e450f406b8862072417e806b03d2299442783d903c616445108ccb14e1213e0f487d3086229941c5842d194211fc0d080d714e22fec4158b411bf907a621882fd109e0f640f48591194a284c52c8ccb81ae3a9443e8b511bf932962c883d90fa6332c652897707623a9433a8875107a18944c94ca5883610643e987e717621eb2427c43105fa07a42c8884f1426329452c484f8b221f4c2168ccb109e25dc4c58ca583da39fa427c7d3194a213c3db4ca58fa62ec40db838b08fd07a63e9843105fa2ee40f18a5d1b120db406b8a5903da12dc1998b3d1645078e3e98e5280d710c40e482fd03d201ac1ec8ca513b228244d08a65151e0dbc6c6894512862ebc5c5832f0662078c0648b1901a228840dc838900a229c408b80eb0b1616342f584c31d31329621882fd194a298c0f68a07133e1f346d98a870c4e20f447e8aed14dd35de050809b1c991a462f387ba80d710c4216872500d62a3c650836f1b1a1a444a2894b175e2dbc45d8c43134228244ec8431086e10e453880471aee132c263881501061bfc43882e11b4d35de27184e1160e3ac2035c431085a0bf40358d7714c501ae21886911cda0dbc17e8d8d128a2ebc58d87cd085a07342de860d0ba2176c0358df31b56296c4c389ed137a363c69a88ab1b8a297a6d5c5d100d616f43e6848105e21f9c73c8b5712ed213e306848105e21f9a0f4c431085a072417e81e9133e281c5478a630f9a35dc5ac85d90ae21b8c4274d778f9a39e450f80d706da281c4cf8db3150e07b47024ca586de0f646e7484f8c2e18842ef8477194907a61b78dcf086210dc39283e306de0bf40f68779128a252c4a18bab175e2dbc58d83331dae034470888ab109e21bc315862503d134b62f18a7a9943299451087d91cf13056178875683d308241708232839b1f343d841c98392001451881e903992ef632b83ba839b26c44f083e705fa1efc0e6895b12aa21e458a83bb077a3b543de8b9d03021bd454c810110ca195c19a8e3b01a2178c09641cd936225e44f081cc9633035c6158acf0661195e0df827d04c107a651889b112f227841f382fd0862289c0f48ed90b22283451480d70cae1ee42f58dad12b6235443c8c2f066a35dc36882811a29195e06b8b971b5a18d64ad88d51bf9123660d879c83d328cc60d8ebb14610576650858a800b072417e8c150eea195c246815d0c6a1644002897506da08c2002c2fd07ce2ef4002836d135a38fa002c2fd07ce2ef42f5800512b6255443c8b151d4a0ef43de89ad0302178c0f4400587ce0bf465980050b8221d475289ad1c7118d64db83671d663adc1f382fd03da1b243ce895b12aa240443c8b150ca619341de8ed5173a12dc0c089c10457390454c41cd99663b342e485cb156617b42f58ede800b32cc2e58ecd0b92203443583e70f3a1ae42e082fd162a38a41dd8ed5000a09820aec48d0cae0f9c17e87b902ba16445de81cd06da26b44ba85eb1b5a256c4ae88d518923ad4756822b0afe1b3c74f41cd85fa0f9c5de8775046217ac0e6887d10fe2e944b08dad007200dc4d680d70211073621b843907ce0bf47528ddb15e20cc46d589ad03c603446bb8dad1626384a0aec657091a0bf41f38b1912b621e47558955162a2574624895f1a5a10c421b8eaf1d6e08ac36786d10d7218d40e685e71cd2364443280d91d4e04940ae41cd9a5a2c644ad895d1892255458a84311d5e3adc11586d10d9e0bf41f388791d561ee42f581cd1c1918d62188eb71d5e1ee42f58eb484570bf41f388791d5623543dc872f160e39a475a86351a2a3ab41158e3b156518d628a857c839b10e421b881505fa0f9c43c8eab0f723ad473488d5107e))) (q (ReplayFast.packedGroup 6 0x34ea759c20f08860d62735cab3030a2a624d4c0130022003c19c8ea691c326a44bf43398672003c008801311c224ec3e7898706120c4449189830b330f6c2cc4c9f83de0fb419748e19dfa327c4a787f9128a222c5b183390fb2261c75980130022003c17d8ee712e225a4011843107c231c45b88e6b173a0ef41dd845b02aa172455988e09dfb0ce43ec89870026004400787bf08623b9a64fc3390fb2261c64f8eb380260044007834b12720dac759495987ce3aca321c2730d590ce64ac8339130e190c4a28baf00260044007834b12720d9417d83090622248c4c183db12c625ec58c838d12ed190e4ac8365193d0ce64ac836500260044007834b12720bec19c893b0ef625144a18b41175e190c780897a8c87004c008800f069624e41b2877b128625145d78b4117560bec41e8de31dfa172c2e4862b0c520d9417d897112d2008c3cc86d50c8a190c61b832f0b022ab44bf80cd072a25da6f1cb631bc53c061b280130022003c1c9839f1246246c06b8333107a191c2c04efd85f63acc6e581ed1def15ec1994de39bc61e6a709caed1261378e5a088ab0c8615f219cc0130022003c1a5893912b20d9417d8de30f5e0f6419c892307122c6448d4de386ca004c008800f193e25145d586b50db2265c3138ef6993f004c008800f06961dec49c495980260044007834b1272384c18489230ed201bc01680311df225144a58bab121e25641b7897b05e6327c77849598022003c0098e131df2252c487894517561da4037802d00623bf44ac82f3193f19dc125898b11f6080425b86251882196c32589350de21ad435682bf193d2566008800f00260c244918ef9128a2ebc17d88f91bc60f644ac4de38022003c00983091246384c77c894512962dbc77e88f91e0225345d2848503423c0c48d80d71bc53c0e7098011001e004c18489231df225144a58b6f1dfa23e477d8f01975e2d8c5a080130022003c17d897112d2008c166874903da0cbc199823b07b2035c06880d90f5e24ec6d688ab19b218a47078aad0ffe30dc0258eff8b921f7a77ec011001e004c18489231c263be44a28baf05f600bc0168ef111f207b4197833307b2035c4bb81b908fe0d5408b4efb83721212778c02d00623bc277cc0130022003c1a587771271384e0098011001e0d2c49c83091246261c1b58e1307b20fc449d87af0d6a1b644cb877b002600440078627128a2eac77bcc2d12613bd60f688fe9c27004c008800f0612248c4c383111306166621880130022003c1a5893906d60bec4b8896900461dec4a2894f16822ebc44587f906620cbc6ed83bb077a1ef43df8b9d08b203440df8281055e060459085991c253bce0d081169de30bcc12a4bb38fae2eca777c8b909c93bb61c887929dd707b44b88969004621543968aec9dd318a43158aac9dcb01bc016803104a2095415c82f8968b07b45a24edf8026004400786750cf623ec65188f89d8b0e943c84eb59c5223e2396c6290c562aa21a5c76505f6004c008800f069624ec396830912463b1448d80d71dbe266c3e98ee50f1e262c25b8e410b020fc446d893d10fe0e8475a83329dcb035c0098011001e19d433d88fb131623e40f68ee506653b9e18888f29dcb132c02380d710f621d443e88bb17162d445d284e3184615fc5fd85610bbe16f40d08ee38c3a1e1430c4edf8022003c009830912463b1448d80d7069624ec39682fb0d923b7c4d9c9b306613b7e007801100260d2c49d86c90612248c762891b01ae1cb417d83f11dbe24f44c987d716d623e40f6898b066612dc43d8ac91b953b7e007801300220d2c76ec90912753b5e0098011001e3a7c7204ec587223b12763c0930ae53b162c88011001e004c1848923069624ec3b287910f261f4c010831113063b140e4472d9d660d94007801100260d2c49d8765005e00b439689770b2204843c8879303721f4c4c3802106ce25ec762c679121223ea396c00f0022004c1a5893b05f60da41b6893d12f61f5c1d88b6b0cf623ec4c580210c4a3b6c660434b8eca0bec037806d0026004400787c906961eb43d886b507b21cb43c885911236262c18483111246108406b8eb706da25ec5b588fb096e18946124eb7896e3902396c7c906961ec419c806f00da0c441c584208697004c008800f12621f240078013002217444768eb70b7a1d9425b857d11a22e2c396878d0bc60d2a396ceb70b7a003c00980110ba223b42f1872d072225da75bc00f002600442e888ed0b7a1f243b287910b22246c4c587650f1e178c396c4b70afa235c45d8b6f1592004c008800f1582264c33c8675061223e40108923008e37441b681ed1b961cb411d434b984616244c984c106953ad60f688f89d670c244bf4eb1896e07b45a3434b8eca1da41a5878b0cdd3abe26a86729d5724240104ea78d92008274fc4b712613a6e06c8e99897239fe2588aa89cdb20f44aa4d578eca0d0c1a087af0f62038c14e8d5698cb07bc6324e4d80e601c43764e4b87b20d1a666c58d199a1972724c4cd099e2a6a723c41d083e01da721c95b0f39390606b88d991b2160271fc3d105220f5a155c72f164e1de20e2c2ab038a097a71dcc9b07aa0b046974e3985b61cda714c3f106ce07b46f84e118c4e1bd43258e0d8fe62eac4954e0b8c4e3b6c5984e0587ea06942304df1920221e46efc64d1ba7) (q (ReplayFast.packedGroup 6 0x164448d898b01ae12dc2c088d111ae2bbc5648b6f1dbe0084643897b19962f9c47d48bd8022003c0098f831246261c45e87d31d6a008245ec0130022003c49889870022003c0098f83124625c44b48023096e22f42c8891b01ae160446888d711b623545c588bb10fe256c2638c19154236b42e485cb00ca371c46784c30ad2137a75ac0130022003c48486c91542264c4ad8ccb1d693be62de8d710c953b7621a8ab497472e8c44f4cc592b21dfa5c9c0130022003c3e58edc92b325644ad8b3717421ddc4cf8ef90022003c009836512b2256c5d08777133e3e0c4918771121a0ce4662495986ca0ce40098011001e25644cf87711f06248c5c9890b1ef6331648d836d06d225ec49e8ccb1e5a23ec01086f719893dee5c988df12b2267c77ccef91e260044007801306ca3e0c491802f005a261c1b3897b1f0a3dea77cc011001e004c1b28f8312461dc419c835d01d63c4c4c3836712f6332c77c88fa9ef701bc01680310496094433d8f709dcb189419c835d06b603ac10084cb19992e4e008800f00260d944ac899f1f06248c017802d00623b945c9898706ce0da44bd89771ef609447c2c3570b2204725c9cee50022003c009836512b2267c7c1892300da10f422184451306050c04b8f8512760f9c65988310b7a170449a8b9311d93e16008800f00260d947c189230ee21f2c3c78f7b11f20db47c24ee58022003c009836512b2267c7c189231dca23e41b3836d127a3e1678989769dcb25644cf877106ca0ce40098011001e34347bd88fb1f0a0084772890912763e1e3e5878e9f0b0d947c04f838672275a7c0c7710fa61e3a7bfcbcd00413dee009800f0022332c47d862516822eac1b283390cf600844c58cc1096e2bb449d864b0d6a275c49183290b0a16f47bbc7c90f59332e0168031156319e4558495992b21dda231cccb005a00c4232846306ae092a665c339002600440078d0d1ada23ea4acc94317161dd41b28339005e004c008800f0062332c4cd895911f63ddc49e8cbd12360dc47bc4f7786ca0ce401780311ef53d16312894b121e00b40098011001e00c412882011e8a1972779c02f005a10b41ab8ef308b925661b2802d006225644c3837512f619dc109825092b30d944ac897b0cee3bc2665cb8b06ca0ce401780130022003c01887251eee264c7bf8f811a1a23e41b78cca9f031c947bf8b8b06ca0ce401780130022003c018842d0f7a1bc437a89350c6e3d7c1ab821311f20dbc1bc897f12ee118c19f4f5f8ee60ce41af8f5f0ce53dfe1b2833900de00b4018898706ea25ec7bec2131a1a3dc41254f7786ca0ce401780311eee261c7bdc36b1ef30d144bf4f778eea0d9419c802f002600440078031197a246c1b88ccb92fe2cec19f893b07b2345a65eccbd19953dd62d9855d0d553dce0bc817b0f7d3dc615d82f89edf024407c42c5858a08727b6c39101f1044e08980f89ed70b1c10e4f6985b60fc468a4f67870a0d127b2c4591ec71e745b1889c9ec31dcc19c867306c63d7e26080eb0b193d761c481b908f53d6e0c980f89eb308741b14f5787b2101c670898292b30ce41b2836f12b132f64c5802f005a164c26581b9197a163277ccef90b193d5615887bc9ea714ec2b44f5192fe0ce401780311c953d3e19c802f00623d3620683469e9712c42be4f4992e225a4011865d0cb6151c54c8ab30972192c7a3c51f0af93d1626589309e8717043cf4f418b8215fa5dcc7d3177136a61f68da89e7f0a0422c4f3d84e60f5a79dc2bf0d593ce61f884589bb30fbc6ec4b9f8ef62e7c22d44c78bd6131c2c44e7d92e225a4011857d0ca639f43274f378cf21e4a79acca10fc13cce25887e49e63004c008800f07b20fc449d8f2f8f921ec23d1c6c90f453c4e2c88f129e5b19ec7784f2b8dea2b9a794c70310213c9e3fe80d700953c963e787ae9e47146c3cd4f21815e04aa78fc3f71d953c7625a851709bd2d5e3bd885d90ba16321fec0d712e2008c5ab858102b6146c1fe8f1b8fda224a78ccb410b02191c4554f178f9e2fc278ac4cb0c4a325a789c3a319953b5e0098011001e164476b891a9e2317243cd4ccb805e00b46654f0f8b22332a786c48b09dd118e017802d08ce118c08b4f0b8fda224c1fd4ef98996262a59dc339005e00c458cc417068d25664eb897e91c310041e7459986ca092a1a5c2bd05ed0ce60098011001e0d2c49c83091246238417d8b3b0b321ec41ec833912360dc458c4339801e004c00888e106220c24037806d167616643d884210f5a1ad477c89431716252c6248339004200bc01683890372045c07583550b16120c2ef89589677003c00980110b7a3be44a28b410afa2ebc59d897705f600bc01688ab1e1603ac786893d071206e408b4f0d801e004c008831113060c24491834b1272191c61c45998622260c008800f00260c2449188e10fa21662785cef912862e2c78545998b32261a785c00f0026004447085d111da3c262f1858a9677004c008800f069624e4184892306e2035c3bf8b3b1e0f16f42bf4f058a2a145c2be4f039dce116c0aa81510afd3b9e0ad81570afd23860078013002224ec4708ee6983f17ac5cb49a985ce0b2a4acc61d059a158439c48e180260044007834b1272238460f89a912b21e72470c9a906ca3be44a28b630f3a0f641f388e09e031f443d84efd87ce) (ReplayFast.packedGroup 6 0x11341bf838912360e1c4ac89451c5612b45d58b8b1296243c5d7809701de162a256c0130022003c016838b12721ddc4a5890f128a2ebc5d5837f12b20e1c1c4891b089a17ac2f680978026004400789390c4a248c47c8ef503da25c44b48097117a12b432d87bd040a225a256c6f7095922f614584b581ae0cda256c97112d21c2454c88e50dfa07b4591851d004636ec36b83f901a60cda04bc0130022003c49c88f9124625c44b4802300d6310c6e08dbb0f7900b619c80130022003c25680970ee21dcc4eb893911f6248c3bb8625128600b421e8983067f0bf441e402d895a00b419f87d913350cfe0168013001e004404b877311f612b448487d1127500b6009800f0022025c3b988fb0ee224e43bb89431716252c4878c49128a2ebc5d5833913ae248c2568959005a00c419f893b096a25ec45e8021179a1bdc751820101d6092c78482cd11da1cc435a8f26896b07b465386b51eae1eba19fc33f0026003c00880970ee623ec3b88939095a2564484899b117a12d447c48bd805a00c4179898b0496132c45e44b5812e1dcc3b8821f0d050cfe009800f0022025c3b988fb0ee224e43bb894b121e25145d5833913ae248c3b084ad12b20cfc47c8ca70d6a12d41ac80eb1316132c5ab44b58026003c00888fb040212d46208996896b26dc10e433f805a004c008800f00620cfa231c2b90905025e0098011001e12d449c8959012e1dfc4a28943171612b4017802d168a32f40dc8993022e03ac7c18923172624ec78488ed19960f64203898305fa373c231897a99971f4463a4b938022003c00984ad131624e44ac877f128a250c7c18923175e2e4c665898305fa2bc477e86451079332e21e8d511cf21f643424b938f2e25643bf8945168212dc2c08011001e004c49180d10afa05645b18bab095a01bc03683d908521e7421e8d510daa23e40f68e7c968b262c25b80130022003c25a893912b21dfc4a28b410b020ce401780311236035c7bc49b7858e3cea3f5c5c111b912d604b84ad12b212d226dc44501f112d6008800f00263e0c491898b1e26246c25b80d71692004c00780111e26246c7c189230fae035c25b8edf0042044c4bd8ccb11f61894660864b12761ad4690879113060bf43d783d91dad044e0f68b450eba2bb204bc4ad012e267c3f5800f0022004c2568f8712763e0c49184db11f2256401089b711e62f4c21e806f096a264c19c835b04360bdc3eb800f0f2a120c0c6811289b7004c008800f19963cb447d8021096b2e4c3c74097895a256401680130022003c018877f1296243c04b897b067f09441098ef104023dfc47d4097867200bc0188f7913160cfc4ac877f12862e2c4a588bb16de25145d78b63175612b40098011001e07b468c8dc7096a025c575864d1326189c77289351b5a3bac36c893a812f07b44c583390026004400786b51de6265c35f893b0f9e136c4c98f5f06ba0d6c100821b04660b346a18483031a025a7afc443088a025c3898e0689b70ce426d820106b63d162168b7e9de7003c009801113160ce477588fb1de60d6c10084db99f2136c11b4ef38886111404b870f0fb2381a775c0130e1a18dc6e2866b040208cc1668d029dcb25c44b480130022008c007875d0c561894313832f0666264c49a81571b8a30dc2608aad015a16326e3c1ed002600440078dcb0c9e2c8c35a86230c4e264c49a870d1b8a19ac260820109be08cc2b082cd0ea90cfe0098011001e0cfc0104d19895618a43274b3b92d2008c18082ff15590cfe4ac877f128a2d8c5a08bab095a0ce401780130022003c01884b71b8e372c4bf8b3b067e346449d4dc7896e004c008800f0d921b3449d8b3b1246160406880d91dd522f61008cf8895b01bc03688bd1f0610847a28011001e004c7c184ad12452abe1668458917b0ce401780130022003c0188dc7067e248c7a284ad926212b40098011001e22f449c898712b200b401884b70efe25144a78bab16822ebc3fc8aaf12f60944109825511f60b343128aed16e6035c19589771de63b9256cc0eb15b13d16008800f002600c419c802f067e248c49889590026004400788bd12721dec4a28baf16822eac3b988fb095a261c0168031155e132c4bd8cf90402094275fc561131612dc75f4dc79b8e004400780131e9e248c25688bd1272261c4ac802d00621dec4a28bab16822ebc4c58aaf12f609441098f4513253c9e2e887ac9c0f15bc3a84dc7867200bc018806f00da0d14215467f960e15a2256c339005e00c47bc89590026004400788bd12721dfc4a588bb128a2ebc5a08bab130e25a4011867f1336371c4bd8677131623ec25b86250c962bb414481e716e6034406b80d91c0e146428f84ad09ca2ab475ac7fd0091381e4b8896900462acc61b87ff155a012426284e09b8f004c008800f1b532abc4984c87896212e40f6897112d2008c06b8f271c0e0a1411d4be783da25c44b48023066636a406b8e06955f07b44b88969004612dc57687df1b961d7431586290a3e16046ec8da9155d19fe4ac80130022003c45e89390efe250c5c5894b16de25145d78bab130e0ce43928be711f219fc0f682db1662258c3b98233126a23cc100863706b6112422380970e2e3d7a5f3c725117a19f419c806f005a00c47be48bd930e25640098011001e1dc47c18923117a24ec3e487910f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c206830b008601042168b9102c20d641a3838103f52396007808d1a5e309a29dc5ed086a1f0a1e2c4b909622a9a19cc0ef0bda162a11bc2051bee196a04bc7090cb501be077858b02f6041a036c7d11b6501360f581e5155100c61c3843d1aa100b60f382ff0665008e06b897a802719ec3ca40118c6e1c64321400f804625dc009800f002225640168389130e0e4449c838d11f21dfc4a28baf16822eac1c18da9124500be2ef858e804700b404b897f06fe261c01881a5034600bc7a7898313ae23944ac80130022003c1c28939070223e43bf894f0ff225145d5804d12e225a40118431173a1ef422c82a9065a0b6c54c89270e16312c5594031805a025c4bf837f130e00bc7a7898313ae25640098011001e0e1449c877f129e1fe4629402f812e25fc19c802f0062392c0078011002624ec4728959005a025c4bf838512720e0447c877f129e1fe44a588bb128a2d8c1bf898712e2008c036806f1c0a1e7436486d30c922acc4c588cd045b011c6e88f5309c101be0098011001e24ec016809712fe25641c289390efe25145b1879d1262004c008800f127600b404b897f06fe261c4ac838512720e0447c877f05b601b4116894b117619246e884e10a761b4c472895900260044007802d012e25fc1c289390efe25145b1897100461e7c2e58e8b0ad101b6026899300260044007893b005a025c4bf837f12b20e1449c838111f21dfc4a28b63106224d431b89431716252c5b7833900de01b401780310f3a1ad4364899b0e1a262c023823704020d1c21386ad078a3d82472c95900260044007802d012e25fc1c289390efe25145b1837f130e239449d8afd8daa267e1f9879c91cb004c008800f005a025c4bf838111f20dfc4c382d512b20e1449c877f129e1fe47a7898313ae2bf21fecb8b1e11089e33b8bd0812f00b44ac80130022003c06b8097127a0e2c1c3893911f207b43bf894517562d045d78333066e1d7417e864d0afe0a2c3cc83fc812f035c4ac80130022003c04b8997175e251411388f912f624c204bc0d712b225c4011809703da3b4c46b88db159221fc19983370eba0fbc472864e92f712dc5a4811291cb12e4472409792f6089c04b8944844f004c008800f005a0e3c6628938812f035c0098011001e3a7c5b9404d805a25640098011001e025c4c38227043e0e3c1c683811272246c4918777128a25345a08baf174a035c4cb804d0666003c0098011005a089c1c08923012e261c1c78939071a246c4ac821f0eee25145a0894d174a2ebc06b89971e32013606b89710046160425c84b709622cec3fe8c37009a0694086499787da07bc19b44ad8bc6308a113c0130022003c11388ed0026004400788f9012e261c0168959132e12b4482890715922d4443f894b0efe267c1c283911246246c0f680d7185e0cdc2de8f30932f025c4c3802d12b2004c008800f10b22dbc4a5877f133e0e141c889231236035c4cb44ad8026004400788f9012e261c312802d12b225c44b48023095a246c5f381ed03d607944bf838512721ddc4a2894b128625344a78b411116243c5c58ba50ff22c0c2178c4319f2196c2668ccb0afe3d042e185bf12762acc61b8f4f15322ab44c182b5055e275c6ddc3050775332e4b889690046033472482cf056a08e4081845e988707940f5897112d2008c1028225153220446dd80d51c2a16fc5594be78026003c00886251c2510be0778be68313049c217818897cf17942c544ad8026004400788f9012e261c312802d12b20e441c1893912461ddc77a81ed128a2c8c5768baf1885089e0098011001e23e404b89870c4a00b44ac822707220e0c49c89230eee3bd40f6894512962eac5d7899716de2c8c5768be6844f16540098011001e23e404b89870c4a00b44ac891b19960e1449c8777128a252c4a18bab16822dbc45d890f17162c0c6e382270cb61bc472880ef01da1c2425681e515d608dc11986b501fa0b3416d8e250afe266c2e58ebf0eae1f3449d4e5192b2025c4c380130022003c47c802d19960e1449c877712962dbc2ca891b044e39e4312890f0cb6371c4a18b8b1606253c3fc894d174a25145a08bab0b1617b472881a50e123d2273cc2d503d608ca728c0130022003c47c8097130e25644b889690046041c08580d5019a389422f8233056a07947244e2592e225a401182d5059e08b47128e7c844f371c0098011001e23e431287771296243c4a18b8b1606253c3fc894d174a2dbc4a28b411756025c4c38959040a080c256858b1ca2068c0c3810b044e117a728c205040612b44b8896900462a6472488c3019a15fc2c08dbb020e12e411281a50b9a394457544ad92e225a401184ac9b8f004c008800f11f218943bb894b121e250c5c58b03128a2eac4a6895912e225a4011858d19f2196407780ed040a36c454c84b1102e22b432585130d1213ca6ddc581096218944b889690046042408680ef01da06946d88237047207ac1678f489997004c0078011123623e404b898712b2248c06b8997116e24c465ec4cb190f12dc7434c43932e2f9e28e84b1190e2cec5f34b93928a2d165d58aec932f07b45d58baf194e2c8c19b833305160fbc4cb49d787b63d424dbc5c70f3d265e4b880230a3a23962588b3b186d22f62f487be895b03bc0768e48812f004c008800f005a0e2c49c87771286) (q (ReplayFast.packedGroup 6 0x2644b78263078a08da131cbab0c46192c712864e8407269c04c896f005a15fc2c085cb0b9239fa034ccd50c7a18fc474869b140e1ddc4a28b410406073c5b186a30f2e1da43b380a9014e021c042806900ce022424481fb068e0f647a18d7f0b66098c35086a7084e11d43ce875718c31b2450144898d36281c3bb89451682080c5b186a30f2e1da4043808500d2019c0448393046e07841a383d9084e098c7a18d7e84c71d9c56642378d36281c3bb89451756188c11b41cf8d36281c3bb894516822eac31e863f11d21da431181cf04060d140f0823795da27ca101c6a30ece021c0428089019202f42da8f411afd073e34d8a070c6e27ec3bb894b121e2dbc4a28baf1756253c31e863f11d202ac3438623010e021403480891cc607f424486d30daa31844f1836f12d607b4327823704c612c44b780991012269c0e782030fc9098e5d78b6307f234c419b41cf934e02644b78809186e1f9443182ff04c6073a630c9fb0c46029c051824b040231844f944898d36281c31b89fb0eee252c487894516c62eac31e863f11d202ac31189a7014e028c04c896f0f3631f43258ca703de079c28d89e30496080432e8489155a172c61b4cd58d36281c3118f488d471a6c503862319aa1a8c31b8f4993fe093c35f8c7c8d471a6c5038cd50bbe02a405389fb12121ddc501894517562d8c3dd87bf177e1bc437e89ff0d463c4e2ff87568d4710b43b48623134e02644b786b50d461e6c3ce864b0c9a0f640ad82870a360f3c6c889ea99ab1a6c65bc0fd140d30463648c108f1317043cd469b93e632dc501869b0cf6278c7898785096e3d544fd86230152029c3c487570d6a192c4828b0b0b2232f44ef47898d363c4c3c28f5513f6188c37883cd0152029430e85df19a11a6e65b8a031e2602a4053878919aa1a6c3e9875a99ab02a405387d30eb132de7aa89fb1e9232dc4f383cd1e9e33543d84f4f9eaa3d3c4fd4f559eae3c4a66ac869081a27bc4f58cd518e132de78986231eaa32dc31b8f60996f27fc1278cb69ec327ec7aa89f31ec23de46608a0a9ef30f347a787ac9ec3188c35a8c2c9ebf2e3c6bf4f5593e63c4c7aa859113bd3d5e31b87889eab12dc4828b51187d3d460648dfc9e2717d478987d314053c4e1e680a9014a18642ef8f129e9f1f247a4c90914153c4e66a87ba9cdf05042dc4ce389963392664c5e31afd1fa605380a304260e3412940ff85fe39ba07ecf1313f61ddc4a18ce31e5a25144f98f491682252c5b788bb171603ac05280a3096e131c2be8581199203240ac89e70232277c07f80ef01fa139428b83090ee6269c04c896f0f7e1eec21682b506c62ccc54c8201042627bc5598e7913c50c1e3f483069993029405185810192035c6644f498eee250c5c5858b19c63cb2338c7610ce13cee439894d0eed3cc63b9876c9e5b02a405285df0c313c9e3848f550cbd3c66327875d06653c4e3bb8f13128a2d042de8c029e27250c5c580a9014a18642ef8c2313e53bf64848a028dd3029c05286e89de710f4778816115453bc61bf83429dd70bcc3a94ee58ee219ec1c7878e9dbf103418583ce9daf1adc34942c586be0b141ae4ed3803a039275fc2750d6139f61a2834102da39f2751c30b06823a7e204840b00ed39f614f8076956f18fc34e829d156e3012728c2a717192cfe33c8b3e820b116422e8151020a069a725c79b0f3e1b3c1f58c369c8f1d941e883d702e20a4403b4e25864a385632288aa9c2712a42bd833706620a240e0830115513816299817100ed375e454859b0b3a1efc2a1817f015e052c15a880b102a2a6441d87e51c1e04ac18188aa9ad3371c2ed87e716e6103c3d7414f8b46166c0bf814f1ad1371e3d887ad08222dca6d9caa5083e1ec26d4c90110f2374c3274c5b8da6316a6c0c7d51acb0bc423e489587ce0fdc21d8895186d356e3e782f30eb535663de8b9d1ee60aa454c4d57805600a43294d378c8a374a69ac77915a21fda68fc0c3139d246e4ef80170032005448d4d0f8ed61d8c1ad835f033203e267cc345017e2f9a67bc2d91569003e0078e469987003c6614ccb801e34d21b0c00f06c133160078d8097fb003c5fe4c53801e375a622c00f1ab5310e0078d64811b003c0464c27801e3562045c00f011501060078040935f003c4d7408f801e023a021c00f0085011600780449347003c4d14ba9801e2ea23f3c00f0fcd30160078d0e9803003c69b4be7801e33da5d8c00f18092dce0078bb096b3003c5ac4b3b801e300255ec00f15792b6e0078ada80ef003c03b4ab9801e2ae2552c00f15492aee0078aba954f05c40b283d2933731146a9498382c6050a472c7d111c925de007897691cb266c4c1841717861ebc47282990a661baa4ebc4b711b9266e007899b082e010c02088e906fe0c241af83431aae03924cdc41718ba105c0b587b09327178c3dd498b82ce12024c1c37f1305261e0b28144930723a43e7841713060bcc17887af001e2ec44e3816f0f61260e00787cf082e2ea4242497f8a7a347a472c00f0db20084021804511ca1bc437b88fb12b318dc3b9867291cb2564472893c92ef1bc437b89a311f525c61a18347073607ea4b4c00f0082010c57b495991d201b6007806c91cb003c4748c7111e60c2c20688e50dc22a944ac87c3171e177c476813907aa1a9455e85b692b3) (ReplayFast.packedGroup 6 0x1a60828a0b13e61ff44a28b630fd22d0477f80688fd30fd41e6c5cb0f3d01a63fe894f0ff203f40828a0b00d2281c4a18afb188e03ec4d3809912de0f342f987ed15662044422886913fe069c3de89fb0df60aa4501845f06ea278c33b87e88ffb01a463d45f387e625145b18e64879b0f3407e89f300d2281c6238105141603ec04c896f0ffa21044658c37034e0fcc2f9836b06ea279c4f180490612209c4fd87771a1a1fa45d0842d0cee280c16c889f13bd209e2658777128a252c5b188bb0f3a138c368867e8be70fcc3bd8d3b129e0a143fc8460879b041450580fd188e01a450389f306ca1dec4a18afb1716252c5b78945175e2d8c5a080fb134e0264043808512de02241c6838313c6398c1f88c19153e172c2e48e130b020344712832f05fe0f343de8b9f1bee3a0a1e6c9a7013225bc2198869102a1f8441380f1194101a607e806901520294051808501120f342c88619172e0e7409080df0ee22f54216843113d60c241ad85f30eda16b42ba83d703ae23a2623c4351a092f5605280fd0b220f340548af90c312e5e1c880a50146019c090811f0176039a4efc105141602644b78841186e069c1f9845c85a70b4c67b44d981b6069c0bd8e4e81fb03f42fa80a9014e029426c8a03172e18742ef87bb0de21d642c989df0cf619d44f989e313f632f4265847111692e5e07e85f5079a164a3fac42d15e5136607e85f50b261c9407e80a9014e02941e6861d0bbe2f044fd87f513de13641cb8cae89b3022404380851cc6029c05284d90716072465584828feb277c4f985df178227ec0448085010e1fd4731836901ae13644bd89e28feb177c5cb8089010a17cc034806706162b8c2bb85750fea03944748f6703a22bda34dc5750ed903f607e8a070fae27bc0428087011204145058c5f13f613644f1869b1cc61a840828a0b0fa63182350ca9f1c52256a34dc0fd140e1f4c50187d713de317c4fd84d913c60b6c0828a0b13be2f543b88085010e022435085c11afe01a418483850d361b243ce89610ff211643b6842d188d317e0828a0b01fa281c3e98efc8d370f6434d4c478fea0d725eac37313c6136448489fa978f0fcc3688d3a81fb1dd407e4b87870e343258fc5491c592bee5c58b1e959b15dc5664869934e0264219843515311a864348a030fa61a824ffc9a7013238ac54c892f88662f1a434c9f3020a337a41bc04706e62e1a350ca0701fb164c07e449196263d02244c3e10f39093e1f98458846f14f42a4872e820b093c3e48a070f9a08dc04280870112280c3bb894f0ff2250c5c58945168217ac2f687d113de269c04c896f0922122408283d918e227ac2068e6306d620dc07d86a113e610cc25b8cd9153220542c0882701a203c479a4837849e1f2450387cd046e029466d80a90bbe1e9e2c986188923093c0528cdb01521f2450387cd046e177c30c8085010e02242f18d7f140617ac2f687d113de1ad43d384908d3701a4033830906861db42bb80e48923281c3bb8945175620dc4a787f9168227cc2c984b7185a37f407d86530c4a03240f089fb09220d9434d89e7068e1dac49787f18a0e16ca34dc9a7013225bc068832b1c1e1a842198a9889231ddc4a28bab0ca607840648087010a02241a48e631b96317a127ccdb0152029430e85df10d2281c12783650fe2277c4f98777014a028c4a2894316822e2c2c580eb1ea2045a127c0a9014a336c30e87b10bbe093c4f3841717a9093e4348a0715f621a4503877b0152029466d861d0bbe17d434d86b5128a2eac5a089f3096e30b43298491049e1b645014491971616242c589a7013225bc31284910f761efc37d86f903062a6470780ed1bfd21a62fa859113be27cc34d86b50152029466d861d0bbe029c0518085011217cc63a83d9096e27fc434864b0ca6189462381e113f6278c33c825490d3021c04288fd120a2e2c5a8858b0b0203ac06b89e710d210342258b7c988f0f64043808501121d746238e6318d70db47204c4790d22f5620689ef172f1fec4f549ff86ca27fc325875d1c8231aa4ffc90516a232542c0469b99b61eb2121c6730cd2090c342448999b61ed2082ccdb0f6a1bec3dc85490eee253c3fc894b117625145a087d113de269c04c83d9091203ec4f985ed0d3612dc40883750b021ff44208049020a1cac272448999b61ddc4a28bab129e1fe45a089a7013225bc4ef83770912116422d82d905b635640d28849156612e43258c3f0ca618ac0f846a1934e026422c845b1e060b4c741469b8bd617b44d380990f721bec22d8f031d0508de50180fd0eee250c5c5894516821f444f789a701321efc2198435046e03ec4f98b970b1612dc40a8581104e393c07842378eea164a034c06914161a6c4fd863713fe08dc35085f50f9a31ba350c6a1046f1a6c4fd8637049e08da353c6b718f91a8e1a280bb17cd1a860348a0b19b63cb234dc69b140e188c4d3809912de1ddc4a2894b12862eac5a088bb121e2e2c58189f315da30b425b84cb18460a242be85810cb219742c68f1d02b20acc73544898d6a1ca43da83d908b111d63bb8ad10c9d01a634d8a07188e01a2131c14107a901a635180a5015201a430c420396822f520e7c6bf0c9901a604380850112335431f863d11d202ac0e7836500d2398c34d8a070eee25145a08baf16c636b410180d9134e))) (q (ReplayFast.packedGroup 6 0x2a9c1e882b7062e0bdc36c82789fbf0e8423e847f05da05ac03b4fdd8d5e1aac0ee82769e531c147944df59e0a37d27edc38917a5356e33b8d5a9b3f1bf46cf485d90ba1dda7ecc0e306853f5e109877306bd3f562e085a09fa7105420980769fa316d42d9813909fe01da73bc3f1113e256c79c845b153e30641428d5902aa39da7e7c7670d66254464a4fcd881e34ca310ca1b06ee297a0c8c6210322185a7e5cd0f0416010a7e4c3c3077e0c0c18283eb07d22aa27e3c1f5068139863d887ad0dc6003a5b6c9630c4a2db24c7c94516c60f9c17e8e61196502164a28b631daa02144c78fc58df21a424c7c4391d9a263c4088e4a810b3b544a28b631d9a1efc5ce85e910222a640428e4a9f87171c55a427184e2005a3a6c74d0c353f0622380169f7f101420180769f7b1ed47ddc411081e01da7dcc76715d21ab455d829f0a4e1bba6b4c7cd1ad1365e3358d970cdd3ede21e835a8f831ef45ce87c09e7f0a1c79f4ab78e1e1c4400a406780ce2ada702c0671c09391e0338e469cfb019c73e4ea380ce3a8a6b4c0671ad1371e0338dc680db019c036400f80ce003a661c0671985332e0338cca86c3019c1b04bfd80ce2ff2622c0671889310e0338c42984f019c613401780ce005a00ac0670029006603380189a03019c68047e780ce1f9a602c067180930060338c009763019c5d84b7380ce2dca5acc06716b12cee0338b3a957b019c55e4adb80ce2b6a027c067009d2b7e0338ade80ef019c03b4ab980ce2ae2552c06715492aee0338aba9f6b0a2c785498787aa0f3c0ca89869f672e3c53d4fb180ce2f5400a8019002e011433641cf8c4e073a7d7c29b03f93eb6033804f04953eae1b4884e9f53019c00787af1f4f0a741a34e5980ce006472c4c138d7e304a74fc0671d3d3e9614f829d0691271e0718395138d3e8e0338aa50d59396e03380191cb53626033877306be19bc6c4866a9f4305947124f9f862a006c57b83850176259a7cec6b10d560b0c13b4f9b80ce005c00a801911e53e6616082769f2f019c2ea85d7001e332a6d9c0671b661eb2662c0670f96331279bc76f1e6d004e1d087d500253e562a9849b0a113e4e00f850304f13e4603384ff00ee174c09985b49f1f13547c6c01d01f138960c98e249f1718946164f89896e137a7c3c0cd1c1d3e163ec8eea9f070fcc16c84589e4316842cd81811e413dfe3138a929efb0bc42424f7b80ce1d4c3a882f10ae21f9c5ac87b69ef3256c46a857c9ecf06640634f618d6a15843a847e3860a1f8a7adc1b31cc53d5e4848a429eab019c30281b718021d5a603c20f180d02de05b812a9e9f08341284f49896e339279ac42d09053cb610d866a9e3b1bf45204f1b83a226a40ff41cb8396098277ec4cb1daf1bf46724543914a1efc3dd859b056a150c3e04ebf8a0a141c26a4eb3896e338a73fc5250a1539ae736879a9ccb07b45124e498b7616cc0b281429c5b1b245294e258182050a660ca43147e330451d4e1380ce00546614e118c4a192a704c0330a6937fe107835a9b7305b42154db5871e36c61eb81d70439363e03380170032005449d4d8983322b7a6aec2c717ab019c5ea489587e22252035c31b00d5001610f800499df1adc7084c658d0e33ba38ec6c318c919c6033816100ed19b6338866c8e371c6c04a871c912b0fe444a406b843e01aa609c62518250136014804c878b00a41e24d31807a39220e4c31b039133de01d8db099bf0dbc77a4cdb932236d266bc6271dad25fe050897e99ab00f46c44cb78c763572657c63f1d7d32ae1c38eb28d1b09fc3464c95857e382263dc6371b1d31be0338017002a006447d4c6180ce005c00a80191279317e0608f5a98a7019c00a8019002e268a601ca3304262a025ddc06717752f5600b8c52973f20cc46d4b97880e1ec25b3c30917ce1a8c00d82c494170f9c4d94a078ee21db2501c5df165927fe1cc834493f70e041a049f387ce1e72152c2010549078e24d81e293df074c0fd49eb881a1ed21ffcf1b07fd279e064834893c709d435649a7968215f24b7c20b06b5209e5d58baf1bbd209622d8461054e0b7a3fec62b037a1932353c6270d4d1ba638487bd056203c22facb670eed137625c88dc85070a0c16f410587060d0207ec4350f7d03c6312865a81530c246dc40a78d7e189c418864d07b207841a040a583a207ea051c3750ef102663668c3681131b643d6408782aa116a042c5c70b8a2aca034c01b0285019e07e85f50b22281c3bb89451682279c07e85f50b22281c0828a0b00d227bc4f9877712862bec5c5894b16de31244a28b630ffa269c04c8087010a25bc0448c030b7a172c0538a0307121ba461b8825104e27ac21e80a91cc6204437d8e510f7a1cdc15880670b1a132c26e89fb1aa2278c1b7823880cf03ec05280a300ce03ac07881170156039a4f3c0fd0bea164450389df8eee23a64a18b8b10d317b43df81830b15209e4b780991566269c6c88ed50f7e17b454c46e99e3e3b344f389eb015310f437440a7820a282c03489ef01fa17d42c88a0713e61ddc4a18b8b0152029c05287d91612177c3df8c23085a27ec240848319ae0f641b28d3a8beb01a44f785f50fae32da3fec105141617243fe879b12b623540828a0b1dfe27ca3fec1051416172403489ef01fa1b3c28e8a030fb217d42c888dd140d) (q (ReplayFast.packedGroup 6 0x433449a50d1a1a228d284ec08d011e022c84e514f8dea2a328a6c7d91611452e021804106c545261f88d26a28f09d41eb51458d7e297a891ca8f15062a2453891230eed31a66348c64a2872a1c52f80a3145d45063748ab4a27f04fc2f885b6a27b41ec13c506fa0de005a89dccaf011e1aac8768720a27335345445137811a023c0458eaaa20f086c1ad4787a20e03e20c8c7870722064289ac591176544ce5168a5d12c628fa898c309070a2ed43b681d512cd44be16d8928a25b0d1c1a0839d01c9334e3b585b91d0a334a895cc1b0f3d44a63cf90af146e306452450f9a15e43e451b512781ea384a892cc7114c5448e4a586fd0c5a243c58b50a184ae4282890c7fb1bce1eea597cb2f162d447e525843114b144760aa8460a23316dc88c8142a237177c88ac7bb0f7e445486951198aee16ca88bcbd51c260d6288ac6fd2211444e3bb8b1d1ba1444635c8730a21f41643dd510d8aee43da885ca530392290a060c0c100814426527843114b9441e0cd81930b6d440e2f891030b6d441639f87410c39440e0c5861ca203057c6694f758a0a3dd2171c26705c60a826f3cde714c127ee18489faa1ff058c66950fd8a0a17bc2d950f78ed61d8c1b18bd521ee010a87dc3c1077a0ab413050f987e2292258dcb1b12f926be1c389ae9a7b058c69e50f78ed61d8c10a8362931705b44c5427780e204dc0468276a1eb035c5ba484b909607c2879cb7502b22372878cc53196e268a877c0bb008143b635582c30d613aae00a8d8f18de005c75550eb948e30fc51050e983e6077a873c13d0115330e66190e5841e0d6c1b1838d2121438e0fc8340a1c3242453050df87ce0f0286ec63f04e21ab286dc5b3032e16e286cca83184629c286bc7fb14b941761ae835b008208547094197832e417281ec9451756319481e42cb97e60b2a661c01519862f541b150d594ae10c453250d394a210c452f50d183da291a867c015028543360f69036a1971e7c4818cf2a1731ef482cd0590dee1bd453e505994fe1bf45424cb1a0b232c485c50c98aea126450350c7872e0d0a862c5ef0abd281e1888a068fef230446e8a870fee2a2a861c575093243061888f30a1470c2c85150bf8332384a852c575214942f63b689d3061e022a852c01d0a0e429285dc5d300ed42e65218cb9148142de0b78171068d42d61c08bb4a0b3416452150578612415a5aecb5d0af942ce1c18bb49a9309ac00b863f1a91424e1849092a16306640ca808b062a031a857c3e707c228e2856cfd30685400e164900298ff1afc63f50ab8c4619cc67350a5a14a16ea841d0830a5f14bc25f50a985e241fa853d07112b542960b281950285428e74f8346a1432bcc3564d4b8aee352c00a509f832a022c2bb85b4a0ef41dc5474e6f8aee39ba743ca6b145e29f47438a1aa13b1c7c629509b94aa291417e83bca133295c0e48a46a12f31b45464e8789963a1a4bac3090d460d7a000c00112e9354e52c8a5d1aa6298284ac2fd07b60ef2732ce65146d3c7678e8a3e9dfb2a1c5478a6f15021afc77e509386fe259a789c5fd1e25424606080f8a11f2a24846c6fd1505422e1cc8342a11300540105083885a420a843cc6d0041420e57c8425884a420c2d947818f021db2842c30917ed420e2ba8032a10315d42bb808ea0ff1f3c3ab507d93061ed282ec0bd20b941ee2ba8577011941e64ed879ca0ef2a044848a8a935700cc25f801d135514a629484bea0eb14a43ab507380e601d421350719202192a835c9db20d541be13781dea0db2a346778a64a0d72a2435b8a8ca0d30b2416086aca0cf28cc52a8005148941963ec8756a0c706740ca85b6a0c3293c82fc90914a541760b08142a0b7416c546488985fa222282dc7f71511416651f8a411aa628ea68ac6b91a292dd65ba8776a0af3f4c82ac37f0681414e59a8a8ca0a32404826cce72099413e2658b38a09b193c632904b948207b45174e559caa2a1a824ca8719762a02823c39b06813b5e4ed8a7f150a410476b50458c762b8a821cc410cbe132c535504194fe132c536503f951240f665d8a82a077082c0ef50398d4e2a2281bc62708e940d65468c6d151140ce208807692ef25dc37b86f518f623ea818c36506bd40be5b485b2a05b14cc355502b80ee13fc61350298d6e189c67450278996137c5858846a04b0c641eb47f18aea1fc2811c2050e02196a810c2e7203f110c241501d883a1b943d74f4d86163d327ecc0771fa63f627a7c1f51e9d406e182883ca0331da41a2501783f20d226c1c1251b05383659886b71c1940561c48358a02721c4412501181ea0d62807c5070d5540361f8845aa0170e340288118a0130e1c7eb5007887a0f42802c213070e19dc6c48b86a0070aec3ab50019c1a193270ec1a51c393ffe2228bbb06120dfc2218e1306bd3ff638c87171c253fee38987151c253fe63ac875105320bd2425c84b10113e762838f9c9fef0c241c08d0c9feb0b6c68a4ff386120e047eb4ff1890e13c27a9c4e11ea6139217cc25304a20a5417c4fef884e01cc0b481710ae618627f6c63b0c7201027f5cbe701ca3fa603881fa974f0de4023877f174e04227f3c379008e2bfa7f2c29505ed3f8e2a684d49f2317c47c84fe185720bda553c5330f962a9c240816b00ee0a4c1e983cf03160c642e88144954f14cc14c807702ca) (ReplayFast.packedGroup 6 0x1e6c3ce85bd07b245c27c5ca831f1629c28adc139217645c481dc1690c393d9e21683d695570c648ad8f670029190e31e8507224a190c84645f58596177c3418ea30bea2aac85d80770fe22b347e8813911f61d9c8da4aab94d212dc1368aab23d22b3481d88faa3d31ddc4a28b410b7a15f22fac2cb1d46177c3418625049217d485d80770fe22b347e881390ece1ddc4a2894b12862eac5a08b63121e01648d991b51246239c49d8dad1e461ba457d91aaa36b09d48a387f50d5917d63128ea30bbe087c392826d05de2aac8da85f5159a479c81dc63f03e60c5c81d45f584da2aac2de85f4a36b3efc8da45f58bea47964eb8a708beb17d48dac2a104c607840f98c831261092616582491d4715c48da4249a3ca09141248ea2a3c7102417791e2a3cf248c01a889b11ce24ec49e836b02f547961858e9f23c601dc85d81390fe22b347e883d50ec609d4020804316a9478e13681f90541478659d8a62a3bf0354083500f988624e431e900e988718fc18b8c42a3bb0c648ad51db92b639dc8ecc4331db9475e43c8e76a3ab1c1c2678658a3a711242238e589293252454a8afca3a32eac4458949101a2acc4358a9903020efc0e583bca39f0c2c74f91c2a39b027404f845e9cb7005472d5033a3863f3481951cb801e1ed28e4cbbf1b221efa8e3c0bd068d47166c88ecf8b963b3a8e1c3d1079e04e48db51c196c63c8c76e51bf9bee1ef415382b1046505ee3bc894b121e1ba44a787f9128a3c8c5b187e915fa46c44068ab3173a21c454c82df02f6117a4a9c63d12a546f6102870901e146ee28f864aa3733f4c184843d1de60f3c8dbc26d00ed46d636d84ff0a6b173c29a4087929e1fe44a28b6307ea021c3cf4f2396c62eac3698f231c2146ce01e803b0cb946c631289451756469c4a5890f0dd201645b18b410f7203c432c803b0a8a46aa8d7c5d10f9a0222127c2d5049d46b628e879a879b0fe41e649ef851e27ba76ec7e91db946ae2f68a99156646a62e58ee70f3d469e25c86d30c95224e3f68893186e1eec3df87031e52364421a83faa34b17443e68e60a347150478651a1a33a1dac8b0519f928a252c5d58b63121e073c632890310622ce43748b7f050e146c0ad8daaa33b2eac5b180a6a337101c3db51998316057c0dd519783da073a8b0c91516c6240c8b08ae0a32b03ac599519394fe310454251918fb20dfc2b8874f0ade3f4c7ff847ca31f08047f3518d9ffe0d728c3d18714a5462e1ba83771419462652786fd14a1461e6388a60a30b024c2f884a0a307172c2e48c36a30303b46984ff587c23fd28bfc0f3008118be3178658a2fb25145b18ba107ce27cc8bdc6b5214145e6045893d011a0dfc88b4137826e16d228ac32d119e1452850c88d21420eea8bbc3e705fa0eea8bac36f06f2283a28ac4e109c614542b451738bda1f12689c42d1a2545c67e885b70ed61a941ea516f88060a4c1e7516d885a42e2803c311200d45ae252808ca2d3132c538456d8ada1d5a8b3c40f15793f062248fc084c70c64131516586220f52657ccaf04ea077c28286ad058e1c828b1c5750b6a16cc09c84fb00ed45862de84e70b65456e0a08acd1c7e42ea7ecc3951fb1396600a8e58a0d31bc46ee46438e22190a691d0691a4542ee2e790baa24b141438786aaa02b10f480a42e1902221b4170511b8e121962864c6fd199d430e0a08aa2a1470e5c4b3508d8aea006409f85baa1070da4720507d94c60fc45225075870e120a838cf7916e1412e8928a54a07f1dac2d38e3ea06b18442404f758ade431277ed0a306160a3c77e4dcd8c4a2c5a6a9c7cb17f914be8258b46859714bc1654497862238fa165c0330aea125c16585b2884b0e443c342cb859600cc4c184970aea02442124d0b99ce41c2054c771015126ae2ae871e930717bc2f880188e9b354c52f46198c322fb4520461997da372c51744a794d628bc5208023143510964d585b8859700cc86482cb084912563a68618859700cc24b8575003a0b2c24a85b91d0a41f224cc1e120ad125601984970aea16e416584991eea3a1484184951306129c2ef903520d637343bb894517562d8c3ce8bed19e5260e00e8d0b02be260c34285ef00320b9c81f4495a10600cc1658575092e3a1424c8f750b7200744c18d0b02be41d424a911b0bde006438a8e818ee63a0283ac7d90bde12041758018a07f0e1c23d42cb806612642ba82cb218219f2165cd69059540f683a8a6a859700cc24c857521820b2a77ece9f079d37366e68a86859719f4019849709323dd416590c30bbe129c77e83d922b64584634903e9dfb420c77e830b079e095c67384a7207a2a3c5438a8118ca1afc37e88fd12261a5281ec5df094e458481e87769dfb129c2ef87d91dfa458484687bb1e3a1bf454183f114b9423684687baa2c329ac79d9074a11b31a48465075984629f2165c2cb218600ca2a7c54f0aba1d5a165c033092e15d474285df0bde006401984970aea16e409c90830d060ba483a82e9041e0b2a83ac265058641d403b4f758aea3a147ba90ed0031457e73791368d531da42d786a89a3b0c5c68e5147862e451a8aeca2d0dfa28ba8adca8718d22a3a8acc13f07ad455e18c876ca2ab18dc86051538ab21574339506f862e18ec8378217002d454613481dea29715dc3b587632295433649c892311f2)))) (q (q (ReplayFast.packedGroup 6 0x2d8c79188bb121e30b46bb91b30f7e1b542cc91c5146d190e4c489c113e2292c51d8777128a2d8c7918e67079a4722150c9f9132229a45418a3f0eee25144a58b4116c622ec6d683cd0f761efc15a8eff186e248438581f38a8e14fc7c440598d0e1c9431280591342282453882a1148e12dc64181ef23ca147c36b8c1b1239016631281370eee25144a589431176243c3748bbf0f761efc0f991b30de210b45d580591682189425b8c83185a35dc14486b52382166451c82f31f7e1f648328bef090215bc1398f5a8b3320f4171c3250b0107ce51d842d13e227044c48b631b5a470452c8fbf0622470a09ec0c50d0604f40f987bf085a092486a41f3827a031434181f30f7e10b48848249826e09220f9c2e3027a0314341813703e601dc0a38bbf0f761efc384842d0492189425b8c830eee00a44a2894b17563c8c45d890f185a35dc8d986d51b2216620f9c27b177e1eec3df8709085a07cc2cc87fb137a27b44c28777128a2d8c79191c48b3326044dc89e914921ddc8e0894483e70bbc0f942e3827a03143418a4b026e1fec3df8a59085a092617983930fb23f4c23e41f38726104c3ec847c827b03143df842d239e04de36d82cb1d4503160628a6f026e04f20d6c71d152a36b209eca81150e1bf454786bf1d6504de0628a8f1502189453784b703e604dc522813d1b5a1b54853413d94aa0bf43128e6d14aa0bf41f384b70c4a1e7c2e4813d1db6193a09eca05079a267461b8863106a0bf41f384b70d0e18944ea859517d2079c468883f111a43ec0c08def025904de2ef81ad018a1a0c0f985df027a2adc16590bb026d04f606281f3151e09ec18d8a550d0629bc25b8a810c4a28144ce85df043e04f44ad890111aa316c576857d107e172c181884a827b07e4177807114aa04f43f882e314c6166449c8ddd048f1bc463841f3818a2a3c2ef824903e606b63a287470dba06b460041f383e6190c1658ea3217601dc7e88acd02721d9c49c914704ea091c0c791050d5907ce3218a450d0629bc25b82ef03e6100c531873f1ef2306239fc6430b7a2b3456989391bba091c39f8741027e18740c78e3e84931a0c2ef88fb04921d143a3915b18010926124868291f71b748f141f384da098c0f98938826f3a8c03b88fb026e24e25f4c4b70c4a0f340f38c37097a20f41808aad098a203c2a084f28493177c124413d8b7a32145b8813d14c527fe52083e714a1248e3788b168beb07e44fd42a197d23e2a062c0c519ce1ddc4a2894b0bea2eac48789a114122a0c5448a711f16310459c8b7f096e312c36182a08beb25145d585f50d7e355c61689f1233e29a22fac9451756469c4a5890f16c62d044fe89cd132a29f453586e9190630b414491e885430ac48798daa84cf1ffc46680491ea503160628c010dba1d1c3a285df035b42ec49140c5818a0b2c0d68777128a2eac7c58a711506189464182891412268434387251d46479403b851f028e247a0d6c7770bea03144ff8ab70596177c75190bb00ee04dc0a389431296243c4a285df1a960a8431f8247035a04cc24a85b50ec61dac2c9826705fa20f48be862519ea4422133cb6316822eac51f8a3b13ca25f44da82669a97252c487894516c628dc4c089b913d2293c4798dad1e461ba41238c37236205d45ce881093ff03144ff8682848f18fc8928247002d306e879880c93cf07844f34ab7803e18f47ce49ff8596177c75190bb00ee27fc09bc577026d27fe2ef90bb0fe20b2c7518077054223ee47d873f0e82248e30b861d036a164a47dc63f224a0c340fa90dd035a12542c980e313fd0a864a5890f128a2d8c5a08bab11f600d449888e71136099e25b86251e461ba42f584751c220a248d542478e2243720bdc7d9103504f61c987d910363bec1a491c701c903162fa85df0d06306c0628a8314ae18943bb8943027a0cfc523413d94ae1fc41718a650b3231c4834893a818b306c2fa86830eee05ec17780710bbe250c49185770b6a43f4712813d018a433c55b82670d5a1d846558423054208fc123835e9247177c3f882ef0e4a352c3ec89230c7e377489287410e2218740d980169247248c47988fb05fa189441e4d4b843e108c0f991e711f507ce0f9826b054105ee2ef82e302f61dda171c1f905de01c403a83930fb23f4c8f58efb05c60d246a580e482f7252c48781f90bbe1fc417787250b3205ec31f826b061a377487486f104021ef407891088b3307e42bb85b5017a42d20bdc21f007e24f447d803511ce226c021859902f5306e2fa86830b7a45c48f28c1b21d946d602484e4a1db16f417785df22521e7c3ec83d9236a18f428390a5224a43b424081b3003146d62de912905de47b40d98611238e41948da870f0e22005a8f6c2ef0b7a44a43ec879f07b20e1c24251c78366184455b90649df70e7c77d51b591e632cc491517198361a0c2fa827b23ca07e41778c8522e20a8431e8267224a471c00c517183f20bbc13d85df190a0a84135826722e215dc8da85bb0a0a00548e3d1eb23da471c3bb51ed949e2dc452e51eb8fb206cc40d51c7a38e252c487862523661ba44a28bab00b222ec5a0879b0da612dc6bb91e9a35646c45ce51c794962dc452c51b5861e471a8b8c8f30116023c01f804316e2092c1c98c608beb177c2fa86b50dba300409c8777128a2eac5b18f8b0d6a) (q (ReplayFast.packedGroup 6 0x28648268a3f13f227244c88a2d149e2974884913306ce475a1a8cce9107e45ea124c24900b218945388a5706a219ec3e98bb7148e434417e8cbe849301641a8867b0c4a09246858b0d130227a451289b91496292451b8e65096e25241b383f1168e38ac6d485c923b52c36312867b161a28a452c90491476361e43a8962961b12dc85786250fa61a1c33d8e2b1b02413c5868a23144e0bf48414d818b22361a685c35100b21f4c33d8bb698272d046d74bb78ee22edc1c28c130b2215dc2ba8d0b16cd09263128059026e1a1c33d80510b2a36044c089e9144a26e452584cb1c5640ec51b8249116e237c65e858d142203ac1c581b90b22047a81dc3971fa63a1a6c0c62500b204dc343867b1b0242b45149049147623f44aa887505fa0f9c0f68cb320760cd2856d04d2147189433d84b71c56413c5868a2320a30bf44e28c3e961b12dc3128cbd116e22d45d58b411afa2bbc5c58b0d18b6192c2be89b513ca37348de8c230b961e643dc91d0a09f283c50682fd03da32fa826c38b0cf601440dc8591023e048424a80f30ba6039a743c4b700060bec41e88fd11a22bb44f38580800712dc1a18341019207840014d81872e1dc46099057226a15dc2ba8d0b9a1e33960e88042994f38ac21883e10c4a242c4888bab16c621cc62d87e90f7a308c38491d098cb0c247ff905c98270e144e9830922621db4162863d21dd0d4602c87d306a2304c5278a7d14d22a0c52e84b707c231a2609c05906a219ec2ca8b4599ce2d1454489a1141229c4265908f096e339432c86c10d86242c54acb41152a15f25a2cc130ee2339c25b8c65132a27344fe8a2f14be33cc86989490f7a38ac65386d31a160e145db859116ce3a1c0f08b45116d342e8288f1d06ce476a653cd0b1c85319625b8c6511fa2bbc8274c1394b2292c8e48c70893312dc826435180b219ec24c8ce71826293c53e8a69150612dc35f8771071633a461282fb05fa03241ae835b147e0d448514c1399ce1dc41c58c1314ae2a24538908f169e132c485852f1afa03ac5be8a4698270e2c3b88ce7182628a45358a4b194e0bec17e835d06b628ec89a86a3014a104c6c04ca78d7e0e2c3b8883d126e23f448581cf194e31040f08a3b040244d44ba4c138716132c3b88ce7096e14bc0758b7d06ba413417d8eda8a5f33342c6820111be0d6c17d88aa8933016429787f509312a568e285808a5f339c3b88443088a3ffc7cd8d8f002e005400c8e63126224d417e84b70d7e33a224cd1c700b20e2c6738499149e29f45348a830d7e12dc6748c2505f60bf406490ad147d12668e38ce70a5e295c5448a71211e2d3c4858d7d1756291c24c8aec8a5f471c21687bd00b215bc0498ce70cf6472425b852f0b7a18740db846d00ee419454a86b5209a33a46128ac912ba3c74191879c8a5f12dc6098b47093214ba8e4c6fd14d5471e04980730b9e13dc88c51c582b223da7d0c5b31f4216ea7cbc0d91f2d47065298a250fe629228ddc5570a151406049801d0a02050c2dd51b5853646c60b18076a35f146c8dd51ab8c4a28fa8cfc55b0aae1294047517da17616d27c8d0bb1f2216ca8b8c50512a145462828972a24b063c0cc811ea2471e6c3cf8e2d0d920f845304ea7802a005c7535105872607d41a450ed872642b2816c4ff20594396529848914c1437603985332231433e6178a4682bf16d430e818b02be433a861c163084d42d629285baa143398c1f38f9aa11727e4834c2a113e1412619f8a3aa07715ec327501b836e1872807d0af0f393f2e356876907ad3e763b2834292a715d44a94f9781a20f127c5caa50bae2aec3d84f7984da098a7adc6f718e229527aac29b052e092a590c7bf173a2c8276ecaa50f693a8e52e836b147d3a5e21883db05fa428273ec7b52116038c5524def9f2e36ca6eec3250c9d36f622190e491ef019447b85cc9b4715d42bb8fca8cfb09d40ef405980b219f26a5c63f03bd341e1b58a0e990b406c5564c3b8f9a31d260dc31722a12fa618b83d48e8f1d1c81d8b7295a70b041e84ab785d61c447aa4a9586fe0c2403a91190aae419414e8e7c937b006c0724835872607e412546439932455a02cc059106a190c5438a81137a295437e8c7123c1190e321883500b217446738777128a2eac61d8c2c8c8720d44de805919ce292c8d28643147526f66b4805892df12dc6bb493990ca22b40e28698923b1ffc8da4893864a2dd241ad1af00b103161ed836b08b1016606280592092031402c912319ce24744fc89c9132229a453e86bf0eee31f44a2894317562d8c62d8835120620c40ad8893064220f248ec91d0996368c3bb492182aa209248eccbb14d520d636a8c7d0e8b0a1c3ce473f862625ba36bcdbd146d16660c18d068543028404d84cb09c504f67df91c280b31a1c06286830b2a01644ce89d5140a2a045378a8f177e04f4522824911be3a5a124c4b70c4a2eac5b18aed234e36b41e681e7186e202425e84f311560c043f284c5103104f609e8a550f7e1fec216824914c504f65478a6f027a237c611413d94de18945df84b717562d8c57691a70c960a2435a8a0513aa26743dd87bf0de21c242168edd201e430c53140598d0e03143418725027a0a8402c8687054218942cc8a57148e190e17e8d948b33190c3128bbf096e320c3bb8029128a252c4a18bab1682) (ReplayFast.packedGroup 6 0x3ea24e3c071138d019e13a80669c770c2c71d40058636001255bc0191d4d181e3038ab6a0bf023c8bc4efd80ea3bf2827c19d213d41362ba910ca04718b4811500ba016046a7bdc7d91ef5282e17e8a0a906b0bb441a50498caa416281dc773220d09de09c8276a04f1b94854502185fa437a7f7d0a50fe131e631d8c789f270e1c81040ff86de03fa779c3091de5311631f8c449f23143c8d14f8786fe42127aac0951f253c362878f0c878f0f1c87f418b83164402702c29f1c093d2604e809f08c108c61188f491eaa33143e485d106fa31d43d68cfd154a058c0b487478e8e16da7aac2310f923d527c0cce711553d8629386ea9eab08c44e2c5d106fa31d43d6829f06c233f44e284209e9308c43e38f490ba202227a4c231167603843e385d118ea1eb467e8b7302d2058c30e856f09413bb619f88749d7312dc5254d418b2235026f0c7d31b79366e3b885911dd935262c88d489a830e943ca4ca78862329a118c2311506295c0638595152a2a0c3e98a71135a0bf46de8a46935b18944d64231818e08c4672c7d7076133063eb85911b3508c611890610462330453f8a5d14d21b241f084b7184212242e585c912b625544808b151bd2192c3ae8c1f22123b543fd83bb0bda09f466d4cc18462031c3b88de11a8233043c9860b0b2233926f0c231018e33046dec771070a1e3a653c3e105fa3ae2118cdbd071636f41c2838f072208c451b8b45944a28447998a4a846336f41c8838f070a08c4238ca3f145a28647998a68846336f41c78385215e0e441b287d30eea031c2ca8231168a25f44da89e51472283c51d8a230d0e132c2188e2b197a329c6f088b7116a46f42e585c923a211c2799c36d004538ce06b83e705fa20f4468895510ea30fc4f9864906691856179825304aa07447d781fd090a0a7430a4dbd818e3e024d6ce331b7908c617e90af046226b45098eb714b126b631282fd135a035c198887b10ea243c6de9048935b0bf44d689dd142a10c473b890d1b7935061c2838f1a813ae61b480d71d7239da672cbe719c937863128b7118e21fec4ad87070e1217b446a883f102a15f418183051e65343e0728343068a41cc8da4ce5861216d43b680e520320d0c89881f921852f9e18485770aea343c6728be69b7b189440e8ac9096e3734813864b0de23d82072c0bd02c203926a4c3a50f2532c631284b7110914ae299852b0eb531ae45d84e498d3352453f4c3b8d6e29024e2c16302d212842db854b0c391d1e30e85050ae50d8663a85d11bc22d6456a852d22064462063c059018e1d1c1c78360910b27142be4747818e016434087c7187617443a387ac8fc712dc5a3437d8f92174463a87ad001e149c296910321b90d863e485d11b02368c1b040e18f8e407455e8e60818f031c070837d147d158e3d98a6886fb031c5418a4f049229fc4fc89c913221b244f9895b1202235453484b71bd2192c0f78c211dfe16042e580d10e59038602c80c7149e092453f8a8301c229f482c86b913f227244c88ce718d60e6c53491a1096e24ac6348c110d761cbc0ad83e90ac636443de40e1863609240638a83149e29fc4fc89c9132201643ba86c918d6087c0708a6914ba442425b8c2118e21fec24485cb0b92307c37d85ed12b6258466d88151532240446a87f91f06221432585811f0e0df2297c47f090a110c17b43539c662c5a0afcd850a5d031e1248595018e057a135c4b714d9057e3f18a94818f32c4124815f018e09ac85d4351921229b48208f48818f32c40af8d0b097e031a0afc7f100b20d44124859506a6057c54a8cc19212417c4cc8a0114da290c31284b705fa33a466090270daa14642e58e8b0cfd057e1c787710fae36046d18d0b0b6a43f42b9815f012236f2658c24906a23502063c0c7196135264928a6c996316f4124906b19ce0d442ca8a9520be32c417e8e6a9a83442c48490988a031bdc54640c780b231ac2de8351049216543b880c72176174c135850106a61db43118cc1152b26845048a951519330682f912912b6240466082fd107d0d4e1898315226d09ae3b3876b0aee15d489b820b04d643a2063c05918d60e3c3b885bd06a2092485d85d30fae0bb43c88d810c1218340278da301d2408424184850a0210b4222829f1eaa135c7558d4904020d4c1ab8d41226e1db406386f10c46048c32d890b17562d044458ed720be22246604ed7a19e28826d7c5330ddd14064a985010975338e00b90889627152c290857286a30d441248a8d141226842ca8a958dee29c44e1c4b71b9a338c48586cd0d962a521a8c35104921f8e4848a6d096e3b5a1a8c909049236bc82f805918d60e6c3128a6d14c2410425b8e8707c210c47c88b130b2240ec4e1835106061ef437887e30d6a3fba81dc309073603cc06f8af7047e0d127f7d0730d5a45441488fee96270c243b8839b009e368c4e9876d0c7a40ec858909f019216f42bf8b13224540ee1cd8da30896083c57b8f55212245f27c8c77116fa03ac2974daf8492016463580e18fae0e6c3b883091b02368c4e9876d0c7a44dc685905721da07e407080769a1701cc03a84ff0b9e3e4488c4c6b84921a023f1c625133227445008a61230e1fec24487090e0e17b44ad8a99120220fc3f1864a961b0784628424984922a0c6858a4f147e0f9c17e805914d212dc33d8a2d18d6))) (q (ReplayFast.packedGroup 6 0x41ac6738a9520b2183c2de85cf1f7e39ac17d90b9085a3f7c1e7868113de3304645835108e1183e3b881dd0fae183c34083b08c1f077430783a11b462f4c62f85b48c1f1f5c66085911d8a1a0208dc3a30372164408d45f98d9e15942fc406783ba3884307874d0ec21d8c3b285b5027e019a307c5cf21763efc7bc8caf088210fc7558cc30ece18fc3074cc3885a2bcc8a84cafa1763de468e903f0c1d1d3671081dd0fae2b343f8874d226d31a650c890914391d3621e838b07621cfc34041dd8ee20772033cacd0b6643f47e8860f002e019c691829b195d1c6e85d8fd08c1f44dc31e85070fe2173c25f897312a6467c25d41dd8b2a388454a90cf1d1e1c6c83581dd0aea15dc89b916d0aee1d342d885a70c1d1d3618883d704de075c4fc8f6d1c65183e2ba84d70aee1d9c82c83110b6e04e486f90c50ac215ac03b8269079e0f6414d90791836256c4ae8201121a3124397919283bb3a3c8b68a071d1e190c710871b0622165454a90cf0c1e44dc0ee81db07ae0d8c86e8e328c1f4164835849f094616ec2d985bd18d21e6c4ad895d121a31243a6860f0fe60d44516460f871e330c1ae90c518be183c6c04e8f8622388434d8e8f0ece15dc89b827521d210b4842850521db2bcc35950e1a1c22972874c577226e1d9c8a38d1d027216c489d908301520e141058be70d02366a747c3110d363a3c89b814123ba16ec2829084a1bf1dac82e90f721bb0e4462f50d79ee6116a854d0d7085a3f0485450d7a28e010487b50cf9c4226a254aca951505430e655813f23ba451c0454cab8122024c65549a9827e0244188844913f20f5c71f91dd07a203d485d91630f0e022c4d481d7230a02a4039842a9c431f242e88c751c422e5c2088fbb0a5a2b5430e8617227e16440dd4c9992ce1db464c8feaa16301cc03886eea15b26544e689fd156942a601089770f79346e1d087d51a351eae3e587ab172d4296225911685d30ba41078252a147385c5414ad395a60f5284fc6bf14813a3e18b8e8ea1231f1c772508d95ee2eec5be4e7f8b7639fc2da4dff8622111c6ff50898d6e1fca61dcc3b1485421622384491d5507fe14d81fea1070a7c21550618a6212fa7c5cf8b1c414126020804306bd40c63b1878ea03b18940014f5b8faa0ec23e1d0590f8525a63b88e950d3625a27abd081140d3be671f82789c671dc4718c31106b518be266862e99131dc41888c88999b00f401c803b199938863d691670f5d36d651f8f57148d32ae283908c97fb38c426849f98ee20c441ae8db506c51a6e31e869a93933e5c19749a98a0e09d40454463872e1f5c3b88ed906123ffc1ad860108c6445a2b1c231147e27944be80e10bde17c42ef85950ac6290c7108909138628ea2b1d1ab147e1f5c59d898b148e28ec66886fd21460ec2070c563146e29241188a4f0bbe26a407085d10f921eb452986b50dee3acc52549a9949e27a44c089b914ae292c6118ac111be17245df8b6315fa207e8ec87be8ac7158c11885df224208c42ef87d31dca2edc88a45638ac608c230ad08f19a1181e86b8a4e8ac7177c36b4523903e036a0afc2010151031e063815f0a46189452745238bde17c42ef85231eb618946378a8307ce158c53f81c91a2e256c59b858b01d632aa2b1cc6f0fae0bac1c5844319ce181c24145238bbe189486b415f818e17bc2f885df02be293c17e883d11fa435c2918a83198a2cec53e856314fd148e52782fd108e2d4418d8523131628647508a688a47293c1f382fd107a25544fc8991139229fc4f987bb0f3e0f3478f87bf0a3e1be46c8415f818e17bc2f885df0a463e6c30a8f9b1496132c64b82fb0ee20e2c221815e8c2b165430a85d10f921eb45258c2311c6243c4d48a530dee2c5a4d4c6b50db24624759461594920a8c4f489811372295c52584cb1846325c71588df05fe0c045a08eff0f7e32ec21a832d153223243f084f309522062291c0c70bde17c42ef82fd0c2a1f242918cc516761c6c5fe8847103a4074439890f1232308c53589311c162b9c3e28bcd1452095c21682011351148e71987c90ba21eb417e86d9108e21cc6118a592392148a30ac2fd018e177c77c85f10bde177c30a85df1c670bf464b8bc12081185618d90310c2a262e3eb8cc103720e8c2c8867b00a2048408f80f31c26039c17584431315185617e8c971c66132c50a401387421854009503185fa211c4398c230ff629627adccc519cd3be68b48c969263005400c801712612ff653684b718462b0446f8bab1df120b61ed82fd105a258c50649ad852e1d5a063cf5b0462295406389ad0fa20d861b08bfc935b0bf454090770fb226b27add031046229545318a81018e41247ad8a8aa0930bf43e689ad935a29ba818d0310462189454050318462298c1188a8f046229541ed82fd107a25543ce8b710a3e1fa454089d5140a267436a8ab318e21fec38485ed1c562a62725c6cd03de2baa3c5cecd1c9506463c581909e371dc48984d219c263c6a49fc93f03f91eae3d58d20938f10544e34067862e019a80ec725209131e63b98c789de7102c7794fb98f9a40743f38e609baf009c6eb46158fb21852555c1411555356604f8d589f5301c48ad41918716064278dcbd5206124fe49f8f1a98cb0dfc63242e1813e0b82755c0191d552a9e13a8fb88f571eac5534ea780ea) (q (ReplayFast.packedGroup 6 0x207c0c880330dce10f40ef42698f02290a0efc3cb03be3efc13443cba07e42ea0c8c81f0ab60c5c00f806701d2135c71080330dce169c0c881df1d3e1d341c285b706820d0c0fb867083bf13dc5bc419180ce03a42ad881f0b4e183c18b84d71c4208643a685b70272064421683cb03be078411887bd1c3e41ac6f28a9f12b624040ea419184320c5c00d8e33084a15340c84269862e0f3c1e88269027216c45bc80768b4f0c5c85d85a704d20f5414d86428c1f156c033860f01d1207e5df855a8f0328745188f3314d91bb621e91dc8ca341ac118879b12b62404320c61903aa12dc0f68a288ab73d5c074452992021944192883e89af2edc282871722e2420485d85b281d3019c074867509ae007c26a8c7689af019c3b780e90cea2a74582418f84da1b7435640e9831e007c03384d501d2135c83780910e3e31e226bc18f003e019c26a80e9062e006c0e88e2713f214a20eac1cf0c81063e07480670ede2b6c26b411b94da1bd453540e980ce1dbc074801b003e135408d80170e3243c208dc06701d21bb455390c30ab503a6033876f01d215d42bb89a30de230d42ba914a81d3019c60d86791c421dbc132871b103e15cc03880e90f02039c0c781d50e323ff408d8cc28f032b347bc80151c0a00420eac18f0de21c647318d8f18c2006472d8ab71ed200820c7c9a30a0e25ca074c71b00e2019c40f8091195607540458aab031e0c6407487810b22187a60dce2100ce1dbc54e826518362a548ee89a90a0e006438c89729837019c3b78a9d1956455c0454adf82822b7c5664bdd80e6353a5dbc505176d2efe18b904500cd2ede38b8ae895bf42d462b4aa7827e0c5c216827507aa2bcc5534adb8aea15dc84e4a9d8aea15dc4d44a95897e2eec56f866a93f30b2438f49cf8aee455a4d4c043008a19ba4c5c4d31539207e1858ae28e9b155c2a98c788ddb0c5c82246438432306a320cde914d5183e3b78219093110963b7821918f225041ad85570849156e6218719002d085e335821703ae45647d845318ede389c87881d722b114a63b7821918f225041ad871f07223dba26bd0c100cd12fe3378d5d0cd112ee2ab85530cd11266335855b0cdd04f6132813c88e30b942384479a39229a2238ce130c1d0f263e9867b1a810b961c78dfe84cb01d42e78fd084c731a45104231a2722a320eac5f12185038685d850b0461031e18c8bdc80cf1dd406380670fa603840ea830b08020e5c1a1843d08022a8c23f81b901c90756070843d03a908562b785ef0eb20bc423690bb0c39075603380e103aa0254048898b042908c613783c9227a16e210ac771071607745e991dd01f107663e982f1217618742d984792061075603380e10fa6004c3b88311071636045e9835b18be36c209bc5ef0be2330a009c7d30cf6004c6a0804e81c3019c3e9874d03aa076403387d301c20b0c16482c70461038610a8a03042a076404a84bb00ce1f4c07085fd1b3204dc2ef874d00ce1f4c3b88d810f220d942538cbb08e1076e3b2876104e63012070c21503b2025425d80671ad21f4c1318137012202546b487d30ee20c446c080e10c86273c1b182bf05720f3c1eb81db0ead04de139813704ca12fc7e5814109ad098e3ac8751056e0b941328e4d0dda420c2938531079e098c3b4876b062e45aa132c6db180212fc09c902509ad08c63b883111b020d8c62f83d6842b076422381d9012a12ec03391dd046214a426b80671ad247740ec8091012a1d343e987710622360468f80f9209a0d8c5038201057e085432084a3079e16cc1ec85bd04ca1e7c4ad89010931099653491c914d6410c8b0890a846302443e982312176099417287571c0a32a226bcc4312a602320edc139210507663a680670fa607640eac30b0ee236045db838517ce2d9c50381d5193107660ed86f1186a07620edc0671ad21d3440f89f91ad21f4c1888d811352330c2b784d70eae0bd414b8071051a076a26bc56f1ad226a43e98d8106222efc7268adb2106076e0dd83d51dc616a42d38f75140e127c26b41d980ce35a43a6881f13f21f4c8ee81d90e822a5411890bb207e1dc41888d81140e03e41b181db043907660338d690e9a207c0ec42318462164430b4adb9a5e2b6c00f801709ae3dd25dfcfa9180107666b491dd0fa61dc41888d811352322c66180f90ade0d8c1188757043a38140ec481f8bbe17bc2f88983002a363c72d8c61002e24c46378949113600d44738ac118462efc2e488df16c6207a4fcc0670fa636f40338d690e9a32bc3e989a913f210b4661856f15e63fe268fca71148e28d47998a209987246c72d89311e66398a4fcc9a906221dc43e991dd01f20d8c4fc821d17aa04e40ec856f210610ac14b875a995f019c3e98d8099170bd41468297079d2a5604990c30e451d3603386a98fa63b922b1d0bb22c5118e3b18e470b6908c630e9199037616d40b48d2881c3347c82640678eea019c063c0c7046203842f785f108c6158a2d2ca4f14a6242452b45638ac628da0eec7d71db210f41c58601090638cc15c911680cf019c2f781dd0b4a174485d8311210a38fa0eec0670bbe0774887460f86221dc41c78c8917760d720eec3110ee2019c2f7869b06a242140ee86a90c7e457a1a8c7c91f15077603385f10bde0c445038e950d3616b485440678b2a38840ee87d700ce) (ReplayFast.packedGroup 6 0x1dc4824831121493e9e038826d1f4535163e78d4497d735a44794939802a005c00c88e7006a10d421987730ee231bc72c862d17d625144a587bb122a312448785eb05b2196c317893915312da63b287630ec210b4602826d16d201dc27f902d205d2da6216807302722da42314f9b81aa15fa7c5c309072e02a459982191e21375e6eb87ba82bf10b40af41bb8c2e187c0b581ba97c71dc45f14f798efa2b440e74f6f96c62d047a1879b0afa0a2c0ab851d186e1fb44118f6f01b60c8c77488aa9edf02c46f14f6d801202bc7ea859d1ed315042784f578bc62f02721cdf11c85273e1ef89ce8ca318ec32887a5011e3ec2788c967017603a24d4c7670aea15dc4d4820d1b2d378633a8de09df3295c4188a509dc729ec35f8a749d5f3d042c08eab896e29c2747ca7514ce189c4514e83973e04320d5c0f50356038c08b4db99c7e36e41e84e7fa1c601da04cc6cb01311b863d886e10fcd39be0f686c91be11ff626284c91535088657587310ffa0a04110884a9cd71f24207c7af0f5a103c3f34e4d8ede19e43c74e498192259a710c6371b6319e41614da3896e2eac5a08de9161b2c342c04d998976142a459c32d1166162c2c48829001213426aec25304a20bb40fe4d4f8ed21dac2524d4181be2392694c62518f9348e4848a7699c708f43374cb79fa6405c03b40cb86e20c040658332955302c40ab8aa8995f0bd415b82bb079d32ae3e487af0f5a32662ec800e991329344f98a3c98ef29545058a4498af12247fa895b145e28a460dc9010f6526fe36e89bf0ea5302614c829f090126ae00c8ce282ef384c5ea89aa829305dc0a48e82926b006400a801712692f86513837914252efe3678f10976f069c22f4b79a15e28da5aac67919012c1685b912c95bf126c26a4143802a39fc72480150286142a2c6c8730b1927265a08baf139215f23c5cecd23061e2a35ec6271b290a3e31d896684f30a3c13c42d985b21af43984adb9d522d84398872f1e0a0b4a376c30901ea1bb201cc03d00721632562c03d00722172555c0150032005c7cd8e63131624d2553c63b041a126254ec4b716e92a5625b8a6e940f1ecc52c49f98f66292a1eed1cd05a62acc1ee8458939f0f7455949c58c4e325a4d5ce6316aa396a4d1c0391051262e313833e930730b453646718f6219c43d648f991f216ea4b4c9e51d12278249ecbcb150523e62a9849b1cfd050e03984fb0116050a458ca8d14860f9c529482fa396003c7d3481f8c4e2a223d2c6390c7602323aacbe114e11bb61c1835c8dcf014408b46bb8eee2b44708425585de095414e87548ce3342441746518c7218ec0454643951a28d43f98a648c1f40e454646038c72262c00c45fd835e1e922d3ca870d7e2a3a2adc49b139514c6189904488e3084c17c44258cc20d7a1a8c36714190b0e109838f1b12343210bc7c90f19085637a8c2114d5077e3e489c483bb12ec24d84be81d33fac4b340e18e321aca063c045008602344d4866d0c6e1c7a019c067006603a431c863b0c6e031c09f819d0321031e03380c70cea03a431c80330ede17bc3e98d9b08e236f409b84d50e2a086c33640c780ce03a431b863b0c721da43b780c7087a0e2c81d904902820f2a063c06701d2077433086790c6e18e43b480330bbe17bc0ef8141002a2b4c0a080151f3e08542238bdd018e38fc07042158f9217447dd8ad51cdd077e31d8639210e31ea0eec06701d218dc31d8639006617bc26a81dd177627e433641dd83ba3ec4336808d057e031a0eec9ab0586031c04640e981d217c401941918122022c18c83ca81d303a401985ef03b903a601985df00ce1dbc074867504de064418b8c09002e06745f982168323019c07480330be21dbc33a826f152a077c4d480150322031a0efc76f0cea09bc00c8715042a1f4c0ef875884df15642ae866881d300cc033876f01d2273c1a8801f062e41142d6826f012206748a3871f09aa14c21a8c0670ede10944e78a070aea0d4484e442581d200cc033876f140e1dac2ba85ad084a09bc048819d07ae451c0eb871f1d5d09be3b7801704de0f5c16484d789aa32da212ca070aee15d43b580e90066019c3b7907b153a427433c89690be2260c00a8c611cc6314c6c78e5b00421bc455b8f6887973be41eb4215857a0ae433541df8bfa180c3c64191857e0b0c33540e98066019c3b79153140e0864840403380ce1dbc01987670c7218ec31b80e90cea1f4c3c685910322346c45881df15be02340458cc283bf023c389821523b906463e9876f0cea1e3c31b863b0c721da43b3819115be13547f680430cda1bc456241918fa619d404a808f0e2615bc8ee8ff9069a0d3c64440e99c42019c01986370c7618e43b3876f01d21f5c5b5819115be31ec046808b004224ec44d803511ce23e44bb9161125624c48888ead0f7a31b46108c1f0d760a9c0c381d98b962ad20c8c6ed011d03a603380330c6e3884835863b0c721d9c3b780e915be31ec046808b004224ec49e871f12ee3ec48b0867912561fcc72d40e99c42019c01986370c7618e43b3808f0282477456685bb085a16f42ab855301d219e43308f9f0f7a194470f40e98ede19b41a6878f0c161e4a019c0670ede03a401986750fa61c4c2b784bb0eb21d4414c90bb0c3a185c2db859103b24662019c06701d2135c710855b003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177c2f188ed02321dcc8784119804231bc00c80170ece18dc0a140978232318404b806d1269025e04b81771cb6031c00a8019002e046463088e51cc61ef403588f3080e05dc72d80c71cb2005400c801711ca398c6c689451756189c66f8b310d6a3c944d54097802a006400b811918c223940bb80c704ca025c49842658de2099208cc02118de006400b80151c262f5408c86f100dd046608c8265804231bc00a8bd5002e00640228958823300545ea80170032384c0108c6f007e031c0bb893500de1bd44d58931171e23b48d28097896e433201fc431007d01be63887bd007f23cc21683110ee60d8a010c1771cb6031c72c8019002e005447380351c262f5432a806f18c20dd43bf894b1892243c16a842d086210d421988f306220d8c01f899311da04642f5832d119e025c49d8ab700421c8471c87f316d2146449a8b4f0acd025e0378c6105aa10cc21a8019002e00544738035086204642f58a99115a21940638e5902ee396c1ba877f007e264c4a5890f0c5e3b044a2891516c6025c49a862d0d32097c13f899e812f031c72c8019002a005c16a842d1c2601bc630843111e6226c01a81771cb60dd43bf894b121e00fc317843511ce04642f585df132623b487b894504ca473c04b8e6282331eec01fc019002a005c16a806f18c210c42198435018e39640bb8e5b06ea1dfc4a18b8b128a22a447380350e0e1bf437b8a99135622b401f8d7f1e12189445580b5156e2abc7918d8e807f2f5400c8015002e0b542168e1300de318421888f306220d8c3b086fd126a1bc437b89ab031e30140bb8c8b06b243dc063803f205601cc13b91cf2066470c6dc8e4708c616e41d381690d4a3c4c08c42d59f9624c40638e5902ee396c0378c6106ea1dfc3de8709173a006400b8015006a239c3df8b350bda202c4228811129622ec44d889906ea1dfc4a787f9129622ec4a28b411e0637d40d38c3705aa117a44cc0470a2910ee17d836280df10ec00b8019002a01bc036893a8877006400a8017113223cc0638e5902ee396c037893b11ca398c1b7877d1296243c49a86fd20461eec21d8b7e9133031c72c81771cb6005400c801700de24ec4728e6306de03fe3be894505fa35b2037c44d02ee031c72c86550032005c00a877700de25dc184905f18ca0dfc21687610ec61ef43df8b7f0de21bdc2ef8935171e26ac47687d900b2342c4df8fd901d101be03787bd16fe1bc437b893513561efc2ef8e1300322f5400a843d104a43dc3b0818f0e363d7a037c017003200540638e5902ee396c3bb894d174a250c5c58945175e1134473889b1c262f5421688990f761c2482f90151cc6246c8ba80d701fe057403791810b1122664c7843b830e0ea42268019002e00544738035087622642f58082931f031c72c81771cb61ddc4a5890f237925de0638e59128a2d8c73183cd02ee396c1b7888b175e006400b801511ce00d447990a100d6263c59087bc9273006400b8015085a417a04bcd6d0eba0bfc18087e519ee025c40a4825887a3132370c6e1081d05de4d78c61043e006400b801511ce226c01a8e1317aa3f444a2894f16c62ebc3fc89391b1e2aac49a8177085a10c421a843311e60c441ac836306ca0e341c087731236398c6378c1907e22a7c715881110da25dc3928beb00be20925f5c51f186e0a2425a4aaf8bc6053c2c4848f09e125de6378019002e0054010872117821bdc5b48cc882ef005c00c80150f7a05dc01089770dee1dcc63741778032005c00a80351136239c0638e59135e31847e88ba11272363c5f587bf0bbe2abc22581771ebd2fae1b58e7682ef2aac49a821f1cc605dc47d87630e352abe49c8d8f1fa22e844d78c610032005c00a88e7113600d47098bd506b20d941c08e771cc52aae5578d4d16fe26ac5558c6e955f24e46c78fd1129e1fe44a28b63135e318410f8019002e0054473889b006a384c5ea842d086210d421988f306220d641b18365071a0e043b9891b1cc631bc1f88a9f229238ac36286c7102230dc4368825834a209249cc9af18c2384c00c801717aa0054557802117d610b4218835911e60e041888e6306c61dcc63787210dee1eec2f188ed12722da449a4beb802e005400c8aaf004201145ea8af31a9a24d44ac8cbe955f26bc6308019002e005455b8af3155d2ade2188bea955f3f444a787f9018e39644d78c61155631bc5bf89350db23ee4731836b1ebe1f342e880590f6e1d4c1ec8aae9557005c00c8015008a2f5433b8af30cd926be00b8019002a3ec44d788ed1fa225144a18aab1b1e2d8c55b867705e63ea255bce13156e1e747f9803121412aae00c8017002a23943e8806d1a8e2aaa7e8c0c70eee39624d7c017003200544d78b8e9f6324c40638e5918de3ec46bf8f3b9e7612b27d8cc6f018e006400b8015007e2f5402c8fb113560bcc6614fb18dee1ef44d7c42d135d3ea600c8017002a00fc5ea8cc3870e094a370cabb0dc1031e0638fa8997f2cd46374b6d85fa2db2063ced91c2616440638fb10cf2330a063ccbf0032005c00a8fb10ede031a7d8c0170032005465f802118de019c7ab8d7e997f384c00c801717aa005457b87711cc63ea43ea838b20920bec1d88d1b0cea396c4988c6f03da189465f4fa99f520e3c7d88e1319872f5457b8cc29f97132c4984fb187223ea600c8017002a) (q (ReplayFast.packedGroup 6 0xa5c85d88291455039e0dc8ac714462c0444a8015088a03d423f848306b20a5c028811702da10a40738fdb00361dcc10e48298bc617047a1895b12aa235459b8afb1c6a162c13f8828912b28d40dc897913c215bc30e85df0bde28ac2e08bcf11d6256c2ce859b0f3e1e6c5c7827f0a2605fc44a4b0183722b1c5668ad1002a15bc30e85550aba280c23f839f080e1b8c5128fdd05fa1af45174ad188323df22a7c7b708ca153a566c1b9088a0e7c2ec86e30f592b1e175901e956f20f447e88d115572bb4548c3290b01206e0dc87cf072a105c40d8485138e0bc45b987e7131d26be31888ab038e19724d5ca6d14d6447c6a6499f8c6e3cc24c7c417130f1f443db49779b6602f47028caa83bf177c2f181df147925d6186830f011525c607183830685257e072834292a71f5c5af416782ce14ba18cc319011524ee26a8fe3178924e62ac819b002916362c6884684ab084c33b8d0d1fae06646c48ffb1fda18ec33680f31fc6013c12a81fd04a124d61c690108e1f007c31d8d9687df1c3c3888014805b265c199802d066e0c041f78e9892631f246c043b987721e6a0c7c89f12b63e0c3f4818e92371dbc6c544af8fc212bc559490386160f5225ac3f109691f0e1c38bd28f0b111c79e47838126025422546a395223f5a110ce4b0d9a0882122cdb3193202f205dc67900ce16443c1878507360c2412286a3047e1f0c05d42458cf21e1418480670f0619ec1cd879716fa0d7c216823f208e003c2ec8db320b21f142f19059131a27d453b824514cd1f0e33c80670cf60e6c3cb8975015207e421687e71b661f0c2f19059131a27d453b8245938629ca05dc6790cf61e1401f8a6d14d2299c2c885e30176447c64940bb86120e6c20b8f870682091411f847d01762bda479ca6d14e2242453448ed91a215fa292c5251f29239e2bc904491cb0e3c72648a787a245bc0b280769137101c1e748318fe22b3404547a1921241045ef4427861242cc1a1896703ee109a38dc4910f11199e4a2894b16c63c8c487879d0f3e1ba436a8fc28bbb15d458044bf84ea2fa2252c709086e1ef2251c7d92035127637a8a1a86773ff4355801109f20052137c29d03f508f613784be84231dac67c41af951a29dc7a085c10f41010e1c9823d01be010c045830d1f8d010e021823d0192090483086370d6a127424d8211053a0cec6d784a3158e1dbc35981af1d0a436c1398602835f07840d78830894718dc333876c84230e4c62741af89461ddc5ba894516823d046764043847a037c12090610c6e0e4c0d78717094a1774339820d0086140c6a78340835f08f406f80c90482418431b83930d6a06bc25285dd0cd219cc33c820d008608444a9842d1136128c3bb8b750e361704676489b951e3aac5ba45dd8eca0d02252c29d03ea226c377808b0ec6149c25241af847a037c830863707261bc434e8719002a06bc3b18765094a0d040fa808a835f18dc1c981af06821dac6a790bc835f06bc31b83930bba091467145fd8e2e1c6400a423d83720e4c12090b1196e149c1a48fa51f3a18dc2fe8245047a1264046489b8cd208fc33944a39516128c6108a6e8bfb0e4c23d91050bfa0d0a44cc441002920c65478a710eee2b446f445fd885a18dc1858f9921d9136e0718f8684831f440874211842209042fe8014821f0e4c26d8831082e0c241098ff31fee3e1c4fd810f1b120914242489180ee0bb477d48318ed218e431d8d4117ed136e7f98ff71f0e02ee05d84da904b15dc2ba808a8e531bd4545424d94ea1a9c53b408f8cee0bcc126408d8ee63ffc7fb408b8116023c04680148e3725145b1879b1f651b1629086aa8d4b1b6c2b887508cdf3efc22084808c371dcc109867703d1128e2e08a7888c71c54389801487f7164c30d43a79cd245cc54c439f8fa22d6423f42d58a2e234a0f4c63703d1045608a804e85270a3417b427f8f760ad43df42778b8210b40bf847f0b3a0f64453895f1e8509961cf8b94825321943f0812921f505be2f18cd08287178c8644119871e28ba063c72908c102f63d885db1995025e3578ab90eae128c2b78508807f1f2401f406f896e2852022c385068500fe0228033007d011620687af0f6214cc185801b008a332c03b8e3b017a3a9a022c07102de25c201fc40d0f5e1ec4299830b130e0a4c03b8b0502de074c4b840359b2e12743374021883a1eba00cc6b714d500560108c6f002e006400a80451c262f5408c806f0de200d44ac8934806b031c72c80971b1e1ddc00a8bd5002e0064709802118de046401f87bf00de17b40bb8e5b06ea021c4a787f9049e25145d588e7113600d47948c371262189c62d4119818e396404b8d8f0eee25145d581771cb6050c08c9197126904f62e486c50f35046608c8c611c262f5409e8824831f2efc559413d84ca1eec2ef87bd085a04646308019002e00543b18765132604f447641438232031c0108c6f02ee005c00c8015008a2f540a187bd0f7e1bc42ef866d171e23b413b8935031e31ec629418f8ec21d8c38d818f0d0909de0638e59012e363c3bb81430f7e1ef42f680170032005408c83a9128a2d8c5d581771cb6239c01a8f29112220c448181cf02b607ac1fd41439272398a08cc0c702ee396c00c8017002a23cc08c842d00d6417c73141198032005400b802118de01143de87bf0de2) (ReplayFast.packedGroup 6 0x512045c135011504ee09d808a81bb037404540df81be022a0a0c141011502fe05f808a828b0c5404540c38186022a055c0ab0115007600e81448037006c0a240f9803603e2248c4911e8512ce2df84b311b919c651e81c9149919860538a1c875b0eb408f455b8b223b6208ec0c901d60472212c485084a11fa299c7731d2a3a44045420384062d82138cd9101c334144084017802e09c40704319862e0c620b5c43d080e2e5c3d7853308fe11f40b5829900ed109615d8fe481e703d40798424814f24c4053806714ee29b453f855b0ca3237c256455b9682029c0338a77151a170407d8a0113a22664135442780a23c3a135cf6f0afd050e265862d0285048674d8336814f048446a895b11ae2b244688d810caa03ec50089d10fae16443e48a61151a2bec135839d084228c42138033061629dc05385e30b822e3c21a8542884f23544ad8a6115fa1fa446d87f9140227444cc8a53224610c41f087fb0b9217b461b8ab31022210c16781a708b909ae530895b14862a7c1f886b51e8629dc0198a5313b618dc74b412184d6290c1ce85911e6e01446c087c9151a1f5c53684b70afa16042e080c914ee048401981b5084d0eb60758f0884d709ac6c0857d075a1f2454643ad8636170453b85910066156c885432f875a0cba301ce7707e234fa2bbc1e1156115d672b865289f71c3c6ae44d78cf21dbc27d42ef8cf20e3c26b41fd84a6094438782ef03f9156e1d28f3683bb077403385318cf2366a26bcab109ae302a0eec1dd00ce19e43b7804f09f70e3c1098ab118161c3c26bc29503f90c3e3eb8b6a83bb0c3c1cd806708421dbc33c8c811bc217fc305804f13523d3c04585b309f60772187c39b00ce10843b78679190200cc09b8577061e17fc30587d71a1e16d2074c76f070a0c2429880e90eda19847cf44258c06022a09bc5d102e2019c3b78033026e1f242c88791075e0e8c33841378f9204da210c76f167d0df65be8af7209e2afa1b0c38f1e6d07fe109866c826f05c4033876f026e07fc019867116aa15dc3d687b1053e3d8486d8f1a83ff04dc2bb817100ce1dbc0198d530f9634243d88b5915aa16e46698e250eda1dbc1c58425076104de0b880670ede00cc210855b06fa354c3e58b6b1a121ec45e18cd303fe1db42ba808b0eda15d41b081370bde357c26b437d82e200cc1be87c90ce1156e31c863b0115149e0398d0923950df621080330f0e0df42f785f1211910867bb81710a4e1bac14f8f2e83bb07742ad86511b3107762ab871f237602443d281dc82db05b414d833d0841231e1b38aa107e239bc4ad47ab887a1eaa453d0e114c9211e5218b79225e288a416c76b0ece36c23eece1d0b862b0c41543518f8e284c1a88a0e8f8f1f1c1b68369144d1f1e51c837314451a6e34d8a42858318dc1608e8115be03823d0c2fd108d181e7508a0c844b18342144171844a0e2c0b887c70c0e1ebc3a4c7ad0c1317645ac46078dc61d245ac841b97521212112c171044a19d433d8d691f721822112cfb9083605c433d87c7044a28ac51e8f331b02285a112cd6902e219d433d85e30c0e308c471890f1176237c5d584cb096e189478a8bdf09c22bb4112890c8c1328ec5258a2914b22db4534441b82e219d403341df867e361a011ca37144a008c52541718f8e1dc43c7839108361f1c3b8878f06ca1824730909102e21b646e386b5094e189c0ef8a3b14963694776882c83bf3554313890d0fba27944da897d146e283c0ef84b706060c1432588fd17161f1419c84c71d7a1c1454d441b8f8e1dc43c78365212205c45b986090f62106c1ec8e611b8e1b6488f90d31af2189c463890d114e10c43d08a36921b289417e8a22918f231c5068eb71445231e453843118aa28da453ca131e6628e244aca5b08622932418c46317b60052414ca13144e3ccc52c47dd85fa1e867998a108c1305c407bc6d90dca2ec2020c0f7008105c63b88170858f178c53941718f8e1eb43d781710f1a176403b82970c121d6a15cc2c705721d4a23dc6b70fe624b45d080a31c1a291451b847b006628f223dce0d1a9a10cc21a89b513ca1adc3f9892b122a2b9c66b84eb1532219423d81eb03ca097a34dc7b31475158e2a0825f10d6231c04185e91f2111ee31386b720010f5e3ee892c869706e43ec848486771afc517422b8a66381445340e794460dc46b3836501ce1f443ec8a3504561dcc13bca31121228b2115ca231ace0d941b880e70fa228d43ec8a310392289413b8a0d062206e40ed83d908063efc2028cf51fb60d6c0798201067605141a58a2f1a4e256c4868c6d0bbe158c0458219045628b21a5d0bb06220d6c100834b0bde1ddc418894b0432243c3d08a2c86970c4434d905c86770f5c0eb82bf043a0f2c31b833b0d6a12320edc31108f6076c14683ce83b70c4417b82b7079d039e50681b91446039c13b848308fe0b3414b82f706963f841ec8277146207245128311080e40ec1ad8a35145a076c37b8d15145d09de21e81c91449039e50681b901ce09dc214cad10fcd09de50681b901ce09dc23f8485085a0bc485d8b8f145509de50681b9158e10a400a856f01ce381413b842d08ca2bcc832427787b228d450681b9144627844d88483052e42ec51588290bc609dc5c74429941a039c0dc8a2313c226c40ba8445159a11fc2418a3507b2))) (q (ReplayFast.packedGroup 6 0x1ad41b281f7058a2c9459a85a7061208bc3b98cf508c615b4599903b06b603ac00a821922fe134c4e5877712862e2c7848ee3059603ca2b6c6b520d60b14592822f03ee2cd4184877319ea118c7ff8b3f0ada10b45c787bf1dc6177c0dc8b468adb3f4c232856c968f3174178856f21762c2259fc2c50fb241aa117c22f166a169c3bb89451296250c5a0890f1716080c5628afb10d22d1c7738b3e968f2b141018b630f3e172c59f4b4595f621a459fc6bf0daa27f45548a7c966b0b140fb906b0faa3602592c22f06760b141b2906b213e0dbc2d387d5123608bc19d909f06de169c2af8ce71223019c77185c11d61157e35f8a6a845f207c1178a4721a229c47558aed120a2b245a88581063e207227ac443088a0052229c309231908be0fb82c520d60d94592822f06121dcc67a8463103e1ad4488903b16660d6c00a80eb043245fc26985a7103e0b141b2906b0ade21cc27a8f750abe3b8c2ef8f0911be114c455491194e20c243b98cf508c60d947ff856f20ca1194001422f946a2a0c53884cb1d5608bc3aa822304522eb4851422f921624445d58b0b164608bc2704b258ee21f541d742c583ee41ac1628a3514ca0dd41b385a7148e2c863b887d3075d0b1619d836520d61afc52f837506ce169c84f8de114d60b14216806715872e3c77142c594fa339c0548201099619744858bab16820b140f08aec858b0c247a8834483ef2c8419d89d906e6451459089d906760db484f83790b4e0d9483587d512360b140fb8ac2858b11143ea891b0ee20b12590c36520d628d4510836d06e60de45238a650b4e37843b88b21088a0b160fb8b6703f6029407c8af683ef1dc46f0830900ea415c0fb8f1105892c865108a3506e6299483583790b4e1f541b68a4706ca2c842098d64964328d451083790b4e0db4523906b06ca3784561c771015202945b349d98d7e286a439c7d91fa611fc23e81b705e201da229ca710b2a28d483587d905f62a2436186c1103e268450489d911be238c43988a9129a1df41b2836f06f2291c51081b9158e367c541877303ae33d452b801506060c1429b845306ba0d6c10c917f090e360c3f085a31cd22b0a229c30314e21b0c4d08a0913b210b43e286891d5639ec261849283af10041858ef306fe10f45e9835b16020f4c15f81d704f2114a580cb010326006a580c0c103260072506cc37013207bc3294667994a199a4fccd8906b52476031851f0a2e12bc6e5891c93731ddc5b283cc92e31c1c59247dd8cee3e1207ec5e901f909960dc87d904c91e363238ef681d315fc2be8e351d35008e52589710f1a294c01187dd0ede26e46c084b713f222145a38a5105f6078431b82c30eda03a41c282109373292c3c68a5300461f246108a5692e3292c25b87dd0c46189c52882c30f1a008c074857d11aa256c4b88a57048b1f2412240e98f1a28dc5a285911b023b6407442c38cf20b0c6cd831306122c0210bc591042d1e363c68bb90fb91e362c8817114ae008c3ee8a11009e378451b8c2f11b621fc5a280130f1a2922299c6370a6520de33a8f5a81d328dc5298a2514921f2407445ff870a0c243b7821906b62bdc084c19901f103a64638a568047008c2de81090fae03a45e18a5681d304243eb87dd00460e5c3b78b55226a2d7c2e08a4d17ce03a2084c7dd004616f43b7810908420e6c33c8b550b2217fc3e4804f14ae3d3c2e08a4d03ba209431b87f112ea2b8a084ca4b144a29243ee80231bc2294c4c089e9137204243e48a570b9617247168c1f0e5a2b246248ad123822acc37d8c4715311cb64ae8afd1419042625b87dd004637845298a2505b61dbc1d78a11008e0dcc08480eb070a0c2457b8201043208e44b38c1310b104260118b35096e1f743b783af1422011c1b98b051bc2294c4c089e9137204240ac8b2111c62cfc41b885917562b44396864e967f27a44dc8ca100992cd62de85c90b7e295c5268db3026d2c860238b6f117620dc62c8dd10aca0132582c0ed019a04262c08b9f02110ebe2c883ae80471f7451b80230cea19e45298a25168a0e8452488c716090e862c8876f0fae35ea011c02319ca2922011c3a10b2228443ee876f1642295c3e4878f071e28dc1b480229643284451b8369009e292c4c089e913721724590895b1cee2bf48ec8afb11a23a82590ca370fba21e4590878d8aee12d21d0ca370fba1dbc10b8a570b920e846cd87dd0ede085c5248a57146e26044f489b914220da43c9878d071e1f4c5908a5312b639dc60f8f1f23b10e8666087d70f2a0e845a24b21946e21e473284b490ef078443b47dd949e019c5268a4b0bc618945608cd10b821bdc3ee8a56960b24c452b4b01809e0bba579c1b90712120a4fcca4b13f212dc46044dda35e13722a4c54905522042568c6cd03d637a2566c1e113f52b0e34487c4810316742cd8f6d025602042784abf8b9603546484ab58ef625145b185c9235a2d7209ec7e9027a30dc8ec8f290f792aa67919140941b26c46238ab487db1b341f681ef1bbd26c637d84330f7926a61b5877916ca2a824b8ce2d0f3509ae5a0826a8fbb05c452944af9c1e193432581e7095d1e9631c863b21dd1e1e741857e8443018c110478581aa1f7238fc027155103ce41280f2896b0da425a419182760642375c30912e10c561888784828b331409b41358626) (q (ReplayFast.packedGroup 6 0x3820e5c90111aa192c2c080cd1dd10526011910b0392288c4f289b512b625544b08901166e2c543fc8ed503b207f487c884708620b6c62386f908b211744088a990f8e0524639884110ca0ef41df81a700be072a0ecc9e5136a25f476c8591141e28ec61085c915a2131c19c81d883ff19e45e841fd839228e20fbcde10ee20e3c10981fc82bf0c248ce890b1882057c5bf41a98b8209aa02cc0590abd05d63cc857c80b31e5c01d81750b4e01648a281f719ce2e243698777099633344a2894b1286365471588bb121e2e2c15089af22362ce462388131a562a6405a88ad0fc213cc255880e832310d486b41758322427c1c2877103ee132c02c91450076339c36989db0f2e1f4c1d78ee513b20cec079804700ce2d9c77181e10f0a05d42f085e5058a081456b41758b8205d20c8c1910d52276a0c8c03b0676339c3cb891080b3157c3cb80590b4e00ec0338ee30b82034c0bacac103ed034e3cb80590b4e00ec03385e31dc501ae2cc87be80b301642af803b0f2e03cc3bc894b121e339c0fb88bb16de0cec0ba89d913b61f643ba86b50d0601ac1668d6101a6248c3a840d38ac219246e8406b82ea27643bc894b121e00ec67381f723aa25345d289db0fb21b4c35a875b0ea61c8c2b886f105460b243dd87bd030e0b14069909f06fe21ca02cc191036606dc035842d13b60bcc3cb81750fb21dd40fb803b19ce2e2435a804f0eee252c48791b30f7a1efc5bf86f113fa3bac83280590ae215bc7718077002a2eec2f4843f106a27fc333406b93b60bcc3cb817513b21f643ba81f70076339c36986b503520d941b8847d213e0f647e984010ae201ac832875b0de20164771855f0eee25144a58b63121e1e7c4b884a50f7a171c21c82c4835306440d989db02ea1f640d4856f0abe013c00a877f00761e5c3ba89db045e01640ff8ee2845f0bcc35a82b9198507fe4a18b8b095a07de01d89ca8353276c17987970fb21dd401d86b520ca1d6c378805913263b8a0c8c9db05e61f6483a842d13b60bcc35a87bd0de241942b784f482eb06440ba85df13b61f643ba803b0d6a01642f885ef002a0bac5f98752832306e44ed87d90eea00ec35a817500b2064417887230ea60b24579419182ea00ec3bb89431716252c48789451712276c85d861d0ae201dc5628147168905d62af87971dc6030625b87ea80d71afc528403b93b61ad43cb806b01821f7407981910b4e1df447481750f2e1ad44ed855f00d603043ee80f30da61df44a18b8b0076427c26389b90589034e1fc80d3186205545fd403b8d6a276c2af806b01821f7419d879701e61df44a68ba512962dbc4a18175089a1b4c392837f15f60b1402f81f713b2011c0d481e11ac22bfc01d82e083ef03041bf83090d6a276c03587dd0f2e03cc3be8943171625145a087d90ee633d40dc8535158e464400a81f70bbe17bc3df8ee3085a465478441f78372276c3ec861d0b7a3b9c61841758f2e1ad44ed855f00d603043ee80f306761dcc15181910b4e05d43be894b129a2dbc5d2827f237e177c2f181e11dc626e484f830906fe06a44ec8cf5002a14d40fb856f0aa60b2c11741a9808e0c241a08bb507b20324618815502190646060883713b505d63be81751296427c5b781ed237d05d635f87970ef609fc2f18ee3129a2e944a588bb054601ec22686d313b61c944ca86d51566210c46681a90cfe05d44ec804719b905d618489db0d6a33d400a8e1b03ed03063cb855f0da64514060833b01e605d42d3877d1296253c5b787f9188e064403d82cf0866117c04387bd049e0acc3828239132a011c40341918efa250c57d8c470da6064416283f5186106463be8943188e25145b1851f15f61fa41624175818201ac2af877313b6378433a909f03fe064431c8f2d02ea00520c8c6750ee6135463c86690cda1e1c10d8023002a11240c841ff93b619d403586b50fa6381a060c06b13b61ad433b8227031a1da431c8d0309aa03046f0838f04a9063633b81fe80d7276c0358de1213e118c2af87d311ca05d6028855901ea16441c881b1023d01ae3cb89db08c605d438a87130de2157c3b986550d7e1b544e689fd0f7a264c3dd842d1dc6177c2f5818d14a210dc40a86ff00d6434c33b8213126a3fdc1c3804f09f501ae21b842d0f2e169c3bb894b16de05d44ed8725067603cc3d3844d00d6427c17086ed13b2011c6d3455986763ccc4ec40c1a28a1e5c2d38aa713b61c4c04a87730ef6311c0608227093219a419d821909a61e9c09a8ac2818345143cb85a7154e1dec4a787f912862e2c16680950ed218ec31c80c106762b0c3d340c18c7218ec3b4876713b61c4c3cb82130cda156459280eb01823c2447c8ee2964b084c3b98ff306c6427c2168f38954f276c38987730f2e03cc1bb836b154e089c4ec909f0c7245fc7f94ac385ea0a5c1468c8b07aa10b40a08ac28f4f25145b190cb0a3e1e644a787f9228a1e5c77c87fb086217ac0438459059e0b12250c463177619b21e5ce3d14a10636188813f1c7e0f2c85d8941227e128407a818d0a421e9a391c7531a861c8a4e5c6bf14f91e1e19d817101e6188c6f0909f0abe0bf41f38c548adb011c3c345358fb2118c7038463002a0bac3a942c58d7e1b5485641f78fb215bc86285ef182a13dc0fb422f8fb214d460a81f780ee42ec25140f3a0d6) (ReplayFast.packedGroup 6 0x10b40cc834501d620d426084e3117e20cc3fc810b08ae27744f6811108d2394a41cc773043e027c04d87750ef2252c5b788bb047208043428637013602843868e730ce5031e04e83d9082e031c4f648358c6e19cc7fe835e901f18dc33282190436037c00a85030d550b7672882dc900f423c49e47eb8f3a2bac1f583e90cc2212a3eec3091de11f1e0d9861107de41923d3c39506951e8617680768f0f1f243c7417f885a099203fc78705fa2d8c4f980590d0e2ebc1f3833516c60f9c3cf815913e6147c013871511160bf46d68cd90fda203441d886b21f6170403f412d96c63aea03fcb63079a27cc44582fd01a222ac096817f22ee222403f868c8f0f2d8c4f982fd1c291e164ea899d153501fe03f812c8eb70f9c17e833112d636fa395cb1d21151c8e4a588bb1aed1c7e7ab8cda8e2b2d8c38a8cb2858718dc161471585fa0f9c2e08b6313e62ebc455871501a2191419a471585fa22ac5b189f300f601e4029888b0e2a20e4433812d0d1a408238ac2fd115626944b6862919b21f92370c3e118611a4600880148cff0c2482a466f850e212c61b8379009a22bc0768bfd16ad199e3bb8b270e71198631585e1860620f22ccc2ff1d3215f22afc7ed101220ec3f2848b1e4115663b9903b224e0d720a9c15302ae04321bec01f0c7e0df22abc6d3181e469a287c90914f50b1e16385e31a4629ea24ec59d0d921e6c4ad88d50f761efc13f86f902fe2a64456849d0a1e12c4278449d9822160c0578e0e892324245394471885a3e2a197c067104a2b8a090c1ed06ce0fc460c86a1065e256c36a830105fe21e40908da887fb0c643b6433b9e860cec7a043a3975a2c8a117c385061217fc11743a1836619ba1bec6ad0d62155c2844215879e1124223801483ff1dbc55881ff04260e3c605876906b60a547b8418981ae228a08cc189023206bc54682150f9236f210ace1f023206bc54690590312029c3b787c90f1e0e3c3c041af8232198410a8e1f01ae1e5c1be910b116241ac0ee81ae86fb0df41c581190cc2085470f80d720b21dbc0198bd3041203ac7a083fd11a10df608c8661042a387c06b8a01133227446f28ca707e2294c0198491041108563cb906b042a06245f18dbd070a0c2408c80a720b21dbc37885ff074219a4336876704263c6c78880c90e3629dc01987d70c160df21d0c119014e41642ff879720d60854542862703120e141848dbd0fae046c02784d5096e025423889670192309210ac119150a189c1c2830920b21bc400f863903fe046c4b3818f8192228a08cc1190312366a08cc6f502322a240c78a2f03ba08542e08208831f062482c876f0dea0e844a98de5093a046454489fd132a273437c86fb0caa0b6c1b9811b008e311c041818f10a610b43dc8da716fa215c0758b8b0b15063e16d80831532214c0c7885b1b4d0e8637a849d02322a2470f80d70742170453a8033004641ac0ee8a0b06da28ba1d0c6f50232085454442c587e63b2a138c4350346403210bcbd318be401a08cd0590ede062410b87c90dea41643b781890f1e09c410f811884e30d941c284a6841329dc37a8a7483130b140c48e1f074208241d18a1a84130b1413881891c3e00fc01183030eba416408d84b70cf2195409b86f50e0a2664500866114ee28c402383851d0e003c20b850d1bca0dcc3c2855310b222dc7a988cb119e019442682091cf1154e5d58b41161a193a1d1d05914d612dc33c8a2f150a1d741388f33008e387c01f83851d0e0f6420b8de521a60dcc16d8459113e227445c8da30e4e1392162d0590cf209c409b81891c3e0e841d18a85139a26544fe8a75145e29ac50d84b7058a2eac5a088ab15a21604314862b019a1f942be80d50b7e2022162d0590cf228bc53583a11436011c25b8271150a1dbc3788859116e1394270872b0e4e1304675862321560b141008373046a37940f0841718c50e8e82c867904e204dc37a8627133228043308a77146229b44558ceb008e12dc45b86c30d8222147a985c31d150e8613887c920b21dbc1d7418984e20e843e581888743416433c83a10dea28bc5358f3314361dbc0c483a316f506260c48de48743029c3c041898636416433c8189014e09a20c4c31b20b219e413886f5145e0d9c49884a681df03bc0c4427184e21bd42a983a10066294a1d0c2710dea198453690590cf228c4023914f20d61bd450089d10c4e12dc6128bed19d22414564830316a22c2c4ae8eff18b21e74733871e84e341642a9906b0cf22a145448a6b145e1bec37c8033096e008c1388a1b042a17242e583a114be33cc3fd85750bda07ac85642718066008c5358a2f13fa26544e681cb896e30842e485cb04e2256c48081cb15a230da138c78b1d9a09c22a9c55315122a1453a85c10429154e8a7906b0dea29b453b84fb159225743c4415f870a057a29ac7c90dc113ee25b8bec8677032419d445d89ea40ec00a433b87b2011219cc70d0d590c3637a8cd685ef10cc6e142e181fa204479486908597132c52c404586120112162c6f10e5635cc33942b9974e2b647f3426b951a3cac544424f859242fa117cae312ce084405f8fe91da5081618688e683fb189425b8b530f4107660d9847f0906104c17b414981ae285a070d10b0046426436481c912fa26d44f281491cce1e745eb83eb0b921e2c60f8d911daa)))) (q (q (ReplayFast.packedGroup 6 0x26e04d89e5008a087c04e8f49239a0f641f0842d13d20c2c63180a903a2087404a82bf0429027644f88b900f201ec02a807d00a6015c022906919b5026e10f831b06ce0fc47a4889f10b625a2022c07d00f601e402b805300aa0114856809f13ca02844f6810d140a026c0b88a090d7e042a04dc10d140a011450080a113da027c4f2809d01361dac3b4810512661fe47a483db0145043604f82a513c9028604f89e501421262051d0c113d1028604f89e5013a015403e805700f6014c03c8045215a20dc148409f8612026a04ec09b013e026c0508a0500aa01f402b807b00a601e402290ad06ce27b405187cb0faa282450086b90139028e04d80a1140a0d9402a807d00ae01ec0298079008a42b448d8a0102321adc08640a186de027e18489e48137015403e805700f6014c03c8045215a027c050809b03c2189c0518a010d6e19345d5892b07a9028e0518a050136078422a82391412028c502809b03c209141ba837913da206c4ee423980aa015c03c807b00fa014c0518a05013607840228c7f2159028e022809b03c2028c02a807d00ae01ec0298079215a027c0508df910b2216c5d5892d039e28240b88a0102321adc39940a380aa01f402b807b00a601e402290ad0c4e026c0f0809f0142028c33a8a0102321adc1eb873281470d943b7878f04721f5c4f6409b8146279404d8499854a2812148c29114010f5637a8732854b0dbc0f6824485233a245e48b30821b015403e805700f6014c03c8045215a027c05082908137026c50481711402011405189e500aa01f402b807b00a601e4856810d0209026e05189e500aa01f402b807b00a601e402290ad0d7e027408589ed013e028404d8a0102320a4639a810d925a2404598409d821627b41b6855b13b9026e33a809b013a33044ee80d7021a20ac5a087151e8227a401989f482170fc41b38f631e91041639281191d51028e02280a3140a015403e805700f6014c03c90ad013e02846f089f11402046439b8c1b1259028e02a805700f201ec03e8053008a041450480a3215a1ddc063894d07b22e941a080c9013602741b2810d07062772082c10b0146032404d809d0eee25344a78ba50ff204344ee810507b2105c7a489ec82170d941ba8341082e27b2051c10b13ba0de41488a0916320d1c4f683d901450a4608589dd06f201141a383d900b234ea085c10b13da0dd43bd894f0ff23d241ec823587060d22085c3950689031e6b1877681472e8c7a440458ee6042c11a80450146281404d80a10eee252c62488bb1ce618dc6e2866910662802051c76f12a501160228a0513da031c504809f0142028c4a58c4905223b44500429193da011441c8a04808b1dbc4f6810b008a08e61b283730f2616444ee4045846a3784500876f13da042c0638a0904723d248e683d907c210b44f480451b36039464d4235818e282404f80a1052228043648739018e28244f28291140207b41528a050ede1b240858637013e026c496892b10b638a438a8e89046a27b44f483650402126427a8e3085230a444f2821f07aa1dbc502836f1b1a2c444b443d5818e282408581e90402149433189ed07e20f52331c0c71412042c0f482010a4a216438a89e916de252c21e90071b1a2814019838b0faa2f4c26dcd3d16010f565b788a106ce3d22148c3d513ca0a44085877303d2325408580c714120f643b981e9040214945b7894b10b22d8c6c68a0500663d0c4fa43d58e1a27940638a09021618dc26d83d50cc6203c292466387b2027c04e885916de1c5445089e9180a2ae4216840513da0d9c22b44db8216031c50487651b8a07a4572849b04020c6429289e900fe21621eac70d13ca031c504863709b60804292885911521c544f483d515ca048c27386ad180204e44fa85e30b4514960f6809f013608d226dc10b0cc511564f282a586de09163bc8b111bf1031e08580c7140a1dbc12283650f0d091608580c7140a1dbc22a89ed048a280404f809d09b600fc4f482390862117a11cc10b0c6e027c04d889f1142216c6248239054a3aa226dc10b018e28143b7845513da09145008637043e027c05089e512d221645b7885b175e228449689631e921ce475489e907b21ad43788fa70f6a19a43558abd0a49031e1228a01043e027c050866b13da210426d87791296253c6248b6f0ff21ce475489690d6a031c3d744db86f20dbc4ee89e509b6105c66548418cd61f444f6466b848a28040858637013e026c1ba8779129631245b78ea904721bc410087730cd50916085821f02e2281412287cf13da20e61ba810b013e026c3bc894b16de08e4407c2010cc71dcc0f442458c6e1c3436c86ad0d561d4c3a889bf056e148417a8b591a89042e10f810b1072198c502806d0f9209146c083508cc720e408583650ee618dc10f837506f20dbc4f689dd13ca105c7c389c706120d045528cf513de203c41a86631f4520e6504809b014220e4502877713e2252c25b8c6a9073027c050867514021b2439c892d117225bc4f844e385221f9a085c9f1043e042c2718968821727c404f809b0216080411c84e390be2c2c4b7410b907228144f88675140218dc04d80a10216217c42d8b0b125a138c2608e2710671bc4754410b907228144f887731bf2078408541118f9202f2085c09f01360274050830918c602a41c28af707b2) (q (ReplayFast.packedGroup 6 0x1c940fb8a2b14ea046423d41f7861e19e40fb8771071e1e1a187c77503ee01543cb8a7314ce1bdc39541f7874a29cc1878a7b03ee29dc364839b074a29cc2e585c9131a296c25a8a3d0842299c0278c1f0e5a2b242bb8de8896b296c1d28a730cf21dc46a481f714ee29ec1cd8aa112b621e446a83f10b96285c7d584b5078a30fa0fbc3a514e619e41e4804f03ed0e96533839b14f6242453b83c9142e1dc43e9867b190228f406b86250b92263425b88a3002630fc71586d514b623541b486a887370e6c50b87710b220e943e48ec4874b0e6c50b83c914ee16441d28a7b12123cdc5394421879229dc2c88771075e10843e4850f14e50e6e3b887a9147a0e6c4578a7b0f921e1c05d8790915f299c3d48a3d0ee2308453b87d319e11ea606b877514ce1ea446b88db159221fc4588a5b06d222bc53d80550f6629d429a811100460f644a348b181ae299c3d488b1115e29ea458c0d714ce1ea446b8ac90ee2346c53b87b300da29d2457c77111aa256c4578d1b1832296a457cbd714ed225e63880229113353453a488586162382433c57913a52186066804c90bf0c1c37f82068ccb325435786651ed5216e2a4829890b32d644c348578dc61eda084c313021121461cc9016909718dc425484d87ba0cb2425c7170d65211e20b8f00908322b4196483985ea39d241bce510e611ca608c87288fdf02541c384f50fdd20ce4c886fd132920ae5419169100d205674f8ad2902301643cd47298e522a1a407c2751a95203657e87e90531202e1dc830690130ec414c47eb896e2bb432582890edd1cae4c6872a858f0b1c5e0478585ea0a62022c0450fd519be0228784806f00dc022866e8b33011401b85988abf00dc022855e8ffb00dc022891c835300dc02281a88fdb011450641cb808a00dc0e542e1806e01141704121808a00dc09040e9808a00dc074472d806e011439644af808a00dc2574549808a00dc2a447e5806e011444b47e1808a00dc5544603808a00dc301413d806e011409e4563806e01142b14221808a08823eac045139d02660228098874f011401b83a68f9700dc02287fc805b011401b802c8f8300dc0228dd68f4b011401b8aae8f1f00dc02288b28f1700dc0228e988edf011442543dd806e0f723afc045006e27223a1c03715b51d06022878a8e7f01144d14735808a247a169c037008a0b4a399c037008a329a395c04513851c8e01b8c848e3f011401b8f968e2b011447b46b9808a3c2a354c037008a476a335c037008a476228ac045006e1452331c045006e1f0232cc045006e3f222c7c0371dd1150e01b80451e5102160228037010914be0228fb48a4b00dc022854287ff01141ff414f806e01140a744fd806e3562026c037008a01321e2c037008a0f12270c03712fd127601b80450e8512660228cd488ab0114698444f808a36aa225c0371c1d0f5e01b80451cd10f5602280371b210ef601b87e0877300dc3f243b1806e2ab2196c037008a2a62183c037008a205217ac045006e2042160c037008a0cb215fc037008a202a041c037008a020a15ec0450fd90ade022880c80cb011403242a5808a2022150c04515650a660228c36852706c43e98591023e1e543a0819b0c3d092601b8306807700ec65641cf839e0922148cbab16c6092401d879a8493207c755864e842b1d5c80182f482130d7c084835a80732bdc0548d810211008620b852f007200820ffc2b7052505362e08a76807b011401b85c10d920ee43cd8955114a31b424e4039890a0a642974037938200dc01e84b709c222d45c580388277035c089400d829a0032094c78308960b24160409b8612084c7fb83811fe636243d2834280fb09d4136813b026213f403b407b8126085203cc0790db21f3c3d7870d0db218dc35587cf15aa2d6203cc1710db21f3c53787af02e21f3c25b8a810c4a1b6402b8a45080e295417e807b00f20bcc41e8a3311fa328a03dc57116b101e60228171080e29543928b59167601543e786d900ae291417e850d07b22a0425b86250d0e26744ea907f0de235f441e875f121623f444789710cb2196c32784c5037a07bc6c181291cd20ef202bc4170f5d015653b817114f1014e2e48d6e808b01144fa809b140a07fc03340458136281402289e100a61aa4500405380f201ec02a807d00a6015c0ff871e848b10b47fb41ff808a278404d8a050cf20e3c1b082131c9a16443eb87d3009e323417c82bd03fd08e62b78014806b1d9c01a41e38d6e0aaa086c6e316b1042e0458076820b2be430e40d38e260232051c7d905e625145b187bd0f7610b4428847d03660f641f780d30f39028631b82130ee619cc0188b870e7e078c09a409b93e21ddc25b8722808b026c50280450e561dda04fc3111f6d0276184841720a9026e04d8a0902e2027204dc09b013b2804022807900f6015403e805300ae336c37b899300ce27d204dc0452116026c4f6809d13ca22dc45f807f10c227a41c5843d1c660804292409d813627b43ea879700f201ec02a807d00a6015c0228cdb076227c4312809f087a0a8404e84cb116a08045c58af71a5603ac4fa858f0bbe092204fc07900f6015403e805300ae011466d862513e202a4100809d8542132c5cd88b4813701e403d805500fa014c02b804519b6026c4f8806713ea02747a1895b11720a8204ec44f171d) (ReplayFast.packedGroup 6 0xb4640f8231003629c414dca83211e05ba14ac771040a295c172838f103e2a241188eab03ae0a54541908f0aa6242c07882011e8a38ca14ac38f1bc2084c33c8531009e0be2102c81f151208c45388d2d040a0a546f09096852b18545414205846234b41028a35103e3aac5238d7d067e237c46890d90a6243aa102c21f040a07848688309070a0d14064881f151208c400d8a710286228c5418de120d5081610f823115123aac0e788fd120a2bbc5a8829505f60bf45238385105608147248580846300cc0118231148e0bf414b90d1052a0a5c51a823121a200cc0118a4705fa019c75586370536299486a836707b6258c6d4887b111a227c56483bb1b3a372c12b8a8d0d6a0ce214dc7d7052e08c46c08d1e852f0a5c033423180ce08c414bc2c303b908c60338de1151a0e141848eab14e208c42ff89670192160446b8ac90f662a2431b832e846301441c2830900ce378401987710b2244d486a82310c6e0cbc10c835b224a04a214aca89103e3b6c0e7429388960cb2138ca830c4a27da129c56704a30194467424f8232264a10ecb8f003507460e8821c83ef12dc5a48de8831725d47f785dd031611fa0e5c865065906b606880d91011064e18a801482db0e348bf835e82bf0adc438411184a20a5412940a594b60e5402a894512862e2c5a0801b14f2296c0dc8ac714ce12dc2be85bd16ea032437380eb01ea162c00a85df0ade2c2202ac01b0eee29e200dc01b004607dc5158775131a044402a8a7b02be296c44a80a5147a07b417e83670c0502960888a771bc229cc53380a506120e1480e415f822229dc052815f147a0e5c6f08a7314ce1894743415f822229dc0af83a514e5057e00d80230eea044402a8a7b07ce0bf40fb8a2b14ce38bc1b6855b142d04460af80a50d921adc53d811114e9057e39280a50036008c0fb87710ce2299c25b815f142e0ebc1ce91350f92296c53d83e10aea279c0d6415f803607dc392867100463b5453384b7014a006c01181f71456263460f81cb14f6044453a8e8f19de03247c38a5a814b006c01181f714561dc44c680a50fae057c53d816d075e285c533819314ee1b2410acc1f1daa072a0c9c0a50ee205b453384b70fae0ebc50b839703ee28ac6f08a730c4a32f42a988b682db02940fb8a2b147a07b40b68a77032621ec5648215142e0db409d8a66842b330433a8a671c2e29ca0c9c15f14f6006c01182fd03ee28ac0f680a507b22bc419a836506da03242138a1682db006c01181f70e4a07220afc0a507b2006c01181f714561dc43ba8055082e01b451e8a7503da2cc4483887f19c20d941b68b4d0b22285a052c3d9003607dc0c9842302da057c054829b0149064e00d889514b6008c0fb8a2b0eea01540b887c912620b6c50b837308b2227c45088791892258c51e897714ea0464844416d80361e0c52d83d9004607dc211907306120e140af89ef02da0a6c4b380a5003e2bdc284824f03261f4c01c419394f607dc5158a770dde1b2435781191fe9057e1c28a5b14f6006c44a81f714562ed4064809714ee0cf41b981ad142d025e1c287710fa637841d78b66803707dc515830f14f6057c00d8a3d03260a4c52d88c714ee1f4c35086b5012e112422383ef002a15bc4d68214812f0a4c52d830f14f6006c51e81f71456231c53b86a10d6a1f4c188819317ba057c3b88297081609c403b826d1c7e025c1be8b010e223d62138c30f14f60a4c52d815f03ee28ac00d8a3d118e29dc3e986a10d6a064c14b840b14e624bc36986d514ce0d9c0f6898d028e058c1509147062a08747198391142e011c24e889f04e20cb426484b707450a5e1888297191610ac0b183148527064c1ec81f71456006c51e81ed061e29ec3b887d708060a4c53b86c91c860d941b68a17013e10f47f08af28527064c2028fbf0fae006c51e815f03ee1dc41d083fd08e60a4c3528c450cea0bac10e809e852707dc0288a6714560fbc14982d087fb1b6c2b887d720ca0fbc0d98cb487433efc36d8441087e11941f790650ade15c41d0801483270ff43e981f71456006c51e81ed02be0c3c53d898d0716296c1b383f114ce1a8435a8193085a112422383ef002a15bc3ab82cd08b2227c6c0849d142d064e18887d30ee234741e783d104da09cc657840b043a0d8c0c983ef17060052205c6750e1a1d4a1c5c77107150ff600d8a3d061e29ec0fb8a2b0ee229dc4638a5b0fae0e2e1c58bd3087a136c803401b870a006a19ec6c905b63d9200dc1f702be0c2c3b8801b10ce259a00dc1f702be006c20583d9061e1dc4064833d035a3b4c10883fd0c6e2d9a0d6ca7b0ee20ebc3e98a770d92299c31a879c80370c2c1a1834113de240c03d80e502c2006c00e80de82bf0c3c77181ad147a0c2c0af8a5b072e10041a180c91d1d057e0d68a3d061629d41878ee314f607dc515815f14e6378453b81190fe624ac1c2919c835b0c3c7718a7514f607dc5159197159225740d68a9f14b506b61878a7b03ee28ac0d68a77232e23f45778771074a29cc62082010716027a1d2c1f7145619d45338cc105a33ccc50b41ad861e29ec1d481f71456263437a8b31035a23f45648bab122625744958ae7061a32e469391111bd614441fc82d10a720a6443184bd04be002c277430f875207dc3ba8055007e14d418787ab14b50e6e37c832c861f))) (q (ReplayFast.packedGroup 6 0x5c0018637007d000e01c806700361704001895b11aa02a2001c0670036029c1c280390f2e23cc00b87690c463d0c1ec8002807f06bc4c940178ee2029c0389135072e00e400b801b0b82264c08c8687007e256c46a814b0afa12dc53685e3007900fe2e08f430f120f643648a1d14da12dc74385e30afa189408a88d1085e149200bc0710072029c00b81af01c1005e3eb806716d600cc3b88bb3226a0e5c00b803f084a06dc300818b218e26f4197401788263f4c20a90bb09fe334c3b680172232024483181d8807f0d241a0803f12e9038605387d700ce2dac3b891350ee204ea054c7970fbe23ca038c039015229b45308c47096e038400d814d0afa178c468807115821a1c29240e1807202a453080a700ce00cc14b802301c210c40b340a9814e0e141848771026e10b4054835d01d603e400d806700660a5c0e8821901c2447c52f89670d92189c0c740f99e1203e446f41d18072029c0338033052e008c0708059035e315a09bcb8f003600cc14b8067014e059c070c051070a04dc117859101c1059e01c81d6826f0c24094832f043202a208fc5750bda07ac3c240f9814e2d045b1833a812f09cc7b3403981f21dc405387d3075e33c46f0809706120e140e88af700723c4207cc091012a1dc405387d3075e33c41848385211a03e478840e1836203d408f40a782ce04dc00d85c101c21f4c77280a703d2256c46a87df185e28520f4c01b0b8232cc60c8f4300460f641c5882882cf04dc00d85c101c21f4c7728725014e25f451d8a0f144612dc023857d11ae235445d895b1ba21e247a185190daa0f647a988cd05420fac1fa8023071628e209bc0e10fa63b94053877100ce00cc33a891b004633941b281e900b2129c807895b120221e43ad84fb147503863cb8167026e00cc0704137814e006c10e8a6d026e1b2438d421d803617040b380a7043a17046108a42843b30843c04167814e013c3cb829709ae006c6348db50b82035c75788d512b632cc60c8f430046229c1ec87d70715029e3cb85911b021f4c0538167052e0d8400d88f303fb170461041679b021f4c05385911db2366c3cb868102ce03820f4c6370e1a07a46e289bf192a3afc57241d7835e1ef20c4c69b148104ae2f188a515f60a542ce81010255059e1888033003617043cb8bd712aa22942f18b8f132601c42cd859d085a1bc431b84e702461aac1e890b12105052e01580270b050516452859c827711c43de41379476035c50a411d815e052c095407182321eea01fced300e2059a010c013004200fc0118431023a087422687c902e21744033813718ea3ddc67e8aa502c605a409d8747002f209431b85ef0be216ac00b413b8b72141c299411d8f9225dc0b88119112d02ee3038a28807f004c019801b0a6a05c41274021802624c43e48021007e14d473586b5017629645098a390312297a05dc033080e0e2a010c013023a04ec3b8895317660e5c49887c902e2027405d8681004217fc306826f131d04ee011806d126205c409d8a0f1436287403782fd205104ee0a2801b02e201b408c813b14da28ec535801905fa189c4c4881d123207f209dc145003605c403681190f9212dc0eb8b6b19ce414409d41d7828a006c0b8806d023224c4134813b05fa3ccc51786b71aa904ee4be8a411c4630ec34d8d55114623f418280d5039d047601189310f922964509811d00ce04dc63a8def07b228e406b82fd05860d445138331167a04ea08ec02303ae04720fec6930d2a13ac27684e904b6097412c8231107a23440fe82a10b863e6a0fec3d703f908c618283b3077a07f63e285e90659073e489883d0d261a5418184ed09d2073a0ebc7c912ee297c0b88119003624c4509898514c2296435b8627140e228c47e80cd01aa244c1868ae709da13a412e81cf84b2202208ec931142605c45308a59009e28e408e8a5f0d6e06263138188823b28e4509802301ae3ccc51381d703fa297208ac8df168215f42bf84b10f8102ce25c85bf0af9004e4d0877114e23aac118801b002603ec1c88115061209c451a8051039e2a342c8913514ca34b460f811d15a202cc2df85c305420a5607e827f065902ce2be88d11716229407e827f1e121674059873e839f04545908012822b0a540e78295022a08c454682c3058e2a0a14aca4700a2434414a8a7100260e44118801b1d5616443e9811d0f2a19d4851429594e228d40288013072208c400d8eab13422a342c8811d10aa193c68c8ad10c5606b44bd858106ce23445328b8b03720eb208ec8fd023a2412138c1150462006c5388e21150618940e78dc902dd073e1e48013822a3aac53889a11442013c0e78a471a3e3ccc06b858111a2235c46d8aef15921fe40eb8a8304e2428c31281fd05f60bfc18081e103de0c8418e8a57052a08045e68bdf0cb62a34262870900260ef43e58a6510de068c21a82df08ad0a561c7877106b6092c04f842d059a116453242058416203a0ebce2106260bba0e7c309022a073c7108637045d073e1c28a710462006c7558a830c4a154c3284115903e08c400d8a71053604540eb81cf1a3d075e08a8a35040a295c54482311d561dc40eb8de120d9073e1c8811500a22a24118801b1d5643440e788fd120a164408ecb8b16a23c2408e8580822b081452b8311071e0a541688361105a3f5c822811505dd) (q (ReplayFast.packedGroup 6 0x25145b1843d1911076653b817b9a9a02f453a417594060bcc515846d08d611bc00d8a79004a28f430f861d044a29ec6c6894500fe059e21e8a4c8147189c00d8a79008a1de44a28bab00b230b2012c16714ee1f640ec8045003629e40708779128a2d8c01282f3014641943ac82590cee09740bd8a73085a06dc5bf8c0114e900960ec801b14f201143bc894b117625145a08bab02ce00945334037808a006c53c898d03ba07940ba80370c522b2a012c025142e28ac00d8a79131a12dc77f858121e608b406688cb119a163c1508c2d051211d212ec2f3072611f2051c393014509661ec8fd30f3a15c435a9064849f1b4c1504167849e29cc3b98259149a10f40b3425983b209643df85ed03b2006c53c8259008a1de45ce894516c626340524259803629e4022898d08721de44a28b63183e0292127c90903b329ec04e8a7b00af1f440368057108e0a745d841d797261de20b3cb331de62c0455140258036009453c40c795f621a4052ced505ea1d02022c0c7049e293402a801b14f202941bc816714ee038451582f30fb2093c526805506360d9400d8a79131a1ddc4a2894317562d045b180a30eb21d5c53386770d6a3bfc0228a7281471bc405141678636006c53c898d0d9230743bb85c90b9625144a18bab16c63b34330876f03b102960638055003629e450b8167004b1ddc4a28bab014a29dc364802503b1029622687d90149059e063844d049e293402a831b003629e410f837b14ce220c25b88dd21e61ddc0b389450daa0fa44ab40c7849e293402a831b003629e44c68a5b06ea0f8451581d714ee299c25b88dd21e61ddc06385c9128a250c53a8bab0cc2186c6b587ea849f015412783a906360d9400d8a79131a096450b837714b6100421e803114e6097453b87d917e109763128777128a2eac8d38b630d9230745cc879d0b960a1c35c425981f60154127821f003629e44c6825914b6075c53384b70eee23748798945129617245b188bb15fa0a841334259803629e402a824f037210040188a6702f629cc25b8a770d921aea127c01b14f228ac1bc8375142e04b452d423f8c4a47543f04055947a006c53c8371142e0dbc515836b14b60d9402a807f149a10f46a8826514e629dc53384cb04631ddc4a5890f183e1bdc5e087bd162e197c2f686310562217a117c3270f3902862ef87bb0f7e1bc4216826514ee082437b80a114e50876526807f00ab251402a421585e60d2a0abc1570d7107a65158149071a354453986f70c4a196c8ea81bd10bd054600d8a7906d6293417e83db128a2ebc198894f0ff2222c22688950bda116422d909502a213f40578e5c83bb006c53c8d3b0512263415e8823054223343bd894b117625145a081dd0c8a16046ca81c101621dbc0e1822d14cd077600d8a790c9234ea0edc01b0ef629e20bac64902e9009600d8a790eee251453386c9003629e45d58b63168207844c68eff0f3a12dc6fe8c2d07b20a1c2be90f301920cac3158629147a1dbc0268349004a033452d8395142d07666f48a6683af006c53c8777128a2d8c5a081d700a626340ec8299003629e43bb89431362311c57d82f483b3006c53c85f30eed075e2e58ee70f4507464a18b8b1296312458f823719fe0aaa0e1c58121e6036a0d7c77b12862bec55a8784831f0d5c6c4418b8c4a2f7c88d885e82f30c244cf4171a3162f820b3c5c1131a05362e482a08197006c53c80d7168216045d7857f0b9617244c6814d02ce032a0a6c01b14f2035c5a0898d0b0205340b3c4a914cd053606b8b410afe172c2e48b6306e22ebc78f8299029a0cc442781c10761053606b8371175e2d042bf858106421e3445540cb86e2035c64e80cb066e0bfc1d883f70531052e4a787f9128a2d8c335829905421ef42a48843176d00961ba877905b6252c4a78c4916de1fe4012816702e2053422c8f8308be1e6415087f311a6210c466853f0ace3dcc0a5414d86ea0b6c3bc894f0ff205c44a58c4902ce2dbc012814d1d5a38e43f982a10f32210c2308179034e062c46684e10a7a0ac409b856683170dd416d8779129e1fe40b8814d0f7505c61fa911c829b0dd43bc894b1892059c16d8b6f004a10d40a641678d9e0b52012c025005208ea0a6c2b506ea1de44a28b630df20bd4162829882970dd43bc894b16de25145b182db034e052c159813682971c9c29f879d02770bd41f98298826f0de46ea412d83720e0c200843d08fe1f640ed4119928a04b40428a3c822b09942c940f9810621c2070c37f0ae215bc27a8872814f41640708609014e3c9207bd0270fcd038682c81b902e239543e788330de2038428686e30ae21edc4c7907f0c3a0f642038f1d05e6177c8c4915d05fa0dbc3be894512862ebc6be8b8b19c20cc46e081c3207a18cc0d640e1a0b205c472a87cf16b2216435a8ce710363c740548cdf22b902a61798efa814f03dc82c40719b5a0a62033cf1108a500e652080d7143500ce1dc88c4802f12ec56f40038ee2029c01c80170ed2000c2c8839d0f2600cc31f863d0c6e037c3409019047e05b2019c039035e029c001839d002e1da4019806703ba00fe31d863901be0a3a019c9930035000e00b8003007e006c01980230c6e077401c81af00b2188c07080711202192c25b8a6d18ae2962038c95b091229644c28a6114260854513403f8072) (ReplayFast.packedGroup 6 0x1202065c0cb0fa201f453b801b14f20154378861d0ac21dec4a58c49070e1cdc3de82cd1e69032e3e880a300fa01540128a3d003629e41b783711456285c7c9810d10b218742b5817709ea1c8410989348147006c53c87770d6a028453d807d14ee01543788025147a11344a2894b01462eac62481b7154a29d45988c6d1a9a1c743988237030e0a9c07c82dc81471ad40508a7b0fa201f453b80550de2252c62480a30c3a158439740a38fa201f453b85db0fce2a946048c6714e9028603e8a7700aa1bc40128a3d008a006c53c8cad0ef225144a58b6318923c7c3ce83f9020901f602a801b14f2009451e87d900fa1ad439d80a314f6011405085bd0196187425181b31802118c6738d3b18fa0c846ca40cb8bbe2fcc02a40a38e761cf43ec86e316e62d642ed81b709021874164819d0aba0052050c04500fa1ad400d8cad14f101f65338025147a006c53c807d14f6032c53986250216028451581ed03ad02860658a730c4a006c53c80550de2009451e80a104ca285c5978c2a814301f453d810b0fb2015427a855d01461edc23380a082171f640128a3d003629e41b783711456285c13281b9021a13d42a780a0819701540128a3d003629e423180cb06de0dc45158a17088a0992065c07d14f6006c53c87d9004a28f405187b710b20f642038571149a356c6e78a2a8147006c53c85bd096e2d72050c7d91a72216203ec01b14f2015437880450ef2252c4878dcd14e61c3403e4055819629ec533805500fb028c53a4055804a28f40658a7b00aa028453b81db128a01fc526894b16de042c02287d902322fbc03e827304da15bc2b881dc80fb2fbc68e801b0ea21d5c16682f314561a0c0f682330c6e0804355807d07a21d9418c849b0ce504660128a3d00aa028453b80cb14f6299c0ed894502162eac3ec86b5180206dc24082f3145607b46f4410b819629ec0508a77004a28f408585711f7e0872085c3d902161ad40658a7b008a006c69d8a7882170f640508a77019629ec02287d9003629e40128a3d0eae0bcc5158779186225145b18baf0f3a07b469b8c3d0af611d2065c055014229dc08587d90232059c06586050e9612020b3c119014229dc3ec8055003629e40128a3d01ee1edc35a86d916e629d40db862708fe12041b282f31dea28aa08cc0a114ee1f6400d8a79004a28f41ec840716b229342b886e30eae0bcc71e8a2a82171f640858b590bb215c4371861d08ee1d5a085c7d90152032c5b9874b1a49032e2b887d91ef621643a7903481531f6407b87b709462dca050c01b14f2009451e8725019629ec0858a7501520ea420386270d6e082405088ff1a6a1de43dd81e703de251448a817b19ae2b9c156856281530464050c0cb14f61f440548025147a006c53c836506de0dc45158a17037204347c980a0823329343928025147a07241c38025147a293417e810b14ea032c53d87d10e4a015400d8a79131a059c28682090232078c3dd83d907c60f9429e83d504d1046653a801b14f2189c35b8d3515ea1c7c47f410b819601b453d40cb804a28f40ed894516c6042c78f80ca82170fe468b40cb80aa00944c681db128a252c08c8c49149a1b24065407d84e609b403e801509f23d5408540cb96c61e743cd81050dee29cc1ec8725004a28f41888031079e07fc7ae80cb142d041600d8a79008a26343dd87bd02ea20dc08241758a2e1cba082c2a109c20aaa054c7250ac202a453d81db129631240ec8025015229ec4c681db02322934248894516c61c9402a81050f3a0f640f2863704963b1c0ba424b8a5a1b120f2c0a914f6124431b872500e607942a5897283cb01cc2b941dd80ee0054098900683b701140ed41d994ea082467d417580ee2544136854b0a1200741e941058c6e1c9435a8b130d5502a63e885610e4a015400d8a79004a28f40548a1706e2041451587790ce225142038311175609640ec8b31090229d40db8fcd00ed04160548a1700aa00941c38167009e04141c3816700ea0b9c107893f0495059e3e88b59073e11f40db87a0820b006c53c8025147a0dc43e885610e4a015403a856b0a5a148412c8015080e06cc7ee84830efe08241668b2881531f443928055003629e40128a3d071206e4579847f073e101c20c856b0a5a14845268a6703920b9c00a8fdd126a29d4109899b14e5015600d8a79004a28f4082836500aa0dbc1b88a7b1456285c3e8844309ea06e40548a77021a02842b0856b16b2216424286b5059a199a086c7d10bb61f9c2ec8419112102860dc80a10c3902a63e882f30ade419408680a8820b009451e801b14f2041453d817502ce29dc2b78225149a01fc5ad4167820a059a0bac10502ea29dc0b3c1db14f600944c6811902cd05d600d8a79020a29ec0ba802520ca1ad40ee410582ea10b40f2810514ee419407b8b7315f2128a082c1e5085a04140bdc7d102f509a603985d90f6e2a9444441058fa210b45ac84670bb204120f2c42d03ca13d212cc5d90a5a1eda112c43f113107963e8856f0ad629dc5ac817a82eb05d42b08465057611bc00d8a79004a28f40ec82f30ade1d3c3a58a2b002a3dec2208a7b1bda29320ecc2cd003629e453b87791296312439c87370d6a1b2437b820914f629cc3db86370d5a0a343f3417588ca11bc216801b14f200940ba8a7703b229ec36481dd8ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x5e00b8668834f049414c417b8582249a0bbc57d0afe03543c54019803229b201fc769007d059e09383be8043074c13c40138396097a001c0210006004a010c7970041008e0118a5482c30dac64f41518c7e278a0a5c455060222aa007c309001e1bac73f41498c8e2dd2097c2a50f1620840e1410d8cc212c4391410586020ee2081c0ad077902e636382871a7502862de881080fb0dfc184835a808b036454e403786d61de44a588bb128a2ebc5d583ed004b12dc87a8b7511ba03443fe87148037028451e804514f601f4286800f003629e40128a5b006e1b2c25c877711ba25144a58517175631244698653159a28aa03ec0a1147a011453d801b14f2009452d8777128a2d0403e80b906ea0ddc5158a1706120434081862714ea1b7c0078e7c8207006c53c8777128a01f435a8bab185a299a05cc07d0d6a006c53c802514b61ddc4a787f9128a2d045d58045014228f4082898d1e0604bc5158103017219340f08f3f0e2a31442bf40b9803629e40128a5b006e1ddc03e86b503a2253c3fc8105128a2d04781894d131a1d7431586291362311c15f8307065a0b4c41d884507720f7405c845e825f006c53c802514b600dc3bb807d0d6a07444a787f9020a25145a08f03129631245d5894d131a0b6c3f988d308be05243ae862b0c521bec62382bf060e0cb441d884507720f7405cc1a7019a03b409780b8829319346168f3f04a5040e0508381147901f603e801b14f2009452d80370eee253c3fc89431716252c5b78945168202840228a7b020a263478181490b7a1f9c5ae857f04f612c415082a5108620840a58a2b05b6117c26c80cd0206013411d414b808a29ec0508a3d0fce10742fa4149804a296c00d8a79006e1ddc4a787f9020a25145a08f03008a29ec0508a3d131a27ac5268b0f1daa311c426407d803629e40128a5b006e1c9402280a1147a0414184807d149a299c5878ed5188e12dc0b0410d8b7a1f9c2bf841d01922142050c0a1004a296c00d8a7906d6041401b877b128a2d044a787f91e062ebc5d58045131a0fb438a8ced16b902860128a5b003629e41b581050ef625145a0894f0ff23c0c4a588bb1756263425c89a721ea2dd406887fd14cd011601b8105008a009452d801b14f21dec4a787f91f0625145b18c4713620282082c10d006e1c9400d8025020a1f6a08cc183030e162a082c01b14f2009408681190ef625145a0842d112a0c440a58a3d020a16f42ed87e70c26182c2bf8e3f01920524580900a820b052c51e8025112a296c3cb801b14f200dc08c877b128a2ebc5a08bab131a05441ec8fbb0a1a04141f681750e2a05da0b0c8dd21e60cb446185cc82a31ed435a8105829628f4012889514b610d4219801b14f200dc08c877b128a2ebc5a08bab085a26341f681d1020a0cb4773845105423c14333414b804a225452d84350866006c53c803702321dec4a58c49128a2d042168725081a2e440a587b50d6a05445398ff714561fcc378820918863b7413781611e99054635a8797003629e401b877b128a2d0437b81d105560bd478288cb0e56159a0a5c5bd0fce15fc0648efc8233006c53c802514b600dc3928118821b006c53c802514b600dc392810d02330dac51e830900fa2252086c16702a2052c53d801b14f2009452d80370ef625145d78b41175610b44c68433086a22542068fbb147a14341f681051a6e05d4086811902ef15fc6f985990ebd05d687980d90c9200b2082c01b14f2009452d80370ef625145d7894b121e2d044c681d1104e0bd4082830682cf052c53d81670f6104160f381ed03d204120b3c14b14f6006c53c877b128a24540b34151829629ec00d8a790ef6251448a83d902a2059e3f3842d006e1c94012889506220f3c7e6825714ea08245734151803629e40128a5b006e05445ae845107b2052c53d877b0f6e1ad42198435096e12e40e888390ccd05461ec814b14f616f43d8414b803629e40128a5b006e1dec4a28b63131a052c1f9845102a21b242e481670df219aa0b3c94b18921cc401b4151803629e43bd894516c61e6c36480368297006c53c877b128a2d8c68b803681f304f41f98ec2806f29dc07c8045004a006c53c8a5b131a1dec4a2894b12862d045b18b6f121e1fa40298afd101a2bec623866b02a2028409e87bf0f7a29cc1598a750a92052c30d8a2b026e00da0a8cc470fc100de00d8a79145603e401280450ef625145a0805314b62d8c3f489431716252c5b78bab02a2263432a8c4715fa2bec050827f237e00dc0a54151804a296c07c83f1008a006c53c898d0ef630cc69d89450b961b545d58baf1a6e33646ca83010f16042e6ee8b7481f329ec08580f8823315ec4cb8714821b237432781ef0e29042e012801b14ee29e452d836b1f7228f207cca77004a03e46b48894820b15fc4cb85810a3612c414c83b90602376207cca771f72009452d801b14f229dc3bd87bf147a35a40a840cb8996028e17a8eb50a290286022801b14f226343f481ae80fb009452d801b14f20d94022837506d60ddc53d8a2b147a285c206834103c207e43f38e7d049901562068e7c804b01545fa807d14ee009453d86c90141009605187d10f5a006c53c8025147a032c0dc8a1706e216f40a48c9081971f44051807d004a032c207867081971f4402a86f101961f9c20c82ed186a) (q (ReplayFast.packedGroup 6 0x341a22bc0f50251067e224819e88a70dac017445180262b9a221c30507662b7427684eb1015110607687a4841710c452940918e9a212a03dc07b14be2d0c530407b8bc62e3c3fd90d31686294a00ec01f1c7600740488d2f00f507ee0e5870f03f504261058108885708640844429943600e41b88b7688471a1c07785bd08450a7e3d687b1053e0e441c78ad52361109e19e8390884b03bc0f4842383ba0a7446084fa88430d141f28fd305e21b743e3848488331a5c34a870309dd105619b86b0882710041df8011044a005409f8c9a881f04e42058c450281102e19c863d0d55101631d8cc687371bec1cd43bf8c6e1c5c1df43fd8d560cdc03b43fb8c96194c315828705dd0f9e2e083c8845f2eac5b1822f0ca50f8e5d58b4107bf2a446f4403380663c3206ec139097e05cc19880dd078f0ce400d43bf867a1aaa1d7c3e506620e1619e836f86aa0e42118c31b06de039a077c0ef046105161a582e100361db43da8357078d04962e18125028a15f2170c34b07090a6e0a0838e83bf12b40ee40ef81de0a6a0d3c1df03f103be35a80ef1009059e0ac8714824f35a401141158bc21c8a07bc27f05c103be2de80a903f207a4104829b05760d2c3f386c10d86178c07b8d69004610c417e830506061f1434587050e06049c47588ef11aa223c07783bf02ce069a077c3df0faa0a9417c832d1042160c07780da81ef20fc475859d0b36048c34487c5085a10c424b80228153045435a87d901521edc14d40a9822a0f8c3ec81e90b7a0a6c3f382f101ee06840dc861103ae02a41f3847d06ca0e1c1bf821d03b2035c1d743e78366118c0e9862d0372075c21e802307ce0fb67dc81d887cf035c1f340f785361f9c17885bd022a1f640f4848118ba121421e84f503b20e2401180f703ae074c06b862d07cf0cfc47643e5868a0d4403b411587c604542b7828d022a0aec07b81d30006077458b816f12160d147df8fd3004635f40ec40f78ade1c4c07b829a822b0aec08a81d9082e0a6a08ac1150046101c14d411589ea0f8c17e833f10ea0a6c1ec87d916b215c42ec861d0c2e06e408a81d71d4a08721f1c7d90d6a0a6c3a487d90f6e1f9c2fd85f701ee0bc42ae84f509010f4e00a83c98ade0d5430e43bb827e0d5c1e8876b071d0ebe0eb856d03b90e16198839080270ab40094359870a0d621d6c141003505160a288d086b30d6403b402192062b4c0104347881a3b7c5c880e506860d1c1c089ee874b0cb4456862715ba1a642478b388747150c3de43a18f9e466a1cfc8fd15da07721cec7af0f5a0d645ac42cb886207a45bf81d2832f0e440cb801a824f1c0c38286890b3e049c092878482cf1a2c0b385428497298435b8a5e846307a435b81e481870424061835e844318ec31c8309070645fc7eb803e814739b47a1405f8ee618ec10c89f8805f296451c837100be092c0178a5d05961c943bb894b128622ec4878b8b014501ae2f6806a8147308c40984c7030a3c9c05140078cba446c42f80070e7d017e0178a5d14b2132c51c824b005e297452c823114c1017602e822080b7017c02d434f8eba1e32077c1a301dd01d603a882e831f0d3c0c741ab870606aa00ec59500390e5e2ca8578803716e400d43918b66006a1c7c5b500350e2e873801a8283050400d43858bae006a1bec5a900350d9e2d7801a826704cc00d43618b5a006a09cc139003504fe09f801a86bb16c400d43598baa006a1abc5f100350d562f7801a86a3174c00d434b8ba2006a1a2c5cf00350cf6282801a867713dc00d43398a0e006a19bc4ff00350cc6412801a865f009c2af42218a361ff2040c5c10101016e02d82208657355c257402d805600b2077c5e501dd0c9e3b9883486430dac1f64255826a095218bc60f03c5070e0e18208831f0d540c7431386f22fe20d6c027035905b609a816c861f1f4421442f980561e2a177c0290edd0bb63bb81e285cf110c603400f8706003a102c317040900d63b1803485cb0dfc22942dd872632da101c20304110b3675181d2833b18840f440e781ce0872017c3651ace28e41b88a13042600bc07a8935033a06547eb842d08921dac09a82dd14c2186c33b82cd0d450b762168d4d171e297c7f7801a805f0d946b38a39042600bc52f82dd05be29843bb8945122a2d0c3de87bb003610b42ef8d0d1aa20d643b58fa109ce0c3216fc463058d0b761b286f1058e3792017c36506e2284c10987730eee25144a18b8b005e29241888d511bfe3f5c41a8d211a023b842698ae922fd00be10983a900fe29940948d0d06b204d40758ffd1e12256400d84c10ba200bc3f842d58b6e006a168c5bb00350b365c788f900350b261058358858f19dc0c68bd1093e1da412a42c5948e078c1b58a648007000c72a411580060452161c0030cdd0aee0018e928567000c82542ab80060fea153c00318ed0a760018a948537000c2d342978006474a147c00320f90a36001914c84f3000c3fb4271800641da134c0032135097e001914284b3000c833424d8006300a121c0030485092e0018dfa8477000c4dd423380061f6a10ec00314650826001899c83f3000c53141e980062a1a0f2c0031515078e0018a8e83bb000c53741db8006164a0ecc0031489075e0018a1e83a7000c54041cb80061a120e4c0030d05070e01588dc816f166c2d08181016d) (ReplayFast.packedGroup 6 0xbf41a582090d0e1e5c35a8aa519d218ac31481a103ee03441de817b0f79068601181d905fa33a4314862b07b607bc0d083290b021ef462389b111a20e6c58a8865177906860a3802303b20bf41048e4103ae06d40d0856511b203240688173077a048c3ff826900923bbc44641a1835a1c54701405d80ba1fb20c9c101004618dc0fc8193083e107412381f28327064c0e581790662086401a419393f605e40fa833082f7311c1cd4101971e00de31b834b046e07c41ab83551f4e07cc00a8411027209cc56986b306720c62007c019001e296453089850f2e00dc0808a49087205ec3bb8ed5096e252c62489451682307c2be8993074e43cc17a88c30b9a02646ba417b887229843bb8943130a1ee41cd810397163af42c58a9d0cc2040a080c0370eee250c5c5894b121e05ec3dd85df020105ee1d48a610df21bec08c87e48203264c6e6823714b900de25b8a610eee250c5c5894511162eac4c28687183e2e3c54e90f30f7a1efc4348de70df60e6c2ef82f510ca08dc04c824b1491003e01b800f003210cc2188435085a1ddc4a2894b16823124080817b1302064c525417b92862e2c4a5890f02f606844c48993069607c45348625160618bc18382d31476114c0828a9285a70c4420683470dd63b720d0c94517562d044a58c49034107c638c8717023a07c20d0c4b705a61eec2ef823712ca064e25b82e082f7310c4c9831103423f3431e817b075e05041ab819285a72d8405987bb21e6179c17a82d301321cc2170cc1f21e60bd4166c0990e8504761ab801482031ddc4a18b8b128a22a45a08bab0de21bdc37c87b907360bd408088ad05c204744c082cd14950b86311863712ca29a425b8c2d21e6026208ec42d0d0e068408e80b30f1e11042c5411d8622310c25982e10d56139c2d1811d15390b863438aa515760f44091808b1fe2168a166c4b7153a43cc727809905c100de01b87bc846f0d2c31b81f11f4e05ea0f8c7190e2e005409f82d5066e1a747de40558132159c1698738806f00640078c470eee252c45d894516822eac37d86f90dee1bc4343879707360c1c461880100aa00dc1ba837706d601240f884b709ca1c9c2b28d57185a37f44d3844b019e2e3c2e641f194d228a451d80639fee3fcc0cc8128806f219417a8777129e1fe44a1894511162d045d58203171e3c0c04c8037149619841ee8063097209845ba82370c9500de4618849129e1fe44a58c49128a2eac4eb8037185a37a42e6862b1e7e159446981f080ab0d0c1ba8377171e0c441a581a10c6e2864166805514590d0e17a8777129e1fe44a28b411756080c5c78f03034202643118637185a29a2170c44b185907ce55283fc83433e9c188817b06ae0d5400a8273088e30120bdc34b05c20cdc19c8fbb00ee0a6c09c84be801f07cc1058a5314da00643bb8945096e31c4378817b06ca0dd41bb836b14622874521800f171e1b7c19b85530c461aaa0bdc01903e6294c1058a6d0eee2e74638894f0ff225144458b41175612dc3df86870f2e2e3c7818b5d0bda2a741a5817b01921d74312807b05520abc22f8459078606841ec812302e63b720f9c019068610b421a843306220d347e6877b1296250c45d8b8b03e60c4453684b7072d11463dd8b070a8a3e221cbc797098e2d744c990f3057e23d42e6850d1f7611c403b41f38f7229b434381f3184601ea1a1c019069a1ddc1a187bc869b0c441ba837706d628c450e8a43081a003c2ec8e7c86871bc44a787f9128a2d045d58a6d096e1a1c3cb8b8f1e062d741a5817b0c4a1efc53f85df05c20ce47708c7905350b8657482e082f729b44cc8c83130646bc79f873480f705ec3854019803201ec5358a8514a2434c0f48a5f0eee25144458bab132a09e625b8b9d1362311c8798b7501060cb417a809910d6092e6f48c2d0cae08de3ae8e9d089506261a587b480f7006403d818903f231cc01141898eee25145d587b3135501ee00c879703ca29b43bb84b70c4e25145d5898318961b0c4cc81e500f609e4879871480eb0f447e083550e9a0b5200ec4a909da130c40b401987521e5c03a8777128a2eac5a08189081a0c2c00e8ce7003207841a08f4d01923c1c4f58527070611fa00cc64d190600620c4c0750eee25145d5818908a6250c5d78b41046e2d840fd875d0c4e02cc2f18afb14be0a540b08dd9054107ee3bb894b1892251448a8bab03f6365400c8c83064a2a7211bc777128a2eac0c48453175e08dc3ae86271636297c5358a85008a00da11bc777129631244a28915175e2eac0fd824b0032320c25b8029051209e428f817582ea1c520fdc64d03de079c4c180bf185a29aa05fcc6d1a9a1bd411b818708a101d60fc80ef03d2077415d81e5053a1ecc3948c1f18da09e44828bab114617b40ac8b5112561d0a00ec777128a2d0400e87e706963c1c0648b811df90076185840d0f6a149c03a8383044212041a190c1003a0e5c05f40758ee6149c20687b506160d1c23f83431e9a01d41c0834d03f51206185838304420d04860833100be07d40e5447f937a039471d429b86620a6a23dc6f109820632082c2ff020911ce529898b150911be4548cd908de053a004c009091e053a238c13907a111be27683bc881f103c09f83ee88db178c88a4143948228ec0a18a3e88d7243454944678bc61b5a232c02f06ee))) (q (ReplayFast.packedGroup 6 0x3eb2037c0b30e3a07cc1b882a1142a01bc133425f84be290214fc1b3088a120a142c0050f9e0e743728b7306b22ffa141c4b70851090612080048503040c1eb427d89ea156213dc005087a226a12fc3711435096e21787e4805b25145d586b70e3a00b20fdc33905a100e653580391bf907c66168a4a83a3112c32541cfa2ea039a09bce51056204da0e3c1c70b0107365078a23190e28ea0e3c7ed01a2163a00cca411c3e30ec3538731050200620c1c77d1f02251202ec5e313262e3c1d5815d056a151c0c1807a8027027400287d100260d940b58057038e07343bb894b117625145a08bab16c201720e6c777128a24545208e1f146e1af46a683b315cd071e00287d106ca05ac5218a8508e6189c47e88d114da12dc5554013800a01b400941a78ee60e1c1099009170e0b9c19384f51272109a009c057034e015c3bd894517562ebc013894b11762d04009805d838e1af46ca8a6b096e275c54e8c3f21e603442c7805c838f1d7417e81fa80271dec4a18b8b128a24545208e1f18761a9c35e8d4d15ce074443481bf076609f400941a79486069c04e8a84834f189c536877d096e064e0458944813b01b40024057800a015c04e4161950a189c595864a82171dec4a28b4103e62eac0a48cd91b2a0c0417c810a82931d743bd8945175e2d04059816119b218a4091c1ad02920cca07fcbab0e3a2d043138cd911560c0417c8581064a40da062c3ff056e404a05fc4cd08aa0ee412d8701118a1a6205ec6270d8607ac32640898d863cfc326402f886a10cc0a540278056009c0148f1912f900b64a58c49128a245405f4005800a00b401780bd03263ee40ec802303a618946be88df03be07c2017c02d03d2001407781f90412064c011802f03a6000c04481dd0c5a355425b89250c960c142e181cf11f902260f48003084603bc7dc81d905fa074c3168431107e223448b87c5212a1a4c2ef812309ce0b52017c02d0326008c0f48089018a00b400285e305fa07e4218802f138a1f1423d821c818b00b41f68004811300b4011802d000a0aec7dc81d9038e069c10e402f8c4e069a016c0051f72097c6b4802d14ba292451c802f01fd00b6002802d04be35a47dc86870e4a1ddc4a2894f175e222c3fc81f101fa03144978ca5065a2194044843108ce0bf41ed8bbd187102265a08fb90f9a28dc0448cd901660732062d109149e28fc33187bd05520312134c0b50f49097e00280bd0059096618082f905c6193a129c6b516e6192c0a382f884a307b4313877d1efe251417f830117562d0438e864f03e60be20b1c77d16ba25142de8baf1ce21eda016c19302c600b423641f38b8638da0e6c5bd0fce3c1c2be827b096206b20b4c6b516e6193432581470789058e0c9802d000a1f341a58fb903e644542ef829f066220140e6801f16e6058c0b482d50792142a121c0d504a104663be89430cc22e743de894f0ff225145d586270e0a150c6ca8307065a0c141dc87d5096211648798bed050a0a62016c0051ad2094c0168a5f005e090a016c1191ad2195439282591ace2e3c218802d146d09663b9821304b22e3c21690d30c4e178c0ae8a9301d610ea12cc45308cd094e7dc8004849710e421b86270ef23dfc4a28303060a0ed445489150b46167474684430d1213b42e1804d18f9091e25b822c823335a47dc81c71ace046452f82439472292417e8f7e823335a40e38fb91ace0d2c3e687ad039a1ad41ec81190862090c51b41198232090e1218627079628ba121ccdf08d50466520897d023228da0e3c2130cee0d2c3e687ad038e1cec3a582270cda08de31c893a805b10cc21a802d04be178c4a18afb00f61eea016c627046e07b43bc8cdf128a1b0c3608bab175e336432784b1035a00b211bc627086625e454985e30ef60c044a2894315f611bc14a40bd8db21c3431b86ad0f9a022427180bc83e733f442b41f18f9a0d2c04441c78f9a0d2c3d887ad16e605a41e4861d06ae20c20d0c13f06ae0e3a0c9cd6900090626782825282f7117c141845a82970cb417a82a1013212e470841058c4a14ec4c989b1183e0bd4183814b121624ac3178105107a234443a8dd90599052e19688ad060e18945d58cd91156052c08284b11032192c28984f282cf14747a34145838e081a098c4b11015046631387770f7e36544a285ed0bd60c0c1828bab0c9631c425887051015040631481ac817f336405f40f785321c5402ac5e301ed00de2588301020a0be418381191e05006635386bd038202fa007c8cb00a90016007829d03ca07740fc8019000a10b4218802306223f343f382d303b200dc0e986f70c4a3734485808b97562d0445582e315d900de31b8773006e022c4c986f10d563b84080801681171dcc31b8311154a2aec68e83d1079e04c4045869f04e6005426986690203090c6a881ca800b003c0ee829d03ca08243cb800503a61bdc5c78dcd1d66242c36686cb168215f40b38580800b2e3c007801903ca0a7408080230326076412c800502f604040ec814503e204d43de86f1081505160bd81010c6e1dcc0d0876b026a3a4419c814482f705ec08081d906962a940b18773031207c40d041898ed60f1c09a417b83ba04040fc817b031107c60fc836506d23f5c686845703ad068601181f903b20f6c17e8e4103ae084c1c68fd708ae0d6a0bdc02303b2) (q (ReplayFast.packedGroup 6 0x40068071817201c431280a90eed01c64c88a69096e1ddc4dc89d7153a25142e480d116c6022c2c78070817300145388eab15061894045894505d902a64a28cd90eee25145b18dad1372365418082f9112611d2006c001001a28fa04ec7d905e60e1c14f8fad07de083c11c906480db01b43bb401d9cbe1efa006c005148e25f43bb8e2b128a252c4a18b4116c6243c5c591a910d21f8436a87451a51000600e81d90002027414e800503ba1c3434381e30412186c10e81ed017202a4064858103ee234446b88db0d6a1b543698b8b114a2b2443f8037098e2bb468c85c10bc61d74315859d0b360cd4722800c817300140f1820903f21a8409086b50b8200da054c61b00a21c343ec81b907122b1c08b80eb01ea0054054857d11a2235c5c58ac91e1237a435a8036815316f41f3409d803a076407782bb0152077404e825e815300740ec8001015208741c6821305be0b1c3fa8934815300140ee82bb01de078c0f6897b04be0c8c7214079800a2ebc5a08bab14e23aac66c8005146a43440898dcb15da1f7c68c8dd30a3e0a2c0d640398ef6250c5c58869035d007603c80a9007200743be894500fe000430d877d128a2d045b08bab0e1a03ec0d480370d6a300469d81b506a20f6406e8a4b1cca37a2054c0790072007400289a10d0e1c9430d8a3521a21df44a28bab16822ebc538897b15da37a406c8d3702ce0a2c39a4079803a00043bb89451286186c03c40a787f61e7203cc00512fa03ec52381a9144601e41b28d670fb206e451d8ac7153a275c06485bd0dce0f248934079800a291c5a08b8b10d22d8c8d4897d01f606a45d58005148e25f43868a3b096e2a744eb80c90b7a00dc35a8c010f3a194c0da83d903d603740b981af21f204cc15187d907a500de1df840b09aa04d463c8331133d007600e8039006d01b60d48944807300e42294037806e016400e800100da0e34109807905be34ec49a844921f101b602c877d128a2eac3204037800a007440f8005006e0b1401cc079046100de0028eab14e2064c3be401d8eee25145d5801c803f0e4419c829a803b28ec0028a4700b2388c6164001800a0074000820903f2078c0ec81d707e21ccc1b480d70046007c35a80ef0c361c348aa821d02a2323c198887d16a23d0200fc0d706d20fc454f89b312b60bfc18088d510f230bc61f89970b960be2000c03900da11943bd894516c62d040008dad00b22a7c5098a5f187e189c00f4001800a11943bd8945129a2e94000894f0ff2250c5c58baf16822a2440f8a2114ca3b5c8758afb1156035c66c8997097200dc07b84331e0501b600284650ef625345d28001128625145b18a471472290457e8c4715f604f200ec01d03b201b403cc7d905e60e1c14f82de80db075c06b821d06da25ec0ee401d803a00e630d870d0072001468f89b9039e1ddc4a68ba50002250c5c5894b16de25145b18b41017636b402981ed053221a457d91bf05e900e60028777129622ec4a28b631682347c0e78a0f1476288c0e68eff008e46a425b84c109862c144ac804d231d0076002844d009e015c68f801d00b21ddc4a28b41039e34ec1fc80ff0071015e17986771819007e5498abf05fe0c0417c401d800a291c7118a4100b200145238a0f12fa073c3bc8abf156a34ec7bc8945128602e45d582990d7204345f640138c5a2a4a002c057000a01b400e801303b20aec00981e5003e08740f48b3111fa244c3948ae704ae007c10e8b3111fa382c19f82fb04f6008a00ec00500da007415d807903b1027618f88a280f3007c10e812703da0cfc1cf401d850a007c00280790372007451780e71446189c1c4830f0efa2a4c235894506020e845d58168803b35a400287d1003e00745208a51046207b453584b70efa058c4a286b51756186200ec00500f206e43e8801f013a0d941188ac7061e25f451b8a3b096e050c2f18773024a00746b88d54803b12dc0028627037203ec3e882fb06060c1467a80150ade18742aa80a711fa24145a8801d0b02045429140a78c4e001405e8c4b0c9e094c0268859090e382204ec2510ef225145a08bab129a189c51b8c4b1efe0c1451d84b715da15f400e85c3009901e600f81cf00f228bc3138a931ad2243203cc01f039e35a403c8a4114a2286c0f682fd0efa2b3c64e4079803e073c03c8251141d01e63928078811f178c1258b8e80f3007c0e78779128a252c5d58b41175e22ec05e802704a228ec62584b7008e3d4c121858080df1c0c3dd401f803e00140b582f3070e01e404e808f19ce0a140878a4f14d2178c0b7814301520bf4053806e82df05bc002410f803e02740b5808f000a339c1c3810f014e1bf423c81f302df105c743410f803e02740b5808f000a0a146738079070e178c0b78a4b1f7202a6179814305fa01bc0bf87c4811f00141c382f30cee00143e7808f16b21b8c29587ac811f00143e7841a80f300141c38407087a3c5a00fc16b000a0bcc3e7821f070e01e40e9824d011e043c12a82df003e11147d7847c80f300140b5807903d202a437e824082d7004c04e80ef03ca05ac0e981e90de6090675981dc82d7004c12081d9000a1f441c3816b00460bf404e80ef0576097e14e8ce883e729041418a6a80df339c455883d116e242c4a288fd11a21df44b2825f0e4a087c0378a3b147e2bb462081e10402) (ReplayFast.packedGroup 6 0x3b3c01c4191949e26043128779128a252c5d58b4116c6243c04886e903ed055e1048f4302ae3d02043c3e10ef21b844a2894f010e17245b187f91cce1fec638819110b61162117c5c11e8219840668176844f000407087d906fe0a7c35a805907de1d5a104c31b000107ce19881a083df1fa44d8803882ab3b540f582f482a7100c6994137887222f200ec77b129a2e944a58b6f128a2d8c0f98047003a054c3cf815502b20c4a00ecc1f008e07bc00e82a112962dbc1cd832d026e1ef200ec77b129a2e942f6801c83ef46a401c41f38da20b5c3ce82871ac107be3678565195a146c88941ed9ed202020d0c1a1070a00520f5c5ed1b6d022e04583eb136d079e5278f3b1495067e18a801506ae06c407a819e83c703640298135169e04120ecc01509a60c9a0e7c43d195100160028da0839b00142d241c7800a42c20e1c00522d106d60028806835b001414841a9800a09aa079c00501e5064e002914e831300146e4417f800a098a0bac00520a505ce00288a682df0014479416b800a3aba0b4c0051d55058e002881e82bf00143aa4151800a0c5a0a6c0052145052e0028642829300146d74143800a140209ac005211d04ce00282ec824f00141384123800a4362090c00520b50456002906a8227001486a410f800a2682085c005046504160028a88820300140f140ff800a2992074c005144103760028a8c81b3001454140d7800a28d2068c00514ad02a636a824e814f0cf41684097834202e41c7801b0bbe0d5419c87bf002a0c6404b409d8ef2252c48786e9128a3c8c3128bab16c602444a787f9013a3dcc21a808702be05ea04ec62523aa1ba411f808307ea21c44908c3081231b543ce82870c99022e5b18e670c4a475479187e107aa22f200cc01914d101fe12d8b8e80f70c14434845505820cb469588c9077a13cc2494079800a1c94544905b04d60c346368d4d055a15047c881871081014e0028a70808b0efc34840378342118c33b8773044e063420286391dc20eb2013c70d006d00965c585e313262bec434827f00f500665c58b8f132621a426382b500f500060028001003209c40128027000a00640f1800103ca1b240ec81f9051e2a8414e895b0aea23545484027800a00640f1800103ca1b240ec802712b6240446a81dd053a0f7a013c00503c61b243c48044804b001400c81e30002079436481d90412009c44e892b004a07e41478aa11c86256c0f381ef1202235402989b1032200b2029c0530b96036407f8583060212c41de4053829a0a8419584b901a2160a012c019000200940f2402d865a0e6c5838dea804b00140f181d90d9200b4104804512b6235443c802500460a9c57880530e3e15f2012c0051202078c0188025043a0f6473740538b96172443c88d512021b245788a0b0e3e071c2944045800a078c3648ebb0f3a008c1ec843d0622009403883cf11fa07a412b89131e5500b62e087890e36256c48088d500a615f4258871f1be219341fb862b0359009e002801903c600040f281d904122d8c5df86c90f360f345d58baf168203741a781c6804b00140f1803100e208748cb81e8803300040138019000a36d42298779128a252c5d08bab121e2594012802d1352229a016cb631b5a298453f8f230c4a47543544025800a36d42298779128a2eac4b28dc9151a2a0c03c8c71005a041200cc02700320094229809c804b00640028001004e114c5468a650ef225145d58baf0642252c45d89a100fe29c40228c2d0292009203fc0050002009c2298779128a2eac5328a8d175e0c8436580050ef2251466c8baf16822684085817501d100660028001004e291c5218a390d9200641ba8a3b0eee12dc4eb894521e617245d58b63014d00660028a470002290c3648027152e1de42e0894512962d8c48a8c49201e1e7451b83d9003201c68aa83311a3a09d40488fc0803300645214027804e01c40544079800a1de44a28bab12ca252c4878baf1b922a3454187bd127a1eec72586e9030e15140a58ddb0fc9009e0548001004e08c40188777128a01e403f8e2d1d7208ba03cc0050eee25145388eab151a0f8c54e808b19b21b2c3668100804f02a400280010ef225145d58baf004e250c5c58b41013a29c47558a8d00f200342c0808b15f621a476a80d1052502b63bd894b189225145a0894315f606246c9803881530014000844d148e25f452186c914761ddc25b8c1d128a250c2e485cb17562d045b1888b17161a6c6168dfd1bd21e743158629050e0fec15082990d7201344318ed5015e02b4130858b10ba126432c409d8ef625145a08baf16c636b4054875d013902a6054877a813b18ac314805302450036002803114ad0006006800103a618940ec81dd053a027455b81d3000a1c9410481e30c4a022c65880ff107a33a44fb88b71216172447e86d501a225c457681e701ad0276312809d063a0c7c5a5409d800a1894045890b12e222dc17e802303c60824392810f12f6228c2c08b4b043a1ad407786d50da623540f086a903f210f4132809c821f001418082ff0c4a078c10480d9064a0c8c3f18da90b92256c6d680d6821b17242ab40ff87f2172c06c8e0281cf2ce46208b7f0562115206ecbab16822d8c66c88ab1b5a0f3412c40d780ca0a6446783b10ad212ac26284de817717040e1806c817304e4600840e801b)))) (q (q (ReplayFast.packedGroup 6 0x4be8d4823e822f087c01980fb022e08243bb894516822d844a1888b16c6293c5348a5d22120f846388e671dfe2bec8d48c4719b6198409782af1b75045e3bb894516822d844a5890f02c2045a065cc47019505865b18afd16822d840afd1a9024b311c11f411794b208243bb894b121e25144458b6316822eac524862515da3bfc7338ecf12e208fc3f583d5001606fc3df81810cb1044e50c837714b9022e07f837501ad01ee03d8d948067082400b83650116043c06c80d1022603a41bc80d70c4a014c0b481c3006612b42f188df1582325c0928bab0b7e0c0c3f5403380020bcc3ec829f01c203a402980d90c4a043c03980bf020a04d40f180331b3e0d4c48586c30bbe0c141818b41051a16f40bb40bf87de30043ab40338c4a045c2f585ed0066242c5e580f104023eb40f08e0115d60c1418188fd122602fa019cbab159600ca08bc625199e133c266803311be242c2c580f11a261f12019cbab122a22ac3258693060a0c0c01941138116036400b836501a2014c09b81c3095a178c46f88e317562d0445d890f1bea26bc08980d700a603640a6822302bd044e104805301b2043c10f81690c4a04943f5408b8002005c3bb8943128a0c24089872506ca022c1184113822e005c1b2877700ee000407087d90392089c0894077800204dc03983090fb20bac178811d07ca01dc15581b308ee005419d895f05a904de00080e10fb206e4563811d0c3a0d141f28fd305e21e9a08ec3550239022e0f38777128a252c5d58b63121e25940454117822e000417982270fb21ddc4a28b630f3a0f645c0825c822f0004179822701c21f643bb894516c61e6c3ce85bd07b20a3408b825c822725145b1879d07b2044a08bc35509e9044e3ac87f508f9040e733823e81cf0b441c88165184d015e0dc8117019205aa00bc01701a2015c06e80530ef2250c76a80e71f8a04dc196810f0bc6040a073c0e7002e015c06e80530ef2251448a888b1756034408780790d0e046407f811304f10466000830916822eac1bf80410d6a37a443b8dfc811f245406e810502c606a46a683b31155015e00b80d100ae03fc08980530ef2253c3fc894b16de25145d58725021e311c54e80c9011e04146258118811f000400b80ff188e034463880530226039c32a868700c6198c06b82cf1bee3b2422c81e1008e0f6411a80e880af005c06880e702c20004029816921e61df44a28b4102d612cc4a588bb1756250c392810f0caa0c2402b8221200a035c047802480af05a40298725021e03a402780cd00ae035c11688cb119a163c0e882a105122bb20b0c77d128a05a400087d916820dfc0f784210b7a0d140d685851fa6279a060c29907aa0e8a01dcb631d9d005e00b8779128a07c400b8059195a170401d80170ef225145b18943036e2eac22680c107d201645a08cad0b7a056c1ec80e70416072c0b080010ee60c241bf805f0422069a119c00106fe0c2402f83310ee62ccc81d8c5f071e0d5c11941a780020dfc18487dd06823c4406481e11666319c0d3421180020dfc184805f06621dcc01f827d09760dba105c001043e046c12287bc8237082402c811b1dfe093201dc01700762d6c0f8c05917562d8c3ce8cf303e20f8427d8a5883e3189c0f8403b802e039c01d85c1002e039c01d81fb8b7a07be000830906fe0384146835706aa11720d3c001061229ac50d82b9145d030602c8d5710221e740ad8a510c4e021e8d7813080bb03045254017810e039c3bc894516c6005c3438655033625145a08b61010a0172043c0e70e4a005c343865500b9005e0fd8779128a2d8c00b8b4116c2021c5248a5315fa07ba043c779128a2d045b08b632246021c872879d1d9a3b540ad8038810f1b24530820b010d065e716824e80c7018c000401783f61de44a28b6301ce084435a879d0f360f642de81a70396000431b877306120dfc02f833104de0d240cb869d002d069e00081fb0ef225145b182110d6a1e6c2de879d07b2039c1c9804300fa069a127c2090f361e740ad8a5314962efc126c4b707f5069e00083091fee11140d3424b81ca0b720fdc725049607ec3bc894512962eac5a08b6311762d8412686b518021e7400083d9028e093c52581f1144a1bac77f8dfd1bd218a44308a10849f00041ec83e107d2296451384b71dfe37f46f48065019207844678349045a0e0c509424d804e039a125c211048701cc60042118082039a0fdc61b01cd0106000837f061201041df827c82f305e40004161950a05847bf8661060a0be20cdce2d0f1101f6000833103ea0842020c00106fe0c243b983bf09ea0b9403e903b18be086400a83310082066c0fd423d8ee610aa0d9c7d903660d5c1554239800246745284233927208f204dc09b000107de0008381021106de3bc8b6520f106464cc806c8263082404886b88127466430e406981260d5403482d480e700043ec837f00e606dc1a88873079213d2073c0e7026207dc4c88a4f14ba442404341318322039e06c862501a2043c3be89451296250c5d588ab171601ee3308625121e4754182886909ba1294073813100f50646000837f032207dc4c8877b156a25144a18b6315f6399c76781eb07aa00e40528b8f0f7e1ef43828a7f0bbe29f43ec80e108420a32118d19d003107de3bc8945175618945b1809112ca252c48781910dd2) (q (ReplayFast.packedGroup 6 0x29e1cc8000813729f457d80f880f7003403d809b01ae022c3bc894512862eac5a0805302d22e2c00680ff01f6029c07e816b15f62e3c2f18f090866393c39f40a7801a03fc4eb90f3021e005c2de8097020a312c05e80f68137023c000838300671ddc4a28b4116c2250c5b18bab002e00cc2de809700b21e740ad85c9000208241ec8b8b002e0ea40ea81e1050e0d2435c80c91bfa29ac57d8869027900fe019809b007d00ce3bb894516c600cc00b409b8eee25145d580170b7a025c02c8ce7185900fe3bb894516c6005c04d8033a25620441ec80b9007e0c541988032813708243bb8945175625944a5890f16c6005c1d485bd012e0164673848d02b61724048809b0d720494089409b841201642468ce70eee25145d589651286252c4878b63002e0ea463e864b0122060c25886b9054a07041db8249016a2bec623885d047e134204bc03f0662025a03dc01700f6029c3bb89431716026c2f18122814f01ec047c0fb017501ee03d87771296243c00b801b0136078a00dc001061623ec05c803f07ca0cc400d81a1066e205203dc017043e01ec047809b80020e6433b8d511fe608840c7408f841201642468777128a2d8c408815b1756339c0868c7d012230b41778a6b14d2070449b407b800223ec05c8043075e067a01fc001017200fa021c00103ea081201fc275097e18fc74f86db082900ce00080170172326c21684490f7e00542ef80a6801b0004006812d002d003600080170086014c0b48033072a10041d48777128a252c5d58b41121e048401f816b01920d240f0800d029900fe029803f01b206246e6406b96822d8c0ab4043806603ec02181910b823072021c2090066005c22683a90eee25145d58b630086016440890791aae172c2e486b900930a1c0ea40438066005c3bb8943171625145b18b410372087c01f816f2352026c40980eb000246e41a2800108021fbc3e18763034100fe00084010086104a019c001002e04b40008017072a100410a4017802e00cc01f8049011601a40358777040625144a18b631716031a035c049007e005c5248375144901a653083751461019e045817306ea09da02fc17306ee05fa024c001007e00cc03d8ff7085a1ddc4a28bab1682222c5b0804901a203fc02980dd0f7a064c13c40498eee251401f806303e100fe00080490066005c1b2803f00d6021418487730eee251402f823d0662030403480670eee25145a08b6116c614dc0614069943a0de4518405f80661ddc4a28b631682250c0cd8e6716c208bc036403f800201ec00b8365061209f429b8049007e195407d803300be043c06880dd026625144a18b8b011e3b540f580410bc6034c3c7404180820cf405081c7029201a41d7405f81f61ddc4a28b4116c201b4000803300921ddc4a28b4116c22d8c03d801706ca0c2413e85370396017c19880ab0182030e0f580a481830004184801706ca05e411c40ab80661ddc4a28b4116c2250c5c58b6314a629b47678eff1cce21a406081191509028638b833d12a102160358c6906f209da024c00100f600cc7fb842d0eee25145d5804902d2014c0908b8f023101260008049002e0d9403d877300661ddc4a28bab128604247fb8445061240247c680ab0426030c5a08b61043e2d8c0cb80eb085a02343df85df0142021402b881120f2172c10540a196c22e2c5368e671dfe19847678ca110110126000820900f6023429b8ff7085a084c3b9821f089a00cc00b80fb04420dec44088871006012406580a101a1032e0198777128a2d8c5d5819701431ddc4a588bb0f7a1bc433984c102aa3864536409b84121ddc4a28b63175629fc5df84b70d920fec246407b806607343bb89451296250c5d58b8b12ca026c06c862500f5026e3bb894b121e25145b18b41128646a45d5896516c62bec0f580a5020629fa02bc001070a0cf41a8834504960b42019c001002e015c1b2803300ba05c4045822101f60c243b9805101761ddc4a281f10e1a02542ac8129036203d40d5835f0dce300410c840b01bd025600083090f060d5419e835b1f9e039a02ec001061219dc1098ff71fe61e0c6c48199094208847c740578066005c04d805700d61ddc4a2894316822d8c5b0809501760174733822e812b07bc06580a080af0004019801706ca026c07087d906121dcc07d822104fa06e409b80510e2602ec02985e3012a237c2c48f09098203ac3348c790ce6015c37388d701c6037c56480f31802140c60a8664812b00040b4801706ca04dc184827d0e26025404d805101c22d0402b85810afa03242de828d127231e484940f381e6058c61640d38eee1efc14089428197090c020409b80020c243b986770426401417980d3031a026c234823680d7035c1bc80e8806700cc00b806b0116005c0b8811301f61c943bb894b117638ac08b8375125e032c5144117802e044c3bb89431c562e2c4a5890f117625144458b631682080c0b880fb0e4a292451384a503d601b48d48083057e0cb4435883b14b2132c4098eff0a2a1cfc0be82a104520c141f4865d0f3a1a341e04113945a0dd452e406b8066005c10f811301b203fc1bb805303861ddc715806b10ba18944a58007921e001a089c033002e045c0898777128a252c4878b4116c22d8c00b815f06ee292473381eb025d057e5a08b6116c628445098e6702bd) (ReplayFast.packedGroup 6 0xb6061833104ea12fc68e835d1096089200ec017018600343b980e3042d000600e800900161ddc4a28b6302160002015c5bd034100a631b80d10182083433e4001801a005c06880b50ee603e407b81f718be11247c690ef005241e41ec800101a500a6109801701a21dcc00680b501ee11246ff80150c6e0c9c8a981db0a9a06ea00ec0090062005a00dc42d01ed002e02b8777128a2d8c40885c100ae01642468777128a2d8c408815b1756355c4a588bb122a006c3928017075200742e4800b07e60a8414c88cd10c612f4006802900562fb47868f9100dd00ae00680170752075401486270d2e2b840df8c288053286c517824714d5007605a80328017289c0058a5e8037015c02c848d0eee25145b1881102b62eac6ab844d002e0ea42e480490205002e05e81028013002c00b83a900120164673801b003a06dc656877902b625144a58bab16c62454624890f12ca024432591af0542040c14c84bd20b2443c85c80391f2210d42198ae1005a2a1200ec00d0109006e00e800919ce0164005800d005605c400d877d195a34ec63e8945129617142e383f30052243c14c80398086015453e402b803a11340048ce700b2005c1d48777091a25145d58b6312ca20442e285c702610076015800b007d006e005800d02e21df44a28bab12ca2d8c6738059002e0ea4656806b0919002600d800d00ae05fc343800b005605c40b98779128a250c4548b8b085e005c1d48b8f1e12178c6958afb086603b414a8009029e22b427880610b8a04aa00dc00d00ae002c00d817102e600340bf800b0eee25145a08b6323522eac4b2803914fe28b45e3801d015900e63bb894516822d8c8d4892f15fa00e200dc0570016003400b80690186021400d85bd03420cc468e84bf085a0d743de86f115d1015e3438019002e012e05c809707ca031c1369164808703f411f402b8016005c06181cf13de046200cc5c1002e0ea43bb8067225623744a283f507e600ac5a08b6311523d043cd851d00ca0af4464883b1e42122c0f6400b843e003402b800b00b2339c00c872500be05cc3bc81b7195a23fc1fa83f31286172408981c1107900660058ce700b2015c10f800d0eee12344a28bab16c624544b2881102b601e42e085c907e6019446480190c9612c463e819d083206fc08940198016087c3bb89451756259403c8b6312860274623809a8017015c006800b00be006c2e0801880371ddc4a28b63168246a45d589651286252c487801707521e6c895816701e60a2c6238afb0cd600e45c681088033005c0218331016a16f400f85df03420574223820f1a21002e02b86870e4a006c3bb8945175625944a5890f11522d8c5a08943002e0ea402585c11e823d0c00c806d0fd20fcc2be879b019a14741978065057a002c4d78de3119220ec040854509e202da02bc44d00ae01e66738059002e0ea43bb848d128a2eac5b18965102201ae2e5808680af005c034800d01761134068806700fa068408e83e500ae08940a940678eee25145b185c100ce1e6a034c43f04e604b2033c5c1002e0ea43bb912b11ba2514145802b0a3a01aa025c7771296250c4878b8b001a005c1d48a1314ba3294374807e8037006c00b400d8156019c006807b002e034402585e300d21efc002808b085a1dcc6c2815c8097019c047807b01ba003407f80fb026625144a5894315f62eac5a0891518922dbc48780791362311c18382bf10021bfc47a80a70116035c0a582db11a6050c7828da70096275c6fe81590b99029e055801701a2087c02180a70ee6084c0628dff03b205b2053c08f00ce01ec0c480d901e234a40de820680d3019c03d85e300d20012047c06700f6037400680ff021e04cc4a18afb188e26c417a809902d243ca033c08f00cd01a659680f680cf005c0338773018a01ec0228069014e080c3bb848d128a250c5a08b6317162bec7738bbf10d20454006877712862e2c434894516c62efc2468b411dce2bec4a58c491756005c1d48a2702062b4416b8ead0cce1bec41c4069814e003403d80fb14c228c403489990eee32b455a848d128a250c4a785cb07e62d8c57d87f900720af43358c47059e0322053c067002e087c03d80f7085a111c2248777008a25142468bab16822d8c3cd85bd02b6029c08d87bc814f010c0f940678406029c006807b0eee25145b18bbf00ce12345a08ee712862e2c8708afb10d204564d8813a814f019c006807b14c2266453f8777091a25144a583f307ea243c0924067814e003403d82030eee438403389451296250c5b1890f15f61fa462381090da226c40d7410994fe1b543f040c9908a2eda053c07b022a1ad404780a7002e1ddc4a28b41021216f41a283e50afe03ac064812e8213010c19881a1003e37fc18a827306ce1d8435840458d6a011408a40c588920422010c20901890006010800082ab104c000414d884200020a4c221000104f612e800081c30384000412f90a20002096c8850001048e10487ea823319fc00040df81be0002046c08d0001045e0d580008227082417741098dda0002081c2090d7103e67f9800081ef3fdc00040f3841214ba075ce9f0001039e779800081c70dfc00040db86120002069c3490001034618580008197082406d40c788120002061c401000103060fa800081770e4c00040b587020002055c3830001))) (q (ReplayFast.packedGroup 6 0x16000800f000e0024005821d05b600141a280130de217f449483d90775004e0078005068a034431b8c05188609cc0f9400d8002080c00480070d92002c10e86870046077414e80130b821e24006895b12aa1d74314862b007a3b5448088d5162a179c2f48ad11bd2160c17a8083058602bc067829910d617e432b87b90785004e00180070002002410181dd0016072c14e80230d9208746108c1f1daa16f42e485cb002607e41f0811f0ff5004e001800f0c6e036c071804109ea09f4119400b8026002c0074013801e004c0148015001e000414b80f6802b003c31b80a1075d004e00780630006003c31b80410119003e0018001024d00360008009000e0a742e08c10800f000c00081e48007002400180070b821e6c4ad88d50012000400385c1053a15f2001c0090002000c14e86bf000e170432a87250afa009446840078002002400a81d7001e07e4392800d043a004c0f480ef03ba0a74212804709f617244828ac9161625747a98afd000e2332009c001001200540eb800f03f2003410e83730096008c0ee829d07c2011c58280170d6a300424480130aea051c4ad862911aa3bfc0264017804e000a006c0030cee084c00680b5006a013c08883e5006d005600080090406077414e80fb001e07e400a81e901de0aec21284fb19d2043445185cb159202c4065895d10462bf415e401580060524055877301b61c3430d804b012a01442ac812901ea06c408b86e706be300410c840b01bd003e000800301c61f6403980e100ee0a7c05f81fb0849003600180b500b9000e0008003001a074c4c9800103f2002400b8afd0e0e1c24007879b0f3e0fd400a400f8012080c2e385c50542003a00bc00112b62cdc0ef40158012080c054800f988e0cb2003c009040617242e582a0800700040e980070096000a003c001001a07e40118431171e0004003821d001a003a009c009214e1222007c009040600040e98625021a07e44978023001e1a1c00982b30ff62dc438385ed12b625744aa82c1107e1984464830508aa0b0c27984b10925004e00080090406074c312810d125e25242e582a10ff617b42f5832c800f000400481d3001a001c00981f90046003c05a807d0ff6177c14e804f03b600542de9070802b02d41c28391071e0ce48cc8c5f092a005c1748014802f02d40ca82c90715004e004800103f2008c1f08625014617047a1830506060acc3fd895b0e0e1c242f488d51e960b0a003c001001a07e401181d30002002407d821f0c4a0774265810d1c561fec2f680070606062c009803b1215001e312881d000e1632009c2030c4a048c5c2818a801f0004165400d8002074c00680010012178c2e08ac103b9003600081d3001a000e077800300020902006c0e3026e038403987d9029a06cc03b80be80130004080400581d603445ec83cf027246da000c00d000203a400b83a9001203fc60b894512962eac48a8c49000a041417b800f01ba05440c9812103520c3463682d90039003e000800d01d2002407f8c17128a2eac00281051896043c392800f01ae02f400c8013053100664ef8001001203fc00680e9182e001408282f7129622ec2a182f508a2014a009c00d0e4a003c00080d701d2002407f8c17129a2e941bb8e1d008e014a007c00f0002002407f800d01d2305c002810505ee25145d58c4b02c6253c3fc894d174a0ddc08780170752087c00d8b9d0f7e022400982f510da0a640d2817a8027043c0d1818523be0082007c001001203fc00680e9182e001408282f7128a2eac62581631296243c48a8377021e005c1d480d9036a04d462091d519762dfc24c818710ca003c05e844f038a03541d28add0b2e3242007c001001a03a400480ff182e00140b1894b121e03648ea810505ee32ec5bf81870106214c6208377028a004a002c001001203fc01580dd1362001407e8018800b000400680e9001203fc1bb8c17128a2eac4a58c49121e250c4a68ba50056001406e89b1129e1fe45a0810f003e035c16d8afb188e0bd4478802d0132234c78285cd13ae003a016c1a51dce118200fc637002e006c01487bd0f7e0cc437885df003e0f94063826d12a20df48b2400581ba03fc08780d9000a06243128be5179a47540ba805b005e069406a8587020d00ae3438001001a03a400480ff182e250c00b872500960094000800d01d2002407f8c17128a2d0400b804b0166250c07e86871716252c48788a90c4a1ba48ea82c11b2a232400b83a9171e09a4784401d837e158a004c01d001100667e282f5065a000400680e90eee25145a08bab021e05a40b590f3019a02640e840118c6e01a4068802d02aa068411583e501420892004c44d0012000406c8625002e0ea4002818902ea1ddc34781871296151448786e90fc900263ec80170186002400c400b80362e3a004c43d027900063bb894516c6004440885c100121ddc4a28b6300222044005907907b2000400b85bd001a1dcc00e80330ece0cc410c803918be0d844a0802b1f82154411d403981a201d2019c017003a1dcc2de800d01a200cc62f8039023a086c223836280730e44589802a80670344569811d071d00ae08580928033003400b9007039e038c07289ef01a5004634380190016005c0048011091a0f640384011802e002435a8045002204fc2248bd9228e0f64198802b2255) (q (ReplayFast.packedGroup 2 0x10f407380c30062073c80381ff13de05047ae8ed301a50026002800100460aec00180050002001c0048203001a002c3948c1f03d63534052895b12ba20fc48c83b30d290036002800103d1002e0028059001100160038009000200140fe81dc800b003c000800d002207e40028297001e1c5c19e8ae90029) (ReplayFast.packedGroup 1 0xc002800f000200240fc8729000e087461a80f6800f001c0068001053a33ba004c007001a2d0c00780030ee6038c004809f0432)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472160 : (runProg 6 (evenMask 217) (s2472160,get4 s2472160 0) p2472160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h42 h43 h44 h50 h52 h58 h59 h61 h63 h64 h91 h100 h107 h112 h114 h122 h125 h127 h191
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u106 := (R u42 Z2117 42)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2472160 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,Z4007,Z898,Z898⟩,Z1508,(R u112 Z2468 112)⟩,⟨⟨(R u7 Z296 7),Z3581,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1069 6),Z4155,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1637,(R (R Z2696 u100 100) u114 114)⟩,⟨⟨Z533,Z3778,Z533,Z533⟩,(R u57 Z1226 57),Z1889,Z2819⟩,⟨⟨(R u7 Z701 7),Z3911,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1403 91),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3083⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3415,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4030,Z952,Z952⟩,Z1528,(R u112 Z2487 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3617,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,(R u65 Z1684 65),Z2732⟩,⟨⟨Z579,Z3818,Z579,Z579⟩,Z1274,(R u70 Z1935 70),(R Z2857 u127 127)⟩,⟨⟨Z739,Z3935,Z739,Z739⟩,Z1419,(R (R Z2301 u41 41) u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3469,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z984,Z4058,Z984,Z984⟩,Z1563,(R Z2537 u114 114)⟩,⟨⟨(R u65 Z405 65),Z3661,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),Z1746,(R u50 Z2759 50)⟩,⟨⟨Z625,Z3854,Z625,Z625⟩,(R Z1317 u122 122),(R u7 Z1973 7),Z2891⟩,⟨⟨(R u1 Z800 1),(R Z3955 u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1453 u61 61),(R u42 Z2335 42),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3515,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1027 u5 5),Z4098,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1613 u64 64),Z2624⟩,⟨⟨Z453,Z3719,Z453,Z453⟩,Z1187,(R (R Z1823 u44 44) u52 52),Z2788⟩,⟨⟨(R u70 Z664 70),Z3879,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1373 91),Z2011,(R u121 Z2936 121)⟩,⟨⟨Z845,Z3981,Z845,Z845⟩,Z1485,(R u43 Z2393 43),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z924 u27 27),Z4011,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1512,(R u112 Z2472 112)⟩,⟨⟨(R u71 Z303 71),Z3589,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z4160,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1644 1),Z2703⟩,⟨⟨(R Z551 u44 44),Z3784,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 (R u91 Z1246 91) 121),(R Z1900 u69 69),(R u63 Z2824 63)⟩,⟨⟨Z709,(R Z3915 u100 100),Z709,Z709⟩,(R u91 Z1407 91),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3097⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3427,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z959,(R Z4036 u100 100),Z959,Z959⟩,Z1532,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3623,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1120 7),(R u42 Z1695 42),Z2745⟩,⟨⟨Z599,Z3826,Z599,Z599⟩,Z1283,(R u70 Z1944 70),Z2863⟩,⟨⟨(R Z763 u48 48),Z3941,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1428,Z2311,Z3200⟩⟩,⟨⟨⟨Z162,Z3489,Z162,Z162⟩,⟨Z995,Z4077,Z995,Z995⟩,(R u91 Z1572 91),(R u50 Z2560 50)⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,(R u71 Z1156 71),Z1752,(R u50 Z2764 50)⟩,⟨⟨(R u6 Z635 6),Z3861,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1321 u122 122),(R u7 Z1978 7),Z2898⟩,⟨⟨(R u1 Z808 1),Z3967,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1462,(R u42 Z2346 42),(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3522,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,(R Z4107 u100 100),Z1035,Z1035⟩,Z1617,Z2641⟩,⟨⟨(R Z473 u106 106),Z3735,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1196,Z1860,(R Z2801 u114 114)⟩,⟨⟨(R u70 Z673 70),Z3897,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1387,(R Z2035 u48 48),(R u121 Z2943 121)⟩,⟨⟨Z856,Z3987,Z856,Z856⟩,Z1490,(R u63 Z2398 63),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z4018,Z931,Z931⟩,Z1517,(R u112 Z2476 112)⟩,⟨⟨(R u71 Z311 71),Z3598,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),(R u1 Z1656 1),Z2713⟩,⟨⟨Z557,Z3791,Z557,Z557⟩,(R u121 (R u91 Z1255 91) 121),(R u6 Z1914 6),Z2836⟩,⟨⟨(R u71 Z721 71),Z3927,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u91 Z1411 91),(R u112 Z2268 112),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3437,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z972,Z4044,Z972,Z972⟩,(R u63 Z1538 63),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z376 1),Z3645,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),(R u50 (R u42 Z1701 42) 50),(R Z2751 u125 125)⟩,⟨⟨Z609,Z3830,Z609,Z609⟩,(R Z1292 u58 58),(R u70 Z1950 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u112 Z772 112),Z3945,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1436,Z2320,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3501,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1001,Z4085,Z1001,Z1001⟩,Z1589,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u42 Z431 42),Z3707,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1170,Z1769,Z2768⟩,⟨⟨(R u6 Z644 6),Z3866,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1356 91),(R u71 Z1994 71),Z2906⟩,⟨⟨(R u65 Z821 65),Z3971,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1477 u125 125),(R u112 Z2358 112),(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3550,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,(R Z4111 u100 100),Z1043,Z1043⟩,Z1623,Z2645⟩,⟨⟨(R Z495 u27 27),Z3742,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1204,(R Z1875 u5 5),Z2806⟩,⟨⟨(R u70 Z679 70),Z3901,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1391,(R u112 Z2051 112),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z866,(R Z3991 u100 100),Z866,Z866⟩,Z1494,(R u112 Z2412 112),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z939 91),Z4026,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1522,(R u112 Z2483 112)⟩,⟨⟨Z315,Z3611,Z315,Z315⟩,(R u70 Z1099 70),(R u65 Z1676 65),(R Z2726 u61 61)⟩,⟨⟨Z575,Z3806,Z575,Z575⟩,(R u121 Z1261 121),(R u6 Z1921 6),Z2845⟩,⟨⟨(R u71 Z729 71),Z3931,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1415,Z2280,Z3178⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3445,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z976 u52 52),Z4050,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u63 Z1550 63),(R u121 Z2528 121)⟩,⟨⟨(R Z391 u41 41),Z3654,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u71 Z1142 71),(R u50 (R u42 Z1710 42) 50),Z2755⟩,⟨⟨Z616,Z3837,Z616,Z616⟩,Z1296,(R u7 Z1962 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u112 Z784 112),Z3951,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1445,(R Z2327 u125 125),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3509,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1013,(R Z4090 u100 100),Z1013,Z1013⟩,(R Z1609 u64 64),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u42 Z440 42),Z3713,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1178,(R (R Z1797 u100 100) u107 107),Z2781⟩,⟨⟨(R u6 Z651 6),Z3875,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1369 91),(R u71 Z2002 71),Z2910⟩,⟨⟨(R u65 Z832 65),Z3975,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1481,(R u112 Z2369 112),(R u112 Z3310 112)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3566,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z4137,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1630,Z2682⟩,⟨⟨(R Z522 u107 107),Z3756,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1213,Z1881,(R u63 Z2814 63)⟩,⟨⟨(R u7 Z694 7),Z3905,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1395,(R (R Z2112 u106 106) u107 107),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z882,Z4003,Z882,Z882⟩,Z1500,(R u112 Z2464 112),Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z902,Z4008,Z902,Z902⟩,Z1509,(R u112 Z2469 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3582,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),Z4156,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1638,(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z538,Z3780,Z538,Z538⟩,(R u57 Z1234 57),Z1890,(R u63 Z2820 63)⟩,⟨⟨(R u7 Z703 7),Z3912,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1404 91),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3086⟩⟩,⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨Z953,Z4032,Z953,Z953⟩,Z1529,Z2488⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3619,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,(R u65 Z1685 65),Z2733⟩,⟨⟨Z580,Z3823,Z580,Z580⟩,Z1275,(R u70 Z1938 70),(R Z2858 u127 127)⟩,⟨⟨Z745,Z3936,Z745,Z745⟩,Z1420,(R (R Z2302 u41 41) u61 61),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3470,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,Z4059,Z986,Z986⟩,(R u91 Z1565 91),(R u50 Z2547 50)⟩,⟨⟨(R u65 Z409 65),Z3663,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1152 71),(R u43 Z1748 43),(R u50 Z2760 50)⟩,⟨⟨(R Z627 u69 69),Z3858,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1318 u122 122),(R u7 Z1974 7),Z2895⟩,⟨⟨(R u1 Z802 1),(R Z3956 u100 100),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1454 u61 61),(R u42 Z2336 42),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3517,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1028 u5 5),Z4099,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1614,Z2626⟩,⟨⟨Z459,Z3721,Z459,Z459⟩,Z1191,(R (R Z1824 u44 44) u52 52),Z2793⟩,⟨⟨(R u70 Z667 70),Z3881,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1374 91),Z2017,(R u121 Z2937 121)⟩,⟨⟨Z847,Z3982,Z847,Z847⟩,Z1486,(R u63 (R u43 Z2394 43) 63),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z926 91),Z4012,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1513,(R u112 Z2473 112)⟩,⟨⟨(R u71 Z308 71),Z3591,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z4162,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1647 1),Z2704⟩,⟨⟨(R Z552 u44 44),Z3786,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1249 121),(R Z1901 u69 69),Z2829⟩,⟨⟨(R u71 Z714 71),(R Z3916 u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1408 91),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3098⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3433,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z962,Z4039,Z962,Z962⟩,Z1533,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z368,Z3627,Z368,Z368⟩,(R u7 Z1122 7),(R u50 Z1696 50),(R Z2747 u125 125)⟩,⟨⟨(R Z601 u5 5),Z3827,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1286,(R u70 Z1946 70),Z2869⟩,⟨⟨Z766,Z3942,Z766,Z766⟩,Z1430,Z2313,Z3204⟩⟩,⟨⟨⟨Z163,Z3491,Z163,Z163⟩,⟨Z998,(R Z4078 u100 100),Z998,Z998⟩,(R Z1584 u127 127),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z424,Z3689,Z424,Z424⟩,Z1158,(R u43 Z1754 43),(R u50 Z2765 50)⟩,⟨⟨(R u6 Z638 6),Z3862,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1350 91),(R u71 Z1988 71),Z2901⟩,⟨⟨(R u1 Z809 1),Z3968,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1468,(R u42 Z2348 42),Z3303⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3524,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,(R Z4108 u100 100),Z1037,Z1037⟩,Z1618,Z2642⟩,⟨⟨Z474,Z3737,Z474,Z474⟩,Z1198,Z1866,(R Z2802 u114 114)⟩,⟨⟨(R u70 Z674 70),Z3898,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1388,(R u112 Z2039 112),(R u121 Z2944 121)⟩,⟨⟨(R u50 Z858 50),Z3988,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1491,(R u63 (R u43 Z2399 43) 63),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z933 91),Z4019,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1518,(R u112 Z2477 112)⟩,⟨⟨(R u71 Z312 71),Z3602,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),(R Z1661 u41 41),(R Z2721 u61 61)⟩,⟨⟨Z560,Z3801,Z560,Z560⟩,(R u121 (R u91 Z1257 91) 121),(R u6 Z1915 6),Z2838⟩,⟨⟨(R u71 Z723 71),Z3928,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1412,(R (R (R Z2273 u100 100) u106 106) u107 107),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3439,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z973 u52 52),Z4045,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u63 Z1543 63),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z379 1),Z3651,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1129 7),(R u42 Z1704 42),(R Z2752 u125 125)⟩,⟨⟨Z610,Z3832,Z610,Z610⟩,(R Z1293 u58 58),(R u70 Z1951 70),(R Z2882 u52 52)⟩,⟨⟨(R u112 Z775 112),Z3946,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1439,(R Z2323 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3505,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,Z4086,Z1002,Z1002⟩,Z1595,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z433,Z3708,Z433,Z433⟩,Z1172,Z1784,(R u50 Z2770 50)⟩,⟨⟨(R u6 Z647 6),Z3868,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1359 91),(R u71 Z1997 71),Z2907⟩,⟨⟨(R u65 Z824 65),Z3972,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1478 u125 125),(R u112 Z2359 112),(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3559,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4134,Z1045,Z1045⟩,Z1624,Z2646⟩,⟨⟨(R u91 Z503 91),Z3743,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1207,(R Z1876 u5 5),Z2807⟩,⟨⟨Z682,Z3902,Z682,Z682⟩,Z1392,(R Z2060 u100 100),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z872,(R Z3992 u100 100),Z872,Z872⟩,Z1496,(R (R Z2434 u107 107) u127 127),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z942 91),Z4027,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1523,(R u112 Z2484 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3613,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),(R u65 Z1679 65),Z2727⟩,⟨⟨Z576,Z3811,Z576,Z576⟩,Z1269,(R u6 Z1923 6),(R Z2853 u127 127)⟩,⟨⟨(R u71 Z730 71),Z3932,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1416,(R (R Z2297 u41 41) u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3446,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z977 u52 52),(R Z4051 u100 100),(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1555 u27 27),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z396 65),Z3656,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1144 71),(R (R (R Z1743 u100 100) u106 106) u114 114),Z2756⟩,⟨⟨Z618,Z3839,Z618,Z618⟩,Z1303,(R u7 Z1965 7),Z2888⟩,⟨⟨Z786,Z3952,Z786,Z786⟩,(R Z1450 u61 61),(R Z2328 u125 125),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3510,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1019,Z4093,Z1019,Z1019⟩,(R Z1610 u64 64),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z442,Z3715,Z442,Z442⟩,Z1181,Z1803,Z2782⟩,⟨⟨(R u6 Z653 6),Z3876,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1370 91),(R u71 Z2003 71),Z2911⟩,⟨⟨(R u65 Z834 65),Z3976,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1482,(R u112 Z2371 112),(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3568,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z4138,Z1057,Z1057⟩,Z1634,Z2691⟩,⟨⟨Z527,Z3763,Z527,Z527⟩,Z1216,Z1883,(R u63 Z2815 63)⟩,⟨⟨(R u7 Z695 7),Z3906,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1396 u27 27),(R u42 Z2135 42),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z894 u114 114),Z4004,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1502,(R u112 Z2465 112),Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3372,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z905,Z4009,Z905,Z905⟩,Z1510,(R u112 Z2470 112)⟩,⟨⟨(R u71 Z301 71),Z3583,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),Z4158,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1639,(R (R Z2699 u100 100) u114 114)⟩,⟨⟨Z539,Z3782,Z539,Z539⟩,(R u57 Z1235 57),Z1892,(R u63 Z2821 63)⟩,⟨⟨(R u7 Z704 7),Z3913,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u91 Z1405 91),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3095⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3422,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z954,Z4034,Z954,Z954⟩,Z1530,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3620,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1116 7),Z1687,Z2736⟩,⟨⟨Z590,Z3824,Z590,Z590⟩,Z1277,(R u70 Z1940 70),Z2859⟩,⟨⟨Z751,Z3939,Z751,Z751⟩,Z1421,Z2306,Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3472,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z990,Z4060,Z990,Z990⟩,(R u91 Z1566 91),(R u50 Z2548 50)⟩,⟨⟨(R u65 Z411 65),Z3665,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1153 71),Z1749,Z2761⟩,⟨⟨(R Z628 u69 69),Z3859,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1319 u122 122),(R u7 Z1976 7),Z2896⟩,⟨⟨(R u1 Z804 1),Z3961,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1456,Z2337,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3519,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z4100,Z1032,Z1032⟩,Z1615,Z2627⟩,⟨⟨(R Z469 u106 106),Z3722,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1193,(R (R Z1825 u44 44) u52 52),Z2794⟩,⟨⟨(R u70 Z668 70),Z3895,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,Z2023,(R u121 Z2938 121)⟩,⟨⟨(R u50 Z849 50),Z3983,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1487,(R u43 Z2395 43),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z4015,Z928,Z928⟩,Z1514,(R u112 Z2474 112)⟩,⟨⟨(R u71 Z309 71),Z3593,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),Z4163,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1650 1),Z2707⟩,⟨⟨(R Z553 u44 44),Z3787,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1251 121),Z1905,Z2833⟩,⟨⟨(R u71 Z717 71),Z3921,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1409 91),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3434,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z963,Z4042,Z963,Z963⟩,Z1534,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z370 1),Z3629,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1124 7),(R u42 Z1698 42),(R Z2748 u125 125)⟩,⟨⟨(R Z602 u5 5),Z3828,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1290,(R u70 Z1947 70),Z2875⟩,⟨⟨(R u112 Z769 112),Z3943,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1431,Z2315,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z164,Z3498,Z164,Z164⟩,⟨Z999,Z4081,Z999,Z999⟩,Z1587,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R u42 Z425 42),Z3690,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1163,(R u43 Z1760 43),(R u50 Z2766 50)⟩,⟨⟨(R u6 Z641 6),Z3863,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1353 91),(R u71 Z1991 71),Z2902⟩,⟨⟨(R u1 Z811 1),Z3969,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1471,(R Z2353 u48 48),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3545,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,(R Z4109 u100 100),Z1039,Z1039⟩,Z1621,Z2643⟩,⟨⟨(R u43 Z478 43),Z3739,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1200,Z1869,(R Z2804 u114 114)⟩,⟨⟨(R u70 Z676 70),Z3899,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,Z2040,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u50 Z860 50),Z3989,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1492,(R u63 (R u43 Z2401 43) 63),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z935 91),(R Z4020 u100 100),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1519,(R u112 Z2479 112)⟩,⟨⟨(R u71 Z313 71),Z3606,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),(R u65 Z1670 65),(R Z2722 u61 61)⟩,⟨⟨Z562,Z3803,Z562,Z562⟩,(R u121 (R u91 Z1258 91) 121),(R u6 Z1918 6),Z2839⟩,⟨⟨(R u71 Z726 71),Z3929,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1413,Z2276,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z88,Z3441,Z88,Z88⟩,⟨(R Z974 u52 52),Z4046,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u63 Z1544 63),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z382 1),Z3652,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1130 7),(R u50 Z1705 50),Z2753⟩,⟨⟨Z612,Z3833,Z612,Z612⟩,(R Z1294 u58 58),Z1952,(R Z2883 u64 64)⟩,⟨⟨(R u112 Z778 112),Z3947,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1440,(R Z2325 u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3506,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,Z4087,Z1003,Z1003⟩,Z1601,Z2594⟩,⟨⟨(R u42 Z434 42),Z3710,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1174,(R (R Z1794 u100 100) u107 107),(R u50 Z2771 50)⟩,⟨⟨(R u6 Z648 6),Z3873,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1360 91),(R u71 Z1999 71),Z2908⟩,⟨⟨(R u65 Z828 65),Z3973,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1479 u125 125),Z2363,Z3308⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3563,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4135,Z1048,Z1048⟩,Z1626,Z2678⟩,⟨⟨(R u91 Z506 91),Z3746,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1210,Z1879,(R u63 Z2808 63)⟩,⟨⟨Z686,Z3903,Z686,Z686⟩,Z1393,(R u121 Z2107 121),Z3052⟩,⟨⟨Z873,Z3997,Z873,Z873⟩,Z1497,(R u112 Z2462 112),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3408,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,Z4028,Z947,Z947⟩,Z1525,(R u112 Z2485 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),(R u65 Z1681 65),Z2729⟩,⟨⟨Z577,Z3816,Z577,Z577⟩,Z1271,(R u6 Z1924 6),(R Z2854 u127 127)⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1417,(R (R Z2299 u41 41) u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3456,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z978,Z4054,Z978,Z978⟩,(R u91 Z1561 91),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z399 65),Z3658,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1146 71),(R (R Z1744 u106 106) u114 114),Z2757⟩,⟨⟨Z619,Z3840,Z619,Z619⟩,Z1312,(R u7 Z1967 7),Z2889⟩,⟨⟨(R u1 Z795 1),Z3953,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1451 u61 61),Z2329,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3512,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1022,Z4096,Z1022,Z1022⟩,(R Z1611 u64 64),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z448,Z3716,Z448,Z448⟩,Z1184,Z1806,Z2783⟩,⟨⟨Z656,Z3877,Z656,Z656⟩,(R u91 Z1371 91),(R u71 Z2004 71),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z837 65),Z3979,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1483,(R Z2380 u106 106),Z3317⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3569,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z4153,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1635,(R (R Z2694 u100 100) u114 114)⟩,⟨⟨Z529,Z3775,Z529,Z529⟩,(R u57 Z1223 57),Z1884,(R u63 Z2817 63)⟩,⟨⟨(R u7 Z697 7),Z3907,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1399 u27 27),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z896 u114 114),Z4005,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1505,(R u112 Z2466 112),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z919 u27 27),Z4010,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1511,(R u112 Z2471 112)⟩,⟨⟨(R u71 Z302 71),Z3586,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z4159,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1640,Z2700⟩,⟨⟨(R Z550 u44 44),Z3783,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1237 u27 27),Z1895,(R u63 Z2823 63)⟩,⟨⟨(R u7 Z706 7),Z3914,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1406 91),(R u43 Z2188 43),Z3096⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3425,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z957,Z4035,Z957,Z957⟩,Z1531,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3621,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1118 7),Z1693,Z2738⟩,⟨⟨Z596,Z3825,Z596,Z596⟩,Z1280,(R u70 Z1941 70),Z2862⟩,⟨⟨(R Z761 u48 48),Z3940,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1427,Z2309,Z3199⟩⟩,⟨⟨⟨Z161,Z3486,Z161,Z161⟩,⟨Z992,Z4061,Z992,Z992⟩,(R u91 Z1571 91),(R u50 Z2551 50)⟩,⟨⟨Z417,Z3668,Z417,Z417⟩,(R u71 Z1155 71),(R u43 Z1751 43),Z2762⟩,⟨⟨Z633,Z3860,Z633,Z633⟩,(R Z1320 u122 122),(R u7 Z1977 7),Z2897⟩,⟨⟨(R u1 Z806 1),Z3962,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1460,Z2339,Z3301⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3521,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,(R Z4104 u100 100),Z1034,Z1034⟩,Z1616,Z2637⟩,⟨⟨(R Z472 u106 106),Z3733,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1194,Z1852,(R Z2800 u114 114)⟩,⟨⟨(R u70 Z670 70),Z3896,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,(R Z2033 u48 48),(R u121 Z2942 121)⟩,⟨⟨(R u50 Z854 50),Z3984,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1488,(R u63 Z2396 63),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z929 91),Z4016,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1516,(R u112 Z2475 112)⟩,⟨⟨(R u71 Z310 71),Z3596,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z4165,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1653 1),Z2712⟩,⟨⟨Z554,Z3789,Z554,Z554⟩,(R u121 Z1252 121),(R u6 Z1912 6),Z2835⟩,⟨⟨(R u71 Z720 71),Z3922,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1410 91),(R (R (R u43 Z2195 43) u44 44) u59 59),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3436,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z965,Z4043,Z965,Z965⟩,Z1537,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z373 1),Z3642,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),(R u50 Z1699 50),(R Z2750 u125 125)⟩,⟨⟨(R Z604 u5 5),Z3829,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1291 u58 58),(R u70 Z1949 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z771,Z3944,Z771,Z771⟩,Z1434,Z2317,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3500,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1000,Z4084,Z1000,Z1000⟩,Z1588,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u42 Z428 42),Z3696,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1168,(R u43 Z1763 43),Z2767⟩,⟨⟨(R u6 Z642 6),Z3864,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1354 91),(R u71 Z1993 71),Z2904⟩,⟨⟨Z814,Z3970,Z814,Z814⟩,(R Z1476 u125 125),(R u112 Z2357 112),Z3305⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3546,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,(R Z4110 u100 100),Z1041,Z1041⟩,Z1622,Z2644⟩,⟨⟨(R u43 Z481 43),Z3741,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1202,(R Z1874 u5 5),(R Z2805 u114 114)⟩,⟨⟨(R u70 Z677 70),Z3900,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1390,(R u112 Z2045 112),(R u121 Z3027 121)⟩,⟨⟨(R u50 Z863 50),Z3990,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1493,(R u112 Z2410 112),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z4023,Z937,Z937⟩,Z1520,(R u112 Z2482 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3610,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1097 70),(R u65 Z1673 65),(R Z2725 u61 61)⟩,⟨⟨Z574,Z3805,Z574,Z574⟩,(R u121 Z1260 121),(R u6 Z1920 6),Z2844⟩,⟨⟨(R u71 Z727 71),Z3930,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1414,Z2278,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3443,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z975 u52 52),Z4049,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u63 Z1549 63),(R u121 Z2525 121)⟩,⟨⟨(R u1 Z385 1),Z3653,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1139 71),(R u50 (R u42 Z1707 42) 50),(R u50 Z2754 50)⟩,⟨⟨Z613,Z3835,Z613,Z613⟩,(R Z1295 u58 58),Z1958,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u112 Z781 112),Z3948,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1442,(R Z2326 u125 125),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3508,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4088,Z1004,Z1004⟩,Z1608,Z2606⟩,⟨⟨(R u42 Z437 42),Z3712,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1176,(R (R Z1796 u100 100) u107 107),Z2777⟩,⟨⟨(R u6 Z650 6),Z3874,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1365 91),(R u71 Z2000 71),Z2909⟩,⟨⟨(R u65 Z830 65),Z3974,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1480 u125 125),Z2365,(R u112 Z3309 112)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3564,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4136,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1627,Z2680⟩,⟨⟨(R u91 Z512 91),Z3749,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1212,Z1880,(R u63 Z2811 63)⟩,⟨⟨(R u7 Z688 7),Z3904,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1394,(R u121 Z2109 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z876,Z3998,Z876,Z876⟩,Z1499,(R u112 Z2463 112),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4029,Z951,Z951⟩,Z1526,(R u112 Z2486 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),(R u65 Z1682 65),Z2730⟩,⟨⟨Z578,Z3817,Z578,Z578⟩,Z1272,(R u6 Z1925 6),(R Z2856 u127 127)⟩,⟨⟨Z735,Z3934,Z735,Z735⟩,Z1418,(R Z2300 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3467,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z981,Z4057,Z981,Z981⟩,Z1562,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z403 65),Z3660,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1148 71),(R (R (R Z1745 u100 100) u106 106) u114 114),(R u50 Z2758 50)⟩,⟨⟨Z622,Z3841,Z622,Z622⟩,Z1316,(R u7 Z1968 7),Z2890⟩,⟨⟨(R u1 Z798 1),Z3954,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1452 u61 61),(R u42 Z2334 42),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3514,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),Z4097,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1612 u64 64),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z450,Z3718,Z450,Z450⟩,Z1186,(R (R Z1820 u44 44) u52 52),Z2787⟩,⟨⟨(R u70 Z661 70),Z3878,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1372 91),Z2005,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z840,Z3980,Z840,Z840⟩,Z1484,Z2382,Z3318⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3570,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1067 6),Z4154,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1636,(R Z2695 u114 114)⟩,⟨⟨Z530,Z3776,Z530,Z530⟩,(R u57 Z1225 57),Z1886,Z2818⟩,⟨⟨(R u7 Z700 7),Z3908,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1402 91),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z897 u114 114),Z4006,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1506,(R u112 Z2467 112),Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472160 ok2472160)
