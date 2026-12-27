import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2108816 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522851) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 109962437656616) (lf 1368103) (lf 1368103)) (lf 1441185969377509408) (lf 15504007331)) (node (node (lf 1302673) (lf 3195211) (lf 1302673) (lf 1302673)) (lf 3288703013) (lf 110514274869385) (lf 136904835670185)) (node (node (lf 118207768879251) (lf 3424627) (lf 118207768879251) (lf 118207768879251)) (lf 12550824083) (lf 16040714439) (lf 9372026984762365821102)) (node (node (lf 12684861595) (lf 11274616839) (lf 12684861595) (lf 12684861595)) (lf 34638710399019) (lf 136903762026649) (lf 17181958334))) (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 131953475846196) (lf 1384489) (lf 1384489)) (lf 4899512387) (lf 13208337187768711561254)) (node (node (lf 1319057) (lf 3473751) (lf 1319057) (lf 1319057)) (lf 4228259887) (lf 8560262142083443753096) (lf 130857655943338)) (node (node (lf 84122774184073) (lf 3309947) (lf 84122774184073) (lf 84122774184073)) (lf 103916265447573) (lf 1080978823225868432) (lf 1085498367650955440)) (node (node (lf 10805829787) (lf 15704342535) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 120960977551514) (lf 3350935))) (node (node (node (lf 1368199) (lf 3440955) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 128656283091016) (lf 101716705222821) (lf 101716705222821)) (lf 56629748359235) (lf 1071984270166769830)) (node (node (lf 1220629) (lf 3375461) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 129207314768067) (lf 62129856897071)) (node (node (lf 32437539397651) (lf 1187973) (lf 32437539397651) (lf 32437539397651)) (lf 12013854871) (lf 1531274456545771588) (lf 25233924152)) (node (node (lf 1335331) (lf 13422362641) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 14832853149) (lf 3326221))) (node (node (node (lf 9887797121271134814212) (lf 3547567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 139652339056726) (lf 129204361732267) (lf 129204361732267)) (lf 127008023044291) (lf 8121032777)) (node (node (lf 117110136283283) (lf 3178861) (lf 117110136283283) (lf 117110136283283)) (lf 1080961228892078224) (lf 14027432133) (lf 132507192090799)) (node (node (lf 981871590655615122) (lf 14630821978) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639513) (lf 5839052823) (lf 8255266875)) (node (node (lf 1351717) (lf 17046683665) (lf 1351717) (lf 1351717)) (lf 11732696719070832476190) (lf 761937) (lf 3375385)))) (node (node (node (node (lf 548899) (lf 3162407) (lf 548899) (lf 548899)) (node (lf 10846892702916925472774) (lf 126455112319016) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5033730115) (lf 7047241765)) (node (node (lf 1433735) (lf 3211601) (lf 1433735) (lf 1433735)) (lf 368677) (lf 119310502125705) (lf 1117020816129196200)) (node (node (lf 10671546515) (lf 3375481) (lf 10671546515) (lf 10671546515)) (lf 33538661834773) (lf 7583965263) (lf 7584211025)) (node (node (lf 14832378013) (lf 12482723847) (lf 14832378013) (lf 14832378013)) (lf 94902964506261946789871642) (lf 1117012018962530456) (lf 141304358969585))) (node (node (node (lf 565253) (lf 3260721) (lf 565253) (lf 565253)) (node (lf 26940786647049) (lf 116560715481146) (lf 26940786647049) (lf 26940786647049)) (lf 5167980613) (lf 128108608643271)) (node (node (lf 1543675923) (lf 3342685) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 58829979639883) (lf 7584178253)) (node (node (lf 101715094462601) (lf 3383707) (lf 101715094462601) (lf 101715094462601)) (lf 846777897163571348) (lf 5704933395) (lf 1007715)) (node (node (lf 12819095707) (lf 16643981319) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 6241869909) (lf 3514795))) (node (node (node (lf 79790579942186610048679940) (lf 3178813) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034123428) (lf 117661971955796) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630151012419) (lf 8121032807)) (node (node (lf 46732801122323) (lf 3506533) (lf 46732801122323) (lf 46732801122323)) (lf 3288719401) (lf 1679437) (lf 61030076833871)) (node (node (lf 10404368998033204142098) (lf 11275378728) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167016493206) (lf 1531274456545656852) (lf 141303956185273)) (node (node (lf 3422871587) (lf 14362001425) (lf 3422871587) (lf 3422871587)) (lf 12685107357) (lf 745559) (lf 3260687))) (node (node (node (lf 1286277) (lf 3178821) (lf 1286277) (lf 1286277)) (node (lf 102816082649251) (lf 136354072559706) (lf 102816082649251) (lf 102816082649251)) (lf 8486466157489704943750) (lf 66528037642281)) (node (node (lf 117110136348821) (lf 3211631) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 1695823) (lf 140203907735759)) (node (node (lf 2214830107) (lf 15704563818) (lf 2214830107) (lf 2214830107)) (lf 12416622745) (lf 14497276054) (lf 2097372)) (node (node (lf 29140078370853) (lf 102264782405656) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 193520221159456) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3408169) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 139649252048936) (lf 11745435815) (lf 11745435815)) (lf 13356277955) (lf 7046996005)) (node (node (lf 1695919) (lf 3375445) (lf 1695919) (lf 1695919)) (lf 12684992683) (lf 128107668906181) (lf 7449960491)) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464596172608782372) (lf 7583965257) (lf 13577312605488242360368)) (node (node (lf 1302559) (lf 14227767303) (lf 1302559) (lf 1302559)) (lf 94905178115550791936065562) (lf 6241869907) (lf 3187075))) (node (node (node (lf 1613957) (lf 3391797) (lf 1613957) (lf 1613957)) (node (lf 89464347790445215167578120) (lf 128655343566906) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 117111478853827) (lf 128108608413863)) (node (node (lf 5570256915) (lf 3342687) (lf 5570256915) (lf 5570256915)) (lf 11879702699) (lf 120410416455883) (lf 925773)) (node (node (lf 119309428007061) (lf 3506559) (lf 119309428007061) (lf 119309428007061)) (lf 12819308723) (lf 6107586627) (lf 811059)) (node (node (lf 2214846489) (lf 10200743953) (lf 2214846489) (lf 2214846489)) (lf 4094124085) (lf 51133398294557) (lf 3211529))) (node (node (node (lf 6198790635083801870468) (lf 3309887) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 131955623329876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217821735768159698950) (lf 62129454243913)) (node (node (lf 46732801187861) (lf 3424615) (lf 46732801187861) (lf 46732801187861)) (lf 7583703085) (lf 6241787981) (lf 69826438291535)) (node (node (lf 120407194837147) (lf 12483338298) (lf 120407194837147) (lf 120407194837147)) (lf 3825639465) (lf 121510330671253) (lf 140754200363192)) (node (node (lf 11476967587) (lf 15435874321) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 712783) (lf 3178773))) (node (node (node (lf 1679517) (lf 3342663) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 136354877866086) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453641) (lf 132506789404873)) (node (node (lf 7822230220957885309060) (lf 3375473) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1482931) (lf 647239) (lf 131407411994799)) (node (node (lf 4093911069) (lf 16644087928) (lf 4093911069) (lf 4093911069)) (lf 16711622809) (lf 119311441764553) (lf 2089087)) (node (node (lf 88253503491431971867082756) (lf 119856968712216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1144019321196232862) (lf 811075) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3522857) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 117659824472116) (lf 127005338427555) (lf 127005338427555)) (lf 15235342531) (lf 61029808136231)) (node (node (lf 270353) (lf 3490133) (lf 270353) (lf 270353)) (lf 846773498580123812) (lf 7969930299079227113608) (lf 131407411765419)) (node (node (lf 10330428900450345598996) (lf 3187075) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608667668) (lf 132505178579145) (lf 141303419314353)) (node (node (lf 253979) (lf 14630469639) (lf 253979) (lf 253979)) (lf 103916399648939) (lf 104576584816600607743361050) (lf 3252619))) (node (node (node (lf 319495) (lf 3522869) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 116561655005256) (lf 92919941079177) (lf 92919941079177)) (lf 954873085387358340) (lf 131407143297191)) (node (node (lf 10403111059) (lf 3473761) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 129207314784459) (lf 62129856929895)) (node (node (lf 7969822186296669536392) (lf 1089543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819308695) (lf 51132995625029) (lf 1851570)) (node (node (lf 270365) (lf 12080021521) (lf 270365) (lf 270365)) (lf 33539064504349) (lf 121510733455565) (lf 3195149))) (node (node (node (lf 368657) (lf 3440961) (lf 368657) (lf 368657)) (node (lf 10994520702001000833058) (lf 126458199326806) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486189767) (lf 57731273269289)) (node (node (lf 99516071190675) (lf 3391851) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849705) (lf 761933) (lf 110621361574202983892762670)) (node (node (lf 120407194820755) (lf 14228168788) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 120960574849172) (lf 8523833451)) (node (node (lf 15235080355) (lf 16107044881) (lf 15235080355) (lf 15235080355)) (lf 8523341871) (lf 1040415) (lf 3293461))) (node (node (node (lf 385041) (lf 3457353) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 139653681234026) (lf 1417261) (lf 1417261)) (lf 12101532530700077023240) (lf 128108608430249)) (node (node (lf 10256524826167014998022) (lf 3482023) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1532083) (lf 14027448519) (lf 140203773452463)) (node (node (lf 6241624093) (lf 1105937) (lf 6241624093) (lf 6241624093)) (lf 136901614182553) (lf 119311441666201) (lf 1720444884832075838)) (node (node (lf 99517413531813) (lf 136349643374616) (lf 99517413531813) (lf 99517413531813)) (lf 11806195463340117327904) (lf 6913024035) (lf 3490077))))) (node (node (node (node (node (lf 286727) (lf 3178789) (lf 286727) (lf 286727)) (node (lf 56627600613411) (lf 116559507521576) (lf 56627600613411) (lf 56627600613411)) (lf 1441184869865881632) (lf 15772442819)) (node (node (lf 1433745) (lf 3244363) (lf 1433745) (lf 1433745)) (lf 4094042157) (lf 119311039013063) (lf 1117024664621465800)) (node (node (lf 10671562903) (lf 3506547) (lf 10671562903) (lf 10671562903)) (lf 1482805) (lf 1071971074416656582) (lf 9372026984762097385646)) (node (node (lf 14832345243) (lf 11275395112) (lf 14832345243) (lf 14832345243)) (lf 34638576115755) (lf 136903761928345) (lf 17114710206))) (node (node (node (lf 73733) (lf 3309867) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 136351522422836) (lf 26940786663461) (lf 26940786663461)) (lf 46734412128323) (lf 13208364209916567142438)) (node (node (lf 1450129) (lf 3490135) (lf 1450129) (lf 1450129)) (lf 7449485359) (lf 1663051) (lf 129207784521898)) (node (node (lf 101715094462613) (lf 3342715) (lf 101715094462613) (lf 101715094462613)) (lf 103915996881045) (lf 5839167571) (lf 1153054011731607728)) (node (node (lf 10805829783) (lf 15704580202) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 120960977551514) (lf 3416479))) (node (node (node (lf 1630343) (lf 3473723) (lf 1630343) (lf 1630343)) (node (lf 128104447385737) (lf 131954818023496) (lf 128104447385737) (lf 128104447385737)) (lf 47834058006599) (lf 1071983720075411622)) (node (node (lf 29138736029715) (lf 3391845) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 981897982156300482) (lf 69826572574799)) (node (node (lf 50031738724379) (lf 10200743941) (lf 50031738724379) (lf 50031738724379)) (lf 12819161239) (lf 1531274456545771540) (lf 206716307046456)) (node (node (lf 2617548835) (lf 13422960712) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 14832804045) (lf 3162383))) (node (node (node (lf 1286289) (lf 3391811) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 126458467762266) (lf 102815948431523) (lf 102815948431523)) (lf 127008023109831) (lf 8121032745)) (node (node (lf 99516339658901) (lf 3195245) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 14832771277) (lf 140203907735783)) (node (node (lf 981886983952629915) (lf 15435874309) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279021593) (lf 1540278906820018198) (lf 8255135803)) (node (node (lf 29139809902627) (lf 17046839422) (lf 29139809902627) (lf 29139809902627)) (lf 12819325103) (lf 761889) (lf 3408153)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10847144907794660253702) (lf 128654135607336) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 5033746499) (lf 811077)) (node (node (lf 1695879) (lf 3342673) (lf 1695879) (lf 1695879)) (lf 499757) (lf 128106595147913) (lf 1117024664621220008)) (node (node (lf 118208171532435) (lf 3408249) (lf 118208171532435) (lf 118208171532435)) (lf 29140480991253) (lf 5436448841) (lf 7584210993)) (node (node (lf 12684861589) (lf 12483354682) (lf 12684861589) (lf 12684861589)) (lf 94905178124558541550665770) (lf 1117012018962432152) (lf 17249018097))) (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (node (lf 57727649128485) (lf 117660227125306) (lf 57727649128485) (lf 57727649128485)) (lf 5704851525) (lf 128108608643239)) (node (node (lf 1812111379) (lf 3211615) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 12175256455500821782594) (lf 7584178221)) (node (node (lf 119307280507017) (lf 3408255) (lf 119307280507017) (lf 119307280507017)) (lf 828761849185206420) (lf 6107619411) (lf 1007699)) (node (node (lf 12819095703) (lf 16644104312) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 6241869901) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 3277117) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560081976655523119240) (lf 119860995244116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687883331) (lf 7047274569)) (node (node (lf 29139004497941) (lf 3539301) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688745) (lf 5167996997) (lf 61030076833839)) (node (node (lf 10404369013426501156891) (lf 12080021509) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104465954029718) (lf 121510599237829) (lf 141303956054201)) (node (node (lf 6644129827) (lf 14362484822) (lf 6644129827) (lf 6644129827)) (lf 12685058221) (lf 745551) (lf 3293455))) (node (node (node (lf 1417349) (lf 3162439) (lf 1417349) (lf 1417349)) (node (lf 129204361715875) (lf 139652607492186) (lf 129204361715875) (lf 129204361715875)) (lf 1646665) (lf 62129453998121)) (node (node (lf 6641530511650192507012) (lf 3285391) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840803) (lf 5436465223) (lf 140203907735727)) (node (node (lf 1946378261) (lf 16107044869) (lf 1946378261) (lf 1946378261)) (lf 16711622837) (lf 118761685827734) (lf 2097340)) (node (node (lf 3020234789) (lf 109961363914776) (lf 3020234789) (lf 3020234789)) (lf 140200551866527) (lf 1859683) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 102266661453876) (lf 127005338443943) (lf 127005338443943)) (lf 13624713411) (lf 565285)) (node (node (lf 927837191354318982) (lf 3391829) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686309) (lf 128106595131529) (lf 109412288176132714901618730)) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (lf 11363464596172608782356) (lf 101553901283135817486237712) (lf 141303419363561)) (node (node (lf 2214846491) (lf 14228185172) (lf 2214846491) (lf 2214846491)) (lf 94905178124557991190806554) (lf 8255152219) (lf 3195139))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 89464347826474012186542088) (lf 131953878499386) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117111747289283) (lf 131407143526599)) (node (node (lf 82814444134824463330082835) (lf 3375457) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702695) (lf 129206509478091) (lf 925741)) (node (node (lf 6789122479188201341064) (lf 3539327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416606375) (lf 6107586579) (lf 679987)) (node (node (lf 270367) (lf 10201735192) (lf 270367) (lf 270367)) (lf 4094124077) (lf 6241820749) (lf 3227913))) (node (node (node (lf 7379382255801213173892) (lf 3350935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (lf 118210990497987) (lf 62129454243881)) (node (node (lf 83417800140907063963435012) (lf 3457383) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7583703081) (lf 663629) (lf 69826438291503)) (node (node (lf 102814874558611) (lf 13422362629) (lf 102814874558611) (lf 102814874558611)) (lf 3825639449) (lf 120960776315076) (lf 140754200232120)) (node (node (lf 15235063971) (lf 15436226662) (lf 15235063971) (lf 15235063971)) (lf 4228341807) (lf 1040471) (lf 3195157))) (node (node (node (lf 1679533) (lf 3375433) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 139653412798566) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101532530700077023300) (lf 132506789404841)) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 7449731143) (lf 140203773485263)) (node (node (lf 6241394717) (lf 17046683653) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 136903762043093) (lf 8523833455)) (node (node (lf 95119098552483) (lf 126454038577176) (lf 95119098552483) (lf 95119098552483)) (lf 4228325425) (lf 811043) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 119858847760436) (lf 15503515811) (lf 15503515811)) (lf 15235375299) (lf 13208364209916567371846)) (node (node (lf 401425) (lf 3539285) (lf 401425) (lf 401425)) (lf 1433647) (lf 8560226109437932765320) (lf 129207851638955)) (node (node (lf 10330428896601853558792) (lf 3195259) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916265447603) (lf 941365585509941392) (lf 141303419117745)) (node (node (lf 4228112407) (lf 14630838362) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 121510733373595) (lf 3260675))) (node (node (node (lf 581639) (lf 3178809) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 117661166649416) (lf 128104447402149) (lf 128104447402149)) (lf 954875284410613892) (lf 1071984270166999238)) (node (node (lf 12013723795) (lf 3490145) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 120410416439491) (lf 69826572574827)) (node (node (lf 7969822190145161576584) (lf 1106053) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416508055) (lf 51132995624981) (lf 2039929)) (node (node (lf 270361) (lf 12080783412) (lf 270361) (lf 270361)) (lf 4094074925) (lf 14832853205) (lf 3244301))) (node (node (node (lf 630801) (lf 3473729) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 128657222615126) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023060679) (lf 8121098345)) (node (node (lf 117108257235091) (lf 3441003) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833321) (lf 14027432139) (lf 132507192090855)) (node (node (lf 120409073901723) (lf 14362001413) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119897) (lf 990910679573102740) (lf 8523833435)) (node (node (lf 12013887651) (lf 16107315312) (lf 12013887651) (lf 12013887651)) (lf 8523341855) (lf 8523571287) (lf 3162391))) (node (node (node (lf 647185) (lf 3490121) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 136355548954736) (lf 3288703019) (lf 3288703019)) (lf 12101532530700077006856) (lf 136905372803273)) (node (node (lf 10256777027746147745798) (lf 3506545) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1466531) (lf 16040730831) (lf 9372026984762366017742)) (node (node (lf 85837127663781805736280084) (lf 1187975) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116994424494424216) (lf 136903762043033) (lf 141304358887615)) (node (node (lf 774711505958748292) (lf 139648178307096) (lf 774711505958748292) (lf 774711505958748292)) (lf 1441185969646010416) (lf 7181459523) (lf 3522845))))) (node (node (node (node (node (lf 286739) (lf 3227941) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 117659019165736) (lf 56628003282983) (lf 56628003282983)) (lf 1597507) (lf 15772442787)) (node (node (lf 1695889) (lf 3342667) (lf 1695889) (lf 1695889)) (lf 401453) (lf 114912455614601) (lf 1117024664621465768)) (node (node (lf 118208171548823) (lf 3539315) (lf 118208171548823) (lf 118208171548823)) (lf 31339638579221) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 10805813397) (lf 12080021511) (lf 10805813397) (lf 10805813397)) (lf 34638576050203) (lf 1117012018962530504) (lf 17249067257))) (node (node (node (lf 172037) (lf 3178801) (lf 172037) (lf 172037)) (node (lf 26940786663433) (lf 139650057355316) (lf 26940786663433) (lf 26940786663433)) (lf 5704818755) (lf 13208364209366475784230)) (node (node (lf 1712273) (lf 3391835) (lf 1712273) (lf 1712273)) (lf 3154468903) (lf 58829979623499) (lf 1071985919098699946)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (lf 6936804533563976614036) (lf 6107603027) (lf 9445818464106941382832)) (node (node (lf 12819112095) (lf 16107044871) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 14698496154) (lf 3449251))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 128104984289417) (lf 136352864600136) (lf 128104984289417) (lf 128104984289417)) (lf 56630151028807) (lf 1908841)) (node (node (lf 46730922074131) (lf 3424613) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 1053955576194228418) (lf 69826572574767)) (node (node (lf 50031738707987) (lf 10201636888) (lf 50031738707987) (lf 50031738707987)) (lf 104465954128038) (lf 1531270608053633044) (lf 206716307046456)) (node (node (lf 2885984291) (lf 14227767313) (lf 2885984291) (lf 2885984291)) (lf 12685107381) (lf 14832803997) (lf 3211535))) (node (node (node (lf 1417361) (lf 3424579) (lf 1417361) (lf 1417361)) (node (lf 129204227498147) (lf 128657491050586) (lf 129204227498147) (lf 129204227498147)) (lf 7896134315035445444742) (lf 7047028777)) (node (node (lf 117108525703317) (lf 3309933) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 14832738501) (lf 132507192058063)) (node (node (lf 981886983818403986) (lf 15436128358) (lf 981886983818403986) (lf 981886983818403986)) (lf 11511308765289616048152) (lf 119311441649815) (lf 13946306040904549089338)) (node (node (lf 2751766563) (lf 92369177608216) (lf 2751766563) (lf 2751766563)) (lf 12819325087) (lf 663585) (lf 3424537)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 131952670539816) (lf 96218610196643) (lf 96218610196643)) (lf 5570617411) (lf 811045)) (node (node (lf 1433759) (lf 3195219) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 119311039013061) (lf 1925227)) (node (node (lf 14429642899) (lf 3424633) (lf 14429642899) (lf 14429642899)) (lf 31339638464533) (lf 62127843418185) (lf 62129856716849)) (node (node (lf 14832345237) (lf 13422362631) (lf 14832345237) (lf 14832345237)) (lf 94905178124558541550665754) (lf 1117012018828214424) (lf 141304291852528))) (node (node (node (lf 1220741) (lf 3195187) (lf 1220741) (lf 1220741)) (node (lf 57727649128457) (lf 119859250413626) (lf 57727649128457) (lf 57727649128457)) (lf 5704884293) (lf 131407277777095)) (node (node (lf 3422724115) (lf 3277151) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 12175328513094859710530) (lf 876621)) (node (node (lf 119309428007063) (lf 3441023) (lf 119309428007063) (lf 119309428007063)) (lf 846776247694688404) (lf 5839151171) (lf 1007667)) (node (node (lf 855771900802187414) (lf 17046683655) (lf 855771900802187414) (lf 855771900802187414)) (lf 855786745484361882) (lf 6241869853) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 3309885) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 126458065109076) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687948871) (lf 7047274537)) (node (node (lf 46731190542357) (lf 3359079) (lf 46731190542357) (lf 46731190542357)) (lf 7583703087) (lf 630859) (lf 69826438324303)) (node (node (lf 10404369013426501148690) (lf 12080685108) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104465551376534) (lf 121510599237781) (lf 136904835801273)) (node (node (lf 87650737709102135901454371) (lf 14630469649) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12685058205) (lf 1040475) (lf 3326223))) (node (node (node (lf 1679493) (lf 3211591) (lf 1679493) (lf 1679493)) (node (lf 129205167055019) (lf 128658296356966) (lf 129205167055019) (lf 129205167055019)) (lf 44535120453701) (lf 66527500509225)) (node (node (lf 7822122132367603810436) (lf 3309935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840787) (lf 663631) (lf 140203773485287)) (node (node (lf 4093878299) (lf 16107217008) (lf 4093878299) (lf 4093878299)) (lf 12416524441) (lf 118761685827734) (lf 17181671612)) (node (node (lf 3557105701) (lf 116558433779736) (lf 3557105701) (lf 3557105701)) (lf 17114325167) (lf 843875) (lf 3162395)))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 109963242962996) (lf 15503532199) (lf 15503532199)) (lf 15235326147) (lf 1603338648525766692)) (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 128107668906121) (lf 131407411962059)) (node (node (lf 18143619751945) (lf 3539321) (lf 18143619751945) (lf 18143619751945)) (lf 11363446580124630417428) (lf 114912858317001) (lf 132507192074449)) (node (node (lf 4228128799) (lf 14362001415) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 6241869851) (lf 3219847))) (node (node (node (lf 73735) (lf 3473717) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582280) (lf 136351925076026) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111747322053) (lf 131407143526567)) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 120410282221763) (lf 1639371844128178220)) (node (node (lf 7969714099905612644488) (lf 57349) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416606359) (lf 102157552558725185994768402) (lf 1666398938913718322)) (node (node (lf 2214830105) (lf 11274616849) (lf 2214830105) (lf 2214830105)) (lf 4094124061) (lf 6241820701) (lf 3326217))) (node (node (node (lf 7379454313395251101828) (lf 3375425) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831894059) (lf 139652204838996) (lf 58827831894059) (lf 58827831894059)) (lf 127007083520195) (lf 66527500755017)) (node (node (lf 83418980732527781374738436) (lf 3506535) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91882494582086001678942224) (lf 6241755205) (lf 110620845065368920025317422)) (node (node (lf 120409073885339) (lf 13422862408) (lf 120409073885339) (lf 120409073885339)) (lf 8120639541) (lf 120960776315028) (lf 136904768684216)) (node (node (lf 11476983971) (lf 15704342545) (lf 11476983971) (lf 11476983971)) (lf 4228341791) (lf 712735) (lf 3227925))) (node (node (node (lf 918828892453732484) (lf 3408201) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064430763) (lf 131957099724906) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101424440460528091144) (lf 136904835915977)) (node (node (lf 47830433718291) (lf 3441009) (lf 47830433718291) (lf 47830433718291)) (lf 12148170915) (lf 909391) (lf 140203773485231)) (node (node (lf 4093878293) (lf 17046741118) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 119311441764505) (lf 8523833407)) (node (node (lf 99517145063587) (lf 128653061865496) (lf 99517145063587) (lf 99517145063587)) (lf 4228259873) (lf 7181492323) (lf 3391773)))) (node (node (node (node (lf 1597603) (lf 3195179) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 126455917625396) (lf 15503581351) (lf 15503581351)) (lf 1017924579749298371) (lf 13208364209916567371814)) (node (node (lf 663569) (lf 3359063) (lf 663569) (lf 663569)) (lf 3288719403) (lf 8560262138234951729288) (lf 130857656139978)) (node (node (lf 10330428900450345598984) (lf 3219847) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103915996995749) (lf 1080978823360118928) (lf 1153054011731804368)) (node (node (lf 253975) (lf 15435874311) (lf 253975) (lf 253975)) (lf 103916399583387) (lf 14765744330) (lf 3293443))) (node (node (node (lf 1122439) (lf 3359035) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 119860189937736) (lf 128105521160359) (lf 128105521160359)) (lf 954875284611965060) (lf 1071984270166999206)) (node (node (lf 12013756563) (lf 3514795) (lf 12013756563) (lf 12013756563)) (lf 16040452267) (lf 129206509461699) (lf 69826572574823)) (node (node (lf 7969822190145161560200) (lf 1187845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819259559) (lf 46734814781461) (lf 25233924200)) (node (node (lf 88521290514576) (lf 12482723857) (lf 88521290514576) (lf 88521290514576)) (lf 4094074909) (lf 121510733455517) (lf 3260685))) (node (node (node (lf 368669) (lf 3506497) (lf 368669) (lf 368669)) (node (lf 10994736881380318609451) (lf 131955757547606) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 118211393151171) (lf 7584161865)) (node (node (lf 99516339626131) (lf 3457387) (lf 99516339626131) (lf 99516339626131)) (lf 797232803100295312) (lf 13758980293) (lf 140203907735787)) (node (node (lf 120409073868947) (lf 14362386518) (lf 120409073868947) (lf 120409073868947)) (lf 3825541145) (lf 1761367) (lf 8523833403)) (node (node (lf 15235113123) (lf 16643981329) (lf 15235113123) (lf 15235113123)) (lf 69823216705583) (lf 8523538463) (lf 3227927))) (node (node (node (lf 647215) (lf 3539273) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 139654083887216) (lf 3020251173) (lf 3020251173)) (lf 119310502125765) (lf 136905372803241)) (node (node (lf 10256777031044682629126) (lf 3359091) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1466515) (lf 13893198023) (lf 9372026984762366017710)) (node (node (lf 10805813403) (lf 10200743943) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 136903762026697) (lf 17181958382)) (node (node (lf 810740302977712260) (lf 98967321215016) (lf 810740302977712260) (lf 810740302977712260)) (lf 1441185969646010400) (lf 15772475619) (lf 3359011))))) (node (node (node (node (node (lf 548883) (lf 3309861) (lf 548883) (lf 548883)) (node (lf 56628003266595) (lf 119858042454056) (lf 56628003266595) (lf 56628003266595)) (lf 4765294659) (lf 1053968771877191842)) (node (node (lf 1302663) (lf 3178833) (lf 1302663) (lf 1302663)) (lf 4094009381) (lf 128107668906183) (lf 1080992019110232232)) (node (node (lf 14429659287) (lf 3252619) (lf 14429659287) (lf 14429659287)) (lf 33538661834789) (lf 5436465225) (lf 1974385)) (node (node (lf 12684894365) (lf 12080701492) (lf 12684894365) (lf 12684894365)) (lf 67624193450027) (lf 977398781112287384) (lf 17249067249))) (node (node (node (lf 303109) (lf 3244337) (lf 303109) (lf 303109)) (node (lf 31338833174537) (lf 109963645616186) (lf 31338833174537) (lf 31338833174537)) (lf 46734412161093) (lf 131407277777123)) (node (node (lf 1204243) (lf 3277149) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 58829174300739) (lf 925803)) (node (node (lf 119307817394327) (lf 3359103) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163571364) (lf 5704933443) (lf 1153054011328954544)) (node (node (lf 10671579287) (lf 16107233392) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 1810525) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 3522875) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 139651399532616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687899719) (lf 7584161895)) (node (node (lf 46731190509587) (lf 3457381) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 1053962173398221003) (lf 69826438324327)) (node (node (lf 10404224882845128286226) (lf 11274616837) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954128022) (lf 12544200348022960848916) (lf 141303956185305)) (node (node (lf 2886000675) (lf 14228267092) (lf 2886000675) (lf 2886000675)) (lf 12685107373) (lf 995415378645057692) (lf 3244303))) (node (node (node (lf 1679505) (lf 3490115) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 131956025983066) (lf 129205167038635) (lf 129205167038635)) (lf 8486430125394151096454) (lf 66528037642313)) (node (node (lf 117110136316053) (lf 3342701) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 990906280989769924) (lf 132507192058031)) (node (node (lf 1286173) (lf 15704342533) (lf 1286173) (lf 1286173)) (lf 12416622761) (lf 14497276102) (lf 17248788669)) (node (node (lf 3557072931) (lf 98966247473176) (lf 3557072931) (lf 3557072931)) (lf 17114325179) (lf 6241787937) (lf 3473689)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 11342766243) (lf 136350717116456) (lf 11342766243) (lf 11342766243)) (lf 97322144410151951708749891) (lf 6644342821)) (node (node (lf 1695903) (lf 3277139) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 128107132035269) (lf 7449960523)) (node (node (lf 14429708439) (lf 3449251) (lf 14429708439) (lf 14429708439)) (lf 33538661720085) (lf 7583965261) (lf 7583965233)) (node (node (lf 14832607389) (lf 13422878792) (lf 14832607389) (lf 14832607389)) (lf 94905178124558541550600218) (lf 1794139) (lf 3162371))) (node (node (node (lf 1351813) (lf 3375413) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582308) (lf 126456320278586) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 97926090784102505085681668) (lf 131407277777063)) (node (node (lf 5570207763) (lf 3318163) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 12175328519692063703115) (lf 876589)) (node (node (lf 119307280490633) (lf 3473791) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163456660) (lf 5839151123) (lf 811091)) (node (node (lf 1318945) (lf 17046757502) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 51133398294605) (lf 3178761))) (node (node (node (lf 110512261243017) (lf 3244351) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 128657088397396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98530627489893313900199942) (lf 66528037642343)) (node (node (lf 46732801155093) (lf 3408231) (lf 46732801155093) (lf 46732801155093)) (lf 3288703017) (lf 5436448837) (lf 69826438324271)) (node (node (lf 102815008792731) (lf 12482723845) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 119311307415701) (lf 140754200363224)) (node (node (lf 11208532131) (lf 14630920282) (lf 11208532131) (lf 11208532131)) (lf 851282596235411612) (lf 745503) (lf 3522835))) (node (node (node (lf 1417373) (lf 3227975) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 131956831289446) (lf 129205167022243) (lf 129205167022243)) (lf 40136939708425) (lf 136905372803303)) (node (node (lf 7822230220957683957892) (lf 3342703) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11289668610479358230546) (lf 5302214727) (lf 131407411994831)) (node (node (lf 2214830101) (lf 16643981317) (lf 2214830101) (lf 2214830101)) (lf 16711622825) (lf 14430027926) (lf 1802428)) (node (node (lf 3557138469) (lf 117657945423896) (lf 3557138469) (lf 3557138469)) (lf 17114325151) (lf 876643) (lf 3195163)))) (node (node (node (node (lf 1597575) (lf 3506473) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 116560312827956) (lf 11745419427) (lf 11745419427)) (lf 13624729795) (lf 1892455)) (node (node (lf 139273) (lf 3473749) (lf 139273) (lf 139273)) (lf 12684992677) (lf 8560262142083443769540) (lf 131407411962027)) (node (node (lf 10330320810210796666888) (lf 3162491) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363464594523139899412) (lf 132505178595529) (lf 141303419314385)) (node (node (lf 270367) (lf 14362402902) (lf 270367) (lf 270367)) (lf 105016045559963) (lf 6107586587) (lf 3227907))) (node (node (node (lf 188423) (lf 3506485) (lf 188423) (lf 188423)) (node (lf 89464347826477860678565896) (lf 139650460008506) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 918844288368394372) (lf 127008828350631)) (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 129206375243971) (lf 1957999)) (node (node (lf 7969822190145161576596) (lf 1105925) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819308711) (lf 1744981) (lf 1859763)) (node (node (lf 2214830105) (lf 11275477032) (lf 2214830105) (lf 2214830105)) (lf 33539064504365) (lf 12839352759550854397980) (lf 3178765))) (node (node (node (lf 237585) (lf 3408193) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 119861129461846) (lf 58827831861283) (lf 58827831861283)) (lf 118211393167559) (lf 66527500754985)) (node (node (lf 83418980840616371454885892) (lf 3539303) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97318524526761) (lf 630853) (lf 110621361578709332567638062)) (node (node (lf 102815008776339) (lf 14227767301) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 118761551593620) (lf 1153058409375531192)) (node (node (lf 12013854883) (lf 15704662122) (lf 12013854883) (lf 12013854883)) (lf 8523341883) (lf 1040463) (lf 3277077))) (node (node (node (lf 253969) (lf 3424585) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 136355146301546) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12101532526851584983048) (lf 136904835915945)) (node (node (lf 47830836387863) (lf 3457393) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 14027448523) (lf 140203773452495)) (node (node (lf 6241361941) (lf 1187847) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 136903762043081) (lf 8523735103)) (node (node (lf 99517413499043) (lf 131951596797976) (lf 99517413499043) (lf 99517413499043)) (lf 4094042145) (lf 6913024067) (lf 3440925)))) (node (node (node (node (lf 873787397950718084) (lf 3244331) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 128654940913716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1613893) (lf 108202919607636519910162470)) (node (node (lf 1187977) (lf 3424599) (lf 1187977) (lf 1187977)) (lf 3288719399) (lf 8560262142083443769480) (lf 130857656139946)) (node (node (lf 10330428900450345582600) (lf 3277179) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103915996995733) (lf 1080978823360086160) (lf 1153054011731804336)) (node (node (lf 516127) (lf 15436144742) (lf 516127) (lf 516127)) (lf 105015911276699) (lf 14765744282) (lf 3326211))) (node (node (node (lf 1237127) (lf 3391803) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 126457259802696) (lf 128104447402121) (lf 128104447402121)) (lf 1630279) (lf 1044962122311188646)) (node (node (lf 801725406134829203) (lf 3539297) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226791) (lf 129207314800843) (lf 62129856897103)) (node (node (lf 1269787) (lf 1089553) (lf 1269787) (lf 1269787)) (lf 12819259543) (lf 51132995510293) (lf 206716307046456)) (node (node (lf 88521156264080) (lf 12483436602) (lf 88521156264080) (lf 88521156264080)) (lf 11658617006051033448476) (lf 14832853197) (lf 3293453))) (node (node (node (lf 630813) (lf 3522881) (lf 630813) (lf 630813)) (node (lf 102816082665643) (lf 136353804124246) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173379) (lf 7584161833)) (node (node (lf 117108525670547) (lf 3539307) (lf 117108525670547) (lf 117108525670547)) (lf 1080961229026328720) (lf 14832738507) (lf 132507192090831)) (node (node (lf 837756402579759250) (lf 14630469637) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639529) (lf 5839151175) (lf 8255266907)) (node (node (lf 8338730055520019054755) (lf 16644186232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705567) (lf 12913288354633530064926) (lf 3277079))) (node (node (node (lf 9961593105864873607174) (lf 3162443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 139654620758136) (lf 4094009387) (lf 4094009387)) (lf 128106595147973) (lf 132506789159081)) (node (node (lf 10268893331) (lf 3391859) (lf 10268893331) (lf 10268893331)) (lf 12550824099) (lf 16040714443) (lf 8855513644349823500462)) (node (node (lf 10537361557) (lf 10201653272) (lf 10537361557) (lf 10537361557)) (lf 34638710399027) (lf 119311307448473) (lf 140754603065534)) (node (node (lf 810742502000967812) (lf 102265856147496) (lf 810742502000967812) (lf 810742502000967812)) (lf 1441185969645944864) (lf 15504007363) (lf 3391779))))))
set_option maxRecDepth 524288 in
private def p2108816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x258c59a86bd118e1de43d3892e97ab2f544b14bff87961daa5efc5f50c9e2f2e223861a970f1a441c74b278b761dba3e6cb2712de0d8401280230e82244c3d487e917ed1e8603f87a10f99205640a8879170d2c9e59380f317be2f2a58fc6450052008c5cc867712a62c7c4b14be5919a24a44394bcb81e62c9c5f581bb00520094011811f0fc61f9c3d187a71126205443c8b8712962f2c1d7876d0b4e15244ab85bb17c92ebe39b869e965b174c4b94b2781e6256c5d78bff165a2ffc49b802106a6252c3c28b8105e225cc3ae875b0eb2253c4af89670e722c9c5598c0f897e05742d24bff8e5600a401280230376047c3f187a31126151457d8956975f256c0798bff181e2cb660b857712a60d3c014802306ba251c596875112c6191433e896b0a222cd45d7847a982f0d3c3a94c0f86a6303c4a583d11701303e2b4857712a61e144b9835d128e2cb46078962978b2f142a44c159126249445a4c0f969a1e2c4b54b4d8052008c28886511699301e5e0887697ff256c0798c0717fe15cc4ab8c0f07a200a40138025004606ec08f87e317021e8c4a58c139062224c18a8c118e661512607c57312ae00a401280230376047c3f187e50f461e9444988590a920ff4606c5a7075e1db2605c41108cd302631b8738980f256c0798029004a008c5ff857712a606ec08f87e70f4e21e43c5896b0a2211d4602c43f0add300e4a98c018a2211ea5ffc95b17fb03cc2b44bfb86d61d525fcc0f315f52fde0dd811e97eb0f143b74bd597aa2cd25f9c15d07592fc6322872690331eac40c4813921e204a5f7c2bf07e118c64b186310ad52fb649387ad118218525efcbdf17d7174c5df4be996b62bfa59ac029004e2cd25efc34f0052008c1a9835d1296251c58582150ea2258c322868112a62c7e5ef8447163e23525f3c6210bd61ce25f2c5c912bd2f8e35e8be18bda186a5efc64504020854340896312a6111c5eec5ed0c412f6e5c6895697b317b435e86470c392f5e10a863c970f00a4013802316160dac10087510c8a2e3c1198b8712a52b8e17c8ae297ab2eb44084bd38dee1df25e8c45b0c752f3e10a8b60979b2d044594bcb804e0094011811f06322f265d987e2978f0afc0494bc5912a2f0e2f48bc18f4a22da5dfc78512e52ef6337874e97770dac3a94bb99766215a5dbc20116152ed63f487a917692e3e01380230c8a1a045c74bb592261d025d9c92510612ec6288896a975f21d45d6c92511852eae08f8913175322f43f44ba78e1217a25d2cb9b0e7d2e8e33d874e8c4b1b1c3124ba1886a154a5cfc7a512192e7641287ed92321fb25cdc90d121e21625ccc68116952e5e27a8778972b0bcc1d34b9380fe05243e287ef923a1fba5c8c3c5074d2e3e1198946971b00a40128b8497171c2c1fd4b89875e1daa5c3c477128e111c10a8962970b148c2a24b838a8a255a5c0c2f106d60d1a5bfc7a710292df625f85a496f710cc2a94b7988c215ba5bbc5c30ed12cb61b78b2c96eb15cc3a94b2d842a19dc1a48b2d08c22a3a58ac029004a2c525b9c5770e9d2cc6598881496e30f143b54b6f8d6e18f25b6cb69062120e63d5883896cf2d9c4494b6b8f5a249c3bc4b6990622d9e3d18b6592161d025b1c74312162494418831496c30bc41b3834896bf1ea444c4b5d8a2211ec43a87a3118618525adc54516b3231c47c889696af0c545aac89916a722f441b4b5190ea2d3e4928892969b1af423d8779168221ca5a5c3750ea92d2618a8615168f2b6c41a4b458d7a1d143bc8b4392122d064948926967717b459d4b3f8c362cf65818908967700a4013861515d61d0a59cc90d121e23d259bc4450c352cd62f68614966721e4598c8f912212cbe4848740965b24dc0108b2b85fa0bec00f4b29920e203241ec7ad10792c9e49e893707ca0f8c0494b258ce21b8c3204b2385ca2c86013802506292c465888814963f11dc58ec7a910f52c6e22684f50c352c6622d863e962f241c4374b158a4a1512589c5710ad52c463d389110e852c3e3a18ae995d220c2586c52512ad2c2e178836b069113ae23b84eb08f52c2622d85770ad52c1e3f9882191d62082582c82f160724a44664b0189ca01d257fc42b0c292bf626f876895f715cc2b44af9853a096257ac50115e92bde13786a495eb0b0c0494af38f121df2578c601003d2bbe2f7869287370e6c2cf4aed8dd21e1c3be4aeb91862ba6492890a95cf23e44694ae58182150a571c3e7074d2b861f5878295bf1edc56a4add82ba167a56dc7a7118d2b663958ad78856150256ac6b300c12b4e1f3878295a317f439c4acf8f0e1b743bf4acd8f26002a565c0c90a852b262a087ad11212ab600581ef15592b1e2df8074958b0bfc180801e958715e42b54ac18f0a1e0255fc7c5157b01843ca87b895771ae430e4ab98f22032455bc78f00152ad630184c10d452ace3018605003d2ac60688aaf80162ab6030878f155724643db4aa98f8624644434aa7878e1dba552c4bf0b392a3e39b8a8e9547116c2b34aa18976107254fc00b00fe1e4c48e87c4953b1f1403f4a9b882a104c34e4a9986da04ea54bc43f0c412a56083856a9527193c39f4a9188b62a3e10a863e951b196c39f4a8b8cb61cf2544c1f506552a1e327873c950b29343278a5095072a0c538864714f52a0e324865b14dd2a060af800d00e9) (q (ReplayFast.packedGroup 6 0x2b36005880b0f2724743c94abf8376100a3cac795084a2b32555cabf00fd249e0308aab10110a1e1438281080518464eb861118a51c161b782508c23224c0f089d70bde18443828c750e96277c39e89090f5a23344938c771376079c3c389e30d8e1d6411089770146027c04a861d0c360804125867f138611143bc82ab033e203603f87c70f3220341044c798d2613342554c7793ae0d9c63ac5ef0146027c123825104021d1c4ef873d12121eb4466861d0d8e2e163c389e28e0b185c44981e113ae17bc05280a3013e021404186110d5e1ab439187270d6e1c1433e867f13be1dac3b48b85048e080430e8c73919a1eb4484873c98df148c4e54b85875e277c4e188930c22088447f88310bde0d3c3a189090f5a233430e861b0386111c22089cb170a16ec2ba89cf13661d7c637873518e60d9c4dd4c7385ca26fc638c3e70f0131be4bb893d012a1ccc299800b0f1e1e443db880300c207c4636c0cb06252e164e18447139610fc2b7812d0b1918460f080a3013e1914324864b0c2209444ef89c306ea15f42bb85831376271c4e589b3019e2e12635c6b704021872634c35505ca0ec41884c6798a6275a632c67318a5318e371872298c317bc3a1890912161eb43d188fd10621cd418983110a52149c06881e703de002c3c786ad0f22317e3db806098bb0d3c3a14c5b8e0a1c8a62cc1ed15fd315e05280a30e4d315630d89d298a71a9c4ed4c458b9a3112628c24b136d313e05280a30dc61c82626c5770b06272c4d98c4b8a4631260678542988f0d6c3a04c458b3a273a621c3d10749310620f849a956f1e4455b4c3f8e7a033c61ecc39122530ee32d89da98732d7c2a14c37819e0c4a61ac07f0daa1f2c45788ec9867041c561487f923221fa618c41309ba10ea617c215049d30b6272843a9833306432e865f140130ae3238a58985300fc021856f132d309e0528726984b19945234c238cca2552610c357183f011c08f4c1d94c215cc52a4c19948619945064c178b4a16742b780b90b82057a609c569090615ba563c5c1158d302622c863a980715d42b54bbf8ce218f25dbc3550e812ec6575873c97070f441a34b5d841e0d22596cb9f0e7921e647c8878963f0bc4195487b92221cf223acc090add0fce151840084632d3c48540018f9a250c4b78b2d069e00043a8887b0ea500064b78001165a1ca40148027004608c44a58351128e0fcc32286810cfa254c5ae896a846325bc596834f0f9a250c079893d126e008423a874704622e0c4ad8b8116162c7c5df4b8381e625bc0008b2d069e11d43a3823112a619143958029004a008c5c1895717621512118c645004e008c5cc867b1826251c4b588c305a61e8c4088b0b040208c2596c00112de1f344a18bb7165a21ec600c3710ea52fe61bb8752965b1cb43958029004e00945f5894b062a20dc3d4874f11322cb25f5c3770ea12ede000872d0e5200a4013802507e619145db8b4912952ede4b780010e520fcc5f587490e8e1cac3e6894301e624f449b8029004a00845db854512ae039c09c8055047e2c2a5f5c6450052009c5edc8970f4e231c30a4b8397f225ba1f9c3f308e92cb62c08b8288eb25bc3e689430eaa15ec4ad8475165918c62fe863a88eb00043958029004a1f344a1896f0b02255c2a288930f4621d42bd895b0b06254c011878912d6144423a43f3983e25ba000c96f0c6200043e6894307e621ec60b4b8f8c4224d6100834890f7191401480230b02160c2bd895712a6256c5d88b8c87e70d3c3a840018c6225bc000887b0c8a0d444a386770d0219f44b1895312d62cd446187a311e61e144b986bd0a221c441f98c1890f70d3c43d8beb12b521ee3e6894301f715ec3aa4001929618c44b78001069e2e3c3a386450f9a250c079893d126e009c011802117022c2c10080fb12d621ec4a382d3046220443d188931186304c02a813901ce2f6a43dc747163d03ee33e8c02800325bc318834f12962e3c32287cd01e6009c0118001126a03ec5c08b0b0fb608043c8883b06ca0884601896b05a608c440888170f461ea4461887b1826254c4b5802900463002609c6450cea306a601c7470f9a250c079893d126e008433d8bbf80aa04ec09c8185034a06f25c7c7cd12861d542bd8bbf12b518c64b786310f9a250c5c7895b06e200a401187510c8a1d4c2c18c0312a62ec644988970f461e9c43a88c7176211ea601c58117b52bce36e8af2971f1f344a1857b183e1d4a318c96f17d625bc318894b0f9a250c079895b0af6307c57d895718261e8c43a802900461e2c3aa896b0c8a2e3c6014c138052009c0128c12971f191401380250cea2e3c4b18201166a231c1a487a705c620d418a4bb1983a2ec260fc7cd06e2250a40ac929113918c631887cd12860ddc0798c1f0ea616044ab8b8d112e1e9c40a4c1f8c621f344a1837701e624f449b8021177e1d1c60f897317022c2c1f78201163e2e3c02a813b027206140de4c1f8ba618c25dfc7cd12860ddc01480230ba625cc3c4896b0eaa16042c1895712a62e3428888930f4621d423ac56108e92ede5db8b8e8c63256c3e6894306ee15ec3a98631177d2f5616982368c63256c3e6894306ee15ec3a9875501e62e0458583d104022e3c4a9878b12d62d343184b8f8c8a19d45ea8b8e983b19143378c1b966a258a60cc6450cee) (ReplayFast.packedGroup 6 0x74c39c47a593ae1e9466d867b18a5336e663878518f731ec4eb4cd98d6e186a66bc0a3013e0dbc6174c5b8d4e316c4ed4cd58b7616723d2c9c313ae18443d289c718a6333e66a8c5b93ae029405180850106333c3a3866f18b5335665c8cd38b7617244e74c278f1223346134ccd86de0d223d2c5ef19a51e8e30889d70bde03043d289b3199a271c3d1857b0b06272c4e18cd38a4610ac2a288970f4e231c57f86a70c8a33464ed8ccf8f1631ea3d1c9df13ae18443d289b3199a271c2f787a3139615e44e18bb18cc22ec457f47a393be275c3d289b3199a030409880a3013e1e8c32286630c9226dc61789d28f47271c39e890b0f46224c65a85a7199533362ba854d1396332e35389db199332e4663c5d313c533161d7876e99870dd43a84cb58a46150a613c9d70bde02940518c270e4619bc35b8bcb13a5327e10d864296b32d642a447a58f4a044c042806700c625043b7854d0b8e03b400d80b7192b13142d247a98f0e1daa3d2c1130182275c2f780a50146018c4a083af192a277c35389db0f520c8c19083c5193e26fc65a8909121624343d687a30f4a233444988591982278c3c38cb90e46169c2a686b70dc6271c07689d30a8602d430d8523087e15bc4e54cc186c232fe1eb8cbd83760ff265cc7870ed11ea664a89df075e044c060861100ca018c4a089bb01d60d6c00c831903fe20c43d1890b0f521d0a65ac3610e85327e051809f0c8a198c12889b6992b044c4eb80a50146018c4a086a713b61e2c3938c890cde153407880ed063e324600c801b190f181c39c485f92660ff43d5c7ab10bd320e363861a8c23275c30887a30fc6215c4678c9513be32442f781e1196a26dc0f689bb014a028c65c80c11976272c65e89b30b02160c09289c71386148c21586650a8a22443d688fd190e0c9c3538b0b068e320c4ed82010ece1c8c3a886b70c5e327a65ec9b7197203040f0835d196e0bc40798327075e0d1c1e881bb06ba047c11483f8997715dc2bd89c3136606ec023835d023d32e60f08b1e9923325464889de996f06ec08c4cb58146027c12382510402191433e867713b62aec4e94c8f86d6323a382c0a3013e1c1264ac6110f46242c64a4ca993a63296324873c9947111c31047a98146027c32286630f5226da650c6450e793276363861c992b0784051809f0f1e26dc39e86450f5309441a787408f1f198c39e461193ae18444db8c9513be1ea43c78c9d136607b44dd83af0cc60d3c3a1890d0f4a216448487ad119a17bc1e289bf03760ff420183d107ae0b4c11189e313b61e1c3bf86b70dc6327e30e89d2993b07b41b489ba8f1f18444db81ed137607846598ca30f1d324e2968ab68f5318444db81ed137607843d48c8f85e20c9a3d4c78f192a277c30889b70cc607840f689bb0f5226cc0f08ca88f53039c58f47918a5e0bb439a478f992a1e6430889b703da26ec0f281eb11fe224c4eb86ad138e148c2ae81e10b121e3c30985408f1f17bc2918c8712ee24f404a85b500c21edc3c8878f06d2324c1938425078a002c4df82ed191d1e6630889b703da26ec4e58c9f06d2078430889b703da07ac0f28c951396327c3cc89c7136626ec44989d7010a019c03189410f52030419080ed0036029c05b84c50d5a25dc49e8095193a1094005878f0f221edc03085b50a8614942d289ce993b327462ec5a70edd1ea64eb8c9513be18444db866303c207b40f589cb193e1e644e386ad13660d3c4dd8977127a025462e890d12261e943d488590fd232943b783af19420f1406280cd137e06ec03083fd08061edc1ea82290f2204743ed80fc994b18444db81ed137632544ef8663193e31740f08ca499670bc419647999366272c4db89df0cc614dc2b889c318ba243448987a50f52216445b87e90f3132c62d38caf883e15623ccc047069e26ec4bb893d012a0bc40dd811f023a0304054832d075e0ff4201819b059203f43ed87dd0f221e643e887c701ae01fc0bb85070bd132964d9834f121a1e9442c82f1065a0ebc1e28767137e06ec1fe83d107ae1e044f14c9f8c2226dc0f281eb1126275c4bb893d012a327c4d985790aea270c4e3842b0d5a329406085490a8a32b62da8cab8a4e14a45574ca58142027c0838132993f18444db8c9513be198c0f689bb03c2275c64f8ca519533284653c0c1163d32961978ca38a9a1dba650c3af1941327e08981ed137607940f581e1138e327c1d786ad194625ec4a080c1191a0cac20282f505ee007a651c66319430d8c0dd8745121a244c3d287a910b21fa42018229023d327e0318941064e0cbc17b80ec993b15242a086ad1939325630889b703da26ec0f281eb11fe224c0f089d70c26324464a89cb0af615cc4d989c70d5a1a9c4ed8c890b4e15242a08c9d8a4e323264ac9d7192632544e34c9b8cde1e2c3a84c99863e1dba64bc9290fc132564eb85ef0d4e276c64485bb0a9a273c195852b190d324e2f78523190e1514060832a9923275c3a5874d18f5323e3b08734991b25dc49e8095018a03345574c8b8cde313a644c78b0ed1321e17182f30e6a1d844df4c85875e0c9a641c08301020f141f88c818f0a1da263fc7590ec2278c1f389be98fb16ec3b44c7b98ae314a632c5770ae6270c21589c68c2318444e981e113ae028c04f8c65042a092a63bc1b50196046263ac3d10699))) (q (ReplayFast.packedGroup 6 0x1f1c30a8907080e21bc2274d8397860434040894112f635d65598d749a6711d44ed8bc301020214033878718b62fc46b687810efa274c35b8d330e7a244447c88d30c3610fc2b783e7067e305c39c841b0989360600d80b9192911d65e185bb08e935fe6678d7d8eb21de2667c6bd0d76274c2fe89d698c307745598272906302040318d7688eb2f0c66785a708ea274c5438911121a23e448788d310b222dc63088311a5734ac5a2c4170b4a35e439c48318b4e2f0c66789c708ea274c543890b124a244447c88d3121a243c42c88b718c22364418864f0e0e020c04080850ade041c4d98d7d13ae1bfc2fa86b90e720b8c17c833f05e226fc60b878313761d8425189e306b6033c3498b4507020c4a6bec081128225ec6ba4d2b96561ce2630c9d30c9e25044bd8c610ade04346954c618e6e17ac4e9897b010a10fc2b284190c42186c23382010af20d241a689b3069e0f440dd85e90e1a100223acbc3138e333c042806718c215e408389c30ade199c2308b2b08ea1ce42d285fd098935ee5998472965725044bd8b2a88eb041c6bc873908ea17ac578834902ba0d3c1b4836d137e26ec4db82e5076233ea6bcc08100c60be46bbc2fd02bd31865e189c7199e1cec4bb8095010225044bd893d1366163422d856f021a2bc439c82e305f20d041788d73137e18fc4dd89d70ec219141ad83b118c135d639c8d738ade043417c82fb182e130400f4d718106021439c8341067e190c3c087009adf1bb43be4d4385f21ce266cccd90d3934864a0897b08c23482683c42b0a91333e2d38bc30b76271c667873d121a243c45b8913117a1fa448888f911a6159c2b481071a0d345e39c832d0832074c00f4d07936603cc21f894112f604340dd83610bd2046428880cf138626ec22d82f113a61ce42f58ab30c361ae44eb4ccf8cce341c4e14bc380c6019c2e389cf1a822f0c4a0897b00ce159c2b48ccf13a62a8c23084370aae02d46904ccf9786273c66789df1a86276c2e689e30ace10fc2b48d170cb625044bd85ed1526244447c88d30c361adc35c878313ae0cfc0868d6595661ce26a1c9cf1aca350c6b6c7870dc61df26b4cae7114135966b289cf0f0e350a6b2c9d3139e17344f1877d0d6e333c4ef85ed0c922f0c4e7873d122223e4469861b087e159c6a04ccf978635946b489e30f0201940318ccf0ed535ae3768d289ad317344e74d2f814a028c6974d67869e0ff41fd81bb05a626cc1bc89b69acb273c3c28d429ac703cc09a89b29ac32d0c39f4d5f883e3302683c0a5013e19143278d07093d357649787111ab723e447b4d598a2211ca6abc34f027a26ca6aac66719831cf4118854096a70bdc39c489991322d4c1894c3d86c2029405187270ed619141d78743187a24344dd890f078a216466089be9aa70f5c3bc4d518efa1adc6a689d3088e33b45f04d4f8e7a242c492889315ad353637186ed18cd352e3e3807e9a932cfc39e4d4797120ff25e1c9cf00c6019c2e38bc30aea3502627c07f0f9223ac3ef80f897872f0c62789df0ae6350269bcac51a112fc605280a317e1313e2e689e31366169c62789db1a6e351c2b88d409a6f24342e4890f139622dc2b889c31953144462ac1bb0bd1313e2e689e30f0e32a448888f911a617244e58571138615bc3be8c4f087e1adc3718d3318a932a66548d369a8f1cec4e1858b189e351668b874497872f0c6a1c5cd13c531ee17887389787169c6a085710aea15cc4e189b313be345c5e187810efa0cfc39c85eb1a86274c31386ed18f52f0e62787870e8a276c486851103762f0a6a1cc4f136603cc3be86b703761d14488890d122623e448788bd11a622dc3f4861b0bd211c408e4c4f8c8a195433389d3189e276a654c6e3195122ee45e88ba9a8317244e54d3f8036057464a4d3d8932270a69dc1db0e710e8e26085a507462ad269cc7370d3934de05280a319421c8269ac3e70efd34ce37186dd13a617d44eb4d318ce217b44e94d2f8d6e1c8a696c0e7027934ae5598d298d4e275a693c0a1013e041c692c3710275348e1e7876a9a43007c57882fb0e71347e35c8d1d8bea186a68dc785177534560608d149a332e241884d178142027c1a783611366041c2ba813a9807041c6014d15883e155a689c1ed0c29344634b83ac9a1f15ec5fc4d0d8f1619bc3934d0b814a028c3904d0985f609c2683c45b13a53416052809f1a07116c33a8577093d34062bb875499ff033c18a4cfd925a234648788d099f707b41888b4715fd2d9e5b38542987b033c61e874299f317f434e4cf7820e26ca67ac3610e8133ce0318941020e04340764cdd86260be466e4cf18032006c30347a78c8a1e9a677c0a5013e02144bd8067128211a421d849a99db1e1432286470c9a1d444ed89b718b60de41ba87a51366033c4dd4af192f625042ff8af099d7028404f834f06c204ec4d94bc197822432674c1ed0631339e02381ed17a93396169823499c724245db4ce1902a242266fc66d0e8533761d889be99a3030406783291375333e5dd83e7079d316e05280a30dba1c8a3d6c9d70f4e1a9c66847a793ae316c30889d70bde1e9c35389db0cf6270c57f8ccf138d1e9e46087ad0f4e19ec61389c299a7148c2a047a78e8e1da43d38cd3138d1e9e2d388c70f4e225c3a380850106148c2a0842b138619d437f877c99b7) (q (ReplayFast.packedGroup 6 0x148c4bb80a50146027c04a893d194a33044858911121a107c49288f9121e126c47f88d310b2174c4f187b70f0e316c33f89d7136e0d7c39187a90d6e0ebc30e820504061e041e883e718fe0ff44df879103662a7a3dbc5a7068211d45e185bb0aba271c29189df118616242c2843f0c923304216809f014a107c24d8ca5121624944498543018224344878859122223e446988f7089a17b430b8977012a24f44ed86851a5217543dc861d0f8a0db435980610f6e24643e1807f059a1c442f28977012a24f4359870f00c21edc48c87c300fe0aac20083ff06aa0ebc62b47c58182028404f894112f603444dd837302660bc407f8d648f733294486890f116e25dc04a86c100fe1f1448e87b9174e025449e81b915a923361728310918f2f6c2a048c3938e174c4f185ed0c92185c291855d014a027c040806312f602146528cc11222242420f842b11f224a463389c311a6227424c86210ac611a410080f30036105c2d28c3d02be1f961f3834c88eb230c4ed847513a61f941a08bc30b76169c46389bb1a36331a463c6470bda271c29180a1013e0204031894100ce174c4f187850f022d644638c670c36233c469892511f2224c45085430ac603040678d62918f10ec618801b082a169439c839f02bd227e323842b08e62d442a047e5918e1e145e1878107a2230c4ed85a7068216ec4e385230fca233c46689251252224c42a85410856227a3f2c8c313b62f0c46387850f020f441a085bb138e1f94449892510ae354444fc9c30b06305c4d947e59186276c5e188c70f0a1e041e8847513a62d642d383410b76271c44f890f0fc9305e5c48c26913f1e1429180a5013e21642f686470c3615042a1843f088e107c4e18583189a126c4d989bb0e9a309c1d782f119a11f965e183410b4e16ec4e385230a8211d44e988c313b6191c20f8bc3068211d44e985bb138e230c4ed88c70f0a2d6444f89c30b0626cc3f280a5013e305c21f844b0ac2126c34089b70bda10b41ae8cb70c3a080c3598c8c982f11d44e988c313b61e1460b489f913e1e143c0852300ca018c22386510ac6188c07982010ed60f9c58583ce984f06ec6b383fd0ea20d7434089b695931e143be48c3978616ec4e3847513a60d043c588c718b6230c67687ac91872f0c2dd89c70682148c2d388c30c8a19ec4e1842b1592309a633c0a5013e10fc2238d3c98af26ec1788328982f2f845acc6b70d7a1df44f14af185f20d32463ccc7068120c613786a288eb11d42fe8bc307471ce459584c10b4a0e8c4184895921e2252462c7851add11d64eb84750cde314a23ac47511870d043a787a78f0a331a319c90f118911d61a087a718ce1e2c62b4341978602044a0897b139611d44ef88c30c6615bc4638739068235cc57889d30c7e1d1c3378d7095e32f0c2dd89c7139611d44ef88c30af626cc463873912f618cc04082f11376033c4a08d7313ae169c2fa86110aee270c632864b16b21852463c9cb08ea277c5e186330ade230c2bb89c30af626cc2dd89c70102018c4a0808500ce169c2f5873715e2274c6798d81182e03b420d88c699e7272c3198c978ade2ace4a0897b021a2aca60bc56f15e2274c39b85eb0aee270c2bd89b3138e02040318941010a019c6c084c501da231e60b8c650c96184430a88c711f2225c2a480cf13760dac1e2832895e302140338af10bfa3602319c9cb08ea277c461857712f6021464b841908ce18cc2fe8c66992f34ac5e148c388ea277c4e5856911861e143c083390ea5230e5e189cb08ea277c2b3843f0ad203cc2dd89c7128225ec4f18d27021a26cc61e87390bd62acc4eb8af11186274c3a9874f17761b1c1a786451376186c06788cd0376325c08c48c3928225ec4e5847513be2f0c2b4810d0ace30f439c8ab313ae16ec4e38d27136633cc4f180f30ece1e2c4ed81bb11860f4419c832919a226ec1a98d7f023234264968cd9921e1f9261ecd7919b22caa461c08100c625044bd808500ce1cdc4618c3d074a057a66cc4170b4930f661e873898c31a6c2d24c418e66150a61ecab3083232525a2c5ed0c9a344a43bc90f10ed2cfe2b88aa2958b10fc66c48c3810601944a0897b18c121be389869c8fd317ac63d47c78f8e32923ccc7390d3a1a7c2608d368c672f0c0418065128225ec042806708c218cc39c8ac51062169426286db1a121a7a23ac9cb08ea276c3cc856f0ad21fa42308b2b0e7218ce31486331a151fa65e1897b010a1fa42bc846708322d123f4c47513b6274c21f8bc30b761cec4d9858d19ea114c24389111656342c47c87390d6e234c2f586490c351e665e185bb138e272c699847513b625044bd80f3021a33cc08389b30f3210fc690886f0ece33d41b081bb122622f43f48119019e26ec1788d1690df274c5e185bb138e278c2d38d2f06c2315c3a08645122223e4469861b0e5e30f23e3c5ed167d1e664e58107021a2f0c2dd847513b61cec2b3858d0f322bc4338863f06821ce23ccc9d30c92272c08689d310de041c39d8bc30b76159c2c689c708ea276c2d387c70f3121be5e18d3313c602044a0897b0d8e35d44eb47c7814a027c3978d31188233023cccbc3139634cc4f185bb020e1cf4486890f125a244447c88d31216249446189d30e76159c2c6846b12ee025430d861d1b06275c3ac85d90bae1de4155807f0f32) (ReplayFast.packedGroup 6 0x2cec64ec5cd17c7174c52b4b3b94c226be2e48a6a9357098435049a78a1e1424555448d891a124439049a38cc628424cfc26f0d3d266e021803f0ad5265e2fa8c9c932700bc016832a931f181417a87389317180c39c49878bfe18ea02ac09f00a9260e2ab818d0aa525fe086834692f7010c020864292f30cac1948961852e07ea49dc57d126f19d43aa492985ca0d440f68310924b0bec17e89029247130420e492183760d74201491f8c8e2f8a48ec4751911246e3248b3a803f25b400f491992ba246248bc959122d243e4b8890e920f25d4483490592d22412481c955120524064a6890091ff251447f48fd92ca23f2475c94911d5238e4a888e2917b258445e40939282024a457c941115d229649f88a4807b00ac01e4033927200ca429c02110a50ac61588d8a80ab00ac02a405180560142029c02b00a5012e04b804a8093025c024404d812e0132025c0350095012601a8048809b00d402640939276024a00bc0170125005600a80928027004c049401f934e007a48cc997003d245e4c9801e921f26ac00f4907935e007a482c9a3003d240e4c7801e9203261c00f48ff92fe007a47ec99f003d23ae4c1801e91c7262c00f48bd9336007a457c97b003d22964bc801e8113022400f4087810e007a021c043003d0106020801e807b00f400f40338066007a429c937003d022e045801e807f00fc00f406190a60182005c85300151ed642987b480ff22bc03f479d915e1e723ecc8af0fb11ef647587bc8f3f23ac3cf479b91d61e6a414c8eb10511e5e4838796900b241c40247dd920e1f723eac9070fa91ece48387b290cf247443347fb923a1fea177c91d05dd228e48e88e291032474440481d923a20723e9c91d0fa5219648c88649037246440d4809923220223edc9190fb51ffe48787fe8ff3243c3fc488f924a23fa207c925081d073649281cc82f724940bd4861924a229241fc925107d1ff649487fc8f9f24a43e747f590c21fd23e5c8610f9502ce43080b2908f218442347eb90c21faa3fbc8bd0fed1f2645e87c8911b22f44514765923e1d92433c91b0ec9219648b876490c7248c3b2482d92421d9239ac9050e69200648187348fff240439a47fd91fa1cd229ac88f0a691fee4468534881f218c20747f990ca103a3fbc867081d0bbe41682ee839b1ffc0e647f5900207323e7c7fd039905ee3fa817a8f971fec0bd47c98ff205ea3e0c7f702f502ce3e780b280ff1f2c03f47bd8f9201fa030c7c100c11eee3dd80608f3f1ef4030400b8f3e002a3cec79d00151e6e3cd800a8f2f1e5c0054af78c0a2bda67dc66519f5315e0218c56992302f46484c178bda305a63bc35318ed2f7e35c8bde8c4b17d43124c4d80863132633c2fb18cd2e461798b9097e31e1c5f842d581360b5206ac02501a9035e01280d683e3009c0f840fd806e03f207cc03701f1082601c8208841700e4105444f8076113a228c03b08a110be014842e8097008c025404980460122289c09d0a250136011804c81a700940694d8b8146362a693c57b1a4d302e0218c0a98b71e1c62d4cd78cee335a616c0311859147e052851e88d3010c234446580861192233c04308cd10e6018843880ab00f402a4521814a148228dc0a50a351476052851c81d700b407540ed805a03b2077c02d01dd0b7605182dc85c3028c1704051807a01420dfc0a1037d014e01e805295f309ec57c4af580862bd2088c03f022103c601680f085bf028c16f41bd814206f210fc041043d10ee018843a886f00c421b443d806210f20ffc02f03fd07ee01781fa83fb00bc0fe47b989ba1ee2618c0311861362e14682de9b1306ec1a983fc9b0f12fc3514d8588c6190a6c1c4bf0d3935fe38f84fb0e4d2cb63308b2c91f312fc2fe86ef0d39237647c88dc9af32e7c3a04d75809e04f26b9c201087e18fa419c90f1065236649288d89ae3099c1d247c38f8601fa68ec4471a39359e0d785e89acb05dc1894d6398ba17a23dfc061115e1efa6a8c87908f11e4e3c9800a975f2ebc1d24d3d84da0e9269bc6810ea134ce027813283af075c0ea83a49a631adc3c147578d0215dc3ab4aa98a262aa403f4d2f84de0e92695c41f0c29348622985669a371a9c5274ced99da186a680c6811a01345e34087549a2712f420e4cf38a56292a676c72f0ac5334603f87c30f5d32362fe869e90d724644354c7f842a0d12633c21b0699315e23284f90a021c82626c3e515e92db63968b6c987b17142e18074985301c403983ce984f041c2b44c178c921cfc59e862097b70cac193818b01d92f1e33e8cc291ff23fc39a434195da1e241a0855d0f021df461486eb07de024a5e1c041178d2bc61f38af0974f1bac1f4877e974700b4018855696b3149456b4ad58aee2e8a486c1ed11ef10ac46348d3852a0f3a461c2b50e3d22762b98554868315741a08cb891270fbc3c047c58bda17bc53647c392321f0a3dcc41309891e6601680310ab11e463c887988f6f278c6b689da8f33274c1a085d313c62f0c0418065128225ec6b689db1a5217f437687988f230d045e185bb138e148c2ae847513be25dc04a85a70c9217b4461858902261e44652890b1222242449288f91252224c469889d0a86186c58d86210ac60ab405485d5189d1e461a0844b089a10fc5e185bb08ea15742d389df118616142f68649138e)))) (q (q (ReplayFast.packedGroup 6 0x388c2118e450f2d36865d98bad05ca07b43318e1f1b41391629480c916cd108e29384230a8120a65cf884082d30b941eb83b11c72163c03e88291c761de435b85d30bae176472288cd105e20e45d9883d122a215c1c6838b07fa0fec09f81690552026416382d3059e1d0453d896f135227e452f87230f86317c2d28107099213dc609851a9c8b01f40f688289c8727e44d8897d0e82242c41f8e41871a2e4c1c54e3b925a20cc6ee8e2f05ca2c8449987ab125620fc5cf83d7076238cc1fd838d0716233418982c904560714064873d029226a46fec7f10fe61e5c41085fb04b520a6172858f136a260450783d7076220a43a08779121617642eb8bb3107e38bc189838d071603245c9407d80fa0d446fe4e379366349c4e54dfd80fa37f40f685d30eee0df435b82e50ed61da41d78c290b8223341e7882f17660a5441e8857071a04fc71d86b71b120fec1698e369c771c7c391867b0a3613dc2d24b0782922c1c12d4e3780d627dc71b8a5c9bfb38ec6fe8d529c7f17bc52d4e3d8af6251271dc1ed00f917ee29385fb0ffd01f62e98a0500fa0d3c3a9857b06a6279203ec9b71292174c5028769158e17042df82e506fa01f435b8777076238dc4f28e39819e36245dc83129c6f15ec2b48567020a04040af85a509fa105c262899b1c6b1814132869e80fb26dc4a48769158e09e42ec8981128e26d42c783d700fa1de2414c9330f5624ac41f892d10660ec41eb8981128e26d42c788cd1c6620a403e4e338762363e0d983fc90530edc172827d07ae0e2a03ec92d106638bc49987ab125620fc17283d70762363c1fd838d062601f405581490fe620a43cf86b105a938c629187fe9c5f0b941dc8e2581a20c4a6c7c9330f5624ac41f892d10660b941eb83b1071a0e2c18983fb0156052414e8d8e9b932d246e4875d1be137265a48dc91c4938b600b8013008138ae26686929c531fbc40e825b072202ac0a44e27808e11ea712cdf118fa38945294e0b83da17b43698e0a9c4b280c1ac8991138a17642eb8e178e8237ee4858915176620fc3d582e507ae0ec46fd4e0f8d4e29ea587c1ed0cc62c3c4664dc99b922d226e7c9330f5624ac41f892d10660b941eb83b11b9d37266e48df198fa29526e4c2e50b1e31f44e38959140627144c885d90bae174c52487690b7e2b1c6f883d70762383c6e4877910b2215c419883f06260e341c580ab02d62e4e1548b929c1f0ec4172892d125624cc419883f0f5637ee189838d07f636241fe80ab02d20b2406a87d51a9537c61a783570ea615ec4f64dc98ed60ebc14a83d707f636243bc82d313da1adc528857b15aa1c8c6e4856696932d246cece0f144916be2d78d9c9b5f1b6c31d4dad908e24ca5a4cdf1167636945a48973135a27845088a5514d614946d78dad14fd36be52a85a90a4a284417281ed1c2e30044fd4b499be22cec6d28dfb169217346d78a4a9c4716d42d98abc9c430d646eec2e51bb936be1ac874112162ecc5d6873b05ca07b43318daf1c3f0c5470ec72f0a7a18525a4cda50b9a292c5a48a689c371fac46b4b7390f21f9a5a4c5cd05ca07b45a48b731c2e386a5b9cb490b9a178c70d81ed139a26644af82e506ae033c6d083150fc620bc61087fd147a17b42bb8db314c52d262e682e516922dcc70dcc0113e12dce0f68357019e0c5441a883715ce2d7c2a4842b147a15dc6d98ad50ace298c533843f123d2d2639781ed0bc614ec29c8b7313e215ec3a787530c8a0d3c5a44e19968e0c525b9c1ed06ae0c5441a883715b62ea430a8c210c8a2dcc51e4e1786ae2d5e0678b571891385641989289c27149c2948ab69c23199457f4ad78a4a16a456b4dfd925a20cc5c488cc980315ec6004df19be237f4707c5cd1435383629987969c0328542888a209bfb37c459d8dfd1b7e3802705c615153a382626b8abc9c0f352c702c7dd01f9380e35a806111cd38062e68a690ae61d4c1eb892907622ecc42b8d8906e227c26ffc40708a137f66f88dfb8b9a281a6fcc6a7141937de3538a669beb15cc3a74df393a226745554df196762844512892907620d4441b883917662ea448a88571be629fc2b98afb0e9e1d4c0798ded05a637c433d8a7c9be7268c39f4df18ea62844523834f06e227ec0238def837604726f6c92106e227ea6f5c6a714f934565d68bb30c2a345418a4de98aea309a6f3c531111d37961028203153d378e5c483129bc30b4c1fd4ddf820e0d1a6eec3b703d307a41884ddb85a624826ecca750a2229026ebc18f0b8d375606785a90a85374e1648aaa9ba30b4c1a883fa9b9f0c4c1c68d8907fa05a40558193029203543ea87f09b9b14042324dcb8a961da26e4c4f90a35371e39b83469b8b0d643a04dc394fe37065088dbf925236f65748bb69b7716046004db9828a2aba6dbc51108f136d62be8db38cea1d3a6d8cd991459273e4e780170026005445e4daf92be26644e68a0714d236b60f683590e8236844854dab8bda17bc52686ed149d36a62c18c009b4f0dc43a84da58eba1d8c535473585ca1cd441c89289b47169c3b44da185ca2d3c5d9888f062a23342f885f301a203241db8ab718be367e2d98d9d885a15026cdc5ed14b136662e48a2a9b2f286c6cac5c91431364e5258d918b9229226c7c7ef153936361af835513f924a61d889289b171d743ad8a2c9677) (q (ReplayFast.packedGroup 6 0x4fc1eb8e871bf70b941d88d89071a20fc42b482190420d6c3a0890b107e1734001875d05ca37ec50385bb0b3e04fc1eb8e409bf720841ad87411216175c2ec85cd000614dc3ae83d71cc626644e68dfa9cc720fc3ae82e50b76167c09f8e409b6f00ec01a8db7131938860608d65998a0c4a410c0031042173475485d31d1635944d88dc59bd227226b2c5d31d560d646e2890b17663594591883f1c42169c2cf813f0bae1d741728e631c8135961728d649d532cec6f489f090433aa404e8099104226d2754c5d31d5228146f489e49d53174c7548eab92fa37a44ca4ea986b237142eb85d90a6e1d746fd4e41998a0e325c9c2e506260e341c580c903322e4a001c00304ff17345038dbf14d1000e13f800297831adc5e04d658772359213fc5a705ca39045078a030b3e04fc4c08947136a175c2ec875d07ae1de413f88411d4f2e7c6c6874084ff0e4c1c6827f0552388c54e4e6387be136455e4e43887e11e2720c5e30b4e1d74172859f027e0f5c1d8838d107a21541a883fc876f0ec41c64003876e000a70bc1e306290ede2c7875d05ca17642eb8e17136a251c4c08a0f14060d6c62380cf12162d3c5d985491c5e0c4c18a83b71c8639043bc4e438bae38241ef4e178bae17643ae83571c2e27144c88a531bf6311a636c2e5077231b270bc35707ae32361728e628007000c5078a031302251c4da875d05ca17642eb83d70ef236341d88e450e82242c5a78bb3107e31a4717838b038a09f41548b489783094c34f40038eba17642eb8003138a264452983591c2d000e3ae83d70ef2000c04e809913ba20862f48bc11b89000e70a86b70ba61d74172884100060ee4753838b071a27e452f8253027e041c2cf85a50ad215bc2df841709fa15e42338c8d0989000e2eb85d90b1e1d74172800313f20d6472283b11c85000e42c88410ba6175c2ec858f0eba0b941d8835107f60ff41c5838d05920b3c2f2800313522a743f781491a8e2d5456540038b1e39146e28149121624443f98bb310f22b9c41087bd119a00ec001803500722654115825b08f2265c4c68e5b13393a9e1ac874115d238ba710c3591c410f7e1ef83dd1539110e283844308f13a961c5838f05da0522751c3630da63a8c50e866d167e2852751c2a30da60ab450e8235167e011c50a4ea185f60d1a74fc9bb0026005c00a89009d3b32ac2a04e9b949a1af45284e99833e174454e4e978bda193430a4e958fde0522749cb6906253a4600a88ea9d173a2c4f24e8f81560352746c015121d3a1e74389f89d17174c6f48a049d131b1c5384e878ba637a452f47cd8ae616044f7411b804a008c3e6811a9d0b27b46d08a489d07041c09c4e81906e2ea408d4e778bfa18f2734c7f3029138865b48e20961f0d64587431781a20c5a6a3c2e51c5e0c4c0648148959714a45654b498f8639a454e407d969201f45128d4718fa285a6a3c9fd1cee288c1eb8d4706ba279c6008e7f8ba62862700c2ed156d36ce2f78a1e9a8f1d744dd894d0ba628643b485a7158e30044f381bb1a8e21545b586b70ed60ebc14a83fd10ba22ec2f485051b661c8c7004db395aa15dc6d98e7d94421af450e4e7b943e1aec5104e79819a047a73bc75d137226144a589fd07ae198c39e890b1222242448a8b4f16fe21e45a087ab0ef2174c27a85d9143236343ca81e503d623b416484010bca394c73ac1bb13cd394e7368107142a15bc215843f08e523b63e18a9d1c46378c5b38541085a109462f80c70f251e565a78bad137226144a58e4b153a01fc4768e531cea279c0dd83fd076a0ecc72480c51c3a1e5273ace6d142939ce21584769ce319c45e84e6f9bc63302736c579184d39ae3e18a9d1c4639ac6f18b669cd703340628e6998be108c3c947959cce1ff430a82eb0f29399e2f985f10f2539967118c491bc7149c29487928bcf20dc5d48b5f106a21e456d80cf008e10ac7268c210bce11ea6e4c7c3153a352c3cb8c5f1c46108a6e0c1d504e136862bd8c2680fb37241728b4900fa1cac3ae8a111b4227ec1ab80cf1bc620dc5af8da3189136863ae8a110e561ca46d08a7f06a225d44f183b1022627844d6897305ca370423585831b6629cc0f689290c9a20d441b8adb16fe2d7c3b486150b4e2b1c216842504f2150c72fc0d10192317c3dd8ab70f66080c02582329b8333ec5234da18eba37026afc5a71abd01f603e8a1106a20b946d08e5f13f6398e1d88e389cbb148c5304da19422368453f89e1135a25cc1728e5d14c2397c4fd80cf07620f4c1ea8313106e2ecc5af8857196a174449085b50b661f0c1678c5e9cbf28446d08a7f06e21d4c2c18a4703da397a730c8991969397e1d888cd106a20dc56d8b5f1b46393272ec2e5076230044fd80cf03760c4c41b8bb31752215c6108921148e0b4c56a8a7c9cb305241c64da186b21d0448589e1135a25cc6d0416985f60bf4483407d80fa05a472c8d8d141d396e0838e569cb30d440b44e578af2116c2b54e558436118c7164e538cca2eb45a78aff1c9a17bc2f68e230d661b52728c097013608da727c13f0b3d393621586650a821cbc57f4e4b85460ab41174e478e82242c5a78e469c83079c3a0890b176638bc41f82e51c8a392c1878e409c971d044858b4f16ce1524709842d18bd39263e18a9d18be388c21685489c8f1f0c6a58a9d18be) (ReplayFast.packedGroup 6 0x3c7c049494195921e143c082c3128201ac034806d07de024c5408f1f89fe169278ec2f911c53c6e37583ed0efd2d561888b550a813c6656581ef03ce3c5e0688f15885a3c4e2128aae9e2315cc5d14f0f837a04ca786c3771e17039c1944f09875e0cb26b4c5631ad218825f2cbe508f13c1e27c84689e0b112c2268a9e9e070f2c1e6807496031dac3b483cb079a2c026eac5251ba93c0629180cf1132151277fc3a705220eb277ec2a5038e096277dc2d30cd21c4277cc73106213bde1f383a4955b079c5564daf8bfa36ba77ac5f305ce223a779c36b06893bc601d8abd1dcd3bbe0bc828315793bb61898b550a853bae37b87829dd317fc30089049dcf13c4772c19f15393b8e10a836f04993b8606182e906252aee2fa8aba9dbf10d47144edd802a005c01f4edb8db618f276cc52d0f253b5e18a8ed5968e3a5a769c09d012e11ec4e04ed1816a03aa767c27d07153b360678c471d972ba4189427d838a09f412d4ec98cce1cf2740cce10e812c86064879680030094011800116423a044a14e6b96be200261bc353186d399e3538a5a9ca72d542a24829871620a439f4dff8192399a6e1c09d01361c426aec75d07ba1b143bc4ab983da39423cac03b006e158a18bc2e507720c5a06bcab918bd02ee1d88de080fb370c512875d13fa01f406b878b14420f5c16985cd0bb2175c2e98a1b14321e5450a866b0a2202ec6ae877881771e2c510851113fa19ac50c82d31372261451286b70d8a1aec35e87a1143e287443885fd0d3a1ce42608dff13ce15ec2b480bb1202076c34f4dff845a011c42c88771bfd1e562bb8567087e116c50e86bd0ef224b4468891e845b0d740e5c1bb0801035e6e18a250eba26e44c2894b13fa288c06b8a17039619b439e890b12222424489891516fe21e45a088bb0f5636341eb8b970ef2174c2ec8a19045a279c083856f087e10ac3ca8e5308ee17941148400845b0f5c0dd8cbf08020ed41d982c9153a388c55e850b0bd1072e6e18a231b1a370c50a8a250396279c2e98e6d1431072e6e18a2301ae285c3a089150f56244c5d4890916822444573890b107e2d3c512875d137226144a589fd00fa1e3438383d70b9a06ec65f8b970ef2174c20083b5076617641648e6b153a1e846a5800500120bac3f7887111de1f740a4844f072603f412b81cb038e047436a822d0c413b1e0f28e6a9d8717e4101861c81af370c5118d8d1b86288c4fe8ec30cc61cf448a87ab12262ea44848b4112222dfc2358a250eba0f5c5cb87790ba617342ec8a19143616ec2ce80d713ce15d42a98ea38826137421b40d78a6e26e44c28047037632fc751811f023a0ed454e80a90fa6035a761cdc31d862852762c6b315793b0e6e18a250b9a174c50d8a190b76167c2b88dfb1cda208275ec59f1bdb20842ac4dc3800628444f089ad12e601f46e1878b14fa0ec41a882d303da24a432f883517662dfc42b8237045e24842018ded07f6011415589fb035e06e475e8a610d621acc55e8e989d831ecc3dd450f83760352284c5090a1e06cc1e98aaa83c7078c2394ebf832e17a275cc253027e0e426e1c0031b853aa63538a789c5315c42a94e158aea15526fdc5bb0aa937764d88da11391269e70a89f68f9b02744d341e3902a21ca001c00303c60f5c3e68a030ba628146468da113c932361a98c8c8f9b000c0f1837d0b9a174c5038a050b7615cc57d859f0aaa069c05c882101ca057a0f1c00300fa1f340f14dd186e203ea6a3c67517a1078e3ae82e50f16351c75c83d707620d4416983fb10b2215c42a8833107e2d0418988cd1bba0e343bc8b9702d6078c0cc85cd0d8a1aec4cc89cd1c522a726a3c58f1bf63aa4496892b126620fc3d58dd11a8d3af6083857b027524de2c189369d770ebc1c64d25820e15ec6924dfd8b0619d41b887549a8f20cc3ae82e514a226944b583d707620d4471983fb062623341c6838b1bba0b2405581e31bfa351a754c58f0eba0b9475485d907ae0ec41a882d30ef20fec36286bb10b2215c419883f1bba0c4c466838d071602ac0b581e3160d3aa64fb85d31c2b368452e4dfb9c2a21647564aa38aee2a8a3e6c7cd1bf537461eb83b11ba137ee6fd85cd1d513ae62e68a669bf701f40018eb11bf53a8627c851c9bf70d5c3c583d70eba0b943bc8b970b9a17644cc89cd14ce0ec47568dfb0d8a21643de88330fe631b418980c302910cce19987388f9b0f5c0018eb906fa16ec2e987cd0b3a167c2aa85531042039406d841306e237a40af89190352069c7504eb98b761d747278dfa9d6f104423f84369d4f227471dc8210b3d09fe331873e8007000c7538a0f06a209fa3ecc5b501a232d213fc27f00061f647538a0f14a61d742c78e3a9d4f3a9c4964dcf85fa1ce23ecc0030a6e17343ec8dce9d6b10fc6014eb38d4e29da758c9331d5f1eac756c3d71af30ec46c447d9800624b45cf8ead188e14dc6bc8a07151624cc3d5892b107e24b4419875d05ca36341eb83b118d20e341c583fb06260a040a18145053a0b5406a87d9105535e66bc80029d5b000c75685370b1e373e507875d06a2373a756c92d173e2eda6bcc92d06b235e2755c2fb1d17181439c4dff88f237fc7134e87808e11da731c8210b45388671085589c8300d401c81ed046520860bf80b701d5000e001875d0b9a208453485bb0b3e))) (q (ReplayFast.packedGroup 6 0xd140798107040225742918fab888e35a27d4c343026606940de4fa7869e1d443c482b293270c6c4c94fa5805600bc771c6771dc53e761a7831b005a00bc7ce4f31805a00ac1e883431e620ffa7d1c31b0692190c079843f08c625747d0c5230ac53e7e10a8c7f1f2a091a7cec3551f370cac4a64f998de61e0a7cbc3430add3e5615a82de9f271e0c389878092830fb44a04f91857e087a6f7c011001e00346f78047120615f44ac8f8f8376033c08c4f8d875e0f4465e4f8b85d2223a7c4c21f06993e1e083837a9f070aac7c14f858392070c1884927924e08227c1c29f07f53e061b383449eff253418d802d005e3c227bec1bb1ef717a427685129ef317a47bbc70f08053dd618d802d005e3dce1e2832c977b1e2c5de4f7185a63dbe288871083d30eec0f44f6d87d20e92140c3bb06220a041fd4f6b819202ca7b4c3bd03723d627b3c7850ed53d962ba85569ec709b41d64f619d8201227afc57517453d76278861a9eb709b41f483ac9c4b0ef47124f598e822e6c1fe4f558cee1d527a9c5a70f313d0e3c98ee69133033c44c8c4a8bcf033c2f34b5583da19945aa4f419bc62a72434c6cd0f8510be43487af0096033c2174f3d8156051a268c42909a211ca78fc7411d3b33842b14a81806200b47a2484b8f3e212a204c409095516562b7857108cd14263fe89088637003c006801105e2240418d890f1e7a242c5d982f912a231a40f7850903ce2a0400f86b11eaa169c48988bb169e24fc49c80210c261c3c7a085e912b206e474e4509801e003400882f112020be44a883b11e3e165479e89150f5624446ad8f431502007c49f89390042100c38883fb0372142276bc4fd01251656008800f001a0bc448082f912a23d4c4ba8ed70b2a25627a9c011001e003479e82f912a20bc448083b10d6e24543d58f59128a1e0c1988f529eb336247abc3d10f0538ce1ea8e329ea701a4016802b1ea53d5617c82f100d601a41e7876e9ea70fbc19f8f0e82e310040b883fa82e73d441fe817302de32d27a8c17902ea32d27a7c5790ad1331666283fa9e9b33141fe4f41806200b4008800f001a2e8c2ac85bb0b4e22f42f481bb0b923d027a5c913117624446ad871107ea17a27a4c1e71bc50e661cc82709e8f04cc4a24f438022003c0068a81003e0c6c32d890e9e8325142ba89189e772af40ce8a9c9e3b07bc1dd83109503003400780111e3a003400780111e762564540897505e224042cac3b10b293cee5408f3a9e7b3cf478fc011001e003418d890f06aa3c7a791c26d0d3d2a063c38a811e463d0c7a089749e8b16ec2ac4f4395023d0c4858bb30022003c006831b121e0d3c17182f105f224044a88ed7076224a44ac89491d9a0db44a24f4395020d3c79e4f2395020d3c79e8011001e003479189750d6e24245a08f1d1aa71d746a94f239e462a027a0c3310efd3cfe36d8e708c172d3c447860b0a8106de0db85e89e7b0044007800d06363cce3a0890e95030044007800d1e66245c5408f3b9dae25d2540c78107de2a0479cc6e90ef93cce5c48f329e6f116c4b24f33801e003400882f112020c6c487835505c63ccc76688fe9e67003c006801105e224042ca89750636243c1aa8011001e003418d890f005a00ac3a089150f563cdc79981329e6f06bc1fe8f3587a21e02799c33f0f01165617c89510eba0f5c008800f001a0c6c487835505c624fc49c80210e82242c4848915169e2ecc41f8b410f560c4c1888e2f07160e343bc8b9707f603240e28281055206645c9859516913cc60d781329daf00c40168011001e00342ac85bb1ca7173445e4dd183760ff442c8b9f19e9359637586e901250c6e18d8f1e873f384c40181f086370e7c18d8d65128a15ec7418749073e35946e889449c7b17c42f98ab69acb0e7c78889591aca38f42bb842b12a938f6006800f00220c6c3c58e3d12063a84006800f00220c6c3c283030d0201f478e4e3d9aca0e7c788842b12b13596171839f1e222564006800f00220c6c3c58353019e394c4aa8e3d1aca1d2c3a382b311d6179e0f685e706290ace035802b005e093412882b305bd35961cf8f1112b2003400780110636033c0dd878b003e0b8c1a98e5312aa14445e285a71dae20dc6b24ed797522ff65fe81189ca70044007800d0aee3a84340867511d623f40f68ed69c7b0044007800d06361e2c00f839f0c8a197448185771d410c6e18d8751073e3c444ac874f0aee0d3c008800d001e15ec47f80cf12aa10ac7988e3d06de252271ec95505c607b46118b5588562bfc18a872f1ca50c6e18d839f069e0d4c71e875286370c6c4aa839f1e222564215800d001e00441718b551e5e23fc06787690ed6169c1d788990a913cc617188c911962d7c41c8313181a1522797c57b1e5b0de43a94b55863625541cf8f1112b21914006800f00220b8c47581ed16aa232c41c8d1896ab07b421582e315fe1cbc3b4876b0b4e0ebc5aa431b873e15dc3a9831b0ed53cae169822e9d0700b40158e829e530d4c47f4f278be217cc5574f25888e347a18dc31b00d601a417c83ce9e470cc43c04f0186a60ec4780439f873e25720d1c13d0272068c0de4f218d4e007a750c031005601b424e8ea109413c7e178894c95030fb4049494187de024a1cfc011001e00342e985c912ea22f43c28ac90f020b0c4a083eb073e) (q (ReplayFast.packedGroup 6 0x3c006849b0a0a3bec35386b70d7a2414318896481271e644ac85230022003c0068c0d121e049c00f8f0f0cb61d144888ae71212205418d843f123e158c4b280f308b20d1c0498516824f049c4a8800f001a00444c9890107620b94606890f0f322564787831b1e62240c19285171f5e0d1c1a2890b176624a41898949019e084469189448a2f2544007800d0022264c48083b1084630344878f0f005600bc1e88741161e24544a487ab04a20b1c1fd432588460044007800d181a243c3cc89591e1e00c40158517093610fc22b845912ba23f4291874119c23eea093c423063600c4016802b0022003c006802f1e8e0c94480812712323cc44818fad0126145c22b849a9f5b0044007800d181a243c3cc89591e1e0c6c7d7834712262ea47c7409387ca0f8c0494f3188460044007800d181a243c3cc89591e1e00ac017866108561d144858915175a2d3c5d987ab01ae2524126821504a223f416385ed15fe079c0f78fa3019e0c3c4a28f311f59049e7a3800f001a0044017831b005a0c944808423181a243c3cc89591e1e00ac2918741121624245d68b4f1766205409389550cc2035c4a4824d042a23f42238fba824f1e644ac8011001e0034606890f1e1e1d0448488150a46108c18d8127087e158c7dd80f312ca0d1c1a4821d08b20f9404941278aba00c4016802b0936127428b8589024e04cc08185d3012625d437583e30f053eee787831b0ac6305c07989349e8f0ebc7a389751f4f0f9c7d84f9f887e305a7a3c00f001a00447ba89010f3225647878011001e0034606890f0e8224543d5891317523d1c7c78fa69e8f0c6c034802d00560d1c1e883e51b1206f47a34f8f8022003c00680f3020e3e3c47f4423863600b401784231f35348e081809288473c3c008800f001a303448786450e8a244443c8b7f12162ecc5a78bad0f32256449c80211a4625b47cf89490cfe19cc4aa88fd085617b457f828903ce3e8c06480cf01a23eec26984d9084611ec55b87af00913eee49f893900422af462f87b1156e01247dcc44108ed3e8e5d98b4f127e24e401085450a921ccc70984d91c4a317a7cfc645127e24e4008800f004200340f680d7120619c447e8e97085a109476b82e905ce2adc3cb8e5f06320eec1de87ba9cbf109421681ed127e24e401080cf085e397c14282369daf07b449f893900420c540f480cf1cbd035e0f6893f127200842158aff1c9a1cbc39885f30be213642a28e2503d2035a691cf0f0022003c0068c0d121e19143a28909102a24445bf890b17661e644ac831b0e0e348c475868503da0b4c3538929045e241447182010bfa0d141f283e301261bbc7d14d238e0e3c3c008800f001a303448786450e8a2444573879912b20c6c69188fd0d063b5c1a285ed040218745ec86b70f0625d276bc011001a003c3838d2311fa24543d5891115ce01ac016802b005e0f447ca824704020d0c5ec897507ce254417283b11d9a0ff44a281af1a65348e18d806b005600bc7cf4c0d981a25d44c9806b00d21e146918e838f0a31c270dcac107a20f9c6468950981b003c0068011132624043cc89590636386c3a987511d0623fc76b834706920f441008c0d12061a0433a8f90981b0034008800f0376033c2158c0d184225247d2867d11fa007c2888bd9178a235c2d387ab0eda3ede1d78d88981b033c3f18cd9169e21646838c0d1b113b5e0dd80cf1e1e0044007800d01e604643f18b4f0ba624642bb89551b46341a741ce831f4d386e7d38011001e00343c5801f132624043cc89591e1e0c6c74188ff019e06ec70d88b7117e336446887ab023203cc1a3834907a208042008bd905a625947d289489c370044006800f1d0623fc0dd879912b2264c48080cf0f16007c70d831b001a003c008879912b216a445e87390b4e3a0c47f81bb13262404067878b1e1e17842cf859d1f6e1f9c42d81191d5a03cc47183470ade056c1f18ed69f6f0044006800f1d0623fc00f887915ce3edc2bb874712aa0acc215865d1c4e23aa7dbc011001e00343aa8567087e18a448f88fc9c373c3c018802b0022003c00685e90a0a14444818577094212642b48675087e03cc47e81191c36247a5c1c0f317051e66008800d001e1e647888f9c8f330044006800f0f32243a7d4c5c911791e66008800d001e3ea447f899312023ca448c87991f6b0f447878011001e00345408ba3117a15c44aa86610e8a24542e687ab12ea35e41f388e28f330034008800f1f523ca448c88ff03763ebc48988bb15022e8c3cc88bd0ae2169c4aa8fb38bd21734288897512da3ec63c387809f5f3c3c18d8745194a198c4b28c7f12913ca6007800d00223ca2093c31b00d2049c0de81a5068d3ea6034802d0056068c007800d002215d47cec95d1e53172454088bc9e1f0044007800d069e3c3c48b8f29121e264c1aa89009e530d3c008800f001a264c4808f2900d200b4015858103453c3e1a78011001e00344c989011e523c3c4ba8f9d12e23ea47d84e838af63a0a7d4c00f001a00441a78993120201a4016802b06a225247d48fae9f630d3c18d8347020e3e9e2e9895c9e1f003c0068011069e3e744b8899312020d441a98949128a3e9447e8f0f1f4e3eb434089029e1f01a4016802b07de3ebc1a18f0e9f5f01ac015802f048e093433e8f949f5b192c2f6831b068e) (ReplayFast.packedGroup 6 0xd9c47586630e8a24543d583fd08060f5c169897512da00844a6831b005a00bc1968f0f0022003c006806d06d6243c1b388eb0cc61d1448a87ab01ae25943718f8d00571e1c3bf4021804201a4357896880430034008800f0062035c4b28f0f005618cc66c881310ee2e7c799800d0022003c48b8fa511d6008400f865f19ce240c2be86751d4100860dd8011001e00347d288eb03da3c444ae893f127200843378bbd0afa37bc4aa8c2301ee011c61082b3088608cc11b80cb08520a7c555402b801a00440078031122e2a0445e806912d21a9c4b6802b1e221332015c0690022003c0068517075e0ec401588e292830f446c4406b834e0442034c31b01ae2b444b2402b801a003c00881130062245c42c8a810606035c4b2806d063601a41bd8215037600ac3b5878d07ce2b8c1a681a702c100ae06b8965042a3c3c18d806b0056003c017867304960b1c16c840104e6310a28bc85902260c0c06b896500da3c3c015802f06f60854339824b058e2afa049c67317ad00c60678f0f0022003c0068031077635945d988571216145c47582cf124100c60678303022601b4787893f0042024c11081ed06f600c444b889b15b620e418a83190e620ebc1de89410c2a197c4b6878b0ed500c678780d712ca033c049806d0606044c110837b12b200c42a244238cca10ac5ad842292b307b4008800f001a1ccc2918315123220d44ac8adb16aa2552018c09300da0c0c089822106f6035c4b28011001e0034215890312b2257462585a700621d2c3b44031819e3c3c04981ed01ae25940368303022608841bd8011001a003c21589030cea25244798811006200ac250850517ee2ef44b64bf783da035c4b28f0f0022003c00682d30cbe1a9c388822f120a1adc1008e7692b319d4018802b08b615dc24e4949927e00845a78bb3062a0c6439983bd12821512049cf0f1292145c48589131752024a28bc011001e0034036836f121e3c3c3a04093819e24fc0108b4f1766024c18a8e2503ce2fdc7d140d780da3c3c008800f001a035c110836f06da0d9c48788ff120232944858913169e2ecc5d4851712b2033c6b28093062a0034008800f00da035c1b3890106de243c1b688ff0a2e25647878221194a242c5a7891317522ecc0678d65012638940f38fa3127e00845fbc42d08562af43d8804d17ed024e067893f00421ccc2a2842d0856109404987af1c37317c02681b5023d35961dd81ef0631145e008800f001a2a0445e84cd0a2e25540068011001e2a0445e806d01ae0db447f81bb06de243c6528913117635947a98fb29acb0044007800d00da035c1b7890f06ce24041b68fb511fd145e008800f001a3ca428b89189a4715c44b8c10f0ad11c56233856e899b17244ae40d78022003400788eb01ae25746918e1b121e3294488887912e2242c5d68d6511fe1e6448185370b12185c018802b0ba617244ba84cd087e126424e86850e2e1c543be4e1b81ae25746918011001e0034036836b06e2240447f85d31c3625d2691c00d0022003c48b80d71f3925c6326806d1e1e0044007800d10222dfc488874512e20dac1b8890111fe033c6914d658022003c00688eb0c9a17b40368f0f06e20da44878901194a07b44858e9715fe2ecc6b2468f859e07ac11744cd81ae25742918011001e0034475864d0bda32944888ae71212205458d89131e1e24fc49c80210ac6305c30d80f701ea08146f28a9d084a1fdc44084cd0d1e12ba3ccc64d088e10ac74340d78f320044007800d11d601b47878f751202035c4b883711e2223fc4ac81bb019e348c3f18f8f1842240c2bb856881af0044007800d11d61e647ba890103da19340368f0f0e7632941bd890b12223d7c5d68b4f17662dfc4ac8e9701ae359669184d7084a397c0498ed69a4707b45d68bb31d2e0c6418a828b077a264a3ccc011001e0034475806d1e1e2544691894d06d60da448788ff194a24543d58d650f3225d26b2cce1197d1e66787895119c20044007800d00da23ac691894d06d6243c1b488ff194a24543d586170022003c00688eb037624841fe82d307a225b43cc8d650f05348e4a88f0f0c9a24a45d9890b0e8a25c4008800d001e0b942f68ce11e22256467d89030aee01b41b888ff10ae20d45738d23197e25d2691c5ed0ace15a421f83391a62186a670c3b11efd303629285a919812e8e0238fb8932724fc010894189ae10940498c5e8f330c6c007808d021e3e22318c10f0699145e2b88ba2884707b45aa873115fd0c963638d7c856707b4008800f001a185474b85eb0bde259448286db1b5e18f421f820108e608bc28282c70e41049e21085f10c29024e49c802105d20b9c55b406d863600b4017806d12aa3cc47cd406d8022003c0068c0d121e108c093801f056623ac787865b0e8a24446ad89150f56242440a879912b20c6c0498975064a2574291806d087e158c7dd80f312ca0d1c22c894080db0044007800d003e00c4015806d0936141477d86a70d6e241428e806b001e024427b87830d420f9c13843258022003c006801f05a600c401583250936127428285791df623fc35b8f5704590c9618d8011001e003421f845708b6250447e83450402305a049c011001e0034606890f0846049c00f82b311d63c3c32d87451222356c5738325087e024c48f8f3712310c96018802b0022))))) (q (q (q (ReplayFast.packedGroup 6 0x127c58989cb0ba6278c1f38941869a08f41a3447f810a020c04087910b2a155422184150e4a181445780e11d3e17ac07889df0bfa274c324841f01b626cc1ad873f12162eb430a81ed136e01940ff80671e62028c04f843f08fe305c100824a8e4b275c4a089cb17e2314c07889df00ce110c7988595014a027c24f845b13a6192421f872515ce24446a2472581e2277c32485eb014a028c641861b13c61adc3c3872497e325044e5859500ce110c7988bdf88fe159a4a0c9d70f22332a2cac06708863cc420f80f113be17ac2b889cb0b2a18442d185d30f472fc44f145a38e7a2bac30a459580ce110c79885711396331c3c880f113be17f44e986490886107c2f58ca512162eb43b783af0c2a078448a87ab12222b9c0338f310afe26cc24880a3013e316c4ed836103762d6c201861d05a6080462844438102020c0428443139e1e442ac85530f46181430188af016a16546a044438f2215642a987a30c0a180c45780db136603c44ef8085010602040708e9f06b617f44e98ca5122a1eac4858bb3016e1cdc2d1869b08861dbc17283af137e25041d6491d98e62f7a3d6c15d0755165630185fd0b291e9e4bb8095127a1eec62f879710360b9c12e87f48f4b2224289474d9eea274a078c0f1123a276a078cf37014a028c04f806701e21914323865d0cbe274c4e189b70bfa34142c1857d139626cc4e38f5f09361e9431b80cf049e0dd44dd40f188ea1da407887a7139503c607889bb0e9a23045a084750ed21dbc3c283c513c626fc6678d528e9b3cdc63280f1137611d439b85eb0146027c30a81e10ed21dbc3a587470f0a0f14195825113c626fc06089b7199e354c6848cba81e33cdc23a85eb0146027c032830301e234a4302874d03fe319430a81ed136e1da43a5874704a11d364e584750f4e1da2078cf3708ea25dc04a893d00ce23244658b5f107203c43a689c70f5a270c2bb8583139626cc2918c4b019e16d42a287a50bfa181430188af19de029c3408747099a26dc3b68357192f0ebc18c47ad80ce11d479b80f10e9a271c4648b1d0856325c4d9857b13961444239844713a617f43d64c9780ce11d479b80f10e9a271c21588c9163a2d7c06785450a46272c2888473087e325c6944c6f821a15ba3a6c57d1e621562078c8c9163a2d7c4608b0306063cdc2f5806500c61e8c2fe860513a607fc7bf89c301e215cc2c089cb1366111c288862108f20804023874d136d03c603183031efe270c06089c701e210ac2bd8c6f0a893dfe2c1857d01e13dd62fe8d289e6f11d479b87851ea6278a7afc41508753d4e0418081010a019c2e989cb0ace15a42e68c450832273c262859f0c0a02e44574f4782ba168a79bc4750ed13cce67e87789e63105421b4f298f221da2631c0a50146318a78cc59f139d3c46050809f06d204ea70bc2e71c2d3c3e1ce876e9e07198439e4ef981ce1552772c6150e620c5276ec67d1daf0dbc3a84ea1878a0bcc1d24e8786923e441a34e77803603b2732c2f3064e0f0e1e083c300e9397e3d088ee9cab19dc5a54e5386ea0ddc0284e2d82b2167a710c5730aa538362988e0c9bdf0bcc7854dd1878e1daa6dec63310663be430a4ce78ce63386109863c98871de45cb819705462a7261ec94313621efa61dc0e101d2058247fc9b3002a005c00988fe984706ac0884bf78ec6223a3a6c0a3013e092c3a6824697e32fc461d4bdb85a22aaa5dec5c9139d2d6e3858b018ede0ebc201400d801a2c025aac00d1e052b1e0068edc955f003472a4aad801a38b2044c00d0111021e0068086807f003401f408b801a022a020c00d0081266e006899a80870034021497b801a25ea540c00d1879264e0068bda92db00345634075801a01d24b2c0cf037600846b2811f1cca1ec402649599e3232d24a8c57f01d52526006803f008625242b78918929b00344a84949929216ec7d449498ed2256445e894d0f0a25224a6c00d01121dbc1cc8959129a007c39b808b121e25942ac896d0d4625d6353890492db1374261439985220e624b4c29505bd259618f89651b7a24024acc00d010e25643b74965875e0b8c060831f12020d5418949518ae6266a4a6c00d010e25343b78cb912b225424aec3611ba125662cf839b12ab06040af49519ca6241a4a6c00d0b7600fc021856f117a172448c49498b9a241a4a2c28f04e124fe0c18160927313b477247e586520cb41ba81fa8a2f17f432144cd885a109455644438b76388218dcb1b089612bc3fb42b38bda01b41188de5153a08bc1428abc84630814725861c80db07ac0f28aae80d3148c2a281ed0042109418a831905d23d443cb828b0f7500be0068041007e0b8c17287e511c500860f382e7062900461188544801f033c211400d8022003c0068f0f00da00844a2837106d20db4487890111d607b43318745121600bc4ba806912d217bc3ac86af0566245c5408f5f16750ace5d68615129238740688993111d035e2fe86f11e4500be0068011001e01b4010894506d224041b688eb03da0dc44878f0f0cc61d144858bb318d2238c06b896507ce00bc4b680318dc61e0a017c00d0022003c0368021128a0da4480836d11d607b41b8890f1e1e198c3a2890b176631a447183e701ae25943538905005b1bb43c14021837601b4010894d1eea25446708f0f0022003c006836b121e) (q (ReplayFast.packedGroup 6 0x47c08e80a90bb2175c63a83d907e531d64bb80951c0d13460dd87050d6e03c44bb8095127a1b0c362851118ea17a432185d90eee10fc54e840107fa1344777468f8e0a1adc3db873d122a1eac4888b7f12162d3c0788977012a24f422d8bd11ce215c42bc86430cf2276c4e389b3040226dc36186c506c20b4c116868f045e0f6c7634a918f62012a3dbc0f10c8a198c3db470599de342432280651e322a444ef8cd713a619344db836f0e0a33ac0ff4cd79522277c66b8d05136e19944e14a918c8a03c433186490cc226dc4e98a9113853c6632280a3013e3c644ef86630c9226dc4e98367185d3c66322836b0eaa15dc4e1864b0cca274c66b89b69a4f349c041808100c6021417c82fd05e226fc74f80eb07ae323444e89c69d8b17b430e4cef99de34361eb8cc7998e26fa677ccef1a13174c4e54cef9a12277c67789d30bda157471b8d0d125a24cc46887ab0c3a08046638771010602044df83f11d5a26ec6abc2f11de533de078875d19ed34260788d0899df03c467789b719ae277c684c73d12122d046844d45839e07ea677cd0d125a2e7c3c789df1a1a24cc3d58cef13b60b4c11685d31c6d350617c82f100fa26fa686c0f11a13354c67bcd43137d33be05280a31a1922be457869e99d7028c04f8251039e093a457c08100c622bc00c826f02bd22be0418065115e05741384ccf882e119a665cc1f05a933261568a9c998f0be465ec0f10e7132ee00c815e98eb080410a89b7008e3392632c5231981316e324873e97b70b345ed4c45818204ca608cc4307f92fc63358bd5808e0d745ea4b498d76354a5a1c4c10b392ace169840291572d0c6be47b797ae26da3a6cec5153918460f68e9e888733ac1b08cf681e3019c04280f113a617f42ff84c50f2231143db80f10e9908f619580b51325045e1ad8ecd019e3042078c23d01e2277c32486170886271c2f580850e7a242c5d6811713862bfc30881b78832119a08bc11701e2277c324873d12222b9c11e85eb036e186c21f86118ade159c5598610836f1e4408b82890c2603c44ef86490886271c39e890b169e25dc05280a3012a24f435b84f5036e017c35884d913b615043908cb90cfe14a44f189b70bb21b4c0f28b48836f13d408b861308d603c44ef86490886271c39e89150f56244c45d891115ce242c5a7823d0aba17ac4bb8095036e188421f85670af2316c4d9886d115631942278a9d081a1b4c2a085a90bbd045e23580f113be192422189c70e7a24543d5891311762444573823d0aba17ac2d1842d084a045c310861d087e13c4227856718b621b208bc5eb01e2277c3248443138e168c212842d08d62fc439e89150f56244c45d8ba912222b9c4858b4f047a15744bb8095127a06dc30d843f09e2113c2b38871162e15e43da89b318ca352c10382050016013406281bb022d31963c8876f075e03c44ef819f032e0d841fe41b7855a06dc0cf819718ca17644f14c658f221dbc1d78cb913b61c2c1ff41b789ea1adc3c8876f075e157422189c712ee028404f8095153a1ef44568c5b1ea6278c2ef8cb90f0614942d489db07a2150c38581b707f603046ab4c5b8f221dbc1d780f113be15e44d981b713b632e44f1877718a70d8465e41b78886271c04a893d0e121acc71181b715792fc607889df0c921cf44888ae7047a157430b85eb12ee02940518095010a03cc0ce85690ade10fc20c8467090e186c31086b709ea0ab46a587dd0e4203f44ed80a71a521814457423d81e2277c3248443138e17ac4bb8095127a272c291873d121624444848bad169e21e45738815163608f44e18aff0856111c1448cd30a8a186c310856309a205dc1568f3a847b021430b85950886272c0338f5f0f22029404f80830102126c24c823d17e2276c69486050b92180c45789cf18a302e42cf4bf18f2233222cac41908d108f607889df0c2e1cdc050809f047a0d3c1a4834703b23e4433f89db1a52180c457836106aa26cc5f889ba847b03c44ef86490886271c4e5873d122a1eac4888ae712162d3c3c885eb012a24f411e876f075e16544dd8c5302e60fec1428c5119a6168c26c86110f760184346880511ce1ad423f82d30c3a070c0f84c518f221dbc1d780f113be192422189c713961cf448a87ab078a26fc62983fb050a242c5a781730bd6148c041808100c6021462880a705da057c44787631e31314e39b8c7498a3110c4e38425085a1e443b783c5137e03c44ef864913961cf448585230c2e17ac4bb80a1013e025449e87bb00c21e5c47381c105d6223c3b089d70d6a180c38388af0d0a16241b98bf181b204ca2cac7910ede0ebc07889df0c92110c4e3873d122a1eac4858bb30a461cdc2f58977012a24f42ca85a316da0c6421684251dea03440648797069a1eec1e88725850a0fea2cac0f113be192422189c70e7a2444573890b169e244c29185eb12ee025449e86110c260a240f3868d19a6151426c80d101921eec62f879710fe16a418d423d8bd603c44ef86490e7a244457389150f56185c3c88737010608040ec861d043e19fc11e89db068e0f4423fc70b1989110e07889df0f221cdc2f580a5013e020c040808500ce110c20f84151e6216542aa80c10e4a17f430289d3115e192405a80db01c226cc74f835b0e7e242c5d68bb30c2a07b43b789b7075e0c4c17289bf08fe) (ReplayFast.packedGroup 6 0x1ae05c806a937f383c53b497b80c6004c00b801512f526ee507821514e126de0318bc293670054556497785a62ecc42b8920927b1fac44d48af97662332427c36b0651030e06183149097011c1ae82368f4f0be41f3834488eb0bc4083836906910e8e00c80ea84170bc44c9823d00323a1a093c57b027903c62f084728143039c04fc373065502562ba80ea810b0de43aa408384022dba031c06308ea1da403181270f0a278a040c4171a71018e09389e3012a3ca43c389db00c626cc07880a1013e020c0408085041604cc0838d29139617241d189ce8417277c042808301021e9c74f835504161cf44858bb301e2030439c82e319b91e9e0788c7a824707440fd409593be082c39e890b176602544df80631366020c040808506d20db474f8929136d02561a789df0416049c4f18f290e7a242440a891115ce2dfc4858bb3169e1e1c4ed8063136625dc04a8083010224f4042836906da0be41f38e9f136e07b416986a7045e275c100834d01e6048c083812d139617244e78dfb138e1ac429180690ac6175406487830dda274c2f6823104063c123d1c84b077d1e46224861a8e0b334402442cb8afe1552105c9df024e1e8a052c20f0689028e1fe840305420b52031c06313b6049c4f187871e51018e09389e30f22018c64089de80cb0064051406386c2018c4e98ca5122a1eac4888ae70f22191c03281bb014a3b14100876f075e100c1fe82d307a226dc1788f80814b018c4e98ca5122a1eac3c880a480cb018c4e98ca5122a1eac3c880830102021474f8065014b06ec5ad406580c6274c3238ca512221ac457385ed0c363b1448a87ab12262ea44858bb30f2225dc04a893d0d661dbc1d78ee11f0a3e0c6c484f1033e3bc46a58f051c0a31da031c84f138601944dd80630ce2276c0338d288147073c4c9406785e22b42031c20b00c6213c4e1812713c6044c6a6806680cb049c4f180a30dda1c1409389e301461bb43468063138e033c42789c300ca044c39d835b00ce191433c8671136e276c0f68a8d1216244448a8bad169e2ecc5bf86b11dca0c6467f822f084a0a0c398873305ca0ba416585430b6a1e9a033c0f1014a027c033863b17a211542c4843b0941028e4eb884f0146270a031c84f1386018c4eb80a3824e278c05280a30d4e276c37186710e41018e42789c30f22044c03188af003610c44c5855905e203aa457cb2b15a1213e45789db109e277c09389e30d4e23144eb484f824e278c45789db109e1e440dd83610e8a24543d586a713ae1bb43c18acd87a23d32457c8af024e2e12457c12718c6278a427c12713c6198432e89df1916276a36cce5f0db1082e10581271a9a278a032c12713c63534032870593be082e0938ac913c5019638289c300ca011c09389e306c21984100879103761d144858913122a2ecc5d487ab023a03cc105834d07a20ff420083af05a6276c3c3876c8417020c040808505e20be474f8929137d01961b0820112ee028c04f80830102019449e8085136e082c1788b2b05f20bec74f8405137e07fc125867313b60ec4546890b122a2ecc3d58ee11f0a3e0c3dbcacd0411082e0428083010226dc3db8e9f024e278c1b0870513861984100861712ee025449e81bb0e8a242c4888913122a2ecc43c8ba90f5622bc1a680f318ee2efc155820b1016203c594884f033e0f8403f8c6909e213b41438e0908e52efe6bc8cc6915f0f441f38d79137d1ede1b082010146027c5b0836701e6093c1a2867307a2276c54681bb122624545d487ab02320ff406083af06511c1610088af01e2049c4f187050f6e276a457c791024e278c078808301020214033845b08aa272c2e489cf0b3e167426286ed115d1ede6b586428e0b1b8c5df468f803603aa093c1270ba638dc23a89cb1a4e32f2093c1271a1118462d983f3885a3302093c9df07e6274c324873d122622ec09389b303760d8448a87ab0e0a1af436986d10d8e25dc04a844309a21ad447085d90f851346142828b0805110e26c84d30bd1049e38283f313a61b1c35e89df020e049c22184d0824f041c4ef83f313a6192438286d30af215d44e18127138d1346324873d12162ecc5d680a1013e02540418081127a021409a813b1e2203041b68e9f1aca26dc0f68e970632135c1de8e0287e7277c38286b70106020404287b70e7a244448a8b7f0f56174c4e583f3088613441ec86c50546276c2008d0b037619cc4d989b7020e392c788861089a3174c4e589df07e6110c38286b70f6e1cf448a87ab122622ec5d489091682244443c8b7f12ee02546868cf7172e176403f882b184e15a42b389b301e6116c0dd811d138610041fe804709a20a0c16a43f38ba6272c4ef87050d6e1edc34789c307e626cc0838575138e335c093c77708561cf44848b4112162d3c5d68977012a24f409385490a8a16d4395872f172e2bfc2ec82891c91049e215873d12122d044858bad12ee028404f80950106020449e8085018204cc1b4836d1d3e26dc0f680c90b46049c39485f3172e1e5c2ec8d4a99af0fcc4d989df0e0a1adc3db873d122a1eac4888b7f0ee20f6436282a313b6342c33989b71a820d7c72583fb03c207b41d789bb18eb0da419343f393be174c4e5868f13861c1435b87b70e7a24543d5891311762ea4488887916fe06ec1b084d113b6342c33989b7008e))) (q (ReplayFast.packedGroup 6 0x19248298ec4833b06c40ce811ca0bb081482dc6cb0c3939e600a8e78a0b310ac5d68b4f0d5a2ac657f8acb0a922ac42a04f7385e63dca749c55901823a4a82bc6df0dc233aa82ac2650d45414e59e8742a0a30bb43fe504f8bfa1bb45e8504d8aea3be2825c5751b72039c2aa84e515022d54824c1f9065d411e2b3856908c604146754f61837206ec7b048518f6201221f0c85107c136e60738f649a9b35342004143828636e26f0c35f1bc14116618849aa06b190c7ff856e9b0b1e1c7ec4b399b9e021a31cc669147614443a28b391df502ee31c8d850efa1b8c05d4639803231bc31c83ed07de404231ccc6f05fa1e0c31c8ef69b0b36143c18ff518ce40a42b74d8587da0fbc3bd8d852022411404585ff206a0d0c3215045958e403205dcbd30f0240f46c683d107ce0fb41f78e051e52361400988eb003e02ec3348ba4a0870bec043504182b6271a81fc0c106262f2408c4e0f8ae2383a81ec3ed07de005a4c1c557130603aa81dc559024a154a81cc67908aa2a3a81bc36d205d40d600b845d0add40ce1f781090699116637b8458a06319e410a845b0c823fd42b7502f87de40b6081834aa05737dc532502988c2010a7fac10f1fe9409e79089048c630fbc318502586da015409a502388c631341f183e52019345668a890aa04304347ff501f9d5229f273cc013002e241a0dac1b51cf1407619c8328a037031403650198de21bbc67550178dca1b9c6754805900a1eea80ac10f0c7215ba809c2f106ce31fa808c46108c6004c0214d858436180400a86f71b09403e00b8013002a2462806cfb312f618a42b7500b843a2abc2b75009815203f2803c3b50f9940163348ba51fa9400e0c680ec85bf093c126829305bd4006178836719cd3ffe30085ff007d3ff64c980ed00de07ea7fdc4f908c93fe610e8ff787da0d127fac6f70df233aa7f9c13302fa06f27f8c2f705ea241a434c6cf10d13a762918e9d0e793fbe5d3877f0dd233aa7f6c21506913fae38c82989fd314942d48b6697f3167c2ce8155097201d25f5cbeb17f2160c3434fe787f62ee41884fe586e20dbc0284fe38ae6159a6b8c3c71ae13f86340857d1fbf0dbc3aa4fdd86c227d27edc7610ebe28b27ecc76b0ed2170c5aa4fd787da3b9a7eac2d304593f4e0fa83269b9b18f46e6863e84d709ac00a4fd1835e0ff27e7c5cd14c13f362fa8fa490530f5c4144fcb875606a40b04fc987c600527e3c76f1f8b0f241e38074894b12945554fc38f0e32e47e0c76b078e2a027dfc6a714b93ef61af8a04986b1de45cb8c348e4b0a2c3924e538c92198c504406380c6394a732c0631cc90036031800c96ab018c5aa4ac780c62b1a557c063155d005603180148027018c009401780c6005a540c063150131360318c4c92db018c4b6405180c60142029c06300a52bd60318af480eb018c03a493f87560e940d4893e9f77148c28487409f730c4418a861502ea135c3dd4fb58ce21b9422cc4590c813ece03189b30026005c00a80430c813ebe03185bd0b7201d27d6c0e7031306242aa4fa986aa2a4a7d2c2e506aa14245494fa3852e07fa7cec36d1bbd3b861a98ee09d1b018c00b8e8c9f371dfc604834c8787018c1e14f8f80c619d424d84970b0601427c6c06300ea25b425a859c9d23018c00b8e909907018c1a4863f190618f27c4ca830e793e0627f8f7f8b4a15bc2ce8f758306342a7a9c3e9074a0af43c14507888a141c23c41e383c6158a7a6c2fd00322c2c1b580b512f13cf6190834684e31a8c34e82bd04e122f679e88bd0ed60f143b48f191b161e0451b4f3d80c622f43b583c50ed23c646c58a3707962d5426f8f2505863cee3798f3787de3ca603180150026005c4714f258d3a3ca435048bd80c61da478c8da50ec61dac1e58b5509be1e04031837d117a1a8c34e82bd1e4a1bcc1f78014917b018c1be86050c0622f479286a105861bcc1f780129e531814792c2bb04e13c6603185bf16aa1daa788c4fd082e130a782c01d097a09ca059cabd0f26031c0a080b2963319e458c4ef7821a0d32777c08d01221194774c01b02213b9e37c87829a17069c6854ecd8bb22a72763c661085611ca738c1a90b3d397e0aa83aa9c6f099c34f4e0f88ae159a704c6c7143d381e6e08a209c0b0fbc1f68e9e9be7149439e860b12151436286842908e537962cc81991e7937063538a1e9ad7094c14c410b8216021a6acc07d142535360d987cc9a8315dc4e94d2989be1312693c1ed13fd34362d2859d0306057a685c0b902bd342651f8d058cba33de2158d5899df192c3238a4299d7018c0098ac69563149c0f38ab089b713dc26d851c99cf08441a24cdd819e0d4c65b4cd785761a7a663c3ed198d3346379877c998f1bd43bf4cbd85861bfa645c49d093e138421d4c8383562bd2631c1ed16ad302616089b380c626ca2f3c3570bcd2f0e1ad8ecc80070c0c001497f85fa25fa37ec06302fe01d237dc6fb01221bf22f3c6650bcd01b6013806c899b009c2664bbf80763c12001c77100052e1601c8de4923b195448e4b6f92c637ca0f4c35103d12d6e2fa8c82965719447924aad8dce339a49cc09d1271278e01d8ee69063181441849df8dda145a4edc2f91ded275e15c8dc093a713f4667439983b60e624a2c1d11289272e2fe8ee8938f018c00a8013002e23f24e1cc0912f5) (q (ReplayFast.packedGroup 6 0xae432151a985e24222437c86f0ed5434686884130b39469e50b81ed140546965948208a34733744f951a1943e293c66e89f483fb07f47f5519f87860e920fec1fd0749461612f9185053146763ac8deaa327444c53c4ba78f122e9a697c2ff1a5d3c8617f8f20a1a3464c868519b8372028a8ccc20d0589465e50486c71415434654c90d105fe41e48cb8263078e0e92868d0d11531465e2ce859f09ba055403a519582b60eb28c9ca99154e2fe28c8c3010e71463e2fe8d429db32a742978ed8a30b08ec16250df8112022c04390dea26344c400f4ab394ea2acc5054f2184de0eb24e5cf21139544c648e8904a243144422381e2a23b1a748a5870295332a648c291210ed21dbc3a3878b231e30a421d8437223a19d4898518fa2422a643b783cd16aa137483c8b811a1616828c6d14d1d0d462e2ce859f0f72462604790aaa30f0dac193518595321e1463e8c2d0ed1460e5048929143946065068a211dab07b476a8928a2ff0bc41b58b1f22fb1ce48bdc1d312f145e629188c6a2ef0cb4193837701d945d635e8d52a2e7040c67540f194aa1cf4488887914c2319422380f0a2e30f5c513516da2da448a8b7c9b319d60d2a8b6c6c722c945ae5198003144145a605c803ea2cf2c7447d50d9946a0f5c86c516587ae28ba8b1d07b14fd45860d3856e9cbb397452a4d7782fa35da8afc3d7221945761aa8a24a2b70bc41b38326a2b306046bb4fcd8ec23f328abc389107a21ca8aac2850e21454e4f68ddb140545465598a08854f0e441c682a704b5453e5028ab314b935ee28884471af544ae0678010900b20140f8508d802205dc66045098a121cf254cd12122561da43c69121211a16746188ea3092237ec04787b909721dbc2498b55225641e4016859f0d0a06840d38a9910413b2e765873ea29b02d401f508da2424294846514b8d3a0af435149ab8dea26aa8a4c1f303bd44c62ce84bf0aaa42948989147811a1c0a8a2c6f504c21a7a8a1c159010d410e17e9042958f2b1c865c211068a0d341b690caa2831e0c897859ca27f07e4193513385ea41da897c4ff0f7144ae897912b2266124489087690e26423421a91311bf54236890908c84d71814135869ea0ab4154043913d82b2169282ac60520a944be33f912682a305440ac912f00e944ee03e9139945644de2e98a36a26b15ac39c810d0c0a00fa899cea30d121b6c67c51318b3e429437e80b7225f38d4043512d9a160d32895d12122512b1e0098ac713660d32894c59d223a30c2893cea3086e13942ce51258d8e354a891c3d7146144862dd8c2ca23f004c0af511d8b3a429404787b8a237446c35e86bb14d9446e53786c714e907f617981fca23341bc8358c65137d439e13386a2a0f3439c83c84151a85445e2818016a22b19fc21b51138ba6296a83cd0790b76444a0fec2ff03f942de17990b6a22730b483c511199ae099c34f86a3097e1c0a1d0c3a10b4937466e8896ca21f319448b510d8ba628aa885c03d048d43ee2d3856721f61e3478c51098e72263c17b8086a20f006c26090e4a20b0bd417b899aa203293c8808a54a207294c51a8a7714be29c4511852319a617d41728e6aa2030c9452650ff831a063c19650fd86ce2c7a851d0a3144143ee86e90f980fa43de5149095198143d65148a550006285a802c361200943ce1b48b1e9b0f099400a86051b0d43c60d581a9010e0bf405f50ef842a190a876cd0b0b49439e87385bb20f143ae17d82fd0115439e8739078a1d302441f848c991922b6c5af89110e7a294c6698a5ea1cf30c4616801b21cb16940c181a902bd42de1e1832ca0f341e485b50e3954a004a852c59d0b3e3a8c85590a4a1c333f419250df8e0225ea73dce7b1449437651a8a7f0006288a86dca3514460b941c650d994fe29dc5228a5f14e20c942238cfd16b5046e08d8942876f0b941db50d780fa28da86ac3b11785434e591894ea1a3167c0ae859d0f72104c04550cf9d461672693cd27142538267048a1ca19b0dbc3a950cb81720442864c373065142de846859f035242ac2ce84dd082642da845ca790bde422a863c013003d431603e90c394621a9c51950c1992225543b750bfa17e1d743ac8a30a17f28dc3b08a78a17b342c85dc1810edd42ae05b90aaa17302e408890ab0279123e24784e1087942de8528436a16b0fa41f58014a16741f453750b18f1e2812857c78f1421335e1618cd6a15b0fbc1f68014a15705fc0af50a99432429e2e98a24994729845398ca3148d42962488554a147287450c8a1f16562852008c0110e79428609c813b030a03ba84fc5f50c3942765178a1d1af227ca84dca33144232344fb509994a2148c52e5097949e17d452650959456148c5144bdf89222f7a849ca1f03da282a848c32521092fb63e28bed0b463a267448a76a11f36343a2508ba1162892846cc310b392fb65f68778a11729fc50881ed0b454226193832d06d203b27e9c3751fa5421e1ba8326a10b174c52c508394fa42062e98a5ca0ff29bc2238a42a0fb1a9c536507b8ba6297a83cd0670b3d41de3008738a0eb1e343b45073864e0cb41b980eca0e317bc2d1506f949e41b63538a50a0d7399c52e50698d4e27d2833c3970edd41961e48074a0c7245c5e188fea0c312e434e4e5f8786397a82fc4470a4611cc58e8800a0a707b41a882328363) (ReplayFast.packedGroup 6 0x244c48a8b7f15ce2d045af87ab0ba6175c2ec835f14b62c84527828511da1dcc7628ec3040a21ba590c5bb001a38a2476c35f0bb2175c2e982850ef21b4c6a58b1700ba21be39288ec850b0d7c2ec85d70eee0f64761855f1a9607ac142828b0f6608dc490804a8abf1764476405d8012080c2278620800f0174344800712c626744e8875908d61c1c322873d1212244c5a088bb05de1de45cb86cf0abe293435685d910d22a7444385130d5e2dbc426ce23101f06e42f4455f8b7609dc714908485df0f448b282f1078a3a845c8815d17ea25b42dd828f10dd001e02e87c50d1211ac3228007136a2604118836113ca1cf44888ae7132e080423a85d3140908c636387590e7e06c4485891112122b9c5a08b5b064a13c41ec819f00fe352c4078b17041207a40e4888e800f1f14235835f0d8e0c0c2c7873f0362242c4888909122624545bf8ae716822ea43d58b5b000e016402b809900b6025c04d8e5108060bc46a981e1075e0efc4de8f73064e21340608369023e30f2003c325033e13c446c8203040a00e4363875913c6352c58b8d5303d2223c356800683d313c42af840d089d001e440881d000d01763e287070c8a0bbc4ea89a112ce29b450f8a0b03da0d6439f827712162ecc64b8a4f03da0d6439f890b175a185421284d712222b9c5bf8231122a1eac5d981e90da201741ed8b2080bb0d643e188e10d6a017478e82e905652c8639286b511c223943e187bf032e1b361de83fc83d307b41ac873f12162eb430a842512222b9c5bf823117663b0c366872d03d23ee459083148d9b0d6439f891115ce3b0c30d861d12122d04485877909e2067c4f18b851bc63e2a177c64505de282450e81ed06b21abc356873f04ee242c5d98c97149a287450483590d99325e2dd85590ede030464b46cd8d9a4752847c0d1077a0c62366c6cd0d9e1cfc4858bb3169e176484751d58e7e24245a0890b17662d3c6be819f07b2175c847c963133a27445b788ed05ce3892177c6890c8a0bbc2dd859f04ee154c2ac857f10410bbe847891115ce265c4848b41064a0aac363875916b613c401c8b7f121623645d98bad1b1a1f142c78b3523aa26e44fe8a1713c63b0c1eb86ad103a22046f1888f000f0bbc00384ab0d26475e3578efca3ab0aac0cf84f100721abc8ea89b514061f0c03f86ad18be203c06880210411475635782ab09e21d6455c83d703da4752705c6d11c1547564f186150d5a207444084071dfa12ac57751d38ae2159a8e8c0f30239473e086845300854736537899714e9472e1af836113c92ba67d48ae918d147260708558a38f354c51451bd9aa6284a8dbc78d0ed546ce3b784b916a946c63b5829712d9461607f803ea2cf17dc30d511d8ade121c2b450d181d243425e0c841125a0e2c5e08778a22f0d641b189e6960b2c141895103a2361de287dcfaf0b3d2a6654c859ca1f337443b44fc987ca3f2286acb41210a0c9488942c585fe0eb4162815b00291eb618087ac8e0720c413781df097e1a7c1608702a1a33ebc2ac508988a6107283cc59f0b3a055425a80749fd73ebc4a8c55912a2154a746c0131d193d7e35b8e349e471b847914d3d99ae34f2780c9d30add1c5600b8ceb0e292b0625f86df0d392a6e2a9855901ce162a54cc4bb0115232625d801690df43fc844448f972a0eac15d827284c716940ae826304be010c22e82d6887b29c45ad8a7684ef4344272800d04ee16ec8d9443ba2ce389a13bc00d21a213942d39079083e191413b802d1f2616ec21e8bdf22310b5e00b815b0b4909de00690d10b76139421e86790ce2124413b8a990822107c32290fa84ef43442dd896d001a13942d3841f0c8a3adc6188f5f087a439c24886710ace44620feca471ede29f2006d079001a2b0400691b721a2139421e843b0d0246c461885a50b82006c7af907903fa342c0af808f223a2e0486241fda36e43442728f5f1a8500368db8c3121a2139421d85a512da09e42e0801b087a124c2488f5f1d6e169c83c841f0c8a00342b381fd1a16057c0d08f930d0a446454d8ab505220a34147873905c61adc8de915b119203bc09a827714a6288c52f89f91e0228d213bd0f70e7a242c48889151766356c57387ab1b861ac413b85ed166a186c7628201048e0d3c16b8c65142e27b41d88d8918da3e0c77842d79492286486a89ee84ef29346328a5883fb19141e390e70f524462006d1b718624344272843b0b4a170400d843d09223d7c75b85a7083e19140fe856702be023c006911d223100368db8c3121a2139421d85a5003617040fe815f011a3adc21e84910ace25b47af85a7001a2ad4148886e801b10f433f843b003a107c32287c504ee232416b800d16aa3fac0f0861485af42fc87c910283fb46dc61890d109ca10ec2d2896d091e3d7c75b9079078e439c0ad81fd0d0a1bec281801705ae46120fed1b718624344272843b0b4a056c4b683c7087a123c75b90790cfe07f43b54b4594e2283c5a28a2283fb1c4c88b81fca38b174c52451c38e7a22ae36388aaa3831bfc3c151bf9a1615ba8deca7b14a2426466051bb8a2228e28dcc3c305e645da887ce8d002a443c80751b78b7643428cfd0b705e60a3c8cf4bcb8bda2f2a8dac5f50c41445e12f9116a36719d421e51b18cf610f28d7c2910d4546b6272843ca127424c46351ab857a)))) (q (q (ReplayFast.packedGroup 6 0x167476384b908a20a144368dff14390f7e2ec85d70856157c517875d12c626744e8873d12122d04485883f169e1c1c5d8828916021de417783df143a388c0f38e6e96031d744ce89d10d1a1adc3bb8c3505360aa45808b430b3e167425c84bf02a2271a580c1e10b4e25b466085491c6a1ccc0608393071604fc1d7830f16fa169450e89c70982021c17b832c87e71cf44858b4f175a1a3438385ed166a0fcc580872b0eba289c51489bd08562ec456c908d09b247961448e02960317b439e891115ce47544858bad166a24245a088790aba476c21081150ef2186c762819f0556479c278842b17623b4c0e18289153a378c7118cc0822b167425c82850e7a476c2f683f312222b9c8ea890b175a2cd443c883f0d1a1c1c3bb84f50da61764580842b17623b4c14487bd0f422a7471187d711ce0452580c59f027e28a41db8a16958b388c08a44218e7a476c2f683f312222b9c8ea890b175a2cd44848b4110f2169c56284210ef2186c762819f055613c48f3842b17623b4c66081c31e8110864b685a70e7a244c45d868d0d6e1ddc27a86d31c6a17642108535813a02642f4442192da09e42d385ed0e7a244457391d512162eb459a887912121c1c2c787bd0f422a743eb88e7022a28a448b80a71602285c17287fd0a6a108422084730a161ad2580c96d04f216fc48a87ab12122d04110870716aa07e417b8327069e0dcc58091df13d904562f6873d12222b9c8ea890b175a2cd448988bb10f22d3c2158bb11982152435a85291bc6017c285844303ce11ec08a80d2a3b717b41f9891115ce4754485883f12121a344e08a39144e175c2ec91db0b3a12e41428a1505ca1ff48f2877707ba186c8f4c7a110e207a28f2c59f23c704fc1db51db944e24245a085bf12da476c8b88778a3b709e42ec85d7138217b44888ae723aa242c5d68b3512121c1c36987a1153a21c44738e5f142a0b943fe81e91bc62f740e1861509ae1ad272fcb5520390fce5a28f8b078e0b6c1338e5f07e61eb448b40a585f602928ecc09d012e27242238478a11311042074ab188562eb45a78ab0995715242a080d1195541ce13387ad1cbe243a832c90b1222242446c8ae71682265c5ad8325055613c44f18441033e352c4408b2918f2071c1045057878207e41798326a03b07e48ad4e6983f241ca0b6c7330a520e7c0e181c51d8a1ddc369839307161ef40b68e689583181456080150dc209aa562c60309822b1420e4e5f83e6099414c4d3d809211ea418c4b910611f863f08bf989721a8a5a2c60309822b0479182d68fc30bcc72f807487e70a643d681e103e62ec44814003800619141f987e1146a283c5388a770d8e17b44ee89a912de354c49689331066234435787ab0d5a24a421e899720ba288c278820122c6176423a8a9d13f22af41ae83b5197d1f8600182770d121f842dd8e2920f51f860018a5314e20fcc53b85ed141e27744d4896f0d1219145fc8a2303da0d448b1911d01e6041c4fc80cf19ba1f8c3f387e1175a2ecc5738b41168a33fc010843d20ba0c9421282e91e852fe617c83c517ea458c2df896d0b821ce488e8cf1020e03b480e919e87e7000c344916304ee001c1f98d3d146a01f45aa82850ed625b43898e35121e2fe408684870add34f67c583c704ce1eb44878d3d1a5d410606681189d23056c77f90fa9a7b0f941f18e8d097e1b7c1d0c3a10d412fe682b911c933f18144cf45199f5e2fe2003c60309824222001c689000e000c28c85bb04ee0a142dcc5530ab215fc71d45198972146421a85b909cd251e04c809b080123f60098e9091d73c7470143f3897214642df84e683d707ac6b89064850b2d543b741eb874e0e940aa91d88007001c344846b0e0e19140018a09149a1cf41af8911121224545bf8b410f56157c517875d0bb2258c4ce89d10d1a0fcc6a98285186a07ac725455f9f16099c1e38ab50f5a23f430282ff158234f482083aa87e70f448f29164850b176461a87790592392c1568171080208b40f282350bc6012c3d787b11c260fcc55e40038e0e19141428947130226d450185d30e7a28144848b4111d627fc3ae800323b6354c369855f06c239b44f2455f8e7a24543d587250bb2175c54e87d3122a1eac4848b4112162d3c580855f00be00148ef80d31c9123ae7c58267078e2ad43d688eb0c0a0bfc5608d3d0756056c74851db87a20f5c8f289fe96031de43698a9d0f862af441282d502e10a16322835f0e7e191414289c50d1a1c1c8f391db23c62c028f3c3d107ae28a48f2c2f91ae23e2a8f1d1e323bf244c45d81bb08852c062ec891115ce47742f691d50bae2a7445186b4850b24543d5891311760a14476c09d0132026c2f485a716010a16322846b11da242c5d685ed12222b9c8ea8b35122a1eac5bf8b4f050a1c92476c64508d623b282bc10f20ae477a8f1c9ed0ba639b452451e18a2617a2491c6031245477e2b3856908ae114c086826b133523b64888ae723ba17b48ea890b175a2cd45a785d30bae17642af88ed1a95477610286d31d89476e48a87ab0e4947661338074a3ab00ec01c86209f73181417f8d2f15823c8c1d581a900293e2e4b68bf8992f1b4c61ec3d90ef12c8625c84e691db2c5c02e486f957a1e8c6c78a9c82470a3c0914007800e282c5368967134227543e2868908d6191439e89111212) (q (ReplayFast.packedGroup 6 0x19fc508835f20ba2ac443781b90f920ff406083d1233d21be62f886f033e1f0a558c6c91eb922ae2f689ad12e6278438386450f463d440ba81b90a8615242f4842b09da144c52388870cfe21ac709805d1421200e455896d10061c4c3b549538e5a1914512915d0e7e242c5a78bb315b20c4452381ed0cfe2842473c00505d607141c5839107aa0522455cadd1686241c1378fb89007099c5a28e350f5a241a21ec7d30c290bbe0b688ce85770aec1d3426385ca1ff2106c25f074905b65d68bb31c3e223a08ac01901d902566789190800705b42dd8115012a000c33f86450b3e167475189d30ab205fc10691bf21b108362dd859f0ab202dc3b785530b3a2fd40ad83c71f8a0e5c4109079096240ec098890f1d1a08341a5416d8c8a000c33f8115012a29145298a770eb229c44ee89a912de1f14110816d146a098c496892b0c6623443568aff087a265c0e186af08821f4c0f8839f100638044474263a24a28d20b6c645000619fc08a809514a629140b6842b14ee1d6453886c713ba26a44b787c50442458c2eb85d90b3a128c4e98bf514460bbc1928bed125a24ac0f788d111b2098c4cb86931c460a9454e42ef87a20be47ce858d0acd05b65298a77148a29c44ee89a912de08842d3896d04f2098c83d83d702da28d2131c42b0eb21f141928bed125a24ac44a88d10d5a15044cb8ab103860e7a0b6c5bf1f8a25b41e882f91f3a3bfc1d2858d0b36098c2b340958c8a000c33f811511ce025485f816d05de167c894859d0ab2274c0bf8d0b0ade4212177ca2f14da28fc4b1899d13a21f145268bb10e7a242c484883f16821ab435787d3143a393c17747d385ca079c5588cad111d0bbe177876f1afa0ebc5c3416d822a025485f8645000619fc47387c50442163c3e9816d0d8e22ac2cf91290ab232840bf90ab122224543b78d0b1ce22b9c3d583af23aa265c10090650696026404d834f080522ae2c7873d0d8e244443c8ae723aa2c020b6c7d3022a025485f8645000619fc473816d0b3e44a42ce855913a605fc685856f222505b63e28221149e2ec439e8289149e259c4ea87070b1e254c0b647d3800619fc08a8a41012a45c44558ca0812b1914001867f022a239c3e282210fa629b451f8add0c8a30d42cf859d02aa3a8c84285530ab22fd404a4c3592c626744e88a4d08562ec439e890b122221e435686af17ea28740f38ab10b6a17847118c5f08f61ec47098ac1a25601223e9c645000619fc08a88e715ba1f14110858f0fa6167c2ce81551d46154c2ac8bf501d61cf42ba89111212108486a887915ce1dd43bb91d923aa2f2c8328a5a8fa719fc11087070c8a163c3e9873d122221e457391d515821d643638b01a0ca27142158ed29583242c5d68b3513aa293c5d882891602254e2da85b31c051f4e4a9898d14821cf4488890915ce1abc5a087d291cf1f14110858f0b4e16fc4b685bb04f21cf46ff90bf121608842c7816d169e27444ce8963147e29b452686ad08562ec4558854903c2287406090fc82db24245a0891115ce242c5d68b3523aa1f4c61a891115ce475443c890b08562ec47698cc115821ccc8ea8bad166a20fc51888e70bae1764181816c9bff1cf43e2890b16022d3c4e8899d12c628fc5368a4d0d5a10ac5d88ab10a92078450e80c1216d2c064848b4112222b9c4858b4f175a2cd48ea87d316021d6456c8a4e9603242c5d6891115ce24245a08b3523aa1f4c5808c35949e27145604b0192222b9c8ea890b175a2cd443c8b4f08562ec476985491982078406087331ee6239c560c6c720c9239e5a7842b0a92287c55880cf158a211628587b11a791f4e4e08a4114720c945ad89970ba6175c2ec86ad05561e843e18c5f10e20f7e22781e9084a423212dc27704b60a12187cad915fe16d48f2425b8972139c38b8768822b045483d811514e2000c33f825b1686167c2ce84b913a61da438981511582243c05c856e84b719fc52283df14a610ac4ee89a912de0884322858f0b4e25b413c85d70bb21f4c51a825b07ae1d742f68779125a24ac319889511a220fc30a85490a823b1405787330a4e05b40e1879b061e03443f98e5884b725b43e98a350eba0f7c529867f148a17642eb82790b7e169c2f6842b13ba26a44b7868d04421c1c32287770da61ef43d0807f153a1fcc3eb88e7104620ac16a825b108221143198895117618542a485410d6a02bc6f1805f0886079c0dd80d284b71f4c51a82790cfe29141ef8a53085626a44b7868d0c8a163c72f8a2305ca0ec4562838b10ae096c00283b1076e0ffc0dc8148958b2eb44478f490c291f4e16d8b45078e41ca08ac1150005157e1d8835507f50fce4b685bf1cbd045608a83df84ee16ec2cf859d0ede2d0c3b4855909721c4c37e8151078e42aa08ac6450cfe09dc1ef90850c8a1cf44888ae710f2242c5a78bad0d1a19fc38385ed166a10848ec81150e561dcc5e58a4908562ec46cf908d23c90456322867f07e60452210c5d31475045639e890b175a2cd42f689091682244457388790d1a1c1c2ce811523b612e43bc861b1d8a47645e5828523ce0aac50c8bb113c607bc3e988a315890fce13b867f0c8a174c21043df87be16ec2cf859d0aa6156425c8575050a20821efc73d122221e42ae83f3133a258c51f8a4d0856175c1ef872f0be2004466085a70bc2) (ReplayFast.packedGroup 6 0x7a453d8a7110de1a1411080b0846338ec2aa41e9800641d400184950f8a1edc437868308d61a1432285a70b7642cc1108e0722362b14652890b175a2cd45d989111ab62b9c6e191d5123e20a41ad81e90462293a0f4c35b019e30fc0108de310da07a2414c82913e9125632280030d0a0884341846b0f6e12544378a1d13e60d6c39f890b169e2ecc4898ba920ea1c664f9835b12c626744e885a70b7625b45268279019e30fc01085491bc6384c21687b11c35125600190750f6e21bc001868308d61a141108645092a17b439e891115ce475448a87ab12122d046ad890b0b76169c3c68dd11552103c35e8bd9123e370c38c8b871d5a28a25c3cb4f18963ab4515471989e2284c2ec875d1aba47a438c488984ce1eb224ac5bb10de000c34186450f1a37445548889092a121c39e891115ce2f6410080030f1a1a0c13b800712da1a143b58ab118de447419a8e8b007d222600186831112122c2b3488980061a143418277000e191443785bb0f1a37445548bed111225b43b58295048e0d3c5c3873e97db159c107911d021a010a5e0c6a714dd2e1e4888ae7123e264e21f85668f6f000c3db89bf00061edc3e2886f0d0611ac34282210c8a2b1483e80030f1a264c342868310de1edc3e28221223619142358ac51b823ea44848b411aa61da42df8fc5168b1a9c5184b018afe154a562c9d9134a29bc5108a7510530d5411847b790de000c3428221105229c453d80b193260ebc3c68ac50d7a17b451189a912de28d43ae83d705ca354c496892b11a21ffc41f8bd9123e103486d838b0162071c15287b6958b3f142df87689053000c3c688290ed12ac614b8295048d2aa65108aa9076228ca414c86f00061a0c34286450b7625b44448993075e0f1c14a836d1552013c1238201105224b44688b9f17b21cfc4a9c355143920a6554882912a6354c5174953840231cc5ec482995521af436286c31cfa254c1aa89d1133a258c5268a2f0bd61cfc3ae82e510521764485816d111e07147a04aa993b225ac4d28a6f1442294451985ed06aa1cf43ae83d705ca242c484891502da223c5a087ab03ce378c608855e9327000c8db49538d6e1af473e869f145e0d54129875d07620b9441448ab8eba0f5c1d882e517812226001878d236121be00186850f1a0fcc3b448458f1a203678c876890071ce41b3856719e2106430381d313251f860fc80748f930c2c30a47198ef2223c15581c910191a260c28187065119fe6909104881f27a48ba89f6873b14a4069430f8afe3be212dcc5f01e3384c8288ab680bb07ec0e981d10fc1000e0018a730bda1f2402e839d146e0ebc53f864501e228948ae82e5161e1cfc7658a11121603045d9800d1e3a156451b8a250c8a457439f890b176631a433f8a47169e2eb44d6897313c21c1c52a825b0d1a21142d9830f0fa5096e51b82e5135a25cc4f090bf14f2223c29d905881e3000c53985ed0f9201741ce83cb079a3e3413b8ff101e2167c2ac8d0b21560c84738834681e31f245aa800314e617b402e839d04ee1da438b84e709460f34264825b14f242fc1818a37075e29fc3228a55081e291c4e9842b01e246fc2cf440f8c8a295439e89150f562444573890b169e17b44d6897313c219fc508835f0d5e417440185b51c46317c3dd87d50d12168c0f28e130a8a223c176806d01a6103c0dd844907fa0f5454e4689884a14e444782ed05d62ada1ceca7f0b4e16ec2df896d16aa09e4422405d8f92000c539805d0f920f241e38f8d000625b456e89071f8a09dc1e2859f1fd616743b4839d072e056c34484b10e261c648cc8e7880bb3f141e483c71f1a25b456e8907106229fc1e2915d00b91f263e4876f000628dc53985ed14fe169c2dd896d04f2211443786ad1156200e322873d122a1eac48988bb12222b9c4d6897313c21c1c235867f14220d7c82e8ab1111206e41da85e910060ff2444cc5f157a1f0c44481b323c121163228a550e7a244443c890b17662d3c51b89ad12e62784512915d21ae0ec41728acb125231a4717867f12a62f0c26681e7148e2b144228caa90df29fc13c8a3714e621bc455d01d0d1121be3228a550e7a24543d589131176242c5a785a70bda26b44b989e10e0e11ac33f8a1106be21bc21691df0b4615244fd81e1018243ca437c5a71c0606e41da85e907fa13b41e9880387aa2aa23e4c00310061f243b7405d944a191453c8a7f0e7e242c3578bb30bda26b44b989e114aa1ab402e85b518be1eec437867f148e10ac5d881e71c260044064859d156e128c844486f944a26b44b98a11211607b4212853f1c2e0c54174879680bb29fc53c86450e7e242c3568a250d5e24445738b7f17662d3c2f689ad12e6278482c8acb00b91f260018a7914e617b453f89ad12e6278432285a70b7616fc4b685c114aa09e439e890b12222ecc5bf8ae70d5a1f24512915d1c8a416402eca470cfe284484581ed084a2ac484785ed18be0acc4358ab70baa01723e4c6450006295453f873d12161ab448a87ab122622ec4888ae7169e09e41be8a7306060bcc45587c9172a0eac1e8828f1cca0d3c1fe81bb06d227ea3e4c00314e60df452a827914fe191439e890b169e2444573891311761ab418188ab05e617b409f815d0f9239a434447c98606191439e89150f56244c4888ae704f20df44d6897313c2))) (q (q (ReplayFast.packedGroup 6 0x451425d8e8c82a325b471a85c1000e000c0a88a53170e1a0c34286030f06243c1e88ca1946a328425d876514463a340de8c8d097e27e42d2836d01fe42ac6994e1b9c361e0a756ca6f213229d47568a20995b31a450f40bd85a602f261fca29142633744f44b0789fe13124aac1bb13e909162dd8b9c800f2e1c00382451db21a143418b070b3e167427f8cbd0dfe40044aa90cb22b21dba4aad1290c8a38a488e810712a92c1e1228b870d0a1a0c00380030c8a169c2dd896d160e4464480873d12162ecc5a789090f8a430c61f86a7195937467c18dd0995b42641318a20987f00a44ea89a1143e293c61f8a5a960f16ec3228cad223a041c7f7895581e61f5639e89131752468435383f394a2288466e89f6848b001c00187d5048a2e1c1f9868492030f2c80e4245800e000c12287d58b3e12ec8604245800609143b2c3ed0f0509162e085bf000e000c1228c9509770fbc3c142458b82091412dc08f003612ec0af85a4848b19145c380070d0a16ec86180030f060f443be8767011e09dc2e0896d0d0643ac39c8cf10c0e057c0ee81d30b4a0a6426d84fd058e091424c873d1216242448a8b4f176620fc3d5876504b60d543538a2084b71e0c1e887650ec202f42bc825a8ecb157c50f40bd8abe39d42004007970e001c342403389721672003c7d5000e167c5a1859d0d2a1ce43b780bd20862552003c3f312da16ec2d380030faa1bd43798b870d0619140038cad0ed60a4455a80328e330fec1fe829d03262c1a019c73d12162ecc5a7878107de381485680131f723ca2003c7d50eca000c3bd82770b8216ec2d386f50de62e1c341864520a21ce417182fb05fa240400387191e261cf4485883f17660bf417d82e3076231a401380332086130455a8eb90b49001e003803f2239240650988e306aa001c62247658b76000c3ea868d0ee219142c787291ed21cf448587650e3316ec322873d12262ea44888ae712162ecc5a780030ef609dc2e085a70dea1bcc35b8b870d060884828873905f60bf4077890118d21c6401380328e3309dc23586452086130449185a5087e121c24581a70342186c09a871880671cf44858b4f002e443c80788a500663e6a480ca1d1202186c21f8922a0a31cdc34a90ed12813da63ea80030dea1bcc5c38683223a043c6754f49a0c20a12789c5ed14391f5600187d5194320347f78783154a0fb41f789b719d62d8212dc5a70efa1e0c3b383d104b531165178a29145617b47dd47d580062e1c3418ca1122a1eac485883f0faa24240a886450efa1e0c1e883ed07de3d24622859f154a04fc70283b71e5131161e8883f17662d3c2d3896d0b821d9c88382791b0e06f4789825b069e0d541b08a17143224044f38cb5009e03fc622425b84f2251c6b58a1d130a285c4a58a190bda148c66981731f76367c212825a9ad70b9463483b10abe07841c582c71ad53c4e5a7894f131226f45148a1321ee42546cf8acb1dea0d547b48f128fab000c0a88b870d0619143be878307da0fbc7a487d51fde3fc68d9859c9fdf25b47f5c76720391f563c183ef07da0f4448a87ab12222b9c4858bb30e521a343b8858f0eca1f542cf8b43154a438c70289c7223e0054807801f114a00cc429891718d20d542af81671636079c0f78e3317db0b3472347d58f060fbc1f683d112162ecc5a785a712da2fb488382790faa38140098fb9a01e31a488788a50066214c7cdc959122d1f56485883f0e5a1cac27484bf0116169435080a7027e094c1c48f81122a1eac4858b4f07620ed44dc8985142e252c50c8d9f0a861eec55e87d501a606ec1b084010baa0b3454e4f81876228827a4cbdf000e44740868ceb067e3a2c045476597662d3c396872b129e26f45148a130eca0d546cf8f1d1c4a1e7a0a8c5bb02a13d0653a8efb14153be61b481109db3023c04686fe9d8f28bc5198a27145624745184ead8bea098a737c5011f01360605c8d810b4a137c2cf4cad8f020b0c656911d15ea3e046754e69834a06ac09d41518b3a12e42cf8b4302a239968528b9c9cbf1e1c63e417d834205f488f4e5989be1692727c59f0ab206a48554e1f87de0fb479c8e8c9c370fb474642638ec2098a12dc2eb04b537fe17c8dfe9c2f27448ec89c09bff0f9c7f78f9a986b32e44b683c70f512e1e0018b87186930fe4ac8c68986b000c61f8c351bfd38065268a49179628e26ffccb91e721df47c986eb1be317042df83ef192b447c00b8c949ba32ecc1728355076238cc4478f851db132b60d581a9195a169269dc3b106aa0b947494cada23a3c02639c99f01112e76639859e85ab05245ce82d498e742ac2ac4c6187ce2b3a61fc787000530d600186dd8f0e1b743be4c1182ba31843d64bed8c0a34ec34f4b8787ce3e4a580c06f21a12b163c3880c95530fac85a80170026245a080c101007d21be358886f18bd0c6e18d8ab690df008418a8e130c261512414c6c10e123afc54e40b184ce222455a8906800702c40018a7f0d061a143c6880d22ba0034414485f81921332414ca7d14e620345128fa912262ea44858bb3169e26b44b989e108d6088441489fb12ca37c2414c82914aa16ec58048298ed229f4539880d144a3ea44858bb3169e26b44b989e10b4e25b46e88e4504f228dc7178c69099a079c3dbc6b11955125642f832483d31ccc71240b18006) (ReplayFast.packedGroup 6 0x3a1a82cc9431fca1d9c2e0836b05e21ce41948cf101d939ae2bb8569239e159a615ca55232228da4a1c5a7197a42fc78080030f8a250c6d083710eaa160c8548d87210635642108c2b0a4639ac5178647087930ae52c8c2b087939ae1728e6a9b0f29546c38a7c92873c0465e90c5197a25b413c85a71e02000c1b78755236215742bb8f3b2186446c8cc87c51d0a370417283b107ae354c496892b126620cc3d58c37213a26c44a1897d13ea27ac3239058a36344e485f8d592322446c73f87c51c630b945f4c3d71aa638c45f4519987ae426a8c8ca6112e626b44f089fb144a451c53e4fe5997a3c04001911d0ea20dbc8624f3ba0be29f26c3ca6114e639746c38a469e3328844fb8a430bce2832780ccbd00061e2c86c87691e022b5476e913a9e0316fc4b6876b052a369e3938d7f0a3532f600187850ea20dac3c280031b4e3cec3c2878115920fbc57a80030ea23f946d3874f23223c0465e858709f6126c64085c11e312fa65f48a18a3232b243c287810586000c1a086dd21b23ce43a8834f1b4e381481e83ef215a403c47f80131e52271c01789170a46033c48283b10bea0c4c131882ea2b31fb40a44f018efa05443c08cd10dea3c028a5d14b0cb21944506514b9486194c5004c938a5e324a8a3c3b105ca06ec0678353191a30dc73083d507a62ecc42b85d108062a741688e22a287452c4a286a2a2530de43a8511f8b06021279dcf3b0ef944761b58750801f0d5c00751198aee3f942504f018aee1c540d481ab1e021692887c3ef201d38c6718892ca21702dc0bf80eca20b15ec0424ae585c61ccc57283289ed317b4735c42b1cd535668e28a548007000c2078c7d0b761d1c7b44be99456292464689ee881f103c6ac8be8a1cb148c6c3c4470a22227a6acc0030f0a1da4001836f0f0a1e041f7867d159216fc6c38cbd1ab213fc8724d8792da0b0c37991070ed6361c4d9801312d20a5c8854df183da3f9a5f4c40f00062b243c28df10d0e2fa43c08da91e7632f427f8c810b7e43946accc911ab1426e84d8a509e771e041f782c307a23cec3798e05207a42b400988ff191a245a78cc25b185937c6001840f15921e143c082c30dba2bb46f88cb89ab3006c58385a497d3000c20789a78f0a3c646404935821a3a1a207c0031ab20dbc34089a717d224d42ae8da11d721d1c3b485a712da417c2078a2f2183293450e89f322ca323282fca25148e29544fd905188563ee628880cf03762f12207c6bd1d0a014c2078eb1944e3abe50a9171191a27aa207c6bd0e0e10ac3b58ab104022f644678ae7169e24bc2a491bd019e103a742ca29142e3a147588d52926b000c6ac868106de269c5f48fb90c8a17b421e8a37144a29845238e5d14aa0b94223842b0a2233dc44f905f03c621cc2d390bf01e62c0c5a18ca302d224d221ec5ed0d7a471473f84210d661ac421585d31456256c4e489950eba354c496892b0c6610f26acc9a70e0e2fa40018687227644742bb810d000e159c20b84fd00860bec39c860521d9269e5f480031ab21a0433e8a51144228cc53e8a430006420c2ae8eb9134e1d1c06787690b4e341c757889a9ab32fa40018d59145e29bc5268a7314122874172867b147e460c1d88351106633ec2f588ab0f8935665f4800320a2356433d90c09ab3000c6d08be90c8a1a1c3c587690b4e3562735ce6b0a8135662f6807d1ab228a44ff8a271a4e27a421585e70e66231a39ac5ed0e6941465f4913a9de728945238a111cba24325f4cbe914e63bcc88c90849de72fa400190d914de3e6c83e4be9a0a244648879105221e414488c80030d0220347f78b430872000c4068fef06ea1a043228be91de644325f4c5ed05e2291c72e8a5517d200ce0198b549de717b44068fef05e2436435e8d53125a234430e820116163bcc0d583f10122147c590cb210509443e828910f2233000c3408eb90e8e2032887c00321b2420a876c4c500e216fc685859ea0a34144887910521d9443e178800306d6436434387391eea447400381d3083641ea882cea921ef1a9c88950ed8006414486c86870c8a28cc53e8a752236354c49688d116b610fc84085770acd43663c5880c9e4f03247934f3b8f021df46638f3aa1a32d0c2ce873913a61814865c56f18de00fa860d16b14f942960479146a11700548634be597ca186a844c03f16153dd61b58f74a0f745344bc50738856291a832c293052a0cb2830c3ef181233ac58550519f36000a653c1e1194d3ee68428a7297d310ac1948327018207845f44eb99d7215a27cdc36b131e0bc48bf87391d0e180c8a64f759b42082a7b4c2770aa53ae62b389d3000d38267048a249c6b293c3638a5482a31df40a8878092832bb474641519cde32f2003c59d1eea1692001c007170e26fc003815100061bd43798e8d170e1a144a0880d131e3fbc70dcb432286167a4a0c00702a2000c37a86f31d1a2e1c3428941000e054400186f50de63a3470d8a71170e1a1471a868292832d0c2cf8e71034e410c4a04e3594be09dc2f685bb14a617042d38a230dea1bcc74686b70c8a0fbc828873905fa410c07784c11246169421f84870916342c0be861b026a233c4fc8c4b969e312a70dcb870d06043c88e4151800e2e1c53d81511d6512ee068885e82a305445528007000612ec70d415192da001c00181511b06)) (q (ReplayFast.packedGroup 6 0x40047cd4eaf986e27ea742c3ed1d09398600980171cc13a163c486eb0efd39fe0098017002a240a44ccda31131398600a89169c731a0476b4e318f163b7270fc3b105ca30dc49489e4895f1e2c33e912881df018c53885ed01dd10f606885b50a850c6e6cf86b3157a388c186c0d10a8503be0318a7114be28d418180ef148a111c2c78a530a4626a44ee896f087a29ec18d86510d1a10ac68290e510ea2eb45a78aff0a8a03240bb830d095d10f6031843d22c5382e3268e0a926b006449a4ccf8132333a5e5c64b179537461b9904a98e70ba46394dad85fa40ca6c3c2fd1ded0ace32682b290df1acc437496586a62592034cb8d00d12e4e27a8b928167378c0594d77a1563fca4acc02912b102f688b80bc8c730d7c31c4c438136310a68fc3531c7133de3ae8dac926b0bf449a439f804e0e7a247c2f3091d33be0d390b8999f008c7b04ba399d64032455c659174517e62fc88aa997b0b0c8304ca18c9a477264fc073233d15462a8918a992717d482e4137a04a04da286c65d0a1931ce2948f6a98571bd46394bcda20e2d0a5a6c2f51fa52c8e3008c9e955f08745574b0f8b76154a265c0911e0910262658408957706846bb490f957a317c54e88ab156d23ae2ea8e4690bf1c443c8c5e5080111361ea81b31eb1096e543890b176631a41aa89150f5638cc4888ae705ca193c1d88ecb01a203244ca89c912b61fe43278f1d03ce1ac47238c5f0d7e1e4455b417d8132026c2014125976e24543d5891115ce242c1aa83b1132227144ab8a4d149e425c3b08d1f157611346e840ef824a018c001896f135227745388a5314be288c8b18a7b05ca0ec48a389f9063603bc0be85ed10bd05f606885b51cc103be5118a53069e0d44507804f119a03bc17e80ff068e0d241e883ef07da26dc87186f30b823282077c90f0c062d0c26085c112da169400380ef04b645140be8d32919b029410783ed05bd22ae36082070c39217e346858f14f60ec41728a5314be29c44ee89a912de2a0c25780c9062620d441b8bb315ce2d7c42b8b1b1c661acc3fc8e48895f0ec429184af106a20dc5d98ae716be215c58d8d9f1c661acc62f87c30ff31b047c1861c895f0ec41728523062623340f781e710be1ac41d88c5f157a21fc55b844b0ff2216471984af11aa188430d8f830fef1afc54e44af8fee174425747f9889623443fc8b1b095d0c6e03189be83c703242918d9f1e3a079c42f806118be221418d412583c61b7489c806303c61b7438391631ab242a4346858f05ca0d543a0890b121224545cf8b4f176620fc5a087ab164638bc455812506aa38bc1d882e50eba0f5c6a98fbb172e251c4ca8b92824b278472e8124915717ac45585ed14e5078e0f18a2b0ba628dc3c38aed0efa3ec43758f3683c7078c4758a19214e24c65768e051f6123ae47582e507620d543a0890b176631a41898e250e82242c5d98b23169e0b944988a591392265452d87610bea223c29d853d1e3a079c3568caa92631d044858bb316462d3c17287070a4624c43b089d5024924c63e28fba91d7018c5388a5f144629dc29182e50ec217d4447892b087a449453f443d80c607f63c38e1f1f61078e0318a53142e293c84b8bb705ca1d844858909111e2d040f18a5507ae44020f1ca49176e242c5d982e507620d54189899112ae1c1c0f181130a5e2edc4858bb318d224543d583b105ca0d545878f1d03ce324c3e88825233603520f1c9ed12ba0f447d841259b3e23aa031c0031e0204940f181fd00c610f23e9cbcd1aa510f640682f11f363fbc86840638aee15a43aa800700c6136c61884a083fb000c78081e303fa3ae42bd843d171e1f4c51489e91426289c28881bb019e10ac5e285a7199d1f4e21e80031e02078c0fe8eb90af64304780800303c607f475c857b087a2e3c2ae86bd1d0a3abc1eb86bd0d661444323875d0ef22d343e9892f126226144dc89e71ab622ec0dd87110bd2175c1668e231d991f4e35e85ed0d621acc21586470eba1de45a6892d125618cc43b8aff1da636dc3e9443d997a000c780812503c607f475c857b14fa417c2d38b4302d243420fec5770ad21d5400384db186244620f1cf01197a078c61581fd21064214677843c985730ac0fec1fd024930ae65e80031856447c89d4c2b83c632f47808b8f185628bc4b1899d13a2293452c8a1d228e27ca615cb8f221a1af42f68d591cfe1d747184b8fa33228ca0f1c12503c607f64068f011f363fbc2ce84db18622c820f1ccbd1e0229f4001812521ae30ac88f8a470a22298453984470ca20de472e8a551b0e17b42158cf70b4e078c4398b4301e62c0c0b48b8e824b3c0465e8003024a07f407d837906ee43120fec12502263c0465e800306e21d542c181fd21ee42026d6c3d71aa636b41db41fd94c229cc4d689e114f229f452386b90bea19442238b2b0a222f9446885d10baa23d40fe82d3059a1c126a0c7c5111d333e2cf859d217a2fa62b48d410add0cae885859e824b2fa4092836b05e2167c2ce87392216106c30381d306552fa60928be90b3e1674648894300de342c0af85690ade023c2bb8cce97d332f43e28125217e3c048628c2b22360dbc2cf8c91128601bc685815f03520d1c171910d17d235624a1c76f03020f3a092cfe50006250c82c83770ece25b47f782f10eaa0c9c19481f7024a) (ReplayFast.packedGroup 6 0x46e4497834d169a0f44192443ba236017421d86a7148627dc50681bb06ba011c08e87e3175a2bfc0f081ed1eea288221dca75148227d45058dd9085610ec7b84565a3a215ba290cd430a4215dc2b281b708323d64107808a8a430dbc5fc8d4305f215ec2bb80530ade043c67585210962106c7e2808b041e077416f83ab0e8e166c3b445218b3a140c2df8520882b258c4ce89d113e6259450e42c589421bec02e880305890b8624e841519150b166a182f90ace10644cd81d903ba2cd422b8fc9058a0e9414a82e0966b15a417c8687120e1d3c3aa876706720e92401c05d1a860be459a84a106de1d5432286810ace10fc20c899b014a0f444018a4d14aa2f2452748039006407a5fcc2f907c6339a401c567120e200c21f84190b4e266c05283d1169a42cc5e4d0e116b52d3650f8a4112aa27d46ec842b019e2f1259acda100b9269e5e48cdc920f159c4e9859c8e97041c5ae44a180ba350c87c874b094230423a5c6050c061cdc4cd8041007e1d2c1a448898aee1c0e340874e89431d9c7e284b91e8d0f0e01f804106910ea61d490e680d3284463189fa80bb1cec0198069078601742508a5b00d243647df44a180d21cec01984a117f2180c38144a1a1b218145a6405d80d2436439d803300d20f0c02e440f92aa2aca1e1c3c51ecd017602e873b006601a417983c517ea00642e0896d03ee45da02ec05d07861cec019806905e6128467883c5081e05548bb81231d420f448378bf50b4e45fc0609083196a22447548b41223620c66be911287871cec01983c300d1128639d8d430065103e179848f075601cc037812323710f0e1e282f31946421a02ec73b006601a402e83c315e6103a1e1c2f30c0a09bc791869f0dbe00540ad83ab10620f0a207ccc500d20174301873b00660bcc20784a107c63b32250c4a1181e004a250c3e502122e02207c4a1120e0224043840e80bb01a44d3873b006601a402e86030c0a1c0e1e28c5911122cd202ec73b006601a41798cc50e061cec0198069198a07d40fb805c969b09bc00c82f3078a3a845a683ab02aa45dc888805c998b1cec019806917f30bcc5fc4ca383f231664b68bf497f3373c4c58b35808242221d4c59b07512bde3288f6e95e3169c6624a91936633ac57849199dfe09ca439c51117b61c423c8c44b22cd02c61f5878080d33c148548d5915ee3c14034895b1392265452c8a6114ba17b432386bd0162144435886b3109a18cc62c8790909b22dc47a8711059a17642eb8a9d109a2f6a3c8c42b0a22191c2f68633112a20cc43b8aff1a0a11ec0f384411956169c2da8e230ede317c3d883af156e3b8402440b195ee01a452e8a591e0a298435e86471ab21cec01980b110b223d448c8e67140a0d44169871105f2262c43983d10f2121ce6b881eb12da12e44188872923328ec05888f5116e216452e8919037216d41de85e9010a27bc1a98f76923329842eb85d914ba296432386bd0d6226544e4895b17b61c442f286b30f9a02141ec89ef06a61002439cf47123102c652e8a5914c21af432389951392256c31988131066234435980b1140a0d440f682d30d623b0c74b8237084a423c55e8c5f0f622adc02582e919fd02c651d82210d02447c4ca89c912b630ac4f740699e0a01a42e98a7280d33cdc6ac8f050e7600cc59a85d310e611ac2f685230c8e2fe44b989e114220d44169806910b222dc47a8f570ba2175405886c1153a1ac435987091c46203e4078abc81630b4c1a886470e2217942018401075e0f443b78d2f016225b2034c1ed0bda148c3238bf9112a204c41986b100d20c6c11b80cf15212cd66ac8f371e0a2cd42e988738bda148c3238bf912e627845238c4b0ba2175443a8873169e2c0c18d8ca319922f2a625c4471a092cd66ac8f371e0a11ac59a8859116e23d404285d3044217b4291864717f225cc4f089fb019e0d4c0dd85d10baa312c3608a9d0f861ebc026811f0fc62d3c18d4c4b83760d4c2f685230c8e2fe435886b3189616d41de8f78989717542e881bb06a6033c62f8abd0f861ec4166804d0e22047c2f08c4b0fc53d5e2e98ea8966b11ac11085ed0a46191c5fc8633166a02142e98f569eb30be46664f5793c230ac4fd4f379e0a2bdc8414d599e0a3562783c1bb008a0472782c73b00663c063c290f89def33c46e74c2b912a3364419896497f300ec01b80391ad1160e5fc830102ba3d6a042c5830d02021216bc4c105ad2fe637a826d1856180c26086a487433e6425f86f307412aa61f48aa895ef1cec01987998f1643e2250c4bf0dbe262c57b808a88ff12ec188440f8ba6403a077cc5d0a8500ce031916300c629c42f6806301de288c5298ac5150629ec5388a5f00660d3c1b4836713f216240288a0f137e12842d385e11686103c52284470f32011c43e8be50f561adc7ab847e881f103c5fc44a180a2018c2c4840f01de288c5388a5f14a6439452284a116862fe6645846909fa1672250c80d00a20bc42e0876709420cb48d4910b1b9e169425f8ef6894307840919179156a107c6458f07094100ce03180ef14462b144df803317f23fc440682f112da1d9c193812303ee2ad48c64bf985e22c7c4bc8329024618145fc8b54806720347f780329def180c2ca8c8a80670bc40198ef72156167a77bce1b07de0292019c033065134de1ba8d369d9b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3205ecf01137e32644a885bb0b3e16743dc8943011e01bc0af8c91193216ec2ce912f043225442a88dfb092211f42cf813f059619048a083d1042a36343a090c31216245441f87ab19e21d8453a80bd141533c6703876f05ca3aea64cc5bb17c9306627e841701292f962dc82188e0b3b64382420d87d2083212fc25f1ed925464a885bb17e92e8e1f5815b1dfd25462dd821915ba25447e34b4d99321ce2595cc290edd2a9e342805109352546038843512a1241e00a9026919317fc30080888a331464513470583521e0a317cb430b3e119c8b045658a22455457b85ed03621ac430d829f18be11143e14519979628aa10cc519043216ec2b28eab1c35146610c85190c4f16ec55345658b7609145a1912689630da41a342198962086478085bb18fa1e1c2cf859d13a61594483856f0aea069c31385bb0b3a167c7878ad307ce3a8489788211e8915965228a7114f6194453b86b90a2216ec2fa89dd1352297c2238b2b17ca23544688b1d11ea11cc57b8f71083e0b3454d8f450ba220842ea81130e0911c621f84710ac918b60ad8a90896316ec72f862d043216744e9859f096215bc0d38ceb09fe2b4c313cea3048912c6780859d043212c47518626896318b42cf859d04322b740ad88c91eae3c3c83388c9074a3f1425889c7201e39fc00a91308c5b02442ce87b9011a167c7a28b0f173a05fc05b83e904be3a840758131011a02445698c090f4d189e54d8a83137e1cf4763891115ce34ec85142198c5e086431385bb005a17f4552859f1c9e06a413b8af48c4f1bb42fe8d3f1b062b845d1415982b2025210cc5bb0c5e167c10c859d1d462e740d38e2d0ade11840218cf10c4e1ce417a8c18843318bc313862d0dee2d3467885bb0b3e34a40ad82188c5b34fc5708fb30b763cea313c5bb0c5e16742cf8ea30c4e3d6431691611cc9189e2cf859d1a7e2b740ad88c90c4d18be3178e91005a2f348938f60936f0fbc4db4f61805a16ec727462f8b763c043178e910b3a3a8c54d8c189eb717fc300808698331674751859f1e0235b47a28245128603040478073098a17fc20b873905c62a3c60c8e070ede0ebc4df8d8d1d9518be2dd862e9eb3393c3c1462f9e0216747518a9b0b3e3a445878f451c9e162c098817f12861e0c039862e954317fc55080168c4f3d5c39c862720ce1e0a7abc2ff12913cee2ce8add1e753d1e16d87208ad717fc2b54e919a7e2b4c1f382f90dee3a445484f3b9822180454c4a018cc2198c5004f398f0a1d3a79bd0ed000d084e10986409e5b06e41fe43c185e642dc1e0828f0755261e20b89869e470bec83b4f05842a0b7a317cfd70dee18bc8178c949e031e1463e4ef383da0ec41728fe69d9b0d444f241898026005c01e4185837a06140c44ea98b4a32446864e8b84ee1d5273dc57d173139662c08f2c99c3460c51747038afa1c0a378c6f119c138d610a836f190631fa6fcca27146619ac4ff4ce79822105c62c4ba79ffa25e2020c79900821e1405840418f32018c020866f0f122e9c79c86e31f65328e1bb893693970dd465142198c020bfc00a90b50df20862020c79900c634fc6fc804119ce272c00a46898d1206f2673c0630f32339c3138ac899cf37e403187991a7e339c00b897b003e1bb44ba4df980c61e6469f89cb002534fe1f48ee68083010400a8ce780c61e644e5c6f7159101063cc8063139601042b58af51dce005a2b5c6f708be18ea170c45b0aee0b842b5875502520142631c08d010e0c044184c2d9cba331248cca7d0cba291a418c91907591e663cc8830969b057469f8adc9063318c6a180630c0217fc045815d0b4a13f427f84db15ba30b426f85a70bfa1cdc2f58ce707a225b47e287ad051e43e46378e590cee19d431587491e9a0d2407f8f3b1bf241bc4188e7b019e41a44fb48319c6a20c45a6854108561a9c5214e5987a219041a18337042a02fc1938f8f20de030460c8ef31bf341bc6fc8e35a132148c7334df9983241bc2a1889715b610844188e7b15fe10ac0f68df9212520c64488b411061376627f84fd164534fe72c8d3e95eb31644db8af50c793566161870099cf1e6467340418082010c31f4d298b3a167c0ad8c59082e010a550c45f1541345e00b8015007d33c62ff8601007d339e0318c631a861cdc2ff86010116057456e8eff12d93326048808f11921672662ca55148e2894508800f13f5318e0318d430bfa33142df8d3f18c533160318add18c5086631e821903aa46547d943a98b7e3f144b682670751328e3aa8489049d0e6e39c839b0edd318e30089cb8bfe272a62cc63f181218ea608c4ff09fa18ea607c63d0a0218fa5f9c30117e509a64b4825084bf2b74134825f20f2022216bc08d011e0b5a031c05d1e02018a5fcce7f1cc223f447f85e71d3d2fa671a8a4c966b259c4d089d5155500fe021803f0add266e1f8916e90070b64108824e80bb017403142bb85760eaa38ec7270e3a0adc16e405d8f32017237dc733001d138617f8e8a893b127c24e84e10a39166e1bb80fa8a431a0488244a18aee10ee1b78d1680bb017403142c5a29629bc504866b147d02562d28d290b3d0176250805d012a0b142bb901f0af61bec290906f183201746a182f9223642cc04a87c5087603cc2b78be9087e06dc20c85a50b3a186c04581550b4e16fc57381d303b2) (q (ReplayFast.packedGroup 6 0xe0c37b878307a205cc62f879f156e1f5c2128cc10022169c069876f08130ebc4ae43838f1e24543d586af121623645a786630d5a29743b0835f0bde3eec4b589a513b22e8c3c186b717da064425889f70ba20e0c0b98dd304590e0e3b083d307062a745778881157a10248464bed802626cc6df4ba387de42b481e90c695671d84510835505ca17bc7dd4907920e3aca258c2f10961048680983ef0241241e015890706c20d541af8ab307de1a9c50f8a0b02432f3c0908cea95670d3c3c186f722de2acc1789013068e040c4f24ab39b1a2e8c4f34907817a2a146b6802b0e82242c4848bb3102a241c4ba83ef168a346c5c38ab30d4e296c5f68a1f20260bc4505900513ea12c608184b095671d044848815170e0fbc3c186b7032224543d589111ab6242c5d98b4f07a61a9c4b38a5b17da287c8098f410d661f340dc8f5115652fb64ea89671252451c50589f51747085481b4b87807600dc7d08994920f02f43a089150f5624445bf8d5b12162d3c5428d6d005613a437b878307a2251c8618d1b170e0bc40908907158e1a9c505896714b60b4c6f090050a4605cc6cf8401075e0ecc4fa87bb18be06cc1b487b30f860c9c0f082371c9621cc025412197a635b405e8bcf1fde048466481f518a2022a5c3c741122a1eac4a384e912162ecc5a786a712ce268452d8a1f195a05cc0f382e51c660a045f6855e82430bc45e7821521fa456c1b3823d024225a412349758026005c00a8974958f00ec01b8e9d13292a160158ad305f21bdc548815b174625b42cf4125802604924a1cccf08f5249e2158661176200440f080c11ee50b2e48382cb14f5241e32f865b141d202e3538a408b07097c53d849b8cc2290a12fc65b0cba291210bc42b1489049600b8906805700ac05e8fd700c500ae12f8583146a00ac0928a5f017a294c04680910eca0fb437a86f91812000c6c38d0d042e136c3dc84170ade159c079810713f2163424d80512002288c17283b1134e30da2c1c25f005629ec2c18eb284bf12444a1825e842f024479b821701111bae6828a148d5728a46828a26805735b4015425f84be023404886ab1fae1d941f68c091b0e343426d87b9101629d47c48a6f0bea244c5d4891115ce29bc3b286b707da02f4541861b087e15bc2b380f3020e1bac1f9480b8122023412f86ab07da1d946048d871a1a1ee426d8fd71f12244448986a715ce2ea4536864f14da1d9435b83ed017a1f1430d843f0ade159c079810723421bae2c69001154d1aae092906a84bf0fa469f8583024a0a6c0468091017a360401586eb124e2b4c17c86b718120af412f83ad0f4e0d345f983af07920f1c1a780f31f1a02240e08741121624444898915169e356c5738ba90f561aac39c81070bd6046c1f9837b1506475430e8dc3044208244058de306363702355c29b011a02444ad899514b62974563914f140a06e40d986aa924f1bac6c08d3f07d20494046809114b228744a987830e8230244898ba905f20d34079810723451bae05e8d811a7e00ac1f48583024a0a6c046809112ae27145248a4d149e425c50b8a51150a1e0c1aa8fa90d72302415e890b1222244c48a8bb315ce2ea43d5861b213e10fc2b780f3020e1e9c4ed89ed06f60ebc7e281bb18ee08847c284c9124e100a092cfd7024a00ae3758b8700550496248812491872e346948a9c905b20b46224125817a15747eb88c300662a0c39e8909011a02440928a331c5a3ab2092cfd7017a157409288c300660234048907d0d4e360c716c7651dee30241f68dbf85e20d1477c834c9b07148c541873d12222b9c3e28909102a2c6c3ca890b169e2e3414d8d3a9187160c46189be9b030bcc1e2825e8d573bec35587cc8d531aa443948c3824a0fa42c185230aba3f5c14d808d01222a0c3e2873d121624444848b4f15ce20545c687950eca1adc60482bd1d422fcc4618b1b0c3610fc69d82f90f4e0d341d68111158e04b40948685093a1a9c83f4d3b8a46275453a8a1f0baa0c6c54e48c393a229b43568a6d143a17542e886af0fb22aaa092cfd71a76000c09286eb00571e1c461802a824b34ec7eb849107da02f45288a530aba023404881250eca0bc4604834d068a0da46c081109a83136c822425f84be08344b64d3b817a0fa4015858320dd00ae375802a9a5305cc4a38bdb157a0ecc1fd4cf187662af264cce9f16c223f2627c037189d32562fe86770de132464858a1d145e0b943b08d409833092c242c4850e412f965138d270bde2ec25ceca531452285c6df8a02924f0b4449341259492285c54281251451078e0f18eca969b098c4844b018bde098a109c67904252afe8dd8a5095731924125825104020d3c30e8b3d18b5056600d815885b7394c39f429985b60a620acc1591929116610a8458817b397c05e4951983216924a1c6eb0ec918b6027824a842f0fb410b82fb0699189e1b6804f1005057e4dc8ab9136902f60af8019017a16ec70d90e309231bd43b242cb8cc6283210ccabf13d1057e10c82cb086202f424885bb0b3e0b2c10c8435217601d4313815e859716ec16544919d56021a23ec08f097e3432165c0bd154a2d0c2cf8be516024724165862d173a263c04342cb811a160c0af424583161dba05ec219048a02f421a85bb0509091605e89510b76167c12287050b763d148e482451eb6) (ReplayFast.packedGroup 6 0x13a436e868d0b1e0e6c23489d914423e042f6835505ca1f640f18c6888d31b7427486f3097e1e0c1e882490e7a242c5a789150f560e6c5c6891110f220fc5d98003011e163c23489b91e26312c50a847d069e0d846c689e7009e0b7c1a18d770b4911f6291890b169e367c5c689150f56244457386f30f060f4427481730d6611f455280a70b4e334c2ea8425121d11a61aa82e50fb20ec46348e330abe0a044a38ecb059a03247238a9d038a1fbc0a4838887372e3429189d114de254c50e8d9f07350fce39e890b169e2e34291891115ce2b1c4de8a2f1466284c6cf83550d661f640308c5f0f7e218c4168ef505d223ac55b86c10f210ac609088f9000d092637984bf0f061df45e690eb011e2a942d286a10ece42ac4a2832c826f28a4541873d122a1eac4858bb307a2285c5ce82b103120d5417283b10abe07841b6831307fa0b1c1248251018206bc1a1804f0b0a04da0c4ca171af227b2003c0bd0312292409086dd14ba00ac1d48a59150e244c5d4891115ce193c80783ef0f061adc0f58003145617b4762861b040210fc1f99043069a0d140798103000e16244f784db1862337424b8a190c720d9c50243f38bda02f452486dd14ba180c63d825b14310ac65148a51149a2ba450b4189824207ac1f986b700560ea436e8a830e7a242c4888915169e356c3d582b10a462b1c5c6818907a22e8c3bd83ef1b8620347948e050ba2367c1aa839b9c661f645ed855e8313048436e802b07522a0c39e890b169e0ac45c68ac712262ea44888ae710f22ecc0f583f30d6e000c316839b08d2062482186b70dba02f45e58ec5040236b41a68345010e03cc08186050b12146400384db0d3230c40ef849703c231a48848a148a33146461f8c8b06ce01420c4c02b017a33ac00989b3002a0d340c4801f189634346a0892487371cf44888ae70a460e6c21f8be08c5b00ac1d48a2f138e18b434b86050d2a386c82a896c8d2f1b745378b3918f628bc4e88ce1143a02948a3836d13e518b64e88b430c06169c6698c7b143a256463442b1817a048436e802b07522a0c39e89150f56244c5d4891115ce242c41f8bb303d60fcc35b800314a2398452683ef1d8a36ac3588e010402186c21f82b120860d341a280f302060d3c2c489ed1e0e322a158c0bd0dba294451489c512ae2d0c2608603000e25b42d286a306960d3413c8c7b027e094c4a282b1069e0b8c50b8b9d0c5a0ec44f683890ff231b477843f380560ea400186dd017a1e0c5e68ba3215a0fbc2348013138e2a1c48888791a1a39840c48d41189639fa1d4c02d0dda17f41f7897a87372d0c6af892285af0e8474682d707d60e6c57041eb824200ac0f5439b82b63c841cd80870d2e2fca0f5c3e705f23e646b881eb152225b425c815b0b410e6e1d4839a87070fbc81e8013078507f6300897882430484094c1fd137d048601581290706048452e8fb115da443a1c1ca751f622bb41f790ad207a004c4824121824204a41c180bd005617d44818aed07e628cc48e890715060f4405e88c315da28cc001896b134a2764274808f1dee250450689310efa13fc68649418e7a242c29187610bea223c17582ed122a1eac4888ae7169e0d7c35781730baa324c6e4493186ce3fbc54c81f5041e456c4b48248920f2bb40908a83120d24765108ead19c5241e57681291466023c05e81210e7a24444848ae71d5a3bdc4d043f3825204844818aed011e0e0c05e802b15a60f9c35b850109f6241c5108bb71222244c5738ba915060be41f380bd1a3a427c52182010f4e0d34079894107e5240e1c185f5017a00ac46185231206247456289311f620fbc7948b4d176d24765d191c092072b4c1f38fb10dfd230e5288fb115da0fbc7304383817a29345368a6f0706148c562893119222eda094c1291ccd12660b88d4c825b16cc62f4129817a0484094800320fa00ac24c84e912061a9c518891d05e22a1c4888ae710f2242c5a7864f158e148c04787070f8a3bdc6258d9f148226841e8812d0c3a0804461834f06be3f74505804f05bd230e543852312162d3c6cf89d5171a24543d581730baa2f6c461840115e20fec1028955196a0ebc50580c1219104b64ea8a8709d21c1c35b86c10efa04b41a7835f1fba282c0278fef119a2a624d0c78318d636fa48eca8712162d3c5c689150f562444573864f158e287c1aa83b10e0e1f143fc8d3a920702f468d44998e0e1bfc3c183ef215a40f47948e610026062402189050ec2148c54385f5123a3f34485888f12063a7c171849d07860da42c4412d922a1eac4858b4f0baa230a094c707024200ac05e8ad307ce0be435b8ed90dfe140427d8907134228645248a5b14b23ea4327891112262b9c5d4909f04021e9c1a680f319ba27bc1b68129025a281424c8638934302f4090802b07ce1c1c5698ed9120e41f435b864f150e244457387911ab6370c37f84e906fa1dc42c786a7149e287c1aa85d5150e242c5a787d90a4626844b3891115ce193c3e286b31b3e243c62f82e910ca3eea4a0c129025a126624f82770931241e1e28ea1172205540ae8dbf23520754139c28f04e502c60588940870730d453741219ada02f4015858f150a241c52889d9134a25ac52e8a7b146629d484c876115660c0c0908a0d0bde0d7c3c786631f76242c48a86ad05da0bac5a786af0f56))) (q (ReplayFast.packedGroup 6 0x182e056860a8c330b4c3288511008e06ec2f488b71172204c43b8d5b19ca11e430c8af692630ed467849258c023d6c464808b1f6524761b58c9a920f06a41f8490592f202d45d349038fd60472475c5051a05230e72e80030a1b230c2868a4891871434679489f927a047a0d0c54f21e1061e0c381a1037903ae2b980eb1fbd218e519891f145d03ae6f480ea8e931d643ad8a6481d71f542b980eb1c421f1c7f58a8081d703ac2b987d50f0a1a043a4867715f6043408788630acd223689f807490c73adc2088c0b0086170c04880a517ea0fc2075cafb021a3f8c75b80710b8603ac44e482d9bf616ec73147d58ae643323e3c557130602d457d412d825a2cb453f47ad9c7a12be3588ade825b11ac1248a55112a1eb43e381ed03ce07bc50884af14aa27844d689731cba14947098a6b075215ec4fd80cf1a0e16d409647c7912a295423582490f5a1f1c419863315fe30943258a1114e612bc3998e5d0a4a29ac1d4857b13f633fc1a78c9a895f151406784af13f51f1e39785410b4e32223d6c46b049229f448c863314aa21dc44a89e1135a25cc28887ad08f629cc3e38aff0d621acc397843d1e4e15123e3c04503c207b47718a108f5b295444a863313c226b44b986170bda1acc0318aff0d6229ac0f385a919551bae10a8b188d3311042228a9e8d2f101c227448b8916015234acbb3111e3bd418c82e90c3f2adc1de8c5e827b19dc3a840a185e20dc4073858101421d5411d8243068a187c09e46399e1a039c3b38b550c5f10d42ad462d8bfa19dc71a461f9cd21a222c4cca70a89161660884c48a3f1cdc20e45198c92329459e8bdc8a1b14942918a5689ef07d4107824c892f0b241e9822c81870d6c17480c288ff07848a185eb0c2911f607483770b023eb409e44698a4a29aa21cc76b0f1629f4523851114aa1dbc2d3824912321ac435984391422049c4fd81bb1c4e301c2f444398b4e08841ba84150a9215040608525065e29ac0fc896c882b225c5a78879116a11ec66785e8824f015452a8249148e29f4288812714d614942d485c90a8229845a788b51ace3492093ca7d00aa284452a89190492291c288837700ba23e428f8415024e169c5a184391641049e45c889714aa15242a085e9018239740d78126882b23e42fe8d5b10f23dc468286b7087e1a7c34e86432356130488489b287530dbc7aa806287370e6c0798a25146e0ec417289fb00c629547578bb310ae326c1a981bb14fa347c20183d105a60d2c10a8a108737289451b83b113f60d4c0dd82e5207e289451b82e507620e6c52a85bb1bf63d141d0c57d219d0e6e4fd89a71d5d0e46060885919b2046216bc73721dd06b63bd81ac85631bcc3768466849341cc52a41e3802e422a0a8cceb13663262094c02d07da0ea2092c1d50d3d02f633b8cc2805743fc8bb400380061e143c083ef017a000c0318ac90dda1e145e98d6d00560492058c6a713ed001e44685628007000c0588a35017a294c003802b02521b7453d81511f321bcc25f8b7d04920f447bf813f144610fc22b86a107620b94522825322ae34120a8c1290162000c003802b1d1a0ea41f787830d6e043c2b7843f14e21b7451a80bd14a62a0c2f68151020a114c4fc904308fa18c41a38a2304020d3c1d880cf05ca2c1430f415187de043c2b7843f14e202f452986dd14f628d4522862f03c6274c0db85111a0a169c25885a50d461ce444f8875144604fc12982e30e5620fc1c84129800604a2058c00300560b5c05889be8243405431840b18f0e02c2001c121000e2bb401580bd00061bcc25f8b7d154a3e641d08f7f027e169c4b683d1049210fc22b846304f21a8454182530e7a242c4888913107e21e445d82b102a20e6c3758a2087370b941d8838882a3230c55f8a39173a17a423c850d0442333a001c0bd0242001c576808f00560e6c54184151cde000c0a8878307a23aa427e84f7186215bc2b38c6f01e6041c2c68aa70e7a24c4489909b17521a9c8d04415873604840038aed150602f41f38ad309fe14042ce856f18de25b42e080f3020e03b464f87d487e70f141798328873704840038eeb04b7118c37b81eb8ade31bc1a1903483c702f42c68eb88243001c01581e307de001c3c186b703d60e6c36e802b03c602f4541810f0ade10fc39e890b1222244c5a78bb315ce2ea41f9812108d6114c082904308fa0d1c1a6837b040208843118414824300ac00381eb02420e6c3c186b70dba2a0c0f1810f0ade10fc2b480bd0e7a244457383f308d221e4485883f036e274c2c685a50d4612c409f82530e720b8c23f825b0e523c4c1c8c3b1072111fe6848a6e88fb44244c78695227a00fa082c1051e9d11a63e38a2e87e72f84526439b80560ea40f542b18d5628ca12dc6491a9107ae003802b03c607ac0d581a912a215ba0f5c02b000e078c3c18fb10dfe3fd480a856f18ce361c81441e38026345a090cf8b04ce0f1c3d68ab5024234bc01f412187d642d400b803e8067043c2b74007817a04840f58007006623e409081eb017a001c019802b075104de5a78bb308fe1502003c02b024207ac00382490de61e0c36e80bd0562000c541813703c628ac52e8a1914b217b412d41e3817a2b1c015824909d21b7434687710b1e0fcc39e890b169e2e3448a87ab12222b9c5d9891300560924379878307a2) (q (ReplayFast.packedGroup 6 0x22d44448a470b4e27ec71887e7995229f23f2c041002a169c2e68b3b1112286c51e8edd1802299c82889f081bf037c0434145828a2a723c4cb4315ba021a38aca550bef173452543dd8da60f743bc428d8bee379a0f9c1f3051a4522045c08b0e79126e2b7856908b6163212fc65b14cd022639b82f505ee437a043c0870111022e12f849a8113022c04480128dcb05e44374689842a19cc2b6466d8dce1b94009456d8bfa3b6a247c65f140d11662e48a5c87e73c943c143ef86d2377a1e1c36720ae2a045fa424387da0fbc22c8012828b20743c98145054d08ee3358b7f10f233946b9847683c70dbc50540dd8e16100a021c3ef002500ae18183b10622387c8d34015878a0bcc0158043078a00545b887850f1600ac0a880dd078602d400c910b03c62fd42d382f30c2e1ce42f58b3b0aba0dac5858f9b064e08ec5a58d0103c2090c5358c1d1232092429288c68487173453389f1149628f40dd83f283c70f14247806f0ad903760f182f300561ce40a8801916e21e1400a83c504860f0c88580dd0ada123c2fe8a730b9a298a2b6c0730b8e2fd21e1c1510056006417983c50fca01cc03785c70509090e01580e101d645fa11fc7851675078e5b88785167605460158b710f0a00fc56e404381c2213a015c02b17e900f644a8cb480572dc43c2801505e60f1401f893f00562a041479186805700ac0e8828f007a03b43f2403f8b761e6201ec06f031a1f9200ac3c50ed60bcc1e28377064e37bc0208785002a2cea00fc2f3078a007a017ca4b196a295a00ac59b0af6251c08382430029007e7e58ea0802f166c2bd894708ea041c11f8015891615b2009c03f1cf200540098017005e007c02181510f12271a017c03f1cf2000c4e78015002e004c0218151138e26cc0f1803d11fa0f0c7468b251cfe19b43a1890b169e2ecc3c3802f1d3e1da47ec85a716b2245a017c787005e07b468c415182a200fc73c415199d6000c4e783c31d1a00f447e8657002e005400981e30e86242c0a8852b201e149448b80431626185c38a41e3807a23f41e1835f1d19054600b8015002617b400189cf02a23a7c017888f0ec622920a8c03d11fa0f0c746878f122a1eac30b82f1002a00f46758e8706d223fc4d9834d07a20f0c74688fd06be054401e88fd07863a34675801513660bc41a68e8707a20da480288fe82a306ec0f183fd0f0e2e2201ec8e30ede005c00a801302a20f0c74683031242007c3f3873d122a1eac44c803d13660ebc7d18969129a091a0a8c3c31d1a005400980171242007c3f3873d122a1eac0a88917129200f46758e9f12ea0ebc4cd88ff06e6039c344813293370f0c746889918a525d63b788e3802a004c00b8151122e2a0447189011d3d238e00a80170026054448b8a8107863a34490801f007e39e43f3873d122a1eac485883f1766226400189cf12ea266c47187631ad5266e4ba803f1cf2005c00a80130006054448b85c502c22b8a4bac017002a004c1e18e8d02a2245c5408921003e1f9c39e89150f56226401e89b3075e2ac44a6cd8906da23fa490c015002e004c0a88917007e39e41e18e8d1132000c4e7803d13661e1c7ec876b1d3e0ebc7d18355005e248454085c3052a092c3a08645222a245476587ab018217246c4900f1eca23fa490c03f197239e20a8c03f1cf2000c4e785a9007e39e400189cf0a4a0f0c74688990442005c00a8013007a33ac54888e302a20d5401783b117862d9c3a088ff018224541b687ab1fa204ca44cc22102a200fc73c8015002e004c44c88a59522238a44cc03f1cf2005c00a8013005e0f0c74683d119d626cc1d8834b069a0db44a49062851b0a3412548538b5214945ab47e78786196c74643c38786403c44c83c3154a403a3c4c9b313be25d21e1cceb13662c2c74f899b0af623fc00a80170026253448b878907860d2c17c83d1191a238a3c4c99b0af623fc00a80170026253448b8ceb13662c2c74f80cf0f12007c2bb8e7f0a222294429836f11fa06ec16980470cd630843f38cd91ab621e442c88b71ee211e44908fd508860a2c15783bd1de1266e00a80170026010c675856c8f13004c00a80170f122534807899b154b000c5de499b8026005400b8789129a226480747898f16005400b8013122e1e244cd836f19d626cc5858e9f154a23fc06783531566403c55a806315aa005400b8013122e273c29288fd19d626cc5858e9f084639fa55ac8fd1d3e23fc00a80170026245c0678ceb161239fc211873317f12ace00a80170026245c3c488998ba639e23c4cceb13662c2c74f8aa511fe0d4c00b801500261e246ff802f11c60ec41a08899201d2a961b8899b00061e244e78c010b92403a4cdc017002a004c1e182f9133500fe00b80150026174c01f900e9533139444e4a85893a13ec24f49bf8f0a291c29b8eb10f32173451e49a7819a150a4d0c5cd148d25ee10d890492b31734508494786ee0bc46928ddf034a1a224a0c5110cbe389c43e88770f5623d47ea87771ee10fce288842b139a26644af8941178a28b406083f2928b19dc1788bcf204238d23a6c5d70bb235743a649418a2210ac5e285e9019a22cc5a086b30d62175c2ec8d5d15550cc619b8331107e2ecc1e88c6907620b940f0838b0626094c06090f10c02077a209c18f0c06139420991af00e924f64e6800313c1) (ReplayFast.packedGroup 6 0x1e2c6dd84390e5e18f402e867b0cde19f432280f712b6295c4e489951476281452c8a2b13de28641a8804703da24a40dd8835106e2b6c5bf8ba90c2a414c425811f0852080c16780cb0c3d03de295852d0a5e28f4503895f143627c44e68a2d14c60d444948047037620d441b8b7f10f22ea408e90530a0e03dc5c2471d94961d8c373ca291406293439a8a168c7b0174337878b18fa018a21cc78b08721daa30fce0d0f75120e50d8525142d11a61eb8a2c817f02fc04344279d0a004a199ca3705ca2892034c0691449063e7ed8a310ec629920acc46914a901760ac878b0ed21dac0c787510e9e109c03a82950e4e369c2be848303e6000c02e83330c7d05663c587690ed6063c3a7842700ea3f1414a87270e3e35fc6d3857d090607cc001805d1b5e19b437381591eb5109e3c5818f00e6170c271871d084e2f1c1e7451b8cee2a3a244c2f3078a3dcc1d580b702fe007a240c859005720cc015445588a630ca198c0211aca187c18c43019aae308c58542d99466289c4a089fe84eb0f4c1ea83b3200d098e00188448497334466388930025090650c8d970ba6000c51241f38ed2375c3b541df85ea0bdc04341cb81c60da419441698006171a084c66b1ee102e633b9104816b0c0404340078ce61a2410a8a790bde11540b480b5144a10241a7836f03960d3407981f31ffe043408480b914c2405c320843f048228dc85f82e503be001a120c2150ce611540b481cb069a1a2405a8409069e0dbc1b681f31ffe042480b8641021a02e430088311dfe0b6477781ff183107ce0b4834d01e629fc31f863d087e19b408781a714c23c7c0efc52b0495001e0038800839711540b480b508120dbc53f836d069e28943448a790bde085433983d10672072c31f863d181e2ab457a8c4d035228dc85f82e5076209041318c6906263abc0f080c114aa43c405f81df04ea07cc02984890902260a131c82f107a0e342cb824b92a229aa120c3b105ca0f443ff87fd108220bc1c58c690626094c0f080c103be43c20e5c3d108aa05a405a840906de29fc1b689fb069e28943448a790bde085430081cb1f6a090400983e3146e0ec44ae424194f243c41f281a9018228dc04a82e5076229ac189882f04c614ac2928a61167e29520e5c45502d202d4204836f14fe0d3c5128689148e19843a1890b03960f9451b90bf0661072e05a845502d210241b689fb06de29fc523834f0cc21d0c48a87ab00a618041e882150ce619b4320824104960b1c0e542418ce607fc120807318ae1c84231851a881308543398c7f1fda06ac64190171ffe1804320810d01fe10247fd80531e8e07fc1264409842a19cc3208fb500260b642428802816b11540b482150ce60d9c5e7901319360f446418a7f1ffe03fc05a89fb08120ca222ac2150ce617fc22a836705e2320c80944558ce608542ff863f08c21154523863d0cda1044556801d0d1228947188a7f0cc2238a475c36d2059238e5308a790bde0d543a1890b12122ecc4718a3705ca098c1d888c30a560c4c53580c11e89238e17c8c4d069a069c41846e1803a18046e646df8dbe1b8400946e59aca0c54010831905d20ef478a469586a207b432685ed175a2ecc30a8d65062a135c212872d0e661a5208bc063002e2cea061cc4712162ecc5a780cf06b6196c35980c30022045c39986e48187033c1ad80210c26030c18c81791e2922e617983aa914b0f8c7b1459b85a6197c11744399f8a1e2c5bb432b8b5229ac29b8a250b4e2514170867716960b0c2c342e1865645fa134c08f21d1049e51285370e0e049c52382c30cea328c2bb845b00a20b84542863a824f289429b870708d609a42cd86770d4e049c53c42698a2211ac51285370e0e014c4fd8ca9116e18cc44a8877049224643538d071c4e150453c8e1d1422325421c81e10cee0dd4134400d801a1aa60318b3a873716a4535400d94c20de42c08755073600344d7439b961e2cea161c6a906de14dc16188a500c61e6449b839a914b340459d42c385861aa67f08a5485870dd468080150a6e2cec02e823d9936328c34082f1179e404c10a823d035607e41f88f950586272c3204651951e3fb2213c041002a1aa43c284271b3914862208f42884f01042d380150d521e2c45288e30a421e142138a6b14fa27ec6ea8b4f116a0dbc6548d01137d109e2e68a6713e20d4c067842714c619445518d07137d19460dd889b169e1fac45a811f195217a402288eb1479109e2e68999139a257c2ec85d70d7a109c2508a3c884f033c1a981bb0a2232a43288bc5116e22e421388951066356c62481e910e5148647188a500821aa43c2878b0b4e08841bc85210af603ec7aa8645124217344af89cd1332299c51e8a630d7a144421585ed0d661ac442684150c6623fa490ca6b14fa291c53982490a4a2d6428885ed118e07bc48bc6b1082923fe4688cab15fe070c5ec48fd96b2290a471c04114961aa43c285cd14a92296020823f0d51226626f8f1090df172452c47e5971204da1f4c3eb07d2004a354c041002a169c3f28991142e27144ab8a4b0b9617342e785c914aa29243be878115522224797834117a6334435b83d1147227b45288a4d149e194465488b9117e356c3d586a9077a36223f2cc710fc9213e51089e7195228523f2c041002a2cec3f28a6b144a3cbc4fd8dd5169e)))) (q (q (ReplayFast.packedGroup 6 0x12bc23f82851c7a12dc05342f58bfa28a4513842b05ea0c762fe8a290a4a1ce451681df098211845a191ad0a3d0bd666080110b4e030404f8739063a1dba04fc373013e0cbc17a81df16aa0f2c25b82708e8f15dc33a8bfa8e6b3e6c04447278d8a30f2391c5d31bd228aa38fc1750a911c7600190be82db1cac397873302d91c563e184ae8e0317fc300914c8dd3021c2ac46e78f0a1dfa370c89f0a85159632485648cfb4754487467b9c5e2e4a30fc5ed157108f67f0823c858b0b1430f464181c244d2045c73b011518f60ef907a87bb1d741ee463785f61d2a315c15718c5072e17881ca87df0be445242fd85e20fba0b2c6ed19f1058681c80e185f60582043c0e1010d054e0a9808682af055c043410d821a021a06dc0db010d036606c808682bb057404340b7816e021a0b0c2fd010d029e05380868037006c0b0401980320592314c01902c1044600c81108c3f28244f98a3f17aa29ba30cc35d1e5517de1ae86188b7b115c561458596a6262c04345519b9e3aac043449d8dde127217fc97f014a021a05ac2ff0169007e0c68a810b760384147801e8a0f1cdc1a481d91d0d13162d3907481cb03942de855486030c042ae90828917039c879430180060c0220bc5810ea90e868738fae81f7041c1b882f9152a04ec24580fa85ef368417b908286031724533413b868e04ec09c8e6901ca06f217bc00314ce368422c40ed83fe10e42be80530ae619dc07640958cee0dbc04a41ff8b020de47aa41518cee0dbc6808f2300a602567718095185d03b61b782151dc630bc3708095852607fa044c151011225b418083a1079602540fc8375210e0cbc17b9002812b05441d0830100c602541b582f11e462e9c39c862b1e990256180805102a20e840078063012a0bc439c80ed22fe2fec7a6910b0b0e18dc6a085a4812b05441d0830100c6000c3cc836b05e245fc7918ba712fe442c00d826901290e8618080890b4e05441d084c5001e000c3cc841714aa27ec1618a47144a09247dc44c58602000c00781510f32105c5a283010006003c0a88799082e0f5c35389f5149e323450f4417971e29f21d0c003001e05443cc90c486030e8400781510006141c07fd01f22261a9c84140898112054403180030f320e84791830101fe01546e78739010e105c28d43018112054403180030f3203fc39c82f1060103fe1b880030e6e03b407f8347098a0d22180c15100c6000c3cc8dcf0aa216740078b2b060115460a88dcf0e7202241d0850706e2000c3cc85510e8e1da22a8d0a10b3e2aec677450786e2018c2bd80b9020e2a5400b80fb00aa42843148dce874305446fe80628113054404483a100061e64628800317022c2c262ce7117dd0e861d0859c88730dbc7aa43a1800605443cc80890036003c0318b2b160e131427e90c50cee0b8610a864081db17fc300808681131674007815100c6000c3cc876f07420c0403884b5185203b4043808905c20dd454442e1801e000c0a8806307420c043b7879905c230a21d0c003001e054403187990cee4314007815100c6000c14284b5010e022483b43018602261c4928584860313fc3808b07011a232467341518b761dbc0a88b0f0b0216ec7a2859d1c420e848e48285063e12d439c808703b20c021d0c5bb1c7508c60c5829706460f3a0a8c5bb02a215441d08dfa82a316ec0a885810872154a0a8c5070006054411885732325141e0a8800f00061a9c28382310ae6420a283cde90d4e003c0019082846316ec118443986e23a2a01fc439000642fc00a8041007e141c2c0857d0a5b16747518ebc8a0f10e400190bf007e0054020800f0aa637ec20f859f0182208428380eb06f23d5400687592225141e271872d0e52467453a8a0b03da197c30a83511c31138e50f87591449105e20b859c89530de409e44a58d4e299221cc39b1d06063a213cfc10ed10e6e3a48a790ebe29aa1c1c3411d9a279a1a0c35306ba27f2167c6f30dea004a08bc39b14a903de60a8ca8819728b451489e91baa284a02ec4a90949003e007863d0f16045c2ae834100ba2eec2b985f718390176167878b022e300400780cb0c7a017433d866f0cfa0e0c2b9875301ee1f1a1c1c71d14510b3e08b8341001e18f421c8714822f003c31e81170872364a08bc63d1b62003c065863d00ba19ec337867d0f160e0c52587630dce2eec2c382cf022d0e0e1c1805d0cfa01f43c58fd8801f003c1c1c05d0f163c6c7c98aed00850cd63b58c2903e50b768568382859f1e2c5ff87690c7a017433e8f1b05ba07cc27187230dd2109c65e84b0801f017433d863d001e268451e400f8a6e003c02e866f0cfa0b3c19a82cf001e14dc02e867b0f16161c5dd42cf8f16003c68782ce801f1e2c1678c01019618f402e867d0a0e281c50d800f13e1141e02e867b019619f429b878b059e30042e68cc489070d74023842b16be2ea458e8545036a22ac80d42cf8c7a2cea065c05d0cde18f4065867d0a1a1e2c60082cf09060cd61b582f1041624d466d8ba6859f18f4065878b0a1a3004167805d0cf6141c33e83350e661cbc322835703da14b457f8b4719fd14b631e80cb0a1a0d042fb81588a0f28f42928a38866b281c2928a02859f27b429289f08197032c2b9878b00ba19ec6dd8bbb0f8e10e43a980f795f60cd43b5873918523cc2065c78b1fb2) (q (ReplayFast.packedGroup 6 0x2ea458e88bb023e389c65480c1196121ce7718755042a0dbc6178737068a0a4c7ca48638e6e18042ff808703f921165208ca913e920f62ff8601010d105e1b88416905f20bc04485cd14ce1aec5324589975a2d3c2c48614906b16a447e41859016290a09ac581030a036c09a482f8d6e2b2480f413986ee04e23a7c74f22fd20a617c81071bbe3a1c2de8fc8901f1f9c523480780ce01f213bc27704e2118449148038db61a7a400c4250c291fde4d186490d1229ca3e3c679185d1ebe33c8bd68f5b2da418c47998d821fda3c5c68722391dfe4f880cf14951d5633b8bd68e6b355c647829113ad0ab631082ad0c351c8e1ed8d8e8d570da478546418ae61d545fd83710f8d028609c80a100a90b8633982e0890b2de40704213842a3ed40b0867118fe3fb40d580130cda0ad440184850425146e03e809e8a1f0db408386511fda1184070413981ce160409c449d893a069c314449da2d2069c00d44838d7e1c244078828815f02bc287447d89ca10da228c6d11eb90b666418344827b10ac330872f0b4607b40f781e71c261ebc62f84d909a6152423d80cf0091032e0f38614818b32d42a08acb1e2d027e16c809f0c8228b204fc47d027a28a406282d91bfa27a4292858f08a2003c519809f129e26f44c4834f06d60dbc5098d27019627fc067889b0cbe20e437288c688fb163c06282d90cea1d543a88577047d0b6606284831b420b640a8c94502a10b6609e8a29144e10ac007847d146e120c6d082d913d1120e89c847d801e28cc06287851ade2d12228c451146e03142f788c5146111462f78a310bd6003c519813d1452027c062845113fe19dc71a861901c2146c513843f08c210ac3558a2b16a2334a228c72f018a003c2f585ef146208842288a27221a19d46d0857708b6351c028849c88a3003c519865f027a28a404f842b0a22150444b88791c4e174c24189e8827b11441b7845101d628ac0628735027911463bf847d018a1e2c5168723117e003c0448a3304e21144260882c8e4711f4693872313fd1e2e23e8d2713fe1c8c45f800f14661dfc4f4809f018a32a45138db5167e1e1451585db146d11463bf89e9013e15f4228472390321dfc4f480c5001e28cc5f88a271b6a1e143918a368eff36ec6d08a2b0e6b1e1489b447d818a1d3c062836b127606f4029877f19360bc41948b1f052e11f42b9873512c219dc8098f95185d11f61b58b1f05e20ca414b893b1caa07ec00e8735153210da0dec36b127607fc2c080e700aa04e609c847d1a5a040c0de477f818a1dfc3c5874f0ab11cd61b582f104361cd23c5c36b05e215341948b1f052e2a023bfc0c50aae1d3e178874b9e461ce42ff80868e6b0d1458581118356044238ec98f010d027e04f800f1465027e38e8a370e6a136404f47358b4e03142d68a2d011217f42a8471d8b4e32022a8cb430aa1027e04f8a290e3a289c391c0c5167e443238ec71d0bae253c4de89890bb21c5238ec09f1452144423587070b4e031447a88770e3a17342e98a2d145615cc7108ea71fc6107c72a843f1bf211ca38ec09f0e4628a204fc94f137a26242d485b30b6a28b40078003146628dc3208a27013e2eb447985d90bae1c5632e88730d8a1c52320c003146e0314551910c8c330584316452181c21ce2228cca9144d031600780c50f0a28cc062824b16890cbe20f87c6818b003c51b80c5145e17b4519864708a228b404485bb0ba628ac07585731c421cd42ce841f1a4e130430a8641118210fc5818862818b018c5168451018a018c19740c59452018c5168a2f0a4a14842d4800f1466191c3c2894f137a262469b8beb13fe27a40dd835d05a61c7444a88131b3e150c2a080cd018a109403686190d66080c78a471d90b23cd4200452180c628b4513800f14661e142908da313d228a407bc42b0a4a03dc2a04521801e28cc5138063145a28a451782950907368451542958b524392072c58101ca0de459385bb161e37ec2ce8231079e09dc14a8251009e3a8a228c5cd146d0cbe3c2833482db079c0b68ef4831f1c740c7431d8e56184217ac5bb20e908ee27a82a30f85027e516809f146a169c17a409f929e26f44c4809f0476384c2da84ae8477289c32e842b211a1ac4359823a85eb2d145a1853700c609c62fe85508477289c4de894f0a2228b40018a37157a1ec462f85a7168a19742158989013e1cf4709891110f208ec23d8aff1fe2284c0f68ac0847717b42f88c5f10d634142eb85d308a107c62928d54813f289c32e85f315fe07944ff81e7142614dc383842b0116244457381c3047628dc5ec8a2f013e07c4197423b8006303451641f18e0e14dc513808b12122d044888ae7168a19744a789bd131207c4395872f0a4a14a418e8aff145a28bc0018a3710c61af45ec877903860aac29041f18e0e289c4f4808b1222244c39d8b450cba10ac4a789bd1312330484680110b4e030417a8aff09b2078435982850f7e201c1b081f1145e120c87e89fe83e301cc18185fd047607c40e082710e7212dc0ef423b8e0e0884023868b04750bd64f48a270cba10ac00880c5211a0bd2197c9e90cba14dc84a8011018a030484682f515fe078487e42f5929e26f44c487ac813f28a45138ec912162eb45a28667085617f44a789bd13120bd4515909518ca423400885a70182027c0f081f50b46) (ReplayFast.packedGroup 6 0xcb2161c3af05850cae32285fd012e027436d86710c86390c4e042c3951a2e6c0be42638862155a101c0c10c8a025c04c86130e86242c4898b4f1752047c4d880e7138a31742a441598bfa190c80c8348825b1fdc32d8a7c824f195439e41179d86080c5ee84f3089d01162fe8f3e801b049c08b800d008a0b0c59d8263219e2c3a093c11701d6011208bc00f14fa0034022822114aa0ea45358117024e29cc32382c3148e09242888b590d66245a093c045024e0de40068f54824f27ec022812d0cee11dc093412d801a3f7c0224127824e003c0228681148e04b445b880e824f2954007800d008a289472a8b9900c609240ac81170a822d3c45a880e801b00342c081270ae615f459d82630a59049e006857316760034007901f0afa098c4c782f11316021c8938558801b0114161800d0c5a22dc44a84e50b0e29540228249024e045c1958062824f003c53e8a55024e1504031815889cb00342728a24801b1aa42bd8a61008a003c006901f0bfa172453582630aa11aa652385870e6a04b445b462d948e289427289fb0de2161a272c2f1008a15ec272901f0c5a1aa2272c91d09c91bc65128045128a1bc239ac9fb148e01140a886f180c6045c00787e68dcb1a645ee466ba2d215ba320c9a912de2a7a31fc5fd1005182e2e989c88a430bc423a8f911bbd10de39e890b169e2b2c660843d1e2910be218868f0aad098e001804504c619dc2dd80628827262c0434263811216ec001804500c601041d485fd0de2085430c85210c7e46b42308aa1220e23ac2c341f187720a9a0a2c4351d2504de3c68a7f14fa051409b8a4704c6295412481f1101a29aa131c78d1fb205120f8c5a903e104de0a2878d026e3f6452a413794fe29f432d8137146e098c6d28a6b08d627844b989ad0e7a16a429289111212330457384250d4e29e4198841305c61cc4176800b0f2621c42e785c90b9610bc54e8ad1055a29ca217c4f1089d104e53e8a7f026e28dc1318da514d616a432d8df2866317cc17ac2eb0ff9098e1318145826e28dc3c68a7f14fa28948ae83330662295480f841305ea29fc3a0890b176631a41d881e703de196c34689150f5638cc4888ae7107e27844b989ad14d6369459d85cb167e29cc2f6828d0ff20512209c78d026e289453f915d06660cc452a8a370e82242c5d9901f0ed630a41d883130182244c45d84131b9615647a285a7101e27ec2ba8b3a882715542ab8413086d0cc651b83b114fe1d044858bb30626032451b8a7f0e82242c5d98e2f18d229f44f08973135a1acc0f384cd1b460c665a787b6826f29fc53e865b1bd629e43c68da313c226b487c842714aa056439e890b169e0cc42a181370e5a22f43f28a24826f1e3487c842702b229546d18a7f14fa196c39e890b169e150c18c83310c1604da18cc42714aa034418c433196e2457209bd0f9084e2e240ac8a5516ce196c39f890b13c225cc4d68319169e1acc09b873305ce3c542a0431996e22892054c01d0c0a2292034cca10da60f647994045801e02a4034857d0cd629cc5088641144a07b480f804511963a5c20f8319013e04d62a98a81078e04d218cc64100f904d617c82671316350c1d58605016e155a022ca110c8228943358a7300d202a480f8a7d05a60d4432681ed103220e43d582371252011404f842705f2262c18c8a810ece099c6b88d4307560f441f2860522d23f5409a89fa863315f43b783af1f8a0c6421a80c10ab501a65088641144a0d4450880a90c822894335800f14fa018c0ac811714aa29cc03482e905ce0cc44088a550bda19340f6846b13c225cc4d682d3046e231c21684250dca2adc41b842f18711b9621286e5156e10ba198c1ed13c225cc4d68bad17663a5c35886b3084a3c54068833080d319043358a5500c60564054811700d20dc40ac811714aa01a486b8829167519ae007866a8df702d439c466ba03e29f40548641144a28446fe89fb231e027c32cc3b112ee24a2320c641123a019c80f4641801e3e6c80f447780c6045a054c477144a02a4007901f1676190403386a88c8316ec7f8447788ee02a41818c2d142211dc4fd8a4703da003c53e8bf10bcf224c40b447788ee02a43548477001e407c2f385a7022e01047f890d68bcf11dc007901f1422291c0548a6106e217f453e8a55049217246698a6b112e226c0208d5b10f220e404f81091a0a24a435b843f144a1a7c5918f4905e2048c39a8979220e0362272ca6100c626ba23bc00f08ed04ee09d84e1230911de20b8687203e015409c85fd1a86146a054cda10151079637d85e6815311dc508800f13f60d740dd8a55148e011c4f08973135a29f433585110492389c43a887d10ee2d3c3f588190f5623d435981b5113a047c0ce8ce517e23f547b880a90556079427a8dc888ef3f8c5088a4713f6011c21f8641083e13945398afb0cb203cc23b887d0fd622760dd835d023913963208411083e10fc5088a4713f6011c460891d07062894612843703da11dc2728875113a2eb45d980c11dc9230607088c08c83190423080e1001e2306568901e8c831904007868691570a44350441d887e12dc20e48a58d3e1a8c27f84c290e70e941f283e300250ade4398c2f056e3c12121c24306de058463f489f8486404a3aac4390eaa085443985870e6e04ac666489386ba011c33581bb0a22))) (q (q (ReplayFast.packedGroup 6 0x7844c88aff131907fe687836b16ea082a0acc035006e06ec0ac41f388d63b245998db682fb0db431b415f829e02744ca8039006a00ec3c289ad02be003c4d2864717b2235446b8b1d1032414c4c080eb06de26446808d051319057e4c2815f001e26920afc785135a00e435e8bd915ce00544978d531311053e4d480390076146204ec5c91332000c2e989ac8137414c4c040998b52292204bc2f1042a404c1b38bcf19061c04194408387d60e9c697898b02ad01ee137826702ae053c25b807480f3023c439407794ce003c534402380ae008c760804c80b7015c01180351555015e02b817c80b31e1471c40578136277404189b506de026c4ee8083136a03ac04b809b13ba271403189cd00b2015c4e04059813627740418d011369015e215807700f2016403d805700b6025c5b7864b010602742d4841516b1025e04189b50136277404b89b902be25144e440978136277400781f3010626d404c89c51eaa025c1a989b10af605f204cc083136a026c4ee867703fe24ec02982b6812f07cc0be8083136a026c4ee800f13b2025c04c8d01017227044d8842b0cba033c7698b73023d07ce04189b501360dbc4ee415382a601d204dc09b0e82244c48a88bb0f5623b20bec9c902bf17242e9893c82b32ed408e409b82b2278404d89d906aa26e41b089b102be272417e847515da26da0afc1590b9224f20acc60b06aa26e41b089b1010626d403d807900ee016c02b805908ea08545b781590caa39b44e0415980ee01e402c807b00ae016c04189b506c226c41aa89b908ea08545b7834f0c6e084410082fd0ee221ec573899713aa1cf448988bb0b9a14d44e685a70f12241c2cf409b86aa26e41b089b1010626d403d807900ee016c02b80590136057c0ac89c882bf174c49e820301360d544dc83611362020c4da807b00f201dc02d805700b2056623a8215150e2dba04dc3611362244c45d8535013624f42d485c902f9026e48883611362020c4da809b0ba6191432789c90a1e274204dcd5b10f2370c35b8083136a025c04e86bb0d7a27544e882150bfa190c5eb843f0cf211e44e0408181020382041c09b13ba0d7c03b807900b201ec02b805b01062dbc04d89dd0cae2c4404d89dd02b226e403b807900b201ec02b805b01062dbc32b823500ee01e402c807b00ae016c0418b6f012e026c4ee865705e239440f08099064e0cb41b480c113622eac3a2415980ee01e402c807b00ae016c0418b6f0136277432b8221060605644888b7f02bd05f66e289c482b3026c13f89dc813701dc03c805900f6015c02d808316de003c4ec809b138205644e28063139a16a414a85f71bb905660ac832b1279056604d89c100ee01e402c807b00ae016c0418b6f001e27641108159027226c41ae85f71126169c42e817d0edd04e602a813882b326e40f989b106ae05620f9cde90405056604d807700f2016403d805700b6020c5b7800f13b2194c04b8099136217244e4857302b22bec43e80f31205026e19589e10f0a000c007832f0d6e20bc373809b0ed607cc0398afd0d420e54792409b8656278419786b70dce0f443c2809b0afa109c7ec876b0ea626f44dc83af069e0b946f8432f865627843c2893d00ee01e402c807b00ae016c0418b6f001e276432982211b8623d447d8813117636a44d8832f138a15f45dd834102bd0cbe04c809d0b5217a2195c07700f2016403d805700b6020c5b7800f13b21af43298dc311e22d0447a88d1102608845ec8201065626e41a8815e865700546ab89bd07a21d743bc41599da60cbc70b408380f601e403b805b00ae01640418b3502b20cac4ee415982b211dc4dc415985e20562161c4310aa505661bc89dd05860784331835f02b10b0e16189b906f2277423bc35903da198c0ac437980b201ec02d807900ae01dc0418b350657003c19542c3858627740418379123a27621bcc05900f6016c03c805700ee1a9c59a432b8d4e2762161c35f0586030404b80990f1e244c48a8ba90f56047c4d88c7502fb0ebc0be42c386be1d0448a87ab1e1205f211ac3af174a05f20acc73f16623942041c5fd01060d441614083846a277419589d90cbe026c04c8379002a26f4041840102fa0f5c1d784771279020e0ac85fd0136025c42c885b1026356c04144778ed60fe63c283a98b9a00321bcc1590656276432f85fd044226e40af881116fe204c5d9885b11ea24a40be8dc3137a0ebc35b8e370ede18ec34e896d113108d619589d90cbe05642fe809b012e0d7c54689111ab62dfc041cdc3010608d2195c00f13ba198c1af81590136025c39f891116fe08d4100856c82b317f40ac82c398f626e2101c5c9139105661a8820313ba19d44e0866f13b21914110809b013205644dc815f1022205c5bf881317662c7442d88f51da610ac4e28929137a0b0c21341598406277433a89c10cde2764322809b012e05641008235102e2dfc4098b1d10b623d4769842b138a026c04c8fd905871e142008dc30eee00320acc20313ba19d44e0866f13b219142fe8097013a056440b8813163a23d423c843f0c861adc6e14159840627743228e510c8a19d44e081e10136025c04c809d05e2323c6ab836b16160ebc1e881ab02b210fc23c887d0f560fe2101c6450442026c04b827f12222dfc43c815f046a394410081e105e20cac4ec82c30406) (ReplayFast.packedGroup 6 0x3435e86b3095e1dbc31d8111075e18cc419887711a21ecc57f8d0508f62f640e1844100920bee33a8ee1046502f605e823d9b4602e205ec0eb14ae174c3c2800c817302e4525823d1cb227c43818a3d094219dc53182fb017a286c3ea8a570ba600345338ca9117e1eac45b88d117961adc373876b07a23eda250c23d1dad0bee76e823d8172292c075823e817b02e452580eb047e02e47ec8a4a817302f44f8873b00ee021451e823d0f0a003417d8a6301722cea17dc6b30a2219744af90e50d7a295c2bd86b10c7621dc4c98d04847b02f44f88085147a1cec03b84a91e5e298c8728a56817b128450d8015013e1cec03b837512be0bec05e8785001a19f411e8a3c8cfb06ec215851119522f1445980cd16821ac433e42fb8942286c00a809f0e7601dc1ba8a630fee295c6808a3d05f6003435e87d319510bee2508a1b002a1cec03b87850d4e0bec53247f794c61cec03b84a1143615748728b3b147a1e1469b47eb973215dc59d44a1819e1cec2508a3d1a0e2d3c45a8ca900ed1286250823f1c711e0663882fb95e6331c3be82fb0f01147e28f80b4831b06341e683288fcf469410147bf83760d7444e9009023d104e4c7841285f71efc379804280ab0bec02a47e581c2043474347cd90fe026a3e1c8ab1e491efe85283f08c7339ec2be800f17d600de01b86388f7b07d487e47bb85e21aaa3dbc37320911e8e043855486030c0452e47a18aea411a3cfc5cd19aa29a219dc0e1067602fa021c3ed00851e768e5874519be199c506479b88021e66141856a8f2f06cc313455b8afe156a31acc7b1b8e1e0c1a683670c6a087a3caca1b1d4228b23c9c97312c61b1c4b34397835206041cb8cba87431e543c984c10c060e842ce47958f2600740ad808d05f20f94418479382b643ec05a83e51dfd1e2653f81b114e51d5e07081f703f20da48c28e868ea3297c8b185c9000629a23a6c1b90366456404d44b7896e1a723a4c323064209423a1c3bd1e591cd62f68a4c8dcb08cc04d467595fe0a2433a405783fe026a01ac03500ae1b92320c0570c8110de01a8057086d0c6602b8035063104f601a80570279120e02b80350905031602b803501891c5601a80570f31017602b803500b91bc601a80570e2908ee02b803504751b6602b893084eb00d413a40c3806a015c06144af80ae12ba34ac03500ae1a5234cc03500ae1a62354c057006a1b6233ec057006a1d3233dc03500ae3c522b2c057006a159233ac057100919be01a80571b91126601a84988cbf015c627431b80ae0c6a329c0570cf918ee02b8035109918de02b8e028c5b00d402b8c2a8c4f00d402b8bda81e300d407844bb80ae00d425d460b806a015c4b2439f806a0e7a0a1c03500ae050a2fbc0351c7915b601a805710d102ce01a8057016515ae02b87a28aa300d47064535806a310a036c03500ae01b2266c03500ae1332159c057006a0aca28cc0351271143e02b89e289e7015c5df44e580ae3bc223bc0351bc5105601a8e1287d7015c711439580ae00d433d437980ae00d47054357806a015c723434180ae00d4724432f806a1f32195c03500ae3a6215bc0350f39002e01a800a84ff00d43cd4263806a1e4a11ac0350f2d08ce01a8ab6842300d402b8a9c840700d402b8d4a83ff015c01a87c283e700d402b87a0834b00d402b87bc80ff00d402b807e82bf015c3cf414f80ae1efa030c05700c1044602b87ba813b015c55e409b80ae317a02ac34902220d1201dc7510ea615dc3434039917a1d2201bc1df0afe039c1314035806a26b404d899d006e053c4d4803b12fa00e41a7835f06aa26044c2821505e2122c5b090371ff207d4009918503e615aa01cc039132a00d44d68003133214ac0a789a91d021e5201cc14f135201546f48036806b053c4d4809d13020d7c0d2814f135202744c0835f006e053c4d48039006a09fc331891116fe3904119898502b30784245409d829e26a401b8159013a2654601805482b3053c4d48037013626740af8bcf130a0d540ac897d06da3fb417182f901c2262423084110762265474985db0b7626620acc14f13520d540ac415f829e26a402a810702bd00ee0a7803b135106960ac897c806f053c4d4803700ab25f401dc36102b100de01b899101362674488890910f220545c38e5b131a053c01d89a8806f26440a789a90136267401b89a51d92263472d865b158d00de0a789a9006e3c0c4c64037806e26040a789a90e82026c4ce8673029e26a41aa8985042a2f3c3138fb522e500de0a789a90cc626440a789a9158e053c4d4835f029e26a439f891116fe00dc7208984806f244c5d4809b133a088401b8475020e0bf41b48e5b043615bc80581a500aa118406c8132806f00d401b81fe83e7053c4d4809b133a19143398679134a07cc4c6403b806a00ec3308e7283ff22744be414f829e057e04e8994829f368400789a501362674551898d0cba00d401b897d1b6e21f43f5889d02a2260204dc14f02be02744ca809b0c9619344c688891301026e2f68039006a475446b881903fe026c8ea88d5163a053c0af809d132a0dbc3ab898d013a26540a7815f006a00ec10141ffa3aa235458e809d132a053c0af8035007626140ff888906ea2634101cb751ce626420ffc14f130a47544678bad02be02744ca861706d62eec0ff8b750aee)) (q (ReplayFast.packedGroup 6 0xcbe34c861a85ab1f2400842c38d5e1ab404d40df8586037a154c3c5012d0a761b48b9122163dca140c01514d20d7c1aa8a072026286a13ec52f111d054e8b4834c80f709b4133807b002612cc26581528457192453141c588ae140a0d1c4550a19066e5bd87a28327097c51e821314c505be12f873c81570b941d8822b06fa02ac0b783d307aa005453483550d02242c5d9831318d2244c45d895f03260fd416881a314ae0714288832f147a39b40cd41c592be17a422181770c1a057c44788a70a7616da0c9c3b104560df4055846914d619f41e88681122a1eac00a8a6906aa100c2f185e50f061adc7a5416f86fa02ac2348a6b0d02242c1e983d1002a29a45d98c6906aa0ec448a87ab12222b9c11587070e52063c2ee816f08060b4c0f3802d14c6281c00a8a6912be1e0c2488f990d6e004c30e8201041223ac404819b095d05be05583f50d020df42348a6b07a224446ad822b02de28f41be81bb13e239b40d18a5682df1444698871081570054534868112162ecc634835505ca0ec418989150f5620fc11583fd07f60714166876102de0ec4172895f050209f41c48193015605243f684ae8503257c40d84ae838b0ec400a8a6906aa1a0448a87ab07fa0b944858bb3062605bc115828118d220fc1c583b7038a02ac353871884570ec4172837d002a29a41aa869514d605fc234822b1aa62e5c0cc83fd07f6065c11d87d10d02242c5d9883f06260e541db81b903763a3a0ccc3b105ca216442b8833107e0c4c1c583b705520664055816b082d08ae1d882e506aa24b4495893310662e7c41f87ab18d20c4c39f838b076e0ff414083fb045605bc14e819301560b5234ac5e714cd1a0600a8bb714d119f638385dd802a097c53441a38aba28b41d8801514d20d5459d8bb7089a174448589150bba2ecc41f87ab14ce19f41e883d306561e0c35b81a30806178c2f2825f1e95068e51683d3002a29a41aa82e507622edc4858bb3062603042ee8a67122622ec5a7844d05a60b441fa8a070d02059c3ec81770336292c2f4836d0a2228f4027857f03451a06533895f065e027426c85e88cfb0054534835505ca0ec41898c690e860a041fd8d79059a01fc411867d01560edc1c4876104f919f60d287f303fe1f44172801514d2257c06a814906ae07141c445dd8bce00545348355145a0b941d8890b17660c4c48a87ab12122d0441f8a6b02fe11a42ee83fb07fa0edc0b7853501563a522f3c5e71f6119d60dd89f08ccb0b341f04663802a1d04534465d8a8a292a323ca730006298a2dccb3b1f5e16e21a1c3431905037e2a98555086a037c03a43e180fe0f8231dc5ed17ba0ab43f3462d8d62050a2f3caed0085160658685508af71c2c38a819587f6065420144ad93e639b451f41e583ca1e1460044a980fe20aa0fec6010bfe03640fe44a1895a37920f5c49903d61e0a24cc6f70df23fd40099015090a18c2231c46304b7096c021446386d60bc40a88b8112f6355a0f5c04308c607aa0a8cda102a1124e332890c891f285406789ea888300342e68014882f05241adc7ef04210d6651089e7142a285c07bc5a901ed0bee0ab83a6852708046028bdc84cb0bc487e8c8f03160454127ce77190d09362b6809a848744cc043423d82ba0fbc5be8012839f073c10f40c98192034437241e594b2070e2e985c9001a000c00a41bd808e125c07d87be833727c4516835b18d905fe6d28d8b146d04ee22e8d128153170c54085bb04ca02a202cc35900b104e635b8be0826b0db48c2834881f71f7410140779a2a1cfa02cc66303da2d8a01fc24d0526093a00ac00f14ce129400a80378f0a092a00bc2f306520c9c09188b900f2442c0bf86290036036200ac00d00b2281c39d8017149600dc01f8d8b00ee00542478a1b03da03ec09c82f91316003c2c0841706e21a1c09a8493027503ee6c5918f007d00de39d803700ed01a63618210806f016424780171496281c01b8069002a286c0f680fb027327c409c8a3d1676350c7358605094904e616985e7109503ee00b8a4b00b2160407d8b3a806f0164503835d06a227c450d85811b7600dc09c4069801a11a404f8059140e0b4c247895f0336298c35e80691aa624bc4998d5b0f561c44359849883370034234809f00b2281c169819b1de6286a0cdc0171496016450381bd06d627c449d8fd5147a224c42e40b983fe12ba00bcb3b001a02e400b8015013e1cec03b89f100b2281c1eb8fd510aa2d0405e8a3d0e8e45d453140bd8856250205cc00d0e7601dc02c848f167614dc503895f143602e451e8da113e21dfc05e8aa314c502f616986bd0d2a1f8c42b88cf11e61acc66e8ddb1faa3284388819b077a0cba05cc059140e07946d089f080b302e451e8059001a0dbc6808be280b302e451e80590cee090a05cc0b90b4e320423580590cee02f48828053128a02567918094817b2f8c006405994c6070c51e80590e7601dc00680bd149628f404289f1017208844af823d0fd6286a11ec6bd0b66191c31686b30bc218ea0e1c73b00ee02f452580b90b6616d42508a630c8e17b42d3822112be144411e8785001a174c35e8a57220a1acc25789f10ede18ec1d78633106621dc4688aff1a0a2f640e1844105f5128639d807714c6191c2f680bd149602e42d3822112be1a0451e842b0a2216d42d9823d0f0a) (ReplayFast.packedGroup 6 0x40146ed83d104ea34c477d40498092286c17881771496005453480ef13e233d448a87ab12262ea44888ae703760d840248a1b14d6257c08083af16aa100c1fe84c905420f441408a630c9217b47d88a671bb60b445038367068e0d1407982010232188406684e4820305dc00a8a6901de27c467a89150f56244c45d890b169e06ec1b08049143629ac4af810109a21ea43b78a670b4e1a9c65485e914ca28f4282870f0806100413a83d1145a15ac3ca8b95010609b46978175059e004c03d81c5005d08be397860f0021068e179836907ce072c571849d068d03be535801514d203bc324845481df29ac0248a1b020208dc077410189921ac45338b550f5103be5358177149603bc00a8a690e7a242c48a87ab0202068c28685290e6620fc0248a1b12be08bc1fe87250e9a0e3451683e705f908be1e882fc834704040bb801514d2292c39e89150f562444573890b169e03bc0248a1b14d6223c1718105802a29a46cf895f05020da4531810514ae11d417e820107a2010c0d883fd07f61c9427481b303720a8c02b41058502298c00a8a691b3e257c58d810503460f441a282011a6206c20d1c3fb0e4a05cc04d81ff1f060a8c0d841058366067c1fe410182ee00545348a4b0e7a24543d58913117624244888ae712162d3c07781130092286c535895f069e0a0453185ed020a068c6cf85410a86223c215842515ca02b451e83c51cda28b452b83310202175458d82630fa2221c10880d307a606e42f483ff0e1e3dea0d1c50d08ea041c1008a970add0416535801514d20a0453185ed0092286c1a7817714961cf4485883f175a24244af85a70b6a2fd465c8a2d14ce12bc3f681010a721054473861482031624198810481df005453481771496012450d8a6b075e04041af8a0705e20a048ad90c914c607840fa80c10bda32945d880d9121628f40d18b4f01dd04061d78c5d0201041621280f0820305dc00a8a690e82012450d83af14d6041408086b10f52299a082c90b169e0ebc52583b502ea28b42a4802f05e610ac7a98a3d0af204142b38457002504060bb8a4b002a29a43a089091216012450d83af022629ac4af822f08561094145856b0222026c58b81010a7a0cc407882378bda1152080ca3d14960054534874112222b9c4858b4f12be150c65a802f082a07040d181df01b204048648e57140e298c7298116845f2d3c2a085490a52034c3eb828b02bd012e7268f7b00960fdc11b41d3810e180c63d41778092286c3f4801514d229ac0248a1b1b0a097c0bb835f06c2281c4f882c915d605ba0bbc01514d229ac0248a1b1b0a097c5338a8d1216244c48a8bad175222ec3d582f118f60654516822f06ce0b244f881bb03a60c9c87e83af02ee2e0c1fe41d3802a29a412f81e103a607e430a902b1502107c4c586e88593122c07381e103f218545408cae845f0bc400a8a6912be281c11789f10916039c1b4917a845f06ec8028ddb075e09d46b1419585020bc46c283c513b62b8c1e181231ee630ec041870482ef03040738cb713e10126535804908a905163b783af1d25012653580491bee02ac7d38a2c81bb1dbc5d782671501012653280ab145a29ac0248a3d092202ac51683e702ee00545348355152624543d5891115ce193c532895f032a1e0c35b82cf03220374171873105ce0ba43fc861d0c360804279863114ad037600a8a69015628b47e284c9078e242c5d9835512be0c4406e8a4b1502051206ec28912162ecc4848e25013617b40f380dc832b1e0c0558195145905de53280ab145a0ebc0bb8783032b0b3c17c808282ef02ac1f38a2c81bb10543fe4049802a29a40558a2d06aa29ac3a089111226356c45d8049075e1ea462e83e714ce14442f483f71a622bda024c01514d20d543a089150f56244c45d891110f22dfc32a8a6514d603740ca84d90a16135c2218c5508f611cc0d9844709e2177c45887b503e601247c182c9045d037600a8a6906aa1d0448a87ab122622ec4888ae70caa257c3a181b907a2100c1508acf14ce144406e85e9033e05dc765873105ce0ba41974195802a29a453280ab145a29ac4af8195018612466308a66832b005453483550e8224543d589111ab619540558a2d14d6257c52584270f0e299c28884910e4a0b448aa81950d821afc1f044918a221d0448a87ab122622ec4888ae71ab6018404e88a90af616dc75f856488d30ba411a445f8bae084222ac28114c50c6653285f514d6175c532839b0d8e35f4715869316b6427c155840b0956220428740c3885617b43248ec90a222ec4485891103da07bc0f38879063211ec06183eb10a1105e30286030d3613f433588b887eb180c34e438980f61a7219bc19f03fd0b763278a66845700541158a6882df00540b78a68845f07b41174281802a29a41408215140e0d7c1408215140e08041c48a2d002a29a46b68a67015619a41698a1b05e2198c488891507ea2dfc3d58783045e0f4419b81e1190a3782140c2811ada299a140c01514d20e2451680ab14360bc422a834f06be0d841408fd705ba281c4f886f7082e44cc09a4455871228b433183f50f06010c25289df09fa059220bc5ff207a117c32143f5922a1eac4888d5b002a29a40558a1b12be1adc37b86f90086004c80984b1140e27c477d900504ea376a1c4cad30dc6299c1f3802d0949))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc0dc8d33013a03cc8c2871519da180c20e4049802a29a401c828114c6007c5258011194a24543d5891115ce242c5a782f106ce0ca41d78649000a1cac39481050cea0ff201cc0050e560054534801f149605fc5358bf50b4e00441e282f306520d3c3a0890b169e150448a87ab122622ec5b38da50606257c1b38369140e27c40dd80cd0bd21dd4267822d0f320ff2008c01514d2007c52580050e560304008817f078a2fd42d38b670a860d7c5a78a071216025a008c2f100221ce2017c2f106920194743401181820054534801113e20d840dd8cf512262ea408c80f3122a1eac178802f0b4e00e41b38acd068d00e6060801514d200444f883610376007c67a891317520464079910b050200bc2d38a070a0e0c843b68ae30f0e28b40778a668023005453480050502298c00f8a4b0bce299c543891115ce356c060872b0c9e0044017872912be10ac51e8e6d14ae2c6c01ac5b50b6617842ea86270e221acc1f58714805f0054534801f149600143958543169e242c14085e70e7a0b74531401f800a00e400f81950069007e01c802f150200140bf839b003e099c2444039805e2a042e18b550b8a001400a804914d605fc1cd8039193e0f04133878d0352006c45286df0d42130c20b8b3a8093361453384a50092065451640498d1a3614533802f0b862d54540804914ae04944f880ef203a281a092c01514d200bc2d38d8502de244c45d85d512222dfc6ad825f14ce1dc454082790b862d544af87b7140e0d7c092841f0aae15fc51e84290212174424186131c961aa2092cd85002a29a4002825f0e520492024c01514d2361412f80050e5205bc48988bb009227c46dc841f024b05642d140499b0a299c01785c316aa2a042d38ca901de28f4503857103f219fc196402f800a0054534802f14ae41344f8836103761d044858915175a1eac02485590aaa107c2b88a3d1d46014c5fa876f0cc205fc0c783af08fe36140b2840314ce298c34182c70e160b4c30f8a06809301243b7871d063e262a024c00517ea063a017c005005e2fd401ac2f10826063a017c01514d200142ac841f17ea0a140bf818f086a13746c28a3d02ca299c0b7825f1af6298a00bc09d0f49001600a8a69002e286c1aa8125145a0124340890b12122ecc5a085d9005e298c2eb8c97042220742f681d70d1a00140d886b7133e00d417381e70f9e3c7412e403580920054534801714361a04484800512be242c5a085d9005e298c64b85ed06aa305c1048a57024a28b417c843f03ae19242eb821112222b9c5a78bad04da1ff41748263006a10142038a3d021a1854589830b0cb909b64af840d04c6262c053420989e60ba413e4005802a29a40178a630c92012400b8a1b0d0224245a085d9192e175c108890b06aa174c104800500123bd40b687fa841301243b88b3b002a29a40178a63002e286c34089091682176464b85d704062ca410889150f562444573890b17662eb41aa895f046e09b43a1877906f20822136c201002e286c340890916820054024802f14c6325c2eb85d9024a28b41e882f90fce0d341a282211f0d08de32485ed06aa3c7439281ef05d21ddc2d18263080e2f820ebc01514d200bc53186490092005c50d868112122d042ec8c970bae084440e891115ce242c46c81250ee2299435789971dfa0c62017c0490ee22cec01783d1024a069c51641cb877a31dc77080fc834f0be46a18ad10c0217fc315810d20160d32017c01514d2012400b8a1b0d0224245a085d9122a1eac48988bb1752244443c8125145a0d544af87430ba61de452b819313e206ec6c48401077608ec04d81a7005e40846a141a7802a01ac5254193820e0be4613856f08c2408c6ef834d18ce04c419d8157155d01ae0898cdd01e6126a017c01514d22cfc2b78a3d087e142c2f484d50cc211ca00bc01514d2005c4f88361165e2d0401783d1002e04945168b91034e01ac1e88125145a2e441818795078a005c1798193069a0d9c0eb82b9043e072c885883d1a85069e01783d1024a28b45c883030f2a0f1400b82f303260d9c0d381cb82463dca0d3d10b1876023c0878d43034e15bc41e81b6834f442c6918c3a83270ca41a3910b034e30ea017c0490bb2005c4f881250ef22e5c0dd801514d20d841818741122624545d488bb0f5610041fe82a304760a0c4128849110e0efc02f817502f217a43868ccb0a25005e0178369024a28b417983c50d56005a017c369024a28b417983c506521aac0608a4b17ea169c04b890b169e1524017842b1cda28f204bc015012e29a2092c049002a29a4092834f06be0d8450389f103960054534873d002a29a46528f030325025e39e8ca50c8a025c53141cb802a29a40558a1b0ee224445738b3b020e11d4736856f179e080451e843f14c619845ee41c585e22d540e5888c82ef0f5c29a83f70fde027413d8ea4824b005453480490e8224245a08d53122a1eac48988bb0bb20f5c4af8125037632fc20083b3076a08ec221809a824b01243b8801514d21d044848b4116760f5c6a980ab143627c4178810708ea05dc1b4812514c6086c4bc8b7901b104961b48771167611d408386b70c2e0c942908507024a29920bbc4750402041c00a8a69179e298c6028c16820306ec23885e881df005453483610cd21d1448a87ab1222356c00a8a6912be) (q (ReplayFast.packedGroup 6 0x3382006c037003e0104006808522ca02540178041213a216441980eb19c1021600f8da1167e00342b980ab005e20b47518b0e807700dc007802f008229bc528803b010a45ac0064085803e12645644037806e021404bc0eb003d02160428785005e02140018194810b00dc00f861704b900de0178041013e01f401b846b0c2e007c017817e806f00dc04240959bd2007a01bc01f01d615cc30b800f006e3ce4343801f01d6185c2b9802f0f0a36ec12587530ed2171421780e1012e155c20f8095001e00bc0209181013d0256007802f0082027c04a86a703c5025676a8e06810b007c007802f0082294451c8577087643d43c2824b1a35007e042801f00c60014017873b0b9a0674024401f810a0264007802f008203b41b8801f006e19dc10a84390eaa025409580a1069614042328d59179a2cea00fc00f003d03b604c80850b0e10e40078037003f000c00f87851ade037e2e4906a8133026400280030112186401b4099810a1cec06f85a70132174c640804881bf02142c78d930b1e08fc6fe80850b1e1434020809f01be00bc71c838303860b944f780cf01cb0ec4776402b85ca00aa06fc02f048102861b786770ca1021600783010082021401780a101be00340728c9c8143028406fc785010a00ec0e187811ccd02860428fe1005e0ea400285bb0a5902160428dbb0f0a00da042c1c3001e00bc020809f143227bc502865914b900ee01780ec806f0824017c00f005e08ac01b8639005e08ac01b808517d6018c1fc8004806f028401d822b00c600141d4822b0076018c002802f05ee00dc3c281e51a1e364c14a8e66814300dc017880b05ed00ee0178377014100be01d823d01d600dc0078089000a037c01b800f20de00ec01b800f01120014115802f047a09743e287851986191413281e10a4a23dc0c2425d81d6097211ec037047a00340448c9c847b00ec01783750f0a1d4c7ec858680cb000c00f403b806e022400283f9005e08ac007878a805f08ac12f8005047a14dc007836b05e209b4017890500ca015401d83a884db0dac71c8d01047d097e01b8088847b08f42be83f9177508f601b8a4f001e41b201bc22b047a00dc12ec063088108f611e8e7b04563e6a11ec22b047a03ac7cd423d9fb21e1400682f113163274893871d1e8906b60d682ce845b06e43cb422b84563684116822b0e76019c04480050b9a118c024422d845603ac3a7422b8456003c033906a83fb1cdc0fe422b8456019c044422b8b920012104c0410a35075e00185c9003d05fe0eb878502fd075e001819d8f0a0656020833482ff003c3438df480770dac3c2803a82df06740de415983a209ca092c8231df903be05a8d110df5010617c804101de0e84092898b1d5608f2092c08901dd041617c898b09c20432020c04101df001474183a881bf16a483740d5821a15a2055c5cd0009025e1d1868f190d01de04f8a348093003453f40358bc6166200ac741004e1c1c0f781e703da256400a8909006a1ff42f685cd14e500d648a87ab12162ecc29285510a6214cc413827f0fae173451b83b101460c4c0dd81b901a900562e6800680232a0406f4005802a29a4002801114361a044858bb3003e02ac516872d0e56257c05980350f1a097c0248077084e292a03bc1e7098a10da024c01514d2007c3c680050e5a004450d868112162ecc1aa8d18806b005453480050e5a004450d868112162ecc0598035147a007c1cd8b4f015628b439580490992367c7e28a4b0ede2a04133809700ee007c2b88b3a80ef004450d80050e5a00545348355003e0e6c39480770c7e08aa04bc005003e0e6c0088a1b015628b413381e103da025a059c3551e390126383801514d200140088a1b06aa1a0448a87ab003e29ac01c875912be18da01cc7750e8500d6002801f14d61d640088a1b0d0224543d5891110f2242c5a7801514d202ac51683550e5a257c01a8a4b084e1e343838049083e10a40a28a8104f200e204bc299140d012600f8015000a257c534801114361a044858bad169e244443c8a6b0eb200d452580ab145a109c3c687070cc224543d5891311760d54394861503de00e426c850b18aa174c23989f11d6a295a01cc6370d6a1d0c47283db07b2175c03f40358cc21cac394843d1b3e10ac5d88ad9051244ac0f683eb0c6e1ec42888d3c803f004450d80ab145a007c7d38a66803f1a9c00a8a690cb61dc40088a1b0d0224543d5891115ce0d5405580050e52257c43288670502298c25783bd0e861fe42bd850f0c35004600f801114cd007e2f380388023007c4f8801514d200d4503835f0e8224543d58039002203bc6ed8a2d075e3dcc09189da803f00545348035140e00e41408a630cae0bc400f8a4b06be1d0448a87ab12222b9c4858b4f00220014395872906d20ca41d78104806b00e4008801514d2007c52580050e5a1ca44af82f1050243f41b38a6303c20ca432483c5194a168c2168a2d031e242c4888915084a22f4573878714ce1acc01a83d1070e0f541a3834501e6080476281cd01661c5201ac01514d200e41408a63003e292c0088ca5000a1ca487e81e105e20d9c19483c5031e22f43c38a670d6624543d589131176242440a891115ce356c32485a3083e2ec451e842d16aa0ebc3de895f00920d844f88e6d14ae174404b83ff0e1e00d42f44097835e) (ReplayFast.packedGroup 6 0x2b5c50b437f839217f466b86ed0dba1ce41bf85a70f42213a1bfc69f0ede335c1cc433f8392101c2fe82e30e71072603285cb0392101c36e8a2101da102454689111ab62874324894b0d621acc19f81b9013a06cc38a85e50e210cfe20386dd14421acc358833f05c603b42048a8d122a1eac4858b4f12960194200840307a20dfc1d78a130ad635c42d681750ede31045408a1683930cfc20386dd144203b42048a1d059a0b4c38581b103920fe43f3433f880e019420687631426172450c8105080e1b7451080ed08122a34032833f0b9228644858b4f15ae285c48988bb08d610342c985690aea213a209c6b300b50cfe032840d080e1b7451080ed08122a344888ae7143a19242e4841317c21adc032840d0ec60cfa209c065142a104c21f872b0812101c36e8a21143a03b44a58a19018e474c50b40c7951a244457386491fd216a466084250b9e113c20e886b018e12ba209c5cb00c9103620386dd144203b42048a8d122622ec4858f1300ca223c292852b142e2864209843f0ade10348e98a14883b1074227440d8a56286420681bb020e279a20ec86d10e2098c2fc81f281bb383c19780dc882701942958a190a4a285c20386dd144203b42048a8d122622ec4888ae7143a1924789894b17c20ab435f8413083a285206ec3e91f8a037220ec4070dba288450e80ed0c921024546891115ce2f8435b840e882710340d981b90171103e70780430f05103628885910bd1102609380ec880f179c70343f98b9e01921fbc3d51b1d0f062fa8f8320b50efe2fa86c9166d0cfe5698a12845b144477d8711059a0cfc22285cf04061ecc1dd822d0376135c69e43bb8bd2110c1d9c5ad0c4d0cfe2888711059a455477d847908e6135c66785e90b9e172c2d6805a842719c417883a906920d1419f85ff042618f21d4c60104360b621d1c4d30e210afe23a82bf05f9045e326811687430bec207403b933e00ea19fc339067d0e6e2c785c68033163c00c43898b1e18a200dc58f00350e1e2c784c68707163c26141638b1e058a002c59f000905760ae800486f71704002415582aa00120adc15b00090de62dd800486ef12d400243758b7e00121b1c4bf00090d0e2608004834712e400241178012045a001c00303450cfe19f8342826b0d8c60f40c9804a0322070c0e102690dc61b4852086df00a433d436b80e60f021acd0b102550cf68578048838b0da40e2413b8c0604ea19dc679113d0cd617c887284df0d9c27b404f86da013a03dc26f00f50cbe2e18ede825b04b40244319a2ba012217dcfdd02fd0bde4d180488597246c0ce404f820e0b2a01fc04f0cf200fa170c59d00090b462d08004824f0d54120836113ce36341a781071cda285416589530caa0b4410082e10d6e049c5738623087e0b72170c2d1142a0b8417b878314490bde6c6836113ce28541a781070596254c16882e1024e2b9c7ce82010caa265c16e8a1f13a634e2093c911024d0b866c68201069e0d844f381070596254c32a833d05ba10fc093891115ce2f9a16ec1070add0b461a78d8d06c2279c0838a1505160d2c168856f07a2038450a834f1b1a0d844f381070596254c32a843f08ba274c021915d179234e450f42d187a20d3c6c6836113ce041c16589530caa1adc2b7843f0a02049c6a4804312121ca45b5915c859712147f642c98b4a001201fc21502c21f1c01f8f9518fd0a6633982e117ae106439b8408852b15bc27c8c1308cd0a2e083836d06910a0e0ab80e515ee0542035c7370c0208742ff806a8503193c30e406b821a0d32000c00100d509f60008e8884f70004165427780021e22139c0010f3d09b6000849a84cb0004320425f8002160a10bc001042d09760008aa6847f000454d423d8002436a115c00121b90826000907483cb00044dd41e380020dea0e1c001141d0676000896e832b00043c6417f800229da0abc00114f505460008a44826f00042c5412b8002297a084c0010b1903be0008a5281db000451140eb800227e2072c00114e102f600086828157000434540a180021a1204fc001150502662fe81b6812f021c3d1847d0aad02567cb8782811319846a7408580021d42031c6050c06055c0774041816a0bea01dc3890d3d00de36b803383e623ba017c5410a86033433d402b9bd227ea00fc7410091003e0008136801b1acc4a14001805e010404f801f001e15dc21d807d001a14dc0008063005e0672007c00d0a6e00040318005003e00bc39d800f0b9a05fc024400f801a007c29b800100c600bc0ce825c8003007c0068537154605446d0800f005e010404f873b006e000450a89fd13ce0d6405e800500060122000c041013e00bc007800d003e36840a88aa3006e0e0c39d82e5000200ac4f289eb076233ec39785f10be61ac435980c9084500ae020809f05ca007c017800d1b4205441c180cf005600cc00285250b520392019c277011100ae00f802b000a02242fe827111f211840198c588057010404f802f001e003400f8da102a22a8c01b873b00561adc2e68ac9009100de51082e51e3100ae2d48525005e0e0c020809f05ca14dc1d8802b1dda23d4067848f02122792006c01f005e010404f80370076003450b8a4d05ca0ec46d08151070612048a9400d803e00340f5803b006e00bc020809f143a0ec404a89f303760d4c04b91511772))) (q (ReplayFast.packedGroup 6 0x22043ac85ef15de31e4004840b16b6189432687e6828301740c68085001601dc0d4853701b205041e881a681b32fd417991330e720dec1ba85ff00ea05741b580d90e0209b20a0c0df03520174024817f0d5e1ab4076814110b224b403741ad969e2ecc0a4406f81da1d640ce8779172e057c35b86cf00ae026c03786cc82bf1d642ec856d0ef1050635786ad033a2254419814101d6052606783531c4a33fc010809b0c2610542a241418c6617bc72d8151009e070c0f68e10801706a40bf805d00921d6406f86af0d5a17bc0ce824f0b9a17642eb827501da0a641eb8141106608f4126821104aa1ffc2f785290a4e002c030815f110a1fcc63c8149035a237a005c5270a5217bc1dc83170716079c421800b11ba221463c424d90660fac04e8269062e079c23b423d90661d642f786cf0ffe17ec294829a828303b40bf8759033a210446d814107160ae41dc824c828303b41be817f033a095412b821108ee0fac04e80d1077208f409f8141000a0b241328375080a2c1c0378eec853303b402485d70bb205fc2f7827d05310ae61c98693027e128c164429b833a0844132809d03ce0c5a14cc7591aa60f5c1d8892d12561ffc2fd883f0a520a6c1c542758092175c2ec85cd049e05fc3ac85ef033a0f5c13a80e504fa0c94496892b0ffe17ec41f88d90a520a6414dc25504ae099214cc38b18f20ed43e642758a6e0bc4121426b821e09b2134c0d1112a20cc2a38613062d093e127804904fa0b9407682eb06fa0bb439982e31aa624b444a88d1010a17642eb873904ea09ac61382fd0ade15e413481b684eb03ac13a828b8b6a269a13ac0e5033a026c1b7866f0466151465084050182070c3de860684d7041c0df424f85ca03b417185370487021439c9133036717fc0b2810d04d906b64238392835303bc02e80df035a0de43b781b30486093c024807707ae05fc0728325125620fc002818b00ee0ebc3ac813f2156342c1c6823d03520b8c79e424380920de43b7826b03160b841378553000a342c0df85750ade2084230824284df1ee48c4800484d70de43b7824f8ab215540fec2e109ba3a8c8978005050a12340c088d283670de43b7804917ea3f140d980eb03fa06fa125c1cf0ab1088e6a186010bfe036a10fc57f174107f61bc8575065e07562a981cf9d460b820dfc5d3025506ce0898379009209cc00284dd1bd906b602e818d8b9a0122063cbcb0c9604ac7628201051502c617c83c50d55015e0dc81b300ad01be076834f06a20a640e1405d8bce037a018c01d00ca07f4180801d8062179c04f81c905e20194037829b07da0afc80080950f8a037c3b286b705820af47fb834d1d420d3c079818f003a29d44b589f714de28cc50681bb18b606c4357890b1226245446c8ba90f560474112840108060f541c083b500ba1a4a00ec0df02d21a9c00e8a8d12ce282c5188911122a0b4c6ad87ab080609d4388409587da4004046809105e2019437a826b0e72180c08687e5069a0ae475086a1070601c426f81630ede0c8405f406f8bce00c40e4809f0aba0bc403280190f8a037c03786b70dfe13a428084fb09fe025405887391c1e159c0c280c715020a143b784e7075e107c219854f0c0e1ef48e5879d1222245457387ab07421a9c5e0907102d2283430e82230805031e0c280df0f8a027c178807307960a140b785a70a9a1e74196890b1222244c0f08bad16fe2b9c45d82c50c3605a430a846d0bd102c683780df0f8a027c39e890b122624545d68b4f11761eac60d818d08d605a405884d1018e29d44fb86ad0b5217a47f480cd002d031e29286a714da031c6a4418da0de2b5c0c240958a020b72037c01901be01943c1804300de041c6f485bd20de0614045890b169e2b5a037c78300861df400c82f100de0d9c0b78b550ece0f344b4818d0e72383c05e80530e920b7c1378559012a1044303418d8f06010c178818d022a1ef20c6c7390c0e106420d85670a061454084416f86ce0bc43b7915b065206340fa81f91502093a058c2fb06c202c20b4c9550d4e06ec4fb41678b4e1d9c572406f8f06010c2748ad3031e0f4406f87c5013e15741788065014201440b791cb1c1e115c837873d1a82149448a85030a121eac28a8725050a169c0b48cc116ce059c03790ff015a07ec0e0836e82df061400e879d122a1eac4898ba9239628cc50689f7008e05ba00ec6a713ea4014505401985e20194125801913163aac38e810d017e18d42b781a900860f9c3bd84fd02c601bc1f9401984960bc4032833f0de60b3c3bd86310962043c1a38367039e087c14e801d0c0a0754351838300e206fc00c81ac867f1e0c0218ad305e23aac39c8603021a15bc2b4845709fa04243e183f306e203643db412988ae15ba018c03100862bb412d8301006204a412d81fd00c9037e0bf86a702ad00c60e4812900620bc409080df00c907f62e48e6682cb18042ff82f106d246147f681fc82433bac3c18ee70242004a094c1c9025217f40b282f11bb216120e4c1c906fe285419f80ed0cf202ec120433f81da049c5b281c906fe285419f80ed00ca0ecc50f8db30ebe223c2958a19206202ea1d9c1c906fe2854032904f1b290dfe0e4837f1ada28821bfc37f1b810e662d583b286ff03b423581270392019436e8a210cce1d144858913169e22ec120802d06fe) (q (ReplayFast.packedGroup 6 0x3e41978053069e010c8e585c300e20bc43b78739035a061c3b480a503531ef42ac8433021a0bfc05f90f102c5068636f86a0814b0bc419180a503a2021c20d84e70e2e1c6c3a441878156170c1044133808603841e191ca81f3010c070836113f6174c4f740bd817a04dc2aa40e18156170c178834f0916039c3dd80f903ea15642199185017e061c099823901c1060e1af8a10825710d42ad40f989160bc4073834f22f902c618180308157010c178834f16aa1eec194832701d201d40fc91ca80870bc41a780ab01e6010c24587bb052e02c46a283488163010c07387bb09160a5c5408e1502560f345aa80b1022602ac07982f10606088418781f506ca156441d84330fb6029c05f80f90322058c0c1404385e20d3c075835d038624040218b5500ea03a41944043869e03ac1ae81c312022a041788043017a15540d48065034204da021c0eb06ba070c4808a81015603cc178834f0086153c5ae819a808703ac1ae81c312022a041a780ab01e60bc463d8dc70692083c043841908360b8427385cd0092010c2b78515047d06a61ae81c3035204ac0c681ac815702ac0f281c306ba03ac24580e70f7615fc14b8b55150218ba0f2c34f0156240454082f1017a03a403a81ab865e021205ec3290ab210d45aa40ab85e2054410580651b0a097c0ab80ab038624045408739017a039c6e881650ab204ac072841f0a56448205ec20b0156070c6c2806505e20d3c02981ab00ba068405e88cd010e262c00441ab85e202ac0e187390bd6361412f806502a204ac29581ab04023eac0f241ab869e0154178890115020d241a281ab1dd204dc3d14055841e0152055cd8502ae097c032815105e20d3c110835d015603ac24580e70f760a5c0fd81a1075204ac072852b088e17b46b48563044e22842888d5084170bc41a781a90256063439c81ad0386218c283835d020e03aa0d6c379069e3744029876f078a2d5412582f104620b840528377010d029610781ad01490746178854f0866066c17f820f035b0d2412381ab056a0fc20d0c2f1069e2c7c1948297078a2d541e68a811c2a15542ac80eb08660d740e187bd05fe04340d08163017d06a602485db030715741bc81cf047d05fe0ca8fd882f717b435f8b3682bb173c10841598f8a027c032818502b229d453789f720e201943a289090b92297453a86af0376244457383bf0d5a1d7c48a87ab122622ec5d4896b006207b40f3815d0b5a04042e7863a82bb04440a7855110561ff418380a282b341f404f8745122221e4288847308f6244c5d4811b1176356c3e2822d088a1ae43608955108a168c2e784430b5a0a2402d415580ea2a041228554829b17341bc877104110526091899f02b9048e1a183f480d31b1403440fb8bfa1bbc07d41218af235d208ac1a305c103ee1b1869c81e3055416840df9f8a0e9a037c2f501e1017612d8120807b1da43b583751f89002e2648e2b04a63f141d2400980121ccc0058077035205fc02e80490eb2037c35786ad0bde067407d803d05ce0ba4037892d125624cc44a88d111b21eac08a8309060a034406780c90e460fec1fe814f013603ac2b6882315f2174c349812b094e102c0c9805701ca3e0c31241158a8616d41b7854480df0c0c3ac819d064a35f42ec8b9702be01cc07286cf00ae173404d87ef07d601bc06883bd029a05ec42b403d82fe1ab4357805d0352002c00480fb0a6e1ccc1718077009203b45fa85a7024600f47b990ff01820da473b81150a8645344488b41064a174c072826d025501ce3ac8d7d0d9e050201ec34f0b4e01dc07683c50a6e0b8c0bf8049033a02340a4818302b20d9c1b481fb01d6031c03981bb06720e6c0ae87390bfe1064072856f064a1254095892d0ad605d401e415983060e240fb837500e9048e005807717ea05fc35686af00ba06a400480fb024601220a4c8b9057605620a0c5d9172e0842091c2e3078a169c29b8ae511222d04192824301c90236046815900f103ee171807700920f4407d814101da2fd41e283691d422e440c183270652048c0ac81d1038a023405b801b06e90506399819d05d20f6c1ec85d700ae07fc0d2821101361fcc1f5843d01a20ef444a87c10b9a053207dc3db07b20f4429b873305c601dc0ce80eb018e03b417480fb07d6117a07dc3db07b203ec2e685d706b6053207dc0cf06a606ec1ed83d918921b842eb889b00b60ef43e540c7878a3a845c8910b06520cb41b381228013002c03b81a90a6e05fc02e80490eb21abc35685ef033a0504072827d001214a4291812b018e0f441ec83db05f2052407580fb01da0f14750816f02460a7410540fb837606b41a980cf0fc604642eb80fb01f905260838f9d05fa377c1a681c301da0d3c100864d03da0bbc76240c783520024293852902fe17bc02e804900160504072827d0b9a1d64357819d064a24b449588951066234446c80c7038619347618ec517c208d440f88831dfa2bbc2778c78818f002c03b82f903520024291812b00ba01240a0827d01ca052473680c702a105260d48141001601dc0bf86af0d5a0674075814901da0f140b7400980ba01240a080e5001605fc3ac86af0bde1ffc4968325009205fc072827d0bae17642e985ef0eb2223c46787ff11b617341ec82110406207458b823d04b2071c0048625132e192c227423d8422) (ReplayFast.packedGroup 6 0x2a2023c071004229842e48046806315c400d837900a600c2038c5cd00e10256133832f1c6e1a843018e0f070501c6010801b06f2014c0388571006300c42aa40718042011e1bc801b0ede0f1c7e284350b71008600d802100e20254512804906320ccc51b800f003e242c5d98c69008e00563b180148103020439c40718042006c0388095144a0124015800f148e311c330870712222b9c2e580bf14f2350c8c781050bd629cc2e7856f087e186c1568036817f0254010802b00e2006c51285cb063202a63578049188e24543d581bb06fa173c0488a7323be02641f086cb014b0aac13b409992e610043a1809b047607fc14f82768123350c300809080d70be4410806b075a077441840958b9a01c2048cd43034e17fc1f183e5021a0532035c2f9104202441f182bb00d606dc1e48ed10add01c6010801b008f0de40ea800505c215d44108ea30ab1008600d81350042011c0388a2500920c641998a37176e0ec43b1890b002a22ba038c5cd008f008400d8379008e0254512804906320ccc51b83b1039e3a4a023c379004204d400d87690ede0ebc6148071079e234c1488297008e15642a980c105c204dc1a1812f0262036c302869f0e26094403e8d2700ee284c09387ac812b06fc01083790496006c093837900a2153c1bc8241221a0b940a24021813204d4010876f1f8a023405e85cd0119023e30184b6811b068c16880878292056c36f4021801204ac0438a790036289409387411216291c33085ef14c224445738bb3026a1dbc1d780210182092a010c02119d228440038a73088e2c6c2ea863a810f1734125801b039e00c4093874112222b9c4848553207604c411190d507a20d2c1008421210a1ddc3308ec4807f0db401f4071831606042ac8ea305a1014e10f8fc6808f3a8c79886a280632084002401b8062025400d8b550b86011c07380e100a6361412f874512162eb424581e118f615642f58d2a80a7006c5aa85c3008e4134029812b02ed014e00d8b550b86011c826812b008e006c5aa85c301ce0f140bf81870151011e1818047003a006c1788b550b86014c21a8071131603e2038c08d008d015613d833b013d014e00d80471b0a2d542e181370336263c058404780a6006c5aa8047065e04aa029c01b16aa011c19784350b860f141d7809500621564060832105c2068c1bb8087038244cc3a089111226014c5738ba907a2046c8af89fb146e298453c864707a611340dd8649023203cc07a834b09e608048da4053921224545a087ab07fa25548488162808f006c06a80e9011e00c404a874112262ea448a87ab12222b9c43c817f00a60f141d781a107a217344fd8a37148e29e41fb809500362d542e18661078a28dc2ae82f11fb21ce40238a73077e06f44ac8367014a01c2023d01300aa25642ac8047037a107c275408f85e20f341e28eab13161c7439c810d011e02fa0d0c9150f560ff42e68162832f1abc04d40e980360f145aa817f01aa05dc0c78031012a1d0448a87ab12222b9c48588d90aba13241d780e9032e068451b8a4714f2191c33083d507a60efc0d288ad0bbd06861ed83d907ae45c489182190cc2175c03f882322da45944cb823d038e2be20cbc3c516aa05dc05485c300aa061e0fe855882ef170c08a40e9921624244898915107e2d045d487ab02360fec1fe80e902c706ec4fd40e9832e06ec0dc817713d1035600d8b55078a04dc09580a8817b172453040a98b86045402840a194fa0f5c5194097a39a29f202ac31f0e95014604b855480371eec06a801b0ede2a042e182f1203a2b4402880a91b0a02f439c80a100aa0a3c0b180e904ba152c24f40e98b2a13f407441638a3a136c074c6f30d41035604680a98f76006c074876f150202a42b885570862077c19681f701a903a60188095003603a4054832f00ea40743b78b3f05b6244c5d483790ae203042e689fb03762ff2054c76f013304ac1bc409785c209bc2a9401b8f76026400d876f01520bc405e898b026e025a04cc7bb00363f643b78195150202a42e28379030e06a4178832d0b0a262c147810d017e0684047c1630ade023c04c41a185e201e419a8417034106a654085c3026e155c7988ea321ce450c659418780361dbc05481d2823f180c36f869d0d3e12f413080128037006c046cd850161006e3dd876f1502170c1bc809500624074500874500363cc42e48d430351006e018876f012a2a0480e8a010e8a0bc42e28379023e155c196813703ee15740d48d4306d602340c3801a835324543d58913175225642e68a4713f628dc2e785cb0379061e178832d03ee350c1b58c9f011a17fc8b483e3029b40442b7411f818200c43b78095150240745008379026a17345238a79023e27ea09ac14d001d04ae2e48fce8037006c303411f8e8a244c5d481bb026a046408f895901e6456c0038b6103c229cc100907108de305a055cb49145502560048fd9012a2d543b381ab015503e638e855881c3039c09540ab8156021405ec2f100332b4400c40ab80920bc44c5871d0ab23a8c139409580120bc40558ad1010a006604a8018815701243b785cd06f101564c5871d0659010e707820d07d22cfc8e0403186060d3c17880430156170c07091cb01f236140c380bd00aa021c4c58030830f03e4099c303003901c603882f1035103e607080ab0266)))) (q (q (ReplayFast.packedGroup 6 0x35e2e680aa8153015c1f585e8812f2e344ad4079803e003c0088079238e47142e680d701f6004c0c9826a80f3004401f801f0bfa003c8e2807901161e3c3758a0280f31b1436186b712ae244448989151ab62dfc45d87ab00f228e455f85d90d661ac438586f100ae17a43bb817907fd01e62fe86eb0152280c100835f00ce01e201fc097125a2e7c67a873d011627dc01f827a812f007c2fe800f012e354c6a18a32818702cc31b40978022294400f86b7060203844858b4f012e20d4050c12304e1025e2fe80a917a2116c10e821b0ade2f7c087810d0276004a035c64517ae09ea00fc0090142027c39e89091682003c050911b0022354c04b801f01ce28c200fc011001e028404b80ff2236244457387c50d4e29b41408201003e049c23a82fa803f01ac396872b001e028488d809f0022242c5d68c1b012e03fc2ae801f0d4e29b43e28d490d6224543d58bb3169e036c50f8e2501860c6c43687750bae176431386970802178c2a040db832a2dc2035c00f0142027c008890b175a306c04b80ff12122d0400f86a7220601ac09380dd143d025e88d89091682354c04f890b175a306c48a87ab12222b9c46c8bb30f8a29d404b8a3314de174c6be82ab0b9a11442ec8a5d07a2084411e8021103a071c51082371df9028606d8011014203a44968b9f151503a600880db014203a44858a8a81d3003c0c785d70bb21c9c108881d032a2ecc41f80e7224628c406a85cd143e02ae3b5876906ea2d52050c00f20de02ac0c7896b14ea028451986ad0d5e03844858909169e20fc5a08d5302be01cc348809b0db20fac1c5838f02d63102073c6bb1aa6430a070c08b19ea396c4fb40ab815624b45cf873d011633d413d803f0cb627da055c00f22260c042e980aa81bb196c3598b4f0e4e17642eb816d04220d5c23b843c81b7003c2e68195007902960cf83e1055e029206ac2e507623b3c63440bf949a285c5f4864906aa35848e340b78a4a16c418640b597ca28c2057c649238502a622d8516812b17f433c821502c20b62040c3d9059a1fe40b883a30ad501e650191a70b3501c61ca8d5280d700441e8802080c71064303402185e60082028c5250b5d00ce01986d480430bf4063401f8022346a00dcbb103090056173846880230054008805d0022006c00a81c9003e0d4c0758de90109007e0088157003600540e4801f00ee0ec40328063010a008442b88b51c6601ac6f4805080d715c42078971059d0146075819d02a2172c0dd8ca90732100a010c01500c6006c03281c90022007c03b80510d1a03945d983b105ca0c440f381570d6620fc2f682e50ec60674146888f0d620082031c0110011017636e800880a3004400a804783d60212021c2e50ec620fc4478597076d008617285510286207c0f881108023008400d8127003e00540e4806500a21a3436e809f0e7e242c5d68bb3107e306c008876305ca0ec402380b30be617b453780431dc227cc2e48de91b35004600d801500ca007c093802100a21b7404f873f12162eb460d89131176244457388791ab628bc51986b30082289c6cc85711a420042020c22d0d820102028c1c9031e1f143a0890b1766434c028804783920ec417280650a6e2ecc4478c69062614cc29881e70aa209fc3eb80470e820ec448a87ab1c660ff41e980538b96080a028c5e721850046032832f0ae2383c0288383002226ac2b4810b002501467078065065e0e0c2b886050e72076c2b386a5087e04e2020c5110d6205ec0204047837202ba010c0150042006c093801f03d617f437681c900ca1d044858bb3008e24a42e48a0515a2020416b40438be21d8c15b88230085011e6cc8064808718b41534021802a07ac00a85e7004241aa018ca33160229d2010c1d70029007e00a801f00620082020c0570bd216b40204021802a007c02880210011010604e815c8043005400f802100630cbc2b88e0f1f8a0fa401880dd09c20b3c2b38453008100c61978fc51c1e15c47e1806502aa0e1c02180b50862114c28f4021803e37a400a8fc3003e01440c28031002a3f0c00d8127003e0144010804680a30be4270898b21960ac4569402184be1cfc4858bad1836244c45d89111ab6019428885cf0b9600845694047802a0f9c00f82f90062006c0938fc314de011c270810513160d341008f9f2195011e01880151f8629bc4fb801b024e097c39f891311762ea44888ae7003e056420f83e71a862b4c03586b70ab22f842d381008063005400f802b85f20172010c6b70e2205a41dd401f802a3f0c03283010b920be41f38ad30e72399c03182ce802b0084015803100360ccc18c8a25146e0ec400f890b17660c4c060804918d2003c02385710aaa00541bc404780360ccc18c8a25146e0ec400f890b17660c4c0608049016631a448a87ab001e1c1c86b822114c2005471983b106f215542bf89fb037635e405183d30ba212a2018c5cd0042011c00d803101da00ac03b83791c5210c42b8855500a20cbc002813f016e1bf47af8cf6808f0214018c5cd004200c41bc85710aaa006c0028c27104100c62e6801b024e1d04485883f00560de4886875d0482443400283d723c500ae010801b00e2289418c800f008e0cbc2b8802b1f8a044c01880a9150217142178053016a29e4133809500f21b7a054c04700420cbc7e340538b96) (q (ReplayFast.packedGroup 6 0x59439c4039922a1eac4858b4f14aa25cc0138a3705da0bac3578497005e16d43374027860624543d5890b169e0df400583d102e6009a014c37302ce2fd2013c1bb0f36257200fc7250ad60ff200bc6af002d002e17c809480031734008800f0e0e000401381270bae176400f803d0e8224543d5890916822444573890b0f8a00a40058967143e29b4324803880171d044848b411aa62444573890b11b235f41ec807f1046002c03e81b080170f641e887590e82242c46c8bb3169e459450e82f9007e002c3578b6e8053049c3a089150f56242c2ec85d70f261ddc70480290e8224245a086cf0ada016c039402994da1924014403d824e293c5268be9017e06c4324837d0e7e242c488804f11b22b9c1ec86af00fe049411e40278bae17640008011003e00f40078707004e1f1403c83d107ae0f6401082fd00fe28bc51889e9104632941b0890b122206c446c8ae700fb475c11e40798606013c4b38a6d0c9232946a489111212244c48a843f15ce2d045d487ab0ade018c6a9877901e60bec4fa8955063a046439283fd019a15aa027cd7d015e24b45cf8cf51e0612b2013c5d90bae1e4c3bb82f10e72013c53686d30c9232941088911122a2b9c3d5806305f6009c39283ea80c711d40838292804f329448a87ab0e4a244c45d890b169e07cc44589f512aa477c1fe8f7b004e2cd2027c6c70d9e15b4108805b06c20d7c4f99197020e05f4031856e807b293c52680af07a20f5c0108a288003007c2ec85d70ba600440008081024e00f43a0890912262d045d48d53012201e40278e5b016901e613680f3187d00f60088957149e285c03c87590bde242c4848913176623645a08ba90ef2471c1e883d9034a07fc3ef819305f227b400581cb032d000630b801f0bb2175c007870700221ddc040812701261d04489891517521eac01e8033143e0a8c000855f13ea064c518403d8e8224543d5891311762ea44848b4112162d3c3bb85d90bae1b3c2b68073012e00f40278e5b00fa02d201ec7070079025e3a089150f56244c45d8ba912162d3c3838193007b046c01e409380f2245404887ab145243d4027818881030044012407999ea3c0c4f68e5b1471007e2ec85d70ba6296c71f8759003e42143638649194a35244858911121223645738b41213e0c9464b8d530a1e08f440e91d6803f1d642e9895b002229242ec85d7001e007c09382410e82242c4848b4f176623645a0803f00f2354c3bc910d07a20f640ff82f90016065a03cc1270e8224543d589131176242c5a785d312b617642eb87070d9e1ddc2b6803d0421007e00885d31492003c040910d003e354c4968b9f1e061d041ac8421069e024a00fc5d30d6e01e41b08fbd003e27ba03cc5d90ada175c367821107ae174c4ad80788127085410940818022174c17980930e8202044848b411afa0f4404ac0c702ca350a049c00f1f7a19cc15440818bae1764367856d04221ddc2e9895b0022292400780798e0e016e3a0890b122624545a788bb0f5600f644386ad0d5e0fac04d80a900ae144c1fe802788561c7a012d13305e206cc39c401f82ca024a007c027004a039402d801101de055c00f8195001e17342eb85d9015603b401e807700d23f140ca876a80d30dd408a403d8bda1d741eb8d5305ca0ec4496892b0ffe20cc468883f0a4e14a43598bd907161ac4152829a804f009400785cd010a01e4013801101de065401e806880f3009400785cd032a0f5c01e807680d303b403b8c8d01d6013c115405b804a055c0ca800f0d7a009c02d80ed01ca0d441a981c301d6013c042405b81da055c36185cd0ee61ddc01e8077076206645c5403f83d210f2012c011001e007c3468025004e049c04f803f00f2016c39f89091682025c2ae873f1222356c358890b175a306c48a87ab12122d042eb85d900d217642eb873f1222356c35889091682354c4858bad183624543d5891311762b9c50e8f13123e1acc04080b9042207cc05488710a220f7a02dc1270e7e242c5d68c1b122a1eac4898ba912222b9c5268a17238a1ac4359891f087e175c2ec856f01e6041c4f681bb18ee0474313805b07b2100203cc09f0e7e242c5d68c1b122a1eac4848b4112222b9c5288a6f144200e65d980790e5a0c7401c8f1d0c6d01e62f68d4917662d3c0b68779192e143c23b8237087a367c272403f8022003c0128027024e027c39f890b175a306c4848b41032a3a6c73e803f0d7a03743ad875d007a28ba01fc027001e009473e80111d36049c04f873f12162eb460d89150f5629bc014c6d30da217643b9877702da1d0c3928356804f065406b800e804b007c012892d173e022c39e874104f60d3c04a402581b6009c03c803f032a003c008865b0e7a173448580ab175a2ecc09380250bb2175c32d873d1222356c3588127122a1eac4898ba912162d3c01483d90eea03748de819313ce39d413680f3023204740668412805317642eb87790e5600a42ec85d7237a064c4f38e7504da100407990410c4d00a621e802881b7009c03c803f012f065400785cd0156049c2eb865b0e7a24446ad86b112162d3c04b89150f561764120806981ba00e43ba80298c4e217a013c079007e007c2fe8195001e1adc03580d7024e1cf448988bb12162ecc5d686c50d861acc35887090bb201a40548025805200940138ee51295) (ReplayFast.packedGroup 6 0x11440b6800504060d5c00a81ef100100a600983d700ce28bc3248ca512222b9c014836113d2018c886402987ae004c0338a2f05e20f443bb910d036208044c78739009e0d32010c00f0002004c3468707005200cc0258127194a242c4848915176620fc5a087ab00421d742ec83dd002e2e5c0a0881d01aa1c9402b4021994a24543d589091682242c509894f0c921c943a180210c9205b45cb85d9192e0d5a025c0330052003c000804b06be0d8402d834f05e200040558617194a24245a08d530d6e048c017837b06ea1d9c03a832703f21d5c8e5405b802627fc01c89e880970c0c0098741121224545a087ab00961d742ec801707ba2e5c017805986f60dd403a827900af07fc3e8874112162d3c16586490682026c30891df0739012e4888ae70c92012c1788773221a2f8421f898f0e7215bc027c6030219012e48a87ab0e4a19244a78913175224245a0891115ce1de45cb85d90ba6325c35b910d03fe080c09180630fba263c4f480a70376477c07e83fd023205d404d40338052003c00080130066049c3a0890b12122ecc41f8b41007a287451783b10eba01c201ec6db014100ce007800100261c1c0338a2f00660d7c1b08a0913e600e60e28375005d00ce3ae868d0e82242448a8b410f56354c5cb85d9210a00cc01782a306ea263c20081bb13e607141b8402f80d20a12014c00f0002004c0088a29004e2934324875d12ae1a34652890b1222242448a8bb3107e2b9c5a087ab0bae174c2ec8c9700fe2924108882301aa285c03189ed06c232fc8ef86d8804f1a244034013810e004c1ba808c80270fbc17c8fc5074e0eac1f28267002601d41b1837b01e1008618e8636800f001c6cf8636802f06e41da83fc800f17b420a839f11c2168c21686b4800b17b432487411216175c0b6850908ee0842000c009001e0004002833d194a001a002c0110002295453c85ef12e6003c4858911122624545a78bb316fe2b9c45d87ab000a1d7c29285a915ae014444785410a86109400b8127144a00fc00582f70c92001e0038a72802f173c2d480ad148e1c1c09585cb004229cc00b83611cda27ea00bc0c1148e25cc01282b3002e28440d781bb13f60dcc09040218e0e001c0c18021004b06e40ba8f7b08060ff444382a103fd008652389730e0e005c0dd8e5b13f5005e00b85e880170b0c3578b4f0bde05b4012400592262ea44858bb3169e00440008a5514f225cc0078707001629cc32486ad000a063c3b08021024e138c01f86af013a009c3d88039148e182c4fd80291cda2982014c90b0c922d3c5d9803f05861fb435786ad0222244457389150bde1754017814b0d960ab40d887910ac2081c63982348043003c008802103060d8401489fa804329542f7872b124e1d8453986490d5a244457389730e0e00844fd802914221abc649802f00c62982017c913117617542e881f30422015c44583eb1ef50086181890b14aa29cc32486ad122a1eac4888ae7169e25cc14580210d5e15ac04e8a6107820cac4ae40058002002c539864912162ecc5a7801114aa29e42f78973000a049c512816d007e1abc1618025882a223c174836f0a8a0c2c8384005800229e4005802514e619244888ae7000a0d840174005800229e4005802514e619244888ae7005e000453c800b004a0044002803d146e1ccc2ae8a5514e6192435689150f56244c45d8ba912222b9c5cf85ef12e606ec357804b1422324c02785b5076a06d406685e908060ff43e08225045214641c287f508ed013e294852712222b9c4858bad013601b4435841515fe045a025c011000229e40058a730c9206ec3578113004a003c01e8a3714aa1ab448a87ab122622ec4888ae712e61c1c110804b0b6a0ed42f483c101460ff427683371049012e110814f1056028c1d7816e807b29cc324891115ce0044010802f80c627ea014c2f3078a0dcc8648bf5064e038c1ba87e08043242c52a86ad122a1eac4898ba9169e25cc0dd8021003e0f941f185b5019a004c2a48119049203cc09440059216295453c8a730c921ab448a87ab12222b9c5a789090bde25cc44782e300c61ce44fd81bb0516007c51b82ed05d61abc04d802f00de169c20280050ede181c1e681d9072e44b200fc30306fa00841e8801e804b242c0088a5514e6192435689150f562d3c2f789731186298444785d50ba200f40128127048205b405286af018a178c04c4025946e004452a85d112162d3c18180ab004a060c1b0802913f500f62f786490ba2242c447891115ce23645a782ed05d600f474e82ad0cbe084435783eb005d00f622584f3046a0954365888318f100964858a730c921ab448a87ab12222b9c5a78973014a1c940b9856b01360f040ff400b800229e42f7801114aa25cc0078707004a1cac0c7800705ee060c50886af004e289406c800b14c1009e4858b4f0e56367c3968913117624445bf8bb3175a00fc02c81ed00c20444067907116da222c3d9803c801729544858b4f1b3e25cc0058927004e0f941f18a4713f619b43388165138500f629f804a80731cac488887912162d3c330842b15b244ac2f08d3c804b000453c800f0022001c0c18039004a024486b4039800e284417b890b17662d3c52a85ef118629844478039048200fc77a82e90d5e07b41b7907080730b8c2e885d5000e1ab4508803913f6))) (q (q (ReplayFast.packedGroup 6 0xb94332401582ae01942e585cf01ca1ac40ce80150c4e1acc00b809d01d61c547368282802f16a429281bb019e214c07b86e1050e07b4011401585ca01dc56982e30d6e3b141008631059e0022009c0010022019400181c9000a00340ab80e50bda03bc2d48525033a2d3c5d986b3016e0144565854102221334212836f002a002418881c1075e0ec403b82f907ce2b8c4ed808300f6094c167869d039a180c1008152801b00040028046801703441de8eec800f10ac2498511001900160028003024e005c00081c900ca001c2f38000800f1d044858b4f00a202dc58a852512222b9c5d9809f0b523fa46ea85cf15ae39142a084cd084a31a4003800b0166004c39486370b96194c256886e80172d3c29285a90a82109402880b7162a218439680150fe2220c2e584a0800f2d3c05b8b150ebe002a002c0110006049c00b8741122a1eac48988bb1752244457388791ab6242c41f8bb300020724032877112ae1cd45268649000e1cac39980b30bce2944353804107f200643a183bd0b961fe41888597000a0f840f3881d054d0066008800100ca000c0e4877111862ecc39980b30c9200645148c6900860f4c0f3858100a5006600880010bce29444ab80030d62027400d40078002179c0088017149a192439a8003024e1d0448a87ab12222b9c00081c900ca1dc452880070e860ef42e587f90b9e0f843b18fa4800f004400080030392049c00b8741121624446ad8ae7122622ec528806510f2255c52686490d6601040eb8a4920de2ea400c872d000e1ac404e801b03220b3c569401b87ce0be43d887151d8a08043d3834d01e6041c4f681e303760474110804c8033242c528806512ae293432486b30e6a223c7d282e90b9e242c77a86b1122a1eac4888ae71216218404d809d0fda08cc38a81471d8a2f84224840b0c4e07fc01a82ab0801005e00b80110002000c6b68019024e072400d86ed0bfa01ac0e48065024e1d044858b4f003a1acc009876315a600b412d8d9880271d044858b4f016e2eb40098ef50a120ba41b782d4803b019441a87af0b9202ec52e401b803201943a0890b169e02dc0288b1512120074359809b0b5237547f48e450a8212ec2e485f70d4e006c52d8e5b13e9007603280310056116200bc0110002005c00cc77103d6230a00bc0110006049c3a089090002072400b8a510f0e1b743718d35149e2c04514401780ca346c2e48a4904b600b2009c7310e82242c5d98b4f00a202cc77a85f101920c54304822e800f1cd45fb8a28800700040998002800b172c0ae4003810a0bc400080070032004c0008065002e001c36e8005121624244888ae70006019c04f83011b3214943b183310b962d3c2a08425162a02242e7886f0bda223c176826304220ab42e4841c802f000403285a900270004181801d002200046c88064800f00042f380b080070bc40008011078a0f9c00180c6800b022c02a873c800300140c68001000a004400381270e82242c5a78a55144a37544fd85250b5215041248e6d0255003e17c803b01bd0006002818d000a00440038a550a4a16a4000836113f602245238e6d017900060028011000e29542d485250e82242c5a78541060600040078249002628dc3b185a90a4a1d044858b4f0a8210946cf8089025a244c45d85cf122a1eac4848fe912e61c1c09585cb008a009453985ed0a1201bc05687d1110e3df406940138022001c0028a550a4a1d044858b4f1b3e24543d58fe9018225cc17883c506520da409589fb03760a2c00f40078b9a00160028049001e0004009807707ae0044077800701da323407582e50eba02142eb85d9020e309c2b7857902a2085c00b835103861a2407289d30bda192c17082c90b4e04fc7b48cf7076e149c29486d31082099431980ca802f0544009807707620b9402483d70eba005c07289d30c960b8416485a7027e3da467b83b70a4e14a4369884104ca079c6de40178026009c03b4007800a00040338007069e0bc4042806916aa0a1439c898f06f6180c03a901d0fc9001e002800f00020124008806701ca0bc4009807707ae1d7404285d70ba617640348b55050a1ce44c7837b0c06043403a80a70ad215bc14a843f203a070c1b8864d01d604240dd8487000e1de467e8be0800f1adc36981a50fbe03f439082c720ca0e442004005801e0004009868d0e0e0044002897314aa28dc096873d121624445a78bb310f2001c0938333144a02cc71283b11d5e18dc6cf88c3027a39b45234007800a004452a8001001e004c51b8027002e001c0098a3707a60f54181812d0e7a24445738a730d1a1c1c017837b06ea01d413c802117c213c428780591146017c35a402189ea00da00bc0050002060c1b0803913f5001e52a812d0e7a24543d58a730e4a004c51b801706062444573890b169e25cc3468707004209dc5f0843f09e200bc1bd837500ea00a402c8205040e001a014c1910baa047c530898f2195008617880ab025a1cf448a87ab14e61a3435b8123005e0dec1ba876700ea00841518401037627ec1b48757064d008627a83030e7a2444573897300ae1b5c2ea88e914c2027403191df13f50016007800100261a34383801100420f5c1ec83db129e28a4014812714261d0401e890b145e2d3c5d98649007e0014396831d018500162f686490e822444573890b175a) (ReplayFast.packedGroup 2 0xc0e4800b06a603ac1a7801100ca00340ab80e50bda03bc2d48525169e1acc05b8acb0a82150c1b7830500120704447876300ee0be41f38347020646141678603011e003a005c0110002019400181c9000a00340ab809f01de16a429287710026215c46788f30b9e172c042801503721d0c1de800b0806)) (q (ReplayFast.packedGroup 1 0x402e8005001a03942f6800100ca004407785a90a4a000c0e48157013e1ac4005835301d6002443a88b5010a39b40a88511000e17a2004c0050002) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2108816 : (runProg 6 (evenMask 217) (s2108816,get4 s2108816 0) p2108816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h47 h48 h50 h54 h58 h59 h64 h91 h105 h114 h122 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108816 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3486,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,Z4036,Z898,Z898⟩,(R (R u32 Z1612 32) u64 64),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z301 71),Z3663,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1069 6),Z1829,Z2693⟩,⟨⟨Z504,Z3837,Z504,Z504⟩,(R u121 Z1261 121),(R u71 Z2003 71),Z2856⟩,⟨⟨(R u70 Z667 70),Z3945,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1430,Z2265,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨Z951,Z4059,Z951,Z951⟩,(R u50 Z1696 50),(R Z2618 u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3721,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1118 7),Z1851,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z555,Z3871,Z555,Z555⟩,Z1307,(R Z2063 u112 112),(R Z2908 u118 118)⟩,⟨⟨(R u71 Z714 71),Z3969,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R (R Z2326 u111 111) u125 125),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3593,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,Z4108,Z988,Z988⟩,Z1749,(R Z2645 u123 123)⟩,⟨⟨Z421,Z3775,Z421,Z421⟩,(R u71 Z1155 71),Z1895,Z2813⟩,⟨⟨Z586,Z3902,Z586,Z586⟩,(R u91 Z1362 91),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z792,Z3991,Z792,Z792⟩,Z1512,(R u126 Z2365 126),Z3380⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3620,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z4131,Z1034,Z1034⟩,Z1786,(R u50 Z2661 50)⟩,⟨⟨Z457,Z3810,Z457,Z457⟩,(R Z1215 u96 96),(R u70 Z1944 70),Z2836⟩,⟨⟨(R Z628 u69 69),Z3922,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1394 32),(R u47 Z2188 47),(R u57 Z3123 57)⟩,⟨⟨Z845,Z4013,Z845,Z845⟩,(R Z1560 u27 27),(R u48 (R u47 Z2437 47) 48),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3498,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z919 u27 27),Z4042,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1647 1),(R u50 Z2545 50)⟩,⟨⟨(R u71 Z309 71),Z3690,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u54 (R u6 Z1076 6) 54),Z1834,(R Z2697 u114 114)⟩,⟨⟨(R u91 Z512 91),Z3858,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1275,(R u48 Z2019 48),(R u54 Z2862 54)⟩,⟨⟨(R u70 Z674 70),Z3951,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1449,(R Z2272 u112 112),Z3295⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3548,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z963,Z4079,Z963,Z963⟩,(R u50 Z1705 50),Z2623⟩,⟨⟨(R u1 Z370 1),Z3749,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),Z1866,(R u54 Z2756 54)⟩,⟨⟨Z561,Z3881,Z561,Z561⟩,(R Z1318 u122 122),(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z726 71),Z3973,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),(R u48 Z2330 48),Z3337⟩⟩,⟨⟨⟨Z162,Z3598,Z162,Z162⟩,⟨Z999,Z4113,Z999,Z999⟩,Z1758,(R u50 Z2649 50)⟩,⟨⟨Z431,Z3782,Z431,Z431⟩,(R u32 Z1168 32),Z1905,Z2818⟩,⟨⟨(R Z602 u5 5),Z3906,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2143 u44 44) u58 58),Z3096⟩,⟨⟨(R u1 Z806 1),Z3995,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u126 Z1517 126),(R u48 (R u47 Z2383 47) 48),Z3386⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3632,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1041,Z4137,Z1041,Z1041⟩,Z1798,Z2665⟩,⟨⟨Z466,Z3820,Z466,Z466⟩,(R u57 Z1226 57),Z1958,Z2840⟩,⟨⟨(R u6 Z635 6),Z3930,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1404 91),(R (R (R Z2219 u105 105) u111 111) u123 123),(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z856,Z4018,Z856,Z856⟩,Z1575,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3509,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z929 91),Z4047,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1670 65),(R u50 Z2557 50)⟩,⟨⟨(R u71 Z313 71),Z3707,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1091 70),Z1839,(R u54 Z2704 54)⟩,⟨⟨Z522,Z3862,Z522,Z522⟩,(R Z1291 u58 58),(R u48 Z2028 48),(R Z2884 u64 64)⟩,⟨⟨Z686,Z3957,Z686,Z686⟩,Z1453,(R u47 Z2277 47),Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3564,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z974,Z4085,Z974,Z974⟩,Z1721,Z2630⟩,⟨⟨(R u1 Z386 1),Z3757,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1139 71),Z1880,(R u54 (R u50 Z2765 50) 54)⟩,⟨⟨Z569,Z3885,Z569,Z569⟩,(R u91 Z1349 91),(R u57 Z2081 57),(R u57 Z2927 57)⟩,⟨⟨(R u48 Z746 48),Z3979,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1482 32),Z2336,Z3352⟩⟩,⟨⟨⟨Z188,Z3611,Z188,Z188⟩,⟨Z1003,Z4119,Z1003,Z1003⟩,Z1772,Z2653⟩,⟨⟨Z440,Z3787,Z440,Z440⟩,(R u32 Z1178 32),(R u6 Z1920 6),Z2823⟩,⟨⟨Z610,Z3912,Z610,Z610⟩,(R u32 Z1386 32),Z2161,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z824 65),Z4003,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R u48 (R u47 Z2387 47) 48),Z3412⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3651,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4155,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1806,Z2679⟩,⟨⟨Z473,Z3826,Z473,Z473⟩,(R u121 (R u91 Z1246 91) 121),(R u47 (R u7 Z1976 7) 47),Z2845⟩,⟨⟨(R u6 Z647 6),Z3934,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1411 91),Z2251,Z3211⟩,⟨⟨Z866,Z4023,Z866,Z866⟩,(R Z1584 u96 96),(R u57 (R u50 Z2496 50) 57),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3515,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z4053,Z937,Z937⟩,(R u65 Z1682 65),Z2613⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3713,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1105 u118 118),Z1847,Z2742⟩,⟨⟨(R Z550 u44 44),Z3866,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1295 u58 58),Z2049,Z2903⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z3961,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,Z1459,Z2301,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3570,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z4102,Z980,Z980⟩,(R Z1743 u114 114),Z2639⟩,⟨⟨(R u65 Z405 65),Z3761,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),Z1886,Z2807⟩,⟨⟨Z577,Z3897,Z577,Z577⟩,(R u91 Z1354 91),Z2122,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3983,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1487,Z2360,Z3373⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3616,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1025 u5 5),Z4126,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1778,Z2657⟩,⟨⟨Z450,Z3803,Z450,Z450⟩,Z1196,(R u54 (R u6 Z1925 6) 54),Z2832⟩,⟨⟨Z619,Z3918,Z619,Z619⟩,Z1390,(R (R Z2168 u105 105) u122 122),(R u57 Z3116 57)⟩,⟨⟨(R u65 Z834 65),Z4007,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1543 32),(R u48 (R u47 Z2392 47) 48),Z3418⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3656,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z4161,Z1057,Z1057⟩,(R Z1824 u44 44),Z2683⟩,⟨⟨(R Z495 u27 27),Z3830,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z1991 71),Z2850⟩,⟨⟨(R u6 Z653 6),Z3941,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1421,Z2258,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z882,Z4029,Z882,Z882⟩,(R u32 Z1608 32),(R u57 Z2503 57),Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3488,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z902,Z4037,Z902,Z902⟩,(R (R u32 Z1613 32) u64 64),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z302 71),Z3665,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1071 6),Z1830,(R Z2694 u114 114)⟩,⟨⟨(R u91 Z506 91),Z3840,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1269,(R Z2005 u111 111),Z2857⟩,⟨⟨(R u70 Z668 70),Z3946,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1439,Z2269,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3524,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,Z4060,Z952,Z952⟩,Z1698,(R Z2619 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3722,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1120 7),Z1852,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z556,Z3872,Z556,Z556⟩,Z1312,(R u57 Z2067 57),(R Z2909 u118 118)⟩,⟨⟨(R u71 Z717 71),Z3970,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1471,(R (R Z2327 u105 105) u125 125),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3594,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z993,Z4109,Z993,Z993⟩,Z1751,(R Z2646 u123 123)⟩,⟨⟨Z424,Z3776,Z424,Z424⟩,(R u71 Z1156 71),(R Z1900 u69 69),Z2814⟩,⟨⟨Z590,Z3903,Z590,Z590⟩,(R u91 Z1365 91),(R (R Z2140 u44 44) u58 58),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u1 Z795 1),Z3992,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,(R u126 Z2372 126),Z3382⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3623,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z4134,Z1035,Z1035⟩,Z1789,(R u50 Z2662 50)⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,Z1216,(R u70 Z1946 70),Z2837⟩,⟨⟨(R Z630 u69 69),Z3927,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1395,(R (R Z2194 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨Z847,Z4014,Z847,Z847⟩,(R u91 Z1571 91),(R u48 (R u47 Z2439 47) 48),Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3500,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z923 u27 27),Z4043,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u1 Z1653 1),(R u54 (R u50 Z2547 50) 54)⟩,⟨⟨(R u71 Z310 71),Z3696,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u54 (R u6 Z1077 6) 54),Z1835,(R Z2699 u114 114)⟩,⟨⟨Z513,Z3859,Z513,Z513⟩,Z1277,(R u48 Z2022 48),(R u54 Z2863 54)⟩,⟨⟨(R u70 Z676 70),Z3952,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1450,(R Z2274 u112 112),(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3550,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z964,Z4080,Z964,Z964⟩,(R u50 Z1707 50),Z2624⟩,⟨⟨(R u1 Z373 1),Z3752,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),(R Z1874 u5 5),(R u54 Z2757 54)⟩,⟨⟨Z562,Z3882,Z562,Z562⟩,(R Z1319 u122 122),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z729 71),Z3974,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),(R u48 Z2331 48),Z3339⟩⟩,⟨⟨⟨Z163,Z3602,Z163,Z163⟩,⟨Z1000,Z4114,Z1000,Z1000⟩,Z1760,(R u50 Z2650 50)⟩,⟨⟨Z433,Z3783,Z433,Z433⟩,Z1170,(R u6 Z1912 6),Z2819⟩,⟨⟨(R Z604 u5 5),Z3907,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R u91 Z1373 91) u123 123),Z2154,Z3097⟩,⟨⟨(R u1 Z811 1),Z3996,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u126 Z1525 126),(R u48 (R u47 Z2384 47) 48),Z3388⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3642,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1043,Z4139,Z1043,Z1043⟩,Z1799,Z2666⟩,⟨⟨Z468,Z3823,Z468,Z468⟩,(R u57 Z1234 57),(R u7 Z1965 7),Z2841⟩,⟨⟨(R u6 Z638 6),Z3931,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1405 91),(R (R Z2220 u105 105) u123 123),(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u50 Z858 50),Z4020,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1576,Z2488,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z4049,Z931,Z931⟩,(R u65 Z1673 65),(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3708,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1095 70),Z1841,Z2726⟩,⟨⟨Z527,Z3863,Z527,Z527⟩,(R Z1292 u58 58),Z2034,Z2890⟩,⟨⟨(R u7 Z688 7),Z3958,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1454,(R u47 Z2279 47),Z3319⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨Z975,Z4086,Z975,Z975⟩,Z1724,Z2632⟩,⟨⟨Z391,Z3758,Z391,Z391⟩,(R u71 Z1142 71),Z1881,(R u54 (R u50 Z2766 50) 54)⟩,⟨⟨Z574,Z3886,Z574,Z574⟩,(R u91 Z1350 91),(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3980,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1483 32),(R u48 Z2340 48),Z3353⟩⟩,⟨⟨⟨Z189,Z3613,Z189,Z189⟩,⟨Z1004,Z4120,Z1004,Z1004⟩,Z1774,Z2654⟩,⟨⟨Z442,Z3789,Z442,Z442⟩,(R u32 Z1181 32),(R u54 (R u6 Z1921 6) 54),Z2824⟩,⟨⟨Z612,Z3915,Z612,Z612⟩,(R u32 Z1387 32),(R (R Z2164 u105 105) u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z828 65),Z4004,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1536 32),(R u48 (R u47 Z2388 47) 48),Z3413⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3652,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4157,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1820 u44 44),Z2680⟩,⟨⟨Z474,Z3827,Z474,Z474⟩,(R u121 Z1249 121),(R u7 Z1977 7),Z2846⟩,⟨⟨(R u6 Z648 6),Z3937,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,Z2252,(R u47 Z3225 47)⟩,⟨⟨Z872,Z4026,Z872,Z872⟩,(R u32 Z1592 32),(R u57 (R u50 Z2497 50) 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z939 91),Z4054,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1685 65),(R Z2615 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3715,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1110,Z1848,Z2745⟩,⟨⟨(R Z551 u44 44),Z3867,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1296,(R Z2059 u112 112),Z2905⟩,⟨⟨(R u7 Z703 7),Z3962,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,Z2311,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3581,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z981,Z4103,Z981,Z981⟩,(R Z1744 u114 114),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z408 65),Z3762,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1150 71),Z1889,Z2808⟩,⟨⟨Z578,Z3898,Z578,Z578⟩,(R u91 Z1356 91),Z2124,Z3052⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3984,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1492 32),(R u126 Z2361 126),Z3375⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3617,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z4127,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1780,(R u50 Z2658 50)⟩,⟨⟨Z451,Z3805,Z451,Z451⟩,Z1202,(R u70 Z1935 70),Z2833⟩,⟨⟨Z622,Z3919,Z622,Z622⟩,Z1391,(R Z2169 u122 122),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z835 65),Z4008,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1544 32),(R u47 Z2394 47),Z3422⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3658,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1060 6),Z4162,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1825 u44 44),Z2690⟩,⟨⟨(R Z498 u27 27),Z3831,(R Z498 u27 27),(R Z498 u27 27)⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z1994 71),Z2853⟩,⟨⟨Z656,Z3942,Z656,Z656⟩,(R Z1427 u96 96),Z2259,Z3246⟩,⟨⟨(R Z894 u114 114),Z4031,(R Z894 u114 114),(R Z894 u114 114)⟩,(R (R u32 Z1609 32) u64 64),(R u57 Z2505 57),Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z4038,Z905,Z905⟩,Z1640,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z303 71),Z3670,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u54 (R u6 Z1073 6) 54),Z1832,(R Z2695 u114 114)⟩,⟨⟨Z507,Z3841,Z507,Z507⟩,Z1272,Z2011,Z2858⟩,⟨⟨(R u70 Z670 70),Z3947,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1442,(R Z2270 u112 112),(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3545,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z957,Z4062,Z957,Z957⟩,(R u50 Z1701 50),(R Z2620 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3735,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1122 7),Z1860,(R Z2752 u125 125)⟩,⟨⟨Z557,Z3875,Z557,Z557⟩,Z1316,(R u57 Z2070 57),Z2910⟩,⟨⟨(R u71 Z720 71),Z3971,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3333⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨Z996,Z4110,Z996,Z996⟩,Z1752,Z2647⟩,⟨⟨Z425,Z3778,Z425,Z425⟩,Z1158,(R Z1901 u69 69),Z2815⟩,⟨⟨Z599,Z3904,Z599,Z599⟩,(R (R u91 Z1370 91) u123 123),(R (R Z2141 u44 44) u58 58),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3993,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u126 Z1514 126),(R u126 Z2374 126),Z3384⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3625,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1037,Z4135,Z1037,Z1037⟩,Z1794,(R u50 Z2663 50)⟩,⟨⟨Z460,Z3816,Z460,Z460⟩,(R u57 Z1223 57),(R u70 Z1949 70),Z2838⟩,⟨⟨(R Z631 u69 69),Z3928,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1399 u27 27),Z2205,(R Z3129 u62 62)⟩,⟨⟨(R u50 Z849 50),Z4015,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u91 Z1572 91),(R u48 (R u47 Z2444 47) 48),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z4044,Z925,Z925⟩,(R u1 Z1655 1),(R u54 (R u50 Z2548 50) 54)⟩,⟨⟨(R u71 Z311 71),Z3699,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),Z1836,Z2700⟩,⟨⟨(R u91 Z516 91),Z3860,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1283,Z2023,Z2869⟩,⟨⟨(R u70 Z677 70),Z3955,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1451,(R Z2275 u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3555,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z970,Z4081,Z970,Z970⟩,(R u50 Z1710 50),Z2626⟩,⟨⟨(R u1 Z376 1),Z3754,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1129 7),(R Z1875 u5 5),(R u54 (R u50 Z2759 50) 54)⟩,⟨⟨Z563,Z3883,Z563,Z563⟩,(R Z1320 u122 122),(R u57 Z2078 57),(R u57 Z2925 57)⟩,⟨⟨(R Z735 u111 111),Z3977,(R Z735 u111 111),(R Z735 u111 111)⟩,(R Z1480 u125 125),(R u48 Z2333 48),Z3341⟩⟩,⟨⟨⟨Z164,Z3603,Z164,Z164⟩,⟨Z1001,Z4117,Z1001,Z1001⟩,Z1763,(R u50 Z2651 50)⟩,⟨⟨Z434,Z3784,Z434,Z434⟩,(R u32 Z1172 32),(R u54 (R u6 Z1915 6) 54),Z2820⟩,⟨⟨(R Z606 u5 5),Z3908,(R Z606 u5 5),(R Z606 u5 5)⟩,(R (R u91 Z1374 91) u123 123),Z2156,Z3098⟩,⟨⟨Z814,Z3997,Z814,Z814⟩,(R u126 Z1526 126),(R u48 (R u47 Z2385 47) 48),Z3390⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3644,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1045,Z4153,Z1045,Z1045⟩,Z1800,Z2667⟩,⟨⟨Z469,Z3824,Z469,Z469⟩,(R u57 Z1235 57),(R u47 (R u7 Z1967 7) 47),Z2843⟩,⟨⟨(R u6 Z641 6),Z3932,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1409 91),(R (R Z2221 u111 111) u123 123),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R u50 Z860 50),Z4021,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u91 Z1578 91),(R u57 (R u50 Z2490 50) 57),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z933 91),Z4051,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1676 65),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z315,Z3710,Z315,Z315⟩,(R u70 Z1097 70),Z1845,Z2738⟩,⟨⟨Z538,Z3864,Z538,Z538⟩,(R Z1293 u58 58),Z2038,Z2891⟩,⟨⟨(R u7 Z694 7),Z3959,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,(R u47 Z2280 47),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3568,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,Z4087,Z976,Z976⟩,Z1730,Z2633⟩,⟨⟨(R u65 Z396 65),Z3759,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1144 71),Z1883,(R (R u54 Z2777 54) u62 62)⟩,⟨⟨Z575,Z3895,Z575,Z575⟩,(R u91 Z1351 91),Z2086,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u32 Z751 32),Z3981,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1484 32),(R u48 Z2342 48),Z3359⟩⟩,⟨⟨⟨Z190,Z3614,Z190,Z190⟩,⟨Z1019,Z4122,Z1019,Z1019⟩,Z1775,Z2655⟩,⟨⟨Z443,Z3791,Z443,Z443⟩,Z1186,(R u6 Z1923 6),Z2829⟩,⟨⟨Z616,Z3916,Z616,Z616⟩,(R u32 Z1388 32),(R (R Z2166 u105 105) u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z830 65),Z4005,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1537 32),(R u48 (R u47 Z2389 47) 48),Z3415⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3653,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1054 u69 69),Z4158,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1821 u44 44),Z2681⟩,⟨⟨Z478,Z3828,Z478,Z478⟩,(R u121 Z1251 121),(R u47 (R u7 Z1978 7) 47),Z2847⟩,⟨⟨(R u6 Z650 6),Z3938,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,Z2253,(R u47 Z3227 47)⟩,⟨⟨Z873,Z4027,Z873,Z873⟩,(R u32 Z1595 32),(R u57 Z2499 57),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3519,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z942 91),Z4057,(R u91 Z942 91),(R u91 Z942 91)⟩,(R Z1687 u105 105),(R Z2616 u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3716,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1113 7),Z1849,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R Z552 u44 44),Z3868,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1300,(R Z2061 u112 112),(R Z2906 u118 118)⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z3967,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,Z1462,(R (R (R Z2323 u105 105) u111 111) u125 125),Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3589,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z4104,Z986,Z986⟩,(R Z1745 u114 114),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3763,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1152 71),Z1890,Z2811⟩,⟨⟨Z579,Z3900,Z579,Z579⟩,(R u91 Z1359 91),Z2126,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3987,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1493 32),Z2362,Z3376⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3618,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1028 u5 5),Z4128,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1783,(R u50 Z2659 50)⟩,⟨⟨Z453,Z3806,Z453,Z453⟩,(R Z1210 u96 96),(R u70 Z1938 70),Z2834⟩,⟨⟨Z625,Z3920,Z625,Z625⟩,(R u32 Z1392 32),Z2170,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z837 65),Z4009,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1549,(R u47 Z2401 47),Z3425⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3660,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z4164,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1827,Z2691⟩,⟨⟨(R Z500 u27 27),Z3833,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z1997 71),Z2854⟩,⟨⟨(R u70 Z661 70),Z3943,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,Z2263,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R Z895 u114 114),Z4032,(R Z895 u114 114),(R Z895 u114 114)⟩,(R (R u32 Z1610 32) u64 64),(R u121 Z2525 121),Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z911,Z4039,Z911,Z911⟩,(R u1 Z1644 1),(R Z2537 u114 114)⟩,⟨⟨(R u71 Z308 71),Z3689,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1074 6),Z1833,(R Z2696 u114 114)⟩,⟨⟨(R u91 Z510 91),Z3854,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1274,(R u48 Z2016 48),Z2859⟩,⟨⟨(R u70 Z673 70),Z3948,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1443,(R Z2271 u112 112),(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3547,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z959,Z4078,Z959,Z959⟩,Z1704,Z2621⟩,⟨⟨Z368,Z3746,Z368,Z368⟩,(R u7 Z1124 7),Z1864,(R u54 (R u50 Z2754 50) 54)⟩,⟨⟨Z560,Z3880,Z560,Z560⟩,(R Z1317 u122 122),(R u57 Z2072 57),(R Z2911 u118 118)⟩,⟨⟨(R u71 Z723 71),Z3972,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),Z2329,Z3335⟩⟩,⟨⟨⟨Z161,Z3596,Z161,Z161⟩,⟨Z998,Z4112,Z998,Z998⟩,Z1754,(R u50 Z2648 50)⟩,⟨⟨Z428,Z3780,Z428,Z428⟩,Z1163,(R Z1902 u69 69),Z2817⟩,⟨⟨(R Z601 u5 5),Z3905,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1371 91) u123 123),(R Z2142 u58 58),Z3095⟩,⟨⟨(R u1 Z804 1),Z3994,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u126 Z1516 126),(R Z2377 u112 112),Z3385⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3629,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z4136,Z1039,Z1039⟩,Z1795,Z2664⟩,⟨⟨Z463,Z3817,Z463,Z463⟩,(R u57 Z1225 57),(R Z1952 u118 118),Z2839⟩,⟨⟨Z633,Z3929,Z633,Z633⟩,(R u91 Z1403 91),(R (R (R Z2217 u105 105) u111 111) u123 123),(R u126 Z3200 126)⟩,⟨⟨(R u50 Z854 50),Z4016,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u91 Z1573 91),(R u48 Z2450 48),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z926 91),Z4045,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1661,(R u50 Z2551 50)⟩,⟨⟨(R u71 Z312 71),Z3703,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),Z1837,(R u54 Z2703 54)⟩,⟨⟨(R u91 Z519 91),Z3861,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1286,(R u48 Z2025 48),(R u54 Z2875 54)⟩,⟨⟨(R u70 Z679 70),Z3956,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1452,Z2276,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3563,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z973,Z4084,Z973,Z973⟩,Z1715,Z2627⟩,⟨⟨(R u1 Z377 1),Z3756,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1130 7),(R Z1876 u5 5),(R u54 (R u50 Z2760 50) 54)⟩,⟨⟨Z568,Z3884,Z568,Z568⟩,(R Z1321 u122 122),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨Z739,Z3978,Z739,Z739⟩,Z1481,Z2334,Z3351⟩⟩,⟨⟨⟨Z187,Z3609,Z187,Z187⟩,⟨Z1002,Z4118,Z1002,Z1002⟩,Z1768,Z2652⟩,⟨⟨Z437,Z3786,Z437,Z437⟩,(R u32 Z1174 32),(R u6 Z1918 6),Z2821⟩,⟨⟨Z609,Z3911,Z609,Z609⟩,Z1375,Z2158,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),Z3998,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1528 u96 96),(R u48 (R u47 Z2386 47) 48),Z3410⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3645,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,Z4154,Z1048,Z1048⟩,Z1803,Z2678⟩,⟨⟨Z472,Z3825,Z472,Z472⟩,(R Z1237 u27 27),(R u7 Z1971 7),Z2844⟩,⟨⟨(R u6 Z644 6),Z3933,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1410 91),(R (R (R Z2222 u105 105) u111 111) u123 123),(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u50 Z863 50),Z4022,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u91 Z1579 91),(R u57 (R u50 Z2493 50) 57),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3514,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z935 91),Z4052,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1679 65),Z2594⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3712,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),Z1846,Z2739⟩,⟨⟨(R Z549 u44 44),Z3865,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1294 u58 58),Z2043,Z2902⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z3960,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,Z1457,(R u47 Z2289 47),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3569,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,Z4089,Z977,Z977⟩,(R Z1742 u114 114),Z2636⟩,⟨⟨(R u65 Z399 65),Z3760,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1146 71),Z1884,Z2806⟩,⟨⟨Z576,Z3896,Z576,Z576⟩,(R u91 Z1353 91),Z2117,(R u121 Z2943 121)⟩,⟨⟨(R u48 Z752 48),Z3982,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1486,(R Z2354 u62 62),Z3372⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3615,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,Z4123,Z1022,Z1022⟩,Z1777,Z2656⟩,⟨⟨Z446,Z3792,Z446,Z446⟩,Z1190,(R u54 (R u6 Z1924 6) 54),Z2830⟩,⟨⟨Z618,Z3917,Z618,Z618⟩,Z1389,(R (R Z2167 u105 105) u122 122),(R Z3103 u123 123)⟩,⟨⟨(R u65 Z832 65),Z4006,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1538 32),(R u48 (R u47 Z2390 47) 48),Z3417⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3654,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1056 u69 69),Z4159,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1823 u44 44),Z2682⟩,⟨⟨Z481,Z3829,Z481,Z481⟩,(R u121 Z1252 121),(R u71 Z1988 71),Z2849⟩,⟨⟨(R u6 Z651 6),Z3940,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,Z2257,(R u47 Z3231 47)⟩,⟨⟨Z876,Z4028,Z876,Z876⟩,(R u32 Z1601 32),(R u57 Z2502 57),Z3454⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3521,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z947,Z4058,Z947,Z947⟩,Z1693,Z2617⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3719,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1116 7),Z1850,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R Z553 u44 44),Z3870,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1301,(R Z2062 u112 112),(R Z2907 u118 118)⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z3968,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,Z1466,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3591,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,Z4107,Z987,Z987⟩,Z1746,(R Z2644 u123 123)⟩,⟨⟨(R Z417 u105 105),Z3764,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1153 71),Z1892,Z2812⟩,⟨⟨Z580,Z3901,Z580,Z580⟩,(R u91 Z1360 91),Z2135,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3988,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1506 u62 62),(R u126 Z2363 126),Z3378⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3619,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1032,Z4129,Z1032,Z1032⟩,Z1784,(R u50 Z2660 50)⟩,⟨⟨Z454,Z3809,Z454,Z454⟩,(R Z1213 u96 96),(R u70 Z1940 70),Z2835⟩,⟨⟨(R Z627 u69 69),Z3921,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1393 32),(R u47 Z2181 47),(R u57 Z3122 57)⟩,⟨⟨Z840,Z4010,Z840,Z840⟩,Z1550,(R u47 Z2408 47),Z3427⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3661,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z4166,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1828,Z2692⟩,⟨⟨(R u91 Z503 91),Z3835,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 Z1260 121),(R u71 Z2000 71),Z2855⟩,⟨⟨(R u70 Z664 70),Z3944,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1429,Z2264,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z896 u114 114),Z4034,(R Z896 u114 114),(R Z896 u114 114)⟩,(R (R u32 Z1611 32) u64 64),(R u121 Z2528 121),Z3479⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2108816 ok2108816)
