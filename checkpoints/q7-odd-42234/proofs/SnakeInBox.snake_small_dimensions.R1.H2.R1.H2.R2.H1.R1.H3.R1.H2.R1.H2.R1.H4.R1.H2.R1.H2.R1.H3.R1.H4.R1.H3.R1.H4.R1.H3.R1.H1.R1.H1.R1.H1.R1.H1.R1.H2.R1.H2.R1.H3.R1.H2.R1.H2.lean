import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2305373 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057660081) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 3457387) (lf 12013854883) (lf 12013854883)) (lf 140200551866527) (lf 52233044189267)) (node (node (lf 385041) (lf 210015244632158) (lf 385041) (lf 385041)) (node (lf 10994520702001000833058) (lf 15704342533) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5839052867) (lf 12913148743045081579550)) (node (node (lf 10256524826167014998022) (lf 3178773) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11215841098488869093392) (lf 17046683665) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14027432139) (lf 1603336999258325028)) (node (node (lf 1946378261) (lf 3547567) (lf 1946378261) (lf 1946378261)) (node (lf 136901614182553) (lf 139652607492186) (lf 136901614182553) (lf 136901614182553)) (lf 1744981) (lf 1941613))) (node (node (node (lf 873787397950718084) (lf 2023603) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3252619) (lf 125905692565667) (lf 125905692565667)) (lf 5570601027) (lf 121510733439131)) (node (node (lf 139273) (lf 1153061708849987774) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 11274616839) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1477224663142137864) (lf 140202699579599)) (node (node (lf 18143619751945) (lf 3277083) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466531) (lf 116559507521576) (lf 1466531) (lf 1466531)) (lf 6375989323) (lf 7449665575)) (node (node (lf 14832345237) (lf 3195211) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 990910679573217476) (lf 130307900350669))) (node (node (node (lf 1237127) (lf 25233924152) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 3539325) (lf 1384489) (lf 1384489)) (lf 46734143692867) (lf 68725718605901)) (node (node (lf 5570256915) (lf 3195139) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 1966087) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769480) (lf 17248788641)) (node (node (lf 101715094446217) (lf 3309863) (lf 101715094446217) (lf 101715094446217)) (node (lf 1387139474911428628) (lf 136351925076026) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 8781650092566125297862) (lf 136904835670185)) (node (node (lf 10805829783) (lf 3473751) (lf 10805829783) (lf 10805829783)) (lf 4094124061) (lf 122610110881943) (lf 9298240007367613317292))) (node (node (node (lf 630789) (lf 208915598770268) (lf 630789) (lf 630789)) (node (lf 128104447402121) (lf 10200743941) (lf 128104447402121) (lf 128104447402121)) (lf 125908377182403) (lf 14832804045)) (node (node (lf 5704425491) (lf 3211529) (lf 5704425491) (lf 5704425491)) (node (lf 7449468967) (lf 14227767313) (lf 7449468967) (lf 7449468967)) (lf 129206509461699) (lf 811043)) (node (node (lf 10404369013426501156891) (lf 3391797) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1107989974287171734) (lf 16107864148) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 5704933395) (lf 13355929156955920744490)) (node (node (lf 10805813401) (lf 3514795) (lf 10805813401) (lf 10805813401)) (lf 138551150198956) (lf 14564384921) (lf 140203773485231)))) (node (node (node (node (lf 548883) (lf 9445818464107210014928) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 3309933) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228358177) (lf 51133398278171)) (node (node (lf 9961593105864873607174) (lf 1720444884026638398) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 16643981317) (lf 129204361732267) (lf 129204361732267)) (lf 118211393167559) (lf 17114587355)) (node (node (lf 10671562903) (lf 3162391) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833321) (lf 109961363914776) (lf 132503030833321) (lf 132503030833321)) (lf 14027432133) (lf 128108474425541)) (node (node (lf 6241394717) (lf 3178821) (lf 6241394717) (lf 6241394717)) (node (lf 33539064487963) (lf 138553766936676) (lf 33539064487963) (lf 33539064487963)) (lf 51132995510293) (lf 68726792478797))) (node (node (node (lf 303109) (lf 135255098540210) (lf 303109) (lf 303109)) (node (lf 1026915284114751620) (lf 3449251) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 97322144410151951708749891) (lf 122610245001371)) (node (node (lf 1187977) (lf 141304359002353) (lf 1187977) (lf 1187977)) (node (lf 4094009387) (lf 13422362631) (lf 4094009387) (lf 4094009387)) (lf 128107132035271) (lf 14967087313)) (node (node (lf 10330428900450345582600) (lf 3211553) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094107699) (lf 128654135607336) (lf 4094107699) (lf 4094107699)) (lf 7449862223) (lf 196819158614054)) (node (node (lf 2214846491) (lf 3178833) (lf 2214846491) (lf 2214846491)) (lf 105015911276715) (lf 990909030104334484) (lf 139104396091621))) (node (node (node (lf 79790579942186610048679940) (lf 141303956185305) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 3441023) (lf 26940786647049) (lf 26940786647049)) (lf 46734412161093) (lf 12839352759550854397980)) (node (node (lf 14161191059) (lf 3260675) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 16912449543) (lf 15906218149) (lf 15906218149)) (lf 58829979639883) (lf 999920078052524192)) (node (node (lf 6789122479188201341064) (lf 3457321) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416606359) (lf 117661166649416) (lf 12416606359) (lf 12416606359)) (lf 14027448525) (lf 1117020815994978472)) (node (node (lf 12819095707) (lf 3440987) (lf 12819095707) (lf 12819095707)) (lf 8389107771) (lf 9076798002144061571270) (lf 7449960495))) (node (node (node (lf 9887797121271134814212) (lf 141304224653533) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 12482723845) (lf 128105521160357) (lf 128105521160357)) (lf 125908377247941) (lf 16980353181)) (node (node (lf 5704491029) (lf 3244301) (lf 5704491029) (lf 5704491029)) (node (lf 12819243183) (lf 14630469649) (lf 12819243183) (lf 12819243183)) (lf 1053955576194228418) (lf 15369789635)) (node (node (lf 102814874558611) (lf 3522869) (lf 102814874558611) (lf 102814874558611)) (node (lf 466969) (lf 119861129461846) (lf 466969) (lf 466969)) (lf 6107586627) (lf 131407546245291)) (node (node (lf 2885984291) (lf 3457381) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 14564368585) (lf 1144046262788145326)))) (node (node (node (node (lf 1335429) (lf 9445818464106941382832) (lf 1335429) (lf 1335429)) (node (lf 6778298403) (lf 3309935) (lf 6778298403) (lf 6778298403)) (lf 1441185969646010416) (lf 12765570287955625001034)) (node (node (lf 1302663) (lf 141304358887647) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 17046683653) (lf 102816082649251) (lf 102816082649251)) (lf 963883583378350214) (lf 14967038111)) (node (node (lf 14429642899) (lf 3375385) (lf 14429642899) (lf 14429642899)) (node (lf 1080961228892078224) (lf 125354526933016) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 15906480325) (lf 128108474179749)) (node (node (lf 10805813403) (lf 3211591) (lf 10805813403) (lf 10805813403)) (node (lf 94902964506261946789871642) (lf 138554169589866) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 12544200348022960848916) (lf 13429720636300764741676))) (node (node (node (lf 1351813) (lf 17114783959) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 3187075) (lf 3154452519) (lf 3154452519)) (lf 15235326147) (lf 999920078253867162)) (node (node (lf 1204243) (lf 17249067249) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 14362001415) (lf 7315267629) (lf 7315267629)) (lf 128107132035269) (lf 17248805081)) (node (node (lf 88520954929289) (lf 3178789) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094058517) (lf 139649252048936) (lf 4094058517) (lf 4094058517)) (lf 14966989007) (lf 132506789388489)) (node (node (lf 2080595991) (lf 3391829) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 52232641470487) (lf 139104396091565))) (node (node (node (lf 6198790635083801870468) (lf 1153058410315186392) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724719606218145800) (lf 57349) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97926090784102505085681668) (lf 14832853197)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 10200743953) (lf 3288719403) (lf 3288719403)) (lf 12175328519692063703115) (lf 1153042465383121056)) (node (node (lf 7969822190145161576584) (lf 3195179) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819259543) (lf 16107765832) (lf 12819259543) (lf 12819259543)) (lf 132505178579145) (lf 61030211084331)) (node (node (lf 14966841503) (lf 3195229) (lf 14966841503) (lf 14966841503)) (lf 1024061) (lf 9076798002144061472918) (lf 8523735087))) (node (node (node (lf 1286277) (lf 140754468831452) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 14227767301) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670172895966150788) (lf 1826911)) (node (node (lf 117108525703317) (lf 3162383) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 15704342545) (lf 16040452267) (lf 16040452267)) (lf 6241755211) (lf 1053967672365564066)) (node (node (lf 120407194820755) (lf 3506491) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120639513) (lf 136353804124246) (lf 8120639513) (lf 8120639513)) (lf 14295916739) (lf 131407411962027)) (node (node (lf 3422871587) (lf 3408231) (lf 3422871587) (lf 3422871587)) (lf 8523341855) (lf 119311307448473) (lf 141303419363561)))) (node (node (node (node (lf 1597575) (lf 679987) (lf 1597575) (lf 1597575)) (node (lf 6778363941) (lf 3424627) (lf 6778363941) (lf 6778363941)) (lf 1441184869865881632) (lf 122610379350227)) (node (node (lf 1695903) (lf 140204310257855) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 1105937) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142154308) (lf 140202699612375)) (node (node (lf 13745439023113) (lf 3490073) (lf 13745439023113) (lf 13745439023113)) (node (lf 417811) (lf 138548666662936) (lf 417811) (lf 417811)) (lf 5436465223) (lf 1062975421309026468)) (node (node (lf 10805813397) (lf 3424585) (lf 10805813397) (lf 10805813397)) (node (lf 11584825526706189451290) (lf 17047617662) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 121510599237829) (lf 139104396091627))) (node (node (node (lf 188423) (lf 3080313) (lf 188423) (lf 188423)) (node (lf 11342766243) (lf 3416479) (lf 11342766243) (lf 11342766243)) (lf 14161633475) (lf 1810525)) (node (node (lf 5570207763) (lf 17249018097) (lf 5570207763) (lf 5570207763)) (node (lf 11879686315) (lf 15301640199) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769540) (lf 17248805025)) (node (node (lf 119307280507017) (lf 3162407) (lf 119307280507017) (lf 119307280507017)) (node (lf 4093943829) (lf 119859250413626) (lf 4093943829) (lf 4093943829)) (lf 16040714443) (lf 128108474212521)) (node (node (lf 6375596055) (lf 3539285) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 1540278906820018198) (lf 9298240007368016167084))) (node (node (node (lf 368657) (lf 9445854497302006923448) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 139269) (lf 92919941079177) (lf 92919941079177)) (lf 117111478853827) (lf 139103053766869)) (node (node (lf 1677893651) (lf 3514795) (lf 1677893651) (lf 1677893651)) (node (lf 3154468903) (lf 12482723857) (lf 3154468903) (lf 3154468903)) (lf 120410282221763) (lf 6778806339)) (node (node (lf 50031738740763) (lf 3178801) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096216887446) (lf 117661971955796) (lf 855785096216887446) (lf 855785096216887446)) (lf 1728595) (lf 61030076801099)) (node (node (lf 2214830105) (lf 3162463) (lf 2214830105) (lf 2214830105)) (lf 8389107741) (lf 136903762043093) (lf 132507192090799))) (node (node (node (lf 1679517) (lf 139104060407996) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 14630469637) (lf 1400875) (lf 1400875)) (lf 4899528771) (lf 69825364451407)) (node (node (lf 954848893111279748) (lf 3293455) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8781505959783715651750) (lf 16643981329) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315529805) (lf 55531981545509)) (node (node (lf 981871590655615122) (lf 3375425) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279021593) (lf 128657491050586) (lf 66524279021593) (lf 66524279021593)) (lf 14430134419) (lf 1071986469458690218)) (node (node (lf 11208532131) (lf 3539303) (lf 11208532131) (lf 11208532131)) (lf 12819325103) (lf 16711884953) (lf 141303419347177))))) (node (node (node (node (node (lf 286725) (lf 141303419314385) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 3178861) (lf 15235080355) (lf 15235080355)) (lf 17114325167) (lf 52233044189259)) (node (node (lf 647185) (lf 210015244632126) (lf 647185) (lf 647185)) (node (lf 10994736874783114616866) (lf 15704563818) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5839118407) (lf 12913288357382577569822)) (node (node (lf 10256777031044682629126) (lf 3195157) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97318524526761) (lf 17046839422) (lf 97318524526761) (lf 97318524526761)) (lf 13758980293) (lf 13134568224772871192612)) (node (node (lf 4093878299) (lf 3359043) (lf 4093878299) (lf 4093878299)) (node (lf 136351858360472) (lf 128658162139236) (lf 136351858360472) (lf 136351858360472)) (lf 51132995625029) (lf 68726792478821))) (node (node (node (lf 1089541) (lf 1859795) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 3375481) (lf 125905692598437) (lf 125905692598437)) (lf 6644342851) (lf 121510733373595)) (node (node (lf 270353) (lf 1153061708313116862) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 11275395112) (lf 1417261) (lf 1417261)) (lf 114912455614661) (lf 140202699579551)) (node (node (lf 10330428900450345598996) (lf 3408159) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466515) (lf 117659019165736) (lf 1466515) (lf 1466515)) (lf 7449731147) (lf 196819964149830)) (node (node (lf 14832607389) (lf 3293515) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 8117540287063797563540) (lf 130307900350637))) (node (node (node (lf 1368199) (lf 141303956300009) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 3359103) (lf 26940786663461) (lf 26940786663461)) (lf 55530236715075) (lf 68725718605853)) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685025453) (lf 1966215) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443753096) (lf 17248755921)) (node (node (lf 119309428007061) (lf 3375401) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387141673934684180) (lf 138550948364346) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 1712209) (lf 1117024664621449416)) (node (node (lf 12819112095) (lf 3490135) (lf 12819112095) (lf 12819112095)) (lf 8389107771) (lf 122609976631447) (lf 1957999))) (node (node (node (lf 368669) (lf 208915598770236) (lf 368669) (lf 368669)) (node (lf 101716705222821) (lf 10201636888) (lf 101716705222821) (lf 101716705222821)) (lf 117111747322053) (lf 16980353237)) (node (node (lf 1946361877) (lf 3227913) (lf 1946361877) (lf 1946361877)) (node (lf 7449600047) (lf 14228267092) (lf 7449600047) (lf 7449600047)) (lf 129207314800843) (lf 7181459523)) (node (node (lf 10404369013426366930962) (lf 3424565) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1107989973884518550) (lf 136353669906516) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 6107619411) (lf 13355938164155175485482)) (node (node (lf 725166411895472272) (lf 3375461) (lf 725166411895472272) (lf 725166411895472272)) (lf 138551150198940) (lf 136903762043081) (lf 1144046262788374734)))) (node (node (node (node (lf 548899) (lf 9445818464107210014896) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 3342701) (lf 1351717) (lf 1351717)) (lf 4228259873) (lf 51133398212635)) (node (node (lf 1302673) (lf 1720444884026638398) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 16644087928) (lf 102815948431523) (lf 102815948431523)) (lf 118211393151171) (lf 14967070879)) (node (node (lf 118208171548823) (lf 3211543) (lf 118208171548823) (lf 118208171548823)) (node (lf 797232803100295312) (lf 116558433779736) (lf 797232803100295312) (lf 797232803100295312)) (lf 14832771277) (lf 130307497681093)) (node (node (lf 4093878293) (lf 3195205) (lf 4093878293) (lf 4093878293)) (node (lf 33539064422427) (lf 139653278580836) (lf 33539064422427) (lf 33539064422427)) (lf 1531274456545771588) (lf 68726792478765))) (node (node (node (lf 565253) (lf 17114800375) (lf 565253) (lf 565253)) (node (lf 1026915284316102788) (lf 3473785) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 13356277955) (lf 120410684874907)) (node (node (lf 1319057) (lf 17249067261) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 13422878792) (lf 7315234859) (lf 7315234859)) (lf 128107668906183) (lf 17248805085)) (node (node (lf 88520954929301) (lf 3277089) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825623077) (lf 16107503656) (lf 3825623077) (lf 3825623077)) (lf 100949364644900102929465414) (lf 196819963920422)) (node (node (lf 2214846487) (lf 3211601) (lf 2214846487) (lf 2214846487)) (lf 105015911276699) (lf 990910679573102740) (lf 132507057823949))) (node (node (node (lf 79791760533807327459983364) (lf 141303956185273) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89462576903014139050622984) (lf 3473791) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55530505183301) (lf 12839492372788972978204)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 16912539772) (lf 15906349229) (lf 15906349229)) (lf 58829979607107) (lf 1153043565163249824)) (node (node (lf 7969714099905612644488) (lf 3506473) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819308711) (lf 119860189937736) (lf 12819308711) (lf 12819308711)) (lf 14027448521) (lf 1117024664621220008)) (node (node (lf 14966579355) (lf 3490139) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 8191327264458147414166) (lf 69826438324303))) (node (node (node (lf 1286289) (lf 141304224653501) (lf 1286289) (lf 1286289)) (node (lf 101716705222793) (lf 12483338298) (lf 101716705222793) (lf 101716705222793)) (lf 7822338331541218279556) (lf 139103053717709)) (node (node (lf 83418980732527781374738436) (lf 3260685) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 14630920282) (lf 16040468655) (lf 16040468655)) (lf 1053962173263995074) (lf 15369789603)) (node (node (lf 120407060603027) (lf 3359035) (lf 120407060603027) (lf 120407060603027)) (node (lf 991289) (lf 125358687682646) (lf 991289) (lf 991289)) (lf 6107586579) (lf 130307900334251)) (node (node (lf 3422855203) (lf 3506533) (lf 3422855203) (lf 3422855203)) (lf 4228341791) (lf 16711885013) (lf 1144045712696787118)))) (node (node (node (node (lf 1597573) (lf 9445818463007429755056) (lf 1597573) (lf 1597573)) (node (lf 3020234789) (lf 3482023) (lf 3020234789) (lf 3020234789)) (lf 1441185969646010400) (lf 12765570287955625000986)) (node (node (lf 1433735) (lf 141304358887615) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 17046741118) (lf 129204361715875) (lf 129204361715875)) (lf 963883583311200390) (lf 17114587343)) (node (node (lf 14429708439) (lf 3408153) (lf 14429708439) (lf 14429708439)) (node (lf 1466419) (lf 128653061865496) (lf 1466419) (lf 1466419)) (lf 15906611405) (lf 1062977070778040516)) (node (node (lf 10537361557) (lf 3227975) (lf 10537361557) (lf 10537361557)) (node (lf 11584834534455804051498) (lf 139653681234026) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1531274456545656852) (lf 13429788191944845393964))) (node (node (node (lf 1613957) (lf 2089207) (lf 1613957) (lf 1613957)) (node (lf 3154436131) (lf 3219847) (lf 3154436131) (lf 3154436131)) (lf 13624729795) (lf 999920078253801626)) (node (node (lf 1543675923) (lf 141304224751857) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 14362402902) (lf 4094009381) (lf 4094009381)) (lf 128107668906181) (lf 14967054497)) (node (node (lf 101715631349911) (lf 3195173) (lf 101715631349911) (lf 101715631349911)) (node (lf 3422855189) (lf 109963645616186) (lf 3422855189) (lf 3422855189)) (lf 16040730831) (lf 132506789388457)) (node (node (lf 4228112411) (lf 3424597) (lf 4228112411) (lf 4228112411)) (lf 855787295844221082) (lf 52232641372183) (lf 139104127590605))) (node (node (node (lf 7379382255801213173892) (lf 1153058410315186360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218129416) (lf 1105925) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 97926681079912863791333380) (lf 16980353243)) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 10201735192) (lf 3288719399) (lf 3288719399)) (lf 113813212455107) (lf 1859683)) (node (node (lf 7969822190145161560200) (lf 3244331) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819161239) (lf 136352864600136) (lf 12819161239) (lf 12819161239)) (lf 16174948557) (lf 59930565173323)) (node (node (lf 8191210140627843104918) (lf 3244381) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107757) (lf 9076798001593970114710) (lf 13503584176538449985582))) (node (node (node (lf 1417349) (lf 140754468831420) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 14228168788) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412670172896167501956) (lf 52232909938767)) (node (node (lf 702645114753925252) (lf 3211535) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226791) (lf 15704662122) (lf 12819226791) (lf 12819226791)) (lf 7315497035) (lf 1876069)) (node (node (lf 120409073901723) (lf 3522875) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825541145) (lf 138552827412566) (lf 3825541145) (lf 3825541145)) (lf 14295916691) (lf 131407411765419)) (node (node (lf 3422904355) (lf 3424615) (lf 3422904355) (lf 3422904355)) (lf 69823216705583) (lf 136903762026649) (lf 132507192074449)))) (node (node (node (node (lf 1335443) (lf 203416228479026) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 3473779) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 122610379350219)) (node (node (lf 1695919) (lf 140203773386943) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 1187975) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101424440460528091144) (lf 122610245099679)) (node (node (lf 18143619768329) (lf 3162395) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840803) (lf 139648178307096) (lf 3959840803) (lf 3959840803)) (lf 6376005711) (lf 1062977070777794724)) (node (node (lf 12684894365) (lf 3457353) (lf 12684894365) (lf 12684894365)) (node (lf 11584834533905444192282) (lf 138555109113976) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 121510599237781) (lf 132507057873101))) (node (node (node (lf 319495) (lf 25233924152) (lf 319495) (lf 319495)) (node (lf 11745435815) (lf 3441021) (lf 11745435815) (lf 11745435815)) (lf 15235375299) (lf 51133398294605)) (node (node (lf 1812127763) (lf 1157564759124410608) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 15301927012) (lf 11611234469) (lf 11611234469)) (lf 7969930299079227113608) (lf 14832836817)) (node (node (lf 119309428007063) (lf 3211559) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172407341076) (lf 125356808634426) (lf 11363464596172407341076) (lf 11363464596172407341076)) (lf 14966972615) (lf 136905372803273)) (node (node (lf 6375858207) (lf 3359063) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 1540282755446259734) (lf 8855504637150434525356))) (node (node (node (lf 630801) (lf 1153058409375531192) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 1187845) (lf 128104447402149) (lf 128104447402149)) (lf 125907571876035) (lf 121510733455517)) (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 12483436602) (lf 4228243499) (lf 4228243499)) (lf 129206375243971) (lf 6778806307)) (node (node (lf 50031738707987) (lf 3211569) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107989974287270054) (lf 119860995244116) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 5839167571) (lf 61030076801067)) (node (node (lf 10625473221738958618640) (lf 3277151) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100906021037) (lf 119311441764505) (lf 140203907735759))) (node (node (node (lf 1679533) (lf 1153060608667254972) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 14630821978) (lf 58827831877675) (lf 58827831877675)) (lf 47834058006599) (lf 69825364451359)) (node (node (lf 1237015) (lf 3326223) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 16644186232) (lf 1450033) (lf 1450033)) (lf 6241755205) (lf 59930162274341)) (node (node (lf 981886983952621714) (lf 3408193) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 16107913306) (lf 12416524441) (lf 12416524441)) (lf 14698569923) (lf 1071986469458493610)) (node (node (lf 11476967587) (lf 3359083) (lf 11476967587) (lf 11476967587)) (lf 12819325087) (lf 136903761928345) (lf 132507057856721))))) (node (node (node (node (node (lf 286727) (lf 141303419314353) (lf 286727) (lf 286727)) (node (lf 12013887651) (lf 3195245) (lf 12013887651) (lf 12013887651)) (lf 17114325151) (lf 52233044189211)) (node (node (lf 385055) (lf 210015244501054) (lf 385055) (lf 385055)) (node (lf 10994736881380318609451) (lf 1966085) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 98530627489893313900199942) (lf 14967070935)) (node (node (lf 10268893331) (lf 3227925) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849709) (lf 92369177608216) (lf 132503030849709) (lf 132503030849709)) (lf 14832738507) (lf 1603340847750348836)) (node (node (lf 6241361947) (lf 3391811) (lf 6241361947) (lf 6241361947)) (node (lf 1531963) (lf 16107995236) (lf 1531963) (lf 1531963)) (lf 51132995624981) (lf 59930565189709))) (node (node (node (lf 73733) (lf 1859763) (lf 73733) (lf 73733)) (node (lf 774711505958748292) (lf 3408249) (lf 774711505958748292) (lf 774711505958748292)) (lf 5033746499) (lf 122610245066955)) (node (node (lf 401425) (lf 1148553160883421374) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 12482723847) (lf 3288703019) (lf 3288703019)) (lf 128106595147973) (lf 9371950412022486253726)) (node (node (lf 10330428896601853558792) (lf 3522847) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824099) (lf 119858042454056) (lf 12550824099) (lf 12550824099)) (lf 6375989319) (lf 196819964149798)) (node (node (lf 8117414157133615939732) (lf 3342667) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 990910679573217428) (lf 139104127639757))) (node (node (node (lf 1630343) (lf 136905775456473) (lf 1630343) (lf 1630343)) (node (lf 31338833174565) (lf 3383707) (lf 31338833174565) (lf 31338833174565)) (lf 46734412128323) (lf 68725718556749)) (node (node (lf 10134659219) (lf 3227907) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 16643981319) (lf 15906250925) (lf 15906250925)) (lf 1663051) (lf 17248755873)) (node (node (lf 101715631349897) (lf 3408169) (lf 101715631349897) (lf 101715631349897)) (node (lf 1387141674337337364) (lf 139650460008506) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 1513254010252525584) (lf 1117024664621449384)) (node (node (lf 14966595743) (lf 3359067) (lf 14966595743) (lf 14966595743)) (lf 4094124077) (lf 135804653068487) (lf 8523735147))) (node (node (node (lf 630813) (lf 208915598639164) (lf 630813) (lf 630813)) (node (lf 97318121808009) (lf 11274616837) (lf 97318121808009) (lf 97318121808009)) (lf 125907840344261) (lf 14832803997)) (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 14362001425) (lf 11879702699) (lf 11879702699)) (lf 129207314768067) (lf 7181459491)) (node (node (lf 102815008792731) (lf 3473717) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (lf 5839151171) (lf 131407546245347)) (node (node (lf 1335331) (lf 3391845) (lf 1335331) (lf 1335331)) (lf 138551150084252) (lf 119311441666201) (lf 1144046262788374702)))) (node (node (node (node (lf 9518817198302440767492) (lf 8892402629997261095088) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2751766563) (lf 3162479) (lf 2751766563) (lf 2751766563)) (lf 4094042145) (lf 52232909905995)) (node (node (lf 1433745) (lf 141304358953199) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 16912449541) (lf 129204227498147) (lf 129204227498147)) (lf 927851487757353094) (lf 14967038159)) (node (node (lf 14429659287) (lf 3227927) (lf 14429659287) (lf 14429659287)) (node (lf 1080961229026328720) (lf 117657945423896) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15906513101) (lf 130307766132933)) (node (node (lf 6241361941) (lf 3227973) (lf 6241361941) (lf 6241361941)) (node (lf 34638576115739) (lf 16108044394) (lf 34638576115739) (lf 34638576115739)) (lf 1531274456545771540) (lf 68726792429645))) (node (node (node (lf 1122437) (lf 16712130775) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 3506553) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 999920078253867210)) (node (node (lf 1450129) (lf 141304358969585) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 14227767303) (lf 3288703013) (lf 3288703013)) (lf 128106595147913) (lf 14967087265)) (node (node (lf 101715094462613) (lf 3326241) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825623061) (lf 136350717116456) (lf 3825623061) (lf 3825623061)) (lf 14027448523) (lf 1612349146315407398)) (node (node (lf 4228128799) (lf 3342673) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 1761367) (lf 132507057823917))) (node (node (node (lf 79791760605864921497911300) (lf 141303956054201) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724719606218145828) (lf 3506559) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042054213) (lf 12839492372788570325020)) (node (node (lf 12013723795) (lf 3293443) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 17046683655) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175256455500821782594) (lf 1153043565163184288)) (node (node (lf 7969822190145161576596) (lf 3522857) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819308695) (lf 125357748158536) (lf 12819308695) (lf 12819308695)) (lf 16174948559) (lf 1925227)) (node (node (lf 12819095703) (lf 3539291) (lf 12819095703) (lf 12819095703)) (lf 499757) (lf 9076798002144061571222) (lf 69826438324271))) (node (node (node (lf 1417361) (lf 141304224522429) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 13422362629) (lf 128105521225897) (lf 128105521225897)) (lf 8412634141899923931268) (lf 139103053717661)) (node (node (lf 117108257235091) (lf 3293453) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 15301640209) (lf 11745452199) (lf 11745452199)) (lf 1679437) (lf 15772442819)) (node (node (lf 120409073885339) (lf 3391803) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825541145) (lf 128657222615126) (lf 3825541145) (lf 3825541145)) (lf 14430150867) (lf 130307900137643)) (node (node (lf 6644080675) (lf 3539301) (lf 6644080675) (lf 6644080675)) (lf 8523341883) (lf 14564368537) (lf 132507192107241)))) (node (node (node (node (lf 1204359) (lf 811091) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 3359091) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969645944864) (lf 12765561280206010400794)) (node (node (lf 1695879) (lf 141304358756543) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 139271) (lf 129205167055019) (lf 129205167055019)) (lf 1646665) (lf 17114587295)) (node (node (lf 7895918115861830975622) (lf 3424537) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483379) (lf 16107372568) (lf 483379) (lf 483379)) (lf 8707854109071898132676) (lf 1062977070778040484)) (node (node (lf 12684861595) (lf 3375433) (lf 12684861595) (lf 12684861595)) (node (lf 11584834534455804051482) (lf 16644964472) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 119311307530437) (lf 13429788191944442740780))) (node (node (node (lf 1105927) (lf 2023639) (lf 1105927) (lf 1105927)) (node (lf 10846892702916925472774) (lf 3375485) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 14161600707) (lf 990912328639266970)) (node (node (lf 1812111379) (lf 17249050873) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 14630469639) (lf 7315234853) (lf 7315234853)) (lf 128106595131529) (lf 17248805073)) (node (node (lf 119307817394327) (lf 3227941) (lf 119307817394327) (lf 119307817394327)) (node (lf 4094107685) (lf 116560715481146) (lf 4094107685) (lf 4094107685)) (lf 13893198023) (lf 136904835899593)) (node (node (lf 6375596059) (lf 3473749) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 1540282755446358086) (lf 139104127590573))) (node (node (node (lf 7379454313395251101828) (lf 1153058410315055288) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 1089543) (lf 97318121824421) (lf 97318121824421)) (lf 97926681115943859833552900) (lf 14832853149)) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 11274616849) (lf 4228259887) (lf 4228259887)) (lf 120410416455883) (lf 827491)) (node (node (lf 1269787) (lf 3260715) (lf 1269787) (lf 1269787)) (node (lf 16577454247) (lf 138551887888456) (lf 16577454247) (lf 16577454247)) (lf 16174948553) (lf 59930565173291)) (node (node (lf 1318945) (lf 3277149) (lf 1318945) (lf 1318945)) (lf 8389107741) (lf 14564384981) (lf 140203907735787))) (node (node (node (lf 1679493) (lf 140754468700348) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 14362001413) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630279) (lf 69825364451415)) (node (node (lf 954846693886673028) (lf 3244303) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16040452263) (lf 1966097) (lf 16040452263) (lf 16040452263)) (lf 5436448837) (lf 59930162520133)) (node (node (lf 120409073868947) (lf 3309887) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639529) (lf 139652339056726) (lf 8120639529) (lf 8120639529)) (lf 14698602707) (lf 129207851638955)) (node (node (lf 6644129827) (lf 3457383) (lf 6644129827) (lf 6644129827)) (lf 69823216705567) (lf 16711885001) (lf 132507192074417)))) (node (node (node (node (lf 1597587) (lf 2023651) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 3506547) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 122610379350171)) (node (node (lf 927837191354318982) (lf 1153061708850118878) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 10200743943) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1477220814650114056) (lf 140202699612367)) (node (node (lf 31338296188951) (lf 3195163) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959840787) (lf 102265856147496) (lf 3959840787) (lf 3959840787)) (lf 7449747535) (lf 7449894983)) (node (node (lf 14832378013) (lf 3490121) (lf 14832378013) (lf 14832378013)) (node (lf 105016045559987) (lf 139654620758136) (lf 105016045559987) (lf 105016045559987)) (lf 119311307415701) (lf 132507057873069))) (node (node (node (lf 581639) (lf 25233924152) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 3473789) (lf 11745419427) (lf 11745419427)) (lf 8338874188302428700867) (lf 68725718605909)) (node (node (lf 3422740499) (lf 3162371) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 15704342535) (lf 12684992683) (lf 12684992683)) (lf 8560226109437932765320) (lf 17248788697)) (node (node (lf 88520954912905) (lf 3227943) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387141674337452068) (lf 128655343566906) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 16040714439) (lf 136905372803241)) (node (node (lf 86441664369572614550798358) (lf 3408215) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 499771) (lf 12617996332616565440534) (lf 9298240007368015970476))) (node (node (node (lf 237573) (lf 2072701) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 1089553) (lf 128104984289447) (lf 128104984289447)) (lf 117111747289283) (lf 139103053766861)) (node (node (lf 1946329107) (lf 3383707) (lf 1946329107) (lf 1946329107)) (node (lf 7449468971) (lf 13422362641) (lf 7449468971) (lf 7449468971)) (lf 129207314784459) (lf 876643)) (node (node (lf 10404224882845128286226) (lf 3309873) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1107989974287270038) (lf 125358553464916) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 6107603027) (lf 13355938164705535475786)) (node (node (lf 10805829789) (lf 3318163) (lf 10805829789) (lf 10805829789)) (lf 139100906021021) (lf 14564384969) (lf 140203907735727))) (node (node (node (lf 918828892453732484) (lf 2089087) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831894059) (lf 15301640197) (lf 58827831894059) (lf 58827831894059)) (lf 5302198343) (lf 69825364418639)) (node (node (lf 47830433718291) (lf 3490067) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719401) (lf 16912449553) (lf 3288719401) (lf 3288719401)) (lf 7315497029) (lf 1603340847750594628)) (node (node (lf 1286173) (lf 3440961) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 136354072559706) (lf 16711622825) (lf 16711622825)) (lf 14698569875) (lf 1062978719843958954)) (node (node (lf 15235063971) (lf 3391851) (lf 15235063971) (lf 15235063971)) (lf 17114325179) (lf 9150562459341049888920) (lf 141303419347153))))) (node (node (node (node (node (lf 286739) (lf 132506789224625) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 3244397) (lf 15235113123) (lf 15235113123)) (lf 1144019321196232862) (lf 51133398278219)) (node (node (lf 647215) (lf 1720444884026638398) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 1966213) (lf 102816082665643) (lf 102816082665643)) (lf 118210990497987) (lf 14967070927)) (node (node (lf 118207768879251) (lf 3277077) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 102264782405656) (lf 132503030849705) (lf 132503030849705)) (lf 15906480331) (lf 130307766132963)) (node (node (lf 2214830101) (lf 3457347) (lf 2214830101) (lf 2214830101)) (node (lf 34638710399003) (lf 136354743648356) (lf 34638710399003) (lf 34638710399003)) (lf 46734814781461) (lf 59930565189677))) (node (node (node (lf 172037) (lf 1728691) (lf 172037) (lf 172037)) (node (lf 1026913085091496068) (lf 3424633) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 5570617411) (lf 122610245066907)) (node (node (lf 663569) (lf 141304359002361) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 12483354682) (lf 3020251173) (lf 3020251173)) (lf 110514274869385) (lf 14967087321)) (node (node (lf 10330428900450345598984) (lf 3178785) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550824083) (lf 125355600674856) (lf 12550824083) (lf 12550824083)) (lf 7449731143) (lf 1612349146315407398)) (node (node (lf 1302559) (lf 3359055) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 972894631594852500) (lf 139104127639725))) (node (node (node (lf 40134926082057) (lf 136905775456441) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 3408255) (lf 22542605918217) (lf 22542605918217)) (lf 55531042021443) (lf 68725718556701)) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 16644104312) (lf 12684992677) (lf 12684992677)) (lf 58829979623499) (lf 1153043565163249872)) (node (node (lf 119309428072601) (lf 3424553) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819308723) (lf 116561655005256) (lf 12819308723) (lf 12819308723)) (lf 114912858317001) (lf 1080992018976014504)) (node (node (lf 10671579287) (lf 3391835) (lf 10671579287) (lf 10671579287)) (lf 4094124061) (lf 122609976533143) (lf 7449960527))) (node (node (node (lf 630829) (lf 1711436585126035516) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 11275378728) (lf 128104984289445) (lf 128104984289445)) (lf 125908377215173) (lf 16980353229)) (node (node (lf 5704458261) (lf 3195149) (lf 5704458261) (lf 5704458261)) (node (lf 11879702695) (lf 14362484822) (lf 11879702695) (lf 11879702695)) (lf 981897982156300482) (lf 15772459235)) (node (node (lf 120407194837147) (lf 3506485) (lf 120407194837147) (lf 120407194837147)) (node (lf 466985) (lf 139652204838996) (lf 466985) (lf 466985)) (lf 5839151123) (lf 131407546245323)) (node (node (lf 2617548835) (lf 3424613) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 136903762043033) (lf 1080995317913600174)))) (node (node (node (node (lf 1204357) (lf 9445818464107209818288) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 3285391) (lf 55528088969251) (lf 55528088969251)) (lf 11806195463340117327904) (lf 52232909905947)) (node (node (lf 1695889) (lf 141304358953183) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 16912523388) (lf 129205167038635) (lf 129205167038635)) (lf 963880284776317062) (lf 17114587351)) (node (node (lf 10671546515) (lf 3277079) (lf 10671546515) (lf 10671546515)) (node (lf 1080961229026295952) (lf 119856968712216) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14832738501) (lf 130307766132901)) (node (node (lf 6241624093) (lf 3342661) (lf 6241624093) (lf 6241624093)) (node (lf 32439015923739) (lf 136355146301546) (lf 32439015923739) (lf 32439015923739)) (lf 1531270608053633044) (lf 68726792429613))) (node (node (node (lf 1220741) (lf 2040055) (lf 1220741) (lf 1220741)) (node (lf 2751782947) (lf 3539321) (lf 2751782947) (lf 2751782947)) (lf 14161584323) (lf 8191345281055680184474)) (node (node (lf 1712273) (lf 17249067257) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 14228185172) (lf 4094042157) (lf 4094042157)) (lf 119311039013061) (lf 14967054545)) (node (node (lf 119307280507029) (lf 3522851) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094058533) (lf 138549740404776) (lf 4094058533) (lf 4094058533)) (lf 14027448519) (lf 136905372803301)) (node (node (lf 6375612447) (lf 3375445) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 52232641470535) (lf 139104396091597))) (node (node (node (lf 110512261243017) (lf 136904835801273) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724715757726105608) (lf 3539327) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55531042086981) (lf 14832853205)) (node (node (lf 14161207443) (lf 3326211) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 17046757502) (lf 1433647) (lf 1433647)) (lf 12175328513094859710530) (lf 1153043564894748832)) (node (node (lf 7969822186296669536392) (lf 3162411) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16577405095) (lf 128656283091016) (lf 16577405095) (lf 16577405095)) (lf 14027432137) (lf 61030211084363)) (node (node (lf 14966579351) (lf 3178845) (lf 14966579351) (lf 14966579351)) (lf 499741) (lf 9076770979996205891734) (lf 8523735119))) (node (node (node (lf 1679505) (lf 139104127525053) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 13422862408) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670170696942895236) (lf 9298154428528259072156)) (node (node (lf 117108525670547) (lf 3326221) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 15302008932) (lf 12819226795) (lf 12819226795)) (lf 5167996997) (lf 15772442787)) (node (node (lf 102815008776339) (lf 3440955) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639529) (lf 16107880534) (lf 8120639529) (lf 8120639529)) (lf 14698586323) (lf 131407411962059)) (node (node (lf 2886000675) (lf 3359079) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 136903762026697) (lf 141303419363565)))) (node (node (node (node (lf 1335431) (lf 811059) (lf 1335431) (lf 1335431)) (node (lf 6778331173) (lf 3391859) (lf 6778331173) (lf 6778331173)) (lf 1441185969377509408) (lf 12765570287405265141786)) (node (node (lf 1433759) (lf 140204310388927) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 1187847) (lf 129205167022243) (lf 129205167022243)) (lf 40136939708425) (lf 122610245099727)) (node (node (lf 1253401) (lf 3473689) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 136349643374616) (lf 417827) (lf 417827)) (lf 1695823) (lf 1044961022799544484)) (node (node (lf 14832345243) (lf 3408201) (lf 14832345243) (lf 14832345243)) (node (lf 11584834534455803985946) (lf 16913399932) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 121510330785989) (lf 132507057873125))) (node (node (node (lf 73735) (lf 2039929) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 3391869) (lf 96218610196643) (lf 96218610196643)) (lf 15235342531) (lf 999919527894007962)) (node (node (lf 3422724115) (lf 17249050865) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 14630838362) (lf 7315365933) (lf 7315365933)) (lf 128107668971721) (lf 14966988961)) (node (node (lf 101715094462601) (lf 3309861) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825508373) (lf 117660227125306) (lf 3825508373) (lf 3825508373)) (lf 14966972619) (lf 136904835899561)) (node (node (lf 4228112407) (lf 3490133) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 1540282755446358038) (lf 9298240007368016167116))) (node (node (node (lf 237585) (lf 1121531562716496056) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 1106053) (lf 101716168335525) (lf 101716168335525)) (lf 112713432342723) (lf 121510733455565)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 11275477032) (lf 7449485359) (lf 7449485359)) (lf 129206509478091) (lf 7181475939)) (node (node (lf 50031738724379) (lf 3309867) (lf 50031738724379) (lf 50031738724379)) (node (lf 16577257623) (lf 139651399532616) (lf 16577257623) (lf 16577257623)) (lf 8855378520966094717072) (lf 59930564976683)) (node (node (lf 2214846489) (lf 3342685) (lf 2214846489) (lf 2214846489)) (lf 8389107757) (lf 119311441764553) (lf 132507192090831))) (node (node (node (lf 1417373) (lf 1153060608667254972) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 14362386518) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47833655337027) (lf 52232909938719)) (node (node (lf 954848892909928580) (lf 3260687) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040583343) (lf 1966225) (lf 16040583343) (lf 16040583343)) (lf 6241787981) (lf 59930162520101)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639513) (lf 125358956118106) (lf 8120639513) (lf 8120639513)) (lf 14430134467) (lf 1071986469458690250)) (node (node (lf 87650737709102135901454371) (lf 3506535) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11732696719070832476190) (lf 14564270233) (lf 141303419363537)))) (node (node (node (node (lf 1597603) (lf 2023635) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 3539315) (lf 125905424130211) (lf 125905424130211)) (lf 5033730115) (lf 121510733439179)) (node (node (lf 1187857) (lf 1153061708850118846) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 10201653272) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1477224663142154248) (lf 140202699612319)) (node (node (lf 31337759301641) (lf 3244315) (lf 31337759301641) (lf 31337759301641)) (node (lf 1532083) (lf 109962437656616) (lf 1532083) (lf 1532083)) (lf 5302214727) (lf 6644359207)) (node (node (lf 12684861589) (lf 3162443) (lf 12684861589) (lf 12684861589)) (node (lf 105016045559979) (lf 139654889193596) (lf 105016045559979) (lf 105016045559979)) (lf 121510330671253) (lf 139104127639781))) (node (node (node (lf 1122439) (lf 25233924152) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 3506557) (lf 783718705347707014) (lf 783718705347707014)) (lf 1613893) (lf 51133398294557)) (node (node (lf 5570224147) (lf 3187075) (lf 5570224147) (lf 5570224147)) (node (lf 15906218155) (lf 15704580202) (lf 15906218155) (lf 15906218155)) (lf 8560262138234951729288) (lf 17248788689)) (node (node (lf 101715631349909) (lf 3260711) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387141674337452052) (lf 16107651130) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 16040845519) (lf 132506789159081)) (node (node (lf 10805829787) (lf 3424599) (lf 10805829787) (lf 10805829787)) (lf 4094124077) (lf 119311441748119) (lf 9298226494919463764140))) (node (node (node (lf 368645) (lf 68726792364093) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 1187973) (lf 128105521160359) (lf 128105521160359)) (lf 125907840311491) (lf 139103053766813)) (node (node (lf 46731190509587) (lf 3178761) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243495) (lf 13422960712) (lf 4228243495) (lf 4228243495)) (lf 120410416439491) (lf 811075)) (node (node (lf 10404368998033204142098) (lf 3375413) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1107986675349635222) (lf 128657088397396) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 5704933443) (lf 13355938164705535475754)) (node (node (lf 10805829785) (lf 3342687) (lf 10805829785) (lf 10805829785)) (lf 103916332482716) (lf 16711885015) (lf 140203773485263))) (node (node (node (lf 253969) (lf 69826438225983) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 15301910628) (lf 58827831861283) (lf 58827831861283)) (lf 5839069255) (lf 69825364418591)) (node (node (lf 47830836387863) (lf 3522835) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288703017) (lf 16912621692) (lf 3288703017) (lf 3288703017)) (lf 7315628109) (lf 1603340847750594596)) (node (node (lf 2214830107) (lf 3522881) (lf 2214830107) (lf 2214830107)) (node (lf 16711622809) (lf 138553095848026) (lf 16711622809) (lf 16711622809)) (lf 8043744303020015894674) (lf 1071985919098699946)) (node (node (lf 11476983971) (lf 3441003) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 1794139) (lf 141303419347121))))))
set_option maxRecDepth 524288 in
private def p2305373 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd12465ca7511962a2402f811d036201740008a510206242c461891d02ba326c6508a649947176442a4ca18052009c01283150682327e4b088d3128a093a64ec82d0bbe22bc34786cf0b9a17442bb852f10a212a42464c338056009c6194c9b86fa20b42ef8855193322e45424c978bb232562b685ce9927234c4f848cb823a03ec4654c918ada175463fc68f0b99232e53a8835119631f2620cc41049d25ae34d85d29197206441e802b004e288c51288dd11a6290c4d8858f14e215b42ea85cd0ce21a3c63f405f823a06c407d805f12d6232a646c56f191930be615833c92d729941168c2f15120df4417835f06c20c4c18f83e714d20ef44b54c8b89ca18da4b5c05d14b200a40138003000229441a2895f11ba25ac4dd839305b208d449d893d1186231c48e88f502be30d40444c2f99160174001800114a20b7c11a893b118624740ae838d070e30ba645c22d18fa00ac0138819107e289446989b10b1e29c451188dd148627bc4dd881702aa264c645881f10662a44647c8850ce219d453c8c8d8c9e18c2645c31300ba29640008a5106c60c54534815d07fa247454888c3110623cc644c7d1011125a646d8968990f1a8c3ee809c990b26c44698c83944a20f249fcc611079232e02f811d03620174001800114a2040c485890f1186232c48e893f02ba08d416f82d9062a312c4af88dd12d632061de839298ff22145484c7d8052009c41f8a25147225841a04c7b91b226da63cc70118ef163c63ac9e9142626d2639c9b718e327844b34c6f932e31b651c89b098d71b541a0870118d32f7c4b24c678f9e220a632c84118c7220c630ca2318bf29145214c5d8e46316e60f8a2298b31a642e94c5788fa1c8a629c6d50e0131164cd8a1314552fee43a83b710e619a42898bfa984f17ac428433b944224f202fc05f045a04740d880fb00ba29640148025000229446138a89105e0cec1298943128a23744698a4312c2312c534815d063e310c48e83630a2e230c1f383fd11e62a4404482e111050cee116840b05a6017452c800114a2311404488f3118624740ae8315081a0cec626c393188f23744b54c45905e145c6218c4714d1310e18f8c5306c5309e08e8029004a3114626811d03aa06c40aa80fb14b6294c02e8a59000229441698c4314d2057418f891d118623cc48588410112288c28b88dd137627bc61a8c2714f22a0462983b9052a027434581d298a7296c52983fb07f20272621c2d3189a017c08b8a5314b6008c1208051023a06c4030805d14b200ac0148027004a00045288c53011223c447988bf118626a448e884102be288c5128a2b0ac6237446988d712d626c44f2899b081610341c98a850a8a205c250858f0e0229b45388a7d0aaa17a46214c558626206a629c40b081a210451188dd12d626ec4f78393102e20644c94c5191ba313e511883e989b017c08e81b100ba00a4012800114a2040c48588c3123a0574625896111a62514623825298970c54624c029004e0d02623c315081a0cec46e840b12d610341c94c4584a631064a488d71881310e398846709853106515883e987f28b461ec49d185323644ce4c258f3e21ca4c9c4830b6a14a43914955937e0e3e5148a48871728844c9405f83620b64612838b071e047402f805d14b2000c0008a5112aa057c6148a750ac60cec46e89bb142a30d404488f3118625441418c3b8dba206a61cca6d08fe127261ac5630ce6120c2da433b8052009c4af833a98530b6407d805f14b200a40138003000229442d688350206242c48688c3118e254447a828301121b743e38c2f15120cec4af896112ce237446988d913de265c4db8c35185229b261ac5e3186a30de23a8722986b00ac0138c310b9e29c42ac858e986715742c74c318ada175c2e74c2f8052009c19d8c2b907e2fae5f58960985300ac0128c2892ab0b6402f8a590006294448e89211186232c479890b12aa02246158282985b22e44284c2b823a00a4013833b12be23744f78c269853127428c84a0984f0004528810309061b743e38722984b017c02e8003000205741408c239242283c4aa4c21862a0f2419e4c1f948a27ba60ec44d0e01306e36a86fe983320ac4578c178bf2215260ac55d10352fde2828bf6982715b42ec85cc98231c5c38a85110f5a01f2607c7170e2a14442354c038a7a300a606c2970efd302e36b87830eb9302636b878317621d74603ca35180b29144fd4c0385ee0272600c82b115a22725ffc6d70ec52ff62838bfb857e01f25fcc29107712fde283887097eb209c1d2863097e710041ff809c97e31bac4144bef8fb622a444e4bed93ca2fae51c8a2497d3284c4fa4be7867a2f96105871897c705d43184be18dfa2f7e46b89e897bb039c5edc5b70b1a2f665e989ba97af1a7c34e809c97ab234c4d8858c97a723744d74bbb801a08645dd4bd18cba01f25e7c3dd0f492f363bc877f0596141c03e4bcb8fc21f7c04e4bc991e6239e03488c311cd2f1e45f80e1178b22f40064bc38dda13943be4bc18dda1bbc0104bbf81d22ef60068bbb80d222f451888e4977326ec5dbc8dd176b288c41c47a58f4e1e9403e4bb389c61a743164bb187a2218a5d7c00d0112230451988f2975b23cc0444bab90c22ea646a8a3a974f206c41d8a15148a288a5d2c431085a1dda5d1c10d0b9d2e860bb800f00f9) (ReplayFast.packedGroup 6 0x356643a88730cda017a6abc50d0a121c4a6aac5750ada19ba6a9cbf709cd3546289807d0cd21efa6a7c50f08d535362ef8b6a9a9717d42ef8b489a93143c2384d47815602bc57385df0d9d351602080450ba62aca6a1c36d1a83011c0944bd18cbe2f424fdc867146a23744fd8a150eba183440d4d3f8bee1b3a64ac5db192934f61b5883c9a772fb441c4d3990260bac4044d3784720d7a69ac82706b934ce2c789b11a63234c697ca25107134b666488389337284c4cd4d2b9336235c694ca2b1071349e3c087129a4b1ae40a84d238cc6348623385aa9a3f2a043c18a7c9a3b20f465d8d1b98da289268cc2c700f9242e48587229a2f31b42c94d15845a0d7a689c8dd137616d2688cc5f146932665448c99105e0004530837f182d343e3ea8c00993332645444d0d91a625846104d0b92aa16d24dfca29137d34265ec85b49a0f29144dd494b983e278a000c00115120ddc4a54d058dba33e623f8722929700045448029004e20f451288d312c227941a0834518960c4c40b83bb07a229a4546894b116e2a12673c6e71051337e37387970e2930e628d8ce693b328c44ec48fb93be234604488d111f500061b4800097f720bc42a499d87920e5248bccff110123664f78a45132900060008c99122e00a401385eb14e232ec4da89b711ae23644f48967068a0d041dd83d1077a0c4c40b8a8d14d2252e52d802b0052008c5fd887310ea065c3c0851300fa1c0c3da8a7c922f245c0ea882f005600a4013802510aa214467a837d14da299461c8253128a252c46988d912c226c44ce834509420f442a18a8d0da218e4331859314e130e60148027081a0d1454289650e5e235c53e89e919ad245e01280270252245c46b899b005633d461c4cdd904a1de2669c57519b9324666b8a7c80030da453a85df0001102640c858e800303ec0008a75193210245388cf514da20b466f802b004e00944d789b111ba234c4e28913132e04a424e84a103aa11d42a185d10b9e1b4433886850ab218e467c4409905a00a401380250ada304c2e786711a0a235c48b8965025232445488cd308120d12682c82d0ada173c23a802b004a266c24e8cf514d9334e23a802b004a33d46694cdf8056009c66f4d0388561232680c7ab00f9253646d894c928f28a44a34cff98be278a67ec7cf110133ee676886499f3184c53c4cf798ee307266bc02b0052314a1c3c4670e25017e3d78cd68003017c1c3800099db2ea44b1438787ce05541b48ced07760e1c5348c3d863e0eca485cc3d13ed06c65d489b2800306c402f80011215294636a872292231b54394400186d233b40008a9102aa0eec02e83bd14d1017618f83fd0765000601280270252244446e8a43122a23544be841700ba29640008a51110a220c33e867505ae32f267ac82f10a21cec5424cf3910633c65db8a4299db00a4013802502520d146728912990f227c64388a0921701740d8800114a2040c48588c3123a057402f8cec99df0bcc04e4ced86d2009c01281291226234c4b08c4a99d733944bd4ce991b228b441e4ce78a3a2202672ca3912c1338e3388ce1927e220266fc58f1866156453c8cdd8d0a173266dc99719b328e44f24cd78f6201f266aca2d1233278448c4cd3910a29b461e8a4c99a320b46094ccf871e220a666c73b10a11cb63e2872c9997118c2d04cc991aa289a48dca311235331e5138a2912f933164be8cc391aa289c41d4cc18c720eec43a4cbd8112057c4798c9b94662472647c11d12bd31f61f388cb907a102e6308884849716d42938880823b2374030ca431109017e465805f023a03ec030840b08120f9c0148027004a31f441e8a89105e0d144b08c8f11a622bc4a28a9104960fb45328a6906fa0c7c1ae4c7d8052009c64d40619196017c08e81550052009c0308a8918fa2a3464c8c8f07a20d1265dc02b004e32e263ec029004e22d465d8341068a0c4c18a83bb14d22fee52d802317f50186030805f023a296c5298029004e31f454883fd1066100c2028a69013a32f454683c3194132fe2a6880e997b1a4c455889d0f861f7c540883d0dba2f2e5158be90e4916c6234807c80c3232c07d8155023a017c5e58a910362018402e8a59005600a40138a5118fa2a2465e8a8d07a20d144af896112c6259c46e88d311aa2364521897b147626dc4418885082221942d8867d0cea0b5c2c780890c9223c451889ce997b00a40138cbb068a0d041dd83bd06260ecc5344cbb916a323e417802b004e259c46c89b7191e29941be88550bd629c465cc55b0b1d323e4b088d3128a00a4012824e98fb232c08e81550056009c41e8a23144a23744698a43136222142d886750b1e29e4538856f191d310e1e188649293235c4a44bcb98fa2a24457883314b6294c450889f0d121a4c34a8a79013a2f2c2b182f515020d8c62186dd062629a46258cb7903632c64af8a45142931f6658883314b6294c450889f0d261a5404e82f506c60c4c63e4cb18052009c455883d151a28944698961196229a418f8cb5876632ce1dd8344996300a46104caf8d2e138c31b4cad8f6a01f2652c8311921232e4658ca514ea075407d8a53195a32745484cad836201740008a5107da0574081891d1466242a652c8cb151204746524cab907e2194654ca25194f28e451b4ca58052009c2048ca1907a326e51288d312c2)) (q (ReplayFast.packedGroup 6 0x26ec4f4882f06fa2b5c4288e0d0b69383e10b83449c1b11d405780a908fe2b7c39a84bb15de10fc6c7c21718a52f761bf8ad297b703ec5718ae70ab619c431c80ab01522f7457d85b717b626ec06b80e711ba2b4c5118d8e97bb2b8c31c867101f62b9c2ad8e0d17ba2b4a706c0ab015201ac52f810506fe03dc0a94d8f9b1e054a705c379107d2f6e2ad8bda9c13341c5114e07811601ac6ffc0d302f133de2db8ce999d2270a62ac0af015a1f543cc880e917f2bcc36b8727117e33dc37f89e311ba28544f78dff10561bcc05780ad015201bc52f88ad10221f0c391847508fe2b7c2f784bd15c611c4217855b086231544144cf799ee2bda702c44d0b1522fe45f8dff96061c9c57986d70bea17ac56f8ae31bfe307245fcda915e61b5c39388bf15fe1e0c37f89e911ae26d442480af015617ac571855b089a162c6fec6390c7a2bac6fcc6890d9937d639d8df915bd22fe3938af30dae37d457b873b15be307445f4df593c62374702873b15be37d42ac855b0ac62b8c6fe8aea9c0b27a446b89b510921bcc037806d0f7621c431c85f50bd62b7c571844d1c07156c2c54e018f861c8a6ffc9e311ba27bc6ea4dfd905617cc5698adf0b361c9c3798af3011601bc036806b14be22b46fe87bf0cb216a443a846d085a10c400e863510520e940bb4dfd8dae02bc0568813101e1cf43e18ad7008e11fc39189ef11ba26544f1849d0dfe10fc3c185a90cb22bfa6fac47f115a20ac57986d7137627bc2da87230ce21f0c44e4d6f86fa0d7a67bc7831ade22cc57f459b95e61c9c2cd8ad30bda2b8c06b86d70bc217dc5738adf0ab6113467b4d319a7630722cdc0d70e4e166c6fa8d3115f537ee2ad858c9a632bcc36b87271a6137e6037806d0de61efc57986d7015e02b44078df78f8633e26facaf30dae37ce69d86fe9be321045f686fe9bdf156c5d34ded8ca621d2698c5df1a622b9a6f5c83d144637a646e8a431bcf1f144404de58e4e2bcc6f1c6d70dfd166e579878315fe2bdc45b859a9b2713a431b459b8b361e04579878315fe2bdc6f080af015a023c0468d929bc322a44394c59906231626efc8b7101d376e45488708b37166c57d83bb01ae1c9c1b88ca09b5f36042268c768b37045c0358a5f0b362b9c2ec80f88b370eec08b806b14be36bc6ed878115ee368c2cd80f89bbb1bc44144ddb81ae1c9c57986d71a6125fe527841311b7236c4bf4dd993c61bfa6ebc471092612f26eac47f1b9b1f143914daf8e4e2bcc36b8aff0f0636ac51d88d513ce1bfa698c5f50bd62b7c571855b089a31dc381472784161c9c57d8dcd1a6236ba6e9c8b9101d37460d888669b9b1c9c6e68afa9b9f2ea46d54dcd842e372e1be8ad697a7157460a858f17a62852698c0ad015209dc39e8af697532ea44f347279a621c9a6e4c47f0e51371e3e287249b8b158c6ba4dc3848610426e0c44b0df936fe2b28bc49b7b17a456f4db78ace36da6ddc7811b7322dc4384db7863a206a6dac8b710f536ce2af8561177936c636b8785089e1bf2393c7271b5f085c56b4d6f815e02b43c08d6e9b5b11fc2dc4dab8f06218a6d4c5f515bd369e54b8a5b013e036c0728bbc9b4b20ac4144da3916621c265cc5e30bb22b7c2268ae2892f125c0924bc983b2038c091493d801a24ec460ca331181230e5e480888e4f1c9c57b48bf8bd62b8a393ca3704162bcc36b8727117e213457d8839144623744f78a430422230c58187c504822a5c05680a9013e1c94391822d04e21cfc56f847d1102220c16f81bb118f022447a88c7127a08d24b0c7630ebe13cc26648c391522bfc3c18bb0917f1b5c05680a904de09dc116884915f620e451188dd13de1c943e288b116051c9e1058af30dae02bc05680a9011e023439387810f061e1c3c286fb101e204c57f87c30fd61cf439f8afb10e621c445f826f045a230a45fc3bb15f62b7c4d88a1712c21b5c1b2825f107e288c46e89ef0e4a1c8c0f3847f08f22b9c65c86590bb62bac56988bf103636861898831062a2b6c1fe83630b82228245fca9714b6027c40c856b001a22f445f88e500d23676071833e997318e4571858b0aba194c5754bb781ce32e2393c9e504162bcc36b86fd1b3a2bec1b5872691871c945db89ee8e4f2bcc36b820b087e1c9c56f844d15c6367457d883f144623744f784431b46230c6d0872891871f1458187c90f86079c120896d12c22a5c52d8833046a227c49d83e707fa230c56d88c1062a0ef41ca800d016a0cfa6d1c7231b4311fc2ea8ae69b3f20d42e94d9d815a02a439e837d04ed1c9e05780ad01521cfc4088271097a09dc3e1822d08ea0d9439389ef11ba288c41f837d15f5366e13887c3045a1c926ccc36b062a0ef419e4d97862a2b6a6cac20b0f02306a6c9c7eb101d364647280689b1f0d9441f4d8d87a2362e6b188649b1332a441e4bab9756289a6c3c83915f536162ad8d8381ce16326c0c44d0df935fe69d86fc9afb0dc441e4d7b87ce0ec25e2c8bf178935e641c8a231aef23744dd8d7588fe16d26b9c78310c135c641c80e71adb35b45164d6f90262bda51fca3f1adb31ec2c64d6b87a221926b4c0e7067d359e5d589e69acb21846b1cd31146d358622686fd18ea162a657c575195d357e63486fe910f0fb44434d5d9462267a1f1c42d0a0611c21f0c3e300ee0f826adc56f0c61) (ReplayFast.packedGroup 6 0x1b3c57f86391c0e39ae4698a469c6f0f9c1f68e369c0f21f4046808b00da01ac047806f110a22041f383ed0f862b6c18f83b1076605e4703801b003a0a6c27386e70eee20a43cb882f117539a605d88d5015e02ac6dbcdb715ed38d621f8d1a871b19d42b18a25144e288c51c8a29148a271c524838c942b0f9c045806b07da2b6c41a831f076605e470380cb0b990e3650a8613110a0c4c0aa83e7071a38d2733c0af01561b3a732c4750b69386645a86ce9a3720e468d858a9c2320c42e443878e620e1a6dbc8b70d9d369e3d480af015a22cc397881293eb15b42e440bb95d6235435e80bb15ce351c2ea85e113ea2b8a638c9b718e20cfa62ec3ed1105290e418889c93eb2b4c2ae8afb0c7235c24d8c7c311eb11fc52846739a16220205dc0bb15f617ac2fa8adf0bf22b4c5718aeb0ac618e43398b030cea23ce0738e108ce71af405d8afb0bd6235441588a10bf22b4c571867307fa2b6a2bfc01b003e15fa339c639077f039c6fd89b713c2259c1b483bd062a0cfa05dcaeb0ac61af446a806b00de18e405d86750ce619dc58188f315c619bc419889d11420f9c1fe836b15b61f0c54b809f14b620f45128a2b144e28e45098a291362285c4fa897d1bf6162c5218aef0daa11342278447103636dc3928adf063617dc0068ad3118a369c51083bf11ea1044169808894870234036806b011e290c3f3879f07be21ca521c0af015a0e243d48adf0e62204a4ddc5f715bd247647a808891e718e43318d8d15fd1d66419889c87131f0c72a847f0307317441c40bb95d6158c35e8a97013e18e40c18b0306d620f45128a27144628e45148a451362271c50b8a49137618443098881110a16d42db82e30a4e06dc21280bb011223cc519891d13420e24571866315fe290c57b43899bf6162c0c084ef02ba133c1c687591035060e575856300d601bc0c183890cde17b44cfc37715a50e261b280ab015218e43318ae306ee2b4c41c8a25144628e452289b1137637ec2db80d701f605220c1caeb0ac618e441e8a25144628e452289b1137616d40c1866315c637ec1c485f71c310e2657180e715a5060e5758563144629144dd85b70b6a289451c8a17138e28dc54b809f14b618e457f886110ca184430984f30776060c15b851f084a055405d806911ca01745188adb117a267c1c4800d099e1b9440d4e6388fe39862da89c11cbf284c4fa87229cbb39044204e5b8e662b5a72bc7c51c711dc61fe87709c8b00740ba8d928ee322c43b84c07906620a23b8c8330ee121b6603875e8ee321b446a808d011601b403588a5063e0ec41d98e4502f2381c00d87711051391631081751c8a20a2728cd891ad5391e22c874290db21b4036806b07c93916047808d1536297c5e087e69beb20c42e647718ee20a6a46ac8d515ed237631c886491af18e46b548d58d562352469c8d3146e35aa46ace4515fe39447238ae711ae18e405780ad1cae2bec72d872f0e7a2bbc56b8e5d10ca28d451d88dd11aa27bc4f38df50faa203c3c08bda9cbb39141e88afe9cb720cc6134e5795fe02bc0568e5d0f861f5472a8af31cae396c4094e5d815e02b44078e5b90721e045d54e579072288c51288dd11a627bc51b872310c211fc72b4e5995e61f544074e578f062b7c3988aee9cab1f5436e8af29ca71cc436a8aee9ca3391c46b808f0116193c3524ca3905a328a521c0af015a20ec5118a2511ba234c5218a37110221843e18781101d392e60f8a349c8f391c57d8e4b1071393e68888649c9b34444404e4b95ee1a3c7228aff160619c431c80af015a288c51288dd11a6290c51b888110c21f0c3c086ab101d39265d5883a9c8f20d446b85d91c8e1aac42a4e4791ae176441a868f1606391457f86710c720df456b83d110ca28d451d88dd11aa290c4f388810f862bdc45c80af015a2144407872f0f022f6c5774e458cc6235a4f2c9e5183530363778c0c9c870c7c1d84e0188ea3802720c0ab01520d941bb8ad3021a176c0a84e3f821a325271ece1d10512f6e10b8c1a91af2f6c34788d69c77085c380406191ba0f9c0304e3999e2220271bcc3d15b538d61d98ada9c671f0c4404e3193e62354717ca491101372e3c086fc989f178c42b4bdd81ce0d0246bcbdb15c618e435386ab0d0a2bac2ae8c4f15f620b442a88511c5e372c57786d5042e2bdc39d8adf089a30744f488d7136a16440738bdc9927324c50b4e2f8e5e2bda716ca491c5728a44f94e29842e0cf46348c1c989f313c5814e2781ce35b66b6883e9c4b02ac054836506e2389250ac9c5142a290c308881b1102131436987590f86388e3bb8af2989f2f6c3428aeb15c615743558e230ce218e405780ad06d6313c46e89c51486184c440888502aa1f0c1f383ed15b60c7c1d9886f101e2bda712cad3021a0542711cbdb00de01ac342866e9c430ef41ca4e1f91ba285440d4e1d803600743784e0d937a28e450b4bd98ab611fc22685b517b2162a6ebc0af0152023c54d806f14be375a5edcae315ce156c3388639015e02a43538bdb1c1a2bec70b883d1446289446e88d3137626c42da858b08ea10fc70dc4bb1c3311fc56f4e17815602a41b2837702a22b4a706c6ab1c1a2fea70ac3e71109384e1dd88649c1b2b9c57186710c721aac7068bdc9c2311fc684cd091bf538362ad80e71bf626bc4da88dd11ae))) (q (q (ReplayFast.packedGroup 6 0x2e8438189e90f0221c46f0863910de3b346588ea715562adc557844d0aba162c4dbc9b7182a278450e49e9905a3b1c4568ba10e0627a47028ecd8fba0ffc44f4e059962381475349e9905a22b44f48ecb8e7a3b261be88529d8f1a845f74e058daa381275dc3070fba20424f4cccd0bb222b45d0886f1bc21e0443a86390e0620b47628ebb17de32c44f44ec58fba3b0e201889e9d771a8c35086d519620274702caab156e252c5574ccd915a2e844378de10f521e6443a86390e0620b4428873d0fda290c44f86990d421a8c65c8403013a2aac55b8aa3157e2aec55782170dba157475e49e98daa27a265cc56d1ab2315601780330b4d27a662a8cb9042e1bfc4f48a13136a0ef459a8b33167232762ae8e04974320b42f18ccc90df2e844378ebb105a22b43818da30fb61f7465887d507763b0c03982c7193a006455f86dd192e2aec3978bd710a216646a74c9d905a027435188a10386073464e4c97905a01040228aab192e2a8a761cba103460f7a75fc2171d7b113474e4bd78e5e1c6a5d0c82d115a1c0c6d187db0fba32c42d68ddb05961ea43d787ed10a621441b285e717ae1a642ba88a10c6207240ca8ba09d7720b4456873d1d6b177c4284ea58aea18c2658c313062a3ad25ebc83710ba2f5c3ea83bb1d4a2ddc5888b8301ce1b7460a8cb1067d368e456868f1485325e1b38e29192e2aba65ccc5506ce3aca62ac6d5163e2c944a58b2097c315b42ec85a4929711345f08c148e0722b42d6806b00da351c43a83df115a16b46a388750776376c3c08da715de315457986d7105a368c3f6885310a20d942ec85e70bc632e43938ae315a62b7c38180e7129627b44b4833e9b4722b46d0c3fd113d252e18a8817062620b43e187db0fba3ad46a38da31b4e36843c08aef045a11344a587249d6b3ad4753804100863a62753c09d17e63a9a75acaa71d693a9e35188a09d4b22a46ed87ed10a60d9442887810daa0eec6a5844d1c521bf44f48a1312ca0cfc073837d16092f5e3ed87dd1d4a2f5c7538ebb1bb63aa475f87ed1d7a21442ec8a7700be0f7459b831510a60d943c083bb1d660df45914eb3842e3acc5ed4ebf9d7a2b1c5b8809d0ada169475f85a89d832b1c04e4ebf8122175c3518d03114207342e94ebd905620c45b84ebb8fba1f6c5ac8aaf10623ad604e86a31d5b10144504bd78faa3a9c36a87dd0fb61f0c7568b5f155e29cc5708aad14e202746ed81a70f021ebc02f817d07ba065459a831517ae2d6c2b18eb497af2f5c75bc6310c6610e42744ead8faa1b543ed8ead1bb63aa43d7856f0b5200cc757805f1d63065431a4ead8f861f543ed8ddb1d5a3aa43ee8eb10b5617ac75b4eb9862a324e23f881b19261c8a75bc781158e2a2c57c8ac515122e3c5be809d00be069c0be83dd16820c5475ac81b1436285c5098a39140226f43ae875f186a131c13d8eb69d631f0c3ea87db1bb63ab475487ed0f023a943ee843f0066017c0be83dd1d623ad42d2881f10a22b1c57c8ac515122e3c5be8b41013a0c540d3881b1436284c4f48a010e061d743af82190992131c75bc27d118523c651888f09d6b10fc75a8be197c2286a75aceb70bde3ad45a04eb796663ad618a881a9d6731a419e4ead9d521ebc3c085590ac616a421f803300be3abc2d281950c6a3ab4758c47f1d553abe21684e89d5b2df42f78b4a9d571c8c4a5c94b0df93aa6017819f00bd3a9e7528b8716ba20ac6ed87ed184d383640d8e0d0b693a9645488ad17353a8e01780330b5128365188a0c9d43022408088f7141e243a4f2ca3913c93a7e18a833c9d3b162c74dcc750e013a661fe83629d1f229c7474e8b871a3a2a74bc82b115a214274ac78110c13a2e05d864f1d153a4e56d8e918c72310a70dc0af015211d470d4e8b95fe351c46a863915c639b42ad8e8a9d1f20ac44e4e8d863e0d8a745c0af01561b3c2fc8ad31d13360c4d9c9b314523a1e51d8d6a9cfb28a44d949e79452279a1a6c34d10a9245651489149cbf397c5254d479cfa2bec46a8e6d1a8d26665148998978302340368a5f15362f02742c01d0196364a741c77507712f061038bc1053539f605d86531cf93a06045806b063e39fe19181769cfb2bfc73dc6391b1939e61e8833e9cef0c7c4144e758f861de2739c3e7110536de06583b2871b194c05dc8d5015e02ac035806f01760e346db866e991322dc57b438d8cc60e32628cbe91381289e05780a91536023c26084c308b2124a4f7cc5113dd2856630888091cb1f14579438f903622041c78a18871b02ec46a80af01561b3c1c68af70ee322e41b58afa871b235405780bb01561b3c5758aff0c721dc45738e6d15f620ec5128af7147222c451b8b0310c221943c083bb07191dc646a80af017602ac3678e6f11aa02ec3b88aef15fe18e405780ab0d9e2bac54b809f14b620ec5128a2715ee28e451488b1146e2924581886110ca1e3c3c683bb07aa01a44728a31142a23c444188850a5219ec6444e699b12310a3b8c0bb1cd22bfc3b888d50c7239cc57d8e251ca139ce05780ab1cda1b3a703c7c311051dc646a80af017602ac73486cf15fe18e47038b03115e1dc457d8adb1ce3358c6214e0791aa02bc05d80ab1cd21b3c31c8e0707762bfc4328a3b1452289c41c8e6f95f639b645c8af69c0f2b9c575867511aa02bc05d80ab1cd2) (ReplayFast.packedGroup 6 0x308254dc37f16212a662b784e509ba186c23685a0951f0c541b38a7b842e0cf252fc4e50879295e2f78a538e6a215a522c777057e1dfa51cc2bb044928ce5d286e708d2139c3bb4a31842a306a010ca870041287e53b8a1e943b29cc50e4a1b951e286a50cca8b1431284e5498a12941f2a0c5074a0594de28124f4ca6313d1278653f89e093bb299c4ee49d194d627424e5ca7b1395027652f809c938f297c4e349c594ba271201fc02d007d00d652a803492ef008c4bb4a2980623baa510c2e51e650156016805480a300b40284053805a014a025c0a1009501260508048809b0284026404b806e012a024c0370091013601b804c813b295c04e40198032027200bc0170139005600a809c80432b0c0104a1f9566008250ecaaf0041286e565802094332b1c0104a13959e0082507cabf00412816555802093d32a7c01049e1957600824eecaa300412746553802093972adc01049c7953600824e2ca990041024e0498020812302440104045808a0082021c043004100fe01f8020806b00d4010497794a6008204ac09500410106020802080d325dc034400d92ee0032496c977125902264ee8088919b277446649a393ba268a475ca0f11d5233e50788ce9193283c46448c59442231249aca2112692436510890c920b288448248e39442238a4e1ca331409269e51989d0934328cc4d0495194662542499ca331265240e5198902929f28c44a74939946224e2484ca311211248e5148922930f28e44f448fd947223f24c2ca39138d25b651c896c8a57291429548f9948a23e24c0ca45138907de4c081f6837b26040de40c39302030a4b9c98112e523be4f088ee930727844e5492f93c2270a214ca130851206e50f881a924b287440d49239432206a47fca1b103514ae4d3852a8853261c21448fd930a10a247cc983085107de49781f6837b24940de48f7924606f2061c8ff018523be47e80c2811323e404448eb91ee0222034c8ef00d123a64748068919f23ac034400d919e0032466c8cd00192326464800c918b2314006494b8dae252a755c6d51d5538f60688e3c9d0b15f47424e458afa391245ec029117932c636a8cb09e331b9c78c4bc986d22f22396c6dd0e590c06052830083b7028c0ed40eb804e03aa10dc0290435040e01c8102820300e40804235807608d2242c03d0909114e015845288a300ac228404b804a012a024c025009115160538544809b00940264eeb85763baa1b0c82d06c13cce0568f329a0701146814d4f8066353a6a4c0331a91124e0228492891f01142474491808a1242246c045091911be019846e80ab00fc02a4557815e155a079c02f01e503d601780f481ef00bc07b430b815a0c2a187c0ad061d0c46056831083c702ac0f14051807e0142029c03f00a5300e0228c02822b010408a446b806611aa07cc02f01f10c36056830c845700c4115423f808608fa238c03308e111b6019846c88e700cc2394229806208a2113c031044d089601882249ddb00bc7764eaf8a063aba1f1c03307c524c639b8856917b1b5436f86e1001a086c45e8a3112613cce15c830c9e6301ec1f24f2f89c618b2796c4e30ef930ee1f38cf2942f28e450b8c3a9e57138c3bb4f298a7e14c44084f27901614cc4094f25809e1302791c4e30a8128065098a00946f28dc41e4f21809e054a78fc33d12c728a44b14f1d8cea2d6a4feca3913f93c6e415889e9e331e843bb85030e2528de51b8a249e2f072c1d94f158ac62d62789c79b0f3a01f2788c7a510e53c3e14783b09e1b063443248f191e20222785c4d70eed3c2615f829a9d8f11fc7634f0790621a3c4504455893e128420e84549e0b038c1ec833e9e07063419f48ed80d227744764f018cea3bfe2b185b49dfb205437e4efb83421b2277cc82707653bde41588529deb11d42e44ef38daa2d72460c8c100193bc631c862c99bb33741d8498d94422632777c3bb0761262e519898a9ddb031c0c980f69dd707ec1144201840207fc1d84ee99a22218a773c3bb146f28e451b88629dcb17ec42b4ee38f862292770c2ed0771216641687410bc6216276fc29707613b763388e388b97207c2e54edb905a215a76cc45b0e2536de1938db69daf1a644524c4f905a313a763cec70e453b5639b8852989f1d046274ed38e82215a768c6dd16bd3b3e2b18b5a9d8f20542dc4ea788ca1c4a680c3b9076206545e647b98f5a34023dbc7b700f61ee271ec0d31c79381672587249bff01e403b87ba9b4715bc32c88751ab6304e31682cb032a2fdc03e4361839a0744609435986c220841ac4d6188fe20e470485ba9a8b19fc4424ccf902e397c44149f3999e27ca677c31f10520ec41db83fb1bfd336e336866b00f93336333866900f932e603c807b07bd32c641d8c5b0e51321e1e18b3c981f303c60ac0330e2d2fce36a8d6093d3285c40d49b7843e1c52485c047121521be66d849c8e0720b476388ad0e0616b443786990aea228444e8d450fba101404e486f915a20b44f4886f15761cbc75a486f905a3b1c38188ad190e30544f4882d1d8e22b45d0870317e6333443785d90bce21d46f086390f522ddc5c18b3b16ba2c442ae86dd062a039c4db858c992f010c6774c158faa368a4f4c82d1d8e22b45d087030daa27a42ec88511972333439e83bb1d9a32c464b8ea693d31b544168ec7115a)) (q (ReplayFast.packedGroup 6 0x2652867c563130d3b6e2f38edaa19b156c2da50cb88fe2dca864cf3d0c69431e2f79054a18b14d427450afa15e18b2861c7970e25430651c877ca17f03a46fd50bd8afa0c8c4144e3f906a38fa85dcb8f0dae2e1a85cc321216f1bbc4144bf186422fc285ac7c5172142ce023849ca163072c06a50af839618d2856c4c50eed42ae11e835aa153064c06380f29e070c547814d35906a043469a9018997b0c5419f8395072603840da8cbca14f1e7c43c4f03878e3c0a852c4ff11cd428e4a88282a14310cc29a848ca13f08341a0509d8f3e1c626cec315078e367284dc3cb10c60aac1c9509987ea0fcc5d6439787260e5c18e815ea12f08543c78c1aa12b317c67e5093994e310a7aecf5d14694246086883506b9423e6888884a11b11fc24f508b905e20a2844c2df05aa0942843cc9b02bd421618a83c91886218c27f8c4d20fe06140c6839521070cfc840c96312dd41fe32488cf13a941f60c6907b98560cfa83cc01713b941de00b8a18a0eb20f45624c4d862a31327c8cf9101d541ae2ed906aa0e716ec2da80bf020141c65d48862a0df1b9c38c506d8f8a2e3a835c835021a0d7464a835906420c8c2d0842b008541a62ec85f31619419e36e8922a0cb1d541415063804e00940008124a0c320ec57c505f88ce1c6a82ec8351f99416e086814ea0b3128456e505792ce2464092505588ce1682829ce9f078a41461068bbca09f11842d04c4d878a0aac626895ea09b1584070858ca0972fa447f50498daa38a2125c67d0495411e29385b49a1719f46858cfca07f23c481f8baca08b0394094504390ea21cc3da8bd09f9720d47e55041889a12727e5c5e51f9540fe6c88445118140f636d86d911813dee4178f7a82ff0d9c1de83ed062a257c4b38ce5188e317c63d897b072a0e4c4418885082610440da82dd0a5205fc17f88f1175a23444938d911936277c0ed815f0d02039c2b38dfb09f6163a81dc55f0ac2230281cc43f0e2d40de3738714a06b07fc14c50338aea20b42f38fcaa06303a40708d9111d22f14471822f0096093a71ac6391c6940be2ad8b749bb3387c6ec502d86420c8c509502b99e22212814c6d51839409e226858ea04b02840528252a04705543185021889a162c40a8c1ca03f0b5c170824c8847108c4c3501d907a28946368d6d0b263f742278d9090ef21dc31883bb02aa0e52222c55f088a162a80dccc912dd406641a8fcaa02f10fc38c5015a00a0a0a809c0e10b1d404618a83bd1d65308e0af8c230505403e4b28bdf17b5403636b8b6ca01711342c950098bce298a803c22d1b8d40162af90038dc6248a800c6ef051a1de27ffc55b0b6d3ff62ad89229ff70c541e38ff981d20cfa7fbc019002a010a7fac6e70f461c627f9c04709413fc63d48af69fdf085c6158e9e9fdb085c3824eb18ce23d0265ec2dd1979304e43a8871182618c26d1c65910ea21c4165856f1d46368c758879f0f6601f40ca819f0c6a16a47f5c5371d5d3f9e7f383949d63196443a8871059615bc7518da31d62067c03e8bf70c6a031c79e4eb1859615bc32c8ea30b4a16a42f7851108da01f42168eb09fd31b7470f4fe792e6293a7f2c43f0b1d3e1e4168f869fc70dbc1e2c3150789161e1a088150b0e1c027f0c10302493f7e63483409fbb157c2b08bc49f0f179c7c34fdb87da3f663e288829faf3f1c4c3856b8ad623127eac3ed06ea232a7e9c7931fa301a45054ba3906a2e8a7e7c5d9105a21427e6c56d0bb63f2e08685cc9f9320d44fa4fc78dc63f162b489869f8708c41178bae9f83150c4074fbf8e2e1c4c16482249f7b1ea44044fb39f6616927ddc10d06b90f161e28fb984260cf27dbc79f1f6e336c4384fb78f6a1b9c43982c7057a1c643bc877d08c214e46a94fb59aba36427d9c5a101ae1c347d8c33f077621ea689cd1314453ebe4aa88809f5b236c5274fab8dba398a7d4c72f0e293e9e3978fa5905e21421c7c6dd0f8a0e3a7d1c7c516d93e8636e8b829f3f1f145c14f9d87ea0fcc4614f9b904a0d727ccc36f10753e5e4178f869f2b20bc2f98f869f27056c5de4f91920a23a27c7c35906ba0bd47ba4aeb95d6006400a801713952ed670f8bb4801b114c006898e9f1b1b5470f4f8b9f0a2c927c4c95f151d3e1e1bf88549f0b0c547c1c6d51edd3e0618a89869eff20ac4504f7d9ec605727bdc37f10a53de63c38a309eef291c7a04f75864208fa7b9c987148d3dc618a8f6f903625a45474f6d937a35d27b4c3151ed220f27b5c8391ed328947b3c6d5130d3d961f68c8f151d3d8e64d8bac9ec3158c2db4f5f907a288c7aecc5f1e812a3e1de8a8e9eb70a243bd4f598a6214ec2604f57852e34027aac1cb02f13d4e1bc804704a53d463dc807d1e9f11a438c4f4d85e20bd41044f4b852e3c4c3bc4f499e261dda7a3c09b0a6e1dfc52282989e8b011402085ce9e8714ec2494dc78dba371a7a0c3ed11093cee79d8f3f97261e0c5c54f3d839605da79dcb931e6e2e2a79cc6d50f061bf279bc6d70df93cd65c68783170930560188c149e67025c3f44eeb8fe21fe43bb4ced8ae21bb44144acf839e0452565c459097501560548054958f1bb4561c6ef00412afe2d381a10b412aee088835c956f0ae43bc4ab399da218a557c04100860d62555c07902ed2a9e3bb8a450f812a8e3bc8719147307ec51c4a9f842e) (ReplayFast.packedGroup 6 0xda41de91a4a3c335d47b389bca3bf156c18991dd924a31ec6c251db85c6230a8ecc72901fe3f0a824c0130022003c39e873b13ba412453751d781d2475622791d3888e2ef28e8ce1f1469473e36e8e60a39b14dc31a51cb863e0f7a8e4c8270bb231528e3c48d0ba547160f186b30386228288fc5d5223d378e10c8de2a3871e8c3d0807ca38301e403b87bea37f16e4628cc510e5146f623f80470e52236646c849ea3771cec26151b9886a14bc24951b78902120c5d74d1990e621c438a81a31a3146d61ed83dd19b601f42888870a367368c32c887510e20f6c1ee851100f946c62dc89871379466e1dc83b1058e466a8d7cbb1173d46b60b68634a357248c8d4ca3b10c5469e0f086d0a34b156c0738c710b1d468e2aa84c0a34310ac249519f8aaa1b428ceca3b13ce1bf28cdc19507c9466615f83b6a32f20841d983b9057a0f928cac2171661464e1d982bd077146460df86c8a31f0b640f78280a31b0f441b3821723114546369882322a21bf28c5c3d503b210628c4c9e712c6461e37f9185902e0cf254cc56f2246193c8548631153218d27b2c66310e221d41658f6500fa14348c1c6c70da207140f14f658336067c7b2518187fa0ec2899d1330df945fe36d8317124545f61e88369068a459c5ddc211177545ee1eb91798f1e218a8bbc6db062e261a8b8c03d22e145d65239173994e2ec28b8c8e722d545be2ea85a0a2db0f2431e8c73867e31cc2c6516b8a4a06ec5d651698aca11dc2dc516781b20c6419f516587a20da44b189e7068a0cf407180d9102e0c5c37f87010f1a1e3c2218bbc8b6316942d381a30b61458e38787110a29458600b80190081457e33c8cfca2ab158c8aa515d86de3fba8adc02f006616aa8acc5cf22af14ec68151558cea35d28a9c67d19f9454621f85a0a0b3029c0509058a29f19e4440514d8cea2daa8a5c7a91b71452650b8c82a28f15743095145818a03ca887c0d720f5421645b8874a02b05fc59542a7854e0e4a7ebc0e71afa2fae5f5833e854f07a415382828ce711ec3394cf783da086a626c55b19ed05fe0bf8c4d221d32660c2907e989b3f5c5608a8515ea0fb464c85f90bd62c545b0836d1899326657a8a85158232641b38c4d87920c546268a3b146a258c6238c5f18420cfc1e28393072a220c633820d01c206d416e891d011223144ab9014989b0f2418a8c4310c619143238c4d11da239c50490850f222a7c4af8c4718be0e4c1ca888318ce06d416e8baca10b0c548018963200a0cfc841c0e120a5400e4b78a49228932661b38b6115ea2a1456083c9062a326451d8a3512c6311c62f8c21067e0f141c983951106319c10680d7016a06d416e891d01122314891895716f60a0c307900299332d8457a8a850792310c842867521062dba012c027004a3264624905714c13f5e1e4831515822a1457a83ed110a29245238ca712da310c431909b07260e541b3818509fe23b450488e912c60f2418a8a9f18420cfc3c8820d016a1d544628fd7200a41fa8a2c3930ea2220a8a1cc43147633247cc4d139076156c689513792e629020bfc17f1655428e2c78fb398f624926b4c3691ad13d9645a86630b56169436886cb103e14c428488510962155a0bfd1371eca05fc5cb475b8a5a155a0bfc31515822a1457a83bd0eb617e42f585df162a2d845b790d90cea05fa3adc367077a0fb457a8ac1116a19c418a838522862dec33c867b0cea2dbc7d9895f19ca311c62f897b07260e5444184110c1e0b7417f8e1f175a1d6c0fa90a29f6722d4416885106ce0ef418a8a8f170a3ecc5b090d91f0e2c528a1c6530d9621c443a819b22830b2c1ef513f97c2169c330913d894a44ee215846ca24715bc32785a4a04f039c81348fb91f61a027b2d1371eca2e5a7d9c6630ada3eca883ce2b137e441a7b2c8b5062a0e141f683bd06ce3d944428b851492293c4b18e2b11b63a7c19f8411048644ec2fc85eb224544ee5438af71f2e2c540738b611b8e368c7db8b8ca27331cc2c75137a21e2caa89ac6910d1a3fda899cbdf11fd44c601b803b1572085c127512f81ae17b42d2512d815602bc6a386cc995b1ecc656512ba04a085c576512983321b42892c4490931399e8928e66a24f00bc0198a730cc616aa892c0ab015e23543685123962a039c5b051218cc6447e2b685a4a23b198c43a511b807a00e42dc511980d226b288bc6170c22056c0ab863b17792f1e5e38d90a2230dbc641510fa222443a88ac8eb175a276c340855d11ce1124889c63b0b1544461b38315172a2b045428af507da0ef441d8a25144633944b68c5f078a366419f83950726319c441820d036a02d40c082dd011223ac5d688c112ae24841418fc702bd443e7ea8b94a21b2a3c5bb4d238bd2348a885c0e70b1d44262f4864f0ade4152883c47f220b1c8c40a85b4a1570c848555103856a218a880c78b10c543fe18e8394a1fb1b841178724a1f7168487cc42d21ef140c23650f58c6243ce85485a8a1e311fc24c50ef8ab635d2876c3151fd143ae23b90d4a1d3119c873c56d0bae1682872c56f0cb21692832c1f520c9420e18a86390c0a2f841ca80d72105438e4b1833ea1c317ec52950df8ab6399286ec7150e321cd423550db8e76215a86cc36d1ad1397e3e7847d1cbe33f286bc4670b4d43562b285b4a1a726fc2de50d19a0e)))) (q (q (q (ReplayFast.packedGroup 6 0xf447eb51278c9e16a2751c58100e601c4331912711563a8c43a881f243e0f7c8e288a10d9a0ffc2008533013931c60738c711b0949560098011001e0eec1e88a1b116a21d2929c33f12c63a1a928c73b2479493e0098011001e4792926c81d10a123761dd88dc8f971f2c4784d7b84f235ea925c98911be012c0738450a4931e347f6924789f62182922c0b502b9490e176829aa483112c27b8498a47f20f4704ce090b7148f6019802d0aaa1774261523b806600c4399871aa47300cc0178659246f15bc2d446f998da15742c786f9130d48d60078013002228742f69126a467287462ac5d90ada31526bbcd77135d48c60098011001e177c2fc85f514ee27a4537922f889a4692916c0130022003c50e85eb224d48ae3c6864510c148a665e907ea44f1e0c51b52258a46488e20f84cca4431b5c5d3516d8aba45b290fc81f113948762b78ea2a437174c2eb848ca4331a7c31652178d2a22828b6c0e722d92f2e5e5883aa42b0dc47eb52138026004400786390ca6272c908c55d0b19483e455889ca41b13d427b8e02a41748242098189030e37ea904c18f031637ea8eec821104e4772903c2112075481634488a0a403329c8fdc3c910c547de6b18862a3e30f44070833ea3bb17842e650cf91ce06e45d64075802600440078075004113c610c83cd067901d60078011002647c48fb8a7300ea2a4c1de91fa86a30a543bc407591620d4403a882109e22a4c1a3889e89e3004c008800f104a297401980230062433c5128a2b1446329c4fe8be918be477453f87170e321ccc3c087970f5227745418a1b1b8e1b743e2875d10c621841e988810462373444183d509e245c28eec351219e288c62f8a2512da33941b2831314ba295436a831f14d647dc1de83ed18ba29cc4428c67130e3fec2ae8cbca19f0d441b2920080eb0d441b280130022003c03a8a191076004c008800f219e2a4c3e18a2318be31748f850cf86a20d940098011001e01d450c882106261f743ed87d5013a2a0c36e883b144a47740098011001e1a8c34f8a77219e272a901c563174d1bd6653886118da261c37a858aa403004c008800f00ea20f450c4351802600440078351143a47de0098011001e47c40098011001e01d450c8033005e209c2d4863906d60ef441e8a25194e21948fb8a1a9be30dbc10b86d71be147ce41c8a1886a3004c008800f23e60d428ffc2171be147f63498beea0b71a5404e43518022003c009807514320dac18983511fae27a21a8c011001e004c8fd8a9300ea28641b5905b06a2178450f4351a0b6004c008800f00ea2864410802f005a20f45118a2f1a0e236c8fe814901f63ffc3388351114147f641081d508260f9c35988a0a0b7004c008800f00ea2864410802f005a053c07d905b14ee20f41a88a231142341c3388ffea3f70c7c53583ed00260044007807514320dac1898a5d14aa008c41e8a25144628bc6368ce512da317c46d833f067a3fec1c9839511062214633841101c207a415682dd036a32f4302903ea3f307540a451f7904e00cc01786630b5147266648d7ca0131f743ed809c99830dfc42b4a7b8db21b6c5e24075801e00440098a7b143622d403a4c1580e600b4018827304ee0b9c186407580ea208480488510026003c00885e713d2214c8e48a73104a305453f85e306ca039c53d8a1b14de113466091f706fa299a8fbca6f062644e610b844d183a0d0440a9138a3eb004c008800f0e7a363c4ee500980ea4724539800f0022004c1899009150e47b48f9c3bd23e1402603a882106ca0da48048854a3cf31c42c94cc1862627ac4f68c7b12d20cfc6608592a0930e0442a4a7b802600440078a7b209228148f2c73b0041412682491e38026004400791dea0934794410885507a201d48e48a7323c629fc8f38a7b062641248f1849514f647ae1be8746a3c729ec0098011001e478a82dc02f005a416a8f2c5df00e929ee03a8821002600440078a7b06ca215c2f3836913d129ee03a8821006600b453d85e30986214442b80751042209c1a486b50b9929ee03a882114f625945ef91e514ce0df42ef8856a3cb209460a8a7f00ea47245398a6f089a363a53dc825182a29fc03a91c914e6208418980130022003c8f280e714c6179c42b838113ba0f4453d51e5862639e203ac8210626004c008800f14ee01d450d91e723d629cc8f289e923e629fc54388b923ea21442fa8a6f089a0f448d251f581ce004c008800f0e761cf453789dd042e350c1a051f38022003c00991eb14e647944f48a7700ea286c1898825006600c438b87350e6e29bc4ee8d4321b20f248f8c31f13a1350e23f804701ce156c4b2895f12ce266c6838c7b1232127c6ba858d1a86150c338863903aa47be36688490d912ace559833ea0af415c1a051e586fe47928f6c72f209229fa8f2c5f90022003c009882123c947ae41385eb18a947a63228bbca3cf0d940078011002620841b48a630bf2479642a91df917200828e5c675152501d645a807510ea01cc03891ca80eb29dc31c866314e601d48f28a7f0daa004c008800f06fe477c4f451e5904a00cc0098011001e00c438b91e38e5e00828eec347114101d653b866314e6156c0078013002218e445a88210626209403a803110aa17e42fa89e914de478c53f90dd0f3e2a0c36e91dca3c70c4c226831f14d6) (ReplayFast.packedGroup 6 0x3452778c011001e004c2228bfb143200bc5398c15006600b440f8833106a20f45498a77144a28ac511855b18da266c683924f254a281425e84c308ea124c7a185f70b6a14d44f486751b0a3bc44e552a5818229fc0178a73182a004c008800f17f6286441e8a2519ca31b466c883514ee11140168031178e11fc5338cb1045a09ca927c0c114fe150c2aa8a6f089a43c2925c555097948c633a85b6a3eb30e42a24445982a004c008800f17f628644208a2b133625245128ce518da33640608a7f005e29cc52a8023150e478c533873f14de113436a86fd183a0ad410891ed01c2039c07491f509f213fc22284a1178a487646f8048a3eb297452a802311ce36444708bc5009211e424e51ed99ca31b452e8a550046163c2c988191fba13fc7fc8d90a3c7030453f8a5d14aa008c10b8bc717b6314c227844722fa0c6418b8bc5118a477c1a283cd079e23a28efc0c114fe111c227821714ba295401180e7249640c41588252a2fb030453f821714ba295401183411f72039c8184bc7818229fc10b8a5d14aa008c2268c1d20423fb440a88170db61b6427f858f1ff23ee45e3505b8bee12ea5fdc0c114fe00bc53980130022003c4178bfb143622d442a88530bf217d42ef89e914de29dc073844d0ab6163c4da8bdf23ea00825fdc011001e004c8ef80130022003c5fd8a050bea493c42d4bfb982a00bc539905b15260044007801307a2030453f8a5d14aa008c2268bfb246217e42ef881913d229dc073858f135e26d44dc8e7d1a0e266c4b48a3b08f635ac8bd86450c8e01a48be89ad08ee151424c505b8022003c00983d1105e030453f88af20b629ac18a923110b647b4010505b80ea0ff444f835b11420bd482d402f805e478c41785eb10a900be008800f00262864017925d0c72198c6c68a1a805f004c007801114324a944f480c114fe160460a8a5d004629dc41e8a251446329c62f802f14360f446d58a0f243a0f9c66381d925562a4c6b58bb1255245ec3c6907ea55720cc2028403013a416c3ef889d11622a1a90ec0130022003c0608a7f1432305453b883d144a329c5118d0718be28ac5f48075243a2a4c419835d06b62b3c11688a50f8649e636a8724a43b00440078013018229fc6b58bb122f618e43c6915b0bd229bc93c921d139549e652e8a550046158c954864308f60fbc8e5c3f1118500be0098011001e286460a8a77107a288c6838c5f254a01d4019802f2472198c4e585a90ac6207c93c835d01f62b3c2db8ea3239549e60078013002248e44e583e725522a4c2028ea3080649e2954c67511094a9e45488a0a54b004400780130b0220e45128ca7246b17b48ad8639246a49ba951c3d125094a7e0608a7f0daa01d41ae835b01f604341168a770ab611fc8df4c158022003c0098c1506ce277260ac36b15160d9494f8c1506ca4a8641788b910a54a7e009800f00221cf4010529d8c724a6e45a8870a3f300bc01683e706a647e420a52998ab616e294bc6df0dc2231294ac62d252714fc3bb52918fbe1a74452528f868a0c5c120821aa51706b40d78884a51322943f888a0a47704342f08cd2a0131e045d84a8383c61b3a060c033006203045458a83150e1ea45eb4f2985e608fa773c8b510a12a0e008800f00262a0c0104d7b8da61c941d88ee713e12a0e7948a93001e00440098a1b01822a2c03a807300e200cc0188bd70e5e0f943c087970e2e2ec454186d3147a28d43e28a0118be31743af88831af62742794c0c1151620bc039803300622a1c456872f10a61c5c1be928908061014185809d20123ca4600517390c6329c4bd40c180260044007802100260044007923b13ba0dbc019803101821c643c087a91436370e41d9173144903060098011001e48ec4ee836f108228bc46d8a2512da33943738a83103a1b4c52e8a550046370c53b928f15264a2c1f383fd08061014535809d077a366418a83950a2e0e4c6638411041a261c06081a905a215945d7528f9446317c5158be9144a1b9c54186d300260044007923b13ba297452a80230f8a220c4408dcd1b8e0fc42d7852509023f0c946c319130d4a2e4589289903a01d4008889f114240243ee81cf250f08fc1b14dc3944a004c008800f13ba0dbc6e187c30f8a2a4c94388b1113d4a1e4b68ca70026004400783e707fa100c2028a6b013a0ef418a86a107262fbc3a88bb114354a0e03a92829b8728ac5f480130022003c4ee883700ea1c941168dc325070d6c1b1810d0705370e51788db1446317c5128ce507ce220c54983fd14d60ef46e18d98a4770dac009800f00224a0c1e88a1b00421ea491d52838026003c00892830f0248ec01042d385be0b4a942c1f103ce0cf2169c2d308214a0e009800f00224a0c010509d8dce4272941c0130022003c91d87a9146e286a940c6d50df9146628c8544a4ff11045de527d889a360440a858ea4f71a4c44e52798d26027282dc69320b549de31e8864a4eb157431e858c9f730f347dc527387fe0ec2938c3cd067a0ab6156841081870384061526f9ad6286a936c295077149ae2928722a4d30bb43bc5267852a0ffc1dc52658c7a19d48478d6aa4c71f44445526187a2104292fc29b076d414610990509ff30f3c7fc4cc7907a331c209447b8cfa11ec2da525d806600bc2ea856d0b45496e4428c6711f54966460916aa4af)) (q (ReplayFast.packedGroup 6 0x8441c8a2519b23f342d484bd1d521ff443a47ffa2b644e4007866322fa21d4751901f00863ca44f08781012600fc41c8a2519b2306c105916900ee2f6c4ee82710ffe0c328b4c00f1d46271c8b4517d8cc63a8c80f89c723be0082794d15b203e198c75188271e5217bc2f9884923c647cc43a4f29801e456c80f86631d46209c4e3917d10ea47e425985a91d52067c3d28f28a3f3198c8be8875203e3a8c4e391df0e8547ce2d491ed833e03ca8f1c51108d9477e41387af1d5211b42d4517d9d461fe4010515b801e3a8c4e3915b22d3017c010515b9d46209c33185a1203e10fc2d289e10f02067c43a928117be28ac41c88b5143144e62f58a18a03f3a8c3d48020a03b20e450b8a24a01f19d44404fef944a33649404fcd887e4a02794c2cb104e1eec6ff84630b4216a42f880f29de3140c2734ea3982a008263bc0d706d60cfa62ac19502ed30563318db89777292466491f295270aec14c4a158cea2852545c19702f12a1e455887494ff19fc1f8888894ef22ac4384a73889e111c5dd4215902e02dc44088830e461c9420e81f105be4962107c6d5042a083c5378a72841f306c518820e94e73f0c5d6824d0562239a537c231203e1c9210ac215041f083c5de4a6b8ab6163c10b8a55088e0d041a288170632482437f88c5056e23a252ec00f00860104189831513a220cc74c4a5584220c5c1a046f98e760042222cf2906b90306073801280e70df439e885a80631cf4616402f9152227a016c1c70229008e0e381788027113463b8a66802317d4428400f805e30540608a7f00260044007802d04820df41bd8a1913d220e45128a2d18da339448c803114e6039c01980730682003c0098011005e00b41be8a1906f627a40188a73018229fc60a8241107228946368a2d12323394073803300e63fe492b8cd90daa297452a80230422407422291ed0df911160608a7f14ba008c22788cf13aa1be4325407381ce030453f8a5d004620642c7844f089a111c22288df1b2201340ec812880670f3410c83448063030453f80130022003c017802d06fa286441c8a231a0e28ac5f48a2519ca329c1bd89e904821b5460a8a5d14aa008c018925d22b629dc2f48a6f08fe32c439182e10066272c91c8a1b07a2459c942823512762504460856522d2264c6ba81b9011100ce008800f0026297452a8563186a35d433886750cee2a4c48e8ea30676286c95182348063004c008800f0c72198c937402d805e030453f8a5d14aa004c0088023001e2774018807306fe27a410b8033143a17ac916915b143618e46b58a3b22ca28140168555150d00ce017807306fe00ca039c0130022003c0398a6b13d101ce0098011001e286441c8a2b129228946538cd900e648d450e4a6b805e045c1c14075845a03ec1b14073818229fc0098011001e277436a802f182a0dfc50c883923fe085c5128c53183a339403a40338026003c00889e9006229dc4ee802f182a030453f838301ce01cc4cb8071140a17d4019407188fe11348594033982a004c008800f13ba27a40738073132e00bc1c1803114ee29ac010402d80e200cc0168013098612ec42584931e8602645414a6b806600b492791ba806300bc60a80310aea1a1441a923b0026003c00889e9106a27741c18c550bbe29cc2e680e701f601cc4898125008e2a1c9288a0480eb01cc27e844723be11148be4073818229fc10b8cd919ca2f6c629834506820adc1e79230806300c453583bd0026004400789dd139600c453580c114fe1b5460a80c114fe004c008800f151e0c547f7895f1c3e2a2c2ae92328063003c00980111396030453f89dd0daa00bc60a807300ea0f9c1fe803107f22a4c18582171de2306c8ff89eb13da2f7c5458c7b12d228f41bf8c55176227a45398a1b01ce0d1490992549de30044007801313ba00bc60a87811de20dfc62a89e914e6039c7e68a4711061f0c54388b9197d3f362ae80c114fe085c36a8a5d004633646368ce5130e314c2c6834509fa111c31f83cd23f13bc6008800f002620d44ee802f182a28641c18839144a28ac5118cd918da33944a48c5f110a19c47e691e314e532d61ea864310c901d600780711de205e465a80130022003c4ee80c114fe403c03a4cb5801e01c47788179002600444e5802f182a1e0403a896719ca31ec512884115160dfc62a89e914e6039c2ae92750b1a4a7450d40758026004400789dd005e30540608a7f00ea085c89c837f18aa27a453980e7196948c60608a7f14ba008c27e844723f311146c85139906a01d400892831dc208fa778c83500ea004404b8113250d038e1ec80e306892fee11f82f524d12f1e2b1923094cf085c89c88171839298e17d880c8db3110c36c8700888b29540118319062e2f12017c0130022003c0178020813b0bec208402f888a004c008800f1de2492c50f802f247a2812018c3fb07f20272017c445002600440078bfb143200bc5398c15018229fc0168031089a21045128a2f19b231b467288db178e299c139827705f61b546c08c1d042208648f680e70672298c8fc929ea4973bc4008800f00262fec50c802f14e630542ad883d1446341c9258a6f08fe4a92925c02f14e6004c008800f17f6286460a883d1446341c2ad8ef1088a492c23a92a4a49700cc016924aa54b30540608a7f00ea16e46588d1581f6) (ReplayFast.packedGroup 6 0x1b4c54b809f14b61e043b5886110c61bf437f83bb031e0acc27d83b11f3a2b6a6cbc76515f62c0c3388e151c712f0657b8bc115be1d9457d8da91606289c573867110462074369808f1b2e28945118cd918be22043e18dd70b422b8c70a8aef255e360270ac6e711c9375e05780ad00de4a94384870b1019365e3b28d869783375c579876515f636a45818a2715ce19c4411808d0116023c3428e6715d62f0482a8aef0f062bdc3b8883b17da45425e0c76515f62bcc5718df90aba18f44128d7d15a6365c5e087c51102291c653886518860eec91c8ada9b2f2bcc3b28afb144e2b9c42e8825015602a4046806d00d6006c14d810702963bb41f283b71b2e0e3a6fcc55d0c7a28945118ca7130a317c43086110e9e22026ebc76515f636a45818a2715ce19c4412881d015e02a4046806f0dce1bbc37689c715ee375c95884bb0986171c39f8e17047e20ec5118c5f1c29375e7338da916061d9457d867110ba208c036806b0b4a1dc4063883b07ca288c71b811c9b5321746d492b71bf236a442e92b71bae2b7c3b28afb0f0220e45128ca710c24acc2f48ae2a56f01b403787bd0dce1f026ebc8b10ce21d9457d808d0116023c344909f15d6158c6bc4da995ee375c6d44e5998862b6a6ebc6710da602bc056808d0116023c347868911622b9c575880f0ac61f0c7314da99bae208c56f8da925662b8c2f485a09b532bdc6d48adf0e7e2b5c3988aef0eca2bec4588df90bee39645698bab1c154ace046808b011e18f43448aea9baf10c421f876515f61b4c0378dd715de11b457b8da90e7e2b5c71dc839144a336471d4df99162399a6ebc70915ee36a605780ad101a22444094765a56636a457b876515de1b9c9598e8b015e02b4055808d0116023c6d3872f15fe375c3c085eb1172177c3668ae310222b9c338855b0fd635d46fc89bd15d6329c95ac63d10c1375e05780ad011a023c4068813115a1faa3b2d2b30bd62bdc37992b3015e02a40378ae325621d9456f85e30e76375a3b2caf70eca1cf456b92b31092113436980af015a4ad440787810dfa27ac61485df0bf22b9c0388ad2a56b1d9495988490da61f0c74580af0156177c3668ae70ce222fe2ad8e628ecb2bdc95980af015a4ad457388bf256e1d9445c8812a56f02bc05688b91021375e6eb843709794ad62ef92b39cda399a957c78315e61bbc37689c7091a4aba958c43108e14abe08885cea55b05d431a4e59815e02b43c087831cb14aae2d092a5886211b2951cbdf147a2ec294fccd9137949be21891e2a25b1684571509f95ce1a3c8964e5b8ac63dcc9544e1b862e427a70ace1506c5289e05780a91c3620e45158a2317d2341c9378e5b15be289c571855b0b6a11d494f84c09cb7341c62f8a97015e02b404f8a5b08fe35d42dd9105102a159c2b287c30f8a1f3c442872915ee2bcc0db87971f86396c4064a278b5a289c94fc73115ed386e41c8a23183e317c045808d011e19d457580ab0ce202bc364864f15c6156c3298aff0c7219f433f8a97013e296c41c8d1b144a10fc6368ca71c3616344308865031613f415b88e7175a1f44395929d85be220a937caef1cce49bc41c528389824684261526f8b5a49bc6448afea4df288c62f8a25194e21f405780ab011601b4035808f10ba0f445d88d6b1b560f943c0863915e61b2433886a5110222143e183e707da38dc56d8e810c520ec40ba8bc10eed49a64a08234a4bb1e8422f87770a7a10f26afc2171abe2a3a765c82f1d9543de5d290f6a4b3219451d8e7d1992248c2c6832d10791116222835ea4ab0a5c3be525187fe0a543f088a5103a1de2927c82107660ee40d182bd00f9476660f8d07220a16d42dd87cf102a15942b391d8a20b307c6839104a4970ad419980691b22261c50586f703da1e443718bc4a47b11042c48345067e0ad40f58319177948e61d883b707ce0554445914713062932919c56d246548d63758718a46717642d052318a26068c03e456b8ad215aa916c19102f140f64c28611228e221429181b3016a060417188eb123a2eb449088c5207a057418d89869efb484c3348ccd00be0f6c43946178c2e18440d981851ef9484e43a887107ba017a8fcc9e712c6461438051df8aaa17a43634dc18f1a37028e6c64f223d470e4418c6725160b5c5d64705805600a438251b994c22b4447651b580d2282c3c851b38dee46128bec56f239a356a8b4c0cf159d45865698017003200544f4515b904e207c1ad835f039a045207ac4c3237212fa064c0c901e944e62598d4ea1ab107486a400f801e46ca89ac00f236941ae0079134a087003c8b04cad801e32b280fc00f23853c460078f109a33003c68c45b1801e16c27b2c00f1ec9304e0078c129fef003c8214fcd801e41aa7dbc00f1fed3d460078f509eaf003c7db4f4b801e3d2a7a4c00f1ead024e00780929e8b003c7a44091801e0242020c00f00812abe0078aae812b003c04a4043801e010a794c00f1e890116007804499b7003c66d47b9801e1ee2666c00f199934060078d009e27003c7894d59801e35626a8c00f1aa1017e007805e97a3003c5e84bfd801e2ff2608c00f182101f6007807c979b003c5e647a5801e1e925e7c00f179d37e605780ab1bf13a8e0d1819707691ffe0078827008a00fc4e38ea30f02198c80f89e122b63ca43ff85ef1432))) (q (q (ReplayFast.packedGroup 6 0x3a4e1c688709d0335d456f4e5d8fd21de2722c01d01e5385e5798a25144627f462f888318ba0f9c71b8adb1d020ec413c8da98dba1d7a6cbc92703b51d9605780ab0d921a145138ae68b370a5c4e341079b2e2bbc3b28afb0b362b8c70b8839144a33646d4810715fe0e3436985dd15be36043c08c8910e1385e0838aff1912399a204c3711fae039c2044de5886e12326d4cd9715de1d9457d859b15c61b4c54b809f14b62b9c2ad8839144a28ac5118cd918da266c5f48d07132636a456f8c1d1b02113423f8d75056a380c2c787230e5216e4920818d05c2433a6d4c08f1afe365c2cd806f256202bc05484bb15ee365c577876515f620e45128cd9020e2bfc1c688b710e21e043cc8de49aff10dc2494c31856210422cdc76515f6365c577810715fe0e344128823103a1b4c05780a900de166c21f8431254a36a42d280d71afe1bbc4e380c501da2b4c1b8883b144a336467286fd0e021e0410b887915ae0eec19f831515b6385c2608c3115ce289c58183fd04bf0d8c12f835c9c2f365c5778823020e2bfc1c68da90b4a166c2188d7f0dde271c369876515f610fc0768ad306e220ec5128cd90e02085c56b806d045201bc95280ad015211d42528cb1045a09c26bfcaf31afe2b9c70b8af71b2e1d9457d806f0b364a946d480af0152130423a8e4517d228ac72e4e45820e2bfc36980af015a37343918b030f8622a44084e179b2e01bc2cd92a50eca2bec57b873f15ae385c5ef8a2b1f31385e2cd843f1b2e2bbc0838aff071a1b4c6dd86fc9aff36a42cd843f0eca2bec6cb8aef020e2bfc1c686d3144e2c0c57b8ddb0f0235fa6ebc83917da1c026d4c06f1b2e385c2cdcda91b2e2bbc3b28afb1046041c57f838d0b4216a42cd883914562fa403686ef0dda271c11480ed018a209440e86d3015a02a42f485d515be2b9c23f8729045a09c46dec38306bd36a66cb8aef020e2bfc1c688230b5216842cd87650bd21d0c6cdc7991b71365e0838aff0dce365c57b80af015a023404787a9101a204c45487ea9b2f1d9457d86e715e6041c57f86d3015e02b4383883914562fa457b873115be365c6a3847f0e4637343e18b031152203a6cbc1071b722bfa46ac1d70825041e3b28afb1ac6365c37586e9138e041c46a80bb00de023c3738e451d25365e3b28afb020e351c6cb8ae30c72156c577806f1a36113456f92b1015e02a42d6808f107228946538d7315e61bb424984bb0bee35c45694d97820e2f0632780ba8ed705d41db41078ed602ac05781070d9107de3c186fe820f1dac3b28afb10460234045808f00de07dc37386e90dd613a44e3862d15d6041c5738bc115a6366c57180ed0b5236a44f78d969b372b4c2b186e90dd6271c3738af30eca2bec31e8d9b1b5220f46b68a25194e285c19892769b5302ac0548365020a05226cdc63d0eca2bec36980d724ea35b44d792590652387a5e0c76515f60dc4045808d011e208c3b5806f03ee1b9c37484e90c5a2bac0838ae70ac61d9457d86eb138e01b414d8af310ba2094035883d178228945158ae3142e2fa46cb85a9018e0c5456d83e5076d365e369846715be11fc3918af70f86375a083c08b011a023c411876b00de07dc37386e909d218b457586eb138e041c5698d97178217545714d978eca0dc457d4bc18aba18f43b28e2715f507de3b5876515f60234045806d011e2bbc5e086ef0dda271c41c80b1144a31b46538ce503ee0d941148d9b1b7a2b8c9158d9715ce041c56980e724ea2bac6d48adb062a0f2419f4107904620742f28107238d365e3b28afb10722894653917b19ca31b48a880e70eca2bec41c8a2518da3394653917b22a203a42ad8a2b12922a5c04f8a5b23a611342238a731b2e40c456b51d381d233643698a97013e296c37e924b0e0145462ad8a97013e296c52a8dfb0b1e191c32291d29e1b050c07c4dbd811e0234045806d17821bbc1148d9b0eca2bec41c8a251446341c5158be90dda271c3b588230da616a406380c51ab62bac7868ae70ac6261c18a8dbd15b53c363768823103a486a6dec825103a1b4c2b18dbd0e5216d4116867506c60ff45814dbd88fe36f26cdcaef0eca2bec41c8a2b17d2289466c86d3015e02b4054806f087e4a9437e870109661e0410b8af715ae366c4064e178bd24a926d4c82317c5365e3b28afb107228ac5f48a2519b21b4c05780ad015237cc60e8af70f022b7c39f84bd1c0220320fbcaef0eca2bec41c8a2b17d225245128ce519b228bc37686ef138e02c43a6876b104a208c40e86d3011a01b41148d970f1a1e3c57b8da915ae08fc1b78a9f042e1c04537843f050a07dc2238ae30b5203141af41f794b6027c4748a9703ee08bc462428599ca329c1ec8f0d068907de54b809f14b623a46c888c5129e0c5c14281f69b53271c411881d0da602b4054808f04ee09bc39f822d15be1234394847f15ce04442e94d978eca2bec41c8a2b17d228946538cd90dda1bbc4e380b10ed6208c3698a97015a02a404f808d0116296c04788611be61bf45ed8219042210fc27d8ad704de08b4394841d178a3644323864315c62bac2d480c70c612f06577876515f61b4c57987270f0637ca3b5c76515f636a45818bc11b2e2bbc33880af015a20e457b8a25144633646538c5f1102221467e87c30f8a2bcc3b58e158d62203a3b5c3e7104a) (ReplayFast.packedGroup 6 0xe3457f80af015626ec3668ad70d122c0c0358ae30bfe399c2ea8ae70bd62bec2f48adf0bda2b4c33880ad013e296c1bb883d144a28ac5118ca71336317c44087c3101e1e04430886307aa0f4c83f84f709f643c256bc06b15c6399c2ea8ae7011602340478aeb0ac602bc05589bb0d9a17ac57d85e915be19c46bc49bb80d62f0457140bb910a01c60db85b680d70e3457f807100d617842fb8ae715be156c56b8a25194e267c636806d0175267e1ea864710c902ee56b807100d61784573855b01762c0c4cf8d4713752b5e56b8d869a8f2a5c04f8a2318be092c74988f0937701c403585f715be178457380bb16062b5c57d899f071a2bfc08b809f14b6237c49389a91b22076c4dd8375009211fc41c8a2b1446266c62f91f5093d26ee1e9883d146e28bc15888db083101b632284490b1501ae05d8b0315ae2bec1c680710b0202bc05580a900da01ac5138ae71a8e1b2433889bb110a04340a583e51dda38da4ddc0bb16062b5c57d8a2715ce389449f4591887e16424cfc0bb16060fc40388ad715f6267c4428a49137e33244dd4ad780e217e42c0837f015602a4035815302a2031407b49bb93762b9c2f08e25107526ee05d8b0300e2156c5138d751375267e05d8b0300e20234045808f0cfe19ec5738d4715d617843b240bb9fae02ea479c35d1eea0d621c4c55b1a3502ee038838d15fe02ac0548e67213e17e42fb855b15f62b7c47980bb1a3620e421f844d144a288c5778c6d194e341c2c680d708fe16e407d8149020e3a5410ac7130e3209a43a540bb817623cc0388e670bee2b7c2fc8afb213e0e3457f8215071123ce1c68aff015e02ac6fe4389815a02bc40787810ab62fcc57787970e662bcc56b911118da329c50b858d0662219a10ac0711cce17dc56f909f08fe17e457d855b015e02ac05487c31caa3984391867113e227dc5f486cd18da24bc51586390b7220fc2c680fb06ca035c0a440bba13e01c473385f915f617dc56f80af015a0e24408407195a608546fc8071160602ec733899f0ab62b4c1c68aff015e02ac74585f50d9a2b7c33892b311e508561c68aff017601c45818a25194e085433880af01561b3431c8e588deb1bd42294e599066396210aca25194e01c458180bb071a2bfc05780ab1066085436686391cb322841fe8e58842b2614653807116060e3457f808d0116023c34492b315d6451c93b81550776017472c40718176399c4cf85ad0b0202bc05680ab15ee085436686711d0222043e1880f10221e0403885fd1b0e1cfc3988a2515ae2bbc66c8bda80e3267c5698a97013e296c2fa872f0e7a2b7c5778ad700e211fc8ec89949d03267c05780ab0176085436686711cce156c52489bf1992361c2fa8e80842b2b4c7458afb042a472452442158b0202ec733899f0b5a3a2c2fe8af70ab60e3457f8d870c722a5c05780ad013e296c5128a2b18da329c5f4858d0b1621843c08813101e394c3e18215130d474e2bd8828817739bc56983770175277e46889df0d0502ee4cf883d1446156c05d824b208f3f5c58140bb81763f5e4588af68177267c569883d1446341c62f855b160645447eb8581106e267c2d68b03144e17f424a8ad30ab60e3457f883d1446341c8a888bb208e28bc46d80bb0c8a191c54b80af015a027c52d898b11ce0f4c51b8da705621e3c2088aef07de1cc448e880d0f86474a8edc0e70689474e40b8a2b17d22894636855b152e296c3918725090207c48c3c453118a02dc2c7515181fe19fc2db5047871a2bfc92b8ad297c714a4823424b9a0e317c12541bd8afa2f8a0b1ca97013e0fbc1f88bac817702ec4cf855b15a60e3457f809f14b62bdc45c88b115f62c0c1bb8d7d1ada28945118a2f01b603946368ca718be162c4328861188613f415b88cf11ce24840b181bd1faf2a5c04f9153175a3a4e1f787d1110506f607f867f25160fc40de4df99afa2bea05dcad3071a2bfc05d8b03115e2bec1bb8fd68177267c33a855b15a602ec5778e6f152e027c52d8d7d06ee3a4a05dc38d15fe2b4c4cf80ab0bfe02ec05785ad011e022c43e86a50d9219d42ad8581020e39b457d85fd117635f43988a251bf231b4579858b0f2e433e21f8712933f2b4c1c68aff015e02ac046808b011e2b9c6a3899f15f6177c3648685207a2baa693c43f1a4d40f631e80e71ad63fc60d892749d2735b45128a2318da317c2c58881088e40f24cfcad3133e351c573838d15fe2a5c05780ab013e02340458a5b011e3fc42ee86c90ce21a3c3428b0315d618f42ae883d1ada289451180e518da329c4c28c5f0b1649dc43091470c22220444284ef1d253fc67f88ade8b3713942cd4ff195a6267c1c68aff107a28946728ca718da2a5c04f8a5b07a210246b58bb10892191c91e4fd78aba18f47134e93856e06cc29191da9b4f1e041c68a3715fd32262ba883510510e36644838c8e4f1394316438d871a02bc0558e670d9a19c47498da715f61c9c1b2837715a617842fb85ed15ce2b7c57188390f0202ac0548a25144633646368d071ffe03ec0a480d724fa3f5a393c7271fe23a4a393cda715f62bbc1c6887507763a4c3c08e67107e289466c8ce5230e1c9c3cc8af6a0631b546c04fd79fe22bba6d3ce670bd62b8c2ef8ae70bf22b4c2fa8adf1d261e046d38aef089a4a042ad89eb18f6442a6d3cda715ed)) (q (ReplayFast.packedGroup 6 0x459a979c8b11e0d41de035801920ed3b06035869d0d3e3b02978c8c111ce0c5c74552ef913e3f341b152ed903a207c96752eb8d961b3c2858556a5d322e45d04929927e4aa2481c90312514b9e03587a50ef141e6035801920f14b9629c92e38aea18dc513862d25c3065c88b52df87fe0ec417888a49e2f074478b4c7f8bbe31fa96ec5a50b5217a423652db80d61984332807ca5b3195c31a52d78efa1ddc1788298a5ab01ac00b801500322742969c7770ef61bbc968c2ef05314b3e035846720aa1c4c38b8abf0a260b2403e50b1904a208c0e790b0a59b14d421984e6a597007c270829aa59301ac26e807d0caa059c31852c782220d8a88bc1c7222d1ff636587fd0d914b1610582cca58704ac960c19903c54ae60e892b8a57f113424c52bd851e1de295dc4890b914ae60e48630a48b185430881b524894ade34992b38fb62272957c73f102549f6182880ea4df28ec73e8e02a4bb073406a426b8f02150c404416382c601ac1358050a4b3155c363525785720c2a92acc5d1a2247ea925c5df0b9149062268eaaa47b261c91dca47111539367268d72a47314ec64b522b858e0ec290dc67f110a06dc2de51c988fe1f1475551b79eba47ea8c6c44d230311fc75551798e7617d425c516d8a0a13a28b5d1d110c144b659d82171639448631b862d032e05da88bc0cb02ed3f5e03588a11fae2272888c06b002a410a883c55f04222efa878c23b06b543860cf83e4a13f0df41dc81ff047d40d62019034a0cb1a84823c7df113940d63f0889ea0230bdc3f3500980d6005c00c801514353fbe3c087771e693f5e0e68c029f9b0bd470b4fc38226173270bc06b1c2d3ee63c18b6d0faa2dba7dbc04300820d8a0bfc24102fd134e37684d29bc71e1c6f14abb86462aea3f2c06b032601f23f1c7e301361f927bac55d222d29ce0148a729ebf00f48db4f4780763f0a269c4d324b93bf618a916c9d2b0dbc8ff4e8d86ce4042745c3671f713a062b68fcc9cf314fc7a34dcd8dba3732737c03d22d52aee41a8aba9cdb1bbc92a4e67906a48ea72cc5d52241395618f91809ca70aac8324e4185da40d271bc70b24dd2a4e0fd8a929c4b12fc29784c29c47032c0164c9780d6325a70bc0171f6d37f611287189bf320bc1bf90e09b4f082c21f871a9b0f21041dd8a2519ca3a7a6bcc6df1779351e4e18bac993f0c944144c59906215b44144bc1867a0d1418c80ea960703641a04aff8f161e244614afb808e0dcc1294af790660c7c1fe835a95e7006c0794aef808e327c5ee4ae787922aca571c23904dd2b7e41e8a2519ca39e256dc31f19cd2b4e3978acb905e215a54bc55b17e5296e2f885a494670a5c3bc4a278aea31624f2c3d1231a46a249ecc6d19b224f24e3c23906b526ee209841905aa0c0249ecefd0b1523961e988628ecb24f411a45c791e217163e8888305be49e22cdc3cb22f113de41c89e514490e367f78838855f393c4414163a37646842604107889e346a057c2b1056e1062056c2af060102ae1f8888481530dfc08a408f8aea2b5a046c9f30e49022e525888280df1e64438406b815a39bc05589bb015e01ac571808d15be17a4364808b011e166c58187650d4a39040358ae3011a2b7c2f489bb015602bc364859b011e022c58187650d4a15b482a8aef0ce201bc23a85c70b8a32c441d822d1446317c7a0888515b60f9c746406f815a2bdc0358ae3011a2b7c2f489bb015602bc364859b011e022c58187650d4a15b482a8aef071a2bfc08380a900de12ec56584c1087e139c72987f90fe220ec5128cd90dfa1e0c711409f8f022f92046c08d0b362c0a046c4f715f60dac1c68aff011a2b6c1e1806b15c6027c52d83ed11ca058c57348e580d62b8c0468adb09ee2bec1b589bb015e02ac2ea86c90ce23d7a3b8c1890825166e7eb80ac89ef39b40564163944e17b46638a37107a2b4c0ec8a25144628bc6538c5f11b6310c954841109fe0ac483f408d815a411c05589bb015e01ac571808d15f617ac364867109ee058c5738881220e29220b1c06b15c615b40838ad6811b13dc4dd806b15c602bc055808d15ce17547208ce30d910236056838d15fe13dc4dd806b15c62a5c04f808d0116023c51385ed0d622b4c1bb883d144a288c5168a2f194e317c48c88db1102220c53f831f0cfa19d41f383ef02c623c457589a712b215bc3168bc10ee2166c43284ff0c92018c8c5818d03123504180459b813e296c1dd83d507a60ec447387890b362bca3b8c06b15c626ec05686b1178215bc316838d15fe288c62f888307ce17b45698377146e0eec70b859b076113de056904711ca02b457b877115ee02b445c8afb071a2bfc41d8a25194e40243e18a3300d62b8c27b8495020e1ddc87b8d470baa271c5734d47937601ac8964a33815a2bdc45c8afb11622c0c0358ae30f8613dc4dd808f0f2e271c57385d50eca28cc2d04ad7906a39da4e3caf70f8602b445c8afb00d62b8c4588b03144e17b45698377107a288c68386b109ee26ec046808b011e4554575862d1782139456b89c6978305d46ad4ad788fe02b445c8afb071a2bfc0358ae311622c0c51385ed15a60ddc41e8a2b133628946538107013e296c047806f052e30343bc84e70f02369c3cb85ff10c20f541e98aef248241fa27bc08f00de15bc2b9857109ce30344e340ad95ee) (ReplayFast.packedGroup 6 0x2dc41bf8f6480470dac41c8a2f11b6288c62f8a25194e15b46158b75073e2dcc0118b370ade2da45728ab114ea36f61e183ed188647ec20984110c82190c61888e72385361e32188c2985715b461588b116dd30ae2b685730ae2287c40f8b6f1856228444e82f70fb6101400b4c2b8d261a5476280168ffb0a4c00b45c786d630ac6cc459792de0e4a1cfc56d073e2dac0118b370ab20dac7b4439f8ada008c59b85730ae2287c1cf821f16460dbc105822119b615642cb8d8710f1165e18a821f16460dbc3cf914916d90e7e2b68023166e156418a839f0b2e1e7c80e8b6c8b2f208c43c85970e310e7e2b68023166e15641cf879f16da1b7497c439f8ada208c0118b370b8e068c8a5836b07760c542b98571143e209c38c871508ce0e7c10482790ffa29dc5ba47fd87da20ec80d83928b8f15b42b98571143e209c4118cad0ffa1c6438a82bd08ce165c1048871116e0e7e41b802d84721d2a011c8370ada15bc5b48ae5156229d44118d3d144a288c6538c5f005a2dac777802316ea36f41dd85c707ce0e7c4418c67110a3df43e1867b16e6218c432878109fe190c3bc8b6d0f161f3446145c7906e34f45128a2318be15b40168b6b1dde008c5ba8dbd077628ac5f48ca70ae615c450f8ae514ea209c41185c702fa0f740ca8b730772218c432829703f61e0427f8b6d0e2a1e2c39988e716461f146e38dcd1fb222041188e6e8b8f20dc69e8a251446317c2b6802d16d63bbc0118dbd077615bc65385730ae2287c413881f261a0ee47be81791eaa2dcc0e381bf10ca18e42e387b91046304438c8ee30b2a4c4640186caa61b208c9884dbd8ada2dd42b98571143e15bc41388231b7a4c341d8931183f60a2c7a8530d87ce4c4c1db81c902f136f62b68b750ae615c450f882700ee4c441f388850ce24b6c98983b70392064498681f9043e36f498ac3f9002d36f62b68573104e207c2a686c90bda04546de530d904e208c10482f3261a005a989c2971fb22db2988c56d0ae615c450f882707620ecc148829703f6065c0b2819116da005c985930d8a9a3b8a985c6711bcd3b8e41186c90d9a165438c87f90e2d008e777856d005a2dac2b98571143e15bc413881f00463b8c986807d07fa0ec41d9829102ca005c3ed869311493b8e1fe83bb0ada00b45b58eef004634f45158be9144a329c2b98571143e15bc413881f10463b8c1ee81a3032a066c5b983b910c607ec3c087190e2a1654458889f0fe61b42771ca1f0f7201f49858221057a2db410483b9045a3d5436e8ee30e49008e2b685730ae2287c2b78827103e208c03c807b1ea207e40fd83fd06c6008c1dc530f8fce2292986c07705160ec41db840102f14c2e14b87791cda1f7c273530990f249ee1ee8f4f87b601f2799c66310ea21c41ee8cac9ddf15b45b74a8b898e230a3fec82300fa32b47a745c783f20d8a016c56d005a2dba154c0991e6500b62b68eef16ea15bc5b493091a7a288c62f8a2b17d228944fe8ca715ca2ac453a8573104e208c7be8b730b8e0eec54583b7076207241f38179245a220c633888502fa1f0c338867b005a2db436b87831ae61f34320860311e21d841548d90805b208c3bc802d0ff9171e5728ab114ea36ac431886516da1e043c7878d0c861de46c887c3110622040dd86790b8d3bbe2b69309104e3bbc5b9856f0ae6207c1fe83b107720f747aa88ab11413bbe9848d3d144a329c2b685730ae2287c2b78eef16dd3ee621f85aa9ddf209c93d87db0fba3ee400b886308023bba93dc827103e208c93d8b6d0ef21e6c60684e70a6e22c490f527b9b560eec1db83b103920ffc458927b002d4c2669e8a2513fa15b42b98571143e207c13c8291052e2db436b930916ea4c2c5b987830ebe1f0c5b788b1113e22742008693002d4c2e2b6930916ea15cc2b88a1f0516336c5b788a99152484a984c56d0ae615c450f829716da34f451289fd0f8a15b42b98571143e0a5c5b686d704f21d7c5b7878316e63df645b8f7c90db1b5c6d5878310d900b62b685730ae2287c14b8827103e156441193090bda20e45158a2317d2317c93c8883045a0f9c1dc802d06c54c2636a87c30ef22dbc3c0879916e620e46f98a25194e261c197886298630adc61842ad85660ab2983c32110514c1614583b0a60720ec6308c5ca6031f5c3ec8014a5ff4bfc37686ef13b94bfe3bb877d05e21f5c83c523181da296a035c06b2461493e035924e9efb01ac7be521380d6484a007c06b001d44d60359134a0d701ac835504380d6410a656c06b1959407e035901e9e2301ac7884d1980d634622d8c06b0b613d960358f64982701ac6094ff780d63fda6d1c06b1b453d460358f509eaf01ac7ab4f4b80d63d2a7a4c06b1e913d160358f44802f01ac00b401580d6005200cc06b0031336e0358cda8f7301ac3dc4ccd80d63332680c06b1a013c4e0358f129d5301ac7544d5980d635626a8c06b1aa1017e035805e97a301ac5e84bfd80d62ff2608c06b18210146035805080a701ac0294c0380d6300a03ec06b00f92f360358bcc8f4b01ac3d24bcf80d62f3a545c3b70762072454552fd8432306c15b833ca5f701ac32d865700f94be618a8bb483ef1b5c0fb52f7858e08a296fc56d063e20c4652868f0baa044408988a50b9214f488892df05e20ee40ca81789f770dec7dd52f586d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15bc31686970a7e19c4736917d074221e419293b3103a080c6ea529f93ce38ac9e493c69bab3e8439e873b01360f9c185880f10960d7c07d929f110a29244f38e2b278e4f245aa8b731baa2e429e4cfa127854f1e5c18b6b169a4f1623f8dcca7871c0479c821716514a7e5ab8b9f16ea11fc79d929f0b754296045917d074221e41f3843f07fa429433885371cda4f069dc902b19fd4e665c78b871e722e6a852c1fd011645f41d0887907fa05b41d6856f003e006c1f3843f0c5a1354271852d08da12cc39f86c7214a082c7d0939f19fe0dac7d09398a77733fc1b58d3d144a288c6648cd918be4eec7ec8b90a777220c9c88f9f00523ce45788abd1f0533fe5c78b8717363f6467f8f38a7732e745cf8839274b2fb479d5399907628945118cd918be1c049c9cf9f11054e467d093c11f3e375c836408d91621b1a045c1fd003e022c39d872f08dd022e34381fd011a4e4400f873108d6140c73685090e221bac19283e727324e943199393075a1f0c3f88209045a1b340ea808b272b2e749ca8b9e8117022c5f493b8a7231cc434e87db274a4e4a046c687003e07f41f193bd087e11bc39f939d104639b47d083e7273218cc9c883ad0f86023410593bb2783220c52489e719921c049dfc839170d02367d0832507ce0824116808d273f4e7c5cf53bd8d3a1f6c9c853bb973a375c5c553a9973a2cc471d8b8aa73f2e745988b8b1e7e3a520fec325275207f42b7939f0dd6422a9dccdc7276f1cac5a7847f16d9473e5b78b99171a4ed43e291cea76b11fc5a853b3864a422a9d8c59717053e8636a8fa0a75f08241aa8828a75b2e7c2cb8b90a7530c949cf86eb0e2207f48be8467075a00b410441fd8d0e4e7c1fe93a90966129425881fd275739b43f18540a7534e941fe801f08d64e4c2818e6d0fc54e96375808ea73f0ff400f939f22fa4e9426a86290a5a11b425981fd83fa1b1a9d3c8350b914e969cf917d074221e42b783fd087e39b43168b9707ce19c479a8b99171a2e1436b93a3910a33fc37e539f8d0e4e7a9d0c23904114e7e1fe83e3003e39b43f19390a73b1a1c316539b8dae375a9ccd39709aa4c229cbc633074221e29cac36b107628bc46d9340a727007c23585030a12123c2a053918c5a15bc238846f0a1212942a041fd89aa0c9400f801b271e18c41d683a102da21e445d88430e6a1d0441481fd21494e3e2b784710e6a4c2445d538d87ba01f29c5c68b03861b22257c4af271314242355387804641529c1c36506bd052600c8015007e06740d08149144a329c46b4149a22220f41b2814927054e1650e921522c14e0e6be9160a703144c3bb537f80fa13747a2537d839a071c1dc537b88fe156c24c8c291249093e10b8367049d4de64f79278a6ef0c9c1dc47278af61c9a9bac8230b9e173429d8de4a6e706e4093537184621f263e48724a66b005c99a536f889a33646368db1220f30748268593220e162a9b6c56f22fa3abc31a510fa21e16a29b5c6590ade3fdc438879f195a06540cf917d0c6a3abc2d453698fae1f648885367901e202417282b90e660c2a9b2c09701321f9a69fc5551a7d25d618e8e1e87ef25d41fb4f9382ae3e4a9b1c10507054d86202869511494d7e0218362a6bb0f248fd913707294d6e1908090a6b3035c88f5357821a17842e58f0714861014601402f8fba00ba95dc5d725754d564ae89baa6a708ec1b153518806101400c534f8b4e2afc079534d84760d62097c5a9025e16829a5c6b10d5616829a4c693241d4c7696d85a5263a03ca9a3c405021e0d8a9a2c10906b14d0e27287769eeb11047ba534187a2104a99fc37b00aa052a99bd333266d4cf6368868d0aad4cee174880ea6731314308533783a214fc17b9335802a006450953338a7e074417b8016a6630ab417f8252a08b0764822532f822215e42e9532d90222024162830aa65724d44745329995249da993c4e525ad4c960cd81e2a647006400a8017143d4c8631c90228a33127428c84a0a63f01f423485a0a63b01e40cc85570d9133561bc8047108233540924c4186f2011c620531b8bda4b6c2d253198912172a98bc055029e1b140a4531387fa2292964c68b25914c363ec8307101948362ad8e0c8f971f343e55125a41a44927d5c7c51f5538262ad8e0910711746766889f0fb644422e5c5cb0ba1429604d809900fa05e42719093061e1edc1665093900a1fe4166501ba03618c280ec56f1ab6406e316816d09ba01f27c1c3d112fa28ec524926108262ec46b582b1238606248524f6986fe0df40284f55905a17644fa4f0f87b63c3a543c663150d3bbe4558f069dc71d042f7837d10ad3b168ad8239008535e615e829c9857087c38b439f87da0e7a2cbc7c51c62371a1cfc56d185635e44428671073e2dbc2b6802316e2207c45c88510ff63f643638b6d0cca3c4a1cfc56d1af2208c2ac839f16e60f0c615802316e2207c18a88830f862dbc45c88510e5e3f645b58b6d0daa1de449182790b2d35e62ac856d0ade0e7c5b98a4721260f0c2b98571143e079418a8b690c861904523896d194e29245728ab114ea0e54491909b02b635e2615c56d004617ac5b8439f8ada008c5b885eb073e15b40118b71103e22d442a439f8ada008c5b888b50bd60c542b6802316e2207c2ac8851073e1cbc39e8b6b1f062c8a1cfc56d0046) (ReplayFast.packedGroup 6 0x5dc1918c8928021ac48729437110a29245238cc912da34f4a29cb41062a0e52a26d43d286a101c04d8eaf0116502417482ef1bbe1c44a26846108d2024c31a816b28a5515e077945387c20b3403e544da88e19c4a1a8ddf07ce513439787370e6a1a14a295455968640545cf545396c22e6444294511492156c4df85b508fe40545995451a02a2cdaa27cb6f276a16f2a26d4470ce250d41f3944d286e40aca1c544d8d0a511aa25ccc91f05512623f90b2a88f50f4a1a840701363abc04594090c5951165ce8b8f16a62dc4a21cfd908fe51067168dcca87f418c53054359bbe1c2404594350ade1a2441993e2a86b1a24a1a543d81323abc9f2543ba86e50e441d8a25199225b47108a69154a2b647c18b429c430c54710543996c62d045c78b71062a156c7b9c6dd1ee63f62a1bcb67168a2e4c5ba8b9d062a0dac36e8dee9897312c53454359bbe1c44384808b080a20cc9f188270af615f4021803f008250c41af8633214a05dc03c819108d64374259873902960e0a9f1c8290c6218b406894309bbf377c2b793e301164db40ba94310c5a0e8443c93fb274719c41f3843f07f20ff4343933500324e8aa19c5d91e5150c6757842d01294f8e6ef93fb0ade4f8c9b68871214a439425990f90d6218b2a17c5d5091550b6524942593ce38ac37e93c6a3932e1c5c78b9b16a62dc43c191c8a74740244f08a0f0dae1e0c9d1542197162e7c5ba8b571e7e46029fbc697106a006400a8f28891720d42e689f5222204442458044a7c74f8c6ef93fb07ce101ca108671284a4fdaa15c37d10a950a65738b3ea84f508c2d254259bbe4fec9f1840705ee0ba4a108e1526da42948914e158d5e3852a11d0a526d950866ef856f01365076757862ca83712cc3a153eb819604529f1cddf0ade4db40e490a527c61a742018019002a4fac0bb53e39bbe4db40e490a50ade18b4281842d27c5502e402873f044e4fa61f082cc9bbf377c1f1940b27d2022ca0e939727ca1a1ca0d541d9b72502aa0ccb8b17261b5c9d4540b9bbe022ca0e9419063e20bca10857b281550863788e77283f15f40104e77905e39daa0ec08b1bbe4fa4a0c83e327ca4ff439d873d08de11cc2bd8019086201ec31a862d0a7e0eaca00830b101d50661fe83e72831506e00c80150041506621f81fd07c610fc0de862d0af6286c50c9417941e278441c8bed1e714fa61fc8ddea7334fa4a0188851492332441d9398a803210c4144ddf8116377c1f193e5080e0f8ca0a8aab2801505634e862d282715ec2be8094a8031a243194aab8032005455584709bbf0f8c04594090c6a500404b8ddf105e38f4a06cc5510f1377e1f1808b28125004316940d0ce20ba417b93fd07ce377c5cc88852823292466488391729503e0ca9116a81b2254438540187c6022ca0486350c5a5004a0650a5818e4292a06c3e3281218b4201867107ce4fde9fb8b96a81710c44145401812e4ffc17482f727fa10fc407873f0e760f9c44a9400a81315ec2be8092a80f3cd44315405973e3cfca018ba923f5500e79d8b9ea8034fb47d0836b273e20ec5128a2319b2339462f88831f3e4f245a18a8f165d4ffe2378473003a2aaa9fec4b10a1211ca9f9c509101d4326252842b08dd022e9f9808b21924fec98a53f79e6a2e648ba8884a7e7022c86493fb002e0bbc64b93f70dd61c449f953fb83a207246ad53f99e6a2e5a9fbd3f70dde4fc29fbc097219215bc00f801b26da05dc85293eb80f24f8e9ef846ca193022c00f90c927c61bac38893eb27ee005c0b981d10c663abc26e829708d61de439887e8a7ef0c9417993f5852208229f5c3ff0802005a9f1d0c901160f8c9f181d126294f9e4118879074218d29d2cb9f274a4e2a9f1c63302e64c529c5cf991661432600f801b2716208c384847107c601e4864862ca717022c9f384b109664fac38893e31d5e4fc49c58016a7e30bdc1778778a7c74f8c9f881d1002e325c17793f3864208229f8c63302ce005c64b82ef0412209c31653eb81164f9c00f843f08e20f8c9f2807927c601ec00b82f70eee4f849f5874104554fae9f593ef997221e29f5c20b07ce3e849f68dd727d54fb667f8b9ca7d74e445c553e993c62f7c62f8a2b110a20ec5ce53e7803e11bc23586eb0e2201e428193e3a7c64f960e881c90c654f8e00d8017192e05dc1778635104e08229f0c4050806005a852c19302ed022e04c808b0136429420353db98be3f626e4cb751b922d5a852d0a50ade022c04c801b0d3a18b48be84d502ee064c9ed93df896616929eec31513394f6e2b7801f08da4ece3758321180d4296045809b0132007c85286eb0e224ecc26a852d0a6e437423584b30e721cc49ed8406a74f15d49d353db87ce1b2453b93d983aa2cfc5cb83c3172a2cac1ba8cc6a7af053c0a8819901ed4f5636e8724a7a72d842ad8b6ea7a32edc58a53cf8aea38429d9c08b013602649d98406a79b2cdc2ad8b34a7830c8400f846b005a4f02317c01f003615d441a862f02ee01e423593cb896612942e453c1841201ec14e53b38116026400f801b0d3a37549d7c17700f2064423584b309621b22852c08b0136026400f801b08e20f8c03c8177080e375634e863283fb19c49e0408b864a022c8be856f075a07f43758711275d07f604581fd003e10fc852873b08da01ec2818509277a)) (q (ReplayFast.packedGroup 6 0x4c8c83c9077143a0dd46425129912a225c38493f1011615d4418882905e644a42cc92fb0b9a07340668f2d00810bce00e84e505e544a66a79139094a4f3a44ac897011618e41f3843f2252516c230889523ca1cbc39b86850ca651d28f2c895112e516c230845b011610fca3e86530c720f9c8f2547f8d0e1aac354933b003151f63429128a8f7195403e4895a8b62254894545b8116193ca2d547998862cfaa2dd1290116225c38887090a1e353c86e87390e621a2433883e728b651de41c9458a72f2d942ad8b72a253022c894801d0af64e5aa3ad45527b22e64a288e03135e39f462f8a3b18863f6459e547396be3f645b351e5a88a358ca378c4323c951c618a9214a3cb2d941c48b72a253022c327912898cb1f141b78c64a253225c38887090116143c6a7913921ba129425887390e6244a432991e4a8df2cd49e68d1aa8c7082404951e58a1e19548f2807ca7b32cd480a8b66a3cb22ec36781c3080e0bbc17493e8a253194c8944c85990a380a894c50f21ba100c41991290afa187c01083e727c2150444993d90d9d44a689493931051377e29f8018912f225c04591e50c36377c0e8864f0a1e3524958801f1cf200628f2c08b0c9e4792a2bc099012e515c3f490009e5b0a3400b86ef1e59515e0e681c901220c8c06a51378792310c89b8392a87b0354048543398862cea44bc08b0c9e225a99dc2f72675505e2e591170c6d4fee8048ec127bf006400b8015282d4e5e21682f2a7270c841918094a66f2e5469783a9a7f20ea2894d08f1d5e0054179c2f30c6d423e04c81c91d5e18da44bc08b0ca6022c28784731a924ff41f1843f112e4cdc0e894630c72423c39d9129172d423e33883e7211e2e245c88b9f17362e5c36b873f165e165c9cc82451bad423e17482f70ce218e41f386ab101e4fe4430908f17314cde04591e587c6352400e82f30af618da894d3f907ce22667d088989e5f2d945b98389173522664308a3b146a279c62f94030dfa4e4a44bc01d05e615ec31b88958d3a4d421d4cca710c22e5a179c197039205da045c3e70116225417991e50e121c449f88f2f08c215bc9fd846708d2225c44c9467012a50d439785570fd21de414783a900fa339ca0088452252169244cc89727e206f480e8d5b012a0a3c1d08779059a1fd43f448978ade225c44d88990ef20ea441448978ade40746ad828f07561de444b8ce69e5f22548f2870927e20bcc04583e728de3cbc0e89467266e1cd422d8bbaa66f3cbc0e882f3112a479438493f128de022c1f3944d28ae14fc00c943d28693cbe44a91e505e6022c39381bd1e5e51343988020a3cb51bc9cb93fb05e651c4a399467112a022c1f3933708b2479450980950ce24f7a99bd3fb28ce19c42b783e721f2515c31a87c30a7e4cdc1d680190efa2814a1a86d3103a222c5248e2b19f250cc991547387f20bcaa38d3970ade0bcc44a808b0e4e06f480e8d5b0c5a0a3c1d090f900421cfc8ef8227212551be1fe82f2a8d7225c414539785e6225404583e707c64f949568f2f272e515c44d853f003219c4237809528ca1cec3f454578eee1dec41183ad0c694e5e17b8ba501253cbe316863310460eb43be42f385e64e5c9fd88950e124fc47978406a86b00545dd4f2fa72e4fec44a82f30e12022c23384690d1215bc9f88d5b1e5e05dc03b819125a21de4a1a8406a87b1cbc3f454358c5a138c44987d50aae1b329cbc89505e61c249f8808b272e074473c801924621cd40e88015003219c41f3868928c94fde2ba93f6a72f2254179870927e2022c39392310e624b4c0108f2f8afa3cbc00a52d3839202442be8630a46351349cb846a85e70bcc045889525a64fec9188406a7bf40ac83b52318116225496993fb0d1243de2b7862d0c6243e485293de85e7022c44a92d327f615bc17b82ef05d24fc46ef8ba521ee207441284dd012612cc25892310b4a42940778d5b0ce2100c1798741044e460c45a945685e715bc2d280c501ae0bcc1f3943510f20eec1af8365287a51865a08b9d1e820c548718a48a87b232c5f5cb4510760c545f55435818a0ba417782f306be515c1348382a5a70f8c9f28ddf1556504c3168e790a7e4ac403d92d295570f8c55580190c6a11c4411939780f64b5a6efc2f71eb64b4a44ac08b1bbe50d4a1e887110f20e841ed83dd26da01f4281846508be4e5c338889528c150f60458ddf286a1c241f3943d08c215bc9b6943102ea0eac4148899105e2eee5098671177550f60458ddf286a1c24a1e872f0e6a5134956946aa8db38b47ec546b863e20bc41494698af60082a1ec08b1bbe50f4a1a5465943240ac509545d90724f6c5114bbb97762212a18c1bd286218b2a1ec3fd28ba50f41fc94650e62116c0109467802a14dc95654658ce25184a31c68700315186384808f289a517c956c57d2559517e5098a1d143e283c7d58a04a8bb0f9c0de94310c5a207c413857b1436284c0218a1912ee271401a804110720d7c66483651f05242e5c78b53165a2dc458b86dd0f8a11fc4854c3f973a2d5c5988b75163611fc6be8047187d51265a78b2916da5124589545b9446317c4428b989f57156c7d5545996822e740bf8b2ca89b140c216846aa88f444468185d2a86b50f46ef870901160f9ca1a84070136502475794470ce2513443888790c6a0eec0ca8155214a) (ReplayFast.packedGroup 6 0x3bac96b87d729421ff2a58c3c9073152be2e780c51e51529e37787fd0ef12aae44a8aaaa94b1bbc146877c9557245c55594850e7e01e403d850308de50cc31a94a9215e3cf400d93010ef60a642d283071c29528e85784dd29261a2c6ad549382ce05c4a49807ca817071c0b8836303fe02429b1c36306b64d8c0204aab922e1d24259808b294a118c2d28aab28161fc4a50c68b291d502e34594a097db2fb46294aab922e1d242598aab2816022ca5285a52952138c23184b121ee19c4a5794a707c2207437787752946089c03e9093059a1b448c18305025604fc47954af8fb24c0499a907925aa3f5483b54a78ef21ff4a568289294e4022a56c07d053203bc04954ab906a527441481110dde0102a54c62d274a18d2a52c47107c601e403d862d0c6a072c79e8e7f222e006c98092d70ef6207472083629557245c555850f227a11b42588f230116352497d94852949529e00a907925aa41dc4f083c322b952963ea883328164a2434f861b1eb6527aa50c63121ee1f940639493a0020242555d4a10e7e502c5555043802a410c1b1540b86420c8c50d89dd13c227441e1915d14312aae045891710664a2434f87d5113e5284259873f176620a437794a31556118c2d2807d214a18d43ba940a95570f8c555877b0c6a0bb4a4954a380f211c42d280f101de0e0ca4654a18116245c3ea90f908da1ddc3bd863500f201ec40e88251c82524e88b83629d832dcc6ba8b54922f022c21f8ec1122e207c413856f0afa3524238846f27fa0f8c2598db900f2508433893b90d161a1ca49948d86ba0d6c020823d22215086319919102ed245e48b93a31b7143969b690e5274b072c85253998ce2525a48bcec1291a508439f843f274a19c49cc8b87171e2e6c79c87c5122d4e6621f93a50ce20dac9cc4cc391020d6c524836519854e969d28b9ca8433b04a468895011611b403c807b0d0a1a1c757868b0ce210fc3a486351e7a4e4400d830704760a7c17c87c32842220467893eca93f00548218e1706c5524ea4993ec95771a5c34d8835293a2aec88890ab1e51524e1b29399a73220ec5118c5f2925527641a85cea93720d49a95499a7da525e41c8a2318be52564429493910252463e293dea8072e2c5c98b9f28062ea46b9548f896612c4363548d912a5226316925f07c551fe1f68b3aa8d72fa46e35433a1f211b4287862ca7f70fb45a15007a00e0d6a9f6cb4107da4fb29efc3ed16793b060458ec1103e1a2494453a38cb235229c9c69d0d3e4fea9c8c01502ed4b6634488b1112a1b1a92fc62d21ee02647574ec1811620cc944869f0d3a4e4492f873f087e4b640178ec1002e005483c8a0f13c2085c9cd53918de2081c00b82030fba227c40282f8a5b320cc21f882927260c841918a19012602449ef8a1aa4bf43e4236846f0e9201e4284850f25b24ef490c862d02ee00543ee8307101e223c71e508fa86621946b98c868b332d445b78d05171907f63e28b8c81171664045843103fa39e62bd8e769bbf1a1c2a0408b8116143c0fe85991bbe1c2438890dd0ade39da6efc08b112b143c327847087571cbc39d846c83fb022c329889503fa16641d5808b1bbe0ff4218845b0c720f9c04794451c8f358ca3e4ddf83fa1c442cc88950af60eac847842b085a022c287865500fa51fc2bd8637075a0e841668807291922661fc831f24bd07f62cc8895075639e472381fc875710c4216857b0efa4fc45d283ad0c6e07446ef41fd8116194c2cc88950af6423c04593fd1cf210c4215842d0c720f9c21f93f903fa0eac44c8b96875715ec31b83ab07fe0064a358540a58b1bf45ef8a3d172e35cc5c641fd83fa0ffc34e80189cf32254218842d0b32022c73c92fb290e022c73c92fb112a11643a48309087e166421686590af6423c1fe801f003a0f9c9d193b90c6e4e441d683a12589521e147877c9cf339e4329808a9cf3022c2cc8895085a10ac9fe9487086215ec31c843f291218dc1d68bc31cf1523684982cd26761fd4a45c541003139e61f393ed011e39e2a44c599112a10b421593fd290e10c421f81d103fa4fc45d287d7003107f61f381fca90f0ffc20080190d3a1f6c2a048958116193c44a54858e661cfc236508f83a2423a806d00d16d5520e1928226a87b2094377943ca9031df43bc84e30f86220c99a547d9ad62e5a9e7c6991e5a300c5214f238d3a1f7c7914f2d8d324f3a44ac08b0b32143c21f8d491a9e1c2439888950caa01f47969475a7e20a3ca2bc7790efa514627187e89e5b194c31c83e7011e2e5473cc36b107628945118ca718be51cc1c48d6b16e5226e1d68636912f2f441ed8ff6912b0ff42ccc08b0a1e225c3848711112a4fc444d8e790b3243742cf92fb0ade1cdc39793f1105e515c4148f2d205a44e6191901513a139e600f82f31cf2074400c45998116193c04585991136225444b870927e218e421f8d4f094a1ce43989139274e4f64a2c8389289751445ba51398c361ddc29f87e88b33166489c5129a89620ea44dc895112e1c24388808b0a1e226c17991290e5e4374415856f1052479619083230041226e30d889b0eed44a644a88970e12022c2878639087e44a417986550c9e01f46a7873923ca15642be861f0efa0a3450e8d1b1431516e6218b40a3cb4fc48f242f38af60bca8f2c405106620a49c983210646))) (q (q (ReplayFast.packedGroup 6 0x1027a8cfd10256245c25984b10e7222ec3638671173207f44408a49199251da4b5c12b1fa2245c388870901323abc7a887310e664f044b554a196820fb4a22543b9456266c5f48dc7289150de5ce8b9310721b745158be91b9125ae04c8eaf24621234a1d896b08d61424a1b496b8aea25aaa1dc81f215d50de9ad809700f60a7403c92310d16537c319815502e206fc04886c9041203dca1b85fd045a4c5c1b2943b27be371c5f48a2b10720fb45a04f51825602647578fd1122e3d449e0c56f215d48c60e781c70c6540be8178b669ea3026475780970e221c247a88739278202442be90ae9ea31d2c45d94a08257245c38492311fa204ac399871129d215bc94a94ed0ef2529ca778f511ab6539c2d294ad25aa0fb4a1a54e78d621abca734f51a98e3d441449390a9df15bc94a94a70ef24cd450994ad05ca0a242d28e151ea205ac6ad54ed8f861f6498092d5266a41e483b94eb98ba0dd449f54e9922e48c423494e50255539e9b38778a9cb1a2c6ad9493037e538e3f887f30d9948c648b812b0e621c24a26846b24621ddc3be8eeb0a121f5c3fe94df8d1618cc0df86cca9bb03c42d2544781e24c6aa05c8bb29be17b4363529589c64a52949c7fd27dd44a62719292860720d4a23932f281620a2095cfd1117653741f089170e221c24045874b299a15bc234939d28c6155c095859d0bda537c3598303002e402400a92d5266a0fb44bb89c5143200d41b591288607533c31481a500fa0a2418182cca9c34b547a09334a9bf22ec6ad86cd032252da095c5a50da24b0409f80ed02560d640168042a9bb3f4448b8709087e12cc25884670e7222ec363868b0d0a1a1c9ec94552272512ca2c83890c8a0dac2ad8671107228945118c6d19ca317c6838cbb1ffe446c2da8d33155603ec05980d729be2d141e194dca9bf19c467087c30eee529c312862901aa3d044e854dd96022d14598848120a5536e781907ea99b513423592310eee1df4a6780790036533404c87e8a93f065473f5463a73a1a2ca4f8630a27340b41909138a73b138c9ce53ef8ef23f34a3187e8a43318c431a869d1d5d4646413881f06c6385ca658042a0872294a5a86329fa329dc48b87110de6022c21f9043012e1a7c90c93ef0e9a536c2ac881f104e15bc2be88a50122464425984b10e721194364830f29ba07740e081df00fa0a8c166835d07760d945cb8b95107228b448c943f107228946538a3710ca13fc7e8428387320e5416d82829fa32bd45b0879115563f428c8c9170e12022ca2691910ef953763b9828d0c66059c03e54db9066410c48b870929b34d6c41453ef8d3e025c04c8eaf0c5a207c98752198d3e02640459289103e486431885031d5e1f54a495043922e1c2404590430ade1a2431693ef29b220cca6d53bf802a05ac9df807ca9b715bc5d98d5b1052229406887e12979536634493a2a7df1a2445893ef0faa228aa64d2f117594e8e419925ea087245c388870901161a249d1881f104e15f445294c9275e18cc29c8fcd20854e8e34489170e1218b4318944d096612c436481912745532e413881f047a0d8aa64c8271e9a5022a63c07702d6024c14c546181ce34caa05c32101254fbe75794b50d3a228a9d1ce7f180d4646a058632955734cc0c68d1a922f2aac48b856f27464fba48bcaab2746245c85790f9096612c434591910c61245e55593a3122e022ca6394cb29b221e443890f707761ac433886872246035ca54819f09ba43e403e84b505860b1c15e874528c2529c97394d5299151863e18fcd04de0d94a308ce117d55366a638aab2746245c045847107c601e403d862d0c6a1d1473f81770d0e1a1400d92d729af20749f554d5818a0102a63caab2746522487293efa7de11c2872d0e50d6221c2555caab298e208c2b7857d1a9211c423793fd07c601e403d84b30eee1df496b94cd29a71a2ca1054cd82ee1ff429f8632a98f2254a63868b286618c425984b12321531e48b8aab2996225404594cd0ce21a1c34287430e8a530425984b50962531c40e88250dde024ca6984630b4a52a4077876f0eea01f418194c2a9a70f8c99b8634a98f530444a94cf07c65304a6784dd172a1694a5687c305ea0baca63883b06ca09bca69807d043a024c0628358a9a70664a68c8bb0da152b6a6784dd294e1de414494aca99f1ddc178877ca99b225431690f707c5532e44a8689286618b431884b309620f8c36481bf21ed532640e882504bd531e5118c5f11022e62a62c2370411530e11d82f8a9830054a5e54bfa94e024aa5ec017004152ee5b98b65176e2c62a59c21d0411527e04b87e929254efe3f082890ef14d6e191935a9557245c21f93f9155615bc2be8d4908e211bc9fe83e300f212cc7d094210ce21a249df541b837e05da9f5d49f266f08ec1ad836306f64faa92fc8a5296a18b2555c917011652cc99b8aab2836497aa5cc68513e952de45d86cd037e078a555caab08e211bc9fe83e300f212cc3168635215e445c3439391047622ec8c1837b06b14efe5cc81fd110229244f38cc90dfa4efa555caab266f18e499b4aaba96e506c55554b79a920f8c344862ca4bf497c9b693a50b4952d629c8eaea967245c3a24aaba4be4db42d2869f21490e464b68390922f245c55593a31b352aae48b8aab104615bc6a4847108de0f8c03d87770efa) (ReplayFast.packedGroup 6 0xc3473694cf1e4653da186c81f0ade11c403d807920865404a84943b01361a74186550d97362e1c5c783d11b9d0c3636481e307ca0c34100837b04dd54264138a2907ca0ec2a80c57d104e207c2ac8a190086010452e8a0f27064522a7cc87f1f05347668e8a7097f315f4413881f01163edc095871117f212cc2b784af289a15d4a80848f29e611ac03d8079104e208c045950929f215d42b794f30bfa209c40f882307ca08049fa8ddf0fe21b3409a8362aa1315bca26812b1cda5422a80c575091e53cc2be88231efa29dca805507874e18ca5fcc7110afa209c40f808b17f2541c7db812b0ade5134235850900f601e42ba848f01165434a87c3e529e6209c41183b30402189c9fa86c70fe2377aa86c56f289a04ac73694f308d61424a84c575091e1d2ca1d8ddf0f8654245ca550b93fa1d7aa84c83914562fa42cc55078ade2fe423585090aea123ca2687110afa208c0958f7d14ee53cca80c74b28c61f8c6ef80212877209c4119500a71f50ec69e4bf98afa209c40f808b1f6e1cc423288270e221c24095808b2a0e4e3c343868b0c4e2fe400b538f896204ac9c786c6aa0f209c40f8689114a1f0ca838e6d0c6605b403e828b041208b45ca836b107628ac5f493d51719541e41394b50c56541614b83b8aa0733845094deb8d1237ac50954ef97362e7c5b98b9116aa20e436e94eea9f31a1c35894f8aa03005c11b93f4a08705cc34f9042a9ff0c4411e82f89b9f373c79c54fd97362cbc3e28fd0a9f72e1c5938f9f1fa153e600b93f51e9a0b9c407488f911e20a2a7bc091298153d62e288c2a9e705cc3458632a99b0e9c14890431baa5332a6fd4090535534e7158dc6a7eb4fd400b54cd8d3e005aa54c017052208f4104546ba8d628aa046c6890119527e3ea937ea8c739b404a94498eee533c3f45421a46204526a4c56f108752a42d2412b825635242f591231a9e22542b788430e76422a421c12b1a9217ac8918d4f112a15bc421908ba1f252a2421c12b096235242f591231a9e2254045908b01de066436886c91086212c343868b298242ac049508b9a9e04ac6a485eb22462254a3e94491a9e04ac3a08d4908c612c42f59123112a15bc0459463273a53042f5882f2842422c8558825225f53542224d498256353c23784b308e201e41f193fd1a92022c4179421225e0d7491891170c6618d4343857d291951f62b794a926da3abc89cc0992149353e09594490e121cbc39b8d4f0ade422e41791391051353e09587350e5e1c443849449011643746a794cd2115350e6a183c921b15086425837f2305422e2848735289a353c3848079225e422c897872f0fc61cd440f85750afa123c6ef949f2842534ca3e549f9092213ca6f948ca8fb207ca46919106fe45a2a3bc76f1051512609592058116245a897c8270c6a42bc73f4917905622bc902412b8256194c0958917225e1cc43278d4ea75f371c5c74f5d9eba310a897d12f172949be5a08d119886344462e512f8256439631c8e469fcf329ca3e4fd186de3382738ce7128dd3226a3c8b96977749bc621475b9ac651e2095cfd11776245c09588790eb60eec8728b41171e2e743e28c8926da055418a8fe699132e74384944d191252827f3c3ed1fce3172644c5750c6a42bca4f8c88a1cb3f445dd8917025621c443c875b0e221c2421f85ff116e44bc2b7936d21ca18b42628eaf0132527c5cc81fd107228945158a2313fa266c5f48c5f20b2220c440947727bd44be65c846a9777245c7e8812b0eb61c245dd8733299a11a45ca8b99225e2cfa934c0890dc249a2897c56f10f2518c2b78839252a288c62f8f410ce218c40ca939100fa0a2497387c318b92eee438875b116e1d2a4b5cf470e511d6e39c87310c5f52b45cc412b922e1d6c399873112d604ac045912f17761a142358079289a20d42ba862f0c66445c73f85d306c6123404d823ea25f3f4448b875b12d604ac89793aea84f52845ce512f887e1cc4399856f225e528421f87310e6615bc89787330e6210fc2ff94490ade17b4a1354f186b604b41b1512f968a2e745cf8b3107920c541b7907b225e30faa77c7c518b633e2a24c8391456288c4cd8be918be4164a248dcd1b8e1f147ec803d05be524423e8881037623ac23f89db0d0152461f68b32a8ef145c6e68dc70f8a1b747ec803d045a1d8c0dd82df04f207bc475820913b6025434080b108fe29b47af545f831210629e5c633279605daa11cb8f16a62d8c7d58b70a75f245c3ad87311fa21ccc4b5812b275d4f8e00b801528bd4ebe983944d29420dac41d8a2318be4ebc3388ce1292222129d7c633275e4f2e2be862ca60f2d145ce8b93166240bc18a836f229140b670b911106b135de5b38b5716ea40bc6bb858e9ea314ec2464bbba846473255dc5750d0a18b23adc12b1fa2245c384808b0eb62aec3a588350aea2eec088930700812eee12f902d06420c8c9f189d107da2eea55dc8350aea12cc25293cb15760d943388b9903fa33845ca475b9fa225ac095891701163d44a3b94ef08d21d6aa6dd43f29b5502e6e38b3c8eb72e640fe94a10ade20e45118c5f110219c4a05875b0c5953bea26846b0a1201e45cc81fd091e1f8ca508e390ce218cc2a0911729d218b431a86712722338411d94ed86ca0d62a74c57d232152b680a8b3ea8ef3d443a553c18196)) (q (ReplayFast.packedGroup 6 0x18b4318901b0a06138c0b9828f023a521423783b1064a024ca60446f851e05cc0de8bf5058e11bc56193ee88df05cc92894c0823b0474079812b04ce406c147863102e618b4271808b087e1d1423783b119ba520c3fa82cc88df06f45fa82c706061bbc7a48f4d002d0c0e50c89e113ba34f410b8bec823b03cc095826720360a3c04587090e2204743998e430c5a138c318817320360a3c0de8bf519ce20cc9f7411d825603cc133901b051e1c243bc8711023a0b343fa82eb061d0476079812b04ce18b4271863102e6406c14787090ef23f343888bf9054606f45fa8ce7061a286450d8d3d144a288c6538c5f023a1cc49f7888d291d047604989c5006a011438487790f861bcc3a6874b0faa284ca4083ef1ad62ec444081bb09fe1e44501830311e2454c50f40f381e612946f581e528763e84133812b011610fc82186711fd618d4857921910ba12d4120873f290a11bc2768879226a0eec1d387f1100a372400b85170d2e1d9408e8ac515f22e3ca2283ef07e2231c2cb411d9f4220e45128a2b144633644cd8be918be047482c93c71bae1bf415a888105c61f1455e879307e2351a3b2cb9d06d61d926e4c23705f11d9641d8a2f11b6288c6838a2b17d22d5c5668a910ce22dd46e48d6121d635d416980bf0ec912d690c9043094a50ec43c8671087e0eeca0c9393171e2cb425a8b86a72734f45128cd91f4238e4a7d8701042e1f14594521984ce04ac8218feb215e37ac192808b243203cc9c9948500f604ac13390431fd6533431a4dcf97162e4c6e78b9ea7271294a1d812b04ce410c7f590af1bd60c9404593930762080451c82072a214e4e7d0939f0ce210fc92fc3bb29f64e8c5c78dcf1735410e07984a5025637ac192943b1f42099c045843f286618b4318950f096612c439f84c507c605cc0b6828b07620f6c163939f0d92078c9c98d3d2746497c116830d103a410a9d1cd3d144a33647d094fb278653dc3805393971e2e6c5c387c51811497e5158be91f424e7c9dd887f0e49410e41485a51e77080ca7840f3a87612940958deb04ce022c0798feb215e3cec43c808b025650ec6f584a504ce03cc7f590af0c6a1f8c3a28325074e497c40e8687002e08dc82194a8a4bf04ac133808b287637ac0798feb0c6a42bc3a283250d0e1a149f54f3b8ce20c9421f8b971e76501c1dd921987620a4434380169e7728ec51a89e718be3cec447c1fd110103ce3a283250c5a18c4a8783e302da0a2c079881d047252ca079c7430966006c41485a5040653c407944a59bd650ec133812b011648640b984a5111e1cfc87c93bd002e1f741488237060e0be2447c4a50256099c6f5943b01161d24258925f1bb648640b68325087e4e4c3ee829107620f9418282f9101e080c447525f84ce022c92f881d275512960958267243205cc6f583252876022c3a287430966129479693a30d3a544e41993eaa8d72e3c5cd8dcf170d50ee095943b1efa51aaa84c325295151ae38487111bd650ec9d587310256099c192946b1fd642bc34394a8a99b05b41f2546b864a07941c2862d2a1e131475782a3061a145c116808f299a0daca1b946b107628ac5118be91a0e165c5b68b4f08fe35d440a8728a99b2b1457c8b8f173a511436e83f107de371c3e2808913e2255c4fe82810ec551ae1b5883b145633245f4943728d62bc455e8a8116da2e445a7847f1f0621fc395546b86d651ac41d53ab8256099c9d5543b8256099c3848deb064a1c44a1d94cd10f20f6ca8786870d1652a2a66c709064a1c44a6687392a12543c7f590af005a544634393f4aa1f18b4318850302da01f2a84c325005a0c32a66d4cd2a0f19c45cc94ed83fa38e45ca54cd8e9622eca47543b8256099c3848deb27570c946034deb84ce04ac04594310ce23fac9568a19141e37ac96cc041008653b2902c82921930c9c0104e2f912201f25fcc2670256406c448c3db10f10c36145820884cf099c94d856f04ce2244186847100f611bc3a0822b0e7601e486483e327fa15f4413812b011600841f283b302e638ba448d20504cd0c362b782670afa209c40f812b01161cd4a26830d1cda3eda186c2672536208c133856f0e224374284807b00f215d439a848f289a1cbc095808b061a22443f18bf89c5f209c41183b30402189c9d593f497f3209c41194f31bbe4fd41f2820091231cbc3888827103e208c448884b07ca080457b489191423c6c34e8f4d0fcd0c362be8827103e3eda133c12b061a3df413344b5842e0d9c3e291f91c5d099e095830d10f221c42b78bf907c615f441182670eee1df4a3188912a0d099e5fc8745025615bc86483e327fa15f40458021096a1f8ca798ddf2876005c514826719c7096c17c44b5903e209c2be8bf902560c34010874510f215bc1f188230116533425a820904d22bda25ac2390e890c362b78bf908de12cc1f193fd0afa209c40f882302560c3425a92d91cda1ddc7758a190086010450987c30d8e4e0c67152d9811604ac5fc830d0ade11c403d846f0e7e08ac259807921920f8c9fe8fa12a1e4b62a7bc217165d4b662b7846f0e7e15f421f8a1913c238ec4ee44b58ade11bc25993fd25b10c362b78bf908de12d425990c907c64ff42be88230256022c3a2830d0042518c3f194f31bbe5304a1d8291046e410e13382f8861b15bc1f1857d1046) (ReplayFast.packedGroup 6 0x1cdc5cc8671111e292471587e30c6a3cf403b829f06220be411690152815397634b869b0031395e343868b003138ee7d08b99285a223a719d3f91492279c5c28e2f9e6e3fb45944dcf969e2ca45b68b5f1626156c0604da581e603dc6bb842d0af61a2c39d872f1b4a4ffc31a4da58bd635226bbc0f301ee15ec6a3c4311ced03de079842d0af603dc3164ce3a8fe3ce49fd434fa6221b2207bc0f3085a15ec00e80f7069e18d4857940c987f2d8c2ad8b70987b13fc4314ac398be341ca4a8b57100b2dd48178d74869f1a241a7446f860e530a1a7c0f301ee10b4218811d069e19c421f949908af50145a2434f88b6115c3388685069e2e6222bc46108b610b43998abb0ce24c1c1a7d4972941089e5b188bf16e103de079842d0af618d40b680f7044e0d3c22b846f0e851ade10b8b20896b21e422e8f4e88df3df407b4357867608d21a7c0f3085a15ec31a816d1c5e03da113c45f1c5d03de34480f701e610b4218811d2a0d04e66968a49111e2e6207bc0f3085a10c408e857b215e18d409c816d0116089c1d283a701ee10fc1dd88050fe2022c6e7946b0ce24e8c34394c3003103de40287f10af6007421f845b08c21ccc4638687003203dc17c8685045a0d3c1ab931708de30fa113c6b7100a1fc4045843f044e1cfc3438019096a01f422e93b90ce21a148e489dd9cae1dba485cf9f1c711dbe5a78bb916be43bc5b644b5850e338c16642278d6e007c3a4822708ae12d235bc71108be12d6343807d00320a1c84943ab8a6214fc407413981e610b42bd8635215e10c408e83ab02da19c400f843f0d0e1a1400c813908ae1cfc03e822728320a1c182925f059904e6079842d086204742bd863502da007c00e808b087e1d24183831f096a0ec41dd92f728d6373c183823b05f21f0c3f98ce106ca0d641379421026204e436844b5850e0bc49f9807c875705b42bd841b011610fc388845b08c21ccc22f807d0d0e0a8c00c8287060a0b341d288c70ce21a141d58b0115222b345ce9437173e2dd46bb8b67166208bc1c480e901c247a21d5c0550ce20eac3e1880f05f2385435b822d069e0d5c0a8846fa71e242a1d5ce3911022e3c5a98b7114921b74133ce2b19f104762bd90af252a533c00c40f381e6099c095808b023a1dbc1d581bd0c5a50c45fa84b528660f8c25985a51cee47b440e8f3a875703cc94d812b0ede099c08e8feb0c6a0e940b692ad01e6022c23783ab1056231c6d2820313ba3cc423849dd9056277425985a529e247b24eecf3108d9231e3848828908b20ac4568ecc875704ac13380f30ede04741dd8671087e0eac25a8dcf03fa22045238ca7280e2e5a1d5c11d0256099c079876f1fd618d40b68f31075511be23788c68edf047407982670256022c3b794312a1e0c94982476f908a1dbc463cfeb0ee92116237876f864a0ec41038e7688df1cbc181c6f11ced047607982670256022c181811d037a18b4318901b17ea05cc163846f10562284452876f280111be28183ab09c611bc377929288df140c1d58020823b03cc94d808b025638cc08e830308de022c0958e330eea2114045812b1c66099c29b86291bd60f8c87c84b30b4a0e8c0cf919710512116045812b1c6603cc13387090e6a4a54463944d074618a41dc8ce7051e21148cb819f0b610c0e133812b01160c0c80d828f1c850c0e181808b02562fe45618774896b1c2473b4303811604ac5fc811d81e61cbc095873b21f24ab44f0873d13ba10fc10b8c5313c6317c04a80930082010c13394330ce242bc1d5807b00f2022c61e40f381e6099c095808b023a38cc18184b51a8e37ac95690af01260254a60446f88de008225ac303011604ac079811d1c6612d43bad2ad004112d60798303011604ac08e8e3315850c0e045812b01e60474719867104ce1dd418194850a064ab431a8a19074e4b643bd87c30faa540a181c775011604ac079811d1c6612d413383029c6739b4314876486070c0c40e88251bd64ab47db4deb904a18a47414303887e231c1f188c70c520c7c1dc82950ee60c0ca5194668eeb047433880f304ce04ac0458bf90eea521403c807b0a064ab48578a1900860104049809525b220ec5118c5f187b30f440e882506c530f6a4f937f1c664cd25fcc3251dbd1dd625a811d01e604ac045843f17f21b4c41283b107663c5c3ba817525fe286471d89e097f312d408e80f304ce04ac045843f17f211bc1814bf98ce210fc5fc862907660c9c18144b5823a03cc133812b01161c243889295096a1ccc61e8d47918e140c34484a5918e18a43b2929507460ee4147829500fa067c01084a528cd0e8e19383a319bb024c72e4c3d987a1a245f6d449158718a486483b2896b1c44384811d01e6099c095808b096a2b0c5f68c3d864a0a5c100820897db2fb43388bf90c5230f25fcd2ad215e1ddc97f8a1914261f0c7e84bed8faa1ddc314805c958703cc25a82670e124a5408e812b01161a24a24862907661d944109204896b1c2408e80f304ce04ac04584b50e62231c281944d063e231c31483b9051e1dcc03e819f29ce1692463c635074e1df225ac709023a03cc133812b01161d2c25984b108ca49ec94a8689289218a425a8765864a541225ad20510420ee4147807d03365342252c1cf01a911be34f832702ea499ca33411d81e6099c095808b037a)))) (q (q (q (ReplayFast.packedGroup 6 0x25ae7a783e30ce21cc4399896b16a62e3c5b887c5212738c4682496b8ce225aa821c64f0b4125ae41c8a2b14462fa462f8d071102221467e87c515e22a045a78b6d165243ac23f8d6112d635d24eec9dd28453fb61eb91009e9f1a141f1496b836e20542b3896a9b4b20d49978da487c70f8c2b7808b0c9e32342d08f3d8b5217b48544f3b8f8a3982743c4df0129369640e84710ba51dbe1b58d3d1446332462f8f3a87c70f8c398873301163a1c79e8aff07ce0c7c3b74affa88a358c1b58d3d144a28ac5118a2f199231b45f48c5f1a0e236c79d947316022a445668b93166250dc5ab8b9f16ea40bc9ca899f0dba264c1188bb100da35d40d788f1186236423b7cf4f0ede2a245628af916c62d4c5cd8b8f288a2dc42ad83f107de369423f8a3b1a16267c57f8bb09e9f50dc1168f4e8edf34f45118c5f14562fa4664836b1e763d3c1168dc716da1dbc43f8ede9e9f0d6c1b18383027604cc1a74f3d903a207c41087190c6205b41058a391ce20ec41f3944506d620ec6b18a251456288c6648c6d1292266c5f48c5f1a0e51cc79d8b0115222b345c98b3116ae2e7c5ba902f272a1b744c9828514de35d45d8847f224a06bc3c588c29e773f64797caf1157a2a047c18b909dd711c44144e8787c615d43988abb214206f441a8d4f0ba539c616383e487c7194432a807d054618e4398873307c62a345648afd16ca2e445978b9b173e2d5436e87c529fa0dd441d8a251456288ca778c6d17d2317c2d68dcd26e243f47ec847908fa39bc1f888c12076445406f8d6c87c71cc41f186391e763a1c6d2ccc91ce234f423f8b5287c7022c39987310ca2195403e83e30c72369423a8e871ce338ac6648d3d061e2e726d2c5750ba604446a7c471011d12ce16383b488e31ba4375804087c718e440e88210e3228e416383b107ce0f8c5c88b9b28ba2e7a1f1c3e707c63634a2243e3903a023a187cdcd171d03ce2bd801902e618da045c0f30ca6022a095c3692349022e7388da501e6143c18784731a9e1d04238857b003e007425993fd07c604ac04586370caa445c0bb8097037e08fc367884b06b139c66d280f30a1e0c3c6a7861925620f8c31c843f0caa01f4a4393f91f424b145c24d4f9b4a0c3c079850f08e215ec00e847309664ff41f1913d025618e4045843f0c6e19547758d471a9e05dc0df86cf11623cbc7388b949dd703cc2878da5061e11c42bd812b0caa0f8c31b801d08e612cc9fe92b1227a18e421f8d4f02ee505c04c81bf0d9e3cf477594489e7b500c7a793ec9a9f3694079850f061e353c95883e30caa01f4a438639087e392e7978d8d07a251aa6a7c0f30a1e369418792b1011d0c3e0798653061d2eee41685d2861f2eec0458917061d0e2672593d4861f03cc287812b1b4a1c441c48d4f0af610b45dd86190e6e007c00e87090c6e065c0bb807d0132025ca2482a1061e4fa25ddc0f30ca60e246a7842b085a369409580f30c723cf4971843f1e5e39c45b18b4117762dc27e8c8651e5d3d3e7388f2e9e7b0e246a7842d0af604ac31b80f31b4a116c2158639087e3d3c5d287c31e7a3cbc7388fb7a4de2e727a7c6370c7210fc79e8f2f1ce2509a79ec1971b3f445c6cf4e79904e18848c94d479e0e1af479643898e221c246d280f30a1e0e2473c90dc900f20b4925438981e6194c6d280f3071218e421f8807172a363479748078e12023a1c4c12b01161cbc70987111b4a04ac079850f0e625134235857b085618dc0cb817300fa0e241ed8ff710061fc46a3909287131c240478da50e121cc4a2680f30a1e04ac235857b0c6e065c03e94870e2218e421f8f2f100e1f0c1c48f3b96e20dac79d4389871227c45f48c6d145634f47018b629e7739445b843899e7634145a98389168d3cee5c7838916bd3b7e9ea872b08fe2d3a403c0f30a1e04ac2bd8637032e01f40b9842b0c72022c4038e3b00320a1c17c82cd045a0eec4328a3b1c56332469e93af173938ee2a68dde900f201c182948a9c674a9473b4e1390664a221d1d487051e188c27180f723260e8c1da4d47850e522a561c0450082172a30cc72f0e7611ca1d4c2bd0ef904ae095808b122e03cc3298619158603cc30d86710c7210fc44a84311cae533ca01888f0752291a30cc12b0e6a1c2456180f30c361864338850f0c72193c343846b28922e644478a47194e351c6444ac3825603cc287872f0e76193c239412b81e6194c095429f8fba49f2095c43f01e618e434286891b4a04ac7978671172a38cca378f5d173104ae079850f0caa01f435486ab0256395c6d2829f0c7210fc182880f0f862b0c71986890d0a19c479794031102291c653908e958704ac72b80f30d561aa4287865500fa0c1440782f1053e1a243428da50ce218e421f871108b60b347198f2f158628d47094e3381e6143c32a807d0c3a022c1d24da58c9e03ca463cb9b16820f24a3543a5863e464a14fc12b086203cc30d94cf1cad04ae079808b0256143c30e924f0c32193c238846b118e1cc41938325004103de192828b077103ce079801d0af610b421880f7074a0a7c3164d778bd60d3a1d2c87910e218d48579401074a315214fc0f70116245c6bb8da501e610b4218811d01ee022c338843f0d0a0a7c71d87410ce2115c719888e9c774fe421f8e3a9d073e84a12429f9cae10b42bd801f003a) (ReplayFast.packedGroup 6 0x3c0c27f907e8e1f27743878c61171e2d041f683c9288a3f642ba8685148e18c44b6815528a5318641c85ff144a288c6538ce512da317c6308c4323f613fc6328fdb165131961e4831507da3f8c1b78fd9110622146338c491e062bc455e922898c3288c62f8a2b17d228945348ad916662c7459e940b06de1f147ec8dcd19c2341423a852508f219c40dd8b371e8e15d441a83190ba6285c07d810d017233545834bed86da0492387c6390e1e2e745a28b9f22862cc2387c70f13bb2e6c5a18b91165e0fb4632470f8c7239ec5c7945b168228d41f693da875b06ac3c0870f075a407c3d1816d063e44044ee83bb172a34f45128ca710c62e5a4eec3b7112e1db433892ad0c6a209c2bd83b707660a5c5f64897a03618cc413876d076d1c1e41d8c6107c707f444143ad8e1e06ac383878107c61ce40478b9913ba1ef403c85070a2614341f28897075a19c4661c88f15ff291c6538bb1172d0eb618f87e30c6618b40b9881f0af60eb42478ddf27d5277615f82cb112f0c7c04783b117320f9c0fe8cf328890f8e3a58b9903fa0f8c3de80790a0e144c2868b9506d63384338863311761b1c2fb94b687c72e641f182bf0596390a387c1ab0e1e1c3438387970e661cc43d687b9112e19c40b6831f011e27741d98f1711320f9ca548aff25f645f24eec781077601ac0cf923713ba2e748fb8b9e912f05b4557889707ce023c57f4aafa5f6356a44bc16d0ff61fe418f83b300d618a60cd86cc8c4b10f404944b7a8ce06f21d1ce8728290e7634e92b2844f432c5aa41ab811606ac11386e70e320e7425b906f07462f4485383dd00fa1374956946287471b9c16394750746429a25bc6e70e661fc451c8778873b225c4384227844e18945cc42278c4a089c5ca4311898a1d8a113c3110e72089c37488230c4a06ac045865310e221e41ee83db00fa0e741d093e7257218c426a86710d0a4d2c1fc93e2873b1bac412881d03fa497c0ba81bd077219c414d823b19850c4611386250356022c3a586eb0dd2209440e81fd0ca621e41ee83db1a7a01f4511854f18be145418886710c5222241f384b68623208c0de863107424862113c62503fa06ac0458719073a2e3c36e83110e72087c1118b5317a221c443c83dd00fa39cc50c857d037a4d2c3388685044d0c460d5808b0e3218943f1874b1472194c43c83dd07b60c4403e82250a9e07e428a84d505f21dae1fd9314873b06ac04587190c4a07f43b5821f0446096c1348bd110e221e41ee807d1ce62abc1d0839d1dba06f43188041103e0d7a557caaf1dba06f2739c57b1ce2136435a91628ed706ac04587190c4a07f43f1874b14721dac11081f917a221e41ee836b062201f441d854f1446145462f84d51ce60be23b5c719044a0b1c32988788c4b3df40d544b78772490c9b142f9864a0ee417c8173002d1296193876a8357022c0d584b70dce494431284a4a0df15ec93744a5a0de44a425293f103a241da928c6e7064a39b414b925109ba138c3bc822100fa1fa40b693f10ec941be837857b238f15f450c506fa4de471c50c4bed87ce5192312c4b70dce06ac83791292892139425283e727e2074400b9434894b44a4a2484e50c52189430d84dd0eca12945f6506f907212dc37381ab252641bc5cb52938af615f4a3184e30c564a4c14b87650ef24fc43f452938af6507a837c08b035612dc8378a25194e1b9c93791c728c64a4c26e84e3052e08843bc901b00fa1fa49f88ea2a38f0c9c0ba922b037a18dca3a93f109ba138c03e91c700294a4e045926f012a024c3f48779051e235c80d526f89ca10f43bb853d2891494673682970412138c3bc82f50fd112de0d58b99035612dc9288b95104a07f492f8c3b2455497e37586e9004112de0d581fd24a212dc1f394111105494633894eca3371a145b844b7863e466c04584b724a21c6410f9101037a2864872c57b1ce318c4316816d09b201f225bd19b0356494425b821f1ce20a6ca0488292456439431886370a0a493a872c29b281205b403e829b01261364872862ca4a3466c04582230e31492e31c84c50c59466e0d581fd07c6466c40e88250dd648640ba922b0772464c338829b05da330c5ca522b82ea06f48c99100a4331bac3748825103a47b6238935e9ce30ee41d8816d1ce1466e0d5919b07c70f8c5ca519b896e06ac8f68225064a28e48cd5205a20212ca8f6ca39058e2e541f18e42896f022c38c44b38d9a12dc36543e387ce1dba0d5c08b0e6606ac1f186e712d60d4499a817307f61d9438c8a39096608921f1c1ab0e66022c1f191eca38f07348e351ed8dce25ac1a890770e3205cc51c8bc323da08941fd8764a3db0b1c11083b7064e286283bc01520ed4726880901aa38f068406a51978ab636b21f1c1ab0dce0d444b5873301160f8a88ac3e70f86318a1f1c6e710721c6451c87790efa1f0c63183e7222a0f8c0b9882707710f8e51c83e3222b28e400b8225058e390a1a8c7d906a14406328947aa19348ac1124f4fa142174a770c0192222471a4b5c4e30fae1dda1f1c17309664b220d5c96b0e622d5c3998b31173a2e4c5488b0107c619c47708b75286e11fc6b088391446341c88290eb1aea1f1c2b38f47035606dc9ca4ee18d2e1a6c99a831f106a023c1fc86e90dd6284c0ba8ee1258d20165ce86711072288c68386851009)) (q (ReplayFast.packedGroup 6 0x279c72681f71e7236ac60584fb0566063c28f8fb52445109e3e2883b26f228945158a2317d2317c6e68fd90a4a0fbc0dd8089123a25041c58235084e07c44c345af944a28ac5118cd9194e2fa462f81f71e7235cc6d58dcd0b8a3f6415984fb031e45c2213c5250b5e109c242458383563e842c1885d0bca2bc455e8a8117062ca474a821706de1e0441d808b144a33946598b5f041f085c1b7883b144a336438084471d2a13f45158be9129229bc51788db1446317c67291630f9e083c1f891cc841f0dbc4788a030f26018c97e8319041d473661887931406282447888ed25160f3c2095163842e0dbc41d8a2519b21c042238a2b17d22524537914386de20ec5158be921fa1c8c3928a2318be289467088830a4a06ec7378f4720764a32659c659246e21e406b8cb2a25306fc671c19103c52ffe2aa85dd0d8d17963e2858303561d2471c86710bca15bc32c8c130c621fe404585a1246e17c485445e59a7a28ac5f48dc71446317c7ec87c51c7237344a48a2513fa339466c836b1f4217fc2f28cd705be06ec292803b1bc62ffc56a8b2111e202246d88d91128203a452a823497ff378c16f852522560fb474a821717fd179669e8a2318be3f641f38a2b17d2373423a8dc7045a1f1471c86711f42338ca3f8835274e0c7c1ad85e50705416e32791de931720ec5118c5f14562fa46708723110639bc20e898b08a1392e88086c69a8314940dd88fa99c71f1453e8aed164e2d745b5836f107237bc2ad8ce11456288c18c824b0cfe2fa46e38dcd09023d1a3b7c21703ed160e0d58fa10bfe1dbc69e8a25145633644fe8be90b062bf45c48b9127f62cbca7e90b51b8e3734a7b838507de378c74a852517ff39bc380878512a2268420e918f099a2ffa2c1c1ab1a7a288c62f8a2b17d228946728ca719b21dbc1b58fa10e92160c2b78ce315e22af45408b83165235ac9e185c507e245ec92483d1042e18e421f834501ae06342d188e70bae2eb48a98b6c99c7160c0d58d3d14562fa43a487c51b9a38e423a867119c534764fe8ca71ae6492c6054ce38ade32342aa85e90c9e477c1a787f9037e064404581e3097604f42d14583835634f45118c5f144a33946538cd906d635043e28c5d035634f45128ca706d633646728d410ede34746538cd906260c7c50b908f19c6160c59a4d1d835634f45128ca706d633646728d4114562fa43b783e71f421d242aa8d1d2252392c6e38dcd045a11d41ad8363070604dc82d51298aea17743428e671052334c2e483831c3a10dc08984892919347640f88351a3935067d08b8316522d7c6b593c307a2085c2c483449a3b34f45158be9144a27f4653836b0bfe1f146e38dcd1c720b7c29286710376350468e85af130e07c46b586390c5a13146058aed06323d7a725c1ab0e9210fc0458e4b27261fe431c8671291d3b761b78edd1075449e08884870089432e6e38b8c9e2f1f1459e4d299ac647ea2e3ccf107c5091610585c6835706ac78b8b9883573c5c5ca89dd048a34a43cf86e70e32082c78b81ab06d620ec5128ce51b322cfa694cd291e2e2e52837cc5d166934a66968a4920de06ac78b83e327be1b7439c9491292a07f42ff8d2903762fa467c87230e4a00f423e82df15ea23ea837cf17035652b261dc0990d163ada0d5c245035632b41ee816d1e2e1e7c0fe878118762e3c36e831f076e0ecc13c83e70ebe3f645008a4a987707f418f8c3b07653c5e12283ad8f52194c6dc4245875a09145cc4edd813e28921d6c245075a2e52743d4510ef139d608280409a832b9455888fa99ab1b7c3914bfb97f63a1c11e94568e1f174c25585cc875b20e41d682450e1e2cfc37383ed062a335204fcce5194e47ec04f8c2099ab2e5c617ca25194e33241e491fb0f0233ca387c3ad048a2cfc1b581fd260509161d6870f048a2e7c5a287330f2e1b9c4ee831507921c645ce8b3106de082c6174be582d618c2122c3ad0e1e1e5c398873313ba33545cd824516a52a8e46889ad09e909165a0831507922cb4373874d0de60fb467989631c5635045b8847f17ca2a8c5a0831507922be454488830e56291c1228ca712da0d0ca2d909b10c6063427f91b497cb258c5f28c209a8315d47338b1706da436419f8b6301ae449a679c96f14920e4c44182791ce933561d6870f0f2e1b9c4b587310e66277466a41278372049a66accf319aa3502631c47f14562fa46318cf90e560fcc1fa926899ab20e43738cd49d0f07fc5fd4e7387920c541c94cd59446317c66a4d418dce29a456c8b4316662c7459b8aa306de20ec5118c5f22a6341c5158be908fe33e47638ce10e56205c36f81b91e8e02cc56f4cf38bfe16b46798ac915fa2d0c5978b5507da0dbc41d8e67144628b458c8c5f1232011c441888518ce1f4447d928b26e533ce41a85750dce33cc3428e671a8253ac3e1877709ca428499785d30226529c0204d41960a0f2418a837120f6485406b91cd164133ce3738aa3163a0dbc41d8a2318be28ac4cd89491666338444181bb15b22a942d685ff1cce2c1c023908911f630e423e849e99ab3174551c7c31545049e0d7812689eb127424f84f50a8931960c681891a8131864d0909893bb1c34045470f875a1ccc39885ff0e1e2c045488b9d168a2e7c5c98b31062a0f241b7907b107628946538ce5142e310c8fd8fe30b0a) (ReplayFast.packedGroup 6 0x440403e81bd203605b488a89e0a4bb4734147925d1ad618e40de8631273a27840b99294a58b068403e4fb580963ed42b785810ce2473439f85ff0c9e32349ce81bd203605cc1519295006a25dc50289c514360dac6c492b18daa2ec41b58d6b0f1a20ec83f8a2b0ee22fa443f81bb07de1c8c67c852511f5497641388230ef21df43e1862b11060f9c1dc522b864e48ac92e8014a39b1bb4272896b06a203ca88ac82322293ed60458f490ce2012c39f86d5239a440403e8727037a406c0b688230ab215d441c8a251456288c66c8c6d194e2fa462f8cd7239644544e28a1b143a287c8bd8cb30b8a092c7da5115852e1d9488a8778a39b1b5433882410bfe0a3c1848bc3239a06f45d486ef043a0c949d052958dde0d4400b51cd851e2f0c31c8d8d23994a4e411861f290d47361518241151a2b2457e8b5516ca34c422691cd06d620e41088d1b0776289451588191fba339449e899b1ff2485446f8d912433012427c84a0a39b0b34252820b043a34c45024f498aa647325d4c03512ee271450d8a1d06d64862025cf4917521ec45e887990ff2012c0d5921325253d260258b9b17521e0459681ab13ca2e1a5d4c04b03563d245d4929396822cb45c38b8f0f8a31745248963151d2ea67be8ba89e93366c5d4c04b17523d22923cb8f0f8a2be4544851f110238b41874f49965a06ac5c38b9b171e1e0c4f24ba983561d247a48ba891370c7c2b7889b251a3f443eb87d920ee05cc8c98aae9fa32efc50c86ed2685226e1fd83f920ee138c3eb889b0ef53d2604590429753012c0d587491fa22ea2657c175064e48ac65783b90d360a5400a4bbf8dde0c947a44ba98356012c5968b87042e2e6c3a483d106ce48a49238b6317361b5457c8ac515122dc42ad8ba90daa2efc5248cfd24dd2efe4b191f922fe248c1a2844706322efa946c32724553f465968b8716c62e6c36a8af9158a2a241e88367248e2dc433e867f0ab64a345d4c44f0c8a302c5d48fd0a51b48a410b86d524de258c71591f912460d149048447063203a4a64526f94763e0c934c3ef22c549464b18f82a4971f3c2418722a48f1a14725524387f60fe483b5229a12e40765d4917a8b074bec80e404b83561d242c1804b24521e743fc87fb1e264bec2f486d10332448a914c04b011606ac82187489fab1e6c26e855108c6195c28a404b8b06366c025498b802a41e2107d1f11e1e4e32025c04b0356160c3a4820f16ba2e24593855513162ae4576874d06ea3f5441d8ce1167628945118a2f0f9e1f446538ce518be236c4cf888507ce0fc418f8bad11e2270c49391f10776218c43286450f22084c057834501ce076a107c04b041e2cbc5908ad5154229949218377160a399c41c8b23144a28ac511855b0496329c5f48c5f22f617149145243907633845128a230f9e1f446538c5f22f648a69118884a28733f47ce8884841f0dd40d5883b145625242c187490096450c10751f187660ec40b691f0841f20ec5118c5f1e8228ac5f492090daa472c5128cd919ae15544c5820f16ca2cd4659909719c233f444287c307ce0fc45d6831f11ce05f4789807d2002464c147817517862872107c6d5107628ac5f491cb144a336466b874d2452425c1075229907628ac5f492090daa472c5128cd919ae288c62f874d19fa22141079223994e32cc8b1404b8b06366c025498b8f36022c8e6404b809606ac2c1874913162cbc59088391446317c5158be90b8a28946598ca718da2b545508a650ce217fc8bd90891c96319c7da8b22a43320ec5118c5f14562fa42e28a2f11b628946598ca7133e45ec84488ed11ce319c4ae8bad060206bc20b4e4b8aaa177441a8cd302264da490c879d0ff2392a52fc6ed14bd48662ba8835274e173424484870222529c561498b907206ac3a4804b1316160a904c2310fa249e28fbc4ff0df947c6147807ca39b1e6c26e86510a291dc651788db144a329c1ea877110c932ce6538cd90f1a491c940498b8daa28ac5f491cb144a336466b89490e9a450c4c5820f16c9262e36a8a2b17d2472c659898aa39700f401d87289967288c62f85ff144a336484b908918ce1b546058a2b17d2171466b8ca718da12547da86d5144a3364605909719ae28ac5f48ca7042e267c38088e71b2223a4223899119663f7494688c4a1131b545128cd91816288c62f8a2b17d2171466b8ca718da21fc0dd92790e4600ec2929088a2870dbc89550899f6a23ea4c5ca2318be28ac5f485c5144a336466b8ca719921b5424a8aad0d6e2b841b792490e0253e44c5404b8356160c3a48b270096366e3298d9a809720e45118c5f009516ce1f78882849b137428a416189fa2182025cb8916ba450c41c8a25194e267c37086df102e20543698a2b17d225246728c6d145e0dbc55c8aed14fa12542ff91cd10fe0fb40dd8b3b23e2472c11882d521121cac126808f04262dac2d9816111be364402586451b09058648d8bc502c2030a8f8d153011e2daa8e6ccc906de2ae45768a7d1f05472e37086df102e06ec48e91f11189450e5ae883914562fa46648ab915da29f42ff836f1f0621fc1f781bb0e46450c292848111f5410e2b785e92085372e21f8dcb0115458e4cf91ca9f6b19fc5d688e70c8e48244324cb3801608bc24287289817113c3c686fc8bcb1484911451f9102291c4fe8ca71492))) (q (q (ReplayFast.packedGroup 6 0x2b745998b47107228945118ca71966317c2cd899f22851476293851d257d133639f84cd169a2e245ae8839144a288c6538c5f1a0e220444287c307ce2efc8778b6b195e278437684e5148a3d143bb877f02da0a5472e925c899b1d3439f82410daa13345468ac915fa2d545b285af089a34c410c8211127a13fc3c98a0314123f7497b44cd8daa1cfc12085ff107228945158a23145e33646538cb313362fa462f88db0b8a33f444284cd19ae472c5578ae11a7745ec1e8836b19ff35ac1f8907f18c302240c49354955f336466b86d5089a34c46c09059056a488a470c99f042236447ee8e1f118f0ccc2c744cd968e2b745548a6d194e45ec91142938526360219cc79b01163d22149c78f244503460d5804b0e7e17fc0688ac515f22e1c5a98b9b0daa0a4c5c787830f8a0ce45b188e11682231c8fd844b088628ec51e8a351c56280462f830f0eba220c2928c61099923865c78cff0f8a1b545a98af9158a2a241c288e113e2291c1878dc71106149416f81bb011223c44ab8aae99ff40746f14aaf8f06463c436875f07b227fc6c889e71b810ce65c787c5170e2e6c3c18af9158a11349208cff1e72460429281bb13c623ec60f82df1b8d0a4e0688b9b0ce2012c19c856f1f6a2d0418a8d3b25f62abc393862d02aa1374271807d02ce05ac83b8a190fb20c1c1498dc925fe0f9c3c0935c9a7706ac3388d3a9f6b19c42c1879d113534ee3ce8e7a867303445cd81ab170e1b54025873f16a62d8c2268d3b067245ec3c7919c86732a245628af916820c5436a83391476279c73e89231b8230742b0855f04222314474864701d2402a19ccb41062a0f2422686d510ca191419c870113c627b470f89690b0a0d0a19ccaf9133e2a246c8894f12360c541e4844d0e9a1b5456285ff067208444d78fdd124625bc14181b52026057a69dc0d116c62e6c025873f0ce234ec752c7f90ff61e745d48f129a7734ec8e6808b1e92440403e901b037a05b44118a190eca0a5c97f81c329c61de269dd1cd00961cfc5a981ab170e113436a8af9158a2a2415183091a763a946b58a3b13ce39f46e091069b67164c2c580e91b653a968e68639037a2fd450c900125fe1fc43f981730d9a070c8c94d41a22a3c4a69dc28f094a486450c4339889a1b544cf82111b223f746ae8e1f06322f1423c88f90a421342068c1ab00961cfc12085ff01a23e8419c8aed15723e7c5a68d3b17050ce606881ab1f42012c39f82410bfe0ce45648afd17222d5485a8d3b907230be5128a2b144627f45f48c5f1b8e37347ec82df0a4a39bc23c81bb123a268419d896103de08d219cc33901a2012c617883898c715bc2d04c2f8e7e289465385ff11c22d3c8bd8a81157a2bc45128ca70b024ac2470c56f0ce21f1468e4705a50a08d219cc0d10356012c39f85ff06722bb455c8f9f169a2e0c41c8a2b14462fa462f8dc71b9a341461745af9a7640c219cc0d103563e84025873f048220e45128a2b14460ce466c8be918be2a345648afd17222d545b290311b8e37347ec8d31089a36c43c38c62867328945158cd918da329c4cd8d41067216bc5a78d8122f623822d7c7830e0a360456e85ae9a832d7c5708a710b5d318e16f81e722e239bc81d8aaa985f3f6416f8d4091c31e0c3c6885f15e22a045a78b5f089a191c20488e711c226ac0248518867333646368ca71ae621945a78b5f183a113419c859281a30344789879d0ff61fe433881ab00961cfc617856f25f62abc316819321f248da617c6711753440436386cd03c2064475285fc81a33ed433881ab01a24b8c5d48c2f0ade4bec9808aae985f3ed40d58ba916762e24025873f169a2ae457680d1011619c41208b5d107228945118ca7062a0f2462192150c722c447a4807d03c20d3c2f08b6b0cfa156c70f86d3185e21fc63153018c5a137403e816702d64bfc4f04ba981a2022c7da874d0ce2012c39f824121122ea45468ac916aa2d945a186d51a6220e45128a2319b240c415a8315042224f470f8fdd09fe280c3c950898ade3e3697d8aaf0c5a13743f29236975320e47da80d1009609045d44be5a2f636425d4d2e3011619c47a4910100fa2f940be8a230ce217fc8448ba925fe059c3188559062a3e32844ca2318be28ac5f48a25194e17fc59a8a69154a2b644e8917b1966171497f8d912112069c63388f0a5ff1bbc4b58e019c02005a97bcaab11d94b8e00f86ed264d2f962be8be49c031f64a5340d19f6a19c40d580d117122cec5768a7d05461d3473d8b5d107228946538c4323f6267c32291b481a33ed433881ab1cf6034221ec6ed09ca10f47008f449cf715bc03d864f191a1c9ca7290a525b90a267ee8a0281a339ec7da804b061201dc33892e30afa18c49ce911702e203449c8930105121de440e83e1059a096c134835ea5c719c439383090bfe09041f08ba92433087414682cc9cf70a8c3a6804b0e7e090431c8e7b127b2a345648b5516ca1b542268d311072346c1088a25145615842af88c51fba31b449e899b140e237c2c9879301ce486296cc6ed09ca291294acc4313a13ed633881ab00961cfc7da87810f3a3c4c2c1816d1072289466c8ca724ba40c45c4525d8f02218443186390776225a818cb5520622d9288ac16d220218a444b4fb583563ed4338808b1072288c62f8a25194e2e248e68f4924ba) (ReplayFast.packedGroup 6 0xa3c8e687d70fb2129499a8a1302e62abe19283b694db0a3c8e69001094a284a501c653242518a63fd862900bd271e17783b2927b0c5470f489b862a31c243bc9af1b09161e32c8d5909eb01bc438805f1d5206549b69236887b155425986c7037e17dc0f1430f898a09e43b141439e261f647ad40d199b233942c38986817f35f40738d171449012e0d5804b0e7e10f47d080d116a62e3c3e284f5017d04be70e8327105102fe05f830f0cb215bc21e80d100961cfc0d58d5b0c5a304c87c90a10ff248dc0c9812f1b3e5282097c6591ab648dc06388790ade1684316817307b649ec1d090a91ce213540978143143241dc11b8358861f10f40688b8f0f8a012c39f8b5303563e8418784f58ce2379c5248e2b19f2466a187c1ab00961cfc05f843d01a2194c5c38fa111362d045a98b63089a2e3c57c8ac5151222dc18a8fdb1492291c4f38e2b124625b427a8f37061e15643c0847d213221da485c94f231d034621e80bf01a23df49cc40d1887a02fc025873f0356194c068890b170620e45118c5f28fe3f62485c38510722e0c5a68f9f15da3e842ff8a251456288c4fe8be918be371c6e693c71bce3f6416f852508f239bc2ba8951134218b44b084c5231e0aac3ae40d1887a226c0d5804b0e7e02fc3298fa1048217fc49e80d10f8a242c2b78d5b2912304c91b88390ff2064c8528a2b144628bc43c911725722fa462f88db0776472c6e38de7045a30bc1ac80a3014a0d9420c490b8bfe20e43e28a2b1446266c5f48c5f2396242c6f340d1927a10f40d580bf0ca6271c2b780d0938f3e845af8839144a33646dd8d80927b012c39f843d169e226ca48945c913702fc329889a921730bc570844d20b1226e45b921285133e7c14445bb857a21e22cdd2ad1439147e1998d3289eb33644c392070e0110f66cd80be851351fc441426d877a0dac208411b862a2cda068c8b7182502fe0d585ff01a202fc08d8b87248e2e6a08dc5ff0356012c39f80d1017e046ca77826d1f3e38c49e3426d9f4209041448e5f04da11fc6b0883901f600e45128a2b144628bc66c8ca71966266c5f48c5f11b6335c08f8caf0b8a2444442822d07ce06dc1ac8089175a0d944ae88e71ad60f44149c189137509b65b68a7515ca09b2144ca6d15ba2d3c136c7c51102147ca20411b817e0344025873f0356046c0d58aae823f1e3c6f982b310c5046e485811b216a38e208dccf11f4222044428cfd0f8a1f445788abd15022d3c5af8839144a336414941198642271a05fc04b0e7e02fc5a980d1173606ac5c386d515f22a2414485810bfe2abc5b8847f02322d047a08a49148e279c4b189bf1c56329c4b68dc1122208b42cd8d750b76516c40c80fb20fe3c0c0c28365133a0f9c1ac411980961cfc05f8b5303560a245578b7108fe193c2b7939d067203445c386d51406046452489bf1c56244467c843d045a1f0c2dd80fb063e490c5df8c6304be0d6450c881d04da4a349568d010eda385208cc47f0c9e2e6c36a8e5f15f22b141208881110a1f0c3e88c630bda2c5c1e8836907e223ac468808913aa26b44ae811f12f6265c4de84f51aea16ec08d8119103226ec3c78ab2823f2e6c2c085ff19b2329c6e08d6b176219243c0817d113633fc03e40bf835602fc068804b0e7e0a245a68ab915da29f45578b6b08fe358441c8a251456288c672899b17d2317c6839105110a33f46ba90eb0fa206dc55188151032159c475891d0e52231448781e720e6046408f8340817f33c405f80d1110a24f414481ab00961cfc41c8aaf27f628ac5f4899b144a33642c082410bfe1b5466b91cb195e28946598cfd145e236c6538881110a0b8c69d4cff86123852557c64f157643e467f443d8ade139421e816d0cb618d205fc93d051203440d5804b19e21cfc2b7864f14062abc05f4cff8c9e15bc8b740bf95fa2b24546864f1102221467e87d118c617542f6883916e62c645128a2b144611fc6b0837107e233944cd8d070b6a2a8c05f891d21d6046452a88c4955f1cfc2b7864f1406318c2ea8839144a28ac4cd8be9194e336444088850f861b546598cd7195e45ec5574caf814e02848468ae4955f0f9c327856f273a0ce42c085ff063e47c41dd886310ca1e0483f817d00fa10f4147919329ca535c3bc4a03811643e48d68f12927b012c14480d10e7e2d5436a836b107628945118cd9194e32cc62f8dcb22f6193c5aa8add155229b42c082410bfe33f444088850fa2318c2f68839161228bc1b888db0b5f0f4467f42898e9a03440d5804b0e7e17fc1448a89158a2be45c38b5317362d8c36a8e5f0b5e26f45238881110a1f0c49e8f41168124f61f38b6316a643bc5b88caf0d0a3a947e845af889a1b5466c8ca7183a302c8bd899f042236444748d5d1fba13444c38319118a11e447e44cd910222143e89162851303440d5804b0e7e09042668289169a2e245ae8b3b07920c5441c921514462c4468390ef1cce2daa144c74d0daa280c5468ac916aa2d942d78b431a620ad418a8839042224f451284ff130e0a243c94a038daa1d345018e5f155e2ab45708a71166a20e418a83c9144a288c6538ce512da32cc62f8c430b36221484c8f9d12a206340c2834304220a0a557c6d5089a34c441c8029144a28ac5118cd918da329c659899b17d2360482c91cb0f1e2382501ca6d1552)) (q (ReplayFast.packedGroup 6 0x12c344901d9162384c809c833080a100c1ce90769daf20c476b5001880641da2e8c31f0ba13f461b78a9e9f6b32bc56e45d187fa20cc2e892ee9f3b005c00c89e0887b012c344804b087a3d6e1fe8e128ec335cc79c8dab0f0607dc01584fb0776063c15983b11b2209e46ae875f244a1d8266bc833262510f60258df3087a1a243298cd69e9f20cc5f74f49968e2d242ad893c9bb72d6447a8b469b2710149c880191b25335e66b881f1825335e44e87ed1bb510f66f98cd700961a247a4843d0c723d3c762c833073a3b127a7cd63211d10f62aa8689096602342fb8f4f103e18c40c8843c9e9f0e748e2807903223ada7a4c04b1be63724344883914562fa47a48b8916aa2dcc47a87c30eb13d260258df310721a2466b8fa1144a329c847863914463d243188559103e15ec2be8e1f073a4a249f08a5c9e9325b44198155073a227494487dd07ce07249ee92d49b931a242ba8f071062372434c93cf073a1f742ee8ee09d8b20cc44e92890fba3a9620290088d331a640e681c91d4a18da758c127008e0c02752c8310e1e3d3a0a4c1970c6e138c804801702910ffe1ff8bbf012539ee41990349ce343dc72ec56f0c6242942d44e4b8ca601ba723d0ef16c9047637684e5023938c63bc8825077137ce458804a9b931a645214a5f8af6297a6cfc4030029335e02588b10faa1a243ac4a7381c229ca025c11f00962e620d5cb45077a2faa08fc1ab0096047c5c2497f92fe3f62617c8191ff1234e36a88d28cbf1e9432f8bcf10e9234e60d8a730df9109e2ba883506460444387861d01a9047e08f804b1729047e02581ab0e86109c3a2811f04821b54617424da1524db208fc04b03561d0c08f8427049a1e043d2817d0daa21742ff8af5150a2b0458a83711076289466c8c6d1b96306c940904304322d842278a7300d2234c826424d884e06ac025874504821d0c1268fa1185f1254617424d8356012c3a1811f0116335c41c8a25144633244b68c5f049a21e26cdc371160d197632e927b10e5225e0ba8094884f012c5ca81ab00961d0c3a28241092a225c7d081fd15ea2b045c6836b084d225e02588971729359632e887094b715bc52d4897912e335c08f81ab00961d0c36a836b107628945118cc919b225b462f8dcb0bee093443587a5179e078459f8eb10d9509361dd824d24f62cfc68b83ed062a3d041ca88230ce2408a44bccd7023e012c44b4d4181e2448a44bc85d0bfe2bd456086d506d620ec5128a2319b231b4672896d18be34ec0be88790f021bfc9408219112e2cfc1f683bd062a31747a08c67072a32f43388155191a2d8244bc1e100ee05f45428af50bfe05b444b81a50d0a035c0788b6f16c2113c46e8dfa9a771e9443c4d1787da0ef418a8cf299af194c08f424d8a9e0932617c1fd15ea2b0458a8b8d06ee109e2138ce0823f012c08f8b9897eb0ccc3804a038d9212c482148dd80d2234e4eb864a900b15ec2be8ec48ff30a5c10445af8dde082208fc04b117606ac5ca87430e8a047c3fc8671170a160412085ff172e2bd45428ac106d620ec6708a25145e33243e787d1194e32cc46d8f8322f616ba3fcc64f291e410a08fc04b03562e543fc86710d0a2e1436a8b6116de20e45128a2b14462fa462f91cb2496336466b8ca70daa220444287d115ea2e5c08f92228ff3012c0d58b85009622ec0d58b950e862d843fc84b303aa20145b786d5107228ac5f4924b144a28bc46d8a2318be2e5c36a91cb19b2335c6538cb30b8a047c57a916306d64d02402c1ab00961d0c3fc88bb0bba1b1c25493a68ff318e47238b9489eb2c1c6218b188097234c02586590ff222dc32c84f48097012c501873f16ae201446e4a03809606ac5ce88d316622e2c1b7883f14062892535cea910e1280e45b8ce5151e280c5a248d391a6012c46e873f16ae1a145ba8b9d173e19c40d58b8b0daa2fd441c8a25144633646838dcb1aea156440c902f06d60f4488748d383561d2402588dd17161b545ce938b144a33646e58b9d271628945cf90430d0a2dd45c586d516ce2e2c66c8c0b19ca31b45988b9d06ea2b345488b012752234c2c48a6a97eb1a1c34593350c72186c32a9101028630ba4bacfdd12ea2f1246ec04b03562e2c36a88dd17ea345c3298b4507762e741b5831522ba20ec83d8b31144a035c66c8ce51b964bf491b836b1076289439f8b5716ce366c5a28315159a2a445808b93130e16149b74d179efa23723fcc7f910e92fd647088dc8ff31fe443c48e1916e37b246ec04b03562e2c68b8a3b11c223741f0430d864a0c3246ecb9f077636ac5c988dd17ea1fe43fd82cb1a812fd65cf83bb1b562e4c39381bd14260a5c5fa92ff02e629b61fd83b891bb23745cf48e19a2e28ec0258b9f035629b45a291fb0f023cfc470808b1cf64222470c1ab00962e2c5cf8d1714762d148fd878f0f1a3cfc1e18dab0daa2e745668a9116022d9c4cf8d911a762d5c2268d31107228945118c6d11c134ee6ae8b670daa2b3454885ff0e7e2cc49c58375144a28ac5118be91a0e392c5ba902f1bde264c18e831b09a22f14223848111f929b60d5804b1a2e28ec5368b9f1a763cfc5d84d3b837a1c9c5098297064a2fe41db81c902da3c4c97f4a6d973e18e46178c4314da2d1268bc04b19ff34b45ce4c2f973e2e7479f8d6494db19548808f1314da) (ReplayFast.packedGroup 6 0x3c1c8829010842b2aec6cf82149cff193c3164d9f8c5a4b8431b40c9887a03245ca4a7381d229ca696c8230c3e42345534d2990664d8480088a484d33ff45b840c9887a012c06482690ee531563da82210e31308e9e990ed1719267629c84e891270b1c1ef47739156194c12293651126207c2be8ded114231543b990109127194c4558c128ee714e431947698ab62daa3a1c83308062292259c099003a137c0bb863684d3032421e804b04d21d143cf865314ed12ae8538631058e0e460ca807c853b366496a4269819209a44ee879f0dce408c38c8bd125c6082c10f90a710720f7c512819519ca18c42be8d9913a109a6064843d00961d0c4558653096609143ef87e1207618cc3b38a76848b194c455921f182506a60c0841108260b440d48c2283bb13ec8fb40c9887a2e5c1228269087a077406489dd00962cfc1b58d3d053a2894411809e853b4d9469e8a25194e51e48fd86390f0218b4318853920223f34419829d10521c641908e7f00ee089214ec8250dd21bac9b14245809609a421e89dd167e0a744118244853b2cfc41988a507ce34f45128315194e25b4a3c9321133907760258833087a2e5c21e80c904d2277402581dd167e15ec41187732a0107760ee843d04d2277459f82459a521e04122871883bb09a421e80c9053a497c59f88251a5a077451d83e72132097c29c8e84853b10f45cb804b106609a44ee843d0096229414e84ab0ed20e442bd857d167e02443b9c21f0e321e04694439187ce10f41c8476984d2012c14e84ab0192325c3b488270ee60bbca04821f04111dce2bd80172a011da6025829d08060f9c0ee92d4895709a4064843d10461ba4375925f0956072496986370ca213a2255cd9f00950a7613489dd07ce032421e809b09561da44139413043e08e438c8209057e0a723b4c3e7072112ae21e882307232cfc0eecd2d078625bc51d886526424f72066c64f20690326025883304d20e4402586e7087a03343a584ab0fc21da480481dd13ba1c645498bc31f1a0324a6c4769809620cc02583910fc209a4373843d019a1d2c2558f8d13ba1da43b980c903bb407c3b38655220d03262bd857d0122209c3f086e70e322a4c11081f90efa440426e862b00fa0774902889307c20694a7880c88ee71b9c4148ba90f463fd415d8bc326b51da696a80151dba41e21c8c04b04d21b9c21e80cd0e9612ac1c888330ee50e460258833072112ae3ef84e30eb2440425542158d7a334a0a4c7df1e5503361348739087a1b9c4ee804b204644043938149091a033410a8b5516e620e423f8a2b17d220cc3b987c30fc21cac804822d1752209c2be8a1b043e08243b4871897534404964862c842b012c13486e713ba408c8808727087a052410a881f104e15f45d487e1203a024410f8719203e1d9c883c1670c6540763738fcd25aa20e451291112706027a5d4c215103e0e46025826913ba10f41c844f583c21b2210ac04b04d21b9c4ee90230e72440421e8f8d029218b426e92c90aae01f45d4883307221f843b38fcd1126444410a83588723229441c8a25194e40c43c084f4819b440439385751062174c41480cd064201020a4c6e713ba026c3ef84e3029240743bf8633114a1e0413c815507ce3c8c5a18839062a28941de83909f1b27748848f8d0e95441629e92e49d0b032c74285058c6e14143185099904618b431c9478991328946538c889f1b15bc7c6902384463fd20a4c81f0132026c5d9901d0292407a80ec6e720453a96a5393bf01251d662718a4484d310f45cb804b087a1d0c13487591d4a20cc45082f71e5b4d4420294c09d4b02643ef853927f220e45128ca710c218e42598dd5140706449e54759809609a43ac488d9066228417b8ea4895b0ef483d4269907209a45c486d50096280c5b2843d095a1d0c4468b730ab61b5497c8b428ee722949b08772911b28ac5f485751062177479684750e461f0c45286990ee7100c8044269887a407402584ad087a1d1484c8893111a20e45128a2b19b22fa45c287e10f861b5493c8dcb0e4608b423a8a5f29824d6c1ad825f268e09a402086ef04121dcc1469101246142660258833009612b421e9099107143de0e181cd02a142664528a25194e51e431c8727080a100ca60508d89ba4e02501c43d0e86193c64685e9211a06fc501508d8c9e39c2256c43d095a4fe47918b968957152c04c85411baa4f2c25581910d9140769fc8f2390722894289cca709eb47ec59f44ad8096138c3ef843d013242342898aa7203a1d0c2a58f23095612b424484f48a2701e428993ca89eb02642718823176618dc31c86550d82445c85284f4a11b10f480e84e300961f7c04d80990e861ddc3bd881d10461bbc14c8bb30c6e01dc31c86bf222e42946ef86bd0d821c3c25684f5829620e45128c6d194e13d4a3c8b651b0a2dca80ec04b0ade193c5d9443d80961a2421e901d0095384e2029076887b10f4344804a887b384c21e4f5b88024a340484e139eb6012a4b5c6e712d510f60258689009610f4709503b837e06449c84df3837e429221ec04b087a37cc4ee8dc90e6220e45158be920764226419840508060e7444e9323002a005c00c87c3141e3414502507387924b5281dc7d50f2e40c281acd5b246e072485250318dce4fc4811c77915261c623b0ccd9194e27f43b0443d887a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d4400a89f114ba285a0a2c8b90aaa34fc363814523761304215889482c722e42aa86cf0d8e067488081e30132025c0b18f89902620443ce87ea9e733ce459a4f7181923e9279cc3c316ba0d941be8f3916420c547598b670f06343c5af4f498ab63a3e1b680c08df71bec1a14e7181924a82135d04b04d5009618a83c30daa009473880e7067e25944af896317d2387c7a4826b205e2b9455883ed1f0539c658d8a9d15a22c2458683ed1f0638ac1354c99a13632641ca4e3d86fa18ba6e5c36901ce356e8718f829a87156c696cf4117773e045234ac3858e01f2135c55b0daa23fc5ef844d11ea4dec37e87c304d5229e409884985d61faa314c38110ad03e636a8bba8193032407c812b0ade368c32c88490b4a356c2d0819301161e94a3e412b819203e409588a70ca637b453b82cb0c520f7c3b9819515852eee22686989587229c74788710ece18ca4cece3d003a15f44ce86368257032407c812b116a194c6f68d6510e21e7c65688e1832a066c75b86330a5a1b32258c5fb1f2d04ae06480f909621d041be88b50ca63fd409544b1819212c4470873b0c5d23867fa80c88d333ecc2c544b1819212c439d8698896303e4064874711662384329862910e112a65ab8b31205e3afa095d001100a304a07cc0c901f22774742812a85e727c4682412b8256032407c873509620bcc39b88af200212a45cb44b18256032407c87370c5d12a659f8b6f16c22cac5a88d43162903e606480f90952193c82184b123de32340df8e70908f372c74244a981f203242b7864f1d0a39c487c90ae81f303e4064882b025612a4457889d09661d0434cc69917091c3e8fd8d2d14751a6636a8b3f27a63dc459544b3970a1f0c36a8b3f16de4f4c5a888f5062a412a254c0c9105615d4179870f0bc604440898e110912121c7eb91111586212c20190aa85e715d4064882b0d310a265cc8b6116a207f492040f9819212a43a0812b01f23e849fc8b97167e47ec51d8a3513ce317c179828917150bce37e8b61089a2d4207cc4a9025612cc07c82f322011da65b78b6116a24ed492040f9819212a43a084b3190e11cc07c461f946a219a259c72701921d0409591e509662e5c213cb3f16de2e645428af516c24f4c5c28b510daa113418a8f812266109c9bd8a470f1e13e4323911923e912ce41787270aea18b441490a10dde2eec9978040895304ac31740f981f218e409593f91f42032431787411fea3ff45cb8b3f062a45ac3b486d527a645aa07cc0c901f21d0431c812b105e44047fa865505e612cc8f288290da62e5c213cb3f1ad628ec18a93d312450bce41188270afa15ec0108239051a52ca07cc0c905e6213c423884b02561d1c31c837f2202195407c861f09521b4c37686ef0042109c9ec9455167e35aca258a3b0ab634b618a8922895304ac41483210646008452f84e5095218dca0d86ce85e704ac3a380c9105e17d4880865110aa1afc179861f8afa15ec30f8d2d00420b24a5242f385e6209437686ef088a00840828d9f00a2138c25d811109250bce41483210646008417984e51b3e3e3c5534d2d8c72208c413857d0af634b401087c3051a08241169455167e35ac51d8a351c56317c93c8c5d171512ce52f84b309213b860458e858ade193c2f585a091b3236439146999f4621247bf8e8514861a6483282f71dc135de2268b56990f01e403d84dd0ca22ea49e54657802a3e7222bc36d234904ae0648d7701921cbc22b8d0f02562e2c36a8b450e762d5c39e8b3116ce3fd48178c86825703246bb812b16ca03243978b890daa1cec5aa8b430e7a3fd45b9855b29ee0c5432b412b819235dc0954d43862a350a095c0c90e763fd4397873d025629f455c8b4d15da2d7459d8b2716d6156c18a83c928fe0d9c7c18e7d12c6248c036833f1ff61b7c841412b81921cec7fa872f0e7a1b540958a6915b22cdc58e8b35279a2a94599912d08fe1134914836707a23a7468591f90c8a49ba095c6d50e7a1cec0958b1f1e923e22095c73d1e720f0c36a812b1dbb2c8c1b383151c5104ae22683c30daa22e439e855b20023b7418a812aa00317e47cb4f3994e22b845568b21151e0d9c1f692509dbb2c14643c315042e195e70f89e31839115e22b88b90191115e06484570ade193c2f586c70b421fec045445781921cbc32b873d0e7617fc7fa8fa11ffa115c5b98b9f17222a3457e8b551712156c23f90b5089a3aac39187850f0e27c46368edd1c05115e22b8b4f16ae2ccc8008b4c88af3ff47d0845717162dac6e493c728fe156c23f89f1199e261a22bcffd089a115c5c98a81157a2bc45948b6d190e48a42ad847f1a163ce43c6929f06ce49ba79cce832351115e3c1845716ea2cdc7c6925488af113479c89e3183e11fc6e684569ffb2d9459a8b5f16ba2d9c6c98ffca0033b147fec78324a937ce22693c89aef15bc3278c8d0bd635dc6f985a49dbb3b742c74ff5905a177c7d1c57519a617248508d9e9f1b3e8c5ba4ec5969e1f145ab4dc99f3e2e2a6c9cb5f0f8a2d9a32bc0c9115a20ac7bf839d113a1f743f6808b1b9215bc81a86570cb6364a6e4c0c9115a20ac44e87dd0f860e746e48f7f0e5e1cec762840527c24d449918015140a27845078a1d08fe1e0c9204f2b8ade19646094e8590623a126b2c7b31ac9033606688a29dbb063446e4e85913a) (ReplayFast.packedGroup 6 0x2e52135c49300222d045b88b63025609ac5ca4cf387da2e72135c653077a0c542ad88b704d6387c5a9895f0aaa35a436385f7162d124e0088cf309262e6a51fcd290fc241da249c0110dba2e3c37086df0daa1b4c2498b9492d7191c51f899e892700445c38b4116e22d8c2ad8ac515f22a24095879720622e746858d171cfa258c249896b01d2191c2c6496b877a0c5484686451a2241347ae87d10cfe40fa249c79700222d040959031173a345c4b18b6315f22a245628d4b162e25ac18a82a31d164b8c5968493100a17dc2aa8f24a11b36444748bc5126a038419f834306ce086a818c79711621f5445188090eee40c42aa944ca02720cc80988a099e700446798b9aa1130fac7104cf380222d041de8b6316e2156c18a8e1f146a218c62184ff0f02267c4918a49172a42245c3908d173a0fb4a1c86e719e542365ca83bd0ab60c5470f8a35188618e44af8d69162e261c4de8ac515f217fc43e908d16a643bc4c389bd08fe16e40dc88ff17d2264c649872905c2277a846c5550bee0232844cac515f22a243c1878f171e239c8448b9d18ba3d043e8867f1a162eb2844c7d51162404c451508381d21632446cb9b111a2e1a81cd11120713d9645a8f64a0f31a6c9fb4ff78dda3fda061c31901853bae1918eea9eaf4dac7ab4cbd8a5232f26bdc8251af541ce0ba922aa0cf02948e1506580ee4452825c315226d40e670b938295df0db4577503790664bba7b2c5eb1ec9342e2418d0aa06b025c99b448b8ada122a811c56d285d407600c94c08b3f167ca3e4ffd83a24b4a7fbc82328793fd62bd94e89fd30c949fa4fbb8dba4dc20a6d33f02993ece1fe92de95cf0c5457340c38ac2030a6a0c5ed1a81050e03b814287ff1f841ff4da5904636927d1c16d298d3e7618a94b09f1f1754a5c4f7190664d827a5c81d26e93ce62b692ba9e5f1a3c9ab4ef1906a3eea775c835258d31fe4168c7e9dc715548bc4e1b86de386a631c6ef1e9531563758c54848b1a2412245e58cb2318a277c4ef0bc93b764178ee29d6f026c9654e61837e48b22e1c5c322d1392e2168ef080d70b2c0354e3d8146029420c4dcb8f3e40da5e8c3ef24c525ae3cb896a91c302d41414011819200445e888e1116a194c6f68871182632e43d2881f032a066c42886330d9a17d42718556911b1b9c3cf8713111a1c52470c011116a2382607c8230af6303a6dfc82f0bc6173489385c891c300443298ded10e20b2c65c88e107bd2f4600888b31c96004445986531bda21c465c805f03360654366854d1d6d12be4598ff70f52051443886e917a20b1c1618bd7095e204a69fc3150d31349e19f8d0f927a257a671c3bd127a257c6b441459aca1ea468c4011828a20b400880c90bbe215c2ba85cd0692044477549e9869220a244dc5671b7d05160a28b97028a2d0c1de831516ca2dcc2ad8011019222e44178ecb198221445978b190bea4364738895f1fd22e42402cd3f1ce1058e2fc8dca828b058c0a28b3e884f039c73e8963176e109c1a241458786226c06480111982343c0b18145105e1b9c85e8cc1062a333c80a837d100a215c42988290d7a0c843938a1d1a4e27a2667c31516ce349c58d4cc1905e17e4660414587862d849e98315105e2e6480a81fd06fa317442b8a49148e17e44b18a170289226e4578011019220ac429816310a2245c2fc8365167e2dbc202889d05ee03241e1889b0dce1f7c85e935122c24f8418a8d271439226e1e190110a6614e45b08b15180218e444d4c018d9a338c31941638022032445c8c0102c620bc7bd8ecb10a60d947388ccf1a1f2d6459b8a7515ca2ac45ba8d4b1619333e6878ad9154a4f345a28b33167a2c1c58e8f1708fe011c36e8d0b1b9a398464989f70cfe333c61483ef1545343e1e18d0f1c7939c637387970e261c54a2690c09a1f156c1e18d0f062a35a44af89631c3e1b745c993df1e5d343e58d831507da343a71eca7115c22ab45b38b4716162c841f68f8308fe011c4b189991c56373424e8e9f16be10fc10586e70e2d372e1c0885a9a970fb46e54d0f9636298454e8ad11626419c7c14163917217d42aa885110b61b3c363881d02c607848808c110f720b044094c019172032441589171a1e300474b839d0fba17e420293e126a241cc8b092d52646005450e8a5d141e35a42ad90ed12bd34fe37387970e261c54a268223043e4b5a693c0e706d246946938ae6911b5134259d4cf15261df2213c20b207105166b48b12802300440a2882d0bbe03246168b96828b00445b28b430192109c5cb8b73171222e40a28b55062a09ae2ad86d504d5051645c85f510b605140b14427802220ac457889d172e0e744464011884e20b42ef80110192352c213882d0bbe34fa213ce3d002212cc457842689670044213882f096622726e5c3c3062a372a71ec5f5002203244178f711a9722bc71e88569a7f03244284895905622bc42840259d1e2cca008c8b9019200444168eb4802339c479c88b9019220bc1be837f004a2cec9e68b1d160e3a3c0088b32804b39c41e1837d1e72009453e8ab915da2a6c5b58b270ab60c5486c895f1c3e3e846878b8b28fe372a012c82f1172032442886d51ce20f0c1be8f39004a3b746a540259ce20df42fa837f1e720d9445c88370192156c012882f1172245c687839d080610149f090891b9e)) (q (ReplayFast.packedGroup 6 0x1ba48f643af8dce0ebc32a9101203e4a4ca43828f28ea327c271862309ca38c494680930fd10ebe37381bd0e4e0ebc902816d0c56407ca315205875e1c9c0de91f50c66138c80d51f7a516104a80dd01b0ed6008280dc76519bb01048c843af8e4e06f4373939d0c62406c64f8ce7075e1e8c66e51f58cba23f2079c0f302e64a343b2809081e7025c04c80f2a3cb0e0449848fd82e6025c18f83fb1a2e0ee48c9928d07660424880942111fa30ec8e9c07907c9197645a86531bda19741ee927b0a1a2fdc36686c729e617e40f151cd87fa22828e3c07900ee1f02786c32702ea005406a89c7033e3c32461ca81157a2bc446151c594fa2ae457688c2a387011402085d2a37720b4086837f22324242816c407205946de183823b04e940a68148b889db71cf476d4c9f8dd6327a4e3c9c7076d46b6409880905d60c2a8d0d1651f0542de19290b6a33f1ee43894edb87023b6a769c37d1da53b561be8ed4a2db18dc8b68630a33b38ac52850798d2e1a6c00b9078a1e30c7c1fc90f0a33751b46e6517990f2145493d516f87f20fec80e5169852e2fec736877921b6138c17b87e8a2c70b2411551438aea1724850862ca26f0b2c1f24d37821a34da32fc65f0cb9446664b835e80870104021835ea067179c41685752066043404786971bca173a684c16d203d22260fe88888f57156c684459b8f563a9a22fc50308be143c2cd5115873a402274cce1722220c7c74c5107a3260a6a876c37d1261436e417831f06b533562408cd4a18710fc24e509f8e5e09aa81fc69f1eb710044504d659aca49ea7a1c82f063e35ba70ece1d21793b9601e8039007646fa32ec65d10e13b262008ec887ff0ffc193817524cd3b260b98765012e1a7c0798f5a8c531d0431440f389ca03ca1ffc7e1052a0ffc37684e50efd345e417831f06ba427c1b14ccf910a22041f387c3177d326637691d294a71cec77249a586fe17ec41790da91fb139414b8090911b17d4529426b8dce430a095ce7d0b19047e415903e823b05140958689173a047c5a0831516c62dc42ad8671077a23f436986d50dba1b7c3708b87171e269442e8653075a1e7c446811d10e23d0c35886b5202a345c2608e7d12c6013c1358b16934b2e741f683bd062a2b1457c8a89173646dc7ae8f4109fe191c5248a4712c6329c4b6909b211923f66968b9c910f0dec9a64145825619c434586870d12221c0a292d50daa1b7459d8b3d166a2cfc47e8cce828b269432988b510e2051436e8c990f3e2e3264cc6d5170905160a2806f1f4126962ff86710d12326436986870daa1b744d28ccf17323d0480a90ed14921cdc4df8ec916e643bc5aa4ec99e82291c65391fb0f021c4ca2694491719333e66790ed0e5e20149ef8b6d1d922d3a876d47f16d62d34764c8851d0725548774ccf97162e4c3978804934b1b542ff86710d1232641f088170da61a1c34585f5134a333c7a090151492291c3a08963194e25b476486b90d561ad474190ed077a35a46fc8b18a1db0f248fd87810e261c5423291a108b6082c111821f09820d0c03e803f01ae05ac0d24e838dc21b7c36a8817171251fc5768ab914fa310c1e4899f213619148464d438bea34e61be885a999f2dd45cf8b8b077a1cd46fc8cce934b17d436e86d50da622e439d885b134a350c69c87810f2e46dc5c84d398bea22e439d885b0aaa34e44098715002e0b0413182249a871b545c48aed157229f46a58a9a934b4cd45c58b9311fb1e5c69c488782561a24343868b0ce2221c59b93cd25aa2d1459a85ff11fa194c45a887110ea0b2c1ef819b134a2ccc59f8781166a05143cc8b3b1e2e46324d2c8b5222a2cfa47ec2cf15b229a45528b431a862ccc23f90ef241a342c4de89bf062e0c646368a4900da22146f383f111a22eb44d288c109a2110447e4d43967e17d45a182cf15b229a455288b91a721cec3c0885b176228ec51a892318be0c5c18c888506fe0df41f88b07163a3d7c8ec488782561a243388d43116a194c43a83bb110e2d8474190ed16dd3a0e45a93d30bea2d8418a8e1f12be3b2480083151f4a1cd46d390ae910f22d4329887510e20b2c1ef819b0f020c540a28799220e44544438b7516922dac7c683ed089a222c7418a48910f156c4928987125e291c8778b571d8a221a88ac5f5233d441e5ae8e8d1d962c826a1c12b0d121a1c34586711a8543b618a855b276a38326a1c3150bfe32646a18ae516ea29d45588b731eba0fb41de86450c8e3d045248a4712c6248c653896d0ac2157c2c2909b07260d0c47481e9118943066b48b1a9a87156c18a8d43124a387c4c3892f146a291c87791fb29c21e048608d391a5a2e6269cc8b90e76155469c50e385d6204a860cf4116ad42be6b48b1099330c545708a7116ce2d941de8f5d07da46dc7a084ff148e329c4b68c9895272a4c3bc503f880640fa764c82f1d9142665ed8b2a9f83005400c8fc0a07f22b43ee889ea063005400c80171409343e6878da69f83005c50e4ec98e823b226a1cb731a862e7a792c8b31d95369e1de83151ad22a3c5824d29915a3b2a257c2c3101d12ae17d8fc0828b22cc39784af249a0512249d04d11a509ae0738bb71b4e0d0a095c0110256124c329826b0daa1b745c38b8f075a1e7c6e590a70e4e29dc65c94590956087c8e3426b892600441358b87075a) (ReplayFast.packedGroup 6 0x267250fc82f063e40041b187f59c460ee2311c43707f21fd421b809b09220ebc235928d143e4ff44ce83af1efa11ac7d0928d086e025c04d8d65117220bc18f90011e9204547fa83631cee08b4176823d0de210ec1d8862d077618e43118bfd10ca28ec7158c01278e364c6ed4c0193ce38ac6f993c697fb2d247628b4f169a3b7c68e89f0943f025c45c8a1f22020a1c182880f00d6390a3fac4370fea0eba4cecbbf14be024a3fac0971efa22e4417831f20020fe4946811506c60bb417383b10772202c266c16d226d10de1d78f7d08d635942668cc3086e1fb43fa87f30f8636dc1f388b9105e0c7c80088fd1e923d0c29c87d718023e8431c86510caa44044ce81e3022a1b3c427835f088a07e40ff82cd07760abc311cb6709522e2a21bc3af1efa11ac6b284cd19863df445c831f200223f47a1854d0c46203c18582c300ee0ae421b46238a9a3df447e88b920020c7c78691c117fa44dc21bc1e3076e47bc31186211c7639dc21b848e9b6f0ebc7be846b1aca133466188b9251a3be43f98db7143e440473c882f063e400473b811506c6080c11f4ef9875e3df42358d65099a3be250fca1f0bf21b1a5fecf0917fa007c00b848f1c753c368328f129df33df494688b9105e0c7c80088fd1bbe3d0c08a854d06c6287c407823f00d60802266c6710d0e1a2c72b80152012262c00b8657264640c47e09335245225dc01a89c50daa2f648778e5f0c8a26f44df8ca714921332661c3af1efa11ac6b28ef91e9222e447e8f0d07ce3d0c2a6932d0f861f5c29c8c010c720f441578cc316cd3d265b98b6517122d545978f4916313d0e8b0898b0cae4c8c8188f491f813c3647e831f105e22e4946811506c6345c11f8e1702da08042a6913707ca0b0c4094ef9875e39c645c90009bbf0c2c15c82c3076136de04c80f30fd535961d78d0991723b2a661cf3f1fcd303e40f924f0c61287e366912903c618c40cd8ef8940b06f4148828721ca024a235c3af0e5e3df445c882f20023b5442888531ce211ac33886870d161a9c22f83f9142647b45028db71e19284e2e18ff4940b0c7c4178e7723da1ba40ba8d092559117e7e0845f266911ae1d788b9105e3b54800872f1efa23f4502809b0a9a4cb429c8c010ca2195488087b910260b045eb8c11086211aa502c3af1efa23f439788b9105e3b5473890010c3a0f9c1fc876b0032005450793352062510c991461d905e4a348f681151fe9117e00c8015002e4c8c8188fab141d0ebe41b8145075e1a1c22f861d22020c7c8b791928ed31b9c147901f0ef911c62fc90490e8e214222fc45f075e19c42388b990ed24fe4661476988e20ebc22f88b510ea21c4800927b0a0e1da23bac31f105e0df47a18c9706b91da69568acf0ce22e6418f882f0d161a1c502863507420d741b193eb06ca08b4315d3b10b2e373a238c31f105e0ebc3438c9922de18ac6f586ef0ee9117e4178471075e1a2c343876908be28162bd857d0b863fd41f3876b1409117e1d786870d161ae42388769181e117c3388b99111e2e5c5238ca717621e0450f8b15063e20a450986e9109e481495684e90a0201e48c14a1f863e3594429445f875e1ac435c87690ce2303c5cc888f14922e5c5238ca71cfa11c43458687162a2ec43c08ddf1096284c411857b0b861c4c7fa846b0ed6117a509c3af0ce2303c5cc888f149239f418f8687193e20a4374845f09d24ab450991ec88bf01ec112871b087e513422f92ad176e287a6efc31f10ae35964ee8d65104615ec2be915b0e3207e40214d65863e327c41484450dd2388c888863507f2271c684c4e92326474a607c37d1daa1ac44984471875e17e48f2805508e11ae645a8d6510e911c62fc868b0d0e3e5c1bf86b902a2041423891111cee0fe485594088ed31b9c315c3af0d161a1c18f8e77217a3264313901a8a931c9c0de86e728c6342431943af905e19741d78b9723ea303c3f193f917321da42bd857d004245d42be80a90c5618842a440a9863e0ee414881ff1a2e02a486d45498af6123c2be8823063e18cc0b692191bbe152403e828b07620eec1639407061a28ec1168e2b21951da6607865d075e2e649fc876922eb0f9c57f47699cee303c1d7812f0cba2e6418f8b970ed20084103820307720d8c90690da8ed307f49fc843b0c5a18e44308a3b1c561da49e34c0f863e19741d78b61172e32643de88230afa008414b8c0f07ce45bc27194630efe1e043e18cdd1fcf2dd45ab918d171533768ba8882981f15f401088230eca2fe40b6862b226e518a3dec31f193242dc0108175251a18dc271916e875f303c1f387bd0c7219741d78cdd07c62e6266ecfe7148d303e3de9101251a39e48f647bd875e481c607865d037a0f9ca34857b091e209c41187e30ed61ef40b6862b1bbe152403e822121ba1e045cc8aff83fa2bfc44147bd8cba18cca26852d09aa1ef403b828b04420edc89b90dc8f7b01f43de87130e3247bc0fd819b076d303e90383af0fc647d42bd848f104e06f4607816d0c56337490c8ddf0a9201f4235828b04420ec41659234a433209ca469191241b0dfc7114cdd8af6504c66e4c0f904e06f431991930772537c14881fb03fe005c68b8c0f21b614b408a813323dd481e0de83af240b327c73b91ed0dd2284e1f38a05941e281450f9443142547b664f831f1cee))) (q (q (ReplayFast.packedGroup 6 0x22c45d98727180222740669077103a50cc3cb8ea482cf193c3448891019210f404683470ade05c40b3851282e30234344856f0c9e2ecc1a3843d147d059e393862d0c6213740b3817100fa407c57f8a188b073b2483b443d8d1202341a3856f0c9e32345d987270c5a13743b387d5116210f4600889d103a160c5fe87971d4a2a4a2c1c5490b051d9e289808d0d12193c3938c8d0ade22440648767175205c43d18aff01211d9e34488910192023428986e70ade193c3168bb3122e323485291230bda32243f0876720124b548b087151afa0dc41058d0d144932262b786890c9e18b46468513011a2ecc26e872729821b9c752901f02d64ecc04948918d120234327856f176632341ff81730259144e344856f011a193c5d9862d09ba155c6468513037e1b242f68727286622425fdcb33167623d459b45138d1215bc327851317f60232289c08d0c9e15bc5d9851298031c9c316863109ba059c789949297fb15bc5fdc72728663972549ca930e2922462b790f48b47226c4c3459f8cb21e9c448451387fe04b64198e98811b1a242b7864f0c5a428404688311f1d02363448347011a2e544589012811b04b42b786890c9e18b46468513116202342a68eaf019a1f7481d8f3d0d95144e3448917025a16042ff859f0bda2e3459f8b97107228945158a2d19123394289899b12321e243c58fb506d6536a2cfc56f0c9e448c2cf85a0811b22c4646864f011a1b342f69128825b15bc1a386890c9e3234316817310660c7c66b83fd0a7252d47e6835b2a260d8c1c1812d0bda168a57fc6eb04421c52567ccad00fa21e4163871484ef0c2413b82c91019287e6ff9140942744d443a499d97123a54597491791563caa47ece2116851efe19287fe8f7b2e3c5c3878317351e6e5ca8b85171a37c459547759b3e13a48b68079222d0d1e45783468d730d9c58246af8dce4b3a32fc0ed0b4d0d1e32f882b1cf60d1c81f83fd25223a621a3c56f0cbe245c4158e7b080a1a2444e80c90fbe214c00a834728ee448234ed0f90ef643e471b877e8cbf197c34e882b0ade227429c8e7e8cbf15bc3278e850d1250722f2c3d124a5003e00785e48cbb15bc32c8875001e47ca315cbf72559189e04b8091064e1872312ce4f110118865b793d30b69187688383b88c331a9c35588508a930a3c3ce8778899b128c36444bb80f23cc2248c28b076d10de4e390728673006400b91c285f32d9c5ab8b3116363a3c5c5428988ca49ea008c12f0d1200441fe89168407080c888877482c722e439e816284070df4878412f81521a14008812f0d0a15d440392e9214218dc45c85df011e40cc6f291290a9a1b3a0a2cf130ef504be05486850022197441685750bbe173440381450512122424383390fc604bc02283251052081c101937d22220fe419282f907620ee416194cc867315d43de428981521a14008865d0aea201c23a814506724fe41448b84867302a434280110aea20b43de41458aea1a144168c9f1b7e15d44168685100e177c2e690a10c6e05d46a740a9906e051419c85f5015222e41a5c73b1f490c0e0e186ce826336a45c640a981520f9c19c85f507f60fe42528437092212ec80e868706060fec1fc901d063e20bc1f38c990f7a138c09888230afa504c1a59463052e458c10444bb867210dc2fa84a501520fe41fd882f07ce1cd425d8b9900a20f8c5248e7d203a152c261843f16c24f445b744bb863e1b9c64c90bd09761e8c88094bd0d0e138c2a444bb8dce1c54a318a391d0d10de19c85f5094a02a41fc83fb07ce37e4800837f116a4074343813106072e649fc8afe826320bc3de84e31046504c60691690f861e045cb8cdd173102a621b8339105e02a404b8303092212ec5cc81fd0262387408a413189764fe404b809b063e20bc7fa83631cee08b417681308977025c04d831f105e0a5464c83b902ea486485b8092892317d445a865310ea0f7493d854f23050c0e18f882f20020dfc45a835b06ba42ac11682ed020a0084a048c991cee4fe45cc81fd026335ec5cb40a98bea129418f882f015204c430c901d0d0e152c94681151a2e0d8c0b69129047e08041f286c9040639e473b4131916a197432f86870d16395c5098017060502a62fa84a5063e20bc8008cc106fe22d41ad835d0c3208fc70b8201020a02a410186870a960eec73b816d0c4244dc3648bfb011604c49fc8b85173212ec0fe8475172e218c8ce8a3a886f0ce42fa8735092213340288fa5086e026c04b92830d6a187221bc491067210dc30c8625251a1a1c00a4625886e186441785f523da045468b8ff52252188431386238a961b2230cc68b11f9133619c85f5094b20bc76944919bf20ce221bc6530d710ce641b833902890ebe6e78b82867310dc1d788b906720bc417b82f5143d0ce621b83f9067111ae77488848673188c21b809b09220ebc23588b9094a150c3578fa5067211ac7d08671086e025c04d8d65075e22e4417831f200221545098365025e2b3c1b1822d0c562dd45ab8b31237a2c6a252c623086e026c24883af1efa11ac45c84a50672025c04d8f7d117220bc18f9001142604bc567836305da0b9c1d883b9099a203a19cc29506721e6c30c8e3102ea2672252c81110120b94182879b23821efc89b85070a220ec42528825104e0c94312479b8f363c4c239816d26ee) (ReplayFast.packedGroup 6 0x18f4638411d916e477a079cb671aee2e2a061cd6516c5023604680110d12023406180f30262026c3ef84e303921d6444e8215023904c641980f302621a24061889d11421f84709413181e60e7404680c3026204721cec0f301860ffc2c140f381861a24079839d01361f7c0e4875911390e7606180f30d1220cc73d869f113a1f5480e41498f3a2adc40540f3818622c445580f303922cfc0a48b96842b1a242ba8214829320e45128ca723f6310c3c086390292208c5d941c989c61f7c3448c0d2826472431b92d9112d03ce04688ab1162030c344883301e6353c0988b6f167e2e5c5b08af515823cb41e188a50f8640741b5883d073a28ac5118a2f102e2fa468388db0e4a0b4c0e4439d87862a145608af5107a28dc6f78a250daa1b7c3708ca719ca310c322833d056a1d0a098c6891a9e20cc2ba813102260ce20e4cf710f8610140d3855b10661a2443e85ff13261c940c189df045a11d47ff8a5f01f62242079c68907fe03ca098c8310d12334c51385dd0d7a1c9c24640c38d12030c0989013172904c606188b11729030e20086890262030c0e48833113a0e7420486390eb51026299853901321a246ea8a030d99030e09880c30d1210242ba88311e0e2ff419c44098262030c204869f048910260e4840102620234061868910661a7c44e88a125aa3f0400c8e172222005400b93230f860f9c1e189c512ee00d421e86dd104e0d7c1b2883d1bde28dc5158771063a0c6c1d18be919aa2312200c1310d120d1a1d1c7890f1623a21a3c833239904c609880c307460d1c0aa88310aea22c434485130672441476b83e7107228944b68e21167d0e8e09886891062030c2ba834702e61d9c19c4131916204c45c642458032005400b8a0e826322c45b781c90262030c1b588b1011a2d8459f83c327a62a145608af510fa17fc41e8a37144a288c3c4878b194e341c4cf8d9113b2091428b84010dba285c2408974848b20cc3448db6826304c44588b8c826322c45b7836b11621b745428ac115ea02340e482450a2e2d842ad809901861a2443e85ff107a37bc5128a23062631b465389fd1a0e267c1d084b7074607946c6864507fa335c3b087c302621e2c4748d91131a2764200847f0902461a200c621247e06e43414131946e04c41dd82791ca90e8631c8e50848b22c406186890fce04b42008173048a22920e4c0c30eea0724419869f222a2e5a122cc0f103e14120e4c0c30d12091432984091142072460183a1144e2aec29c91108743072420480c30d1202341d0877323fa0eb47e08019002e330c21e8a23104e40e441f43a18ca609141d088a90fcd0e8634484091142194c12285391baa0e846f641c98d121024450865303924f945fb8c3a8eeb22c44558b968ecf1a241fe8cd70a7214f46a38aba8e870ef47fd908c81871a2406188330806228224bcf0705ee290a204c81f0d12194c60940c39162030c5ca4347906215d434486310ece1af42e440c3818615d404688ab1162025c3448e6708061d0c3e182f51dd60d1c3ba8d1d08122d8459f8b15078651c2204ca2701f6399c5a18b1906ee0ef420443478806030c344874305ea0bc43e18e671062023445588b1063e395457b836307760d9407d840916c22bd45c68a85162a35f41a38a250f061e243c58ca719ca267c474893507064854073928e8813399c41885750d1202345b28b91163220ec36e8a25145a060c636891908ea17242ee8b550812039c24b40c3811a22c4061811d167e308c69e40c38d121d0c17a82f1080620cc45588b1063e395457b836307720eec1b280fb02aa05b41f282a3172a2e5c5b7808d16c2156c41e923f144a28bc01e8c6d1976030c2408b8d194e285c432899f15ea0c5c8f44347907a28946538689146e218431c83bb068d1a7e419869f1d5937ce3ee8d0c887b00548b69121002a10f42744df192da38825fec575039a07243b38a268673005419c475989c6207440f87590efe2ff400d82989ac7358c94a4a5f8e4e38d452f40f390660ff494880f30259373e0af83989b6f3cb498742bb85760a6a6cfc03d00724a645584975863625d2661d323002a006400b92d50cae156c6618a0e9af711346994d6596a611345c3477581361dd45d4809298233044111807c984702346118a229a9f1f843a14d1d8af610cc8904d1780723a82686c8331d8533765b18b5f16ba489c5b24cc38dae24f250fcb511b022e1248bc875143e21c2046c08d122e1a24458905a99130ae43bd461ba5f6186c0a14c8784720d8a3b3c7670c6d300614d8e54975320cc201823d06420d8a573c37b009e46da549d12b15a928161b48ae6922f1a240468c8d0bd2245c0639122922f28143448c8d011a442448b856f0c9e2ecc3938a93298202442b78c0114092a4e04b87e11752024c3778a928b3f013c941417780fa167c0bb4c2b94a22e22600c83321712ff604c84e322412ea604b83ff02ed2a4e03c8077154e1f0427294be947f1ce46154a1988064d4a502c08d0ade193c34485e9191a442448b862d0f6e2814757808b0132152c29a86c9098206440f1813d22452816821808c91234d6c1b147678a6a10cc8b64513a6ca0724452443d80f213640488176868f2814939417193fa36a20b3cb910dae2e22066c0510979023604681670faa224421e8689068e15bc3278c8d190e)) (q (ReplayFast.packedGroup 6 0x3d5c12286dd0706325449e45b59c0e39442da93350032005c00a8a5d002641dc41e8a2f11b62894672927112da02345758241006a38c42b1812d13a20a741de8e21130e0cfc05a88bc9c63005c00c80151c6228742da8e3526693946009836b20ed393e108856b130d38c62da9335011a2bac2ae801320ee381c1208019002e005401a812d13a20dac52e83bd107a28945178ce5130e236c14e833f24e2038445e4e078b6a4cd40468aeb002641dc00c8017002a38c48048839144a329c7038a1d1c8718f409692949c0f16d499a8e071c6b4c8c8888ca49c6316d499a812d0026381c99183e70b6a4cd441890772222006400b8e17002a27441ac836306f629741de8e309c0f16d499a801700320054703812d13a11e9e3d387729c0f16d499a8019002e005452e801320ee381c50d83e72222385c1de883306b20d8c1bd8e318ffe4e12703c5b5266a0234575856307ce090400990770032005c00a80352222385c41c8a25194e339470389d1078647ec1ac836506f60a7452e9161056a261c8b388bc9c0f16d409693349aa727144bb8d6b14ba0f445d886430c820cf415a8d908b6b090400c8017002a27144bb80352222385c7188a25144628bc6538ce5130a317c68388db1aa6402471a8e4307ce0fb41f883ef13a20c7c1ac836306ca0dec41a9161264635ac1e88bb122a6459c27f88f1175a25644d08425099e018c70344cf939e13fc6c88649056a476a212c5630cea185c2da8425099d390e00c8017002a00d44bb89c5002641dc7188cc91aa6402471dc36b1f0538d67188a2318be3f646a990091c6228bc46d8a2318be289465382410032005c00a89c512ee00d48888e1707ce0fb41f883ef13a20c7c1ac836306ca0dec41a916126460f445d891530f121e2c4788d9112b2381e0ec89ba9aa7006400b8015004238c45118c5f0032005c00a8d731c0e354a6b9c3ed1ae5354e45b80191c6228bc46d8a2318be004c83b887d1fb209143cc836b1c6a2bac9548885264619c441a83391046354a71ac8b70ca6012c43d880b07760272718c013107241da64ac0170032005402291110ac615749918c95143937c631e8caa9743155439f84c094af2ee48aa47a7979e1e9a47bc8831f5a4982477c15903ae0fac33b80ff1be223da32bc3150ac6056c07e80d922ce23bc4b345d1978e19d47d740138032005400b80130041117e52e89868027444470b882f002e006400a8045138a00fc4bb80351c7645841b4801308be4c8c45c8e310bd63b2c8188fa513161cbc4f082170daa174499a8657063e3df41b1900907ce468232bd3350032005c00a89c512ee00d48888e1713a2101c1f68a8f06c6258c3ff8f832011174600c8017002a02342e88a5d15d627442b18f6e88bf176452b40139172005c00c8015143a390c71a837d1c764584073836908be4c8c0088ba1002e006400a8a1d15d615744c5882f2062004c32b87ab8e5e2eca22fc0170032005450e8e431c7645842d69335002e006400a8a1d00222bac33a845f01ce005c00c8015008a00fc3d5847f1c6240c222fc01115d6005c00c8015143a011401f86390c7a286c037845f1c6317d47184e439c7645841b48019002e005404688ad0ba2297457589d10aba3bf41de8a1b1ad21c0c4af932318e2387c31c86dd00de091271dc37f183238d271bc66300dd38d600c8017002a20bc021831f2059295e2b68f288813102452b4e318e76468a70ec0f103c2052a709ca870cc60b2c53b4ded8cc616926eac5e90cc641526bbc31f002e1b9c57591111c2e4aa444083e70f860d8c6bb901d0f2e1ddc725826b0e321ccc1124d539aa61dda6dbc077051e4b9a6bbc81d0f464af26b9cf7d13a135964198ed2945317b48274a21945228841374d5b80a2130a6a7c81906e20cfa6a3c6c70d9e34760ce81e299ff008c2d24767905e43b23b0c4c90f8e1d721d4c06b03461bb438c850f085a0ea403e46f595d202345804009994e31b42ae927710c2162c15b818b09fa3644034898f141633fc00483310ec21d9c4c34009801202dc37a4cff98da15742c584410ec331b42c584fd209a1d845e24cd38a1e1692661d189235131fe2f5912297fb40bc046868997fa1a245ac4c5b9e7e2e7a61dcb7716fe1e0c5bc4c37a4ea163c611cb55089a2e22609c55323592ff63448ece976722e475a4b038d22177c2e6439d8d1e1b1a1b0c82d06fe4174740810d073a0c8429d836122312aee8c990e107652ade3318a128f7f49ec3df83b294bf30dc7aa4491864a1242513c5d90ada20b48ac8cd0818b15b441685a7269e031400e8cd11ea2173a32fc5f30ae6197a501ccff173212540798a031715283e45a90008f4f21d43d38ccc94072d9c73e89e70daa004460e8b81042e1574598816322162c6a4bac10d27ad1efe19387be915311e423e8bae912f107424248918d1a4c623bac8b50ee721cc43883db19991d9e53d86e30f211d868bb83170f221b944c3475b87a2356a030c06114691d6641c8c5b12211a7e046804a8d1315742ad8b688c430dc418c8b028b0733640fb82111bc6329c36b8d731b56077419783d9130e23a42b5907e8a0b21c428686d0896f14cc29f86ce887b02dc0c58bbc88131cd42f792ec88030c2c17282e907610ffe2ae8b80873b176c5d142158b0200420e4cc7f1fae201a098c36907a2) (ReplayFast.packedGroup 6 0x5400986530cc61564344882d0bbe1a44581824503823862009c8b50f3201bc33386690ca621cc66682c3057a083c3eb87d902ee198c3d38013062a20bc1bf837d166a2c1c58e82451f121cbc39d80251675004e41788b50f3201bc33386690ca621cc66682c3057a083c3eb87d9002a1f0c0bb83bb0cc60d943d382451f12213c39d873d00261cbc3be84e7087220a41bf83491606261c40d89f112d22fec14e8339a15e2d7214ecda71bb5004e45a879900de199c334865310e6333416182bd041e1f5c3ec8245002a0eec00980d7196e0cfa009c6ed0dde004c8588e1903be44a40e08ff6848b22d43f986bb10a1083e3bd8bcd101e10ec2a684e682ef22d40378ccd0f3221cc15e86530faa20ac8fe8a770ef21dec33386ed09cd012e28885a0808b478c2d5403f8b42169428887e4806b19640084013812a024c048801280331a3c24b40178c8a1e2443040158032005c00a812d266a011401a8a1b1ae6008201ac12d266a01141f783f10032005c00a89c5006a385c1f3911107da274418f8363106a4c8c025867d175a26844a8801320ee16d44c583751082288c62f803f201e28ac5f48cd521fa28944fe8ca702ee091436e896105020aac4724177802641dc00c8015002e385c02283e7222204b499a83ed13a20c7c1b18835264625dc01a85b513160dd44208a2b17d200fc87e8cd507de0fc44e2804b0cfa2eb44608567138619c45118c5f201e272c8c88a25194e1d348e482a31ad62ec41e284ff1ece1e42025c03f002641dc2da898b06ea04b46709334807f006400a80171c2e01141f39111025a4cd41f689d1063e0d8c41a932307de0fc400990770b6a262c1ba88411446341c62f8a25130a271401a87cf0f8a21fc5d68245203a268401f8aeb1aee2f1c2b189e10daa261c05e8d73084a32cc804403f9c2e006400a8017008a0f9c888812d266a0fb44e8831f06c620743e282450f8640742a48d010b6a377c1ac9191002600fc9bf80791f46083c8f88abb249e303c31a838303361db470a814a808b006400a8017002641dc2da898b06ea04b499a88411446317c022803f110a220c633901d08be0ce499192a91396012c0bb871d08fe37bc818829d143905de0968013002a005c00c90770b6a262c1ba93351082288c62f88851106319c22f833926464aa44e5804b0fa2271401a867f175a4074022803f12ee05dc8188555053a4a0c50e85f71bde38248b086e10dbe03f44604177825a4cd400990770b6a262c1ba88411446317c44187d118ce006400b8015006a2714442845f06724c8c33f88eb12563f6412292a9139623c43388a2b1336332401f897722221d0c8b084bd143a3234327856f0bda18b470e84dd1f0605dc50d44bd86ea210451788db1456266c5128c6d241644940ed8d9105fe105a19cc12d266a1f443388019002a005c00990770b6a262c1ba88411456266c5128045138a00d488888350b960ce42ee85e10ab215d48189161130e2bac023871d0cf62a8a22fc01320ee04b499a8019002a005c2da898b06ea21045118c5f11061f44442867118ce28ac4cd8045138a00d4888845f0e4212f499188350b960ce42ee85e10aea40c48b08aeb0cf61d0a25ec017003200543ff8a1d002641dc2da898b06ea04b499a88411446317c441845f0e42206440b87d10f86407463388851fb228ac4cd8045138a00fc4bb8035255219fc70489cb175a23ac05e804b1342243c7a381010e8640c42aa84bd265a10fc45b8c8511f2402432284d08fff004c83b85b513160dd409693351082288c62f888308be1c8440c8019002a005c3e888850ce240746338d071456266c02289c5007e00d48119323255219fc2dc89cb11d602f4025890f02020a748188743808e2a8a22fc817002641dc09693350032005400b85b513160dd44208a2318be2214338901d14562fa4022803f0e52117c50e902326464aa423f89cb2062012c14e445f802641dc40b85b513160dd40969335108228ac5f487290032005400b8a2318be319c44289c512ee00d422f9323090219fc1e2445f802641dc40b85b513160dd40969335108228ac5f4872910320c4c00c8015002e288c62f88850ce2407451788db129228946538c6d008a27144bb80352222385c41a85cb06720d8c2ee85e10aea101c81891611efa2bac23c80471882402493a9277266207ac036843c878b205c18b8319118a3d1c48e87d10e490a762f491a2825b44440468aeb002641dc00c8017002a394441f8a25025a158c991855d194a2872096c019002e005409689e10daa117a096c12d002e006400a801320ee16d44c587ff143a20e45128ce518da0234575855d0de627144bb803513a20dd414e88bd14ba0f14106843f130e162c36f863b0e8522f600b8019002a1ffc50e801320ee20e451288bd143602345758ce50aba0a7452e820b130e1b4c36e87190f3e091245ec01320ee005c00c80150ffe287441c8a25194e02347218aea8fff1ffc804812d002641dc41c8a25011a2bac8888ca52646158c45e86410032005400b89d10786004c83b85b513160dd44b68ce5194e023457589c512ee00d414e8a5d1aa60f141068a17130e253c36f8f93050522f600c8015002e004c6b190768fff16d400c8017002a1ffc0468aeb222204b441989d1088a22ac2da898b002641dc1ba88411446)))) (q (q (q (ReplayFast.packedGroup 6 0x260a097c1f50e76004c39e8263153503ce0fa873b01e6004c39e82631efa2a6a079c581002607d439d873d04c622cc0798f87025e2c9c58883671efa039c060831502ee257c4b38e1f18f63e842c6863900dd04be45980f31f0e004c2c381f50e7a04bc5928e8f161d04be0fa80130e7a22cc0798f87089a1b540978b0501ce163c4d78e1f1efa3bb2097c013116603cc7c3844d1d1e085c7c28c53160e27ac9098c7b0c723272079c5810026161c0fa873b0e7a098c459845f048e2e2c59882f901e6085c1b386d5025d117e5bb8b251d1e400458742479efa07d4009873d04c622cc6878675200216046ba89bd19ca091c59d8b1102ef0c541b48176848f35d44e08be9133626f466c847f089a1b548f08911093a30741238eec8027161c22f88b30d123e1c39081f50e7635641318d570e7a354440c881506da085c0098c1d18d22f72009c1f50e7a161c22f8d5111661a247c3872106da098c6ab870307fe20b440c881514e22b845568b5b0ad23df42ef8b3510aa05dc1f68d5f002625944af8b5f1b262f7c5f48c471ef21e1487e8f931c4135665a5855d168d355e5bb855d16b93546592855d16411c86585855d161d117e41787210bb21564459826303ea1cec7ca80c508be21541a4ca27069235644148cb925491c862f588b3105e20642ac858703ea1cf4131885506ca35442b18b770e422c926a8c8190ab22dac3908b229a332e2c5a28f851661343e5b58b371f0a2c8a54dcb4d16663e1458f4a6b96ba2cd47c28b208b0f22cc2c380108cd735643318a6b1bd9117e459866b1ab1030659a8b3b163a030459941f5916620bc37c81f4875f026404b87ea83eb3b4c459882f10a2214c79281f506fe098c45985df17fa0be4017d1fd005e37cc14e41f5916620bc42885df116620bc429837f1a3222cc417885306ca354443a83bb1e4a117c3cc82631da6484c3c083af1dae1a246878a7d15722ddc5ae8b3b16d6268c54d8b4d062a195c0bb91a518e2257c2208c471a0e07d449e4d0f8d120d9436b8d57168e343c5994d578d12355c77586d71c52357c59a4d579aae3bb268cced3116620bc429836510a23c9422f8d5110ea0eec909879904c652449ef947f1ef61b5c2ef8ed70d123b7c77683ed1a313bb618a8b1c9dbf3b7c775cb05164248bc5914edf87da38a459a4ed79da6004276ac3ed16713b4e459882f184d3b3e5948b1f278a2c8a06ac0d5012100be0178983254d3a8e44f81d111393a367468b22840b065c75183b3040a0a6a6a8c45f0f32098c3d88d509aaf0c5468ccb351d1e2c1a087c31516890106087804087ff0ffc5b3445f905e117a4d1d14d16ed117e459887110e6068c428866700fa0b0c35d881284c722cc39787a91346117c40e885310e221cc0d182c300fa143c2858bd704c646b222fc7a90e5e22cc22f49a38f521cbc459881313461ea439788b31026207442886bb10e1268e6ab8d1889df148414089571346022433d84ee9d934bac03c819d24b1166e398859a9d87329c4c288650c260eec0aa83b49d6b2ca43c18b269d5b387c4f189af183a0cdc2c74ea58dc2261c0f887289d432e6459f8b7b16de3a7633a8f409b6b198c6da4971873625c430a4e998bbe2252743cddb15ad3a0643988750f6a333273fc4a32711260e34989829cf315fc64f4e618dce1e5c7d449838d2a00524b8c98312e10c9e19380909cbb0dec9a24e578bd622e47d24e5192b226ea721c8b917311abe2f786ae9c6b1e5c5cc47d78fae1f6400a412f8e022f7c51585811d3a20fc5ce812f170218f45078b9e9c6300cc1a08a55068a0c641e791d49c3b070c0e083628bc720b42f18ddb0b99280e5018b569c33208c70bc7790a721df270ac8230aee15d4703c7790efe141c2734ddb8af215dc0484dd187a2476a6d3c3f924d919ae93d88b30cd6484a6bbc7411ae722d46b1c5f51f4934d61f38d34913322641d94d4d92aa4552553c82f1da9124e66c8c6d092524c635180148e4f2fcc6a6465b8cb6004221cc5eb1742169482780ef81de02420dec727037a02420a9d3b51221010e45c888f198217e445c831f105e010c00888851102333c1f387c306b60d7408280910dda5004680843905da08fc4988261154e354c0a984bb1cc20eca021c31f105e33b44428ccf07ce010c082835c9aa73bb455d4d1d9fe24ad206dc55d24ea162c03680e501b649fa645c57b19152abe14b8aae996f1f441f98882992b4b343bd4c938dbe3f12635c8b1103e4ada620c5730ae202444118c0f88ce28fa5fdcfb717352e8696d931e960707043644aeba4ea18f46e840958c7a2da2049c57d0af60246048809501260052541cb630c7a2df252ed06b0ba5287633a8b7e943717542e441f589f60e4c0fa8d75001927865cd8625173927461ce8ca50d1e19940898a82939717a482a49c591621a3c451498b8bee013c5d049779a3a1b1a472c5ed1bd922fe2ae916a917b08440038a55067a062c7c8484f930228d23ffc82110a91f962b18c928edb005434990468e43085c3318ded0b42035c21f8c6a8b6b19d445f44bd8ee632b433483dd10e9125e33a8f3a88bf21c4389850f1a3110ee1be8b288673177c773429d880a0052122c8750cd23c420bbc3bd067a0ce46d386b6804b44345924013916a01bc3cc86670cd23334329887305860af410787d90fae) (ReplayFast.packedGroup 6 0x210c27283271b4d210e32f94090c69197e3b293331819134e29b876a886f407c0b684370eca2abc0d1863309c61daa21bd01f02da322c19387a3037a134c048806b034215f421b44d3837a504c2718637032e05d403e84d3012117ee2ad824a896319141e88a2f11b628946728cc924de23c40578927099e076a193c325064d125e2ee889082a719c444740218bf2283c01088af1f2d022e33a8e83255100865cc802100222dec5b08b970c7a15740458d6b147626fc417837f02a60f9c1f68b3f063e0d7484880fb16de19d4a274153972e2e640108b6100222dec31e8d6b146a317c0459265110a2dbc33880c12031041636586d10d26155a064c47f0087158c36e8496804300847ca85f3008612c45b7404391262e640458b5108fe16b4010865f0be620bc1bf88571f2a283c7428b9716f619d40218a49148e38ac6538dcd17622e343c085fb109e1cdca564043941e2e641bf80431d4100861bf8c190be620bc1bf88570042022c0a98b6f13ba2dec2b1870d0e6e2e6433a9015167e0c7c082884f239d0086507837f18322e14045815316de10fc5a88b9900424fe40fe91808043022c2f9882f06fe215c3a3802117322e5c87c8b8502a62dbc4218e770191054e0868a268193054c33886750191210e56392a501da334a0a9cb5108fe2cfc1f68f5d02a618e44218b7a82a7158c36a92a91cb6292418989bf1c5616f468a815280432e641bf882f170a1b540458b510ab2209c2b685730ade15c45b78b7b08da008423f867500f212ec08c823907ce35bc696919b02122cfc5c68179155d17ee0458cc10e8e0dfc23888af17322e5c2f98b511d0a197c5bd8ac709622dbc23f86750ac617ec41385710042046411c83e71ade4aa407d90d3149117ee2d086391eba39dc59f44b18ada4d2c80c408b8bf612944598b2b096220bc1bf8df9063e0414660837f12ee2e1410b8367011625d45bd497795ee0ff44578f7f1e361a543498fcc92eb2e1410b836707a22bd45608a852452330c3c08f35109e2d842ae92770c7a28ec315896322fe47e418c91d70689213e18f837f105e3e54676884e81170f440088e8501161e0466149438c2618440c0841f1779244e6ca8208916752b45cc889386fe3062064c0c916f512c65cb88b50961041600d81050889213e18f882f158e0244a0082971c321de43f4876b21551f9e33683db179e336c438466d90ea19b478847b781e216aa3dac537181919762f988548c5733ec19e45799f060f4478f424d8af21cf400885eb1172216c0088381049915e600880350f6e3b842bc45779bce15dc6e6424d849a31fa2bcc37d002217ac56545778ce211d47aa424d9d0a193c1264035802200d445a8da28957067c4494035916a003e01a8011001e21d42f9927b0c561972065c31f07fa0d1c44f853f26ca1f9c81b82f11caa0ee41ee80cb02f10d3e45a84bc818303042558055069d12ae6ed8827105a0e0469b434f8bce15b42bc837f12e90ce673e9274846f213c30941f596322d944a18b548183177c255856d0aea15e42bb8ddb0ab220b41a685c30d221a340608bb30672215c1be834e81830d343468691002a170c6ed8827105a030411b8d6e81830d3434686910b8619c4255856d0aea15e42bb8ddb0ab2117c0fa80130e5e0be48c8876b14d622cc54d894301821ed47ae41f5869a1a3434885df0e8e07d425585c30ada15d42bc85771bb615641a7c34f0ed6464235cc4b70a6625da2c3c7fd03864baa1a6c34d117222d458a8587172d1a8e822863f17aa244a2c3c56d16c215d42ac8e890a1718f45bd434fa8aa4f641a787b51d11117e1b486b8869f2c6c80a8b06869b177c2bb882d10aa0df4351834d0b96044c28587fd00261564255856d0bbe20b442a837d10a215dc35185cb02260d3428587fd0e5e0be400a83650aea376c4138823069e01dc1158f4d2a12161c5358a9b116603044a187b508be34424a1cb2f1d1e2e22459c55918d22c1a1a7c1e3069e1b3c2a9866e8ffb4bac76481e28a17177c25588270a161b1c365854d22524c941d9862e8f6b18f453c8ab515d22e046a58b388a17177c4168851095615b42ba88270f6a078c367854d0a161d1c0fa866e8f6b06740cb81a30d9e0ecc2a6862e8d47123429780991a8d12ae6ed84ab115e177c3478a4327c214f41a6c82d069a172a333c6a10fb6290a2c3cddb0ffa3852255c5790aee10ec35186a10b86464221dc8af1efd0d260b283b883eb07d43d987b5195a004c45a8ccd10ea066c131d33d0d9507d6411856d0aee22d494d88730cce333416390dc825f132454540f39eca004e7be88b3025e3e1c41780f3002607d439d873d04c629ac2ec856d10aa0d24062412f9efa20bc07980130b0e07d439e8263116604bc21d8b3b163a2ce459a8b370daa3e54583912d095600bc68c44ab808e11fc5348aa515b219d424b8e6323b22cf43e18943132a1e6457d84ab093d10ee079801303ea1cf41318a6b0026161c0fa873d04c610ec7c58b76887722cc417802f04c607d439e8013025e343c23f88b3105e346433a86630bd601bc42a8fa11cc6125c6e48f85087531a65888f851609314623f8c511ae91c8611685968e07409c582445f9f423b1478b8dc9048f113469f4135826a0d62079c0f3105607d44598df3048e4a245f7829c848f03cc45981779be6)) (q (ReplayFast.packedGroup 6 0x2e0a50aca15108134d67328783157a2bc469a8b3c9ccb2ae45768b3b1a6b32dc47d48ad90163c9c3f5465d8bf221741bf865d1c52004461d863d115a0f4469a48ad86fe22b269ac85d18b6372431282af0ce234d44d140098c7a002260bc74f0c2122b679a88ad105e305a32ec82f1e6a22e432e4e519c9a2e0c3c788c29c9b1e2c3c191c49c6f1e0c3c78af11a7d02ee33f80ba9c6b2db43c18b6a9c532d7c3c18b5c9c2b2d3c3c18b4c9ba337441b38b2e9ba30d9c75a4dbf91723e526d3cb130f062c426d1c9831145361e6c381c70035361e9e081c70039360640e8f9a9aaf0c249574d4999fa1f3c9354c619446317c5158be90b8a28bc46d8c61144934b645b8e368943113440a8dd71b02085c10c82111fba237c6c884ff09f2164c25080e7009132a641c8ca9133d30b62f08ba297b31f3c62b40ab8cf602aa5dec7d1253a4de254cc3d124ed297e6fd858b209a475a529cc41259d21360e681148d3722e441786f88d2f3eec2ec4143967e20bc34b801116722cd40a180130e5e2d0c31e8bb319822cdc58389b31b091a5e0a1882f0bd6186c59f465b905e213230dc72f1859050e0a188af10562cfc08f89831efe34b444e44a38daa33646e086d90945176623f8563132e26f42dc8c3501fe2a8a251ccd919ca425c07191671779050e52985eb02862cdc5a28b3f14a622e4009882f16862cec5348ad9154a3e547658851225a2c1c22f8b1d0e7627949148b330f1a1e0c8b28b3d147629247c18d6b22a634dc1f78bad11ce190c54c8b3882872cfc0098b43168a294c59d8a6915b22a940a18b3911724ba47ca8ecb166644b4583845f163a45944f29229147629247c1878d1ad6457c1f883ef1b0d050e52985d9105a2cfc0188a530bb22cec59f801316862d1436a8143167a3c5c3c184a3246610fc37e8eab13c6317c23a930b274d128e3c186d50c7221847268a3b0ce238ac52f414394a6176459f84a30dda13946a4865b25f63d140a187d720f2044c66844a394a615b441690b916762c742ec8b3f00262d0c60c811119a21a5c34d9079091a1f5c4f28fd50f02186c39d923317c2128c077880d060a01f2529ca5300222ce459a8b07167e004c81e8b428673039c19c4a5394a6179c59f88b91f2d294e6ab8b4500222cd459c8b3b166e2f64599837f105e294c59f4d579aca2cec5a1801116722cd431e8d6b1aae2cfa68cc82b115e11c25ecc67517b218f468c8b429b2b05a467340d1842203448bb4d6f8e7e3aea017c8ab005d3596455802f167d35662fa8d648edb20cc3b6410783ba041a294c52905ae23c26abcb350c7a157451d8e7d137e162c21f844d1666355c9748ee31cca2cda6abc73b25d217d459b8e970cea2d126a8c223199900be419802e82c320f45128ca70c8a05846424017933e005c6c892690f96220a630cc611a7d35160c48e509a7f32cca7a4d3787e23512696c4050fb64b52690c1110ba50026636800924e90d0618c80e10681034640a881901a11db6455876d1cf634764c188a09a33004c59f4d158bae4b3a687c9631ad133ee5d08aff01d9334e2f685a5064603b265ec5570a5e1a344fa4c9d8bc24062645c6d518a1250e013894298d33fec65e40cb811a032a351c0e50d4510f6013843c983305a4a554a5d9bb62972289c1cb0a252f561b48dd08ec31b743b04bcf864234da313c16f0c4d2bee6ed94ae958f024ca18411d8cc60472054c08d01512a6e6ed8dbe94d702347d94573863e369a191c571209d05e62b8832282d30c840bc409182d202420b7c16f01210446088809081db03b4048417582ea0242069c0d301210c8e2b98090818f031c048417986460242067c0cf012102c60588090803b00740bc417b803a05ea00dc01b02f1045600d811494872c2c58792771631213e592863d16411ed61e88df08f4722ac35c920e8f43152c24484b88d5f157431d84491a35098e332911f0332098a269c79f0f2e2e5a21bc0f10cca3482213c4370f3e1e5c3c086e706c2134c3578b970e6e330439b8b6115161e841e88bb106d2109c51d47a196d22a6c58646af86c2177c3b3465f864e339a269c3610bd61d9a21ccb5122aa2dba1b0d01f14d619941b090e90d5d0d863cb879f172e1b9c3cb87a1203e10dc4278a6b09a6290c3d187810cbe15b421c87b506c1197ea25865f0cea405459c4361803617ac332882f0ada447c56383611eaa4c740cc852f0af51ed637387970f42407c21b884f14d6134c52187810ce2197e1e88ee90a5b3d0459f44d38bd61994417831f1cee33b42b6857301222b2c26986c90aae14b42998c0c89a70a5c18f84d3032a05941d886a526661ed2269c76509a6197a565c19b03222aba563c56d0bb22afc386885694d71e7c3cb8a6b172d2a6e0738d1c94d71e5c5b0879714d62a2e0108b1494d71e043cb843701ce34745bd4a43909e38d24eec0d701f6053a4bacd75169522ce0b287648d5f37e439a85ef08ce014407a86ae912718e42d5484f905622bc426c8430edb39ec202876c8873199421c4843915e20ac7bf889f0fc2260a2bdc6c9109a1b3221bc57b0f3e1e5c21b8781172e3c8c5ca416b82d602422bec21f298915ee3d191010af6006c2be884e8af71e8c8808843012215ec427c4390021210e421856f0021210e4178bf0886f10dc80f816d0f4644043458687002a) (ReplayFast.packedGroup 6 0x11cc5118d070a56134462d808d1876048c70a8e651e6a155445885e9126218e4363839d130638d41678c3511f23942498c1231c2a217c2f4885d09a2316c79a88b10aaa045c3ff84731446341c5128ca70a56023461d8e65211e274471a8c3511f23944167894491f3158c33b80ff0b6d217e29588e31f421ffc42e847314562fa48e58a2509a2316c0468c3b0246385468f8da7001238a42f8885e91c7399403f80810106394242fc85d0ffe11cc51788db144a329c6e884d118b6048c70a8f350f02155445883d11ad618e436386d1130607543ee841905f6203a3ffcf350246385439f885d09a2316c0468c3b0f0215544588ebb1aae260c7448e290c0f18f46c6452b90ba134462d808d07aa30ec3218d8a89a320dc0918e151f423cd442e8839144a28ac5118ca717d2317c268869f0e7e352461d8eb5015632d471b44d18246385479a8555107228bc46d8a2318be28ac5f48a251f421e0442e84d11d6a37442958d491c6e0fc49458883082e1f0c531452b89a221746e881231c2a3cd42aa8839145e236c5158be9144a329c7d0878107aa267c4328e290c72190c0c485e9187615bc20c82fb101a1f0c67087230ce211d431694b5097113461b582411072288c62f8a2b17d23e846a491cb1d2628bc46d8a25194e332468f8e6507a235ac71e8e3b07e2394447880631a8911ce6e8883a84631a3479c4151906a1a447e14123824608c442e8c5b024e1ef441c8a2318be11cc1f888850cf630ec0a88e671b4d0546118885d18b6049c3de8a2318be11cc1f888831b921e3c7ec83770ee20542239c85d0462316c5118c5f1d263e845158be917b2472c5128ca7024616b47328e5100ae0f544cf88651c52190c2b68c3b11f61a142ea901908e61ffc6d341238462217462d8123092a049c3de8fa11a3e399471a883908fe3b945128a2b14462ed4685899b17d2317c6838caf1d4a18049e38dcd1a6e36b47808bad017a268446084d1088623e2118c12310ba049c3de8fa11cca3cd40468c3b116208c471a883908fe28ac5118bb513362fa46838caf19f2264c3008dad1aea37143e180bd0cee228c7288d1707ce0f540ec8377198d08c679a88b125e60064333829c8247217411881230a56316c0468c3b0aba175471446018e520b84391452b9f42217409387bd046220e45158be91446317c5128ca70ab2347c7328bd91d2614ac43282b707aa394403f83f11d2e22140a88671193a369a295c85d024e1ef47d08231107228ac5f48bd91446317c4988c3b10be3a4c8e58a2f11b616b47338da706ee1ffc71e88fb07d70fc48fb423190ba049c3de8fa11a3e38d441c847f0ac615942b38a251456288c61d8ca713362fa462f808d195e472c67c872918b60b846e48bd91a6e1e3c7a38d3f123a2a8c1ea88e310ca01241bb8c60824708c442f85ad10ba049c3de83eb1c52157461d808d1cce1a1462d8da706ee048c63243eb906a08c442f86390b5a20642ac885d024e1ef47328f3508e620ec5128a2312da2ef473d8c6518b6023461d86430c02181c30483950d1e22c41f383e907d6172436389c51ca211d42a187c30a55319673d885d024e1ef441d8a2f11b638f47d08a2b17d2472c5118c5f144a329c68f8bd91b7a52541f691f71a692ef624a885d024e1ef4239883b1446317c5158be9106a08c431c8fa114d6316c5ec893118761a148a149319cca190c3008bd1110a0fc472847ff90ba049c3de885f107628bc46d8e3d1f4228ac5f491cb145a24645118c5f1a3e2f6444087c51f3e22143c783f102a23194630412390ba049c3de883b145a24645158be9106a08c42ac8fa10b92173423a80fb0e461f0c66b8c5b1b9237343c7815103b20634091447390ba049c1b587bc846321740938d8d0f79054642e81270f7a3e841bb884114562fa45ec91cb145e236c51689191446317c5128d1f1cca2bc45c188e71a7e2ef44ad83f103ae22147588416824f049c71a84950462054406084730cbb40648ab8ba288e708c40938e35092a03040a8882d1e6a22e428d92a508e6289c4f488548a3701e42a9850f230508c609385df1c6905460938e35092a3cd406082311db640641bf810d174601540a8853b038a46ec45c87fe846321741188c3b024e38d424a8da7018a40f47144231824e38d479a8781002220b47708bb2824f049c79a8ea11d95049e7d08f3510ba3ad46e88127007608c4117851b1b4e011c32e8b8315da3a844988c5b011a30ec2b185d9130e0c540a18845128b260c1a3493188fe37348cd89f717d20fc46148a4b22a61d0a32ec04707a211fc7d08d1f1e6a1e043c1821715e2128c4a2899713e2094c24f8cf905f6150c3e18dd28a3716b479a865d1b7e3ad47d0885d1c5200443448ebf0c7a30ea093c47f1f421ca44f88cd912623a840938da71f2a1974714844d2785049e42e8dd11d6a11fc7d0872913f225348988a9313ee30a448c8047237a049c128851b05fa1d0a750c8b91e6924c642e8dd11d6a11fc7d0872913f225348988a9313ee24bc4f88ce5194e0f4468f8e6518a243ac40c8567067a0cfc828818d1ad5053e076814e8d431a844984dc58ce22174046868f1876371471a4e978f16379c7ec91711b9938de7d091cb1a3e39947288e371f762e0a744d2db23bd3a0e4588ecd1306227273dcb3d0f062cea732c78d0f12))) (q (q (ReplayFast.packedGroup 6 0x10ec5238a4f13fa236c3b187cb07e2235221dc0ab11e21f2c8a7415d95ea2a14560821306ce0e143a68d6b147628d45208e2b18be260446d80ab02ba462c12190ca82bb04bc30a861102ba19e47b14381a1522aea1acc0eb000e23821a6c4610e310d2e03d87b31bf90c0e4c18f5b002909866b582038a162d820e4c56d023e177c0e482030d5619843328cd11eaa451489d85a68407047c919911f040610ac236807915e653545134203823e447c91990f9039222d42b685df105a006440385cf04061a34348807900ee00543e0846d254a007c114826113d2215a130c0d700a620b4425874721e208ec1378b150286288417d82eb0ef64fe41308a05173d098618a83bd07da0da419f8ceb0821080e7228af315f5072641685df10aa47ac7e741278ada177c89f411f905a049c08f88b508e1047e06081c9023e177c4168151193a1a34101411f972e050c0938019198207241c085df105a41240608151021a30b464e811f214219c434682611a06379400a835926960f9c60182ef1fde1dfc8fd92011476291c4448a02839333043a38127998220b42ef91e500aa0304800884b021a047e69285cc803322bc80080188167190c4744019915e196c08f868f003202cc44a8735115e20ac30d834d02a2201c3fe852f1a8d047e00c80b31056186c5b78473023e0234059882b0032186c44a87350e6e0c545bd8563142e2bd41a5411f803202cc415861b1719006621e80b3115e225408f8f7f05ee00643ed87f30606005200cc8af0166006421e8d190b0e026435c411f803210f44c187dd115e20ac059885523d6225200cc127011a006425b8689115e356421e843b13061f843ee811f028607243318916896f047c25b8f8508e512de6ac843d0876260c3ee8b2a88e7049c0a1445781a6377221dc43d087622bc41586f908ae196c05988af105640449b290010f45115e21d83fd115e20ac6ac86f90032047c046865b028607262398456803310f405988af10561a3c42a81c9003202642a58497096e04cc6a3401983921a3c45780190bc64f847bf40199d3222bc059843d0a4614ac00c80148a574d940e68842839322bc415868f01820722291c68f0fba1f6c3f980150d9e070c783450593561512239c4730ac62dea239cf851655115e5b68b730f063a3221ec8af10560f2e44e8d0d13050efe9a48ea31a1a005208fc0b3115e047c2018405130600548008b850a9a351a08fc8af1efe260c08f8b84824f22bc41583fd12ee0d1c44f8f0706fe1a54093439da4f616ac09f85048167177c1df85f9161a17ac5ac808d16d217d45a4839d028602cc1f3887d17fa22bc32d8b6d156229d4572811b01ce0ef46b4895f12ce311c4c08c7b1c420e4c2c6858f0c0a182c13d827f1ee90efe1ce8143016621f42ef85eb17fa17d42fc88af1056023432d840313060f2c009889d0f86115c5538917087a18e41df8fa11d710efe1df8b0888af02cc2018983115e20ac44e87c3080a005428b865b073a050c43e85df0bd62ff42fa85f9011a10f422b8b09169e1b7418a8ce288af117c75c88170dba1b7c55e8af115022de45898b29008e0ef4477865708ae1a8c6388f4709f64144577443d968e2d6c76883150fc90f2e0598403080a00544c188af0cb60e742ef85eb0bea17e4415843d2566050c43e8bfd011a2d845cb847318da32ec5a88b7b162a2b0457a83cb171911ce4cb8fb506972dec58a8ac116a22e341a58b2a887b145c43e8bfd154e34a423989bd087a35d45a84473a7f2050c9008b96887b265c4de89f1172e21f45a88bfd22363e8423f85b903722e145b08fb50c0214ac4ef439d87fa02ce2ef85f9115e20ac42180b3113e0e747bf9365024f260c34982f1063e1fd481b40db8c7a036a059c1430166210c5c686dd024e17d42f5887d0bbe2ff4457843d062a285a21ecb51137a27c46ba86711bee228a1e5c63d18da329c50b831b01b60f2c3c588668167050c09388430bea17e42f588af1056023400980b317222de45a78b5f162618f421e872f10a60d9477e443d9706048c54b40b38026050c093887d0bbe17ac5fe85f50bf2023436e843d08e60d9418a893d077a257c4ca833f0d2e3ed4059852316a91a5e58780e716b5148e0598b4702622c22059c6dd11fe2fa47dd8925125e264c88d898708fe35d41a591b10cee02cc68b4473824e1b742ef85eb0bf217d421e8013028621f45fe808d08e61cbc291452b824618f454b45238dba3b941208315127a07d44c389e3132a1dbc7da8b7716220d2c5a64473915e3bda21ec143024e17e443e85df0bd62ff40468d2900262cbc5908b05109e24f443b4127908621f42ef85eb17fa17d42fc88af105602345a48b6916b22c3421e863d024e2dbc397885306ca0e7477e8142873b22bc422839c887b177c5b9801316dd0e764c18f7e824f049c393434b808e27c434b41eb917217ac42d412390ba3cd40918e1503d61ef41a589a51b4d0d2e79a885d03d61ef41ce8e29117221740f587bd1e6a048c70a85ef06950e7642e81eb0f7a1604008903d187507ae0918fa11a3e399442e84d118b6023461d852b0ffe3ad46e88473144a28ac653898512922fa48e588e3073a38a431e855d24ee310c68d8d6d130e0adc6c88069123628344c79245083e10f422981eb21fa1e0c53785230fa50e7642f885d0ffe) (ReplayFast.packedGroup 6 0x13fc046802500b225b467283150fc22a0c1b58d9918920cfc78182b50b0a41fc4748aad0be51f8665383c910ca18e445885810fc21a3c2ea8ca50d960704961911e8fc3023401287e1194e0f2443291fb09fe01644b68ce5062a0dac6cc8c491e060ad483f88e90ac62ac42f947e196fa158c5b846f5958a2a245d741eb83d62df21e5c833079507ae0f58b708b4725b47e387550b4517ce304856b03d23e722d1cf930731127667283c9062a0dac6cc91b31c9d07ae2b18a16804b00640124131856a4cac24e40a78a6e1dea012c025013f2e646848130810b02140af402592da329c18a83ed1ad64f7404f81eb0de6168c01280110daa029c5ad4025862a329c6b58bb112da0fb404f81eb0de6168c6728a8f27ba061427f909b00b200942ff85f314ca41fa012cca71ad625b41f681eb27ba00942f9c82f0be500963798ce5062a1bd401245f3813e1cf445c8c268b47339465383c9062a16046b492770022339465383c910ba00940b18a4283d7329c6b5896d07da4f740c28bb109fe0c5484d805919ca0f240f58c49067e23b450487910b4616147b945a3994e2ec418a896d07da426c6b584ff00b24f740c28ce503d631244768a090f2239cc3aa806913ae10566538d6b12da0fb49ee8185176213fc18a89870c1219220f5c09f06ca0d9c0f584151642117c59385f315a510566538d6b1762027c0f5836912da0fb49ee818509fe39cc18a909b00b20f240b191b9153a2c2c5888a610ece28246c890690f2209fc80187551136248a0f5cce507920c540f58163215e22e455341eb86ce117c593882f0bf2186a04fc31519ca0f2404f817f96c235a4545409f994e2ec46b584ff12da0fb49ee8185062a426c02c83c919ca39cc04f802711d2241447689371b2202d406b86390b022f840758369184207a40bf849d1582168c5b7409f867e0da45454059813e2be40f5805915e907ae00c8b0080b31f84570809f15f202940518ce5194e0f2418a83ed1ad6105431c897918be016456a873d0fca035c19f836503d51f965f08ae5255231fc574405987da020c040807f00b6028c02b805907922a3c1b38aed1842082c730897f1185027e67283c9062a31dc04f46f58daa029e3048986813f329c0538ae900b6015c040808300b201fc04f91c50fc22b8418a86d5130e158c3f98ae4814f1f845708ca7079215bc43286390b4a48dc21f80a7107a28ac4cd85e920b1029e2b785a506e22b4452d85db15ba34ac657409f994e0f243f288650c7247ec3c087e115c22ba42b78837013e0dc4568869f0bda28a46a08cfb2245027e3f08ae10fca2ba48848add194e0f2437a88650c720284041808100fe016c02b80a700b2339418a833f013e035c36986e7223e230c57287f588fe1f1446c47e58fca158c57287e115c2339465383c9062a0dac6b5833f0c724d623f9ce91223d1f9618a89870da60dac04fc7e115c2027c21f8467107628ac4cd90588fc3329c62185810c7a2ba43f0801115f11f8631e8ae907920c5490a8ad10fc2156c7338ae48fc30c541e4863d194e47ec3c0883715d2339463689870fc203841a1820b0dee2bb434f8fe50e351f8618a8987194e47ec040807f00ae25b43f0891f12a6057c7298f9c8fc30c544c38a9514b24a5a24ec6f719ed0db61b683c9062a0cfc06b90d922ce2a7c6ce9053155a2ae441f803d1456266c24e8aa908ce17a4211c8931ad5108621084228f9b13f427d88668f83190c65547b386f6388a3d3c13116620dbc5ce47a381262b1c7f586348db71b6c18d8e1e8f0720941898be68e7703b42d346b9803e1bbc35c47378f123a5a2f1d2090fa20fbc4f944a98f1a359c605415d8952178c6fc813100222e5c22f8b2b162a52b45b08b7b171a0bf4073855d0c7a0f4413086dd24a628ec18c896302ba2f52393c54f08ca130a25acf1d16b112a6373873506c2004438a87131472119422d86b8894715c42d285a101e21e9425a42f998de3fca098c72716ae2cc45cc813111720be425190011635128e5cc8b7508fe395c3978b8b0daa085c0098b9f16022a44566804706da0f441ff843f1d0a2e042ec833d062e128c4f884a88bb311fc4b28ce517d212a630085d887ff21bc62942f996622e640988e570e5e2e2c10b8013173e17ac45c8727105a15b442a836505f2031421f8c5313da25a454f851b1c66050a17cce71173104c60988b671732004c5cf88b90e4e00445c0863d05f20ffc7d38b8a87ff2d9c36a84a885f300441ff8b99026222e4393882d0c36400417c413196ce1c9c5ab8b310bbe17e45ba8b1b00222e045cc8013173e18f423f804716022b346c289af18da04c460f85d9102e1802351c82f1cee0c7c6768179052e1ae470c86a28e4f390c6b1873b17311ae63bc877d0a72139a351c4bb0cad196e34d865a8d2f0f4434ac63d0d2719d4312465ba02a050a32bc3b107f60fe400a460b8136025c35245e38e6a35ca07fc0ff01fa2eba2c3c0e71b5d14ae69b895522a1148e1f881d726810e762f588b510aa198c55b911d073a03ca285c1fd00322e620dec82f063e32642b7882f1cee42e40de81750ae618d48be80151ffa37aa25bc8b50f4d11ce223870088e30f5c8819184887b209c2d042fd86ce0bf41f787cd11ed0576106821306ce0e1457a8a8515820574320864320a23644265894f0502)) (q (ReplayFast.packedGroup 6 0x2a940478ad7156a15b43f04527a0ea127645c8ac08937417c1118cda884f22e43738427213e20242a68e4b0eed12162938ab50ac6127401d8037007200f42428ac50be616f44e0899b17d22444394872b15721b4c36e87c3157a109c389843f158222e440485430aaa126c5544485890a149e2938ac5007200f43048aa90b4638245564609807600e401e88391456288c5f48d070e5220546d645a38a4e2b1401d803d22121d6455c4527893a2b0472b8010893b00ec01e849d158a168c55c86d5122227c44fb8cd9125e149c5568609108e2ad2304c49d158a00f401d85a3157224444fb892f0072158c2de85f38cea006404f45a3893a2b142c2c72f1581149e2d68d9e849f093c550449d906e1a7c242cab50ac62ee488d443d90461bac374873a82cb0a5c147816f02ca136c03e43f58132195a1d6cb7b00262df202dca1d16e5015e57a805b15f2015c6848ad48733175c2338c41157d0c0e4588e831d9a1f6c181412998824152052c73925d90246048807c814718f470140a1903e17b498d80f11741016e57a836b107a28bc46d8e3d077a2b6402d8f7d15f9020e1ad87b306c500fe15f803e81030014641407f82d2116421e405780ae2be41ba805715f22bd403f8afd107628bc46d805a80ff090405280a1010228945158a23145a25244cd8d07123209448128a93041622dc02b8af900fe0eb47be8ae915b204a4572808315a2028c06b80e71cb22b82041c7a900fe21f42f0810d010641647a590168253158c780871f1f01020e3d485550e6222447de8dcb114d020602b906080ff015c57c83751076015c57c837516022bd403f8afd048228ac517894911b62a4c3d483f51bc101fe02b8af9107228bc46d805715f20dbc02d405780ae2bf40098af480af015c57a405b87a238f202bc24106ce0f4471e897d128e2a4c02b8af107a20d9c71e897d128e3984105902480af0f441b38e3d12fa26644a3807f0102020c02b805b02521e04726869b204a082c1cc8bd6882b11642d0412987a20d9c8b98e3c81470284051837902510fd61dd8e3c873310fc82c436d857a33321acc67d0cf22da2141cb9f216a30aa106d0fd045e24442938484836706cc321864111d906ce432886107aa1e34476418580fa4b6c66540b3917201ca042c5eb105e186a02cc7b90f5a511a002c02503d602cc5ce800519ca0f2418a87a7067e0214598820d1fc63f44566802900b2329c8fd886509fe063446791b513aa168c14186490dc64232002c1eb004a02cc5ce8241030a0dac002418583d602cc0128b9d19ca329c1e4835910c902ce0c28ca707922194672836b036602ca1acc36b1e050616653802523f60f2443284ff010a0ad4014805912da0c5456283ed1ce64f740f4818511da233c6c88a0913aa0d644c38fdd08290d6615a86f70eaa1e421a1c5ed0bc230fa155c69100290a0e0428029194e47ec1e4886509fe0ad402c8d91062a168c4c38fdd20fd04c636e87f481673c0c002c31500b202140148ca7079221948fd84ff0262261c2ac82b511da255c4b68ce5067e161483f80b30c120014556836d050506ce0428ca723f60ad41e4886509fe00a402c896d19ca0c547e883ed06de4f7419f8f03236a0d642c281b28167021465391fb056a0f2443284ff0052016424e80b2808b007c02241b38c1241fa042c3150366016465383c910ca47ec27f8ce50686009c04286f3031a0aac3f24359994e47ec4b68315130e0fb43aa8e72855733946cc831512da329c84d81eb004a33ca0d9cce5062a0f241a18ca710ca06348fd84ff1d3e01644b6858501720d64155909b073206cc304815f1236273c3244359817216140c684ff004e233c48383f4810b339418a83c90686329c432818d004e3a7c042858501720d641fac36901d50fce3eb877886b3329c1e4886523f613fc0f5805912da0c5448089071236233c8bd82ab21362e2c1cc83f50c12057a042cce5062a0f241a18ca710ca06348fd84ff004e3a7c0128059130e02141b880d9158a2e1c53d8be4810b0c544c38ca723f6048c3a68ce507920d0c432818d09fe009c0f5805912da021455c8b8b236a0aac84d8399016a1b8436f88c9119a2484483895707e649dc0754085994e0f24432818d23f613fc013805912da0c548bd9177119e23b4490890712ae0d64141863d194e267c1e4886523f625b418a858501c2261c0af81b301090fce1f983f51ca6373a042ce7327ba0214729449d994e0f24432864323f613fc02c896d062a17cc3ff41eb994e0f2404681eb093a1ff65bd927716c112766728315194e07ac3fe836b18920f244328f0300b247ec27f8c21056a01a450588e90b0241fc56085a3093a1e423ffc131130d1ff60f580251729168e02c8ca7079247ec43286430b460e8a3f0d27715590db665391fb0b021e2c1e48dab10ca18e427f805919ca0c546248c21067e3c0c887907f01ae0e8c21f8fc70b4a24d42f685a3000a00dc54e836d0435168e27f805912da0f2418a85a30be6261a0f5c025062a1f843f98b8f0ffa329c1e48865011a00943f08a830fe62e3c31c8ce5062a0cfc06b911f03d51ff6458808d06d22c5c79781ea8fe722c43eac7d507951f863f08ca7079221948fd84ff00b2339418a836b130e3124781847123661f9650b91b48b471b943c585a28fc3329c1e4886523f6) (ReplayFast.packedGroup 6 0x2c941128b7716f6279420085e30f1a1e3c34d8b4b06ce085c53c817d032a149c3b28573047e436c1bf8b0f008e1ffc4be8a3b0a4635ac37b878308fa11341ff4673863e0b0c6ef83e5032a15ca200cb7b117214bc592822516ee085c2f2835916fe29e434d836707a22d2c4f2878108020f9c1fd83f90fae00542a6880f05f610444be90010ffe2c3a200c31f117220bc5fc83b107660a3c14a8401047e0d8c0e387d7197e00522f2c359044a30ec5bc8b7f0a5e2c945bb92a30edd14be41b83ad16f61cf445c852f16d2177c69c452f96f622e439e852f1a862d2a297c52f16b6156c2f28019013e2dfc1128b7716f6058c58780e70daa191453c844d1b5e2edc685878f1cfa0da442c452f8a5e17ac417942a8bcb20bc2f28b5b0a5e17aca1545e58bca2c3c0b18b7a8bcb039c1128b77106e17945a5900b13660eb45bf45e58bca35dc5bf45e581ce26cc6c2858d16d2206462783650bc90896112852f91722dea25fc8b902ba1cd42f7846701ea130c35f9232893728e486443618dce0d843514225844a2dfc1acc837075908965bd8019013e2a9c592882f14f21cbc4298f7b06ca2c3c1e8869b010a2ecc5a58b5b0d122da4023852b10ee050c1128a3b1cfa24544b18bb700da41148b38bd50882227a112c019013e2da43448b5b164a29e45d88d6b133e13fc11282fd119e126c1ac86d2844b1bcc4178a7916f2128473082a31cf2089224dc2fd119e1f2c33986d2888b1c7c467435786ae1b8a204d3d5276d0c863d7887a825f09f413d812e849f0c84127435382d2044422241c187f242aa07ac467097e130c2978d7f01ea4b3a07bc1c107c2066c1f2801b061a0d4c07b414188ce1024863873501ea16ac620814087331ce48748399195a126a201c86929ba1e920a0c14100a10a76201829c91d317544e848e78e62417a471c6ef0ef923862ea8b728f4705d43d148dd89f6063c3c148d9812e0c7c1fd861c91ab048c43048d3973636ac5c3465f993e197c31348d18ade118432f936c8b5f0a5c2d748cf8f161e2426948cda2f6267c26948c98e761b8a462c71f09a5230e5c280131711012e40f92db009601f20d9cb6f0cea2dea02bc05703651bd602b86f48943015c8da4037806e015c2504009806e015c00445d980ae00dc2ec40ff806e015c07f473780ae1cda460c03700ae496a21dc03700ae10ea45ec057006e297a258c057006e12c2097c057006e04ba294c057006e14a2457c057006e34fa454c03700ae250a2bcc057006e15e200bc03700ae005a277c03700ae13ba249c03700ae124a453c0571179227e02b803720a1227601b80571151226e02b80371c61036e01b805701b50f1602b80370789225602b80371c75109602b80370849224e01b805723a91d6e01b80570eb5133e02b84ce8b07015c01b85828e8700dc02b87428747015c1d1489180ae345a006c0370019222602b8fd290ef00dc02b8d4a90df015c01b8a7290bf015c46e485b80ae00dc4694859806e015c937484f80ae00dc47d484d806e015c934484b80ae00dc551484780ae00dc6d94845806e015c7c9484380ae00dc7c147cb806e015c3e5482d80ae00dc9784617806e015c30b456b806e15aa415c057006e4762403c03720cd1ffe01b805722c91fd602b8e6e8fcb015c7af47e180ae45c23d9c0371fb91e9e02b803718d11e0e02b907e8eb300dc460473b806e231238fc03717891bde01b805717591b8e01b805712391b4e02b803711e11a7e01b805711a1182601b805711d5022601b8057011117ce02b88ce8b47015c476406980ae01a22c2c05711d1149e02b88e689a7015c6c8449d80ae3d1a242c53f0d4902a632780a883ef2e1c0fb8b8e86eb1f744e242ab901e4cec18540cd8bee0332127c35f109a0d6a092c1250b4107ae96d911e824b146c236408f8efe14dc703403d9b0e173a01dc68d055500e60738a66806f12145588125105a00dc36a8ab90f562b0201bc03b006e472c4fc894d00722ae412791cb00722ae44fb8c29024a023c2428ab106fa21645548485156204940478037007a328c8208aac807327dc48c81eb155a04940478485156200dc01c8f87154e2a7455080e717d907ae092808f090a2ac42c28fce824b07ac54e8ac5024a2b342428ab1011e3cba0f5c48515622b140928acd15824bcc562808f024a2b345608377022e023455a8485156220c420283fd08062a94350801517de2b241e1854d1a8e175441e9329155904962428ab1024a0dd40928485156207ac1bcc68d193907ae0f584851562049408685e1193a0544338801506d631f444343759bb609440f5c1eb1541094641a837b179d07ae1ba81ea824b2a740928aa106f207ae047803b006e00f441f8a2b1292266c5f482510e5a244439582fb15822af455c87c30f2e202c40787311552150c24f4125953a0dc401d8037007200f46588d7d157228ac516899b17d22464396812515822af407387330dce1e5c55683871552430c135408f811e2b340468ab5090a2ac424e8ac5007600f41b58cb110762ae45128a2b194e2fa48e5872b0da61b743e18abd03d631645568a9911562b220f5cce5063e05a455281eb077a134c5d28782811f1274562803b007a0dac56088b7011e2af44f7872c811f00f401d849d158a0dac6588ab90dce12145588ac907a2149c5128ca7000a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6404f808503fa40540a18039044a0f4431c8d6b0c4a28ec51a86751c56317c5b78577171900e62f5882f0c9e3a142b788d10646327c0ba40118022016c039815d00721cbc101403980722c845ad8019013e20bc6608b0b16c22ecc34d8b590d1212d45a3852b1a16455423f8047138224bc526899b17a2212a0aecd09040501ce01c801116ba2d840ae81631616090445c86d50032027c03985f50bbe2d1c5ac8689096a14ac685847f1916398c70682e102bf07c41ab415d807200645b08b5d00222d6c02d86410c86027c1e88a7116421adc34d83670bc648a45a385f309a6241c08f8a4912c61ffc5e0411f8156457c369405b8032027c01c801116b60f445388d6b147628d44f389bf1c56317c055915f00b62d8445c869b168e047c0398b210d6e0d9c31586d90789016e00c8039105e2d740ae805b168d057601c8b5d1ad628ec4df801116b620bc08f861b16c1047e00c809f0bbe45545ac405b8bea186c02d40f380f6304a060c0150d1a351a02ac77924ae203a01cc05510ba03040798215075a157431e8039023e2c4201cc215075a18f42ae815d11723b2c079805502be28ec4f38e7d12c600e410b817f17aa2c220bfc2172041057e54c83ac82bb015407980c10b02217400883ad162a157431e811f81ce26cc61b40f3a00222e401040c181e6047c39782151516045c060411f81e61cbc10a83ad00aa047c397863d0aba2a6451d8e7d1b062c52079c215075a03cc4178bb3207a2a2a079ccc1042a03061d680550032027c31e855d153228ec51a8e7d137e317c0558d830c7a15745868b0924ca11ec5e3904d07de224202ac5f500320154417861b0b02016e252815c80ab16042fa80550d3600441d6863d105e016c6b58a3b1cfa18a41d68b6f0c7a361458a405b8b02015434d8011075a18f46b58a3b1cfa258c5458d8517aa2dac10b8b2280ab4ba42fa84a50b0200441d6863d1ad628ec4b18021162a2e14595821717a900d63e7805a8027057c64d86f6801f003c02a80350032027c0a188b500262a9c80a40398e062c7a01ac00f02860ef418a8055006a283c45a8013105e2e145458b5106d203cc5b0817f089a25948d28bdf16de00e42ef942b1655003e02a80350182003c009882f073a2d82060c01316a1003e02a834f141e230c00c88b5001e0d642ae87750f0212dc1a78013162a3e842c3409d980a387c3ae875f0636022e26584c704f6231201ac055105e17d4773874100262cac2fa8055105e3b9c3a08019013e196c00985f500322a2c0458b8d105e3b9c39a8b850a163e8445a885506ca33d401a8359013e0e143ba839d0f022d845ed855d01ce278c4f68c1f180a387c4b490cb21fa1d743af83190066463c265873b12a5022e2fa882f1dce1d0400c809f096e196a02ac0550d362e5a02dc0ab17a21bda02ac1f501820c7c04e808b17120154a7b805b084e3e1a060c09d06fe022c5c4882f03ea0154a7b805b0182179c0869091174640641af90f72471016e5b98b5500b62d9404e837f0032127c1ac808b18462e7c2fc90290aba278c25f89ea83eb2e5c0b1809d80b62d9400c849f06b215740458c2316aa2e245cf8a8d1632014c0fa8e8f01ce163c4d789b51372307c5ef88db07fe40a436a8313062e0c641058219065e0cac04e822d12221c9423c87d10eb222744ad81d707e20c04207409d86fa20bc1ad826f07ce0272282c2390b5d12fe6838c7b178e27742c7449f80b60042225c5ef03b50ffe00c805b16ca022c5c480110daa2f4c1ac405b81162e2436a8019172e12fc58c8b9f151a20bc45c86f91d9653dc5aa8b2f008e1e8c5b9822707fe10fc221844b1d0a0d6402d8563105638347318995062e0c643e7849f0eb214123d1cb9711723b2c597808b171220bc37c94f70bd612fc2b680c5087e146c62992a513da25a45478e77168517be304892a897f36fc5cb4427803222e4a2a40a983a2325a045c0190152022c04285eb0ece5152045c019173e02a49fd84bf0bde2dcc5aa8b650022022c1ac40a98bde00640548b9f00b6109a054c82f00223a14054856f08c206f45f887a2884f214c5248019173e379c5c887ab002222045cb87c30e5e109a429c5ef16e612fc5aa89bf1c8e1eae0428b968bdf20bc3d58b96897f1cd400c882f111a17d41be8f69097e21420a0c5ef028120de0fc823e8fb30ff45df442d8dd210b438947af92a21bda3b7c1951b0d1cf607080e911891afe2b980148d7308b407d91be8ce7209c41188f508fe1f0c4888779045a244a1c3c467087a0e1a2f2c8230b49154639f85510985151e1bd8e7506bd108e1f68e5a84eb168c4ae427387a20d148c280d70e0210fc211414f809e0dec2a3807d1c4a116413982391cea053a139c273058209d22a3c4630a8e130a297c37b1e4112c641e8a25194e267c6c684b117610f4e1e980af146d12be41e8a2318be34dc5128ca7133e156c1258cc91b1a22545d883ef096110061d6883916f90eb600c835986b2050c04f852f164a08945bb883714f20eb45bf8ed5042e0c541b3857886b314bc592822516ee0d645bf85e508022dec45c89e50f0219cc1fd83f90fae00542a684af055519ce1ac8b7f044a2ddc2978b2516f627943c088b9063e100425d85e5105e19cc35f807d051e464c10786b91b0e1f6494346bf86b22dfc04f85e50a5e) (ReplayFast.packedGroup 6 0x2da469b8bd1095e1b4c5128ce5194e3364252834f14f232cc4668b5b0bd2085c13944af8d3e275c044895d164a1294210834f075a2df424f8b81012a2da43388a7907a212bc5ad85e9096a2ddc20082dd144637a45bc44b5907632ac5128a2f194e32cc46d917b0c920c0400844a588420d3c1d68b7d093e2e0404a8b690ce229e45a5883d144a28ac5118ce517d2317c6838d3717a243ac1e8897508fe33f440a85670e521274942835688430eb45be836b16fe098c5118c5f16f6127c5c086711e82108224fcb7b1162260c1df8d0c88730a543738d00884f128c076440f90161ad44064095884e2dfc1a783ad16fa1a3c5c0868d00760ffc338883b19c2103c51283f11daa329c6b58bb10c7210e42e08485052a0a445bc812302221f2c1918094890b0c7c32b845f8ede0ee221cc68f1702109c1d68b7d16fe0d3c41d8a25194e2ec43c083ff007619c42078ed5063e20d434683bf29360d8c1ae8383045a0bb411e85e10cae376c2e78597097632545bc442796f602d4210cf7d1671102e2aa873110210ffe20583fe881f0eb44658b7c88170fe41fb43ff87ce260c5c08671081610021dfc3bf1702260c3ee8b7a87ef02d459c43bf8f8619c41d68b7d11022924664834f10750e762b38986870f01ec03c85ed25b61b242808ba11cda05e20b2c5550e622022048c295051e059400a84d71d6e02421bfc833077d0d863c685268097198403d881f0096168428188e286b31b546a488ae869f0eb41b58b7c866b0b7c1ab432f8dfe0cd443142dd8e721b9c52941b58ede0ec2065c8ab10661db406540b5877a0e141d68b7d06d62dec1978b811daa33c462e8f4118ce004c209841125160b5c30489db08020d3c3404013877a0c544be897b12c625b419f83931c420b740da80b50302004a197cb7b070a0cbc3388358865f2dec1d68b7d06d620ec5128005065e2dfa1a7cb39144a00145bf834f0ce20cbc1b0437d92b20c021b0c3ad16fa0dac59c8315077a2894672833f145e236c5118c5f12da2e0476a867f0822104c7108187100e02d48434359875a2df41b5883b069f2ce45128a23000a317c5bf8f41005e2e02197c833254e3d3c14e42e18dc21cea131c3ad10762df2126c64506d6321441e84fd175508de19287f8844b2d946c68b62842b1df43bc82a90a723f32107c6eb181d07d603c85d504c5078e0e78b0283af05e42d085a508c603bc03e41c981120fda0decd0717c6307c23f87291c3e07c41ab8e0b188a1d0a0d9c6d7240506b636a89110c020d5a06cc31901fa036482b417f864616942d080ed01e211a43758ace82830c5c18c896323f226044548344825317c41c340c59062199c76680150d423d6a059c4fd0941029e20881ad0831025604a863d0c8e29e4467409594e205045ad408f812a2d62008c3d528bd003e008800e810b1cc423385e90aaa01cc261822300a101ce39884670bd2155496d81291ab5018693d90a71aa2372a02dc4c70c76184201cc2511bb500c663688151da2162c2c6842108921b8439e402598620ab427b40218bae4e1a00cc22320bd00460188021002217ac00c809f105e217402d806111721a6c428885506ca00e4039802502860c7c6768085104605e435182971e261fb43fd808f0cca2b2c2bd4085905e0c7c6768039117240042f58e77024a198433292db254a3c4c14785a721520ee41db83fb05861f5c1074025875a0fb40128315148e3d0495489a3164629d410b857880e7018445c8011200217ac41788510d36006404f80210ada031428d92a5227a39dc4fa81430ce200947bb40618062006404f805b202a050c0108011105e217403088230ade05e43518297238e44dc6774061802200c400c809f00b640540a1882f063e33b442e802100e62dbc2f590b71cee02140598671014e01845a880390b4a11fc1d68abb07ce2214093c9551e0102ce00c80110bd6008404f805b202a050c0188073105e0c7c67690b71cee02145b780b3191a2d443a383ad036611fc6608061162a2cac2d0843f1e0243448594085813e2dbc0ba81b3010902ce18f885d191a15cc0d980610b4a03b40778abb07f600540f18622814f39dc41790b7063e33b400c809f07a217ac42e8671010a15cc03085a50b4206f40778abb08c60f9c1fd807d08d60054242828f0f02029a030c63925b635ac0309192810b05540ba80c7075a17942b18639046e35aa039c019013e40540a185eb105e07242b68231216e0c7c0a88a9b19da00548dd8c190ae642a488f81270c31016e00885eb094a00442f580b30032027c0188021105e2d440e48b6f08fe0df442b8039075a06cc2b1805b063e01cc95483e7170a097c1ad86d50d7101ce6a683ac80b7050c2968025148d00e63278e8518fe15bc0de908a8063008400885eb105e048c5d88a3518be016c018824d0032027c44780390365016e00c809f0042048c5d88a3518be28ec71589e70022016c34d90991709016e02d8bdb165215dc767405b970615dc9e340399dba0722010c0110bd61d9c0088019013e021480a814310ba00e41b0805b044a0f442f58021162a2a145958b8d08be0bf40ae81631c5601ca0b1c1d707e225fa0aec3d1147629246b58863023e050632188ce80e7258c4df8073028210e2039c6dd16562a142b68be120aa035c5a8833f1b9a2f6423c83c480b7)) (q (ReplayFast.packedGroup 6 0x102224dc08d08bd080e0078133063e0ff41dc8195077620cc047835d06ca0d8c285808d0406144c0c4801d1f9a40dc24d80c719ae1aac35887150bca165a22fc58d0af5080e1fe831f011a026404d8189047d04ce4198302811f0ff418f808d011e117c1d8408f82660ff418f8833011a154c1788e83001e0c7c04683fd0266154c17883cb05da080c1d983bb15ee0d9466b8671050e03ec285887d0d561ac434785af06f62aec5ca85c30b622ff441e8a251446329c68388650b6e023a2d7c00f06ca02342378e750646165e5ca858d9076289465387fc840704cc0468d87032e4f040aa831f07fa154c1768af706ca0bc41e58cd70ce2142c419801710fa0c0c358868f06462ff42bd883b144a261410186128af7003c5ca45778dd210bc38c45538c3a0a6c03b8d8682670ff418f808d040a0a440994205a6fa0622099c98319ae0a2c18f808d07fa08dc57b8553021204cc09d82050029154e41983031306335c18f808d07fa08dc57b83650a164d942a98a6b0229154e0078b9504c320f45128ca7011a0982285c83306062e5a0c4c3b103120ee2102c3b50346081400d805c88df003c1c140918ef202443bb4405930622921e5c8331b410dde14a83f908dd04b6007808d002e2e6c58c837711621f545c8850b0aaa10141e58d6f0fb604b2202c8b1080a20cc90b451b853a1f6c1e5450b96e6158c36e8b55044e20fc5158a2317d2341c6828601037b23e40de4455801e2a245a08b8f02b6055c22a45018be203d227dcb431b1a050a27bc08d002d04be3af812f0eb913c67a084db800a291a268c23d00750aee0fd82ba898f1ebc14044c392161cb21dac53f0a661b2201ec28f07620ed44128327290e2f0c219803c897f1ddc5d284db157e01f225bc077032a30020d1c1a307c908de0ff845f040108ae377822b046d12d6667888e896315b418f8ced216e0442093c127255112be785807c894b009c01483448287050c5a0409f813e2e7222ac4cb098e231201ac0351101109e66d81d68843109c67f441586d613c2206c309059910063778a32873b1f9418c839c87ff13f444443f7846a07bc0058960875b09041c19006872f1de414b8e86869f039c0804103879e2f2497a8102854b0fb4403840d1936149c1528396869b1cc440642d58bae435a131c6e90699090e18c873a83b3376c14b8e188313065400d401796f6005c5c0883306060fda00bc34f075a2df40c48b79002e16b441d8a2b14462fa462f86dd1d263f646f38d4900eb0fc4427401783122de420a807514f22da42008a251446329c62f85fb1a6e3fb400b4039807232720c4c34f075a2df46c481890e9a10541a783ad00ea2df453c899f1ad62ec432284a117620ac41e8883b144a28ac5118a2f19ca2fa462f88db08e23a4c0538d490961062620a83d1069e0eb45be807514f220f46c68a37144a191c322878f19b2339426991b301a21ecc5da831911262fd469940b59bf600cc2c784fb088e134c39d83191ff102562aa85dd1a8d01d65ad834f075a2df40c48b4b1076288c6838a2b17d202d459c81d917020254419831f14d6335c1fe8b690f8611fc76380750e5507660ec8a491992098a0eccb7b16b6090c05a8b391efa2dfc0c48b4b012a29e40ec8b0f20ba2da42008d37145633244cd884307de454c23f86d3243a212a0eccb7b07fe090c1d68b7d016a2ce47be8b7f07a206245a58a79107a363451b8a25145628bc16a84ff19ca266c46d83ef07e2076426787830c921b4c05782b513a630e41a2898d0437048422a41d987a2018c0ec80e31e0a26ec18b895b1266086a121cb7b075a2df40c48b4b14f202d441d8b39144a28ac5178cc91efa329c4a488db16fe35ac5d8884309fe0fbc1f882430f06192410980af05fe275c7a9892d03b5090e1e883ad16fa20ec51788db14562fa45128ce514f200440c68adf068a386c40b83190486227439443ff882a0eb45be834f03122d2c41d8a25194e45ec5118c5f14562fa46728a790daa32cc5ec85c507fe0eec43282d50f060fc40c686f70da6269c4ac8e0f09690ffe20a8b7b075a2df41a78189169620ec5158be91446317c2e286d517b228946598ca722f628bc46d80b516721bcc1ff831f16b629e41e8886510c618e416a87830f020f9c1f8817d00222fe41d983b10dee1b4c17d828f0122269c4ac807d096a154c12085150e921174406816f0fad105605a8b3916fe3df45bd440b80f217b407885ab094611b216aca25145e0b5465388db1862218a16aca250ee2329c61e8782831306245bd41d782f210540eb40198e7200620c4cb5b03122ddc398846704d62de436e85550bd212e423a8095069e0eb45be883b14562fa43918dcd0f862e04458840b02ca0b147444189812a2d6c08e8b7f069e0eb45be85e914f21b5441d8a251456288c5178ca717d2317c46d842110c632ac3c7878d0c721e0c8ef87710312004445882d5170235241f8808912ba26ec24fc21719ca329c66c8272884302545ad811d07a22dfa1ffc34f075a2df45bb883b144a3364653917b075a2df45bb8a7916f2134446a8dab11ba3cda1dfc0ed070502562528b7b093e2e0404a860b16d20ffc1df86710802288c62f8f411a6e379c67e8b3917a22de418f84af0482377c2108b770e621e5c20744218ce2108424f8b81012a10045118c5f19fa) (ReplayFast.packedGroup 6 0x1041b143f78e661a02119c6dd1b8e492c11983f68d031bac4db44c785b6131a337c6e908c21c4a335c56d15ad093e4268fd883f307e410f846f049d199e20483b48cbf01740a1465b80d2282c3ca465988120e9a32bc7630cab131424d46539302305a328c09705760fd2327c27d04fe101231bc49b274a005a31acfeb1d5e44e42fa45f18be2332a21bc985086e132c3084437930a261c8a3831b108910366bc8208849f093c067835e85a72dcc0fd8d1316c90a8636e82d30f9104a636e87c718ad0216399830915fe202c04282230819021617882a080e701cc21b87b9025101ce04280730f5a239a319c63d1cd118c638987190e7228e2289c3710a26001458c462d8aba474493b4629862a349a2dfc5ed099e16fa311c7290c020d5c00388908c3700ec01c420d8dda0832001c3170005186679788e88c17157461b4091880202422ffc0770ed117f62ff86a48bf317fc337401b8bfe006a00ec5ff003905ee2ff817a89d717fc27544e78bfe139a00bc635002d17d6318801682eb05d400b416b82d6005a26fc4df002d05b60b6801682e705cc00b45ef8cb2005a26cc4d9002d17ae34580168bcf1a1c00b45df8d0a005a2e1c655002d170632980168aeb194400b45718c9e005a271c4e3002d135626a801689cb139400b44dd89ba005a049c093002d15be2ba8016899f15bc00b44bf894a133a106c571097d002e005820c8007000c453402b8056226a0a7c5f1029d148e1b485228b7f22dc33545b7933a07ea0c2c5e90309151e3998c1080b7157402d4353906a0d4a013c0270e7903fe0b48546819b033425c4001800203fa014c029113d16c60158892801b00ac00645af907207ea282c03b204500862d68020864b0c9428240cb9efa032a2cfc56d1a29165e18f8656886f17c421b457d8dd615f22c6c5dd0f4115fe2b88a288aa71cfc57345318dd628fa16ac56d05a90dfe455837e8a27366c0a1450b86d6027a25bc42b1cfd070e0e19324888b0dac10340a99de202a4222449b8c5a005a242c633002d0bbe31b801684a304341288ddb193a30b401d823b110e111417782f7104a05a4219877e88bf0dac0fd44578a7a3f343f582f706c5111641a810d06f60d7a1d6c6e90dd60442007c00f07591026007906c877f003c1df4225801e0892202c00f0de90d0e00783428797003c85d43b5801e2fea1d3c00f13c1030e00780c28707003c66e42ed801e1ef2134c00f24850986007826884bf003ca2c402d801e00b211bc00f1175081e0078b2c840b003c5444203801e2e3a0fdc00f173507de0078b52838f003c5b841b5801e17f20cbc00f16c5059e0078b168277003c3a54133801e2e1a096c00f0e890456007874881f7120466a86010fa5034e39f859e811b1cfc02785f72505020e66a844480bb023c1fe831f1066023402e809701060d8c5d482ed07620ee422b81950039020e02e809b07fa023424282f119ae1a3c007883306062e54007805d01a6023c419808d01360ff424282f119ae0c0c9fc80830d621aac33882ed15ee0d9407d831f022a40d41d98abb0776169466e8a37189a2dca08ac00f1066023c18193f90f35034e007808f1066023404d83fd090a0bc466b830327f20bb457b85c306f61e6a041c09701360ff418f808d079640dc178848480bb003c18f83fd022a0ecc1dd80d3011a04cc4198205040e20a402e808f01062e6c5c387bd165a218c51d89e7042e07da041c00f063e02341fe80d3026608dc57b811507660d944198205040e20a402e855904f207ec14580fb1576068c1c18109021a04ec7f4857f19fe20ec0418a2319ae341c33885b6822b0c7c04683fd01a604cc11b8af706ca20cc10282071052017413c81fb01f6023c00b81c71b0e065c7f481930106335c33886a10b8615fc09d85ab087e03dc41d80231446341c7b040f7801e5432041c00f011e1f0c3ed93f9172a3e8441d8a2513fa1d7c5948e951705017604680f700ba020c6c340f787fa20cc08c837b0b86335c3e18365063e023411b8205040e09e40fd828b011e0eec07b81a3022a044c0c481b5025a4fe40b341b5824628da0c4c00f17362e3c4368b8682cf20ec51b8a251722059ca8541159fd2062408a408387fa20cc08c837b0b86335c18f808d046e081410381fb038e020c89481971fd206262df83b4826718742a981b481a7023c1fe831f106602341b180d304721874099851308ae12dc00e40d3801e20cc18f83fd06ba0d941b1822d011e023411f8fa103fe08040c483b90776072c66b87c301a62e3c70288d281a73e845e5408f87fa0c7c419808f06c6034c1008e5505da08fc007808f063e0ff4419836301a6080472a82ed1e120a6c03d80770572080c15d805d06ba0d94116850b04be144c38d8715080a2e5400a88230f8614fc29e85d304c2119c2044203863e0ff44198363047e097c60888230dd2197c00a87db19ae14c440640d3863e0ff4419808f06c6034c0ff82ed074e1872069c31f07fa0ee40ca9137001e023c099831f07fa20cc101825f077206541dd835d06ca0d8c285808d0a261d2c0c4801d047e034c04d82f5206e335c35589cb08bd080e099831f07fa0ee40ca83bb1066023c1ae836506c608b4285808d0406286411c851307ca101400e80150f8614fc29e80d30ba6126c00c8409801e2e5441e8a2b17d2))) (q (q (ReplayFast.packedGroup 6 0x80c36e8157053e027c2e08639199a198c0cb8409057219d40e388b7012a3df40a1855d048e3a04099424783ee091c0cb42b98dba0a8c102805b1efa050a02dc55d07da222c523898500b610da0abc2030dba0a7c04f84090556170433181970aba333415188b7050e18e43c0867107561a3419c82b90586055c18981330f0a0bcc523888b07ce0fb41d8814285e715741028985086e451c0a18155076d0aae14f809f050e102417986ad0d4e179c34683b505550bce14f82ed013e0a1c04d80990406102417986bd0d820ed418285710cca19841558d55106a2fc4282430584060a1c14f809f08121b740fd87890f16145c31c8205032e093c182848e897307940f88ddb1dea1cb225bc67521dd123e1028203050e145c14f809f03f61e2c3c48197049e39f431c840903f6027c10283d1074e0abc1f783f1096e213a1dac2030dba0a7c04f840903f61e243c582ed050e153428b8639040a01cc3988197076a093c18f8e7d091e0f441d382af07ce0fc46a984b907de213c2978d8502cd12e628b809b040a1e0410382fd1bbe213c369880d0ab6233c29e80e90b2212e2247c639032e145c182c55d124607ec04f8d1107a235ac18c8317074e0abc51e867b07de2804263840509961d8a179c6dd03f61e243c5809f0a9a145c04d80990c7208143c082f3032e0ed418f824f1c560c140e38cf903ee1cc4793848f07a21a4a247c6390aea355c6ef83e707a20aba182c6390132153404f82f3076a0c142b7848f0dd21bac6d281750a6a0bba247c3b50ade2b5a04ac099092e043404a4305840a145c0fd8197060a00245234305840a07ec3c58789032e093c0558fd907de1b4c4678e7d01d249d2127ca3b1492093a06dc55d0dba39f4715892301b607c46e342f38ae201cc155905d0baa351a155c1f70d72071a14fc2870a9a026c3c084f7116200bc4c187db05da368c407880902ca1ccc155807b05f20b0430c8263091e13ac2a042878c721e0417986ab0d520a1c33192db05da01cc0fb830509e60a7c4c144f3838e19c404f843584061024849430583f619c4101868f013e39ac6f3428785e61aa435586710c72080c1028781032e0a1c2ef868f106a00ec2ae809f267613cc66682a3060a203c40987c305ea1b7419c831306c60d6c08684f902661e1421a44f98e6611ba279c7812676027c10182ed03f610246f383b5148e3b0c1789366850f0bcc35486ab0ce218e427984f70b8215d4143809e89e7080c36e8197038e156c33882050f020e9404f85fd08120ebc40485b503ee1cc417681330f0a1e1c21acf7d02860fb421b923a874b080c36e81970ab619c41028781005e01744c182ed03f6050c3ee878b0f12059421b8f6d03ed0bce179809f116220cc35a42f980f601dc2fc42f385e60be41d2815703f6071c0cb8639040610d42ba8d6b040607ec21a82870cfa19fc43e8a3b1cfa199c102831f04d2464c0b98015059e12de36990bf119d0a1e0fd887d1eba050c18f8269232605cc00a82870b2e0eec32c44358ab610a633a83d11ad61a4c3298a3482af1bcc0cb81c70ab618e4101820510ba00bc45b85c1199a12f404f82a3028619d41f683bd062a055c19c805b0eaa27344b98392874b0bcc0cb82f9038e156c31c820305da0f2c01785c1199a027c33a83391efa0dd618a81428673248c4e486130c2205543a7923d07ce0fb41d2814285f30bcc0cb8639040608143c082f905da04cc01788b70b821e143c3809f1efa21cc0a183bb07da0c54345868685f30bcc3c0833905f200540898ccd116e00bc3f5816506ea203c35d81510713172c21a848c86eb0b0c74042f9805e027c45b84bd02860fb466682a3032e17042ae820310ba1bcc31c8781059e0c1420486dd06ea1aec2ee85e11776204c0fb816711161ccc33c867b040e1a7c505879509f213f417c858a86eb00bc04b82cf013e33342e088b70c721e041ba8c9d021a209c6ed86b70b96315425b933a86eb22dc25e814307da0a8c0cb855d10ba1bcc1028d470aaa07dc5dd888b0cf219ec34f8a0b0f2a13cc27e86990b160c7418d89b5113a10a4202433985e6065c31c82030f0207ec3128575071200541678375013e10241da831f04d21adc0868167040a0ce40ae457d8afa11ba35bc83506c608f417a82e71bb6173435e86bb101d0e2641a863902260e2445886b5853a22821c4c1fb106a080c04f8409076a0c7c1348363045a0f441c488648c4b18e403d80771aaa17e431281510d7a1aec27b809f075e10249b3880f076a0b0c18f83f48c4b13dc04f81fb0b5a080c00a82cf08121b741da831f04d20a1c1d883bb0c4a0abc43283f11476213c715926a85e718e42b886630cca1984176807305e641746aa85d50d6a12346818e450b4d0dd614e837485e701cc0fb81fb0406071c35b83d10d26027c45883470286001417946b98cea353444046b78f86102404f829d1162228a35ac6610cca198c41a8d55143515d62ba85c300f91a96260853d25051a8e2a6853f10111a862a685e70d991a6e1d988270be9196e06d81f6886710cc862439b8ce217d20abc55d0cb618fc0ab868b12de27241cd87570c291a2e2ae900512461b943aa8753108a25c2343c96f14921a1a344c5c110e11a1e1ca839302b2055c3a8827d09a6222c33c86d2877f05a41df912e8d0b38fc7a8905c8083) (ReplayFast.packedGroup 6 0x20c014809e8107160402181c70f02055c6dc81fb09ee22c431e83a48053071c2ad878102ae03246dc81fb008619c410187890f16081443e8409071e08fc6f38a49148e26fc65389fd21de267c0fb88cf0746155439889391aba020c01486b102ca204c35188488107071c36e82051b8e492c66a81f1046a1cec16c80bd0ba22582014c1c71bce29244df90ef03ee1cc42aa90df0482379c52489bf21de07dc5238ca7133e258c2ad838f0f121e2c10284c100a2045c041848107a20d9c18b8027063200a41a240839bce291c653899f119e242452489bf0ab60e3c2de919b017a0fc4080404384061e040ab8041019236e40fd87890f16051c458809f081206fc0418143063e010c06681968087050c0e3807303ee11fc0da8042819b027c0e381fb0f121e2c36e8205047e033467c81f6819b07ec04f82070106050c0e387890f161b7410285550e62087c23a848109060334127843f08b639f413081ff1fb2291c653899f0746090c2ad81e5039e18f42c541ff8286027c0fd87890f1608141f783f1109a1b4c51a88cf18be07fc80781e5039d087e10281fb0f161e240e3809f047e1cb4117821f233508fe5f48e2b1496454c127421f813e0fc41f7855b03f61e2c36e820503fe233c68586d283ff027c1f881fb0c8e0f544cf8693074e28f433e8a010936131c1884083838e1b741028c5d1492291c7158ca719f207dc039819704c2267c18e831b010506fe04f81fb0f0207fc0398197043e06fc0a1421f8e66071c1e8869509361a0421681ce83ff07ec0df81430e66071c0fd868107a20744337842d032e1a5424d41d183ee071c35c81ce828f080c3c08157008203246dc81fb0f121e2c0a3814303a204dc04f41d1881206fa0a3c147038e36e40fd820300ba027c20481d1038e07dc23f831f00871b74391919b008627c41f389fd07620c3c24d41d1813e102403985550e6205940cb86cd0d8e204c1d785f705d644a400a85390d2e12120a3c1c71b72051c0a1805d013e10240e8847f03ee15540b286cd0d8e0ebc2fb932483a3071c0fd81b50405073e0ba85f4836b050c36e82050e46466c4f88be91c560fbc1f889fd1496454c807824f0dee126c2fa819712a213140ca8763050207940ba84d91586098a0a3cdb9070a0f8209bc8330a362282098cc9d02a24c9436540cf8aaa203c40482c30e7e0c2a064c2ed02ae36ea051ce59033e1754a4e8c2d228902563c08c148083055c3c08db905da080c3c081571b7207ec3c4878b048e027c20480950146033c02040a3812a1e040ab8247040636e40fd87890f16027c20488230dba153405187150e321fc439881f7019215b426781c7201e38b467c40c983ee145c04d86dd040a065ca26824f1c561c8c6828475038e00ec2a040a38f02055c1018db903f61e2c3c48247013e10242ac80a302f2024c6ed81970c7a10a40e340a38416091c04f86dd040a079410f820707a20d9c17e80a3032e01cc2b684cf03ee071c133815c8147145c36e8205049e258c715834517aa1c8c0138167090211e40e381f7021a125a04ac78102ae091c1018db903f61e243c5809f081204c4020854d0a2e091c6dc81fb013e208c36e8205026e1b3436380c903ee01cc398809502ca17dc0cb8713038e14e4894824f087e121473e80a281931b741028147038e032423f8cf9099e466c4f88197194e21320a3c2050ade15b42f0819702ce036c12741378ce214fc346888102ca071c524826703ed0106123809f104e207c1018137008104c61238131013d04de338801503a2073c39083628083091c04f84090406209c40f86dd02ae08143c08041116e07ec3c58789019e005409b814710061cc439981f7040e08fc0a182fd036a4df41dc836302e608b4a69815c836b209c40f8823057615dc38c862703fe0d8c0848827103e38741b186c9022616540da414783f6091c04f882710461c5415d81bf028619441638146837f136c62e4137848e06fc04f40cf916e07ec123809f0dba033c1fc82e905ee050c11f81f70aaa0d32067c8b703f6091c04f86dd040a033c14381f6819f209c40f88230aaa1cc4389842f0522203417282e706c60d6c067857d0bee043409b92828523209c40f82f105ea0d8c1ad80cf0afa17dc08681370d490106123809f0812055c101878110e207ec3c58789008204c6098829103ee155439890e302c90a4636e8205050f08fc0a18255038e33e45f48e2b1496403c8a984cf049e065a12ac827103e376c14894cb215604342be423f878631745248a471c56329c67c81c7073e15bc93b81968263091c04f83e707f204c2020c24710e207ec04f8409002a1fac0b281f7008206fe1f382690263220c26d81428083091c43881fb013e1024413881f1046080c0208733040e04c41168837047e371c38c81ff13e22fa46538a4b18ba050c1fa83b9077606fc0b992770d9616540cb41319c3a0d8c36681130212150c0e38167008e04c2020c827103e208c45687150e260b04185842f04aa087c0204247903e22c46358df3053a34720a3c09907c20f9418f8269069104d636686c7264a051c09a41578556170433181970aba333445b8203053e027c14385170c72102436e8157057219d433d81c7012a07dc7be814307da091c1dd83151f02248c4f8896f0e4638841c9847902b6193a123c2870556)) (q (ReplayFast.packedGroup 6 0x31c183801d032620e45118d0718be4aa4780847f29210c1e08d81b5166e0bae1de910e8327198c0c982eb19720f7c3d282bd10e20e442d4934b060d0bae0cf81950b5243e400b41938cc619b417590f903260cba175c63709361ac42d242bf852e2fe41f392a916ae19cc5c540c7803a031c41c8a2317322dbc68393b51e010a463f386630d8a1b0c358887907ba49ec854859d228a15cc8bc84d7002a074e1fd81d2818f1f9c331830f018e34ea00ec8391446341c62f8a25003a0afc175401d803a0e7c2678290873f20e45118c5f05e20b2c28542918cc6245c35882910621007641c8a231a0e317c51286630576007443c830f057f2e645b78675201e2f1c780856317a22e145a88be308ee45dc0008b148577133c0bc802302ae19d425a415785762e4a00ecdff063e198c00e830f10d649ec509850d0b5242a457988d925821b342fe809b0c3a0f9c179401d863e007403d85110b5242a45798898803b0c7c03e82bf076e165c1fa90a925ba00740ab41cd8ada20c42ea868f03990e663f385f108064c221c8d0f9254a1df21bac4cf21f6126a025c5ed0cc6102c25187e71a761e9493d827f009619d4667817901da2392025c6631a7649ec2f6802308420a5c02590b684ff137413f83739cda03b21adc5a102fe11a43869308869b15548c186d1033642121a4d27b064e05c48cc8878867342a419c819f07b62bcc21343399a762abc03b842685d7198c26785a11bda42a41754291893642a414840c7899e031c0b690f9065f4d2c2fa4325899e067c0ca82eb0b510c4626785f505d64d2a187c4cf0cc649ec14f8bf7226a43cc00b4307a15217d2182cb0d160e3a7458d42fd97320fb459f42f7a1962e62179cb9925522dba174c4cf05d21692178c8411446317c1658b9885d7005c7f585f485170a2c24883f500350ba626786370c6a1682173c8190c290b762848cbc85b307f480742cb96de0b0e33a852c84df141c275415789be055a0e6cdf51fae384208cc23902320d7c13781cd05d2101a160c40911e90aee2858b8b0dae027c2ac883b144a261c653874d0572043c7be8b988573316c8d742ab813e41ec1a28e0f021e082c1928b3080e306ec038429f899e09fc85480170bea140c9a5427f899e16942d486b10a06126a13dc719041632820b8c7bb00fa336c2d2819f10f1022e3a68147040a1d74045875e80b70fb4445805b148e09ec0b842638f8a1b742e08663032e157466682a30c721d340a38205053e248c4b789ff0eba36a42658f7d02860fb402d827f0cf6098a14fcccd0f6222dc3b98374853b046c1ca8b36832717bc2678d3b214e064c148d0f90b510a1e2f989d4850321c443a82cb093617d45fb839084fb138c24d42638286080c0a3875f04fa1d74102812f099211541e090ff0809096631e88be849f05b411f8c6302e908fe27286ed0eed006616e8018845f533c7368015012617ac24d41bf89c617fc73681be843f19c424d420f8eee152426e807c83ff133c3378681039d037610286d3080a037426941f399b2329c19741ef809e1ce42a585f71e423d6477d41bf8aea024c0bbc4e302af179c24d40f5974203c40f540c782da005a052c36f088900666208dd5188200644e5406b86d2059a00cc739188217a4967857b188217a486b80d7041e209437480c700d64b6c00c82bf05961e041db8b9702ae50a2035c365041e1ba462085e921ae53540638825103a029439c80f502ee0d7c11d825920be01ac78483b70a2634ba0dac1c706e22c320bbc739009e14020abc315167d054e02e8b42814b31042eb80a5041e0b5439c859f0dd253542e686710732119c873863902a607f44408a47194e35ac0fd845f19c1054e1cc820f05aa1ce42cf86e929aa119c873863902a6329404f850b1c922e7a0a9c46721ce1e0400c92da828f00a42bd413788ca153c28a84c509b204dc13c86310ec6208c3758a01039e292c0a94137863e0ee40b98175002a14c4a7f40e58bba020a064c63924221702043c8350b9e0d8c2e584d11bb5020e41a87390d02376c2e783ad1db20442020c29d1ddd00a63c08157008203240148083019a065c04388b1026d033664e883500e6175488f815106461724960848d0a9a1b22043c09f08121e040ab8041019236e4014820303f61e2c0418c9d02ce1e2406680871c56051c9ea820502ee280443b80e482ef28f4525884d1105039624d84c50dba0814072876312ae254c16c81ef0b460cec044823507aa0dcc0b141478406055c02080c90f0236e40fd8029106a020c64e8167013e10240438e2b1b9a11d423e85c9020317740fb40e5a31e195a06dc5251b99021e3c4878b0dba08144ff8a3b1492093c4cf8c5d1106220428b80870a42233c0a187e10ec6253c13c918f0502165c39681f3077627c46728d68819b027c64e816703f61e243c58205019a036c524915f049d036e2ae8c9d02ce20d436e82051cfa38ac49180db02a2172425c80150912196a06dc2050bba036c0fb40cd83f6027c3c4878b040a0b3c066867b0cf2093c3698e7d119e039493a40cd83f618f41e883a6810736e40fd82030ce21a3c2ef809f1bce291c65380431532065a021c68d106a01cc2ea911f0b420c8c6818bf115f500a606480430052065c041809f116205da05ec733060e202a041c1c700e607dc33884348053) (ReplayFast.packedGroup 6 0x5c5cc809517322d842ae8b5106d620f45118c5f015628ac5f48a25171a2a148658a171b9a3a4c0f88319113902565a88017171a16b442e85df0b8215bc24d85f502da05cc1b5883d1456288c5f48c5f012a32b443c927b09aa00541f1888f059e1b745ec81bb109d02565a88b61107a28946728c6d19b22e345428b85089a1b5c6f180d11b62211c04a8c2f10bd031e2bd8b99107228ac5f481fd0b31028e656886b02da1a6a04acbb516a234c41998d7a80ff024c0e74079a1fa0e7203bc3170485014e0ac9088809708446eb404588ea06b201fc11708dd00b68bb839c805305b41d9401d849e05cc3eb40178cc6005c0178a870196384c53b837f11561db40e68cb900fa1eec0cf819b003a348c0bc801f104e208c65c8833020a17b42ca81f90e2e3d34016840c803b16a4230870b02d2301a00bc663003a005c01f914b005100fe72c8663009636e4078805e8053198c00b85d50ada16840a88e59003a3df445b8d2d008a04949608053007e007c2158e450da21b2c04f80290266050c10183cb014601dc3388d5f1b6a08a410387210ff6200413840458baa15b4331865d0b4100fe33180170baa15b42d0843f003a054472c8f7d116e34b409292c100a6007c2158e450da21b2c28280a300ee19c46da82290f021fec400803f1a7a28945118cd918be38bca4a8b8a807f08ec1384017803a005c0228095007d01162df85ed116e198c08e85550da207840ef805f0bfa36d404d853f019d00fe00e8d2d1efa005c2df807f0bda198c03c81791b7200fc0224079803a005c47280f100be36d41dd80d71efa01e42858bea80f30dac00e80170b7e198c2f685a1087e01e200bc01d0096005c04ac7a91829012e45b86630bd20d3200bc01d1efa34b400b84cf009601fe04f81c702860f2c18a8422809700746968017099e05e40f285591efa008c1b5883d1446317c1828157107a288c6838c5f049601e433a8bc721aa2f440004017803a3df469686630096027c0e3814307960c541de83ed0272396c2d490f9002d012e00e8f7d1a5a0dac025843f21f2005c03c8b751716043c0d98b9280f320f45118c5f144a25b466c801d1efa34b403c888528fe4f7c04a8f3680f319d459b900d077a0fb449e860f0539005e7be8663002e421460a81950f620f7a025c01d0cc616a401fc663210a3aa460a401d803a20d401f810d0cc617542b685a1174610ac0b4815106f2005472c80ed047a0d7c1b294f107f2406405480d704be012c197403f803a396406b86630baa15b42d08151106a42a4960803f1baa0c8c23482dd02d21b246738671007601e42bd836b018e06aa03cc3f90f7d00fe00e8e590baa15b40a892c10cc6168406b8835007e046408d867100fe035c03c411b899a1722025c56d0b9a19c40254119803a39642ea856d02a24b0401f86630b42035c41a82dd0d9219c403c807f813e059c0a18369062a0ef41f68c8f067d01e6096832e809720ec5118c5f0a5900fe72c90a90cc617542b685a1106a00fc56b82dd08624a94364807900762bcc2b986f0803b15ec025801d004605fc267404b80960076331801d0bd201fc6ea8ded0b42116401f811b0286097c04f81c7062a0ef41f6813901e203b4027837b030a08e4510821d2966207408c413981ae059c8548369067e257c62f92a90736221208dc01d007e198c2f485a108b237b406b807f065e046c07880ed030a04e469d87a50dde0a342558215041104e600e86630bd237b401f80d7065e0ba467882ca823737b406b813902f6046a09ccded2152198c2fa8671025b33c4296403f8cc617a42d0845908c637b46ea807f24f621e409c839901e203b41a48171007e0a2c16482c50a96179c24d86c9086604fc09e84c115c604b209cc5a108b2118c19c90a9069100762bd801d099e008c09c817f973205ee67882c282730074025c0231a7a288c62f8b99099e19d425a8178803b0074331804b0bda15fc472817f0b4205a407680f10e1a1c44384802d174216ec104404b80960e7c69e8a2318be2e6400e81390dce198c0258f57053e429c3cf852d0ce217d40ca807d057a1de43e182fd110504e60258135973233c417e83e280970074331804b0bda0d6a025c01d0cc6012c09c879f214e0f6c93d83dd08d22e8414885a880973ccc331830f214e21e4188816d1959007600e81350ab2133c0118839144a28ac5118cd917d2317c02582c31716043c7b5404b804605e426788230cc60aec14b82bf0816012c5e68b5713622e2a09ac01d0bda198c47285a121f204d41cf8636826b198c00e85ed0b4243e44728ab7026a04e420184a306e504e65cc81fd19e2403c5b741358cc600742f685a1156e43e41ba80170ce2179c01f927b10d6117413f8138818f07f471c403f90f200fc2cb401d9072288c62f80c7003a133c01182c317310076063801d1072288c62f8663032605ec65c82eb0b524b741c8801f254a43e434e8ba5148a3904968829910d6026c04b85570bfa04d2175c0c702f632e40cf8e4508da0baa0bdc01d018e064c41c8a2318be198c3368d3b00f201dc18380d70b52169496e86c5003e06940bd809705321a741c8c7c31732403c44183ed166d0c1e00e80c7032620e45118c5f060e0cbe28581aa860f0b0c08dc11b036a12b459b42eb818e198c183850b021e0bac5a243078cc6)))) (q (q (q (ReplayFast.packedGroup 6 0x46c09a87cb0b6504d621d811a824b2dac6e4900e8237032401481199bc6134a064c55d0c7e420a02fc639199a03242c582a3088e009a026c01b1072002c45b85c1009a288c62f94950ce20a040498db9210a007c02f81950336121435084e881e7364c08c40e5822a03ca01ec871007a1702051c5eb07e5025633a84b7111607dc3e185550e7e202201ec799116e3df43738c2510e2025465c803d1999025645b806f06da0912030c7c302ca3b12026ccb9064100f61638e170efa0ea42734039916e1704037402582e617ac2fa401b9efa002e2bd800b003618ba005c01b0146002c0128739026a1e7c37380951b96039408d84b3090e122465c84e68057177c01c401b8146002c012802b0f3e1b9c09282a900364fc456b81d90fd1006e03081390f3e177400d90a717f233343348ddb1e1e208401e401b8dce49ec1ee84650696006c3b2402b86d601340518025173207f418f8835171a2cac41d8a2b14462fa462f82f71b9a220c116847507ce00ac007404d8016028c01285dd026e125400b836b17322e3449f804c82ff0c7c77883f90c3501365b0855d048216b46f38e93087602ac8af86710c12237c01c890f009a2c5441e80e7144a28b450b891906323f820b8c83b19c228945158a230cf219ec50b8be918be0c5c6e38e9306ad04de41a856f0bbe2b5c1d685cc823721e46a88714814715ec1b5857b01462e62030c6e70f3e1ce47538060814704dc17881370016028c3cf801702360eec5b08b3f05fa20f40abccf1144a221462e8ce512da1e9a09bc00b0146009409c81250f8628545b740a381460bf438340a396de20f45118c5f05b22e3400584bd004a17043f181fd111e0f8c36e867107ce028c08d83db24f6153c232813709aa1452096c01716c10496373879f1b6e1de466686310512429a08ec36906ce059c12882068017002c2bd40df8ade177c2e4402da1720442015c31f106a0434616849706c61dac6ed400b86d62e145cc802b005a20ec0058a2305fa317c6338b3f002e16b43a6883b144628bc62f88db01be4a2c08e40df8daa20ec5118c5f11061f4451788db144a31b466c8b61150a217446086f70aba270c36d8987063a1d642239281186200a43c9400b805a00ac092883b0016288c33c90948017002c00b8b61005600b4092855d170a16b40128495107633845128a2b144619ec66c8be918be220c1f786e306760e2c36a8a5124f2261c44b8d8f0169002e00b802d0056009424a883b1446317c09687d10dee1b8c3698927071620ec5118c5f025a28ac5f48a2518da2d84092855d170a2a142d6802902e22cac0058157155618fc2238d6d01be1cea0abc83b145e236c5128cd9170a2a140ab8527022e28c40bdc1db015d05c65b081250aba09440abcb850daa2d84542815702e22ed2056c417015a104a016c02d173103fe40e86ed01fd00b6016857a820b13f427f8e02816b07c411a402d802e2a145b08b8516de4f4c1b5883d144a288c62f80b514fe1b540c18e93005902d65c28b6f107a288c6838be318be28946728c6d150a45dc69b87d10daa0e7436986090dc6261c704890f016a0c641a7402b820a2e6400b817b028e2d841b581471076288c62f8a2b17d228940fe8fa1170a00ac17b888301a23a4c1208d4907e20d5a0bdc017070a07f47d0857b171a2d845c2836b19c220ec5128a2319b227f40688c5f071a378c3af875d1d2613ba015cce519b22e345c28b2b0f0e1b5c10b80d106821c042d880e9005505c6223807682d3131c7ec4025804a15ea09fcd6904a2059a09eccd918da261c4638c1c804b00945cc4095906a15bc06784e51b29021e03b8dee805315742279112804b025400b8029167e00943cf86e7107228945118ce518be31743e18777289a42741058d98804b0dac42e8017012a1d340148b3f05fa2d445b088391446317c6338a2f11b640ac5c280870b5a32dc01281af023b0ef4209408796a22d8441c8a2f11b628946368cd9023900a600b8095027a0f9c1f883ef063e0dac787883d144a28ac5118cd91336317c683813f00521e7c3738139201e2dbc56b81d91bb609543f4840080530c7c5a88b61170a1134014808719c230e429292be810f16b434f89ad010e213c670408796c22e14226831f0aba1abc2a292bf08ea055c08685e1010d055e5b09461162900a65b0885d16de4f4c23d8c85201e2aac30489d50c9613b493d802900f904fe1f3831f1e1e33345b0885d0f8621fc5df813f0f3e1b9c21c90a70eee0eec93d944d04f63c641a584d7213a039c12d80151cba2c5209fc7c316a21d345c2844d0a3a022450486d5250243bc6988781056a2dbc3c986af0bbe08fc03f413d802e02541b5813d107a1e7c37381391446317c44182f30f860e5a09ec36b16c220e45118c5f11062d445c28a2b1336147451788db1446317c5128c6d19b21d3442e813d0b5a04b43e88024827b2d4408ecb85089a1d3442e811c82731b9c3cf81bf0b82046c11784dd24f504b605581258bbe17042b780cf0bea13740b6927b1a750096226883d145e236c5118c5f144a33640448a09250200943c986af118104765b7920b190a1b545c28b51150a34c450f81dd055a222204ac0950209046e2e08878823333c4837410585fa2e642e3857a812b02542bd40cf8bbe17042b7849a818f110403b4095818e) (ReplayFast.packedGroup 6 0x335430087290ce23e7c8e2822d06ae01fc15182410455001e014804510721b540168a25145633644cd8c910202329c4cf8c6d19b2001c068917710b602941b8803702460944584404580162a345aa8c230daa20e46988a251456085c108821919b231b409e899b103200dc3d9806511be26a44238519031e4854024402d805a1b5441c8ca9144a28ac66c8c6d1336324408091770ab600dc5a4402d80164e5c5aa8c230daa04f451285ae805300a4016804506d603cc36a8a911076289466c8ca7000a0344605917b133e2d1426987b3130e0c642d8817f232a1c02079c36b107628945158a23199233646538be918be32448bd80b58daa32cc6a48858808b002c5cf86d506d620ec5128a2b144633640688be918be01144c3855d00df177c01c40458daa35242fb8045021a20d4055809c805b0dac016800b08be002c36a8b73272e2e7c014883f144a28ac5118cd901a2261c5f48c5f1a0e492c05d804580de0904022898a80df002c36a8a8d165e53dc037402981e6002c087802906d600b641d8a2519b23244082402980162c641b8883f1446317c5158be90daa20d42ee85ad092a3524014874d005a002c1b8883f14562fa451280d119ca31b466c86d501ce2a345d381070b1e0c6422380770eb2281c49d8991112e244430080b523fe383c15b87928053002c41f8a2b17d228941418b9108ea00a406f40f3801603cc087cb9f15222c6c1b8810481e703cc6548839144a28ac5118cd9194e2fa462f8d07192245ec08281b50ab6342c05d88ae820b20e451280d10daa040641c8a25194e45ec66c8ca91816134c3d98bb5063216c428f8dd681e7002c5468b19272e2dcc1b886d5107e2e9c5128a2b144631b45f48c5f1a0e52ec9259151088e01dc74986e2819f177c2b78c9c8197047c26940b9817220e2016c5590aba037c04e8487005902e60048a24813b177c2b785cc812b002c5c48a8d165e53dc41f804d23fe488451287850f0e0c5c66c8c6d19ca22f4380885f0b12063c707408b80162d941e8838280b7126c272807e8083002c5c48123176100e62b78fca806318e42fa402f84fa17d40b98014802f157478a400b801613dc00b802f032e157401888ab097a3a041bf876d02860eec3e1814704060c5436e80390d1e3bbc797804102ce070c299836901ce1b3431c8c72805f016c017800a80b7002c419876d025a002c27b855d115600c425e8d65062a3a041dd836b107a48545128a2318da33944b689871a0e0324619833d067e014c0f680e100b60f9c1f48eef114219c436e8b6d0fca433202dc96d072a05641c98ce5107a28bc46d84130822076c1688927129e1c7c7e3805e805331b40648c33005100f63718c9305c2261a018c00b09ee005c01881970266032c1bf876d02861f0c0a38203079600e4005876d028e00bc1bf936509ee005c0cb855d11561a3c797804102ce14cc2c381011a8d00e618a855d040a098470f896f13fe26bc02980c9025d00c61b5883f00161db40658d65062a3e8401784f7002e28944c3855d16c100a666c80291bc631b436b80d10f66261c18c85b10b1e0ccc9cd40299b62046200dccbb14e9002e00b800b116e00a404f819700621e6401e81330daa006c0a18315077a00e402d855d1f0a206c1038969027d016e41a85c10172033c2ef856f10f6177485085f5281e174a01cc143062a0fb436a8799116e071c130855b14923e047c289bd040e025401c40318052027c101800b04c6051c00b8197040a22dc00d8143081200c402d86710cea071c5ff81f70116452c099408b8aba1b744a5844d17e61bf418e863f013a278a02dc55d04061b741f68147040a016c91e888b0c7e0c6c18e8a4713fa022a018c2030dba10241318147062a0ef401880cf0bbe15bc2628c9d0eba059c68789fe80630c5436e83ed038e09842ad896f13fe48f4710875d0ce205542628484805300c4014800b007a2e2c285801716ce2a443cc874d116e217441f8a2518da339400d8b45021e0ef47fd8a8f21821054598825116ea03cc082888881e71b546728cd90dfe1bf442d849310de0c6431c8fb0817317042b785df026221ea037c473078900a600580311efa02e401e874d107228945118ce512da317c01c80ab1d26457c37b895100520fb402fc315077a0a9c6cc40298aba31b445b8b3b00de45dc014805e817300f43a6801706d62d74779883b144a288c5178ce512da317c46d8f7d166a0fb418a83bd1b323e047a08e21055a02e201ec799116e00f205cc393067e084405c860f035100c600b803116ce002c45b80f30f521a242ae8f7d1726142c087914881e7005c0188b6717262e2c00d8b450dae2a44285810f107e289466c8ce5130e03446d88de31ff61ecc2694061863216c44638700809b085c2ae86d7107e48845128317063233646368de30e0203242d84031801622dc02687a90d123df400b80f3026a157441c8a251456288c5178c6d19ca25b45f48c5f11b630cca4a811b07da3174030836b062a3e0471092710c0a00c208dc835167a3c5c7ec8a171b8e0dac1f38313045a05c41b1810d001d03ce0058f7d002e03ca026c01b009a005c08d80f28273154c30d411b8aba3e8441c8bb5144a3364648811b062a2cf208dc8391446317c5128c6d19b23f6408d947e826b33c4a4a867516da3f6c59b411b8156)) (q (ReplayFast.packedGroup 6 0x2cc05ac18d031e0d12059c2870c99022e07685aa8007000c045857a814b0f2c0308e1e8117000c5b08003170a000c04584f706d620ec5128ca71532001a045c36b107628945158a23199233645f48c5f1922001c653917b016a2e62003c00b172d000e00181330daa065c00381f7018602cc052808b1d5a15642ad855d038e177c64e806a814b002c0fd84f70fe6157431e814717e5022e00586d503f6081404f808b0ac2157c05c80bb04221cec05f8219014a19142c240bf87b2191c8f340bb9fbe307205cc00b040a07ec04f808b0aba156c0e385df0ab2039c0b383432031022e36a813d01f2022c70f91332146265c4f8864513c61e3c0708bd9183a084402d40b38daa065c05c80b3013e1fcc03040b990320cac1968c788167002c36a8197103204f44f88bd9132e07ec10280b31b5e163c3c7878d1cfa2162059c00b06320c5c40c86d5032e07ec10280e906660cc475e91f90c8a28ec8bd805a800f002c00181330daa065c0fd800709ee1fcc458863d028e018402e814307922bac43380e71476059c797826080c3002c18a865e800f000c0cb8133000e018405985590ab615740e385dd0bbe406403540b3801607ec0cb86d51c3e257c51a89e30166428c1e886fb10c502ce00586d503f60cdc38085891ad501860058329065a0cac18c831710321b540cb81fb18f201842d8878f20e2216a030c00b10320cb44b581fa800f000c0cb809f0266001c03040a58ac21ecc2d884d30b2631d46054061801607ec030800b03f61b540598095040a0f4405285610abe161439d80d1042227c4523833d1a92258c42c40b38c8a12a2052c6d5130e387c49189f1148e278c51a88431a92302c426409587b2191c0749252800f002c09981fb000e01863c7802787ae08646614007801604cc36a81fb1032001c523809f13e2352418c831700c2081404a8447089e16c401388590c8e04aa04ac00b02661b5418b81fb040a00e42548d6b0362211a01cc6390c7a177c01c803681170f6432380e918e5018600581c70ab6027c36a81fb040a342c00389bd13e2291c05d85c50da601841308e1f1476278c8bd899f1816134a030c55b0daa081418b83190fca10142dc81ad088e224410b8e9b176d012e6e68dc71fb20b7c3f2400799b231b465380d1130e45ec4cf80608007001c5ae8ef30096000c5b387f306d6022a001c36b001629c45b28b4700922d6441c8a25000a2cd42c18b5f14562fa45118c5f1a92329c8bd8a2f11b6266c6598ce5006222bc41a80690ab22b5c85b86ed0162016c291800280d320e4515899b144a2ed48bb831900b500c60be8cb507b23c4c2ef856f19560074018405b80d2134c4d6871f0a8a110c23c8498809320e45158be91446317c2e28d49144a329c8bd899b08fe00b42b285671222206402d88af0da6212c24e804d11be0dc4024405b8cfe40ac0db8d608097001c5ae8ef306d6012c5b387f30115012e0058b65092a29c441c8a25194e00142c18cb322f62cd45af805b0ab22064026806516b2177441a8ad7216e1bb40588111009615a404e40658aca159c025405b80162d9441c8a71144a160c5af8005166a00b45ac85dd106a016c2b780df013a42dc893405b80162d9441c8a2b17d2288c62f85c514e22894653917b196632d4065404d87b241f4655404b80d2134c4c7871f08a2012a016c83914562fa45118c5f0b8a35245128ca722f6341c6728bb522ee02ec18c87e5115e16e40d68891042e0dbc07140078016001c27b87f31f4200b45c4812304b2002c18a805d167500b6003802d09ee1fcc458860700163e8427b855d16aa308c5c89461027a2c644de89f1144a3cbc7608129107e2dcc113867706de188c6d6402d800e00b430384f6805b002c2aa800709ee157445887f3172200a4016868f0bba2ffc3678639033a35c42fc804d1632143c597804f0aa100b6005800700521fcc5c885551f4213dc2ae88b116e620fc04a8a231ade24f44c18347168500a6005845e800f002c0038a7d17122e2c014802d00b62c4405c80ce80b7002c5c48b4d107228940028b3b14562fa46728c6d195229f4073860b0bbe15bc032805b1ae2011431c8fa100df17d4036c16d1e26007202dc00b01ce0dc45c48a7d1032353c5ee83d709a61ecc0f281e71b8e2e0c2508e490c72016a032c645089202fa022c371107228946728c6d195201b46b89461176a110418b831900ee1c7c2c283d7097e28da016c00b17122d3441c8a231a0e317c5158be9144a33946538c6d199229f45b5855b08fe342c05d806d1d4a0114016836b08e22162016c6010059011641c8a2518da156c0368a231a0e465c23f8a2b17d233946538ca906e2518407e84410e3e000426984710c0100a60038b8b00522dac0058b8914fa011405c806e808b002c5c48839144a329c6368ca914fa2c441b880e724ea00dc31c85751c9223542c982a30e9a02ca01bc56f0bbe17742aa86c9225217d2014c00b092a2e2453e855b107232a45128c6d194e339401486df0dc20dac0b0847100d2009c4c784530b1d00a62ad88391446341c62f80bb1a1629f40148e93005b156c5da8319062e20e4512839d11223822014c00b0ab62e245da8319062e20e45118d0718be02ec5128005167628ac5f48c6d1952342c1b880e71ae251840b092750c72003420d841d21aa) (ReplayFast.packedGroup 6 0xf4402d8143000615b42ea883501b2081c4f2814700ce2b5c258937481b3081405c813300b6050c01b858102fe059c06c8147040610240138cc30b06058c604812f0422291c264816881b317542b68151106a1f5c032803b091600544fa8535181900de41a85d50ada15c42ef80df193a126c01b90a080b70c5400283ed12f6291c4429261110615e41f5852905ae085c10c837c808f071c0fb847f0ac619d410b86d5017208140b380471cc620ac70685d901b21f3c4f18995062e038c84b8dc100b504f62778de6826b279c6e086ff0dfa161410884430ad601dc491400b80160be2098c00b05a50176005805c81ef002c07b412f80160622047c00b011d04b600584fa8257002c0d1412580160892091c00b0701048600582268237002c1d3411980162aea087c00b272d041e00584ba820b002c9d64101801623f207ec00b05d903ee00590b481f3002ca5d40f380164fea074c00b15190386005823681a3002c5c840b9801607ea05ac00b163102ce0058b64815b002c5cf406f80162d52034c00b16e5018e00583e080af002c1f2404180162cba018c00b168500b63c78360802300445c2800b00222e2401887f3005900c600580111712000c5c5803100ae37247d08b830246010451e8a351402317c3ae81251bce13142678571043d015e02b8c8280bf133c2b8849a80af002c3a6801100622dac5c48b8b14fa000c2c080331075012607685e48067329c6b58bb109fe00144c28ce5144628bc6648c5f1a0e236c44a91531a6e3a4c37b86d31342269c4e189270f22018c05782b50c92076c31084248063002c0088b8907a22e2c53e85ad006237247d08b830246010451e8a351482280462f88db0eba3a4c6f383eb0a421b8c42784cb0c1a01dc70f40319906002c0088b89000a2cec6538d6b176213fc3c0863919ca1d3400185d50ada0f4453e803109420ad41a2815100ce035c3eb85e50b5643e43bb4023930e264c07d80768023000c00884f7004620ec5128cd9194e33946488049196a00cc8bd8057176225043c6858500d2017c5358b6e80d30f4410b8c5304e60cf42f4807708862d42024c00b00462e5a019c005167d008e00887f3004600b60918dc2804700444588003039a002c3f986d509ee2dcc2b1801d818620fa008c01104820074011883b144a336464880331731008e005801d0022000c41d8a2519b2329c6488049000a0ae46b58b450c72008c267806d004a17d43eb85e706ee0052011c83b144a329c5d8878d000a2d141e886d519b200b46728241196a015c2c2894100be2dd401185d504e608442b5898706660aac0a8850500cb1f5c1bb405f907628ac5f48a250daa158c8bb898700ee120465886010469012612080339076288c62f8a2b17d217145128cb30daa3364653802d145e236c019928b07e21dc413a80ac80671b546a485c506b202241ea895d052632aa016c78f10c60acc37f401d80161b545cf80110482000c41d8a2b14462fa462f85c5003a2e5c005874d1076288c62f8a2b17d228946728cd9151a00cc0168b73004601242b885df00de004a024c00b0e9a1b546a485c512da339454680ab0dc602242b58957130e017c18c81ad113a019c5aa402d8daa20ec5118c5f14562fa46a485c51a6e00b2019c00b0daa2a3418b821114aa105419e8c1b0e02062c1ff402d907628ac5f48a250daa0e740d6401d80162e7c41d8a2318be28ac5f48a25151a42d45c8828319c2220c23a867103761fd44d0801d16e623847e4401d9a921b8c19d89fd201e08cc1ce4011803a000c2c0883b144a288c66c8ca719ca341c648917b00222cc436a821724920f446b58273067a02d42ea85e910321e0c5ba8b57186a01a2008c01d10762894653917b19b232445118c5f14562fa467280330006160400885c519662cac10b8d6b013a02e2008c83b144a329c8bd8cd9192228bc46d8a2318be28ac5f48005000600440168b1d00620f441f58358805b175424f401199661b546a485c5194e45ec2c08011042e127c2f6828506b200b42918b0c805b1b54024806500590046653917b164634dc6b588af0da60df4008409d9076288c62f811f09a60f543e040678016175418f883502a208c43eb80150ae60fe414a83b1096233b425d8195013a139c0a24033803a000c2c081231f4220ec74a8a2514ca160c594401d80161b545cf94f7165e000c2c0883b0b6e28945158a23145e3364672894917d2317c46d80b3172e002c3a68b2f29ee314c27e86d51a9217143c0858100ce2d0c0198d3701562dcc01185710bbe00742fa40338d3e282c3c983cd05fe02bc01980b70242094a033c00b151a019c7f188888167002c66c8c5309fa1b545cf8d490b8a2a3485a82831722338444190fd1ef206ec1ce80b3109d032e18a8c808187002c511893d02a5019e1e3915c80bf002c5a193fb00bd004e0058a8d16864fec18a83bd19e231747a08c67002609b41f5841305ae14a44ac830100c6019c9389081054902fe3bc814910160b9418540bb834a1acc2fa40b9816a1e0a05bc06304260bfc745834508320c640ed890301d502ce005883b1446317c0558a2f11b628944c28ce519b22a3405980b9079e46cc707833d0e0202dc0c0818710320c5c17384130c26107c1f78679119102e600580ab151a222426987cb0b6610ea059c00b151a))) (q (q (ReplayFast.packedGroup 6 0x1b45128cc918da329c00d88951ad60f9c31c8765012600ba038c5550119019e3cb806d0dce177c2b785f505de170c2ba84e5041e0a3c1938a6d0fad00d601a80ad00f2027a01ac013006a065c026814280b71484427404d81720014523897b07920c54102809510ee0fb462e83eb0826319c3e8844a806b00d40098037016600c4079883d077a055a01bc08107a24f345348b37166a058441e812d1a1628dc5128a23145e33243238859056a0ac46728c5f11b60f4c5ea80a71d26112a01ac013009a00dc01a808107a229a45998b351e2e2cf4096883d146e1b743228cc90f16060c23e8858806b004c0268037004e1e5c040812d0c7200d2026c56f0bbe02cc0188315077a485464e80b4806f004c41d8a25194e016c01c8d6a806b20d42b785df02ee126c85084e50ba6044c70081108027009c03980130172027c0fb83d1006a00dc06c81c70406051c20486dd10c6099c51d403581720f44013807303ee08142b884cf0286018c18a83ed000a1d6c4bd8997148e035c93083eb18ba169416b88c1081217b423f80a50135004e01380730b02004c0568a9116ae0f44655883b144a28ac5118a2f194e00145f48d0711b62ec45a284ff006e03645ba8b93054204a43c58783009a1dc440c80710391004e0138073002600dc41d8a2b17d2036401a806f00d203ec68280d0806b03640398067006e20ec51689190ae2133c2c086f3014250fc0518a2318be28ac5f48a25006a3b3a019c0331449028e41d8a2d123250fc51788db1446317c5158be9144a33945a48b6d16462c347c683d11d260fac6e692f521fa2272050c83b14562fa45128ce50b021bcc66986eb193e0284110830d045a0d5410083bb094a028c5158be9144a371c01940a39b8e2db2033c571099e009441e8a2318be036403387b902da0c942fa85e7002a0c7c4e340678e6615c4267802503fe0fdc33786710bce05d4440801506221f0c05e4013804e01cc2c086f3014620ec51788db1446317c515899b144a339400980670e9a02fa009c06f00d200c40798013024232dc69b826d22a63664124884a817f28946728c4b000a00cc59b40bb80b20fdc66940a58e6615c426786e70f2e09ac1fb866f08d2151c077816b01761692051c571004e133c2ef80cc81371e5c373820700e607dc2b884cf02ce42cc21f85a90e3242a451c80a30be901e60408b4480cf2894515800517d22ccc59b8f171a0a2cf202dc0b3000a2cd201ace931a6e00cc36e87c500f23732016c56d0bb610f455f919e804f004401387f3005a01740a1402d802202e400289f10266009c45887f3079603f4016820707a2080c03084f7000600d40fb8129008e071c2b1847f014a44cc314881b1bb2180451a87cd088625cc10c821100a60372023c8b1039900d63f980fd116213dc05c873f0aaa17a475d86191306071c36385630c72029430f402d8fe6018427b80b9042e3acc6ec83c90ac6050c06281c6804f00442bd8011013e081405c813307a2016c06f8067038e1b540a180030b02036433a8563008e01940138207042e27942f192290f1a026c321802d0b0a00d44828a49149e258c715892311b6383c925831901d6148c37b40278022071c0018205017204cc1e8805b0286037c06c85630cea1b54120813d004d01960a1809f017218e496d886502361e741478a3b146a1f0c3e787d10ef6248c62f8981098a0c6430b8884804f090400881c70006081405c813307a2016c0a180df01b2158c33a831f0daa009c0b380bf00ca07dc23f8e5f1cc63834628852b025d02fe5d8846b14760f9c4f381231f721bf2032c55501b20c7c3c0806501320fec0f181230b56116423184e71cda05e40b780d480cb1cfc2aa87810fae1004406830903ad009e0018011040a02e409983d100b6050c06f80d90daa01540fb80490f023c4c5d8802702fa04d451d404986f60c7c001804907f604240ef8d81029a04640e580910fee1b22024c7d700ca100400a80490eee02fc87c87b680931bb402440bf8a9212ba02ac5550e7e013c069814f1eb213d2023c01100ce071c0018205017204cc04f83d100b6050c06f80d90ac619d436a80e3040e085c4f292290f1a026c31c80550bda17a4023409b90ca18ac51d81411469015600881330172000c102809f07a2016c0a186d500ce037c071820713ca1e0406c809b008e15548ef91830da206440e281990ae61f5c2f280548137000c06c809b01ca045407f87d7080202fc0bc92aa813715548ef86d103be1f5c2fe880f013614dc644830a81c7071c06c8563013e19d405c83d1048203dc071813d8bda17a4685816703ee14ac23f8e6318a23834097c7d102bd03de31c92db0cc2046c184879d051e1f0c407877b0ef2153437684e681c709040e380d90ac619d418f80b907a2038c0b380f703ee11fc72f8e630a563144706812705c6057a07bc5550e7e477c8c186d10322066c0e283b30fae0f9c404878108d5038e07180ff00ca005407b854d234e3c4a07fc31f07f604240ef814d0d96072c08c40f78fae0054200854d0da2203c363880903c2097429b80ff1e89038e2aa898b23be14ec06940d9899e15c406c40df802202e41e88133040a000c2c081470406102407b80271986160c604812f042225ec4f88a47054204f206cc02500da05dc35f40678022081405c8133013e) (ReplayFast.packedGroup 6 0x31b44a48be918be236c74980ab023e249c00780b30d5e032426983cd05fe084c20c8f5303b5003e41a831f008a014407d80d111060f9c0074035806a20ec5128a2b144628b46538ce51336317c48c8cb522be014ca1f8009164200c45a3812507a23a4c05587430c824bd437b84791059014e41d8a25194e35ac31c804280a317542b687970fae013420081eb174208340774035822e00d42f0856d01ea0a8c1e8883b19562894511864119ca317c2528e930139013637387d70a9101162f0856d01ea016418f88351c7e4174086804319ce115c01d86a90d5649f201cc00d0b5a004c0008027008a03a4037883b144a288c5168ce518be24648af8e930156047c371890d02fe02d401c810301661574357946109a611041e680772429011601386f302fe011441e8a251456288c5168a2f194e33944cd8c5f1232236c8af943f00122c2c5a381250a460f445d88e930c821b4c04e898913520f4c15a85450097086c1a24045804e00e62ea8835008619843328547075a4dd2006c5dd004e1cc42aa8013000200e4006846f00a213042448487002a20d40e08352801b01141208073092a1bcc02580b3016a03446be855d01ce1b745128a2b1446389c70f8c6d17d2317c31d83170632163c749915f015600341ab841d0e59012e02282410bba012c31e855d1c4e2c4c1e88a990f8a28ec51a82af12c638ac62f83e707de0fc441a804d04aa014a025c5550e6201cc2ee804b1079014e8af8de70dc619c419d85c908ea1c14396404d8bba1cc42aa801500760304244858d0106116c3f7826f0a8101162ee87310aaa1b9c3cb80450fae4c343bb880d002a14d413284c0809729c45128a23145e329c62f88db196a35ac5d88e93023e18e43208781119e134c5af80af261a075401d86c88073009c2ee801300720c7c41a810d092e00541fc825506c6406411682f50ce210e40824039804e000409c811700e600d63da803194e22c841e88f99195628945118a2f0c82339462f88db1d2602ac05b809c802700040138035002602e404f8143000a291c02683ed032e4aa403981c70baa006a009c039006a069c0008013006203a40798315107628945118ce512da324c62f8d990196040465b915f03d2056c46440318102004a00dc0990d2205440898388802700d400080310036004c025803d8ada17540a840358002009c01a80b9040a027c0a18315000a0f244bd8a4700c601341f68f41015631740cb92a90eb615e49a08411055a10240e380d70416061c17d852909a61e5c0f582cd0c8209e48254035800200d401e80ac806b0e8401a40458e62337a01ac001006a011401c805300af01a40378ce922a9014e040804b966e295c599404580720004022803d81d200c4079831510762894511896d18be0404029915f196e3d04307815b007901160008037004e010e2b68043019900de0408012806b00d40138073000200e401b806901e624a201cc079015900d60138073000200d40568b450c662d9a01ac0270bba000400d8035062a01cc398855501e602cc1de855d198a09b420982fb03aa1b24338838f01a21e5c3eb840e806b0004040801b804e01cc01880138f6a2cd2000c027002600d41c280010172027c0cb801b038e0c7c0178203028e102436e8bb1147628f451a82611402317c18b8da91a6e454c44184c704f20f9c15183b1077205b402b402f863e1b9c3cb806d037e0d44134801523261d942ba80930049006e00080b907a2027c01a80270b5a177c2b780670406051c20486dd1762006c51e897b148e28041f5888311021d741f7805a8037329c4fe88610eba18e432a4001806a004c013800116ce02b454883d100362dd45fe824d107a363451b8a251456288c51786390c8e2fa468388db005e2e4c36e83a3119e285c4ec80770902344c91f81b913261a0a017c7810de61d3437381bf045e0d4425084dd09ca00541518c310bd601f41f388b300fd006e641856f0bbe02b41e88a91194e33946b586390bea01b45c986dd193a00e458d8b5701ce353c02240018026009c000802f003603a4059806901a220f436e8a2b144637bc5f48c5f062e0c6469b804a80371bcc046883b07a228945158a23145e31b46538ce517d2317c46d801b133e2ec46b58e9307d613fc39b8b6d094202542fd83d3022e112a046ca7116b22d7c41e807587a228945158a23194e33945f48c5f176235ac7f68d3709fe1e0c0c6833f062e0c64025402f8b5a000401a808d01f6034436e802f00de20f46708183144611f462f8e9300ea3f62017c02f004d02360008035070a004c01386f3011a20f42b785df144a28ac5118a2d1992329c67289fd17d2317c48c8c9d133e50fc6c68bb11d26225431c86450936131404a86dd0f8a3fb46f388cf0ec61f8426140959626128415a8bd4811b16b46c98ed107a200bc5a3883b19c228ac5118a2f17d2317c46d8bd91d260fac427402f8bba04da000c0270f2e00d40df86e706a200540d3806700da004c01780b300d2043c41e8d0b144a28ac5118c6d13362fa462f8d071d261a7c4d6809500de04848cb8ea5224a151424c84410002023405a4095804e1e5c0df86e700da1cc404690cf01f100be379874d0f2e02543738351005e20ea04aca7116b200cc41e402f8f2e06fc00a85eb005d02362b980150bd6077c08481d2805f)) (q (ReplayFast.packedGroup 6 0x2f546cb4003907600041e8800d16c22a1400186f3144a28ac5118a2f1992329c672800517d2317c46d8843133e2a646b58bb1167e3a4c1f583e7019e191418f8b15001e2f5425f8881056a1b4c06d84a0801b00040038581001a0dac00886f300022a145b7883b00661f14670867500e900361b580110002038441a856d0baa0034009801703ea20ec5d08a2500f6329c65e8018801b15b42ea883506d6004400080e1001a07d441d8ba1144a288c03d8ca718be32f400a801991ae460a00bc83500420b540d08e4515e60efa009c0110002004c00b80068027417471f853b0bb604343428f4b1a06007c009401780220e8401040158002417471f86710a7614b418f80a88027000409d8fbe801f1f0c0fe8bbf08721b9c0498d01001e0a3c2ba400f804a05dc00a400d8bd20062005c83315b60172004c5ff00f90006000800909ee1fcc02e88b100520dac101814702860da436e81671e5e071c2b1870e80130004005806b0026002c0e3809f017200041b383d1040e005c00681f708fe003c0cb855b1a16002410181470dba2ec451d8a35137e38ac1308c5f24361cb418b83351fb100260cb81f70e6600244de84b7005e2012004c20501720014004802f0285003e00d800f099e15c405d401b8e661e5c373866f07ee1c540bc80ed04464c6a00bc00b00020d9c1038013038e027c10280b9000604cc2c0801703ee006c10182c10b0627c200dc00b0026071c0008367040e000c00b81f708fe04cc36a85ed01720f4404f801b0286038c06c85630cea019472f80490f022ec40f9846b147627c41f783f122fe0d5c488401b8daa17b41f68315000a13c472d89f10ce219fc33e857100be06b487c84e503ca022a00bc5ed00e21cfc0a7866500a9004e000800b0172027c1b383d1023a081c1b4800f0056059a005c36b0003005c05c83d100021fcc0a3820300c213dc36e800b038e158c8d5400b800220c427b801700260c0c00e800a802700043f9801704061b7405c83d1028e018427b80270c5a2acc0cb80d70ada004c2ed85a708c21a1200bc01700021fcc011801b1079008e00087f309ee009c011808f006d008e0008017004e01cc01187f309ee01741e8883d144a28ac5118a2f000a2fa468388db167a2ccc59b8b070dba0a8468285630379008e0138073002e000445887f309ee0174123806307a2008c41e8a37144a28ac5118ca719ca00145f48d07196a312c59e8b33166e2c74467847f186a3bfc7dd86770da5008e02c80bb010a4b6a00bc00100461fcc06884f70dba007400b4023800222c406284f7006e00760238000803713dc03480d10ac61b7406140138e62004a00bc0b30aba0072009c4670059002e05c814302ce3bf40cb40018002009c009800b0172027c1e8800f0dce1e5c00b81c70cea158c00d81970c7a1a5454c87c3146a1ddc4c09338803702e404f81c70ac619d43cb86e707a20e1403981f708fe006c011816722aa342c09389bd137e0fbc672898514924bd480786170f8642b2011c3fb01320c7c37380b907a217b40ef8109029a03c408c81cb01220e1c3e1807d023617fc31c857f09cd006e0e3807303ee11fc2b186750dce1e5c1a88385009a1f5c00a92db08021ddc28b8179098a138429b80b103a2455409387d1137a261430b40178dce1e5c1a880b9007619ac0cb8a99147639f400b80230036178493a80e702cd008e41a83510fae0054200877703b242842708d20802f1b9c3cb873104d6166c56b845b1bb607642738e6c801f081405c8203028e102436e8bb1147a28d45008c5f1b521d843ae80ab1bce3f6416d84cb0c061b8c03b89fa8017000401386f30016003c01880231b1a18f400b8b668063015c05640238de600c45488b7516ae0f442b1847f107232ac51b8a251456288c51786410c86329c6728be91a0e236c61a8d750cee00d437186f701121b4c2938a11119e11c4011403587a20a843008471094100c62c086f3002f0f4441e8d8d146e28945158a23145a28bc66480170c82190c672899b18be246446d906322be3a4c08f815d131226a426980330a8a0ad4057804b1691005e1e88a25144628bc6538ce518be236c65a8d6b176212940558e93023e1904493817b09a5003e0058001004e01cc00780ad0c0e2d9a007c073002e003c0748069016619d44948d0b026233841f783f109021c7404386e2801f181c03986f316b229c441e8a150f8a00ca006c7310aaa17dc038898b009e0dec29e872704ee01f40f081ee80170004013800d0d22002c05683d1195618e431e8b670ada0332005c00f001600340d38013000200c4074806f01661574357883d144a288c6368ce518be03248af8e93023e1b8c26983cd006a02d42f0801a806b51840638d68806300d441d8a25194e2a64018803f007100d604b8099004e1ccc41e8a25194e0c7c41a811307f62ec41ae83630f0208e412b8a5d1a061c6a007c03d0019002e013800d012e004c0008035001611bc00740358bba00d201cc097001f20d408983fb11e5002e2ee80730e621554348809703be042c8ee86c90b96002c095800f07ea129c51c826b0e2e1bac14d4035863e20d40a8811307f6321c6ed400f8e4e4b140a5400d8002009c00680ad07a232ac31c863d00862d9a006c039001a004c0008027006a34f4074806f008228945158a23145e) (q (ReplayFast.packedGroup 2 0x4003800306d60044004800101022cfa004c31f00ba0ff441984f719da002c0bc87d917f21d943ef8107032a139c004400380060016000857a800700045cc8001000e0dac006800300022a145b093d316de0f44685883d02c2363451b8a25144628bc664864719ca317c46d88591a6e3a4c1e982b50da6) (ReplayFast.packedGroup 0 0x14000800700060f44004836b09ee00046f88b608013))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305373 : (runProg 6 (evenMask 217) (s2305373,get4 s2305373 0) p2305373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h26 h32 h44 h48 h51 h52 h56 h58 h59 h61 h64 h90 h91 h112 h115 h122 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305373 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2901,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z3806,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1576,Z2277⟩,⟨⟨(R u7 Z286 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1025 u5 5),Z3929,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u51 Z1760 51),(R Z2404 u48 48)⟩,⟨⟨(R Z495 u27 27),Z3412,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R Z1186 u56 56),Z4013,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1935 70),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u6 Z638 6),Z3620,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1421,Z4139,Z1421,Z1421⟩,Z2117,Z2753⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2938 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3854,Z878,Z878⟩,(R u1 Z1649 1),Z2309⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3260 u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),Z3945,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1825 u44 44) u52 52),Z2425⟩,⟨⟨Z538,Z3446,Z538,Z538⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4037,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1973 7),(R u51 Z2613 51)⟩,⟨⟨(R u70 Z677 70),Z3663,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,(R Z2164 u122 122),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z3879,Z951,Z951⟩,Z1695,Z2337⟩,⟨⟨(R u1 Z386 1),Z3319,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),(R Z3971 u56 56),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1850,(R u112 Z2477 112)⟩,⟨⟨Z567,Z3505,Z567,Z567⟩,⟨(R (R u26 Z1293 26) u58 58),Z4087,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,Z2005,Z2693⟩,⟨⟨(R u71 Z717 71),Z3721,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1484 32),Z2203,Z2805⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z987,Z3903,Z987,Z987⟩,Z1727,(R u112 Z2366 112)⟩,⟨⟨(R u26 Z431 26),Z3352,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u7 Z1129 7),Z3993,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1890,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z604 u5 5),Z3564,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u91 Z1373 91),(R Z4119 u56 56),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u57 Z2074 57),(R Z2725 u61 61)⟩,⟨⟨(R u112 Z778 112),Z3763,(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R Z1529 u90 90) u96 96),(R u112 Z2256 112),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2906,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z840,Z3816,Z840,Z840⟩,(R u32 Z1590 32),Z2283⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z3933,Z1034,Z1034⟩,Z1777,(R u112 Z2411 112)⟩,⟨⟨(R u91 Z506 91),Z3422,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1202,Z4020,Z1202,Z1202⟩,(R u70 Z1944 70),Z2570⟩,⟨⟨(R u6 Z648 6),Z3632,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1434,Z4151,Z1434,Z1434⟩,Z2135,Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z896 u90 90),Z3861,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1661,Z2317⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3292,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1065 6),Z3955,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1831,(R u112 Z2463 112)⟩,⟨⟨(R Z553 u44 44),Z3470,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u26 Z1270 26),Z4043,(R u26 Z1270 26),(R u26 Z1270 26)⟩,(R u7 Z1978 7),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u7 Z688 7),Z3689,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1465,(R Z2168 u122 122),Z2790⟩⟩,⟨⟨⟨Z162,Z3095,Z162,Z162⟩,⟨Z963,Z3883,Z963,Z963⟩,Z1704,(R Z2351 u48 48)⟩,⟨⟨(R u65 Z403 65),Z3323,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1102 70),Z3975,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1866,(R u112 Z2483 112)⟩,⟨⟨Z574,Z3512,Z574,Z574⟩,⟨(R u91 Z1351 91),Z4103,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u112 Z2039 112),(R Z2697 u115 115)⟩,⟨⟨(R u71 Z726 71),Z3737,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u26 Z1488 26),Z2217,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3198,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z3911,Z992,Z992⟩,Z1736,(R u112 Z2371 112)⟩,⟨⟨(R u26 Z440 26),Z3375,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u71 Z1144 71),Z3997,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1901 u69 69),(R u121 Z2522 121)⟩,⟨⟨Z612,Z3570,Z612,Z612⟩,⟨(R u32 (R u26 Z1387 26) 32),Z4123,(R u32 (R u26 Z1387 26) 32),(R u32 (R u26 Z1387 26) 32)⟩,(R u57 Z2081 57),Z2730⟩,⟨⟨(R u1 Z798 1),Z3780,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1536 32),(R u112 Z2260 112),(R Z2857 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2910,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z854 26),Z3824,(R u26 Z854 26),(R u26 Z854 26)⟩,(R (R u32 Z1609 32) u64 64),(R Z2297 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3245,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z3937,Z1041,Z1041⟩,(R Z1797 u115 115),(R u112 Z2415 112)⟩,⟨⟨(R u91 Z516 91),Z3432,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R Z1215 u96 96),Z4025,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u70 Z1950 70),Z2583⟩,⟨⟨(R u70 Z661 70),Z3644,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1449,Z4160,Z1449,Z1449⟩,(R Z2142 u58 58),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z3037 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 Z905 51),Z3866,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u65 Z1676 65),(R Z2325 u125 125)⟩,⟨⟨Z368,(R u112 Z3298 112),Z368,Z368⟩,⟨(R u6 Z1073 6),Z3959,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1837,(R u112 Z2467 112)⟩,⟨⟨Z558,Z3488,Z558,Z558⟩,⟨(R u26 Z1275 26),Z4047,(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R u71 Z1993 71),Z2685⟩,⟨⟨(R u7 Z697 7),Z3708,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),Z2183,Z2794⟩⟩,⟨⟨⟨Z188,(R Z3099 u122 122),Z188,Z188⟩,⟨(R Z976 u52 52),Z3895,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1715,(R u112 Z2357 112)⟩,⟨⟨(R u65 Z411 65),Z3328,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),Z3979,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1876 u5 5),(R u112 Z2487 112)⟩,⟨⟨Z578,Z3519,Z578,Z578⟩,⟨(R u91 Z1360 91),(R Z4109 u56 56),(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z2049,Z2704⟩,⟨⟨(R u71 Z732 71),Z3743,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 (R u26 Z1494 26) 32),Z2221,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3205 u122 122) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z3917,Z1000,Z1000⟩,Z1744,Z2382⟩,⟨⟨Z460,Z3382,Z460,Z460⟩,⟨(R u71 Z1152 71),Z4005,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1914 6),(R Z2537 u115 115)⟩,⟨⟨Z619,Z3595,Z619,Z619⟩,⟨(R u26 Z1391 26),Z4129,(R u26 Z1391 26),(R u26 Z1391 26)⟩,(R u121 Z2098 121),Z2739⟩,⟨⟨(R u1 Z806 1),Z3786,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1544 32),Z2264,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2928 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z863 26),Z3837,(R u26 Z863 26),(R u26 Z863 26)⟩,(R (R u32 Z1613 32) u64 64),Z2303⟩,⟨⟨(R u71 Z312 71),Z3256,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z3941,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1820 u44 44) u52 52),Z2420⟩,⟨⟨Z529,Z3437,Z529,Z529⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4030,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u7 Z1965 7),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3654,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1453 u61 61),(R Z4164 u56 56),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2154,Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z926 91),Z3875,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1684 65),Z2329⟩,⟨⟨(R u1 Z377 1),(R u112 Z3307 112),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1086 70),Z3965,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1846,(R u112 Z2471 112)⟩,⟨⟨Z562,Z3498,Z562,Z562⟩,⟨(R u26 Z1286 26),Z4081,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R u71 Z2000 71),Z2689⟩,⟨⟨(R u7 Z704 7),Z3715,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),(R (R Z2194 u44 44) u59 59),Z2801⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3103,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z3899,Z980,Z980⟩,Z1721,Z2361⟩,⟨⟨(R u26 Z424 26),Z3337,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1122 7),Z3987,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1883,(R u57 Z2496 57)⟩,⟨⟨Z596,Z3545,Z596,Z596⟩,⟨(R u91 Z1369 91),Z4113,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2064,Z2712⟩,⟨⟨(R u32 Z751 32),Z3750,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u26 Z1500 26),Z2252,Z2836⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3209 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3921,Z1004,Z1004⟩,(R u51 Z1749 51),Z2396⟩,⟨⟨(R Z473 u90 90),Z3388,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨Z1158,Z4009,Z1158,Z1158⟩,(R u6 Z1921 6),Z2551⟩,⟨⟨(R Z628 u69 69),Z3614,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1395,Z4135,Z1395,Z1395⟩,(R u121 Z2106 121),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3792,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1571 91),(R u112 Z2268 112),Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2902,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z834 65),Z3810,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u91 Z1578 91),Z2278⟩,⟨⟨(R u7 Z287 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1027 u5 5),Z3930,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u51 Z1763 51),(R Z2406 u48 48)⟩,⟨⟨(R Z500 u27 27),Z3413,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1190,Z4014,Z1190,Z1190⟩,(R u70 Z1938 70),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z641 6),Z3621,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1427 u90 90) u96 96),Z4148,(R (R Z1427 u90 90) u96 96),(R (R Z1427 u90 90) u96 96)⟩,Z2122,Z2758⟩⟩,⟨⟨⟨Z35,(R u121 Z2942 121),Z35,Z35⟩,⟨Z884,Z3858,Z884,Z884⟩,(R u1 Z1650 1),Z2311⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3261 u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z3946,Z1057,Z1057⟩,Z1826,Z2427⟩,⟨⟨(R Z550 u44 44),Z3462,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4038,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1974 7),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3668,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,Z2165,Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3083,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z3880,Z952,Z952⟩,Z1696,Z2339⟩,⟨⟨Z391,Z3320,Z391,Z391⟩,⟨(R u70 Z1097 70),(R Z3972 u56 56),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1851,(R u112 Z2478 112)⟩,⟨⟨Z569,Z3508,Z569,Z569⟩,⟨(R (R u26 Z1294 26) u58 58),Z4088,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,Z2011,(R Z2694 u115 115)⟩,⟨⟨(R u71 Z720 71),Z3722,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1485 32),Z2209,Z2806⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z988,Z3904,Z988,Z988⟩,Z1730,(R u112 Z2367 112)⟩,⟨⟨(R u26 Z433 26),Z3353,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u7 Z1130 7),Z3994,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1892,(R u57 Z2505 57)⟩,⟨⟨(R Z605 u5 5),Z3566,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R u91 Z1374 91),Z4120,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u57 Z2076 57),(R Z2726 u61 61)⟩,⟨⟨(R Z786 u96 96),Z3775,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1530 u90 90) u96 96),Z2257,(R Z2853 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2907,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3817,Z845,Z845⟩,(R u32 Z1595 32),Z2285⟩,⟨⟨(R u71 Z301 71),(R (R Z3237 u59 59) u61 61),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z3934,Z1035,Z1035⟩,Z1783,(R u112 Z2412 112)⟩,⟨⟨Z507,Z3424,Z507,Z507⟩,⟨(R Z1210 u96 96),Z4021,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1946 70),Z2573⟩,⟨⟨(R u6 Z650 6),Z3633,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1436,Z4152,Z1436,Z1436⟩,(R (R Z2138 u44 44) u58 58),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3026 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z897 u90 90),Z3862,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u65 Z1670 65),Z2320⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u112 Z3293 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z3956,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1833,(R u112 Z2464 112)⟩,⟨⟨Z554,Z3472,Z554,Z554⟩,⟨(R u26 Z1271 26),(R Z4044 u56 56),(R u26 Z1271 26),(R u26 Z1271 26)⟩,Z1979,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3690,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1466,(R Z2169 u122 122),Z2791⟩⟩,⟨⟨⟨Z163,Z3096,Z163,Z163⟩,⟨Z972,Z3884,Z972,Z972⟩,Z1705,(R Z2353 u48 48)⟩,⟨⟨(R u65 Z405 65),Z3324,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z3976,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1869,(R u112 Z2484 112)⟩,⟨⟨Z575,Z3514,Z575,Z575⟩,⟨(R u91 Z1353 91),Z4104,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u112 Z2042 112),(R Z2698 u115 115)⟩,⟨⟨(R u71 Z727 71),Z3739,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,Z2218,Z2820⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3199,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z994,Z3912,Z994,Z994⟩,Z1741,Z2372⟩,⟨⟨Z443,Z3376,Z443,Z443⟩,⟨(R u71 Z1146 71),Z3998,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1903 u69 69),(R u121 Z2523 121)⟩,⟨⟨Z613,Z3589,Z613,Z613⟩,⟨(R u32 (R u26 Z1388 26) 32),Z4125,(R u32 (R u26 Z1388 26) 32),(R u32 (R u26 Z1388 26) 32)⟩,(R u57 Z2083 57),Z2733⟩,⟨⟨(R u1 Z800 1),Z3782,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1537 32),(R u112 Z2261 112),(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2911,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z856 26),Z3830,(R u26 Z856 26),(R u26 Z856 26)⟩,(R (R u32 Z1610 32) u64 64),(R Z2299 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3246,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,Z3938,Z1043,Z1043⟩,(R Z1798 u115 115),(R u112 Z2416 112)⟩,⟨⟨(R u91 Z519 91),Z3433,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1216,Z4027,Z1216,Z1216⟩,(R u70 Z1951 70),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3645,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1450 u61 61),Z4161,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2143 u44 44) u58 58),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 (R u91 Z3038 91) 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u51 Z911 51),Z3868,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u65 Z1679 65),(R Z2326 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3301,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z3960,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1839,(R u112 Z2468 112)⟩,⟨⟨Z559,Z3489,Z559,Z559⟩,⟨(R u26 Z1277 26),Z4078,(R u26 Z1277 26),(R u26 Z1277 26)⟩,(R u71 Z1994 71),Z2686⟩,⟨⟨(R u7 Z700 7),Z3710,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1477 u125 125),Z2188,Z2796⟩⟩,⟨⟨⟨Z189,(R Z3100 u122 122),Z189,Z189⟩,⟨(R Z977 u52 52),Z3896,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1716,(R u112 Z2358 112)⟩,⟨⟨(R u65 Z412 65),Z3331,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1116 7),Z3980,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1879,Z2488⟩,⟨⟨Z579,Z3521,Z579,Z579⟩,⟨(R u91 Z1365 91),Z4110,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u112 Z2051 112),Z2706⟩,⟨⟨Z735,Z3745,Z735,Z735⟩,(R u32 Z1496 32),Z2222,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3206 u122 122) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z3918,Z1001,Z1001⟩,Z1745,Z2393⟩,⟨⟨(R Z468 u90 90),Z3384,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u71 Z1153 71),Z4006,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1915 6),Z2541⟩,⟨⟨Z622,Z3596,Z622,Z622⟩,⟨(R u32 Z1392 32),Z4130,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u121 Z2100 121),Z2742⟩,⟨⟨(R u1 Z809 1),Z3787,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1549,Z2265,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3839,Z868,Z868⟩,Z1640,Z2304⟩,⟨⟨(R u71 Z313 71),Z3257,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z3942,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1822 u52 52),Z2421⟩,⟨⟨Z532,Z3441,Z532,Z532⟩,⟨(R u57 Z1234 57),Z4031,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1967 7),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3656,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1454 u61 61),Z4165,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2156,Z2782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z929 91),Z3876,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1685 65),Z2334⟩,⟨⟨(R u1 Z379 1),(R Z3312 u96 96),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z3966,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1847,(R u112 Z2472 112)⟩,⟨⟨Z563,Z3500,Z563,Z563⟩,⟨(R u26 Z1290 26),Z4083,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u71 Z2002 71),Z2690⟩,⟨⟨(R u7 Z706 7),Z3716,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R (R Z2195 u44 44) u59 59),Z2802⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3104 u122 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3900,Z981,Z981⟩,Z1722,Z2362⟩,⟨⟨Z425,Z3339,Z425,Z425⟩,⟨(R u7 Z1124 7),Z3988,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1884,(R u57 Z2497 57)⟩,⟨⟨Z599,Z3546,Z599,Z599⟩,⟨(R u91 Z1370 91),Z4114,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u57 Z2067 57),Z2713⟩,⟨⟨(R Z761 u48 48),Z3754,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1516,Z2253,Z2840⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3210 u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,Z3922,Z1013,Z1013⟩,Z1751,Z2398⟩,⟨⟨Z474,Z3390,Z474,Z474⟩,⟨Z1163,Z4010,Z1163,Z1163⟩,(R u6 Z1923 6),Z2560⟩,⟨⟨(R Z632 u69 69),Z3615,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u91 Z1409 91),(R Z4136 u56 56),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u121 Z2107 121),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3801,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1572 91),Z2269,Z2897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2903,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z835 65),Z3811,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u91 Z1579 91),Z2280⟩,⟨⟨(R u7 Z295 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1028 u5 5),(R Z3931 u56 56),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1768,(R u112 Z2409 112)⟩,⟨⟨(R u91 Z503 91),Z3415,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1193,Z4015,Z1193,Z1193⟩,(R u70 Z1940 70),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z642 6),Z3623,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1428,(R Z4149 u56 56),Z1428,Z1428⟩,Z2124,Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z892 u90 90),Z3859,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u1 Z1653 1),Z2313⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3263 u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),Z3951,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1828,Z2434⟩,⟨⟨(R Z551 u44 44),Z3467,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1260 121),Z4039,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1976 7),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z682,Z3670,Z682,Z682⟩,Z1460,(R Z2166 u122 122),Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3086,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z953,Z3881,Z953,Z953⟩,Z1698,Z2346⟩,⟨⟨(R u65 Z396 65),Z3321,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z3973,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1852,(R u112 Z2480 112)⟩,⟨⟨Z570,Z3509,Z570,Z570⟩,⟨(R (R u26 Z1295 26) u58 58),Z4089,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R (R Z2035 u48 48) u56 56),(R Z2695 u115 115)⟩,⟨⟨(R u71 Z721 71),Z3733,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1486 26),Z2213,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z989,Z3905,Z989,Z989⟩,Z1731,(R u112 Z2368 112)⟩,⟨⟨Z434,Z3372,Z434,Z434⟩,⟨(R u71 Z1139 71),Z3995,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1895,(R u57 Z2506 57)⟩,⟨⟨Z609,Z3568,Z609,Z609⟩,⟨Z1375,Z4121,Z1375,Z1375⟩,(R u57 Z2078 57),Z2727⟩,⟨⟨Z792,Z3776,Z792,Z792⟩,(R (R Z1533 u90 90) u96 96),Z2258,(R Z2854 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 Z847 26),Z3818,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u32 Z1601 32),Z2287⟩,⟨⟨(R u71 Z302 71),Z3242,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z3935,Z1037,Z1037⟩,(R Z1795 u115 115),(R u112 Z2413 112)⟩,⟨⟨(R u91 Z510 91),Z3425,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R Z1213 u96 96),Z4022,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1947 70),Z2579⟩,⟨⟨(R u6 Z651 6),Z3635,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1440,(R Z4158 u56 56),Z1440,Z1440⟩,(R (R Z2140 u44 44) u58 58),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z3028 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3863,Z898,Z898⟩,(R u65 Z1673 65),(R Z2323 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3295,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z3957,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1835,(R u112 Z2465 112)⟩,⟨⟨Z556,Z3475,Z556,Z556⟩,⟨(R u26 Z1272 26),Z4045,(R u26 Z1272 26),(R u26 Z1272 26)⟩,(R u71 Z1988 71),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u7 Z694 7),Z3696,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,Z2170,Z2792⟩⟩,⟨⟨⟨Z164,Z3097,Z164,Z164⟩,⟨(R Z973 u52 52),Z3885,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1707,(R Z2355 u48 48)⟩,⟨⟨(R u65 Z408 65),Z3325,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1105,Z3977,Z1105,Z1105⟩,(R Z1874 u5 5),(R u112 Z2485 112)⟩,⟨⟨Z576,Z3515,Z576,Z576⟩,⟨(R u91 Z1354 91),Z4106,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u112 Z2045 112),Z2700⟩,⟨⟨(R u71 Z729 71),Z3741,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 (R u26 Z1492 26) 32),Z2219,Z2821⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3200,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z3915,Z995,Z995⟩,Z1742,Z2374⟩,⟨⟨Z451,Z3378,Z451,Z451⟩,⟨(R u71 Z1148 71),Z4001,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1905,(R u121 Z2531 121)⟩,⟨⟨Z616,Z3591,Z616,Z616⟩,⟨(R u26 Z1389 26),Z4127,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u121 Z2093 121),Z2736⟩,⟨⟨(R u1 Z802 1),Z3783,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1538 32),(R u112 Z2262 112),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2926 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3833,Z858,Z858⟩,(R (R u32 Z1611 32) u64 64),(R Z2301 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3247,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z3939,Z1045,Z1045⟩,Z1799,(R u112 Z2418 112)⟩,⟨⟨Z522,Z3434,Z522,Z522⟩,⟨(R u57 (R u26 Z1223 26) 57),(R Z4028 u56 56),(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z1952,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3652,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1451 u61 61),(R Z4162 u56 56),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2145,(R Z2779 u56 56)⟩⟩,⟨⟨⟨Z88,(R u121 (R u91 Z3041 91) 121),Z88,Z88⟩,⟨(R Z919 u27 27),Z3873,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u65 Z1681 65),(R Z2327 u125 125)⟩,⟨⟨(R u1 Z373 1),(R u112 Z3302 112),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z3961,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1841,(R u112 Z2469 112)⟩,⟨⟨Z560,Z3491,Z560,Z560⟩,⟨(R u26 Z1280 26),Z4079,(R u26 Z1280 26),(R u26 Z1280 26)⟩,(R u71 Z1997 71),Z2687⟩,⟨⟨(R u7 Z701 7),Z3712,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),(R (R Z2191 u44 44) u59 59),Z2797⟩⟩,⟨⟨⟨Z190,(R Z3101 u122 122),Z190,Z190⟩,⟨Z978,Z3897,Z978,Z978⟩,Z1718,(R u112 Z2359 112)⟩,⟨⟨Z417,Z3333,Z417,Z417⟩,⟨(R u7 Z1118 7),Z3981,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1880,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z580,Z3522,Z580,Z580⟩,⟨(R u91 Z1366 91),Z4111,(R u91 Z1366 91),(R u91 Z1366 91)⟩,(R u112 Z2054 112),Z2707⟩,⟨⟨Z739,Z3746,Z739,Z739⟩,(R u32 Z1497 32),(R u112 Z2250 112),Z2834⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3207 u122 122) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z3919,Z1002,Z1002⟩,Z1746,Z2394⟩,⟨⟨(R Z471 u90 90),Z3385,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R u71 Z1155 71),(R Z4007 u56 56),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1918 6),Z2547⟩,⟨⟨Z625,Z3611,Z625,Z625⟩,⟨(R u32 Z1393 32),Z4131,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u121 Z2102 121),Z2745⟩,⟨⟨(R u1 Z811 1),Z3789,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1550,(R u112 Z2266 112),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2936 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3840,Z872,Z872⟩,(R u1 Z1644 1),Z2306⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3258 u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),Z3943,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1823 u44 44) u52 52),Z2422⟩,⟨⟨Z533,Z3443,Z533,Z533⟩,⟨(R u57 Z1235 57),Z4034,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1968 7),(R u51 Z2606 51)⟩,⟨⟨(R u70 Z674 70),Z3658,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1455,Z4166,Z1455,Z1455⟩,Z2158,Z2783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z935 91),Z3877,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1687,Z2335⟩,⟨⟨(R u1 Z382 1),Z3317,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),Z3969,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1848,(R u112 Z2473 112)⟩,⟨⟨Z564,Z3501,Z564,Z564⟩,⟨(R (R u26 Z1291 26) u58 58),Z4085,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,(R u71 Z2003 71),Z2691⟩,⟨⟨Z709,Z3718,Z709,Z709⟩,(R u32 (R u26 Z1482 26) 32),(R Z2196 u59 59),Z2803⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3158,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,Z3901,Z984,Z984⟩,Z1724,Z2363⟩,⟨⟨(R u26 Z427 26),Z3341,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u7 Z1126 7),Z3991,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1886,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z601 u5 5),Z3550,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1371 91),Z4116,(R u91 Z1371 91),(R u91 Z1371 91)⟩,(R u57 Z2070 57),(R Z2721 u61 61)⟩,⟨⟨(R u112 Z769 112),Z3756,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1517,(R u112 Z2254 112),Z2841⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3211,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1019,Z3925,Z1019,Z1019⟩,(R u51 Z1752 51),Z2399⟩,⟨⟨Z478,Z3408,Z478,Z478⟩,⟨(R u32 Z1168 32),Z4011,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1924 6),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z633,Z3616,Z633,Z633⟩,⟨(R u91 Z1410 91),Z4137,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u121 Z2109 121),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3803,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u91 Z1573 91),Z2273,Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2904,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z837 65),Z3813,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1584 u96 96),Z2281⟩,⟨⟨(R u7 Z297 7),(R (R Z3235 u61 61) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,(R Z3932 u56 56),Z1032,Z1032⟩,Z1774,(R u112 Z2410 112)⟩,⟨⟨Z504,Z3417,Z504,Z504⟩,⟨Z1196,Z4018,Z1196,Z1196⟩,(R u70 Z1941 70),Z2568⟩,⟨⟨(R u6 Z644 6),Z3627,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1431,Z4150,Z1431,Z1431⟩,Z2126,Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z895 u90 90),Z3860,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u1 Z1655 1),Z2315⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3291,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z3952,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1829,(R u112 Z2462 112)⟩,⟨⟨(R Z552 u44 44),Z3469,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1261 121),Z4041,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1977 7),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨Z686,Z3680,Z686,Z686⟩,Z1462,(R Z2167 u122 122),Z2788⟩⟩,⟨⟨⟨Z161,Z3087,Z161,Z161⟩,⟨Z954,Z3882,Z954,Z954⟩,Z1701,Z2348⟩,⟨⟨(R u65 Z399 65),Z3322,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z3974,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1860,(R u112 Z2482 112)⟩,⟨⟨Z572,Z3510,Z572,Z572⟩,⟨(R u91 Z1349 91),Z4102,(R u91 Z1349 91),(R u91 Z1349 91)⟩,Z2038,(R Z2696 u115 115)⟩,⟨⟨(R u71 Z723 71),Z3735,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u26 Z1487 26),Z2214,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3183 u58 58) u61 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,Z3906,Z990,Z990⟩,Z1733,(R u112 Z2369 112)⟩,⟨⟨(R u26 Z437 26),Z3373,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u71 Z1142 71),Z3996,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1900 u69 69),(R u121 Z2519 121)⟩,⟨⟨Z610,Z3569,Z610,Z610⟩,⟨(R u32 (R u26 Z1386 26) 32),Z4122,(R u32 (R u26 Z1386 26) 32),(R u32 (R u26 Z1386 26) 32)⟩,(R u57 Z2080 57),Z2729⟩,⟨⟨(R u1 Z795 1),Z3778,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,Z2259,(R Z2855 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2909,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3823,Z849,Z849⟩,(R u32 Z1608 32),Z2289⟩,⟨⟨(R u71 Z303 71),Z3243,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,Z3936,Z1039,Z1039⟩,(R Z1796 u115 115),(R u112 Z2414 112)⟩,⟨⟨(R u91 Z512 91),Z3427,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R Z1214 u96 96),Z4023,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u70 Z1949 70),Z2580⟩,⟨⟨(R u6 Z653 6),Z3641,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1445,Z4159,Z1445,Z1445⟩,(R (R Z2141 u44 44) u58 58),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 (R u91 Z3029 91) 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 Z902 51),Z3864,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u65 Z1675 65),Z2324⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u112 Z3296 112),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z3958,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1836,(R u112 Z2466 112)⟩,⟨⟨Z557,Z3486,Z557,Z557⟩,⟨(R u26 Z1274 26),Z4046,(R u26 Z1274 26),(R u26 Z1274 26)⟩,(R u71 Z1991 71),Z2684⟩,⟨⟨(R u7 Z695 7),Z3707,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,Z2181,Z2793⟩⟩,⟨⟨⟨Z187,Z3098,Z187,Z187⟩,⟨(R Z975 u52 52),Z3886,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1710,(R u112 Z2356 112)⟩,⟨⟨(R u65 Z409 65),Z3327,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1110,Z3978,Z1110,Z1110⟩,(R Z1875 u5 5),(R u112 Z2486 112)⟩,⟨⟨Z577,Z3517,Z577,Z577⟩,⟨(R u91 Z1357 91),Z4108,(R u91 Z1357 91),(R u91 Z1357 91)⟩,(R u112 Z2048 112),Z2703⟩,⟨⟨(R u71 Z730 71),Z3742,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 (R u26 Z1493 26) 32),Z2220,(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3204,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z3916,Z998,Z998⟩,Z1743,Z2380⟩,⟨⟨Z454,Z3380,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4002,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1912 6),(R u121 Z2532 121)⟩,⟨⟨Z618,Z3593,Z618,Z618⟩,⟨(R u26 Z1390 26),(R Z4128 u56 56),(R u26 Z1390 26),(R u26 Z1390 26)⟩,(R u121 Z2096 121),Z2738⟩,⟨⟨(R u1 Z804 1),Z3784,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1543 32),Z2263,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2927 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z860 26),Z3835,(R u26 Z860 26),(R u26 Z860 26)⟩,(R (R u32 Z1612 32) u64 64),(R Z2302 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3255,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z3940,Z1048,Z1048⟩,Z1803,Z2419⟩,⟨⟨Z527,Z3436,Z527,Z527⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4029,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1958,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3653,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1452 u61 61),(R Z4163 u56 56),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2148,Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3052,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3874,Z925,Z925⟩,(R u65 Z1682 65),(R Z2328 u125 125)⟩,⟨⟨(R u1 Z376 1),(R u112 Z3304 112),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z3962,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1842,(R u112 Z2470 112)⟩,⟨⟨Z561,Z3495,Z561,Z561⟩,⟨(R u26 Z1283 26),Z4080,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R u71 Z1999 71),Z2688⟩,⟨⟨(R u7 Z703 7),Z3713,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),(R (R Z2193 u44 44) u59 59),Z2800⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3102 u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z3898,Z979,Z979⟩,Z1720,Z2360⟩,⟨⟨Z421,Z3335,Z421,Z421⟩,⟨(R u7 Z1120 7),Z3982,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1881,(R u57 Z2493 57)⟩,⟨⟨Z590,Z3524,Z590,Z590⟩,⟨(R u91 Z1368 91),Z4112,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2060,Z2710⟩,⟨⟨(R u32 Z745 32),Z3749,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u26 Z1499 26),Z2251,Z2835⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3208 u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z3920,Z1003,Z1003⟩,Z1748,Z2395⟩,⟨⟨(R Z472 u90 90),Z3386,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u71 Z1156 71),(R Z4008 u56 56),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1920 6),Z2548⟩,⟨⟨(R Z627 u69 69),Z3613,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u32 Z1394 32),Z4133,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u121 Z2104 121),(R Z2747 u125 125)⟩,⟨⟨Z814,Z3791,Z814,Z814⟩,(R Z1560 u27 27),(R u112 Z2267 112),Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2937 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3841,Z875,Z875⟩,(R u1 Z1647 1),Z2307⟩,⟨⟨Z315,(R Z3259 u125 125),Z315,Z315⟩,⟨(R Z1055 u69 69),Z3944,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1824 u44 44) u52 52),Z2424⟩,⟨⟨Z535,Z3445,Z535,Z535⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4036,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1971 7),(R u51 Z2610 51)⟩,⟨⟨(R u70 Z676 70),Z3661,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1456,Z4167,Z1456,Z1456⟩,Z2161,Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z947 u115 115),Z3878,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1693,Z2336⟩,⟨⟨(R u1 Z383 1),Z3318,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1093 70),Z3970,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1849,(R u112 Z2475 112)⟩,⟨⟨Z565,Z3503,Z565,Z565⟩,⟨(R (R u26 Z1292 26) u58 58),(R Z4086 u56 56),(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R u71 Z2004 71),Z2692⟩,⟨⟨(R u71 Z714 71),Z3719,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1483 32),Z2200,Z2804⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3178,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,Z3902,Z986,Z986⟩,Z1725,Z2365⟩,⟨⟨Z428,Z3351,Z428,Z428⟩,⟨(R u7 Z1127 7),Z3992,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1889,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z602 u5 5),Z3563,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u91 Z1372 91),Z4118,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u57 Z2072 57),(R Z2722 u61 61)⟩,⟨⟨(R u112 Z772 112),Z3757,(R u112 Z772 112),(R u112 Z772 112)⟩,(R (R Z1528 u90 90) u96 96),(R u112 Z2255 112),Z2846⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3231,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1022,Z3926,Z1022,Z1022⟩,(R u51 Z1754 51),Z2401⟩,⟨⟨Z481,Z3410,Z481,Z481⟩,⟨(R u32 Z1174 32),Z4012,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1925 6),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z635 6),Z3619,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1411 91),Z4138,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2112,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3805,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1575,Z2276,Z2900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305373 ok2305373)
