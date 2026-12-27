import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244321) (lf 286725) (lf 286725)) (node (lf 88255274414894044026257412) (lf 138549740404776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105015911309471) (lf 12986944728738600452128)) (node (node (lf 1433735) (lf 3490127) (lf 1433735) (lf 1433735)) (node (lf 96218878664867) (lf 16643981424) (lf 96218878664867) (lf 96218878664867)) (lf 15637995657) (lf 131407143297191)) (node (node (lf 12282224791) (lf 3219847) (lf 12282224791) (lf 12282224791)) (lf 3959873587) (lf 16040714443) (lf 1135037413527748780)) (node (node (lf 14832345237) (lf 15301640199) (lf 14832345237) (lf 14832345237)) (lf 1116994424628740264) (lf 122060489179290) (lf 17248936127))) (node (node (node (lf 1597603) (lf 3195179) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 125356540198966) (lf 56627600613411) (lf 56627600613411)) (lf 1597507) (lf 6913024035)) (node (node (lf 1543675923) (lf 3375457) (lf 1543675923) (lf 1543675923)) (lf 7315267629) (lf 129206509478091) (lf 66528037642281)) (node (node (lf 6789122479188201341064) (lf 1187973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387141674136125476) (lf 12470404363979179180050) (lf 62129856716849)) (node (node (lf 14966595743) (lf 12080021521) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 123709890978005) (lf 3227907))) (node (node (node (lf 1237127) (lf 3522871) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 123159530176596) (lf 127005338427555) (lf 127005338427555)) (lf 55530505150531) (lf 57731139018789)) (node (node (lf 29138736029715) (lf 3457383) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 7315529805) (lf 130307900334251)) (node (node (lf 102815008792731) (lf 15033475168) (lf 102815008792731) (lf 102815008792731)) (lf 34638307680295) (lf 14966907031) (lf 1859763)) (node (node (lf 725166411895472272) (lf 1916945) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504365) (lf 9298167940976811344076) (lf 3178765))) (node (node (node (lf 1417349) (lf 3522881) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 15705309280) (lf 128105521160359) (lf 128105521160359)) (lf 56630151012419) (lf 1062977070777794724)) (node (node (lf 117110136348821) (lf 3391859) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 1695823) (lf 68726792429645)) (node (node (lf 6241361947) (lf 10200743943) (lf 6241361947) (lf 6241361947)) (lf 855785096552530086) (lf 67626206978123) (lf 68726792364093)) (node (node (lf 12013854883) (lf 126454038577176) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 15101321375) (lf 3227925)))) (node (node (node (node (lf 286739) (lf 3227941) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 119858847760436) (lf 125905424130211) (lf 125905424130211)) (lf 12819292335) (lf 123710025113761)) (node (node (lf 1695919) (lf 3162451) (lf 1695919) (lf 1695919)) (lf 129204227498147) (lf 127557309087940) (lf 1071984270166769830)) (node (node (lf 1677910037) (lf 3441021) (lf 1677910037) (lf 1677910037)) (lf 12282405043) (lf 1712209) (lf 1648379043718479918)) (node (node (lf 2214846491) (lf 1916935) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 68725987057755) (lf 17181819070))) (node (node (node (lf 172037) (lf 3211569) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 136351656640566) (lf 56628003266595) (lf 56628003266595)) (lf 6644342851) (lf 15369789603)) (node (node (lf 1812127763) (lf 3490145) (lf 1812127763) (lf 1812127763)) (lf 11611234469) (lf 120410416439491) (lf 16712016103)) (node (node (lf 828750302635278472) (lf 11275378728) (lf 828750302635278472) (lf 828750302635278472)) (lf 103916265447603) (lf 46734814781461) (lf 13577312605488510992464)) (node (node (lf 12819095703) (lf 12482723857) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 121510733455565) (lf 3293443))) (node (node (node (lf 9739988966106397196292) (lf 3522875) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486285992611741450374) (lf 14227996756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11953940561512599404548) (lf 13134550210374361710628)) (node (node (lf 46732801155093) (lf 3309933) (lf 46732801155093) (lf 46732801155093)) (lf 4228243495) (lf 100344827939109294114947140) (lf 129207851638955)) (node (node (lf 120409073885339) (lf 15436128358) (lf 120409073885339) (lf 120409073885339)) (lf 1396149973036711974) (lf 14899789974) (lf 141303956185273)) (node (node (lf 2617548835) (lf 16643981329) (lf 2617548835) (lf 2617548835)) (lf 4094074925) (lf 9298154428528259072156) (lf 3293453))) (node (node (node (lf 1679533) (lf 3227973) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 126459138850916) (lf 128105521225897) (lf 128105521225897)) (lf 15503777987) (lf 57731273252903)) (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (lf 3288703017) (lf 5302214727) (lf 13429788191944442740780)) (node (node (lf 4093878293) (lf 12080021511) (lf 4093878293) (lf 4093878293)) (lf 855784546461073558) (lf 104576584825608357357961290) (lf 14020088513050138345532)) (node (node (lf 8338730055520019054755) (lf 138548666662936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022429913260) (lf 14967070927) (lf 3424537)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 15704948788) (lf 99517413531813) (lf 99517413531813)) (lf 4228358177) (lf 1153045214564941984)) (node (node (lf 270353) (lf 3490133) (lf 270353) (lf 270353)) (lf 129205167055019) (lf 127557309087880) (lf 66527500755045)) (node (node (lf 2214797321) (lf 3383707) (lf 2214797321) (lf 2214797321)) (lf 12550856883) (lf 15101206735) (lf 131407411994799)) (node (node (lf 4228112411) (lf 16643981319) (lf 4228112411) (lf 4228112411)) (lf 94905178124558541550665770) (lf 68725718605853) (lf 17249050849))) (node (node (node (lf 1220741) (lf 3424565) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 123157785346106) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13356277955) (lf 15772442819)) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 50029859676187) (lf 12214902838) (lf 50029859676187) (lf 50029859676187)) (lf 101716973625493) (lf 51132995510293) (lf 13577312604388730732592)) (node (node (lf 2214846493) (lf 14630469649) (lf 2214846493) (lf 2214846493)) (lf 855787295844155546) (lf 139103053766813) (lf 3449251))) (node (node (node (lf 368657) (lf 3277119) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 125358956118106) (lf 26940786663461) (lf 26940786663461)) (lf 125907840311491) (lf 128108474425509)) (node (node (lf 86321931657363) (lf 3342703) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 15906480331) (lf 1062978719843958954)) (node (node (lf 120409073868947) (lf 1089648) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579116744491030) (lf 8120868889) (lf 140754200363192)) (node (node (lf 2886000675) (lf 92369177608216) (lf 2886000675) (lf 2886000675)) (lf 8389107741) (lf 53332690034719) (lf 3244303))) (node (node (node (lf 647185) (lf 3342663) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 138553766936676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13893165251) (lf 13208364209916567371814)) (node (node (lf 100615582834835) (lf 3424633) (lf 100615582834835) (lf 100615582834835)) (lf 97318524526761) (lf 7449731143) (lf 139104127639757)) (node (node (lf 10805813403) (lf 12482723847) (lf 10805813403) (lf 10805813403)) (lf 101717107875993) (lf 104576584816600607743361050) (lf 141304224653501)) (node (node (lf 55528357404707) (lf 116559507521576) (lf 55528357404707) (lf 55528357404707)) (lf 1564735) (lf 1843297) (lf 3244315)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 102266795671606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 175926021685280) (lf 6913040483)) (node (node (lf 1319057) (lf 3490139) (lf 1319057) (lf 1319057)) (lf 1417261) (lf 50032947060803) (lf 66527500754985)) (node (node (lf 101715631349911) (lf 1106053) (lf 101715631349911) (lf 101715631349911)) (lf 12550824083) (lf 5704933443) (lf 16040911023)) (node (node (lf 86441664369572614550798358) (lf 10200743953) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559987) (lf 68725987057693) (lf 3162371))) (node (node (node (lf 188423) (lf 3359031) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 12483166266) (lf 100617059377319) (lf 100617059377319)) (lf 15235342531) (lf 57731139264549)) (node (node (lf 12013723795) (lf 3539301) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488486564) (lf 5167996997) (lf 131407546245347)) (node (node (lf 50031738740763) (lf 14228168788) (lf 50031738740763) (lf 50031738740763)) (lf 828761849185206420) (lf 14765695124) (lf 811091)) (node (node (lf 6509830169) (lf 15301640209) (lf 6509830169) (lf 6509830169)) (lf 4094124085) (lf 139103322218701) (lf 3383707))) (node (node (node (lf 1286289) (lf 3375425) (lf 1286289) (lf 1286289)) (node (lf 89464347790445215167578120) (lf 136354072559706) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15369674949) (lf 1062977070778040516)) (node (node (lf 117110136283283) (lf 3457393) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 14832738501) (lf 62129722662989)) (node (node (lf 981886983818403986) (lf 16912523388) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107859607) (lf 52233044189267) (lf 1702428837122097210)) (node (node (lf 11476967587) (lf 116558433779736) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 15101321423) (lf 3358995))) (node (node (node (lf 1302673) (lf 3342667) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 138553901154406) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14027382981) (lf 13208364209366475784230)) (node (node (lf 12282175639) (lf 3539321) (lf 12282175639) (lf 12282175639)) (lf 3691421747) (lf 14966989007) (lf 1135037413930598604)) (node (node (lf 10805813397) (lf 14630469639) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 122060556427466) (lf 140754468831420)) (node (node (lf 55528894308389) (lf 126455112319016) (lf 55528894308389) (lf 55528894308389)) (lf 4228309039) (lf 6510321745) (lf 3490079))))) (node (node (node (node (node (lf 548869) (lf 3391779) (lf 548869) (lf 548869)) (node (lf 88255274414894044227608580) (lf 100067638165556) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 12819325111) (lf 141302345490653)) (node (node (lf 1695879) (lf 3211601) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 16912449648) (lf 102816082665643) (lf 102816082665643)) (lf 15638077637) (lf 1071984270166999238)) (node (node (lf 6715326495144419672198) (lf 3375485) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405347) (lf 14966972615) (lf 1957999)) (node (node (lf 14832607389) (lf 15301927012) (lf 14832607389) (lf 14832607389)) (lf 1116994424628740248) (lf 1810525) (lf 17248805055))) (node (node (node (lf 873787397950718084) (lf 3244331) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 126456051843126) (lf 30239724216359) (lf 30239724216359)) (lf 4765294659) (lf 15504023779)) (node (node (lf 1812111379) (lf 3408225) (lf 1812111379) (lf 1812111379)) (lf 4094009381) (lf 120410282221763) (lf 136904835916005)) (node (node (lf 720660063086346376) (lf 10200743941) (lf 720660063086346376) (lf 720660063086346376)) (lf 1387141674136125460) (lf 1744981) (lf 62129722695729)) (node (node (lf 10671579287) (lf 12080783412) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 123709890977997) (lf 3252619))) (node (node (node (lf 1368199) (lf 3359035) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 125358553464916) (lf 127005875298467) (lf 127005875298467)) (lf 55531042021443) (lf 59930162274341)) (node (node (lf 29139004465171) (lf 3506535) (lf 29139004465171) (lf 29139004465171)) (lf 7449485359) (lf 6241755205) (lf 131407411962059)) (node (node (lf 120407194837147) (lf 15301640197) (lf 120407194837147) (lf 120407194837147)) (lf 30239992635415) (lf 1818822) (lf 1851570)) (node (node (lf 1008894837821505680) (lf 1917073) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 33539064504349) (lf 8265136760400524181660) (lf 3195149))) (node (node (node (lf 1679493) (lf 3547567) (lf 1679493) (lf 1679493)) (node (lf 101716168319113) (lf 15033303136) (lf 101716168319113) (lf 101716168319113)) (lf 1468216364241534982) (lf 1892455)) (node (node (lf 6641530511650192507012) (lf 3424627) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62125695688749) (lf 5436465227) (lf 68726792429613)) (node (node (lf 2214830101) (lf 10201653272) (lf 2214830101) (lf 2214830101)) (lf 855785096552530070) (lf 67626206978075) (lf 1711436586065690716)) (node (node (lf 15235080355) (lf 15704719384) (lf 15235080355) (lf 15235080355)) (lf 139100905971885) (lf 14967070927) (lf 3277077)))) (node (node (node (node (lf 548883) (lf 3309861) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 123157382692916) (lf 99517413499043) (lf 99517413499043)) (lf 12819292319) (lf 141302345490593)) (node (node (lf 927837191354318982) (lf 3342675) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 114362498449544) (lf 1071983720075411622)) (node (node (lf 2214797335) (lf 3473789) (lf 2214797335) (lf 2214797335)) (lf 12550840499) (lf 62128917192783) (lf 1648378493358686254)) (node (node (lf 2214846487) (lf 1917063) (lf 2214846487) (lf 2214846487)) (lf 34638710399027) (lf 53332555816989) (lf 17181687998))) (node (node (node (lf 303109) (lf 3244337) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 138550679928886) (lf 56628540137507) (lf 56628540137507)) (lf 5033746499) (lf 15772475619)) (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (lf 12684992683) (lf 129206509461699) (lf 136904835915945)) (node (node (lf 828750302635262088) (lf 12080021509) (lf 828750302635262088) (lf 828750302635262088)) (lf 103915996995733) (lf 6241820741) (lf 13577312605488510992432)) (node (node (lf 14966579351) (lf 12483436602) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 139103053766869) (lf 3326211))) (node (node (node (lf 11342651529) (lf 3277117) (lf 11342651529) (lf 11342651529)) (node (lf 8486322024707362447494) (lf 136353669906516) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14295802051) (lf 13134568226422339960868)) (node (node (lf 46732801187861) (lf 3342701) (lf 46732801187861) (lf 46732801187861)) (lf 7449468967) (lf 14027432139) (lf 1071986469458690250)) (node (node (lf 102815008776339) (lf 1916933) (lf 102815008776339) (lf 102815008776339)) (lf 1396149973036711958) (lf 14899789974) (lf 17181909224)) (node (node (lf 2885984291) (lf 16644186232) (lf 2885984291) (lf 2885984291)) (lf 4094074909) (lf 9298167940976408625308) (lf 3326221))) (node (node (node (lf 918828892453732484) (lf 3293509) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289417) (lf 15705342052) (lf 128104984289417) (lf 128104984289417)) (lf 1695943) (lf 61029808365607)) (node (node (lf 30238650343447) (lf 3252619) (lf 30238650343447) (lf 30238650343447)) (lf 7583703085) (lf 6375989323) (lf 139104127639781)) (node (node (lf 6241361941) (lf 12080701492) (lf 6241361941) (lf 6241361941)) (lf 101717107974313) (lf 104575551798932480008470554) (lf 14020088513050138345532)) (node (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (lf 1135011022429913244) (lf 14967070879) (lf 3490073)))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 12080513076) (lf 125905692598437) (lf 125905692598437)) (lf 4228259873) (lf 1153045214564843680)) (node (node (lf 401425) (lf 3211609) (lf 401425) (lf 401425)) (lf 129205167022243) (lf 127557309071496) (lf 57731273498665)) (node (node (lf 10330320810210796666888) (lf 57349) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388643) (lf 15101206733) (lf 16040943823)) (node (node (lf 6375596059) (lf 16644104312) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665754) (lf 68725987057749) (lf 17249018081))) (node (node (node (lf 1351813) (lf 3473717) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 125356808634426) (lf 96218610196643) (lf 96218610196643)) (lf 13624713411) (lf 15772442787)) (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 1053955576194228418) (lf 15638241449)) (node (node (lf 50029725442067) (lf 12482723845) (lf 50029725442067) (lf 50029725442067)) (lf 103915996881045) (lf 12544200348022960848916) (lf 1007715)) (node (node (lf 6509830175) (lf 14630920282) (lf 6509830175) (lf 6509830175)) (lf 846779546229620890) (lf 123709890928845) (lf 3482023))) (node (node (node (lf 630801) (lf 3309887) (lf 630801) (lf 630801)) (node (lf 57727649128487) (lf 126458467762266) (lf 57727649128487) (lf 57727649128487)) (lf 125908377182403) (lf 125909316706469)) (node (node (lf 99516071190675) (lf 3375473) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 14027432133) (lf 1071985919098699946)) (node (node (lf 837756402579759250) (lf 16643981317) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107957911) (lf 8120967193) (lf 8389615707)) (node (node (lf 3422871587) (lf 98966247473176) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 15101321435) (lf 3260687))) (node (node (node (lf 385055) (lf 3162443) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 15705358438) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007486173379) (lf 108202919607636519910162470)) (node (node (lf 10268893331) (lf 3449251) (lf 10268893331) (lf 10268893331)) (lf 97318457409680) (lf 100949364644900102929465414) (lf 139104127639725)) (node (node (lf 10537361557) (lf 12483354682) (lf 10537361557) (lf 10537361557)) (lf 136901614297257) (lf 104576584825607806998102042) (lf 141304224522429)) (node (node (lf 55528894275619) (lf 119858042454056) (lf 55528894275619) (lf 55528894275619)) (lf 4228341815) (lf 6510338129) (lf 3277083)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 116560447045686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441185969645944864) (lf 6778806339)) (node (node (lf 1450129) (lf 3195229) (lf 1450129) (lf 1450129)) (lf 3020251173) (lf 50033081278531) (lf 66528037642341)) (node (node (lf 101715094462601) (lf 139269) (lf 101715094462601) (lf 101715094462601)) (lf 6863008549520194945170) (lf 5704933395) (lf 1076488969238724782)) (node (node (lf 10805829787) (lf 10201735192) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 68725718556749) (lf 3187075))) (node (node (node (lf 319495) (lf 3408183) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 136351925076026) (lf 127005338443943) (lf 127005338443943)) (lf 15235375299) (lf 59930162520101)) (node (node (lf 12013756563) (lf 3359079) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 7315497035) (lf 131407546245323)) (node (node (lf 50031738707987) (lf 14630469637) (lf 50031738707987) (lf 50031738707987)) (lf 846776247694688404) (lf 14295793812) (lf 811059)) (node (node (lf 87046200935750735069642768) (lf 15302008932) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4094124077) (lf 139103322218653) (lf 3178761))) (node (node (node (lf 1417361) (lf 3408193) (lf 1417361) (lf 1417361)) (node (lf 10920940888539839889416) (lf 138553095848026) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125908377247941) (lf 1062977070778040484)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 15906480325) (lf 62129722662957)) (node (node (lf 1286173) (lf 139271) (lf 1286173) (lf 1286173)) (lf 105015642841239) (lf 67626341212251) (lf 2072701)) (node (node (lf 12013838499) (lf 119856968712216) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 1843423) (lf 3391763))) (node (node (node (lf 1433745) (lf 3391821) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 1917040) (lf 1400875) (lf 1400875)) (lf 15637995717) (lf 128108608643271)) (node (node (lf 100615985488019) (lf 3162491) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 16040730831) (lf 1135037413930598572)) (node (node (lf 12684894365) (lf 14630838362) (lf 12684894365) (lf 12684894365)) (lf 136901614280857) (lf 122060556427418) (lf 140754468700348)) (node (node (lf 55528894341157) (lf 15704850472) (lf 55528894341157) (lf 55528894341157)) (lf 4228309023) (lf 6510321697) (lf 3522847))))) (node (node (node (node (node (lf 286727) (lf 3178789) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 102266661453876) (lf 95119098552483) (lf 95119098552483)) (lf 12819325103) (lf 123710025212065)) (node (node (lf 1433759) (lf 3244369) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 138555109113976) (lf 129204361732267) (lf 129204361732267)) (lf 14027366537) (lf 1071984270166999206)) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 16040714439) (lf 62129856897103)) (node (node (lf 8117414157133615939732) (lf 15435874311) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116994424628641944) (lf 53332555817045) (lf 16040845503))) (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 15704965174) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 15772459235)) (node (node (lf 3422724115) (lf 3440993) (lf 3422724115) (lf 3422724115)) (lf 7315234853) (lf 129206375243971) (lf 15638257893)) (node (node (lf 828750302635278484) (lf 10201636888) (lf 828750302635278484) (lf 828750302635278484)) (lf 1387137825643986964) (lf 5704933397) (lf 62129722499121)) (node (node (lf 12819095707) (lf 12214255633) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 139103322218715) (lf 3260675))) (node (node (node (lf 1630343) (lf 3391803) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 126458065109076) (lf 127005875364007) (lf 127005875364007)) (lf 55531042086981) (lf 13134568226422340206660)) (node (node (lf 46732801122323) (lf 3539303) (lf 46732801122323) (lf 46732801122323)) (lf 3154468903) (lf 7315497029) (lf 131407411962027)) (node (node (lf 102814874558611) (lf 15301910628) (lf 102814874558611) (lf 102814874558611)) (lf 34638307581975) (lf 1818774) (lf 2039929)) (node (node (lf 1008894837821472912) (lf 917521) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 68723570860085) (lf 9298167940976811344028) (lf 3244301))) (node (node (node (lf 1417373) (lf 3178821) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 136354475212896) (lf 128105521160357) (lf 128105521160357)) (lf 13893165251) (lf 61029942616163)) (node (node (lf 7822122132367603810436) (lf 3473779) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719401) (lf 5436465223) (lf 13429734148748914294828)) (node (node (lf 4093911069) (lf 11274616839) (lf 4093911069) (lf 4093911069)) (lf 828762948696850582) (lf 52232909905947) (lf 1711436586065690684)) (node (node (lf 12013887651) (lf 10201464856) (lf 12013887651) (lf 12013887651)) (lf 139100905971869) (lf 1827035) (lf 3211543)))) (node (node (node (node (lf 548899) (lf 3162407) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 125356405981236) (lf 125905692565667) (lf 125905692565667)) (lf 860289795624386718) (lf 1153045214564942032)) (node (node (lf 1187857) (lf 3391829) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 1044949476048404616) (lf 1908841)) (node (node (lf 1677910025) (lf 3506557) (lf 1677910025) (lf 1677910025)) (lf 12148170915) (lf 62128917192781) (lf 16040943847)) (node (node (lf 4228128799) (lf 917511) (lf 4228128799) (lf 4228128799)) (lf 33539064487963) (lf 68725718605909) (lf 15973728446))) (node (node (node (lf 565253) (lf 3375413) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 116560715481146) (lf 56628540203047) (lf 56628540203047)) (lf 5570617411) (lf 15504007363)) (node (node (lf 5570256915) (lf 3539297) (lf 5570256915) (lf 5570256915)) (lf 15906218155) (lf 129207314800843) (lf 15638257833)) (node (node (lf 1269787) (lf 12080685108) (lf 1269787) (lf 1269787)) (lf 99517816152213) (lf 6241820693) (lf 13577312605488510795824)) (node (node (lf 14966841503) (lf 14227767313) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 121510733455517) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 3309885) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 138552693194836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15369543875) (lf 130307766132963)) (node (node (lf 83417800140907063963435012) (lf 3211631) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449600047) (lf 13758980293) (lf 1071986469458690218)) (node (node (lf 120407194820755) (lf 1917061) (lf 120407194820755) (lf 120407194820755)) (lf 1396146124410372118) (lf 8120967253) (lf 17181909176)) (node (node (lf 3422855203) (lf 16912449553) (lf 3422855203) (lf 3422855203)) (lf 8389107765) (lf 1826911) (lf 3162383))) (node (node (node (lf 253969) (lf 3211591) (lf 253969) (lf 253969)) (node (lf 128105521160329) (lf 15301738596) (lf 128105521160329) (lf 128105521160329)) (lf 15503843527) (lf 61029808136231)) (node (node (lf 30238650327059) (lf 3375481) (lf 30238650327059) (lf 30238650327059)) (lf 7583703081) (lf 7449731147) (lf 130307900350669)) (node (node (lf 6241624093) (lf 12214255623) (lf 6241624093) (lf 6241624093)) (lf 101717107974297) (lf 104576584825608357357961242) (lf 1711436585126035516)) (node (node (lf 29139809902627) (lf 100066832859176) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429847708) (lf 1827023) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 136351522422836) (lf 125906229469349) (lf 125906229469349)) (lf 4094042145) (lf 1153045214430625952)) (node (node (lf 663569) (lf 3359067) (lf 663569) (lf 663569)) (lf 837765199746654370) (lf 1663051) (lf 66528037642343)) (node (node (lf 84122774184073) (lf 1105925) (lf 84122774184073) (lf 84122774184073)) (lf 12282388627) (lf 1008921229322190992) (lf 16040943791)) (node (node (lf 6375596055) (lf 16912449543) (lf 6375596055) (lf 6375596055)) (lf 94905178115550791936065562) (lf 53332555767837) (lf 141304224751841))) (node (node (node (lf 1613957) (lf 3506485) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 126456320278586) (lf 100616656707747) (lf 100616656707747)) (lf 15235326147) (lf 8634112179769926238370)) (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 1053962173398221003) (lf 16712016041)) (node (node (lf 50031738724379) (lf 12483338298) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 121510330671253) (lf 1007699)) (node (node (lf 2214830105) (lf 15033171985) (lf 2214830105) (lf 2214830105)) (lf 855786745484361882) (lf 139103322218709) (lf 3514795))) (node (node (node (lf 630813) (lf 3326271) (lf 630813) (lf 630813)) (node (lf 10920688686960707141640) (lf 15705260122) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14295867589) (lf 130307766132933)) (node (node (lf 117108257235091) (lf 3408241) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 14832771277) (lf 1941613)) (node (node (lf 981871590655615122) (lf 16644087928) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091751) (lf 189124053729304) (lf 8389615675)) (node (node (lf 87650737709102135901454371) (lf 100065759117336) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810909) (lf 15101321435) (lf 3293455))) (node (node (node (lf 647215) (lf 3195211) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 15435956326) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15503777987) (lf 13208337187768711561254)) (node (node (lf 100615985504407) (lf 3473785) (lf 100615985504407) (lf 100615985504407)) (lf 97318457376912) (lf 14027448523) (lf 139104127590605)) (node (node (lf 12684861595) (lf 14227767303) (lf 12684861595) (lf 12684861595)) (lf 136901614297241) (lf 122610379350219) (lf 139104127525053)) (node (node (lf 29140078370853) (lf 123156577386536) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 6510338081) (lf 3490077)))) (node (node (node (node (lf 1335443) (lf 3522857) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 119858981978166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 175926021586976) (lf 6778806307)) (node (node (lf 1712273) (lf 3277149) (lf 1712273) (lf 1712273)) (lf 3288703013) (lf 1486230763086635074) (lf 62129454227497)) (node (node (lf 88520954912905) (lf 1187845) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 6107586627) (lf 62129856946257)) (node (node (lf 10805829783) (lf 11274616849) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 68725718556701) (lf 3195139))) (node (node (node (lf 581639) (lf 3424567) (lf 581639) (lf 581639)) (node (lf 127005875314855) (lf 138550948364346) (lf 127005875314855) (lf 127005875314855)) (lf 1017924579749298371) (lf 55531981545509)) (node (node (lf 801725406134829203) (lf 3408231) (lf 801725406134829203) (lf 801725406134829203)) (lf 3288719403) (lf 5436448837) (lf 131407546245291)) (node (node (lf 10404224882845128286226) (lf 14630821978) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 120960574849172) (lf 679987)) (node (node (lf 123705863954585) (lf 15435874321) (lf 123705863954585) (lf 123705863954585)) (lf 4094124061) (lf 139103053717709) (lf 3211529))) (node (node (node (lf 1679505) (lf 3440961) (lf 1679505) (lf 1679505)) (node (lf 10920940892388331929608) (lf 125359358771296) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8412670172895966150788) (lf 1044961022799544484)) (node (node (lf 117108525703317) (lf 3539313) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 15906611405) (lf 68727060930637)) (node (node (lf 1946378261) (lf 1187847) (lf 1946378261) (lf 1946378261)) (lf 100617327796375) (lf 51133398278219) (lf 68727732019293)) (node (node (lf 15235063971) (lf 123155503644696) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 15101321375) (lf 3178773))) (node (node (node (lf 1695889) (lf 3440973) (lf 1695889) (lf 1695889)) (node (lf 1342097980676988962) (lf 16644915320) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13356277897) (lf 131407277777095)) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (lf 3557187619) (lf 13893198023) (lf 1067481769849749676)) (node (node (lf 14832378013) (lf 15033171975) (lf 14832378013) (lf 14832378013)) (lf 136901614182553) (lf 999920078253801626) (lf 139104060407996)) (node (node (lf 88253503491431971867082756) (lf 11275206696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11732412989545260630046) (lf 53332555735073) (lf 3178785))))) (node (node (node (node (node (lf 548871) (lf 3195173) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 116560312827956) (lf 99517145063587) (lf 99517145063587)) (lf 12819325087) (lf 141302345490641)) (node (node (lf 1695903) (lf 3342673) (lf 1695903) (lf 1695903)) (lf 102815948431523) (lf 15637979273) (lf 1044962122311188646)) (node (node (lf 18143619768341) (lf 3416479) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 16040845519) (lf 62129856897071)) (node (node (lf 1302559) (lf 15436144742) (lf 1302559) (lf 1302559)) (lf 1116994424494424216) (lf 53332555817037) (lf 17181819102))) (node (node (node (lf 73733) (lf 3309867) (lf 73733) (lf 73733)) (node (lf 56628540153895) (lf 12214730806) (lf 56628540153895) (lf 56628540153895)) (lf 5570601027) (lf 15369789635)) (node (node (lf 5570207763) (lf 3473761) (lf 5570207763) (lf 5570207763)) (lf 7315365933) (lf 129207314784459) (lf 128108608659625)) (node (node (lf 828746454143238280) (lf 11274616837) (lf 828746454143238280) (lf 828746454143238280)) (lf 1387141674136010772) (lf 51132995624981) (lf 62129454063665)) (node (node (lf 14966579355) (lf 12215001142) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 123709890977949) (lf 3285391))) (node (node (node (lf 1122313) (lf 3440955) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 15705210964) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11953868503918561476612) (lf 13134568226422340206628)) (node (node (lf 29139004497941) (lf 3244397) (lf 29139004497941) (lf 29139004497941)) (lf 4228243499) (lf 7315628109) (lf 131407411765419)) (node (node (lf 120407060603027) (lf 15435874309) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579116744491030) (lf 1622166) (lf 25233924200)) (node (node (lf 1335331) (lf 1187952) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 9298167940976811278492) (lf 3260685))) (node (node (node (lf 1679517) (lf 3195205) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 138553498501216) (lf 101716705222793) (lf 101716705222793)) (lf 1630403) (lf 57731273482279)) (node (node (lf 7822230220957683957892) (lf 3506547) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7583703087) (lf 7449747535) (lf 13429788193594314162220)) (node (node (lf 6241394717) (lf 11275395112) (lf 6241394717) (lf 6241394717)) (lf 855785096552431766) (lf 67626341195803) (lf 1711436586065559612)) (node (node (lf 15235113123) (lf 136349643374616) (lf 15235113123) (lf 15235113123)) (lf 851282596235411612) (lf 14967070879) (lf 3227927)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 126455917625396) (lf 125906229436579) (lf 125906229436579)) (lf 4228358193) (lf 1013431976714698912)) (node (node (lf 139273) (lf 3424597) (lf 139273) (lf 139273)) (lf 129204361715875) (lf 127556637982856) (lf 62129454243941)) (node (node (lf 2214797333) (lf 3539325) (lf 2214797333) (lf 2214797333)) (lf 12148170899) (lf 12396644407632502292496) (lf 131407411994831)) (node (node (lf 2080595991) (lf 1106032) (lf 2080595991) (lf 2080595991)) (lf 94902964506261946789871642) (lf 68725718605901) (lf 17249050873))) (node (node (node (lf 1122437) (lf 3391797) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 119859250413626) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6644392003) (lf 15504007331)) (node (node (lf 82814444134824463330082835) (lf 3375461) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685025453) (lf 129207314768067) (lf 16712016101)) (node (node (lf 17044376608787) (lf 12214255621) (lf 17044376608787) (lf 17044376608787)) (lf 103916265447573) (lf 5704818709) (lf 13577312605488242360368)) (node (node (lf 1318945) (lf 14228267092) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 139103053766861) (lf 3416479))) (node (node (node (lf 237585) (lf 3162431) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 123159932829786) (lf 1384489) (lf 1384489)) (lf 117111747289283) (lf 128108474425541)) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702695) (lf 14832738507) (lf 1071986469458493610)) (node (node (lf 120409073901723) (lf 917509) (lf 120409073901723) (lf 120409073901723)) (lf 1396149973036613654) (lf 6510256153) (lf 16712007864)) (node (node (lf 6644080675) (lf 16912621692) (lf 6644080675) (lf 6644080675)) (lf 8389107757) (lf 53332690034767) (lf 3211535))) (node (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 136354743648356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1892551) (lf 13208364209916567371846)) (node (node (lf 10256524826167014998022) (lf 3408249) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 91882494582086001678942224) (lf 6375989319) (lf 130307900350637)) (node (node (lf 85837127663781805736280084) (lf 12214919222) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297269) (lf 104576584825608357357895706) (lf 141304224653533)) (node (node (lf 55528088969251) (lf 102265856147496) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022027194524) (lf 1826975) (lf 3195163)))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 138550545711156) (lf 125906229502117) (lf 125906229502117)) (lf 175926021685296) (lf 1859683)) (node (node (lf 1187977) (lf 3391835) (lf 1187977) (lf 1187977)) (lf 1053937981860438178) (lf 50033081294923) (lf 62129454243881)) (node (node (lf 101715094462613) (lf 1089543) (lf 101715094462613) (lf 101715094462613)) (lf 12550824099) (lf 6107603027) (lf 16040911055)) (node (node (lf 6375858207) (lf 16912539772) (lf 6375858207) (lf 6375858207)) (lf 94905178124557991190806554) (lf 68725987057741) (lf 141304157634784))) (node (node (node (lf 73735) (lf 3522869) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 15704997946) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 1876069)) (node (node (lf 10403111059) (lf 3506533) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 1679437) (lf 1117020816129425576)) (node (node (lf 50029859659795) (lf 14227767301) (lf 50029859659795) (lf 50029859659795)) (lf 846777897163571348) (lf 14765695172) (lf 1007667)) (node (node (lf 6509830173) (lf 15033573472) (lf 6509830173) (lf 6509830173)) (lf 1548349) (lf 123709890928797) (lf 3547567))) (node (node (node (lf 9887797121271134814212) (lf 3350935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920940892388331929636) (lf 14630649946) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 15369609413) (lf 130307497435301)) (node (node (lf 117108525670547) (lf 3441009) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 15906513101) (lf 68727060930661)) (node (node (lf 981886983952629915) (lf 16912449541) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015777091735) (lf 1794139) (lf 8255135803)) (node (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (lf 95509714816837451367415836) (lf 123710025195679) (lf 3326223))) (node (node (node (lf 9961593105864873607174) (lf 3244363) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 136354877866086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15503843527) (lf 13208364209916567142438)) (node (node (lf 10671562903) (lf 3506553) (lf 10671562903) (lf 10671562903)) (lf 1466419) (lf 14027448519) (lf 139104127590573)) (node (node (lf 14832345243) (lf 14228185172) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 121510733373595) (lf 140754468831452)) (node (node (lf 55528357437477) (lf 125355600674856) (lf 55528357437477) (lf 55528357437477)) (lf 4228341791) (lf 53332689952801) (lf 3522845)))) (node (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (lf 175925887369248) (lf 6913024067)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (lf 4094042157) (lf 120410416455883) (lf 66527500738601)) (node (node (lf 101715094446217) (lf 1089553) (lf 101715094446217) (lf 101715094446217)) (lf 33538661834789) (lf 6107586579) (lf 62129856946225)) (node (node (lf 12819112095) (lf 11275477032) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 105180088500219139439820828) (lf 3219847))) (node (node (node (lf 1122439) (lf 3473719) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 119860995244116) (lf 100617059360931) (lf 100617059360931)) (lf 1613893) (lf 59930430971941)) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 6241787981) (lf 130307900334283)) (node (node (lf 10404368998033204142098) (lf 15033171973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 120960574849172) (lf 1666398938913718322)) (node (node (lf 123705863938201) (lf 15436226662) (lf 123705863938201) (lf 123705863938201)) (lf 8389107771) (lf 139103053717661) (lf 3227913))) (node (node (node (lf 1286277) (lf 3473729) (lf 1286277) (lf 1286277)) (node (lf 10920940892388331913224) (lf 126458870415456) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1630279) (lf 1062975421309026468)) (node (node (lf 117110136316053) (lf 3359091) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715651750) (lf 8707854109071898132676) (lf 68727060930605)) (node (node (lf 4093878299) (lf 1187975) (lf 4093878299) (lf 4093878299)) (lf 105015642742935) (lf 51133398278171) (lf 68727731888189)) (node (node (lf 11476983971) (lf 125354526933016) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 15101321423) (lf 3195157))) (node (node (node (lf 1302663) (lf 3359055) (lf 1302663) (lf 1302663)) (node (lf 1342104577880981547) (lf 16913350780) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15638077639) (lf 131407143526567)) (node (node (lf 12282159251) (lf 3195259) (lf 12282159251) (lf 12282159251)) (lf 3557187603) (lf 14966972619) (lf 1135037413930401964)) (node (node (lf 12684861589) (lf 15033491552) (lf 12684861589) (lf 12684861589)) (lf 833265998702641304) (lf 120960977551514) (lf 17248936159)) (node (node (lf 88255274378863047984037892) (lf 136350717116456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309487) (lf 6510223393) (lf 3211553))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe960f5865e873b0e741d286c70d920a4414989b712fe2504572808b09fa12ac27f854b004602e43a14ae5880e17bc3c64adf817e0c9256dc183075d2a860a8857a8d831ecc45a43a9844e0d221d2c3a5073a0a4414589b712fe25041d48a670ea6293c0a7815102922b9456a8ac900d615e426e86ca87530e741d283ab15be1b041ce83a507560ea4362874287530e744db894102ee0ea455d829112fe1b2c564878d02962b6a1d2caeb073a2b7c5738581149e1d4c53383a515421dbc3c34aa195d625fc4db839d15be2b9c2c08a4f0ea6299c1d2828b0e6e1ccc4a086cb0ef21d04312862b15921e3c3c68a5d14be298c53283f10806287c54d88ed0f7220e41a580e9017a060403585bd15412bae1ce8adf15ce1604527875314ce1ccc38186bd0e1a298c52f87790f1e299434a8a9b11da1ee445d866f15d3117c2a143a5874a1df435e878c874b0e94360c77d0d821d0a573cadf073a0a445738a4f0ea6299c5758aed15d22bbc3c1877a95df0e74149829115ce293c3a98a6715be2bac57686cb14c61bac52e86d50e6626dc4bf8941075e1e2418c878f0046299434d8a9711de1ebc4588645087e10f428185ef01152bb635e877f0ef12bae3a086c10ef21e0c1d74ae98d961dbc3c483a50e852b9e4db897f15c92b7e1ce8291136e25fc1d18adf14ce1d4c527858115cb17ac2f4808a95bf0e741cd83a3073e0a441ee8a0b14c62b8452f8adf0f1e1d0c362878895c318ac3a14adf94ca0edc39b86950e8e23bc3d7882f064602fc4db897f12821d0c3628ac90f1a02f40d58adb8bda022a56cc6b50e952b4e346874a958b003c0fd8ac495a316bc035439d95a20e74569874107660ed44db897f1282101c2028ad501161b3c56b8a670ea6293c2f4858095a30e74569874107660ed44db897f1282101c202808b094212b45684ad3873a26dc4bf894115b62b543698ad307660ec418b831915b2008a569c97f136e2b6c56a86d30d9a0e744a08ad715a6299c3a98a4f095a022c20287c307692b6e1ce89b712fe250420383b1076a0c5c18c802315a61b4456b8a670ea6293c2f5858095af0f8455d4ad3936e250425784a515a3293c3a98a6707c20f7c03547c3862e0c64011439d936e25fc4a087c302ea0e740a7815115922b54567c6cd0da60adc268806a873b1f0c0ba89b71282293c1ce8753159d1f0e4db897f12821f0c0a880b7063205140a58a4f075a1d4c53384051576022c56884fd09fe152a3ecc43f0a751f0e4db897f12822b243ec814f15c2008c18b83ad0f861b4c2568ad28fb32b6c532894112fe2b2439b8733149e1d4c53387d900460c5c1d683f10f86100c3668a1f0daa1bac5318a5d0d362a5c47688ef0f721ebc41c88b106922b5c32347d995be05540bb817302b6293c3a98a6715b629944a0897f159204b43ec83ad0f862b6436947d988421cdc39a8733136a25f449f830b0efa282c36a86eb14c6297434d8a9711da23bc3dc87af0fb222c4323864503e607ec21f853d1482111402b87c10f361e6400780c5015e03a4571c4670a8d2b7e527875314ce25044bf89b70282101c0d381a315760eb45688317004610dc2a54add817e14ea56dc94112fe2b2456f8317074e008c5708a4f15ba1d4c0d38adb14cd2b864db897f029e12bc56a86d295bf25044bf8ac9136e0eb40d287c30d9a1b4c2688ad900462b740a484ad00d6022c15a82d903d12b7652781550ea605dc533878f0ef52b664db897f09562b4e202808a8f8706944db897f05ba2b4a1ceca4f0ea6299c56889b712fe25041db839d02ea0e841ef83dd00d6282c25284cf09421f0c0a581a7004618cc36687030e1a298c52f8ad914ca2b6e3c7878a95b31cdc39986950e8e23b447787b90f5e22ec417867106422b5e10f81eb03d11f0e527875314ce1cdc4db897f01161c5436686250c561ddc52e878f14c62a1c5328a9711da23bc47887b90f5e1ec441c88bb105e2174190832303f207ec3e189f495a326dc4bf89410da21b3c31886330046052c56a47c3928226dc527875314ce298455d897f02aa02dc56887c30d9e2b5638a8ad38e26022a3e1c0bf096e26dc4bf89b5127e133c25084cd01161c5416f82e10a7a0da420b841f1482287c1fd81630192015c0dd87c312021ffa568c0bf096e1cdc39989b712fe26d44be893f043e2b4426784a1099a022c15d823b0472297c50f8671069214f438283fb148201dc06587cf8f9e1e7e02b879f0f852b4639986d10d9e18ac381867114bd2b3e55d8a66959b1e640074acb8c6212bc3684ac98c6218cc0114ac7801e2b1602b879911fa1f02561c349158323b455fc91110712af634d864695771bcc378806a957312b455bc5e90af12ad63a08a9895671b5c558c3cd0ec92abe237854288cb1194556c4a908792aae115822d1553003c03b879d12021f3a553c7cf00ed2a963b18aa38f622422550ca65148226dc4bf855113ba03cc2a3854508d617942f78783149e022c28b82d305220da45188a1f06021d5c39f8a9711be24444764a9f886a10cc3654a9d81f2151a54dc6950e8d2a6611e8686952f1a6c3a34a9581b214ea549c20f061e0cb401184530a752a4606f853a951f037c19c4a8d842a1972545ca0f0d2a284a544ca450d2a2922543ca8714de29dc3478a80950f2a1c534869514d92a1e348869b14e9) (ReplayFast.packedGroup 6 0x2f560dc841e8f9f1f3c03b4bd385460a7420f4bd185f20d2a5e7c1b307f610725e6c37904f12f2e063832297930ee420c4acd85f60ee419047c18f82015a552caa511e11e6e3cd8acc978f1a6c4e34bc5879a1d9a5e1c0c906452f0647e887287d710cc266845c87d30fac03283e8977f02e40814bbd95f212c25ddc099013a184c4db4bb9929225145dbc6230cb92b462d88ad0976b11b43414b7b96f620ba302c605024520de47a87468faf20dc3eb8746976708d41b24bb18bb22ebe235854896e7087c3454b1f856601aa56ac04b024d000e56a89530006248c58f8737005600a43a58b3712560c9441787af0e9a205c1be8b73124d2cde1bd874c963f254c56a87370e6600b40158029166e1a3458f892b064a20bc5d78832963f254c58f8b36975f1ebc3d98817116a19244a789430d461ac44a38baf124d2cde4a9874f12a62b5439b8003124600ac014837b06ea0df4495892f124e0c9441787af102e216c59b4b6f8d1a1abc3548b8a95ab254c56a800312462dbc495874d005600a41ba837d125e249c17c8325105e1ebc40b8b730e952dfe36a872c96f7241c40b4b378056009c4a782ed04aa0d143c78b7f082d2b564a98bb116de24ac074874f0d1a00ac01486af0d522b544a18947043e2dec59b892f116a0d943d982f710660c925d8c00312462dbc49580e9005600a41ba892f05f20c9441887b112122ec43c9893e976315143c785e512ae24ec1e68b38975f00ac013869705da097a5d1cb15115d2dbe001892306f61d3c58fc0e9174624bc58f821f15ab1a3435786a915aa2dba5c5cb8b128d2e8e001892306f61d3c34680e90056009c5bc8b7b0d5e1aa4493825b15ab251c56a894297172cdc4a148518fa6233c4284b838c4a1d0a5bfc3cd12ad1f5e3db88f88f5b01dc3d687d696ef0f141c94b758e821b325b6c2f90649246e1b7874e800703a40018b7712a521be1ee877c800703a40018b1d128e0414015802710de1d2c5d1891b0d1a1ad4357892f124e250c1a2825b15ab2e8459b491b8e9a1d2c5d186b5125e2ebc1bf491582a20ed2437cb7512ae1d4c49d881d8bca1512001c00312a603a45bb481b8f6e2072001c003125e206c5d1481991e6206240dc003125e042c074802b0052206c1f88b6712561e4c5ba893f12ae0f341938545106217943d8893b12122ce240dc02b00522dfc5ba8b671762255a3d1c37304b31ad43a74003923a2454001825907e22b5212cc10b01d22e0c5b6400381d6042c0748915123600ac01480250006244c40d834507e60fe44998b8b163a1e4c5ba8077128e24fc4ab894f0fa21e8c43785470a8a118c23385e50f8624ec3a185890c2e09644938b7912560f341938b5597561d9a12cc02b004e2d54176825915fa19d240dc02b00522c745ba894712ae253c40d892716f22ec649583cd08322e4c193481b8056009c5aa822710352ebe5bc89270e6e00ac0138227069220e43dc881516aa096a59bc02d00562cda5d6c4590cb12eae5518830975318643374ba78c3219d25d2c31108060eba5d1c02d0056009c3a6874b06e61a3435486af124e253c4a3894305da186412f864917432e3440b4b9f8bda2e7638b8786973711bc3414b9985b2022a5cbc45f0cdd2e561b7874c97272e4442d4b6f8056009c34686b516dd2e46483882e971f174c2a24b8d920e22c23f5c8ab0fd52e2e5bb8953122a00945ba879312ae253c49f850b0a8e151422f846f08ce17342f289470f8624ec38287430b12185c3008679162a22825b6cb7712a600ac013874b0d1a1ad44a789271037096c176881b16da10725c4c46f0a912e1e22a8536970b20e4488885897071d2c5bdcb1d16f52e063d888f08fdb23f43f64b7f8f0615125bec8f111e621725bdc9470d6a089c4934b798d6a2d0a5bbc553169e24fa5bac7910f1e24fc2a989528fdf24043f74b738d1a00ac013825f05da253a56ac7890f1617bc56a4b718dae1a3c5884b6f84b6249a5b6c7b310bd2dae47a8ae70ce12da622d806a96cf0c241b7836296cb0efc3b34b638f66206a56acad512952d8639f882d1222237a5afc44f0a6d2d7637b806a96b71d9c5acc8ef16af241c4824b558d2e253a5a9cabf10592d463d788bc969f176c2a24b35966a206a5a6c7030d092d2e2d0857a96931edc41b4b4791de241c417832491230c241b583648f6b1ed44484b4588be151a446c90711192d0e1bc874e96831b044194b3f962a23b259ec8f111e6235a59dc5e50a951e9e3d3813e967316243b34b378c32192259ac8db11e92cce3cd881f04f92cc618a831300452046475881090871ee44214b2f85f62cb6015802906492cae22c849296531bac3bc4b2788de1a1a592c7d1164723ac4374b218b0615a2578caf1105d209628b89368f4f1fcc3d3882504f92c7e184836f06c92c76237854696370bec1e2832096330be41138325162f19d44168b15922222ea589c4d900d52c4630c8646961f060c2e384cf09ba1b42586c7930e992be62678af8960b14145824b0b8e3214140454b0985261b4a583c2370d561a1a582c2dd01152c0e3178022873b0e745304b018d1e1ccc176822703f219c457fc25715fb22ec57dc91110292be6268877695ef0e842bd4af58c521d0a579c8b115e3241c4774aef93ba03245054aed869219c4575c83f15cf236c460497f8642)) (q (ReplayFast.packedGroup 6 0x16402e85cb136e273c21d858312be016c49089c70f2e270c564862502a226ec2c086d70d920ecc1db83ef0eda3104482899b0f5e06e442d8418905f007c0a88bec8f6310ec02e805918ae20bc3c787930f1a171c2e589c3139e10ec2c1895f00ba016c4908c55075a0bdc3e1830b18b6268c36a8701079a114c3b689090f6220c456e832298ab257c49086c50d7a1d0c62d87c2905f315c21d807b00f2016c02c878d105e0eb41d78b0302aa007462a8742960705445818742905f10ec3c689c71396315c2c1831706160c644d1882f0f22273c1e68c611386257c49087c30876160c3868c5b137e1b5454d8b590ed9318603d807900b601644d981550ea60ec45e28297120a1c343d789bf172f23bc54d482f93960c2c4d18319062e257c49087c30e820bdc21d878d0e06271c62b807b00f2017402d8059172e1dbc63085c302aa0ec414b86c70e1a26fc54d88ed11de1ee43d788bb105e318c229865f03d62b741924c639396271c4df869513761864337845f089610f2630c95f12421f0c21d8c5b1385317e074834a98b712bc56583ab0b012e5e4af89210f861d0438189c70876160c02e805b00b2273c2e585c713861c3425789bf0b021a5454d83ab11da23bc56587b90f5e1b5438088bb120a114c3b1843d0e662e5a62bc05b00b21dcc62b830b07dd31662c084af1385315e3b9805b00b20fbc3b983b718b21e4c21d807d00ba01643c68c5b18ae172262dc9cf0b0616844d987530ece24243d888b30e862c0c06c853b087e316c4e14c5d8c4626ea62dc617138e1c3431289bb150e1b5c3224c598ee610ec03e805d00b2171c3c68c578e862c0c00f81510b020ed436384b2960701f403d895f12422c0c564871a98ab1b1414b4c418132025c1bd8c4098a71ccc33a4c518eaa0f143b34b658eaa2d92595c09d012e2caa627c4030f112a9654b86d71549313636b89c6989701e44af81170162040a624c76703f2243c5a48320988f24444694c4386160eba620c0df025530d6552874698632b844df4c1d8132025c57dc0f906ea04a221dc05900ba176c2f285c7136e30d42c1843b13962bec5848c35013a026404b8129025615045ffc53509152fd60118b0306261d0a57dcc350b06176c4db805900ba17942e3843b1396027404b8bf515f62ffc60e8547091603fc1a984590e862c0c35b4c1d80fa0174233846f096230c435b4bff86e22c225fac5db136e160c61a805900ba17942e3843b1396027404c80970926124429a854102462c2257dc5830bb626dc61a805900ba17942e3843b13962bec584c55313352bee2c185db186a016402e85e50b8e10ec4e5868d0e8e23b43dc8839134e027404b895f12422bec2a3848b01d203cc2258023138618cc3a182f70f860d2c1f989aa95f7272c346874711de1ebc41788ed0f7222ec4d385e50132025c03e895f00ba248422f854108ce11bc09184b1017e037c06a89a300460be41918afb0d6630ea57dc9bf0d1a26ec30c866f0e060ee44e189ab0f6718cc584443b8f1e1d2c60f878f0e9617944d985db136e30ac60e89bf0f1e1d2c346874d138e186421d87b3134607e45fa878905da2bec4d38403159a26aa5fac9bf138e173403e807b0f0a2fd438d4bf985f20c825fac9a3049e1e3c1768bf513360dd44d38afb844e0be412b8afb18852fd64d1810503720dfc5fa8321083e0bdc39b873d05f621643a189ab0f721b141da8895025a15b25fac3b707721de44d586bd06220eb23d9c6190c6e1e3c3a5868d0e9a271c59b836f1336269c0dc822705da1ecc3c487030ce222ec3dc885911a6107c5fc88b5876e1b543bc47b38f1e1d341b7807b00f2257c02e805b12420fc45fd840d083a1de4185885b0dfa1d0c3d78633159222c45ff8c3c88771a343c7882d105e1ee43d788bb10b610ec4d18b3706de266c4d381b918460bb4620841c887720cc3d988b5105a1ee445d86190f1e027404b81f9186e192436a843f1386122c21d845f17e91f6605f87d8988b0fc461f872a988720e445d83490ce231061f88c3f8e061e2261ec0d9067530ee1c080df070930e66068742986f07e45884c3580ba01642ed85e50b8530ce36283b49863270c03d805b0dd61894368874306220c4c14a4c2f88de26fa592c463164a01da616c54d139530ae04e8097185311bc3548490984f153c4cd4c2581920c92611c68d0d5e1ad44dd899f0c3230861138670983f1ad44cf4b51844e1cfc3388b5111c120f6479883c983b1abc4dd4c1b91e622fa60cc6a90e95305e31586ca982b02fc2994c1381f204a2608c05b1242076c10c4c0f8c4a270a606c01d003e18d2605c439086a1232604cac913852c0e4af89210c5a2c0a603c6230e8530161db87669807089c600c2ed04b92ffe0f586d500b6248437589c71376086c32383790d36272a5fec3b9135510ee03d805b0f121e1c3bc877708760e6c14a81e50aeb079c3a1443b80fa017436786cd0aea10ec2584bfb80f601e41ee8b9508192fe61bc899f17ef0bb43954bf58e0619ba5f9caf30c8d2fc6121868a97df16943bd4bed89661602430c6350e851ede3db886097d70c041a54aa3954622ca5f4c36f06120cd25f3c7030ce12f962c1853c97c7094420b4be187e60d2a5efc43f0a792f7636a877c97b72b041a54bd9861a0c3c0114bd7876e0cd23cec9010f39) (q (ReplayFast.packedGroup 6 0x1ab43a74cd18456188433845138a26183a667c2930759333618583ac999707ac1904adf95be04aa664c4670a85331e2f2878c998b10fc22f85090915311e36b8cbe9177311c45d47518d6a1d42661c4710a853306255843c997f1cac65ec76519772d5c46a4cb9876a0eb40ba8ace8df71b5439846f98df201a437d4cb78c8e192c30d8446996b08f41b04cb38d3a2fda658c24306d132be03380650df932b62bd8579056e05d457c806a995711b43434ca9835a1512653c401160932965788320994716fc2de806a84cb16e42dd806a84c7099413184929943019c03483e6993b0dd407c8c9d0252327e2408546993b05e40e181a10a89326e3488747167e19d264cc339066a05fc0724c97877e28da64ac0350cb9324e1808c9187e60d22647c2f70e852386470873e991b082432d4c8b835215125ccc0431731223e201888e991300c401a853a990f0bec17c8a18990b102c2f7878a98ff07e463f8c3698bf007c0108c5e990718645394c819742096a3e6c8fd0f9931fe5a0832098fb10cc2594ba38cde2e8c3224c7b806200d429e4c558f2e1e1a620c2fb06412f66201836897771e3c3c34b038daa2b26176873091671a3c322488f86220da241cc92112be2f623e1c8f3111d1ec655186468f5f23cc45945c99072272c3d785c9087601ec03c892112be15142a1878f0f161d341ab840d15921d0c1d387b10f852b2603d87af1072272c3c785c908761e2c2a2874d06ae01e403e8787081a150c3a5867d0e822c0c38d86c30b011fa647987e88f6310dc2c047af9592269c4e7843b0b0615140748c4113461ebc3d889ab0eaa0fcc59847b18b9210ec2a1892112be1f0c21b8581074e1ec23d7c5c91072272c564843b0a8a2eec620892112be315407987ae98ab151404d809700f601e402d892112be01f402e8103016214ec2a2801d0a861d0c63786250c560874126847b04e60dfc3a74c418b922eec41c89cb08761514564807b00f2257c03e805d1882040c5df80b70e8631bc2c086c30f1a1e1c62a840c98f31b242c04bbb887620e44e5809d0132016402e85cb0f26184a598c2f918e22f12564c839139610ec56485f10f262eea564c839139610ec02c892112be01742e585450a86307407f8ac901c614ec2188b310f5d2b262e4843b1072272c2a1807900b224844af807d00ba2e541848c550e86054c564843917d931d663489ba98e3242441e834a9083218c42048399072271a637c01f016e2fb2630c62b1735315e31589c28f6310ec3d8878a985f01e402c8bf58176054a598c92112be2cc2549c3090e8520e621d892112be160c54988390a8a03fc5fa89bf185e268c18487ae985f151407f89cf1242257c54d88ef120e241462889c313562b24604c3110e852fd641c843b0a8a03fc2a1892112be11d45fa4839887620e462b48c19242257c5ec87429073269c60480e91526273c617843b0b06150c3a388ed1182244438188390f1a1e1c1f8834b060231544d548c188be269c03c895f11de23d448388db120a230433786770e66185c30c821f044e26ec4cf8c61177e1d0a630c09b012e31841bb8bc5134531863598276981310ec2a24a938b9216942d589b711e315344d747af98121d0a2e4c43b013a026402c805d0f5e170c63085c8915323cc47887468f5f10ec62b843b152626ec63788a91396271c2a1845f0a8a1a6c490895f0c322a6c47a88db118219bc381878d0f0e270c3b987af06b603fc564874298bf0c6c3a14bfb87ba103245fcc5f0a8922a663785b5136e2a4c21d8c710f0e1e2c3a6874b115226fc4e3870307e2016c02c8c790daa1de41db8bfb07ce31d4201885d134e23cc45f8c2298f326fc4e3874b0d1a26ec35a899f18f223cc46b8bf698f31ad44cf868d116622fc61b89a3172a308c4d34c7781d2151263ac419082e06e4176899b06fa267a639cc1d133531c63c78c6f8876027404c805900ba171c3098c6f0f26272a637ca931376273c2c189b30ea62a944e34a938876027404c805900ba160c54989cf0b8e1724309879318aa272c4d58c6718db2d94635cb590e8d31a63578b2a98cf1a345954c2f813a025c3468695185e1242549ca930ede10ec04e8099012e0164490895f00ba31842e184590916116423385450a7602c4011862915ea076c32f4c6588ea150a549ca9308761e1a631c8db11b12a4e631843b013a026404b807b00b201f402e8a930ede1bac309871b0b861164352849298c701ec03e86250c461c6a549c43b013a026402c805d1526170c630c7910c2530461878742952724844af84590e86196432f8a930d66304262cc73b06911f463e88076916302fc074812090e723f4439849c91531c344e147b9915622a23d7c9a707e210ec62c88ed11de1ee43d7883911621514074834b05ee1cec17c87431346318429d833b087e07ac32989bb0d361922630c07912be037c06c810298ab10ec2c1805d00b2273c62a89b30b8e1d4c3c989cb138e2a944dd8c5911de1ebc4828bc51386268c62ec62518b70c2c3a14c599536315e55789be98ab273c3d88c550f26272c4e38c5718b224143d788ef15362a5c62e89be98b31d0421d858312be24844e18ac90c4a05444dd85810dae1b243b683b70765315e21d895f1242315a62ac7b10876257c4908c5518af1d0c3e183a718b131563d883f10e82) (ReplayFast.packedGroup 6 0x1b3436884530a022ef26bec6250dd61ddc3bc865909b235ee0c185c29af30bb420b4d778c461a8c3414d75819e1e943f14d7386ea1d326b8c13b158d35be3f087c4936726cc00d80170032222a6b6c2ed11f921ce224887310c935ae42083489ad318645298d678e1a295243bc8770939359618982489ac71864440487590ea127248cc3b91231358618083489abf0a143674d5d8a7610c42a34d5b8bda17bc00d4d5989f2140c2484d579a8a10e42a34d5587e60efc20b4d53852632e26a8c50d0a161f3a6a7ca3707e60e4a6a6c1a702a9352e16b82db03d10906120868a9a931b4c48082949a8f1d5451b4d45808a01042a34d43837218026a0c9e51592274269fc75314a934f6530858914a934a66948a7a992b00cc64a4d3b806600c419c4d398c6634de18687429a6b18c43a14d338896122a698c62d0d0534be34e86a114dd34b6186874303ba0cd2695c337067a0c3410d4d298dae29aa693c01100260c6a68fca5d0aa6277a66fca5d0b12294263fc02103ca12c436949979326171c29b49938a76060429b498f81fe0d8a4c5c7530eaa28ba4c3c433089e25ba4c1c75518a21d8c36b8a0c92f70f143aa86d712c62eac3b24977806600c419e4973808a010c345496f8d96240438048ff83b223fa4b5c6a10e8d259e31286cd0cb6079447f496383f22c6a4afc68f13f1256619c83370566086a49ec6a90e9d246617d81f9064124461f98416920f189422984af0879240636582ad0da523fe154821891fb0c041f98227069223ee5c2841691e707dc58848d98c02236439848eb85f2347a474c69318fd008e4a8802291cb24e447248e39262238a470c95911c1237e4aa88de919f253446748ab925a22aa44fc925113d226e4a4889a9133251444c48979252225a44ac9351129222e49e888a8117248404548579242215a01fc02f007d239e0198cde809b00bc0264049811e00dc024408b9232022a00dc01b0115006600c808a802f005c0454023931e008a472c9770045238e4b7802291c3265c01148df9326008a467c98b004522ae4b58022913f258c011489b930e008a44cc9830045225e4b38022912b25cc011488b92f6008a42bc95f00450206040802280ff01fc0114045808a008a021c043004500fe01f80228107020c01140418082008a02bc85700ad003e42b800e90ab215c42a481390ae204a03bc89f00ed1ea644f87a88f8f233c3e347ab919e1eaa3d2c8cf0f491e8647587a0901323ac40447e791d61f9a3f0c8eb0fc11efe47587be8eb324043ac48899202226a43ac90110e920864808820900f240440347df92021f7a43dc8fd10f5148647e8520909f23f4427481f91fa207a406c8fd10191fee47987fa9103241c47044c9920e13220eac90703a902be48380ae90ff241c44b4845920e21123fcc9110ff11f6e48887da90c7244444a419990c606620b7c86302dd2126431884889e722ac27947d391561f4a3e5c8ab0f9521f645588988eb323fc3ac487b91f61d6239fc8e90e7d200e473873e8ff7238c39f47f991be1cfa3fbc8e50e7d148644485208feb222c29044f3910213ca3edc87f09e5132643d84c88fab21f426441d5900607520ccc7fb03311f4e3fc819882df1fdc0b747cb8fea05ba057c7db015d01de3ea80768f8f1f4c03b40578f96015a3e2c7c500ad1eae3e38056801f1eac00747a98f52003a3d2c7a5001d1e863d0800e9a4b1a544e389510d1a1a644fe821508b21974313898f0c52008c06c853d0e820cec0c18661056e13740354ba38c322e8a555c03b155530e605d8c388f3300ac3cc4c9b8c32326a681c6251a05348e1be8750994f01146534cb1862632c261bc693186d2c2e0228b0a81df00e407742ef81260bba0ddc0910375033e01480ce840300ac10041fd805607f2101c02b040507fe01581fe846300ec118422f807608ba231c03d08c511260168448888f00b4223450f812a143a583c62f160d01260138048819b00a40664d218d5e1d3a66fc2a919bd2efe0208bbe8a2b027428a40e38062038a072c03101c9039e01880e685eb026c17a41c1813207020e2c0990389013601f804c960b011458241038082040a125c0430495091e021824685e7026c17941c38132070a126c04304990926021824888bb00d422e421d8066087210dc03304350866019821899c300c46704c7d899a31f21f5c03507d51e6630c861f0c42003c0ff879911fa201268fc73b060607f43234d1d862232d268dc1b9083134660c185cb1a2f01a41f74d15895a15e2689c4770d15344625686ca9a1f12b4315870f0d95343623585429a1703a42a44d09809604aa683c5070a0a152a682c6bd0cb520c647988309a071bb436584cd0cb1241648288ee9a032aec3bc4cff85160eb23e6c7cd00ed33f6156829699f7176c3c545998b3233e61ea876699ef0b34165834899eb031c1ea832299e705ac1914cf197ba1cc23e4c057113e1f2246dc589147d236646c88db114d32f665e872899df087c074834c99db1ac43a74ceb8c32290a428c85100ed1e763ce800e90d7227c4354ce988be15225bacb75075921a6475886899cf0a441d64ce5876e0eb2671c0bf0645219e480886699c302cc0b980e699bf076410e4cdd8096048266dc5830ef933660f081df0759335e3a985890ec5241648389050ec93356381878c99a7)))) (q (q (ReplayFast.packedGroup 6 0xbdc35786b50d521d344a288971136008c0fc8eef117230dc36a8779076e0ca419089311066089c5b18f0185da095a777cc8912720bdc40d8b49064a0324492837512620bb4764c22704ad2c5e17b80150026004458b86af0d6a1aa44a288971136008c36b8ec89bb700c40178dda962f1d0464a8945191224e417b8035005e00540098011091e124c3a5874f08be11bc44d86191dde0324492837d06ea225c49881f90d260f341138b1706413bbe30c8c8912720bdc00a801300223bbc44b81f90d260c9458c883111c624241888353126a151462886071e013bbe644893905ee0054009801106fa0dcc1e683231062242477785830b1a164c44589410ba615ec74f8b8e9e03164c4a04eff835e183a629c22718a5244617689109dfb1aa44a44efb83f21a741768eb510ba105a194c32900c2017c18883e69df304ac093819d03853bde01a802f00c638c62478e3109253bd63758e469de71b5c0114ef1888a110c5634eef8e8200d400a8013002200cc5b28895061622ac1e6876d0daa197c01186d712893bb636a86d70cbe2512775c7f912053ba627f857e9a4f349c1948ee09dcf06942064ee58bb63b8e4a08c890a9e24e2770c78f0e993b7e0d081c29dbb1b8c1e7876c9db71bbc376806a9db30dec76bc0df066d3b561f183e500d52c4e3bc877707c60f945894b1f8ef21ddc32d8183163d3b4e1a58ed190821cfa767c2b302ea0fba766c3af05560ed2765c2f91d930f344744ec7877e35b2762c729167a1d1a67ecc4307660b5467e4ec3842a196a760c2ed0d421cba75fc3cd03f23ad275ec743016a0c5c0224ebb99663ae65c688d4836b0f440da841e9d6f0d2c74d83fb0f99221e3b2876307a20f3c25f88869d6b1ebc41886471d671cec1904eb188060eb2757c4b9088d0e761ce8757146139b673686449d5b1d541ce8a309d57187417e87fa958b07cc5624ea987a61b8c3b24ea78c3a0bf44404ea586de0d82751c5830a6d3a862f687170f193a7e0d181029d3b18b431788ce832f13bc0cb8aa69d370d2c164834c9d33030417f832296d314e429d818316d135263a08d489d2f1a7c3a34e958032006c0204e93968237ba748c0bf0a7a291a747c5170ad93a3605880e29d1723bc3a34e899bc60e42578caf106453a1e34d89f69d0b174c6c74e83839e07fa740c6d70e5139fe296832291931f244644e7d9206218c2b448499092243a73dc6a112d62cd412e4e79827604d40674e778f2a360273ac0bf1cd139ce15b83e69ce3168429c4e6f8bba17646d74e6d8d821fda12dc1f904b539ae04a80930e5d2d7637a8b5c9ccf371c0fc89b88c2b18943758033006a197a21dce670132027421d86149cd316d429c4e67813202743094e658f760122443c50f00ae221a731c4450db2369a708c6231c2139862da8dd89cbf24645284e5d8b42376270dc3131c35396e1e38e598dbe1d9272bc1b9083939562a68a0692cf18ac37586a512cd394e2a98a0a9bef1a946fb42e58f3e06cc1728aa69ca316ac29b4e4f8372033a726c7b71159392e05f853c9c9302840774e478d5e196a5d5cbab18a139165d583229c87153c4d64e41817e37e271fc0951aa1232646486e49c7b1a8c3a74e3b824e04a40bc81c29c730dd43a74e3786ea24f271ac86d08c538ce1dc8d789c6313dc28a4e2f88be10f2716c5391c3215ea715c7e1019d38a632f88ff0da138762c58e1c9c4f0ee468d4e258626388e31987429c43386429c4e1f86262bd270ec1350ad9386e11f83609c3305cc05980e29c2f1a6411387471582358270acaaf14a5384e1dc839287870bec1e14e118d4a2e6a707c54d14b133ce375877c87870f0c6794e0d8dd6197a6dcc2fb1b71382e37188f29c13154c4e94e078d32089c702cac30e8d380e5ab8b649c030efc68d4dff9346005c00d80191155259e4b387429bfb35cc4ee48db8b26236a6fdcc511bf3160c29c4df78c462eb26fac17d025537ce346865a92b7127443c805712b6003a6f8c3751a4137be30c86930c9109f6163827c9bdb1fbc09f489d8b3e1eac44e4deb817e37726f4c5831bb1379e00c88969bcb006446f4d6f9ade033a6f1c1cb053609f26f0c6250cbd377e22c86609bbb116429d4ddb81f2049a6ecc4590a6d310662083c11baf07b45634dd588a614da6e9c54f13a5374630e861b0f39373e2a789e88a33146428d879c9b9b189432d4dcb83be0a526dcc3b91b7137263fc88af0c8d371e047809304bd10a621488809b8b0edc09683929b870edc3bd4c7398e6269a6e0c097013204ac4cd4dbf825a15ea6dec65f0c4a25326ddc50d0c0136e60648d1b1b6f2e4c1914db58c660a243664db3877206cc20c4db181960c8a6d7c01b002e010a6d6c6250dde197a6d5c6d90a1a1ca26d4c7df019d1f5e0fc869f0fae31026d3c1f90c95369641883231b4702fc29c4cad8ef632b43bb4da18b5614e26cfcd8114b936762a68a3e87830bec1e04d9b8a9e276a5a9cb531231366628c851b0f35365e28f87a08dcf1b9c02b88ca9b2b03e458e4d93937a26143e74d9183f21f665c68b910c921f641924d8f81f215126c6c51d1101362e11282211551362632e8659056a08626c3c0f906c50f061e08d8583ea0c826c1c2ed17a92ef63758bbd19461dda6c0c6af0e9535fe28f851d02722aa25dec6f70c4a1de415982ab0cbe) (q (ReplayFast.packedGroup 6 0x318c49883fb07f20fc448f8917004a1d943b687331e82160c3c688cf18f61c0c38689391d8a1cac44d859d0b360bac337879f09ca2a9a77bcf1b1a993b4e3c98f3c9a9b022c496832900620054009801100663b4c41e884110ba23e46d98d4d12a92396472889e9da7005400980111da621745c08ef711be36ce045892d065200c400a8013002200cc19c8f29124a0ddc44b87470d3e36cc4a24ef792620d241a580e9011624b41948031002a004c008803306720de444b8227163a2522771c58d0ea61d9a769c9310696022c4968329006200cc19d83b71e093616045892d065200c400a8013002200cc6a6c33906760de41db8897082e0bb44a84b6b879236121a3c3c90642046614e841681173b8c4928119011603dc02f8031005e048c76f854481170ca477189250232017c0e18743006a00c401781230a7603a449c8011002a004c1a385e511162dac30b85ed0116017c6a6893106523b4c44a8f2512993b4e17c83f30eae3b4a490c29107690d1e1a389211dee25543c78bbb0f163c2658285429def322449c81191ded39fe3e28be3901207fa1a3c11900be070c18e8061002a004c00888e107de3c3408c89411dc62494018802f002a004c0088f09024603a478583cd1dc6249449882f9002a004c008837d112e0d2c41e885d1af2008a0dec2f91212243c418883d0f6e0c845f183468233018402f831d02320fbc2ed8ee3124a06f473f8f0d92620ca40308015002600441f883f3112a0eb478e878c837b00c401781bd01ee048a73fc011002a004c2ed811911c20f34771892512620be44908e7f0ea6222c5c7854301d203dc1a5883b107a21045ab8b9110ba23e419184171e1a1db47908787160a33ea790c015002600443c988df00461c8c3a34e7f92620be40088013002a046447083cd169e03a41a58b311076160c5c88c7b1cfe24e277ac85b16ae2f126b5c73f044e35aa772c74711da2afc45f460b85a61b3208ccee3124a004400a801312620be42ed87910f0e1e2c79e82dd0c16237c7728ef5023203dc79986129deb2484018802f024615240de8b049dcb24c416e8ee3124a004400a801305f200c401781271dca03a4045834b0e2e008c420889b11f22a6a305c015002600440198b0d06fa225c30586171e42251477a88ce9e7b24c4194805f002a004c00883f107e61e2c3c488950bbe17842ea8f3c9e830ca402f8015002600442ef85e10baa3534045888b0eae233c44a8f25852210141da460b8f261d2c34687870e06182c7924dd783ea375a6d8c3cb1b612f261f98bc89e3b0b5c0458713052d3b8e00a801300223b8c78e4f2999123ca279fc0e9169d3cce27d808a9dc73ccc7714f3d9a9a022c16b83b49e7700540098011076e0f3447087950ef53cce08287931e653ce64a88f378dae1db2799c31d1e653cd6082831d0f2a3cce3a6874b0d6a0dfa798ce450ec93cbe123868a9b6700d4019868d0d3236ca796c0a3027939661e98e589e233c444a04f2b8cc21bfc312865c90971eac4254f298aa224e2793c013002200546934f2598322522787c59b0ec53c3600a80130022160c2968f0e97731a3401a80330d361a545dc4db3976e2522602cc05067533de3a38c958ff223b25b5c0150026004428b8c9495db089c5b5896a8c17089c576432986523c32302c3f10b9a1e321d3c3f71b650ca600a8013002233dc471860506220c241d3806100be00c40178329124a03e42a283e70246182c3bd4605802200540098cf711c600c40178329124a03e430285449e0b3c1420c4f17883a059420b4f038f221e1a67bcf1705ee3c0c4768abf117e3c5c1d383f119ee1e2a790c0150026004430c88cf0e1a252278bc5db1e1933de3c88f0c992b1794445453185ce33dc39543a79e1a0054009801111c23c8444a830b11563c0c4778b9116ae2e3478b8c9505ee1d0401a8033191224e479287330ea6222c46785d5079a0c8c3b685310b0619142bd8579128a0e9c32f86bb0f193c960088015002623847908895061622ac78188ef16ae3c5c5584f238baa1e2a790cf2112122e047814f218eaa3c5c78fc3bf0ec90ca600a801300220ca478ec8df11cb00d4018855111c93c6e1f88cfa992b0054009801100460ca446f87410d1a1a6c64a4f19818a0c8a78bc0150026004401187411ddb00d40198eec9e070054009801100460ca446f87410e8e2a5c7814f0d9e1a250278ac1fb07920c82786c0150026004478648e58a762392789c2910d993c4600a80130022160c2c98f0f98f62392786c3291e17237c2a68d269e0b06bc0748031005e042c09189249e071a3464acc9512893bf63de80489def15344a04eef8d3e07e45f9cbf30e8d3b96018802f037a06a40904d279912239258bc6b51e0925de6cc8935900a07f2194c329125a0c2449a89770616017c0308d2707d924d658b8efd065224b400a801300220de444b8b170e921a341848931061624d41f9837b113e0bdc1138349107e2b9c35789450c3219c43818ee50f0d2c5e3a58793191224e4194892d002a004c008837b1dde227a194c0150026004458b88e106521e5478189251e121d2477b4f0980be00c40178ef89e0f186c30e879a9e0b0184017803304ea09e416782f29e07322449c80110026005458b88e106521e54777c54f12810ca63a5868d0022004c00a8b1711c2) (ReplayFast.packedGroup 6 0x16c249848b0d1a1d2435a867b0872267c4df878f0f26273c4db85931e8a216c46a8ac90a1a270c319885704360094360890b0eda00c43264025813e267c4dd87410c2e2574046891d0c8e191461b81ef0886268c3d0802512b222141e880d31c1a266a7a2c7410c2e2e345ab8647186e1db40f5864c9df710d422e4c1f981e26ec08686d70f1e273a326cbd71345043608689c688771b044858762821b303c32689cf087626dc3a6874b0d1a26ec36b8c1f13460de41bd836f133e266c4d382ed0d5226fc61182270e061e241f88e5710ba216455f8819069e043412e4c1f937619344e7874b0d1a307c36b861703f2191c45c86c11692242c1e68ab10e6e0c82611c9bb137e0de41b7899f134e32cc45d8c228c9b1d343a585c900f601e402d805d0ef61ddc32686fd0d721e2477d836f17f53bee2e4877b0eee016c02e874b0c9a1bf435c878907e226ec36a83b700f601e403e8dff1df6307a677c74711da2afc4778b9105f2026c04c8097113e0c8c0f580bf04e633bc0914f438c1e26da7a0c0df0a713cf61df8a18999b0f746664f3b86ca01841b14f3985261b42793c339066a05fc7934f3386160cd4795c3d907b601aa794c30d0c520ce419a865b0cba05fc26d8f27856e01aa790c7ad11a13c7618b831911c53c6e1bc837b00993c46176896b167a1caa786c6290cbd3c2e26e818300d5365e28e8d969e0b0c2c76b4ef787be1de2774cabb07ca1dea76dc23b0d093b564d38019002e006c4714ebd8c4e18a44714e95861a0c3c02f4e6f947a3244515464b805a00ac3254ddb81160c0c3d04dc38c763aca6d9c0d901c205526d7cee90af5355e17c83489aa727ac5078a03142635b45024d458eae2202589c2eb0f9d00460088b129a03004476a4cb9802239ba656c0111d292d760088b5c994b004476d4ca38022340258fc011163d2da60088b689933004475e4c7b802232b25ffc0111b5d2ef60088bbc977300446a940818022020203fc01100fd010600880408107004404140438022010a022c011008925ce0088972962f00446ab4ad78022328a132c01104c92b460088cb8959f004464c4ac780222b42035c01100d52b160088ace9577004455d494980222b5a4a2cdc30645250635689be925b060c0bb83b085e7133425842af855e0bca494c17502a5249636b8b10923f06045ff85c2922f0aa414a48e582ee055244fc2f9194a1d1a304c33706760de410d43298a2a122a02fc0111a8900d6315868a80671e443bb4031879a1db2017c44508862b12012cb1111e607bc563401583e60bf4192401382020d8a008c05f002a004c0088025125a00bc1b7836d11ca237a017c329004b017c01a8031005e005400980111e4e009446f85510a9a24944a080f9024600cc4a4846f0a92182424540338066251400a80130022009446f8f270aa2249402f8ddb06e2225c34f81f90e8e23bc5c68c7b0a5e37ba012cf2700be227c4a0802512520dcc58b489f80be153c4928375177100965868033128a07e4793805f002a004c0088375113e03246d9889b18f61a4c40b885b004a30dc36a891700460bb412f8111083d245e00a801300220edc1e688e10f2a1de2012c033128a247c48b8025116e22e43da8b49064a0c9c6a6873d05fe0bf41e58f3b0b063bc42994bab97562c6a776c62b0e223c4a769c70d0f1138361768cb315922f546f0c4e70a1d36f63b287330c8d36ce3548035005e11bc2474d858f2a1d2a6a6c3c903f60c9a428c85107f9066609c83f703310ba617481f704ad31ee019894503f22e345c88c371bde0c9c19282a7079631ea69dc3b905f623a263dc033128a247c01284c5088631ec3e04c8982020da2305c60b04910ca6194892c8c170b6c3054c7b922e009417f82fd0f351236284848c980b117c64d4bb99bb6017a194c3291a75255638985e90f19185616882f280671854019406185b20922019c035006601846de406385da0f3465f406180c20ca4326874280c3018401a806300663caa4a8c4170eca25365ab885a920b24143a34939843e0da2164c2c9057e105a30ac615129924c63128e0c81170c1428d888080bf2544644801100260054045892d12620c0444a8d4d11c230142c18c7b1272164c4a089550b1a222c6f083b700be175476988df1b6623e43db8bb91b093b4e3c98b370f16184420381c09b0b00440098015011624b44988301112a353447087370eca1b542ea803500c600cc6c28419128a06bc32f860f0c4a15e427a84b29bc3022c4968329006200cc19d4d858022004c00a808b125a24c418088951a9a238439b87650dae25426a6c329006200cc693c3dd0675301600a80130022349c6448737011624b41948031006635346028955928224244878b810f6e36cc4aa8ed31b09353600880150026022c4968329006200cc7828c890e6e022c4968329006200cc6024c89811624b44988329006a00c400a8013002200cc6a683f3112a3bb419d83b707ba23847888c890eda3bdc36a89451bc2233a644ceed011624b4008801500260ca40188033191224e44a08f05867224245c08db312aa0dec2a7889e9def0edc79c4eed9a9a004400a80131dee1e44470802317730054009801117721b5c77688cf0c4a25125dcc0150026004476988df1b6623bc5ab88f515ce022c4968329006200cc19d83b71772))) (q (ReplayFast.packedGroup 6 0x23b455f88ef1722271c2e489251336026404b807b00f201f413089ab1932269c18083f306920d2c0748223133e0ddc6ff83b9064602fc0914223934e23e43db88f518c63d544db895d011a247448882ed04460edc1dd83bd179e1df46a88b02993324944cd807b00f201f41b683711bfe24644cf426193962f1c3a388f516c6271c492899b00f601e403e8261134e0db41b88311080637fc4cf81f905da095c10f80f906d109861c489cb178e25143a388f90f6e23d45b18c63138e1724492899b1eaa26dc4ae808d04c2268c1bb83dd133e1df417686d50e621cac273850d179e32647bf87cd044e1eec024825c993325144e382ed11f21edc47a8b630eb62f1c046891d07f2088c20b8f1705d2212e42583d684c3272c1308f49135d098617c89cb178e1d1c4778b910b9224944cd8261076e3d8429c4261928a0cfc18e838105f2272c5e3874711da2afc47a8c6311de2e344e385c9124a266c7aa89b712ba24743be86d50a62326410f82611aae33bc1fd83c90796103c71f8730993325142e4877d00b6017431b86fd0daa17245e380250a6e14e421f86450c3226fc386868b08ea32624a2c9451eaa1e5a7a5c9cb124a392e725899a97f70a4c3664bc7978e272a4a2c9cb178e272c492899b128a2fec725cf55136e15342e48f41135d368e06f833a97f73d544db89cf189a01ec03c807d1bfe0f343a388ef171a2d5c5c88ab100621ccc39b85830b26191419189af087e392a41bc6c1106d25164e5807d00f601e45fd8dff128a267c0fc85c900b601643bd83b7113e269c7a583e6928b01f403d807917f637fc2e489251336368c1b889a705f21d1c4778b91128a3d247bc494580fa01ec03c8dff0b9202fc4a24da397f617246d18f8b0b92009402d80590ef630241f34f8d846a0d827c5c0bf00fa01ec03c8dff134e0be43a388ef172225126e0c01d01cd368e4928dc0983f026404b812a97f7271c2e4892513361ddc3bd86d5076e2fec60f899e98970fcc5f54c1f86ee3d544db80990a9a342406f89ae97f71d1c17688f511f2318c3db8c44924b368c5fd89cf189a3d544db89250d82154c4e585c91216153c4d785370e9614e43a6847b0a86151c60f85e518961d8c7a5898a9d971b5c7654bfb9eaa26dc2a989cb1f162fec4e34f8b9b463d544db89250aa6272c45c85c90ef60edc5a4807b00f201f46ff8f8d03f23e2c4cf4f8d804a323c1904f8b924a22e45a48da30e9a0dcc4d382f9064602fc0648f798a7226ba6d1cf55136e368c3c78f789b472494360890b11722d247aa89b700f601e403e89cf0b92271c36b8f8b1bfe2acc1e687370a9e0c8c6d189ae9f1700947bb8742924b24944e34f779eaa26dc0dc830b061226ac4d38755077e0fcc32687649183009425788c09ed3106420f82c105dd308e1df88fc924b3d547b489bf0d1e3ddc4e786d7124a18643228c230f2e10fc012809d012e122c24984670d6a267c0fc88c11345308e7aa89b71ef23da44df8f77139e1b5c347892503d601ec03c807d184637fc61b8f8b133d308e7b489bf0c323ddc4e786d70d1e191421f8f55136e18dc04e80971f12267c176874d06de269c11384930916308c22f87030cea1e2446283f10f6e395a7bbcf69137e1a3c2e48f7713961e3c3bb8bfb0daa3da44df807b00f201f46ff8c371622267c0f58f8b8e9a3e2c04d80970d6a09ca7c5c2610e952fee7aa89b7037217243c787770ef60edc36a807b00f20f744d58b95134e2fec1f9878908321c0c42f8c631966267c7c4c3790ea13e1600e8f889ed33d544db8f851ed13e260eb8ace9f0f0be41a64f859f0a3ddc4e54f858c6e1724012809d012e01ec02d805d0d521d2c24984910f1e112c38089c30e1a1b343428dcb193214e27c1c78f0e953e0630e81c90c8d3dfe4ae808d1efb3c843854f7b80f601e403e8309062237fc48c89aa9ef3154c4e54f779eaa154c4db4f75971a19127b9c01f01c53dc65c883269edf3d544db85531b2a266a7b6c36d06693dae30c86709d4b0c247524f698a9e26ba7b3c6db0f813d267aa8f489ecb3d542a789b69ec71aac126826e874b1b541d24f61817e0c8c06f89a29ebf0f347aec2f90645261e22989869eb70f442ce87669eb31edc20f4b1385ce2c4a7abc6df05d61caa6b2c3631aca0d9a7aac09d013217247a9c5db0c1d3d4606483269e3f1d5478f4f4f895e15e254cc6a71531311662284169e9b0bb420f4bdd87ba2f727a5c3111e871d0c012cf43004a176c4db4c0f867202c45674025804a272c60788f09e8700944e58c0f135e172404e80991e853d262a689b69e8715347a142a18542105a7a3c7910ef5303e2e48efb086a14e44e1863310ae02c460785469e8b0da41308362981f303c4dd807d00f601e42e485391df610d44e1863310ae03646ff8617004a272c31589bf0d2210fc3a388ef171a19240fc899f00b6087404d809708be11ec64d821f04e53bee2e485369c1b05441d94c57879a0c8a60fc07b00f201f42f285db136616244db4b2b965623c221dc6d708761912086c7b71b05009662b85c9004a26bc29b8435181e26ec4e38539017e10fc086861700f601e403e89bf0d1e270c319885701b237fc3c789cf0dae0f3432288b90d822d2448583230e6e2aca326c94d083100964e38c1f00ba148c6078efb137604343a0809d012e) (q (ReplayFast.packedGroup 6 0x5c00d801912e501f60128b9880f700645ff40259eaa26dc04689bb004a1abc4e585c911e101e610c865e80b70bb45c8885b17a900967aa89b7004a272c0468b2b1375009604689bb004a273c02cc78f1b01009603e807b00f222c46ff808d13763d544db802500b20f3436a88e70cb619644d781eb087e164c7b28907134e0be45fc882d106a20c455f87b5121215343b389cb0e6a14cc05f805a920f016436a88e7135e3d944cd8f55136e307461648e7811a26ec0128bac8b9317240468dd9137522c604689bb1eaa26dc45889cb18d226bc2a7899b11830dec69048b19eaa26dc2a98e4a90af00741078ace8ed70f345fc43998b122d92195c3170e8506f6188840306c1039e18480f906da0d9204cc01d01c5025e1848acf181e007479d405980b23d0a02dc99b0132025c091812b18e603a41be8c2b069a267c11389be80b3016c4d78f55136e0164616409b8eaa0f14798405985ee016c4d78f55136e164c03d807900fa016405a831901720c3c4d58dff0eaa0f143b589091062026c5e1899a8137026404b812280b302344dd86af0136016204ec3bf1221026e7bb899b00bb0dec3a740599eaa26dc02d89af184e016c02c80e700ba01f403d80791bfe267c4d78f55136e164c04c8097183a0f340188123134e02344dd809d012e03a40de83f313560c5c42b844d08ce122a02ec05b1eaa017402c875b0b9602344dd86b11162215c195807d00f601e41cc8dff011a26ec358805b135e3d544db83cd15622424418809b06fa309a04dc2f70136025c6658278865701f403d80790ea6270c4d984af0bca15e202dc08d1376016c19548b1811a26ec04d80970412078413948398d6209821ccc08d13761ac404d80970731016e7aa89b7161222c402d808d137620e4104885701aa230241cc07d00f601e441c8dff00b602344dd809b012e239c48386b304f1241e04689bb06e2319c4d38747079a0be44778b911ec1239e02d88c1983e0dc44d3807d00f601e441c8dff05f20f3446089090b923692460c07d00f601e441c8dff118214e241cc8b100b602344dd82151072239c482c0df06ee0ce2473cf55161226da458c08d116226ea460c583006122c62298efa873308545e64333878a1d92130c37d0e9d016e4cf805b04c2272c35089c6865731a44e5429f85460a7c12b405b84c2272c02d89bf1eaa26dc4cf8333134e1d1c47a8ae711de2d5c03d807900fa0e643b287630b0616244d989c3004a1d0c195808d13760c6418b8dd510ad0e6604689bb004a01ec03c807d0ea61d546298743138626cc4d5845f06320c5c483885686670094199874300f601e403e8311061226ac6ff83c51209016e13089cb1ede016a199c08d13761d544e189ab065b0c445c1405b8eb60cb404689bb00b6017438686ff1bed0cb603d8025011a26ec3a1832d0d4a1a12196c1e1048d0cae4d58c2f078a15fc46089a284c3023463a421d843e2d32090c37d04b102367a185c9043a0984195808d0daa1df462689ce811b048410e830d04c20cb4199899f061626ac4d3808d124a266c59b878f139e271c1df8f1f06bb25344884261924a266c046821d06f6307a10ec261011a17243c7877b076e1ddc36a807d00f601e46ff812105ee18dc02d805900ba0f9c18b8399043a0ccc4cf88e9137e3b4c37e4261939e313403e807b00f237fc09082f70c6e016c1e6826113560c5c10e8333133e07e4190883310621b0448489c70d3a36f2199c08d124a266c04d809700f60df47b1827884c30f3409082f7011a24944cd809b012e01ec78f890910622464190899f03d60df413c826f0d5607841264121811a24944cd86370136025c03d807900b601f41ba830906220c4c6ff89ab043a04841ae826f133e3dec41889091ae602343c789cf138e088e3aa8ab2824324944cd8099012e04a2046c223124a266c04c80970256272c03e807b00f23d2c6ff808d134e2f1c3a388ef1722009405f874305ee0c445fe8322811b088c4a2863700b6023409083f107e626ac13089a307ba3334185833504ef076410d4261811a267c4e58223178e1d1c4778b91124a266c04c809705f207e456f4121811a267c4e58223178e1d1c4768abf11de2e44492899b0132025c03d807900fa3d2c6ff82f903f20d2c4588324811b25144e58223178e1d1c4768abf11de2e3419989ab04c2087c04683491aae0bdc13b89a303d60f7419a408d866626ac111894507e202344d183dd0616250419a408d928a0fec1fc8261043e272c1118bc70e8e23b455f88f518c623bc5c889c70b9224944cd8f55136e257404c8097011a247417c834d01d2048405f8d4d06460edc1e5840f1aa233c2130c3331356088c4e58bc70e8e23bc5c686370136025c03d807900b601f413781eb04ee09841f889411bfe0874473889f062e33924a0c1eb13962f1c4a2874711de2e342e4807b00b60f741858207199a1df414b86d5162230c213bc9450b922f1c39d82f90c8e2f744d14261812e026c111826f03d609dc19989ab128a272c5e3874711da2afc4778b91171a1724492899b01320d2c0748121017e0c944d183dd04c10cce4a289cb04462f1c3a388ed157e23bc5c88b8d0b9224944cd809b0132025c1f9830106920d2c10f80e904ee09bc09081eb159a268c19982618efa1b5458889408447272c5e389450e8e) (ReplayFast.packedGroup 6 0x9441188e4b03fd3f7e20b8b9306413f761ba8373009933fe1ef8cfe9e8f16d47a34fdb8f2233ea7ecc3730e9d3f5e1b583091e4d3f563bc87770b7a34027e9cbcf1c7d3f46104865c9f9f2d5c59c4fcd85da395a7e5c3b7040e0cd25b0c9190c322d827cbc3f31f2d3f2614780189f8f16d40194fc58e321e227e1c3ad1f830ecc20381549f7f1a944584fbd87c20f7c0354fbb8ef61ddc1f08b5c854f0cd461d833a85430a9c1504119854604627dcc15500d606941ef828707592ce62ab898b16713ede06a85389e173c2c4fb869914d13c2e348869f13f100960128f0a9e37009478d4f27804a3c9a799c0251e653ca60128f28802300940084d01804a340265cc025197132b60128cac96bb00945ae4ca5804a3292651c02519452c7e0128b1e96d300945b44c7b804a31ea5dec02517792ee60128bb88033009400c4017804a005a00dc0250035356e0128d5a993b009464e4ad7804a2b5a653c025194d0996012826495a300945684ac7804a2b1a585c02516150136012804c960b0094582406b804a01aa562c02515892aee0128aba929300944a448e587660eb40d288e49f6b11b43444fb3804a01ec00b801b003201143444fb18c321a443224c1386e2304a7d7c0250b5a16a40354fad81be3eae0be8538992b0bec64a8a9a9f530c445a785db01fe04043c685430a0a314c7b182d7076a05d40aa4fa78c4e18a446f4fa5804a34043bc8fa3856a0cea6f2c025003637927d0c78915be0da27cfc02515ae1bfa7cec025042a3b0c32e84db1e4d3e6e39d834c9f33287c1138a5e9f2f05843a34f958bb633ec3c382dd081a33940cf854908fe184a784c0250bb633ec3c384071e113cae0128f2a9f270acc7c8c18307d93e3e1f981609f17009455d86cc9bcf009400d8de69eff32ec3944f7b8a023de62c08b3b0af23dde0bb8c729edf15147b2c0b102053d8e20283ad05ae1e32782c2270d2618640fc8649115e22e455f881b16920d2412b840f06410b6e16d8246938700942d985b700d51dd61768e5713d20dec34e8417076e3c5c4e6899512ae18641138775147a0c2c7828335149a07ac12b8817102a2e3458a8abf1622192433a83490db21b6c21187c50e6e270a3bac619179e105c78b8d61077620fc6318ae70cea19c427887071c7e2a9c39886d90f3d1d460128ee91ec61dd455d81770ea20c2c62183b305aa0a4c7b24bf38d362fca7b2c407178e3d8601280170036017a3a8c0251dd23d8c55d85bb0b7e1d447b04f63804a1d44774877907c60f7456b82651ec328b47b08a30852b1b4436582d705293d862a6854f14762cdc4eb4f558a9e275a707c0250032005c00d88948ea300947748f490eae3d541f18ad704ca28fc52787511c1d3d2e3658f630d9d222e3ef87e48ea300947748f4907121d5c7aa83e30eea34042678f4b0ea21e2c3c485070e2a17bc4d94751804a0edc1c487510da21b2c16b8f610e261c3400c8a53081628746b68f8913e51d4601283b707121d0431986310c56222c5298f610d9e0b743898017081606a40d28a1d017a35b4197875113e53d8e3198f6185aa0a527aac0250eae3ba47a48ca30b76293c2df8a3f0a9a29643a6875706f6366a7a5ca390eae295a7a4c0250b5e16c46808ca29dd3009477487769e87009422c8dd90cb219744c984dd056a01aa79cc4fd086e12c2255c02109560a5a796c025094e01ac2d381430af52c9e3568b269df703fc1b44eb18e321e32639c1a318e53abe0bc81c09d3f06b474ec1a50af50e361c6856c9cc717646864e5b8a161ca2725c80d10093876113822b03f9382e1e782eb082d2cce3e087c50f9a2024475853082c323e43db88ed157e23bc4228b570eaa0efc1808b651e3e269c6b083930722131c0b087c1059207445994df78ae215a40c98f2c9bb703f403f4267804a099c0264dcb86fa34226dec1b31c7d369650283011405364e26784b29b173bac3b14d51947228cc4f78a351d962862678ca3303f227ba677ca05077e354a672c1a90819332e2c0857902ee054a64cc0650b9531fe51c86d7146531d6064809a98e702dc0a94aed804a1e2c576878698d3280c4e98a0518cf0fcc7004c53804a005c6564c4d985e2912616c619185930c630c88b2985f297c2a789e0985b19bc349868f13f930ae46d8a410b1a293a27ac4cb0b0215e40bb84d50b95132e27a84cb0a29309e1f585810af205dc26c85ca983f03dc2a24c1d84720d8256ac1c3038a05e456a4bff82fe0fba5fec373076a077c1244bcd92322e4c7194b4d88122d325e3c5ed17331c4c3c34b4d8e2a1e22595c2dd0e35238601280190036005c4704b09891e1244269845c95db06a45824adf85b601ea567c1010a89273e2a789d480f7009403d49cb804a17bc6ad8019002e3b54021804106d1271e46d8762931f0c544c745c5804a05cc03545c18b82019c2e249c38e76376a017c02b005d26fe34c8aec937700ec6c54987886a261a4dbc74118fd26be4a38d9293571a7473149a78eaa396a4d1c7571c3923ce34988f286671d54199499f8d26382a0cbc03d032d09063178240933718cc79c495d8e1a00d24a2c4251d5d25061888eb0924b0b4c6e5491783b2245a48ec0b71d3d241e3158e9c91e3123c27b849291cf009400c80170036226a458cbb5011917260128717161601f4343408d804a))))) (q (q (q (ReplayFast.packedGroup 6 0xefc1e68a04a297059c20f5149816e01028a3c1a30a89451606e8538a2870c241b58334a28301ac0708ff0a27f0e541c88191027d44f64ec8d8313e13d661768f5911f144ee7a689f884fb0e5413e8392a1f71d5487d5139828601aa883c755220d44de00b8147223201aa89ac5e50f1505864d68937145a292450d912d02c144ce51d89ff14ee2a047638a28a263401c0fe512f87e6289a896c3f3143544ae17689f692e70c045144241811a09044b94af195e21d1a894c38512b1449e2c98a5ea24b1b2c16b86d0a2471c546af51218646284a88ec0172239447e7e48080a23b238447380191132008c36b8fb0a23728e46288a12a2331c5414286cca22f053403f50c9947629bc5428a7721922a02819c315206544565518332a2271c6411d868aa223286c2a68a1ea21f0c34830510d8a0231f2885c2ab0675442607e80bca20f0f141ca51058a8e02c6058805e9f9318cc7e486cca20718cc14486d0a203050c0a6910100d540e61b483612072010287bc5470e8603fc31980408aff15e487b857ea20336d403f50ffa0e60cea87ec89b112e225446f88e307e6381a87dc395072e0efc6d2c3f31455321e6438da4a1f307e44f650f7834e41ca87ac0b31b4143ce53289e70a9e292a878c1f9142d43be2f59092a1db005c0a950c7947a28ac1f990c69a9f0efc6a78a24a1d731a450542d185aa0b4415c50e9948e15444f150e785161b42872c74321c70c6418b805ea147150c2f18019214543862f28542a16b0c2c85a50df94c2153452350dd970a3f3286dccef142d43663a18d39061e01fa86bc5a700d543560c081830675434e1b590a6a1a328446288a36a19f0b743c350cd86da429a865c3b9217d43263aa86190875431e51e8a2b14f22a1470b8a00a18b2d9451950c398e61602860c5e520d142fe51e8a2b14f22a0c6b68a00a127006c00c9092a17b0c4c18a8082a17341f485c50bb992e1d9a85ccb570ec629fa85bc045167542d6795833aa167010402285489a2b345400b50b18036005c0228c531675426e84d857a987b0c3c61e50af8b26291a856ca3b142a0bec1c950ab8612303c1b24e1385f6384a597cb2f126542a6044840ca14f0c2419c50a599e22812851c5e31ec142862a2909f8a86314c07f8471008942761bb8336a13741cc29c4f2f8d563cba84cca2d212f153451850958036424e00b88cea0e702cc83950919a8e29fa847cd290ec94236526854d14cd422e2a68a5ca113019c03483eca10f0f3450650858e9234b2841c31720c1420614681e8a0ff10142038018a0fb34a453f507b8aa2275a83cc2dd05aa1b3283bc40b0812006283ac20b00d541ce0b9815296ef0bec5bb50718d1607843a1506f93f228d47198a0ea0db36e450a506b94be28d45078e2713c13e667cc89f4a0d311ec2a1506794ce154c4f4506586f20cd2831ca7114f228045158a171e0b0be47824c83990629aa830c62f0e85417e2a68a62a0bb0be4703505b8352068c1da505994f2163452950578d223dac59fcb3f0e8d349e1858d269b5f36bc63e857ea0ab1c343c650538e860c341878044a0271d0419c42378c4608dc80950518c461a0c34586a7048d413e315870d1735413654880df0a72136456b8d012097084419e50498a86151423b904781ee314a429c85307f936f66de841ca08b03cc2a550438c461a9c3424d71826a35c2820c2d9048d40ee2f7903aa07f2abc58e85ef0bda314a81ec0f3017940ee2f6807a9f7f188c7df503981e20e1a81bc05711961ba281ac3150626017a7fec40b0bc21e32656c6230d4a3d0a121c6810bde17b412187830efe2c5c4e5874101192c5e2f785ed162e09146568741062640743454cad848a0da480b854104812c5e18a8017048a3bea121c6810bda17bc12180ff062a005c2048fa084871a042f685ef1ffa1e242048243195a2c5c0464ffd8d0217bc38c870d1ab6090c46746818d0240dc81a4681803a402c340840908163ff2340d00b062a1e343408efaa06f40dc3c6901b196240742a550378812102c3c082431ffa40dc041862d20460d7c3455037995a3eca81ac78b0f0e102c80d8b050a9121264248392a0670c4c03f503181f2152467d878708162c12817c3f11c6628d2816c1b9079a2acc7b4502b84720da2814c53b1326038a1b3c23906cd2ad635684691569407e1b8901ea04f180c29b50258bbe3c0a811c01b08e23fa2810c315081208e477d4fb58e2e3ed280fc40b01ea0d9a80ec4750089406e0808feca033006c467501799120da477d8fed1fe6403c0204c898816322280ac3cd08312a663118a98a0271a9c34350118fb223ba807c4750d15403628381ad05ba0062805c0ff0a954026388870f18a5401e40487c4a00b17bc08086810a95400e2578294a0031c344674fff85da32fa7fec47508ee005c0224243848618bc00c87171a253ece7d9808d0cf6152a7e7c6a113f136fe5b283930b0636fa700c3bf1c023f3c42d4ffb98a6102456f878c9ff31c4c3c64ff786120dac60e4ff580d6116c29b4ff38c5e18b40204ff1938614e27f7c24508120d827f6c7170e32314a7f5c43f08753c9e10b8f270cbd3fa66ad854a9e5b100c3c645d78bae3cb27f3c0db066d3f965d8807c9fc716342b84fe18a7214dc0bf84db00d5392e2bd85790292129c0354251879a0b2420b8321068e) (ReplayFast.packedGroup 6 0x16042bc90730b061d9c1db833b21a149be62a8f7b8a0a3dea936c48318aa1c54389926ba182189425185450e86314c0d180fd008216040ed86bb0cbd3b264f78ec9143146c68d886ef1b5a0aa45655269894615143a1853b13263a5462980f70172038a8d8c4af1e9e46c48015267842636b2932c6b30905498e23590e0a26f3f2489b8080a4c312b4480525f994a490292ed22324b745e43c5525987722bc292ac4ad12dd120e241922ea2f30b749168545160a3dec62944838d1a1d1c2418a7914e2186451e8d0d22f148967fe840911c145e64768abf11ea2b9c53c868d21c2151422f80e90cde1c0c3c683f1245a23842048beb1455120e3cb84830d1a4954912909120fa1a348bc8746a4ab26f44a38a75148a28d47cb8a230aa23a144f052259a1a1a3491287470e2a1c0c47a8ae711de2d5c34690690946151487092550202117c5d4925687db2b1415583eca4af250c4dc8a6d14663e5c51052258f2e3434912878ca4ab383c7798f1ea44b0fc4346922d0a8a43840748c5308fe102492a85830e8e23bc4768b57157e489492952558af6183c63981bf1239494e3b18767077e31fa928d1470af5411e82385449de7005c00c8ef31131493e38d878ca49b16b42d48bed8a8a4384639846717d9120e3cb85a109062d2a925c8f51535120e925819b0905492e2d0909aa49313742bc523fa47e29da923c407113601fa876c19b02e243b2922d12d2315490e2678580a31728b48c58d61143543fe32890ff0af546a63aa91a8a483189483c86cd122e197a725c4ad1c9548fe8a88a28a47b10246f2523b81d22f8291cc019003622621a1c67506861fe291bd0af14fd48d6876801b17d948ce8cd84b2a46310243c4522fa1c217945768544a45b1794645522b880a2ee404052298af641cc29e5227816614ea63cc15118f23832912c7370eaa0d2c50c52238bca1e1a910c0f30081487e2f290b301e6151215fcae718c61c1c7b582bf0e554876062802ea42f186490b521b957616c490cc9490ef5485e588802f0c89484690889e0a42b484c4ec854d13b9484e2a98551148148462a88a44a41f15ec2a280b7125138267048a0aa41b16bc7de8778a4170b4c0ef824ca4130544041520795761df2902c37701b606fc68452038aa6278a7a4cf491dd147e68fc8a489c972404725503d82a20c6481e5201901207f28ffc5831e8147f6531855313c946ee8dd8a42a3f715444f044838c1e120c8ce51f98aa227928fbc29303d147d60bc817b066d47ce6648e94a3e3275c5b289e8a3df029c0674be597ca2f1289fc21f20ad0c1e0048307039644fa8f6c317076547ae16a83aea3d30a0c1d64d6b860235aa8b6cc0d22d9479e1dc8416a3cb28c417d8a0a9f1b0c4c7c6503d81aa40f28f1c0830965400e01086312005478610282890571477e31884af120147765b28a34a3b7153c4f351d9974e2c8c2314bb98c660c5c5dc489b8632226a8ebcd39216547560d986009c973ebc72544a38c6212bc25151d381c214e28e8c04904bd473e2a98998a39b154c4eb51cb8122024c20e4de7802e379a8e4c4e50cdd471e680877ca38b29142a68a5ea38726b42a689b4a383131c32251bf807a00ec33a51bd958e392a8ddc55113bd09de1548276a37311143708644885b13bc2168462a36f03fc23380449e4f01a47934fd79fae42248a151b5a36a085c5638cf2a36b0acc3758625041e34042538294a3670c047098be1031e02a455551b18b0205dc6524fff877e3ffa8d7c0f1008146b63128a92874b2e445ab8333074a2c6a8d5c6250cbe1d0c47f81db062a2b2c46f51a9878a0bec1c851a79f5e15ea8d2c40107fe00628d1ca7b1af227ea8d0c14f0031383618c8e0c9f4f21bc10b8ac69d7b1a343a344a388ce10f20a4c57b0af20524251806a912f225c7d3489b82a22a8476683af0b023ebc2d18183099e172a44bc6290c4e1d0430b91930046226c021889706d226fc75e4ecf9d9e0ed2232c4650105467e860865e9bcb005c6f250d78b46392a78ec3111e39168e2d190d6a3330c2c00e8151154203648cc85a9042e42d28cec5a10a6d466e254801a993301a464c51998b02133c795919798860ecc16a8296a32b1e84411505d94f228045428a2b20ba285a8c9c6270c5201028c8c14f2125463e00d814f0b0146361e68a14a31727c41138a1aa2eb42d418582a922e936966d28a3ca3130aac368518795d645428c2c9fd150629b451c9183942607e45d551819d7e24228bfc317050e0ed26e7ca4d1b9e299a857d0af14c145f649490fea2f70fcc519517991de2d5c64b8764a2ef281c0fc89f0a2eb3cac1d643ab87561b42667c317199d45ce0a8805ea2cf0c5c8b34af395e62a6a8b8c23305bd45be1ef877ca2db0c643a1516b94fa29ac50889fb144a07e444f4d4b9a961c6a878d0f1140145568aa8a48a2d329ec7a689faa2cf0a4c1da516588b642d2840d081003136be5138e3313d915fe2bf8daf18fa021c8395163944a29cc6b689fa9aa33544502516194d227e448c8a0e9d2707e474989188eeb0fcc41e885d0ee93b1e4fb8ec71441457e184836f214e1d0c8aec1dd12b1456e1f98a22a2b327c450391578dae34ea893d12714894556541859314c5449e8938a78a2a70cec19a837b01c93c8e3c98f22a2a3089c649514f8ece0efc5e28a04a29b)) (q (ReplayFast.packedGroup 6 0x3c605d8a85015a189451d80f11e9e2ae42bd857917d604b42538a2910921b5435f40f1815a02ec312878712521e5c2d186ef24c244646f240ad817629f407884830159169e7a791170af5120e86087130e2a43fa056c0ad017603c438a87131bca285407880bb147645e4928854501ee3f6c2d5810113ce29945258a2906b70fcc6dc40ad817603c438a87131bca29dc53786190d6e28ec540868d150a1d5436b8f1f077e24244818c470f5e210c5b88645015a102c3c587970e2a1c4c6f2840b2182175c0328f450e86128c81940f1817603c453e42d181964872078c0f10af2129c1ad857b15723d3c35b80bb18f6120c35f8abb0ee2051c46f82d102e60c34103833a85a302ec0788ab906b615ec51d8f0305a228a41f983011e9e169c5258a6514ee29bc4e48991142a0ee46dc865113cd1afe88091371bc9194630c868d1252151490f8fc901d231cc36a834b02b620ec5c68b910c8a2c4490e832289070d6c35f878d1d3a483c3be42d18ca2120a078c35b158e1bcc05d80f124c244644948de481e30d6c56386f31b6a16c405d85a714963c0c53286b7147618c43c688df07e203c41688a151b72487c4f342d185a21ada078cf0314ca28ec75e8651181a28546f281c31b7212b44f3858106e203c48398cdc86b702ec5378a81150a1b5c51d835b157215ec0968beb145221261808755077e3c7c1f9884897d731547fe8483a47a1e321adc0bb14de2a0454286d714761d5434685830ec64324484890310860d6c5428a6f14ee2a043d78b7114761d5430c868d077e311c2418a93015b26444a98a2906020fcc1c983910ff6072c6f18427015a4652241c83d087e28ec35b86330c621e341f888df1a1a1514861902101d22fac514435b950a29bc53b8a810eaa1b5c2c1876312121ebc5b88903108610fc50a81f318aa467452584431a1a24a46f282bb0906331c2a2874307e203a41ad8b311451311e1738707188d120e4c889530c6618c43c688df07e2027c8d487a11046378a106c6f7041a197a135c2170cbd02ee05d826b090643b27bdca3917ee27ba241c48301763dec13550a9a15228da8d1c501096542f653a8ec9944e45444fe4bed94c206e44f1426b890602ec85e826b198e24a45f6857b0af215148d18d111d912fb64948cc70b5e16c42a28c730b02468c6888beca347331c60680ff06b6466c57a8040a17b16943c88c7a84d702ec13590bd21db15ec2bc85011d9142f605d826b09063dee2d785b11ef62fb2764c54518e6019c2a1846709652f6e1f98bda84d702ec241826b1d9142a61f98a249d9315ec2a2892918e6483c657877c84d7120c135876f245d344604390a884d7120c2d885af017609ac0448bec981b10243c6426b890616c42d780bb04d648d4494d22d198d1946205878c84d7120c2d88087095209ac2068cc68953021c00f84a902a61602135c0bb0d6e120c3c38773010e43042d88ac7217a1d0c606863502a6079c0ee85810572132c27e826b091502ee24180bb0d6e1bac31290c10cbe46d447f86d1094e19443d3ccf30af60acc0ba806a8ca3120c05d86b70c4a1bac68890c10cbe46d447f86cd0e2a2b1c10690c28afb28d451c89ef05da3b2205dc6b3090602ec3c885a50c223c0c389871521da15f435d80328177194424187a70af615e436186bb0e861df405d925112511e9e32887150e2643043d390ff9a72430e2a290c321fb03f462947a7a1fa48ba15ec41708320af40c487a6a1fb120c2d5865121fa321c84c868d0e8e23b455f854501d22f8488850fd89061e0486085b11e8a1d0c18983152187128c8594f458e821b0c8618f44a1a3287c4e78a1a8987130c8e04f49941a18645074651890619441688ebd9e9243443c68ab90812102c03e8c53112119462418ebd11da2afc4778b91171a169c3288c870a8a331c87e80e907e228145e88a1885a33d2483484a30a8a331c69c8ce500820c3c05b87430af6160435f8ac70ee6084416850fd8d1a41a42518545198e48b40748ce507e202241a58a23143e288450d896d134a280c6dc8db107722754578921f018a3f2436a92168ca31e34204840b0ca143465638773213708448a14d4f8772284a328d0690946151407f8c5306b6388c04145a78b5615ec84d8f4f0af2050c2538abb2201120e2d38a7f24ca468c24185a71a9e28dc87e889721220c245498ebd0c4e23bc5ab90bb0ca2160c28090ff207342242594d4fa346120c93285a7212243043468a37112e1d1c4778b57108a434478f85830daa15e42bd8501025a2cac56f9039190e353a81cd0390e86197c1898bf500ca086281cc7410c4e18a481c51a3a4ca169c3c683f11d7a23e43db8c97234543f653d90e9992e458a742ce8521d1225e04380850e35169e2d38715112e120c312926d24d5169e44b84830c4a499493685a70f1a489486345a7912e120c312926521821a343c683f12482497c36a85a724de3d3c3a1857b05ee02ec69c830921f949be3a388ef11f22d5c3db8f1f147227bc50283cd1af149b638984ad24c2168c2bc4d118e2634422ebc5a30bae15e244bd27318aa49b49378b2b24ca1c0c24190c10d1a151463788970e8e23bc53f909116ae48dc9388cc9008131be05b8c6f0b02133c2bd527398aa49b4937871b010a43049269228a4e31d8c36a865f041e4342328c7410ca2) (q (ReplayFast.packedGroup 6 0xfe4173841c99db0dcc67651b18bd6101c3c54cbb8dba14342cb8729197600c275dcebb186d46ae173872aa34748343bb5197880e463a8cac899231e1dc487fd0ff06320544792518f829e459c8c34899880a41fc203801b1131461e04285eb248e460e257918ea1ff1c5414890ff0c6245e625786d29d8f32647634bfd86220d8c5fe8368a2eb20c439642cf842a3ca413a4279958e15ea13ac27904ea0b3c126515f86f233b245dc68f117632ca1b3c37106cd35d62639158828f051c0c2472d97f20c8c0f98d7489af135c28a46658e62199439651598f823c643cd514587ee384a893c6db03f62c4235fc6d70d7d38061c48e009ff704047fd4159803a056258bc409162d41361bb904c9fc7145c7f14fe1804a3f8277dc3151df543ee38692230c563b4c5cf90fb0f0d447638687930f0e175431585df0f1243ee0d6807d0d16023416a86d320f2134479c4b338c962cca35fc69d0d7d221e04a8886a177006c88e4cb78c9632da66ec03f19b93ffe3aa8ffe9f731d6c87d4d479a8e42ea0accfb902b13c4634e8f1091d7192c4754c478d1e311a15fc68f057d25de0158976a24b0c2c8cb4b178e322c5a838c62f20e13ece6298fb29f4b01a47d249cb8bda272a67ec30b19f908a631082289de7006c779511780d245d22bfc5350afd420618b90809fc71d4c7f14f798bca3de27d4c4031f51026e17d809a9afb0be45f04bbd977a35f2883c5ad228943fe38a922aa1db0bec8834b778eaa2dda7f0c2b71fc12fc63178bf0a063176c8184f9f89ba3e7a874c5d31b710836314820c8957022425542f388660bca012c2b7004941be3cf87c1154e08a43cd50218122024c20f4e1b8dd63732114c707045219c2164c707059219c2637c705154d2fbe051827c97d73bac8a7448d887e011c22f848c8b4b15148db854287cf16945f58bef0eee0adc70d83e683c307840568f828a531fb409f41e19b72408429480ad03c23c6c2a2854309ea03c424991f308d62e0c63e41e1a04214a405685450a8603a4235846701e231bc312874305ee0d4c05c90b303b6078432e865b08fa1b5437786bb0f1a0fc430a827321b63ff486d90e9224e29d48ee894d20dd43a66d78a39143227bc864c3cd044e23ee17688fa9b5f3c7c484890f107a1edc1a58dae98df31bc63e84b323264322865c54f13c5432626886589e53083c79450c389b2196285fc54f146131661138c5918414216381872ea067206c46e4f7fa24a245c3684f7786de34827a6cd110f193b261f989d48a5314a46dcc5450a861e4c5764c758f261d2a626ca43140e29244bd89f08a5314a451e8a79149a299c5419021189a285c1b7837906f628ac50089e907e619463288fcc989b2a0c5338a3d077231344f4837d06ea42fa626c3b905f606e46dc80c907e60c8c5158b9106e6216c7a68a008a5314a48108f1b015a309c27a84928a5340846268ec9015a309c27a8f770a52277c2a78a5c8a53313476485291462298c8f28a0b13ba1b5c63a4f77a04231346c7837d0a8a03a47bf45298b26124c7ee852914262814634894d130514a62c98f55190e18641df875518a240cc48486d70d1e1fec79885290875313651a8a7514d2283c626897b06fa27e2764ca2d148629045038a491eee1d54559837306fa243c8968ec913b141ce1808ed122a140ce6438a1313ca446c1e280c91c894086056874e81cb02cc0b980e49d931edc7134ebda0de2e4c8b04b5383f23f7a44ac9fd147229d45368a1316a63b22056c895015a1e3c92d8bba987330e475e4eff941a32cc4f54ebd803e468c2c04e1b82ea15ea5f5c7950b4a2fbc3bb8d0109a2492244ac0ad1c3629d453c902117d643043588ebd14e627e45078a35078a18941d2885b112a24445114beb815a386c53c8a75146a29a436b8beb141e3bfc1995021815a1abc05686b5015a40843c987870e06386c53c8a7514d21b5c51a8ebd141e1d54346806313f1408670d8ebd141e29e451a80ad224e314477fc90910621ad48b048ab8a123bfa44ac62523621d0c18983152066225445592290b063ebc5d581eb1b5923ee47d8d569c3702b43578ebd015a40842a285431c36321c35a90691a1a119c29b853b249a02c486d8faf017e18cc7fe92691aa2446436a809aa0730fcc8d950219d7a02b470d86b50a8a03a42a18aed0f26436c7fe8f7f9efe3a745364ffda19628f27bfd0db190e35447bf86d71e3e24243d7883d186e2f844f64899802e226270dc0ad0a8a03fc080854308d6119c5768c5321661d242048e1a9eff28e44fe915523053dde524915914593d1616c824c9d8f13743804ebd815a1abc5f54e9d9d8e28ca66ec04501060ca25fac17717e931ee8748a3690af0c3442b4beb815a1ad405685450a8647cc078846b08ce2bb43a18749125218cc81c9084925302c44ac48dfa30e308245dc8bb18411e9e7bf87628ee3005c91c46bf85da217446b8909179e32cc5648f371dba1c1c1e88e3e8ca32e148a845a386de34e4184915f0e863cec31880b08907007c08140bb8b5631ea056c0bb015a29f2104cb8f01e315e47bb8580815b02b486080bb14762a0453b862501e21bac32f91b5142a0ee410489ff1ada46ac51442098c4a1bac32f926704122b1c14a84a70f4d03c605d80f10e261c546f280bb150a02b4916878b0f2e2e3c08086b32265) (ReplayFast.packedGroup 6 0x48725bbca0114e228f45e68a1691c31d0421e48b392aa1e3c4598de71bfe43fc7118b770bd223826ffc9550f1e29fc6f3c8b312aa1e3c2f285450a86463c22f8de7245a343492d84671daa048481e8c5320fa42cc5358405051a0c5c66383ad0e060edc68b84b30af2160c917876c9bcf43fc71185e918a534661e6889a98e30f3401882f91c89319e3d78b708bd317a438984ad1c96160431892088387005c00d803e82f3070c0bc8faa96ef021c8c348b392aa1e3c29185e5015a2ddc0828ed50e9e0df486d8ffd0a8a045c29d845911652dde2f280ad12aa1e3c3c985570a8a03a448e80f1245a15ec8d3858305322f645bb8a3d1506299c51589e906020fcc0dc834b107a21747e68bc914022d0c50b4bd98c4a3d0a5bbc54501d22ddc50f8a311d5a0c041f98c7124a52dde2a280e91bce2de468c89091206243c5ec8c570f5e210c3db80bf0a7610fc5bb8a35147231fc6188a3296ef43ac6338b771bfe0fcc36b8a2096ef0f3480a91a916ee06dc15ec1cb01460af2633c9e518ce289a6f3c4cb0e9e01341bf849323e610fc3a186170d861e341f88de71d3a1cdc3aa893312e228d450c8a3313de0d2c41e86be9d3b3a744fc8a690d3a10ea74ece9d0d1e10ea6ffc3f31446288430c8dfe9873388403488971872332c88690289c43469c7d78e209d7b007c010831b1a6936be14282f105bd22ce64388951aa21d541df8ef307e63af474e8d6d0c321b5c559892712ca21246d7890901521ebc3fd8edb084e22ca779ca231442455c4f64edb877e1d541998f31109224240ae91749dab0dec54890c10e9d37fe78f8909121e2f643d787b7017e14ec21f88b313be319c5104de793ca289c5318a39217a2e14633495595b2255268cd0c522361b5c7ec4c57990e242448788310f6e34648754bd9990e242448788310f6e315c8754955a26a255476d900123462f643c387131bfd2f662f48dfe92ab3b6c8008e2321fe468c8d8830b0e8634d45c1861721061e244aa8ed50e062f6447080171bce465477988bb0045420e91187030e26239a800c5e524b93f6678f803114093b6e76d8087011217a43c58787160a428a76dcedb0e3643bc3c34f23a2c228d276dd22305ba44d268cc3cd06411c463888eda984f1c3c92a43e78f2a0f9a5dac6ab1fb117ae2578cca895316042bc81770951172e87485cb0bd6101c8d890551e461e3c841814f080e17ac04291c1061615ec68c8c992471172e2f285ca95430dec49e45cba12a43a494085cb176a420c5504aada3ea070a550d0e90d4642542e58907212a172c87492811542006c800808c954343a438b8083155a2eec61345cba1d24a0400e81511542005c2c08717095a127c5dd85caa50310147584bb5a5020064874862f0e2e2ed2941ca41227a2922940d0e9120e010c940927d1d62006a940c71708e61a0a84ad0e9223a1e4c2ea8f23173a101484a4b098c4611bc58485470e9e046c02645038a06141c34151c1a3820ed2706c2d305ae1a1223cc4790c1d20be0a8882f1541346668c857a9a2f019c68b45cb9932172c14b81831c1949fe28084fd17e1490e14383b2905f490c417527da4ee01f458286848087010c0228686955b11cc556527b80360064859527988ee150a78ec62d0c5e42ca2d8ca0d05f228822d7c5af1f7a2b1c2d88abb05163c7257bc743237a2bdc379877c9a3b0dcc68e52778d0e2b7c34152758a0213f434148e7880e101483f8bd900361dc400b88e711c2379c01186190dae22ea84ad07f21291ec683e8c830f621db2874d0e903c143261bd8b0c9bff101c20283f11bfe41fc5ec801b002e239c4708de72192008a3d8c7b114d549ce1b98c1ca4e31a5c5fb4eff9dfe284a937ca7914e22a0c50b8ebb140148be9178908a4db189c3148082922b0c6448a526b8c4a0a2c65286d0a4d320b45fc5237a3061964268806aa307197415a865891370be491444f5810a021c8c141e18bca0784870854508be11ac2338aed0f1e13d48c78c53080a43fc663889b0e062b7c859831724be3d8c613907d076e49a4081812114d629cc61688bd16ae29fc91b876ca4d348ac3d181bd009a1d24249518f810e2b94203918f112d499e03380650e011f3e4a5898913821f3a932c943130226e43e746ff89ba1bfa915c0f906ea48ac6c34c799462287c8a889f48bcf0c2c3a18e23008a054463c85e70a82005c05e832f23d549862268d88a4bf18a419551eba3d60eca92dc5450a8603cc23391930656017a928ca472197432c530524d80be48d6079854695c7017c0818ae29c470c5c711522d8a861514916846b2469134e248848f09a6145285ed0bd1471491e510915113ed490640281fea47b2f445035239852e0ec291ac91d1b2716046c9857aa45f306c9174b09891e10d45844c1d86220ffc60e522f985a29ca916c5430a8a10dc48e8580a4370adc1f74bb381f22eca8d1d21b234548ae03e83649e3b3c7487352299c8a1d9a912c2770759487e4a68bd4a43b1db448787b717db2fb48b44f8d88063e32907caa10292233a8eec3050f4131e60a88c7923ba1602906d0ff003241fc8c751dd894e3caa819c06700ca1bfa7d3d03304ad3c8631286eb1f4e197c860865a9e3b15dc1d84ed5a1fe25548c788e697b301ec00d8c531daa3c745ec47099e421c228e0cecd052d46de1e68d82a367)))) (q (q (ReplayFast.packedGroup 6 0x2ae48cb8b4b03360fa43078509116639742518a870346175c2bc85391c4a02fc70c8c8702521d1c1c088ef11ea2e345ab8b9118c6088c25387030d764784170872f232a4482071d19d0035020e0428715057202043198286803700fc00d845908aa038c2f28115061e03640a38577038a0bd4041814d2211020e00b8d150e26020c7d742f5803611540718115007e17940a38382838b07143804147803a16ac2d38146822b006c071844b007e0454103cd3900fd045600d80e30bca081c01f844b022a314c00c90b6840f00fc2258455040e045422c808521fe1c540408fc9061a1c0415b82b522fa0cec29a857a840f22cc2d591c71a023d0455d805f01c20c34712833b066e081c1c241c5856e0ad461e414781b216ac8e38d011f6e07140a38aba81c71794071803f11661be4686854501fa0bd400b4577a1fe15da37cc5e501c616ac87a857a8bd31a7c4fe44b38dae284a120ca6d14ba277c8958bd482a728c45ea89d681c700fc2f280e3022b17a425940e39166006c22c85e504822a1c22a843f007e054c37c919711e20194251898301c6150c62a853908be1c0c2c181150e8d260e37c85e5183d128e5408a6f150a1b5c25148f1a272469a253c6331b6a1b547d88a0d1466129c53846f982a6179400d844b007e22cc85982f50031054e2f285ab0af6451c2f285ab0af6006c22a803f02a601948838e2082a701ac8b081528483112c01f907720aa18ac3868ab91d3e49f423d824089472a0450a8a3b14de2a1453b91151861006e00d8a95094515fe0128fa28947006c2f2803f0946475a232ca71175229e200dc5e50a6e119400d8d0d21fa15122bbc5e9232e005a00dc01b2051045647788f516ae2b9c111866f0c3229b4519898314e1006e2f2853708ca00fc83b85ab0b52006c2598515022912ce04384ad1995006e01f85e9241a465c00d4465807e16ac1c1c8b305eb1c5462a4271870609c208ac0ad0a76124c08a85448573021487f8152850f019c032896f0e0212bc88f41718d663f4208ec409205502d605a805e807f00fc2d085d5169615e41438c7d2182021c28884fd0c1e12440b881c1023a39c2143d19d007d070e1348542807f22cc53e81c308b200fc45982870572160c7798a87212242e474542b9838617948cd8578850f070c01f857f1b41070e29b803f0bca3bcc05681c3099615dc244826989fa10dc6c941c38bca1604913803f0bca22cc77985370b56332c44b8c5482a3225c0d2878c807f179401f8151233209a422c830b1f5e16a41ec81c302921194851801a84d317940a8803f08b2466418585790af614f40a7826900d20f640a48465246509a62e284d1241e099e1078f0c82a300fc2f282670896115413482871f5e14d46ff90b502a2082c859428788aa112c45985790966140462a426984ce115422585e50b5615e468684b284cf00fc1858a911ca21be429b8faf0b52070c1338b4702a23e7a133c30b07b20524143820b00320ae479982f504ce09a44784b47807e0c2c29b8faf07b205240e185e51a1a40620a4c40523d100fe2f2803f08b214ec0a4846502a203542c084cb09fa122424586b30099233e32f868d03d620be5a387468037006c66e41498bca00fc22c8537116616ac0a48c55165622a2232c45924da0cac232414988b21a940a4403f916600fc53e41c3880e053c766403fa34616ac83e85830bca22cc0e1844b218200fc5438a7f105e34348c88d9291531e5c3c5482f81120214454882f12120204862876c807f22cc9408c55221a1c5c2c091a1007d070e0e18ef322da40a2141ca7b0d3629aa0e1d1a30bca14ec0e182830bca343445991a30b56179438d8c54850717948d181c301aa468c2c185ab11662a1c0448faf05061014042907d14fe22a4484876d076e428c1d683b1119e15dc23388e0838716ac2d488b318aa1c5c28a81c30f2e46c28f1ca17113e28aa0e1d281161600640e1848aa34717942bc85372337343463e51959506284c1e28a38a31f11f41395187a38e34047d14223844629e28c1c4690879442e12782a69a93465c6f244a998a62d3a111ca75141e28d41118a68810736d404484ad0952020c3678d4901b2245c8854dad842e36b28bac6d51d8545be0a68580a20318948c145e98e2612b43d985e8894f0ccc62886d50b061b2c7a7857b094e44028b0c5ab0de645ba8abc6190c8944d61b4821f174d43be1b68362a18b0edc851c31700320a3483f83aca0170ddc7ce4e73995e39ca5e6ca67147a389c50b49558bca022423b8bcd2016255284aca71142e3bbc50050839db6151283bc70d0f0e22cc2d58796a067188c93a8c7d0cb240cc91b503d95061a6c538500195062fdc50040bb8f2202ea7eccc93143d3eae7098a3c9f3f03646ff41498c46497c32c91830e863e7c0a4831900853cbe1e68af0916722cc779c5e5155d00fe4178ef3089600fc02284d29de714dc2d48cdd0a2a11a42444edb81e212cc6c9806718e53a7611d86889c97287c6388a0a9c8b06dc20c4e2d81b2241a6ffc30b216a0f6415483b29bcf1e340d28d930b0210dc6984c39810a1e340d28d930b02008431684371e5d2f3638b8f4c92ab332c8cd927f23c522ce4aa87930f1e22cc2f28d8f0a8a040468685a50f4641dc7fd8c531c3e38946638ea505ae41f43818c391c5a25049378583076e) (q (ReplayFast.packedGroup 6 0x1edc59d873705ee0be418186c31eb62d2c1a78e0b044e44c45b88b8324ad2d2e39d83f106822f9c6634b3b81d20d2c1f88cc70e2a383c07b907a956f29e451e8a9b06022f6a0a1ca3915061d540a148bfa1fe48348cb90b08f03305419c45a780fe17542d3412d88061e2a056c12d00fe17540568ef302a2498c00b4307860e07fa361c6dd1e1d17ae4438ac8825b01fc2ea812d0bcb433c67d412d825a29f2056c07f0baa02b2096c07f00363a14096449f85fa07fc193412d80fe1e44096909114fe127c0a1894b138228dc5128a731f1e2a6a0a1c07f1472289c180814310762f840748b8e828728e48978b57108a050a2bcc937135a28b450d8a891f2d127e044807f0baa319476d8b8e828701fc2ea8a390bd6289a096c01b00fe1e442ea84052502331c38190e108be29fc523894b1312270453d8a7315361a5447788f501022d5c5c88c630e66185c39d861f0c423d6c7ab8c5b14220f345e28d751561020659f866e80ff006c2f2808100fe43a42e5812d20aa1c340a18d770af2023424f4579803611b4874414380fe179400d90e9025a415436185cb0102050c24fcce50a8909e66268a2c828718ac04684ad1a1e4924613412d8bca01fc00d90e90d86172c09686a30c4640cc3a185790b02050c5fa414d949a28b450d8a4913e20efc04e894d0ed1050e00d807f21d21b0c09686a32066188c2f285790b02326437f8143218601aa096c01b00fe43a42f28279029a127c45f801b00fe179436185cb146e1e0409680ac86b70d6c5194955a1aa454a3c0d07d144a212453f449f8f1a102c043801b21d230e46f34279803601fc2e590e90102179413c89550f02127c7d9495580fe006c87480810bca2e74849427980fe006c87480810bca09e43c646c3803601fc87485e50f1e2eec3c5870d029a006c03f90e90bca2eec386878f173a0204849435b996627ba03fc07f12aa0d6c256846b1ef10d6e4aa807f156e299404085e51bca2b3c6f28a3b0036292c5148b4b16763de407b81a9095e279c66386c306b628525a5ca2914760fcc6f2801b14962d2c60f846713ce1b0c8364b4b9bca322c6634b47a00a322203fcab70102179403f8955168e35224aacab714f901fe55b80810bca01fc53e449f810e11dc4aa849f1ef12d1e3898c548a0b14142a14ab7a4c62ada57bd23d14352ae653c8c51141d2ade2f28081002e006c60f921489eb44b427a46c3a1b234e4361916f21652a568ad906a922b31e452f4243867e090a0a6c1a9034a053459d48bfa036401459d8cb11df6407200bc01724f516be38388be8afb077c12344f59482281c71389d8811b4154386862b081602320a7c22704b90456852857c80ff053c6f284f5080e01fc08a414f8e262a543c3407f829e459c2d7807f0d8a24522d7c5af15ed2a562568ab7237a1dbc14586ce93073c5c6de48f186ee0cd245fc22d1ed503d618480f48df32a6411e85e9203e2c2a2f4c23d208503d607a90ee895345ec51042798e2e424a134c1c3150217a453641c39a5e3a1c4ff40818bca006c04090e90b963ac438c82d51776070c315826920f21b4c3518ec709a21c042a2857b00ca31ca0e1c0810bca006c87480850e32172c75882d90952022484140818102179445482dd18a902b60e1858081031be42f28085011202b460684090e2a2b7c77d8ccb010210dc2a140ad917e1c5466380ad0c4a1bac83c40ad8bca150c2f2827914ca1be451d88bf11e22a1c0568a6f0036292c22f854501e2132c1f58493130627fc02591da930729dc514923f044e20fc5738ba691e31c5466382d908de257245fc27914f91be613c86f88ee322cc2a68a5f0ee22972459ca4514861dc634887468bd70c042f545a796ae21142f542798bca169c38a827918a9169e2d380890bca1dc22f5c3bf1b7d02060448edb0106020213cca950bca169c4598715181a23c40568279150e331c1f88983117e17ac2a8854d0a8a03cc4ee48bf8bca1c5466382d507e202b413c8c0d010a02243198fc91f161b540ad87431a720bdc3a388ed157e2ae43a388ef172223e43db88ed157e2e348e588bf12da280c51083b91e32485a55cc2f7117e288a54ac5e50b4e22cc38a8c0d11e202b413c8a87198e0fc484b8983803628b450d83011dc917ae04285eb010123c62f288b30e2a3ac431582d908de1a2a459c01b21bd20de51883f3143d1dc6870854508ce3b6a2d3c5a70a9a43fc53046f9a1fe29f2307ca5f0d2a298a2ebc80703f909e604280890e2a18943758d032232400c89b82788b4f006c87f8a468aef0eec3cf44a9803e18b434584371995129e17691d086bb0efc1ae44a38c561aac38844858dd6467c70d43838242278a1c0cfd914610bd61db8bf885731ab474e42878ef639cc3bb427383521e3207ec07f01fa1512134c08501124154315927c84473c2c3a34207a402208a0e2c23d1f6905361348580828f0a5c4a04115880e1e32071c04b04e502ee202917e8107102411f831306d101ee4d08e671339008e3488a728037006c2ea8b4b004602cc738403fa48e28ca011c03f003617542d088b31cba02ec5a58f4f1572038c8ce843f040e020c03d87711bca006401180450d36257441b90ba81c700fc00d85d51696397405d85a115723d3c04180e3087e12a403f8e9f0336415430784850036175405d803f0b42) (ReplayFast.packedGroup 6 0x3ffe2678f389fb3366c5274b9f973e3f647fac407080a00627eccb9f0f163f142f780189fa31c547424faf9f5e14e46ea80d781ae017a612c2f918493f0614991ec9cfb162473e8cd69b1b187c6c6417188b205c27dbc44b09113ed631684751f67150c2ec8d0f8a8e343c2a14faf93863fd27d6c65b0cb2085c22d806a9f4b03842db853898ab188c6038c1118a93e8e4e8855113e13e7e7bc8f9d88de176c2a14f79a42a43ca7b3c6230d4a3cf27b0c2b504353cf628192769e331a9c78c4c5598aa3cf2167c62b0e1a0b3c4ae4f1d9e3a2942787c62b09a23ce47874f4f8c96250a79ec30d203a151a794ca1d0b0a287a78ec69b14ad3c663118f9c9e1f1aec3414f0d9496163452c4efb9972152a77ac46f222640fa779c4bf15913b6e5e2894d236d3b1e528869d13e53a9e2f685ef08de0ae400c427194861a6c52440e381c609c274fc36d1b0d3a7628b8d8a9adf14ec26c81830b8d24960f98009002a0c840b48d6e838b102420581c500310b3e49286d280870ddc02586b3042a402c79482cf176e0c3c226804295ab012c6c780f91826068456a4e8f81ee2c72743c01705aa41e436986ed1e713a162f785ed003139ce01c803b1f0e25b25ccc6b317592e3e00c85df173116ee5c78b5d0b760f843bd4b1f8c4a1bac3bb865909b22c7a738ca2714421a3c5114e6f93f60dcc5124e678e3e107a72fc40b003139763bd85bb1945394672f89f2807f20f43fd8619007d33f668887890a0e1e2a4aac4db0a6d23961b7833683b31e3c472801703b123961ee87790ef613746f2830b003a2394651806b19fa02cc7d248e580ca060430441d987ba1de43bd84dd1bca0c2c47282ad15ae01ac4aa818103b21822710c30b07ba3882714c0f9193d38867e08ccc9c0711bc3548aaf1bcf35642694de586160f743bc877b16522d7437b817721aa083c8924dbf8dae335a669c05d19a603e424085489b7b006418b8dbd214517962ed85e49b7b005c146840507c205541da4db98f2200cc40e87789b6f1bac3128e289b6b07cc6cb8880981b30345c748b5916a0c82606c94918192d8617d8b609b4320f442e841c803300647b04d9380ca0a2c7c54d6582420dd46b987831ac935d629d84d90a71144e2d985129a930c247ce4d2f9cde28f41808a2a9a2b1a0c8228f1c9a1f15040d5927699bb32bc55b4c5586120c345df901d18a9334e1bd830915f6361c0cf8aac8c1b189452a42db85b61a1a2e1c4d90676435429a85c282fb1834309817d03812d6e5ad8746998f00940c18631198d332e01281830c62197c663c4d9086646240354cb188a614f4012865e9933005c4d844eb8ea6002c0518fe31d1e13ac24e4c8b8ea6005c50e415f836e057c20f4c7d82563b545488f4109b2171a63cc5cd155d30f603285c6979b18ac62d4577877a15da55cc54f149920062c68a548e7f3cf4515447b8b1a291a162c99300d5094e1df876882170be461e40a98a6e11ec54e4045942e02fc5428a3d05f60ee4191883112122e4442d882d157e28ac6be83f301d202a45338bcd0a9a2bc45e489e9149a1a342fd80d5163a2ae4348854714e2119c02286291e8502a65428a3d05f60ee4191882d157e28ac737899512ae17c400b8a5b05f60ee4191882d10860fcc3ab8391058a0744709813502722afc6be80a91722216c5a48af11792479c08581bb04a61ff4400880d0f36365c118861f0e7d31ce1e68f3097ff3b345ff83ae98cb3cac22a8a9098ab06ac2a14c4d8f1e2b6261ec3b91b6e2f2261ccfbd21c60eba613c3172485305636c8f66981b1dec379826497eb085c0354be7847a2c9a5f0c1f90d3a1b5c75a4bdb891e124c27b851509aa37625cecc2b14b6299c2c28a4c972f1e545c7c7790eee0f7c1324b4b97222204753832705fe1e6c1e587c0967700947ea4aff9db2037c3b98d0115db115429f4ab789ba170a4dbc5ed0a85238e27d85070c2504ae070837b1f5a04aa45fc22715fe308240ec5b91a0117561be8cd28af7176c6dc43e795da150a104c3cd05da3bd420b418b879a2ce4078c017145d02b62a185470bda17bc05c804118a61c544db407f8c4a329432f8217041e0a54267806a803706340c5834a802f006c03f8c75002d006e03f8017003643a488e8a7b015a03c400d807f002e43a488e85cb0baa0f9c3c987870e061a3435586a320fa3ffc4fd40f1802e01fc00d90e90b96447451b40ad80fe005c2ea801b21d2172c88e83e714fd005e0568209002e02b42bd80f08b4f189476140f181e201fc3c888bf147628a418083f3150a169c41d923b103922fe07880ad21fe3522078c0ad00fe17540788b9901e2005a2c0c2170cb5005e03f85d519f6179400b81a9171d03c605680f1041312b42c0807f0baa08222d3c7550b4d1606256871300fe17543d990d70b02477c90440f1815a03c42bdc07f0baa050c40e8101002d12be17582a50e55050e38a8c0c811b4154204808c81e301fc3c880ad117e3bcc0a1807f0f2222fc2ea881d01e212bc55b8a2b1432288c34a8b3b18a61c545cb8b5716ca3c7c2c186d50af63f2405b88e2967701fc2ea81a30e8e15ec47785831c052ade03f8791117e20740748ab716761d5418083f317c2169c41d4b3b803601fc3c888bf103a03a455b8579126626a451a8695153623bc47a88ed11f22e345ab8ae7157e))) (q (ReplayFast.packedGroup 6 0x1d4c4fe80a9071234c453a89c5131a253c35788c118ea284c53183cd05f2162444d8bc5120e02fc484890303ea07b46ee883110c6292428b8db1018a1fec30f91590f421fc43e88497892e37da172c6e7002e295c3a989fd1a6229d411f8a27044e1d6c1728a13079a0be46ab883b16ae2e445fc832303f202fc53686af1bba31d48aa8bc485cb1b9c00b8a570ea608fc51380a913fa34c453a89c5131a253c1bd88c1061643243a78a6d14c61a342c482e51e563ccc19b8fe718c90b96185801700ce12dc17283b7066e0cd4632c0d304ee3f0a172c619044e1d9c484890f0f5e306c3db899f18422e9c20c841709e206dc1724bab86f61d3c346830b11821d6c76b80df1e820edc79589590672137426781eb13361ec25bdc30b18ca3b5a11fc375047e02a25b0c01714ad08fe1888cae815334c45bd83750152284c586830901f2039c6698d65047e3cea054c9fd14722dec6f88a6d06ea005c52b86e70eaa34c453a8b6103f2145c5d58a490b0602a43a74b7b9a622dec53190c918ea1abc44a4b7b9a6242f441d8b57002e295c3738a39077e2ce2373ca830dce284c58cc78f166d1b9e541878f024227f418e8d3114ea04146b9874b1b02289c3468a6d112a29ec17c822705d23c1421f8a8303f218647488a49088a1b9c0ad8db10196328c55d883316323ef43bb8b6308be1354849825a8dcf27144a787c50dce1efc588804919010ba65b58b7b05d13a4671083df12922b5c3bb4e218ef616fc65143e587ca34aa6e4c2f903f21fe49344dbd85f207e46e44c49879a0be46244d318d522c745cb8b5581e63fca483cb55064119ee483867b24692e6e3548e21173506b60d6927c9a1f2c245cb42ef94f61ad43a7801714ae335c484890f0f6e20c43a985890d6a26344a7824f06fa0dcc4f28a270a9e06e41e682f91492405420f83211d32413c5ec83f9053a0bbc53a8a6d10561e640f98d971b1532be2018d869747037c77c4b979a1e2e6a16dc741061a0b6a471c4751a61009600b90c30382438401244db880e00620e0cd3f14fd009602c8a7321861e3c05b8a2503b2284453d8a6b063227ec26d8b97024232bc0128407080a070400c88e32049136e53990c30f1e02dc51284db148e348c86544dba18607645088a7b0f1e3bdc535831915b227ea18cc2ed044e1a5c39b911e804b1b5486181d914221e3c53989c113120c6453d87370e661e2c3c485070e06225c00c8dbd05ae017c0128fbb0ef629ac65783b71f7a1a3c0aa8af909b60ed4470845f0cde2e8c45e8b8d17222c4419182d11d210096012892d02aa0ec218cd0c30f1e446405b8a73144a313486181d9142229ec3c7873713f61a5c11382ed063229ac88fc1f91602095c38188150f122afc1f883a88633430c18c801d0f1e3eec88f86f716ba00940a283b3876647ac14b511fa1861e3c2dd8fbb03b21de46bd83df09b208643578660a23345b477bcfbb15ae1bdc77b40b78622100c09687890a0e225c38d8fa105ae25041da83e1016e0552125c2d9049544563c98cfaa2270fc43c5510d8bb61e1a884cab3079a2f8448451079316453a87fc9db21fb153c51f50f5879a2f14484883117f24342879c7130e2a0062877cab914cd33761438cdd21b12b8e010801f04b2119c1b985430a8e06ac57150e18f1e2e7a6bbc62308de343c6bb501d9eaa28b216dc309061e407416d50d98ef232846bd4d1387e6344a86bc9f30a2e27c2867c9d90a2e276a862cc832186220207dca090a2e281a05ec0bd00bd010607d8040a18728dc3ab8a5488bb1174244403f990e20c401f8f229a1f1aa42378aaf0a0e343a710cc190d5211bc3bf874f0a92406c7f680f706fd121618583dd1a4e0ecc05981731c4101fe37586251262121403f42db85b61a0a14ac30d05292ade3bd8ab70ef132165e38b4d190a0062860d0fb142141de83b8e46a1772e0c53f4df581b637d285ccde70a8513ee3578c2908de384427d84d2a16f0ea44f950b3a2c628da858d15114a535ee3bb8d7b0ef1425e3148218a12342441f183e516ba420a849c047091542463c8907a8b87036c2e1508384ca00ca6f2c2ed117d170e1b6833680ff170c3be40119bca1bac7748b290022060c03f507b8ef21dec37b82648bc31bdc2c045df8bbe17825facbf506690a56185830f052a10cc02f4fe786f63f9a723c6250dd62ca43bb818300d60acc72350778de21ddc57c84d91b6d17862f08018a0db06ac00c506b929a107a822c2f30a021b326a6c6251c462e0c6c4831908a6017a00acd4d064a005419382ff07963bc25a5c1f90d2618645c68b91186e19246a68325098a110c39b873d1695410e347870523921ca27b0c79d08821e7a768c30b0765344e1808ed11ac132a63878d128bcf0c2c2f38ae11951179e185829123d60eb41ff82dd123a410c19d85e7066d357e36686d309a212c22f3c0890616388c3a1854704363d8431885e700d212c46af5043861647ac0598d351c46017a654c30b19520cd419b8277075a0ecc0d29043003132a6185836f20d609dc149833b0e8618c402f80b101660ebc8228ca9003141ae1d683b3034a247400c90458bda1512821c0b302e605542f185a31edd2e865b88ba1203d3d461e68f50a0673cac1978d74a053136429d492187fe248280fc2ed0d3a095a80ccee9103a3972801c1211ba5) (q (ReplayFast.packedGroup 6 0x1c1c3098a3b14663a5c47a8c6311de2d5c00b868f0c3224cc0b285f10f2228f463f898b0bd505965028971135228e419f8a3b1d2e23e43db8851076e23dc3dc88ef16ae1c0c1768017145e24cc51887971b7e36245f986d50db21b6c38e877d1096160c0b28f170c0a18026c4c30912e226a419f8e9711f21edc42883b703d60cd463ec36d239921461768d79083e06344284613946e093c00b866314661e3c51e898b2212168c502447f8e9a1d3c5028a3914662de44f786931432089c3c78a3d18fe2e8445d81f70e0e06748648c7d090e2a420cec017145e2864176893312e2275c0ce8a311b7e242c48781b598c61edc56481b51fa5067663a8b4f0bb61e4c2a1906908fe14ec309819d1ec9181e5bc81ef809a306461486a908de42e43038542825f28e450285230a9e275c0908b3706f601745508d210d1a28d48748a33145e186428b85850f1e28f44c5843b088a110c5178a3300ba1a344f78b37147224cc4d489710f1e28f463f898b1b7e39f4484890b12061ebc631886316e2267c7bd856d03de1c14383849d10f2015c007812f0f5935a636d83c903f63acc55e4cc3952e2d645594ca39b7e28e2648c37115a931de17f80c506492e3e3c88b8f169a177c3c54c719ba2191c32281f31ec130be34e82ed179e3c5c4c187cd182a2b2260bc44b0a6d304e22485329823017c29e4bb38356402255ac78f0f112a568df906e8f631d6c3d840b7802e02da056c0170159263e54a8a3492b7186482148bb8c3222ea494d03521ed05460d3815092433a5449442cf8e1a0b3a129c75504a50c4e1898bb28ddb1a3c893430d861a30422e1c3090b8516be34785ae8cdb005c7d44665862224822e0c3091d3d15263868c1682ab2ad481a40d9802e35a202fc0d900bd05160a2805e8297052c02f40ff81fe017a068c0d100bd035606a805e81a7034c02f40b98172017a059c0b300bd027e04f805e803f007c0aa401d803a0552081c01d0205149618485250bde17b403e8363131e464c54945258a4a15241848ffb06c51526205807c8a4b0fa442b854501fe330c02f43e986123a7c07c80e7081240ec2a24343a42229da18dc0c918e106fe54d87470d3227f2022c2ef0dde329437686eb0daa2a0c5428a790d2a0c6c52687470a9a154447a88ed11f2299c4f48c63157e1edc0228a0120020bb4381847d07e235e41f4834320b901160df92050096285c6098a2b008a43cc2ed878d07e213d663b8bd0861f1894743878c808b06fc0258c13240a177407b85490246119c068817f0b8a0c3c022447d8e0633543c4840d8bb61e5a1a1c6eb05de2a1400b8a5b0636293428b8a8314f21a543128c5b14f20d0c86343e98dd6189464287970bb63cb451e91e71526285a1a1c8ed157e23d45738a3d0eae0ee450b82151fae28ac6978c4b0cda19ac1a1431b994a0c5622c8992861f3f0402f42ef853a001c35886eb04c20c546e78ced0dd6005c14e8315173a001c3588261061e1b5418d8e4b2006392c12782ef185e3644485890f18c61edc2a7896113b6433c4ea875321ea0be46388d8b018a1e645e982eb0bfe199218dc0070d62098436a8017061e0a7418a8ae3147e290466b890f0f6e13d40798a2c862b001c3588c74853b001c3588bd8851f02a44f2418581423e1a079d0e31705001e18780170dd61b542db8caf173a0c546c48c870d5e1d3c86d837f1ffa02a44c5914d19462424487883d0f6e0644003869713de435c4f68c910cce2faa003c3151b121abc187874f06fe02a42db86eb21b63ff48a686d5002e32bc5ce8ca3121220f40a689150c4a321c4c5890703d6197448188631086242c6318c73018a02fc1f485c1194a061429280f3000d064651189f9122228d2079c703229a1b5400b8ca3121e1edc226890d0f72321c4c58c73017e1bb4312808909621b4c3a1828f05aa02b418d878d08fa03cc2e68123035e1804390841e800f321c8a689070daa31cc05f80290152056c65e8f7b1cd61cac286850b0be60a743cf87ab0f921fcc41381850576378c8d48fb9032204fc5538569000a001c4ad41859d0a3c143c6840d1dce067c0c24f058e26411a6c4c6af1b11392e50589dd0192392a6c4c6251b121d0a6c8c03119ae28226c4c30f0c4a0c5c93090e29ab7356c2a14d6585220b7a1a9ca67037227a218ac30f0c4a1d0c712831500be0d4c32ac6af1b110d4e32a84310e9e0d4c2a34cd3921220646004caf8d5e2f62651c98b229a1da25c7cb4d08162e3a2dbc7931b010c3e2bd830e89f316dc7d7430fa2be23045c1830d061e017c18583090dda013427c86af089a124a640c3f31c010536526898b029931965418a63147227948978e0114ad304610781e897571e4c3c587890e2a177a5b0ca4d147e28b44ec8e01148113e628a84f91a223fe2480cc111a6a017a458c6971591226e82c8a448e131c4438445d38ba62aba384c0190e1e22c2167c62b12020b3a11bc23720a11b9e3a0836503c63cea278ca830ea62d82172c0df219908fe17c86190d263642054c1210dce005c52b82e507e202a42c4911514c502a64fe8d3114ea226c53686930dce08fc51382e507f20fec1f8801714ae1d4c05482271892284c1bd830b175629242788ee3076e489419a44f1938a26344848c1b1ed62e9c2788708913708fc51382e507f20fec373801714ae) (ReplayFast.packedGroup 6 0x1c1c63749d794a622ec52b48df945629e4500861911bd214636b8f1e903b1e243c384050bbd1e562c68b648023004483b4793971a2d5c3228763087e3a8a3c2ce851a1a411a32bc377174519362338fb68c27177456742cb8cea0b2c337460586da3b5a2eac64d0ecd13e62c88cf886bf3cfc62543318bb22aba18dcee3148d0c665f880ff06be18b434542c18a8e150c07b8b551e79062e23a903482f705ec0d1801c82f745240d1801e82a7082c19d40a7814e393a097c619171a2d5c4408b71063e1d9208ac3cd1dc503c6097817b147a03c41b0815318fe1d8c4848831022a062c50c8e3713ae1aa451687a3123628148528f5082a704540a987931831054e0c58a191be2054c4eb418b822a1aa40c5811502f628f41608623172d0b064eb812f145a03c408a8c7f0636181c502418b9a6204520a9ca31025e153c516412f822a04bc31186a31e8504be08a83190d5631d409784f9147a453418c8a0514660cc44eb80f1022a24cc4b88a3103162424486890f10621ee43db81531a360b043d18a19190e315c1fd8cf503f628e471f8c791a8513e6626831993de28cc0978a05063213e451c4319866204543548d8506310cc608a8e37066113e651e836122110cc608a85d513de04bc50280f1143205ec51e8361189234646f58a3282f704543c78c18825f05ec30985b5025d05ee08a86130c0a0de478d8a3d02f61a8c31184f906621bbc51b43318c0a3c6c1bc8613022a28f40bd86230d4613e4198865d08b64502198c331042e195c4e1853e89f3196c7d68217041e13e20bdc9ef147205ec0788a3318fe1a74929890b18c62b242848c290229184e3028f1b1c060452302c93d022916de1848ae081e303c43c985b68ba734e402f45b798320452078c0f1145a28c400b8a2f0b1228f43c785830eee3f843bd4319822a093c0f0c04d1c0503c60f0858501e10bd631586a9172d078608a8a310d52361451e858d0ba628ba097c7951dd228da08ac11505ea28b48748a2f0d5e04bc2c68585147a28c43ca8b1f146d04be17a8a2d025e275c2db90be825f04543578c75025e28e409089ef05da045435782f521d228d451885f500ba281418c8a3d220e4534835412f822a37c409086af05ea28b48748a2f0a2e16dc518805d025e321c0f08a3d06c245345f589070c2e07ac51b80070cb516de2db811489af1abc5d6447f88b2135c28a8bad0cc201a484b42f5822a32bc51b419d8c4e017a08ac115146606743c7860516f228120cec11514663134302874d06f2281208ac1150af628c20b2c5db07ce2d3a08aca35146627bc3498613033a275c0b28d73166e28dc50c8a05214a045430288171c422e4417a4165833a275c51a8a3313de184c3c78165147a18146a8837b08fd067651c8a35146627bc3498017145e184c08287850f1e059451e8a191b7e31fc113819c8f0b184c51a8a37190a28e43a68a3713de04145198693002e28bc50c837f044e185451e8dbf18fe06765d0890b03ee0afc0ce46159c422cec7744613a1d228bc5168615147a16341b08a35146618644d489710f0a2c34518881d0e9a28e463f92530d1e10ec484890b121e110c60d8c630f6e2de44f78f7b0c260bb438387051432089c5e78b25174d1e1630a8a330f0a28c43c9874b0c0a28141b78f948f0b18545168a330f0a20763028a048f0b0dec7aa461594661e145028a2d21d228bc51a85170c2a28c40f0901c8f0b28b48748a2f146a28cc28b861514621e3c59b8f548c2b1e3c30c817b146e2e3c3a58e5d14321ad41db89ef1b92281440e8ee88c2340d45c141e1947217c451a81e1063328b45178517063a1e3c6b990d914321b5402c8a331a4627bc34b8619063236f2302ca35147218dc51e836118fe0f345599109188e2424485890f13de1ebc4188c1b18c61edc3028a3102421bb41e6831d0d1e24cc4d4897113ae346c74c87a31432321c1fd8cf512b631c455346058f262b622dcd181156105ee1b0817b091b005c8614361947a005c4c5417b82f61e445c7875114722864502836114761ddc88e910d0b7228d43818e4714663cd458089d71a4627ba1b0c791002e05ec24682650b720d8451986251652443415582b30e261b4466584b086c312342da8a2d0f2228e43a88a05171e286439b8733126626a44b88361152e23bc47a88f9171a2e4457387b71b62397488683b70e061c3438a8713113e2bc451a8e0f03e6031433792170592061c60a87cd08c21e6a246c03302f72e3c39b8a1902f628ec3758a3314722a5c4768abf0daa1e4467d83f10692087c37986150e662fcc3a890a503d63e54071417b95761bcc13287951cba05ec5d5910d0f0a18421b0c69b14710d6e0738d8f047232e20b2c017146628e4347824f05da05942468a0506c228f463f898b06b632fc46b83b70f5e2e045b88e9703d62fa451d4361940a0c2451c82ed049e1a3c49989710f221e3c5188a3b1d2e415c47a88f9043e089463187b71ef61cbc36d898307e231f41b0448d94720bb41278a330d1e18643318cf11d7631fc51e878f14761adc74b88ef11ea2e346318b6315ce1924397825f091a19ba0b2c017145e0cfc51c8a330c3224cc4d489710e0a1c1c3098a3b1d2e23dc47c87b90f6e21441db816507960f347778c15147a1b5438e87cd0f221df451885830ba247520b2ca390e0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c3cf87c90f8a20a441387e1159a0c8c31f84f70e8e2df48164ce388522d5c3aa83c507120ccc3b38ea91672131c2c8897d127e1f14628cb910eaa0f1417d8acd1b8636d2281c2a5200e13120d6c503035918ee5c88b57078a0bec00b857b06461d543b3875b1c822e72214cb91078a0bec6718b57085237ec4d6442996ae10a462844c58c763a0a214c58d1931109e213842889771eec3de87ed0f3e12ec2628df70a65018618480e700c2361a68ac44b1ee614ea67dcd3500bd33e61098dde99e33bb400c4103955e2c740d5810298f72a4429b853b1326013402f806b08ce31ea674c425093932fe59e87308893109422444ef88c613a42778568963f1acc58f497f8e820bdc4bf4cbba4321dda253c7c50f7e129a65cc0d50a7532d6010863317e132c63578ca9800e31f20f6c1ed14a531f63128c7d0cb5325e3128e1b0dd631f647f8659208a1b4248bc6251c361bac7bf865905e6115c2268089122e2fc2633cc671b7d31ee26a848a98cf319c484433d81be0cf263cc23f117931be06a853898af0dec2f34c49834a0072614c30b0c6640cc02f833a981b0c2c4808293158a3f02303caa10c0d2fc636686d10a0212c25f7c3ad08020ffc00c4beb813a03c25d5c04d08fd2e8635784590e9e047c29d41c5876e360a0aac1c506e6055465a494d8c463b0a344c05f066d194634486510e9d1b9e34184770a8a1e340d4927c8d131b9c53d8651004a005c2bd8a5514c2253471b837d06f627ec5088f8314fe34f434490a90411253653d857b14c21b9c381802513c62e845088bab14fe2ad4870894d07e2389c0784bab93c6298400b8d3d17552e8630386e6929b15ec530801714aa1b9c53d870310b62d5c4a68a7f1b7e3844535494d8ca23e0a373c6e70ca23e0c53f46e794e61b9c53d8651129a1d3c1be837518f51b9e53d857b14c2005c69e8651004a1b9c5088bab13c62e843a7837d06ea27ec512910917dd2e860128a7b0af6298400b8d3d0dce28445d589e3024207b2373c6510dce01744f146e786161c0c2bd8a610ca204143738b790e9e0134572874321722e84819846b1ec600624a6ca7b0ca2325c4a68a1116f2246c859494d94f6278c07880170af634f45308a55004a3b6c70089fb0f4642a2129c09d129a094a5d0c6510e9e17b43a08a7b002e15ec381894b0f1e29fc69e8a6115ca2fac5d089fb14e629ec328802500ba48ac5088a2503da31245f7cd191bd629aa5d0c65114f61c0c4a5878f14fe15ec53080171a7a1d3c5f585ed15ca009402689e31bce2eac21c854f148e40cc5d090a30c692fae012826106f22eac4f148e39a7a2f12344cbeb0e061944471846f0d121a0c0f18bef1d0a34544f14befa1c6101416983b52292151a5f5c58914f600945d5ca11178a243448787b90f6e2eaa5d6cea7155d2eae38183cd0372405420f83f10e421e342e6860097430c2c3a787432066067429d865306751b9e2a78a468ca31aa45d086e70e062ad41f8878f0af6252c0788c4d175a29ec5d58650975b1aa45394bab966e28441dc91628ca329844fd89e30ca228925d1c17901aa048a5d0c6e70e062eec3c792311d092e5e3c78b9496d307e417683b91fbd04ae1bd812b17450f8e1f1836f1425193e327853a8dcf29ec357907d0d5229fc64186b50d1a29ac53989fb002e15ec52a8a611b7e242448787af0f6e191c61b81eb14221b9c1b790a717d20edc35a89fb05da2f5464e89e28dcf1aa453986b513f61abc535801714aa36fc484890b18c6306c40c857b1a7a320c012868d087610fc51282270cea117c45882ed04ba142484945dd862203e46c38f3b0dce0a4c8d28baf201a13fc36944838a86151c2ee848296ab02241199080967738645ff43e3851e03c417d857b14c6153c52483cd063a1d6c27880a914ae31942c48373245237ac8c2433d867a085c5b4853b066e114c74a433d86720f8c19e44f7819e00245f7447f88b21abc249848f09ee11fa472c30911c90f8e3a08cb11d29083656b83e304190676314819c841b16fc56b8b5d042e083419d87411d2a114c32f420d95ae085c2df8b5d0a6a197c106819c80f301a437a807893a72c7407b8f670a85252e3c38789080a3a120fbcc0d142106d64f581b5142a07dc50786991406274c3a38a1516aa285447a8ae711da2afc4a580e90d32089c59d83490e7633a433a4b3b87e21e343818ce90ced252e34c8227069e0d341f8873b16aa335461041f7940627ac0da8a1503ee2cec50b894b11f21edc5cb8a0506be43aa5cbc9d3036a285450181f716aa2e840748b9697434a04508870d15ca006423b8546972f28545aa8a1125021c34315905515ca0fc400c834f043e32a25aac5db1ca52cee0da8a151c121e4486041f7836a285442088f9129627aa0dac37f127a27ac5018a0f06fe274c6908a0d0d26089c49589690e9a284c17680170af61e3c5048a0b142e36fc5d086d71216243c0fb82bf0369252e4e98551140e3a5c6568a0c9003153c14741ed8eb60704523880113f608241e68a551dc6243c3db9169031a1a5c5ad8a7d121220c48848a6b1206145c4c489c1129615ec9288a61036e37c451282f91a321dac5b587f9018a07b430f83cd22b21e7456c8cba964b3dcc04c9104961b11ec52a435b9a6a034a189c31306b505ce0b9817a96033ed431590e495b3) (ReplayFast.packedGroup 6 0x1d6c036806f00a201c40278053043a26bc34c8093011e053c123825d00fe135a123c07b139201b4037805100e2013c029821d135e093c5b188f5037d01fe4d0807b139226d43ad806d00de0144038804f00a608744d786990126023c04a825d1b8e08840f5839b04022024463807f048e217c63186e9159101fe4da839b13720c24036806f00a201c4027805300fe1f3a1cdc30900f627241e283b7066a0db48e7414f80f62724036806f00a201c40278053043a26bc34c80930122025454d88f511f217846318b630f6e07e4564814f204210741dc86e907fa215446541a19b1e2bec0d0817880f70e944e6878f002e32642bd89b500da01bc0288071009e014c10e89af138a1a5c0498091012a01ec3818651156a2eec2e68473135a161446c86d50ef235ec0348af90d9e0e6c7a54473874a273403d8703156a0fc4328878f012601c4037806d00a6013c0288d811d2218547109265135226841db82fb16a501ee1d289cd0f1e01b4037805100e2013c029821d135e271434b824f1cd6235c40c8c1b1b02499430c8c21134a2e5403d43a58af626d464c85890ea618ec40c83a5138a01b4037805100e2013c029821d135e1a5c04a8d2124ca1b5c23987a6874b0e944d0806d00de0144038804f00a608744d789c50d2e024c047836f04ba135e11389a488e732644da83a513422714036806f00a201c40278053043a26bc34b87030ca2135c45188a716ae318c6df89b90c7620644e2806d00de0144038804f00a608744d786970d5e11cc0f58dc689af26d464c85890126024404a86010b9a1e341f884d70e6223743db841c89af1b5436b89b90c4a230426b8e43133118ee4e2806d00de0144038804f00a608744d786970126024404a885d114a235c3978703193215ec4da85890c0217343c684c787e210721d2c9c504aa26e4357806d00de0144038804f00a608744d78697074a07ac23988dd0f6e13161e6902088e7271404980950e621cbc36a8dcd0ca10e964e2825513721abc18e806d00de0144038804f00a608744d78697049e024c04a8dc71032235c398872f0daa194400b8c7c84ab01b4037805100e2013c029821d135e1a5c049809503f21b5c5b88eb90e61053e036806f00a201c40278053043a26bc049808f029d0876038806f00da014c0278051043a1f3a123c3b7204108761d2862b043a272412389b9138a024c04a86a1098a25ac0f588f50cb6318c37d4247843a131c4e4421d843a091c4e6862b012601c4037806d00a6013c04a80510af62714239825524ca1b5c39888d516ae214462d89a884ab15ec123824f04a913ee3a98c9888e7091c4e2824f0d3a26e412acaa1009a13ea123c21d139a024c038806f00da014c027809500a2271412392650dae1a74398821d139a26844e2805100a601b40378071009e091c932869d0dae18ea123c255043a27341d2862b0126024412383b70cb61b5400b89b10ea641ac3b24247848e1c34239468b8126023c73d447384aa0e94315865b002e3c3c369424784aa268410e89cd074a18ac127809301223834345868503be091c1e6841f10b610a44d4847317491a2e12a83a50c563412239c62b0d061a2c6528145028211cc00c468b8cc21b2c21884cd22e63ce231dcebf11ad095612788ff03d608744e689a1074a18ac049808f01220f344e284c5083e272442e885b103220c431d82550ed60c844d4821f134a0bdc3428cab0d0e2fbc6538ece898b1a84262896a8bc31d1c262cb351b8d087610e89b90c560e943758659098a178414a8c068b03386c48b8f212369131612783a5043a26e400b8c96843b131c4e489c50d3a160410e9021076e131210ec3a50c56024c047885d10be2064631821c898b07644d480930122025434586d50e62235c46e88190f6e371c20e81eb07e61312345c78f0ef116061d289c50d3a18dc315824f012602544d0807b102e2d8c40c8b9110be235c48c90210e6239ac4d483b70daa1c0c6c9877d0d061b2c5638ffe898f271434e83a50c56024c0478a9711ea318c5b1821d9cd6087412e43a5874a1aa44e444c597d226921d2c4c511ea2d8c1d244c580a2014c036806f00e2013c3528e9724c90f1654b8b7d20410f0e225853a874b024c047868d04ba087c352824f00f618ac5708e9508ea1a2c2a18bb30a8d0d0e31285808667015c74542c780be14e20b0c06b13862e1a087c2ef0cb501ce8a4854a80af18ec214884517222d5c3aa83c505f60e2400b83330ece131c4b18b2d16360c8c1e182a50f561f243f987e31016209c02b810f058e028c039813f1dc6157c73c897511020414262896b1882058430f8243068501ce03983f71bc646a2087ca571dc6292202bcb9105f62d5c1d28b2d0eaa0f143b383c308520ccc2638b1b054a015c46587c50be2148c44e810f131a3144372410f96ae1d541e2876717220e944b183c308520bec5968333098e2c6c15285f10a4622743e4882710161eac3f18323108a13dc163855f1102043c2628f5912d50b1e3aa83c505f60e4c87682c71bc5258e5ab8755078a18ec3b3801717220bec19180bf0b0614e4786482994921b5c52145999322254c55443a5878a2d5c3aa87670eb6005c5ce859919be34f431284590749166600b863b085221145c88b570eaa0f1417d8ce314b224ec52789630b320ccc3b38ea9098e)) (q (ReplayFast.packedGroup 6 0xd3c4b48e7305f20f3441d884116ae2e4447c876715621dac67a87470b1e0a9431f8e7e869f11cc01b8991011a10a44b0855312fa00f44c2834f098e210447c81038e8e1a3429c810308de3ed488244c7811a25b401dc03d130a00ec01c834d05ee2b844c4434f88e61d4c2ab8037132202344b6842912c2154c4be803d130a00ec01c85830b66270c10884c7069e0d3462583f105ee25c479590b50e86310c316862f029636ca263c037132225842a9897d007a261441d884116ae23e45b287630e8e25c43468c55160234a2214c03d05822612046c037132202344be8429007a36544c2408d807a26142ed9279011a2622239c037132225d4263803d130a11cc160896488e700dc4c884730d422632263c55112c111ce01b89910e8e23d45b184c6878b11bc3118e110d4a1c5c343900524ed0b06356846f058100de01e8985006e30621a8c01712f100de3c7898d007a261401b896504b71aac23782c10a8e2c1c5718ddb1fda2eb201bc25b13021a744ca86d70af625f401d8037002e25e46698cd684b700f46bb8984807b0d441e28ad306a20f14331803b007a096c30b86191312260417784730cee1c0c309c7890f0e41e4742425b807600dc8df88c5103611cc4c0861304b6184c8df88c510820d4431d83731ce518ee1a883c50e99184e1a883c512d23e248df88c512ca206c263c03b006e30044c64473918a206c1a883c5007600dc3a586b1131a30044b243519322263434a8a9b078a00ec01c803d11ea23b45738abf0cea19dc4c4873b0e0632143c4896d07e20d42214c55312c10f161e2899108e610a4263896c8b4f30045b188f512d510a62d38981085225a41848b83131117863138a928b4f0f144c8803b007a326a27dc6170e85131e1e28991007600e43a388f511da2b9c55f8f9b237d13167a184a388b2067429d4429878a264421484738d2a2632214c3c51322198c01d803d19361d1c4c088ef11ea23b45738abf237e19dc73986170e0626243a18b91062240d44b880570772011454f897e878b0f144c0803b007a005c3c7857b12f226544be898d0d1e36fc4848c1b174d0fb6562829307d90f1601d8037078a25942148969002e1e3c2bd8979132a25f44c687530b121a5c6698bc488530f144b2803b006e00e44c68697180220543578b15157e246c8df8f9b12d90f16358826112c231344ca80370072005c63a897912fa1d4c2c481b916f225a45e289090fd2153c0898deb12e9084e6ef821315ad096e12d8964874b18a43138cb887370c0c8ee423b884a21d20a0cfd9147d02564c5875714b5024e39987530cde294a048ca6313ea3e64600408f880e0ebc6678d35029501ee3468659150d01c6149828b02960504252806a80df3ce44b7406d8d56128c315870d1d0a1b9a029ce852091014636b8a5c809f013c4e4807b133a014462689cc80a301ec4ce804f139201441bc89a106e6269417c837d13320f34262885d10b620c45ab8323178602fc4d685390b0613ec3b34051809e272403d82591339013e028805300da01bc038804f078a4994047869b1389023e4e2805100a601b40378071009e0f14932874711f21edc47a8c63012602541d287310e061b5436b89c1139a023c4de839b00f6267411d80930122131c1cd903b0f19023e028805300da01bc038804f078a49941d287030736023c331920b0d9a18cc7a287890f2210a21e2c39b011e01c4037806d00a6013c02889c508e60f144d786951382189454d88f518c639ac381920b0d9911ce23989bd078b0f144cc84d788de274a239c6d5138a024c04a8695197e2a6a1e2c07b133a1acc038806f00da014c02780510aa226b45ec87ce873701c4037806d00a6013c02887cf00f626741cd89bd0c562c9a1d2c69b152e2cf4735439b80f626740498095138a1a541e2839b139a2a6c47a88f918c61edc39884c50daa1b5c1d289a087371a5404789a5012602541cd8a9b07e623d44d48c630f221cbc381881c878b0f144e68429938a1a5404789a5012602541cd8a9b07e20fcc47a88f91352318c3db872f0e62408438186d5076e27045ba828b23860ff656b877c878b271434a8745012602543ad879707362a6c1f888f518c642143c443a5938226e435985a687371d1c5be91ca84ab0514035408f84aa0e6c4cc8551135a023c33689a8811f095404789a10772408417d885d10b620c421483231cea27321cdc2550627176c6c7425580f626744da855319222662123c1fd0c91023e184807b133a0dac0478091048e26642a98551136a26b43098e63003230747fb823907e2224407491cb10ba1fa408980bf0a7239a419c8f93066d091e03d899d06d60c4c56a421d81be24141088ff0829f305c81a407f8c62316a03dc9c500da01bc0288071009e014c10e89af00f6272434c8093012a01fc4e6814f134209543458333153626e410f82271352270447a8625134a100c1888c630e5e1cc41b487030daa1b343658f2d052213fc836414f863a01ec4e4807f139a01b4037805100e2013c029821d135e1a64049808f0122025454d85e111ea23e46318b630f6e2b2412e9021083a1b5c1108227077e08041fe884f100901fe036806f00a201c40278053043a26bc03d89c90d32025403f8791029e42449328e97078a23d41db8c6316061de20a7c9a10eb6053a03fc07b1392) (q (ReplayFast.packedGroup 6 0x24ec48480310eda28241db830b06f62a8419a8a5304ee1afc4a08a1c86b71d6c54a808d0e66295452b800714a21b5c47181ed13e61ebc75f8647141207ac185837b1e660ce419a806706b52a562bd8a4f152a28fc2a789db0af6293c52b800714a21b5c54a89c7121e1edc48487af03da27cc8848a0906f624f45298b7103d62aa45f48335143a0c2c5f54aa983da27cc0038a5114ae4424504837b127a294c1db8aa906120c2c50e8d6d01e12aa62bd8a4f14ae001c52886d7152a271c48487af03da27cc8848a0906f61d6c49e8a5316e207ac471890b18c62fdc3818a550672036c1adc35b07db18cc1f64a9583da27cc0038a5114ae44245048a550eb615ec54a812b01be0dec3a78037090e3b6419c89590a7e09dc0ee8b0e952b07b44f9800714a2295c8848a0905da295436b857b149e276c54a83b7077e179c0784a95a43e1d924a8c30b1a6a148c1db83cf07a218bc4348cb703d60cd419d8c2901c2017c6068c49199d238e00381ed1d8e295a32ec6d705da254214ec3cb0f3d07b614e86b51b0a293c0f68a3f0242366a14ec1ed0cba15ec5ce41ed83da0a742f8865d0b06313429b853914b610fc05f88e314a6295c0038a510dae30c445c86c11692242c55983cd0e6e0c8a471cbb5143a3d7c418806d12120094471465d8cba313452d465d952a19745294a9594ae001c52886d716f2282449d868f0af6293c1e680311212242c48787af1062306c63187b70dda2dc4618897703e604843d189db143a3d7c74c8d1b018e237c1fd895b0dcd19760368a54853b15ec52740078af6001c50486af11820a74026865d08b22f6a32ec57b149e001c50488c121fd0a7600381ed96f22822003c57b149e0a7451f8d9b107207b40128625063a1abc63e8b9b000d0a766c0878f03da0234012829d0cba2a5214ec6250d6201b414e865908a6439254ac31d0af62eaa32ec1ed004a36043c7808d063a20e43578d4c83db360452b8aa913b620e44f982ed152a287417c878f14b60f3418e857b149e2aac48381eb1a421d245638ad30cba2edc31281ec95a711342bd8a4f1b021e3c18e8aa913b62a5450e8a5b14ae20e44f982ed155608241f980f1158e34c407981ec958f20e44ce4aab879a15ec5ce85fb20d62a9a554c57b149e36043c78a5b152a28742a78a3f154e24244188deb1ebd2a9e1e6857b0ece238c55885830c4a1b5429b85391baa1d0c22d8bf103ca02d254ac57b149e37c44ed90fd0af637c418e8ced1755274e1068dd892cb3f3434b896510b1016e1dc89f300b639424e6c08d038200644e687130e8a1e5c4e98a9b1f7e294a4e9ca1d0e6e23b455f834b01d22ec24e6c713129527262ed878c91c3238487149c58dca20441174855a06a03fc79d433d86f60cf2150c2a110a927063818ab4937b2cdc01b8afe9377313473b847f133a01324dccfdd08fd26d681a836884271acc10949b18d663764109c31516ba084a21cc4390c9a09b469949a981be2b5c3b989a8935f17b468649ad80d230f2302c3090c0926a61bb904a934b15dc1c949a188a6438a4cecba108fd18b6316918292bf267434e895e933b27f43498a7484c7116426e84d504c6377a4ccd221024526562048e5e84d703840ce826b00d5264610a86b31bbd26363538078835706ac5df49898c661b42069c6270c52034a4c2c16d0f41260e08b853a93033c2c61a497d9a521d8a4bcc2f921f125de38391aa92eb3c0c7ed84db8e2a1c4c26d45738ae615bc3d5858b0c5d14a60db81b30a5211ca4b9c23f107525c61d483c292db0f2c7224011977a1ac4008496999d629124b2cb15157e3162334c6fb08e516663558472873719a470e8648800b00141cd404f809e1662281c04f0a05232602788c88977013c25d44a7809e129a4b1c005009e2b624b0c04f000a31c2492c04f000a30ba2bbc04f0aed244e0278c1491bf013c0028f6091bb013c49248d9809e00146eb48c7800a013c5a54015809e001400a489d809e00147be4891800a013c7784875809e44c242ac00513051cb6002872c909f013c54a484b809e40da40ec005009e2c4a35fc0050d7d0b46027800505a11fa60278005242d1f4602790388f9f00144bb47cd800a013c6b847c9800a3c1a3e3c04f1f2d1f160278f8e8f83013c0028b328f5b013c42547ab800a365a017c005009e00ba3d4c04f000a3ada0cbc04f032d146600285188f4b00146cc47a1809e22723cfc0051c7d1e7600287a8801f0014007479b800a1e923ccc0050f391e1e002804f1afd1c2600287a08df700143cd46e7800a013c55346e5800a013c3e846ab809e00143e6468b800a013c3d64687800a013c3e34077800a013c03b463f809e1eaa31dc04f0f9118be02787c4898f013c3cf4473809e1f02214c04f13750f0e002879886c3013c555435195ae2e1a1a7c8df14e1049655f8914820725cc51d40958d5a18ac384408d812a0d8201ec69914e900ee0bd85468073034c9108124806f3a5406f83c2800b02344b6803b006e26440028473007a261442088f91d2e32b44c04005800a210447c8102800b00dc4c8808d12da259421489610aa625f4002899508e600e47398c4b12d225c41ee8f46820711cc0028995006e26440468965085225842a9897d0b6a00f40818984800b0d440278037132202344b689650852258400289130ea6) (ReplayFast.packedGroup 6 0x89c85c807f08be179c5d383b7021a2312084ca710bba29e4541868f03d215ec08440c794e2177453c8a830d1e07a42bd84d3018e27a4084c1210e9e0dec17440c789a628ac53885dd14f22a0c3478a7f03d215ec5338017000e04143a781c506f21d2c1a98ae3142e2adc06380e9021215140858e850efe1e0c51e82911772438c1da8113875a02cc0a28d170b8e14e2063ca2b05f2041453c8a7115061a3c533854109e628f487185a508be11944618c1b11ae1fac6d580c7022516962a185471d0a247479244f397922e14625411385f229e4538868f0c32255c23288bd118623145738b8d0fb21ee442086ed03e63a6c5e884730c5e0fec3d487ab0f3e13cc3fb85611a85031e1e580c702260c8c023883321722b9c563454185f229e4538868f12ae17342e785f30a86117c23288bd118a306c5c68b911082235c3768bd10f5236ac3978473081e2f2a269c1e90bba29c453c8a830d1e29fc30c874f06e60dbc50090f105da1d3c7ee857b135e38944ca84d30b4a117c2338541206a0da410f825715fa19ca342c68f117a23545d48cd112b61e6471a45dd869e07a471b812114fe15f600b862b0e1a1a14341846d08d2357c1f6c2d30af90d3e1258c1885732c245cd424b88de15ec2a1903f1c061dfc15c804c83d329fc3b686b514022a0c17685dd14561aa453c86af14e21864346857b14ce005c003834f05d201fc1858b7b00722e7452687030a2e308445d88bf117a190c0f5888d0f0101fe515822701e21dd46974039802e2b941858aad00720084319829317721ecc6af86cd04961284933907503d100e603f803885d328045158a8305da29e41138a710c32299c4ab8a1721e20be445f901f05d21c1440b881516c6418c5c68b91162a2afc42f8c3717f20c9433a8f87179e1b641e584230142213a1a7c76d0d6a28042ee8a2b15060bb43548a79044e1abc53886190d1a15ec53389e906a6071438183db069e285c8788f010a9e205c11f8a4c87b728ac0788d2f07e636821a7c5e706162b941db83db083e0fb442e895918363d945a28674838b27a450082ed145629e4538861918420d3c45f88c5147a43c43db81c50bcd1db635a8a010bba28ac54182ed0d5229e411386af14e21a342bd8a670e921db459b89e906a62b64381871512ca3a148894ad98f12252c1f88da11a5d1db65008a8305da28ac53c8619142e43c47fe876d117d177653f86a90d6a1abc2d185dc95a7100c5dc45dd95a61d2454186a914f21ad4357868d0af6299c2ee87030e0a1c1c56a8a3d08060c445dc8d3510a92b565008a1714e243c41768389077224645bb883317220fdc5b1885b0d56097c6c18e648bbb1ad45008a170d5e29c48788ad30e922a0c17686a914f21a342bd8a6712ae49bc36d85dd01e22ddc1dc891907ee0fd44198b9118c6216c397841f036e1e7a2eec2ed0c3217740de804d043e407c40b881510322e3458a88d70c9219cc662872e95a7321453f4ac788be2ea233ec7190e963a1433e8542956f15ec8774aab810a101c8e04aa98c4e316a54ac4870a7d2a3e0ba817a821f18940874173876e0efc47280f108062e940b98b6693af19c47ab8e1c8cd30314065866888e311c4660491f81aa119c48f41598b7a2b5c2d58fbd02b2309a4e0c649087e32e2144c5bd15ae16ac1448cb491cf1c0c5d4465780960ddc7a08df50cad238e8088746905f1a7c0fc882e86b7066c0d18128864f0f341938eb3064202fc3248737087e2f920f6c3711a11060651f854d149d05065278e5d14a9016e4b18ec0800f295452b81ed13e60bb42bd8a4f06b6296c3c7800714a2050430a8e911c42282407883b703f2016c17d8fdf13b60fcc6b98a1c8283295c0f689f305da15ec527835b14b61e3c00381410ef21dec55b86f30302238c50481d911ca34ac0788a1d06f60fcc4ed8e5710ba20f487d90b091c70d6c52d878f02821dec2bd8ab702ee056c3bc86d5147e295c0f689f305da238c0038a51127607e435f83b9079203c45d28a1d11ce1ebc40c88311356309425348e786b6296c3c78141000e29444718a5703da27cc17687790daa07e435f83b901e2235c5fb876d8e06252a0a0ca5703da27cc176835b14b61e3c471800714a20edc0a086d50de2340450481f90d7f3ad442e88d7188905061db8a5703da27cc176857b06b6296c3c78d7b15f2152452981411412076407888fd190a28720a0c00714a20d6c52d878f0af635ec57c854914a618641db8a5711c607b44f981f90d7e28746b981408d7f0bb417c88bf1fbe0fc44e0435b94aa15ec3ad8a57149e07b44f9800705da2a54046835b13b61afc8db8bd51cae28241db83f106160ebc1d68ccf04ee0cec67d80e48d7f0d6c4ed857b149e43f452b81ed13e615ec52788e3000e294436b885f18c62b242868bf70e062a5442e87af1d7e282442d8b570eb6023452a893b12a217e43b6435b86b6217447181ed13e6295c0038a510dae15ec1ad88d71592293c17686bf0bfa2a543af841e86b70d6c3ad8a95011a1ccc52b800714a21b5c47181ed13e61ebc75f8647141207ac185837b151d0d6e3ad8a95011a295c0f689f314aa001c52886d711c615ec5ce86bf06b63afc38187150e1a1c4c50489d711ce006407a8a1c86b715ec3ad8b9d06b61afe3ad8a95011a295c0038a510dae15ec52781ed13e6)))) (q (q (ReplayFast.packedGroup 6 0xae404b8017000e0554090825d076e3f9c19a8277075a3b443c1889902f62eba12eca2114d227dc113912b12860e243a985170b261d6c3b38a6b1212242c481890f00721f0c40c8c6310c61edc381825d0ada1cac7ab804902be12ea129c8c1005d07d630c84d2819b0554017831d0572025c00b80070ea6164c078854f03ea1b5c36f86dd04a6017406688c124a5033628b890912061ebc3e1886316de15a42b689a3027618fc31787e310d20334224853284a727544f08b79077e35b44e841f5805e05542a780f1012e164c0fa89d516f2094c4e841f5802e001c07887530a2e05542c98523138e240c431856d027204ec4d1890b18c624243e187af1cfa153c017831d00ba1a345b78295058607d413a881d0e610b0e2c982950972143429987a70e62033416187e10dc90a5627184ed0f4d07d6017837b002e001c3a981550a46271c48487c3063a0ae404b85170b260a5429980cd0fba1f8c355863f05c607d213ac1550bfe005c00385170ea639f4271850d01e2164c29189c71206218c2b681390276268c48487af0a9e192c13a847317821f24674843a84eb005c003875302aa148c4e389090f5e192c48787b70f8600bc18e82b9012e145c2c983c704ea1f740668533084a0f14588881d22b6106a1e2c1f10e1221da13ac64b0f9210ec323842503e21bea0facd21024229a45108c2313ed043e64089d0805f0ae4087802f03ea20e41e241f582aa374c087c1f5005e0ae404b8017000e1d4c28b81550b26148c357827521a2043c4848bc4821f0ae40aa88310a9e1dac0f5810f13c509d63578017000e1d4c05488390686194451282f9178a0f34484890b120e1fec63181eb0c2e196c4fd86d524e107d601782b9012e005c00387530a2e05542c98a23128e0be45e283cd1a32153c484890b121e241c06589e10ff6318c3db81eb0c2e20e405489f92276082417681f503660fe43cf86af0686196c3288b7e805f055400b8007012e0ae4287857d0ea6164c0178a23128e29d417c8dbf0dae0f348848d190a9e1694484890d120e27e405f80cb018a278430e861b0f5e20f43dc863903f6372c4b08669035e152c6dd402f82aa005c00380970572143c2be87530b26148c30c85410d6a169417c82ff1ce2289c633843b03d64344017837d0096056c13a8dc11df1169600b80070ea6145c0aa85930a9e362c36b828e8afb1d4c28b859314d2250c51085b105de34642a789091206243c062883d0ff6218c3db861f0c421e6438487e50fe2152c2b6857d00360fec80a457d81de35f409e454b8fca173c2e886e701de3a6a2a0c097002e001c28b81550b26200430c87530dae319c4bc8d8a8a1f0ae404b8017000e05545018a0f12563d245068a1309a71d4c28b85931b7e1b5c3478c671212242c6c5843b039a306c63182bf060a110c222800f0f32256c43c86e70ba2127473e43c58686284215cc25b03c2148c55086a905820ae204bc097078a12ce58b8e84878b1a0404b418b8e2e1c6480d8019200a32240c5854a863311dc18c854a852b10944394127802e05ca04bc127052a005c0aa85930a461e8c1e2836f1236025c34681eb02e6168c3d843c5802e001c0aa859305de242448787b71002374c1e6854f04822f844e842ef8ea6335c3b38bc50966421a093c3750e9e03e464e8c9f024d0a566f88155052a153c676834313c50a562918b7906de215c2f08854827b028c0ae813c82ab0a5450581551d5a148c00b8c2b05de20e45778d190f46287a177c29502aa0bbc5308343802e32c2177c1550d5e134c1e28154852b0554357850f09a605543578a6105de18941a18659052a1d0a287cf7702ab055435a86a90a82143c50f85a314c1143e29181550d5243a4003851714ba297c615850e8a83148c0aa86a921d2001c28b8a5d14be186435a89f50d1a298c36b8ead141615046de8a1e82ab2974291815521d2297c0038c2b0a2e15f450f850f94c61a3c30c86d71d5a24fc3b1843b1b1624244858443088a0c0c18280050f5e306c63186fb110a256c402850f11621cc417588ea8afb246c2a0ca630dae3ab4505854112122aca2a0ca0b0f5e30dc3d189f482ab005c2918c2b02aa2972269ca6100da15f20aaca630dae3ab4827874f0ec619444858c63196627d40aa82c106f2392a1edc70910450d4e6f7852f118d0ba60a583ae83d31f2432441c58c3231e46104113814615b2086c2f912e60ea2063c0b10a8901fe063807f03d215ec00b874f021a11647a18dd9132e14ec1d28263033a0dfa086c10d02422adc4f4410d80fe17740f48017021a23046548a7e821b2a0c50082ed018e28ac2ee8a79044e15ec0f4874f06a60dfc1ed807f061642ea084c30b0c52083c83f810f1a961e32063c07f03d215ec5338df113d21d3c1b98fdd06de11fc55c407f94fe29c42ee8a7903d215ec533801715061a3c06387030e0a1c1c03f833f0e9e0dcc7ee836f15aa28f4201831115a63cb44e58d591bce0a4479284671282051468b921b09621b3a03fc10913d2177453c8a2b1506031c382870314fe07a400b80070af6255c1a9807f1686285c55b82f9021603c40468bc910ba216c41e88451b1a1f44697410b8af6005c57189af15ca438c7118019080a0a440898f2480ff17740f4874f021227a453c8a2b14e22a0c3478a7f0af6299c500804d06fe) (q (ReplayFast.packedGroup 6 0x9c47788f511f2148c5ab8c630f6e269c15c83c50f410d3e00b8a50862f0c5c8fb41ad8c461a940d68e110b9206a45c441718c5205c212fc5370a72115406b806a80ef01dc42942219f8a177a08fc9a112fd042e30c8ba70596271204bc11f1456097c1108a23012e27b45108693021612e44ea411f812e047c085878f0e9a0dfc30a8a2484bf047c0858097009a1abc6908459091e0dfc23384a320a50886085809703dd057e7168742812f025c2bd8a1e812f17c4626811f1456042c12c86b5002e025c6ec845904c6265a08fca1b0af6287c4e7810b82160884501410b82be042c3a4811f01be3b5419e8a1d14422a845118037137a289c19c8a2b03d615ec6338a1e8443057c085874904b2057c08587491a4227b4510825f14560884513410b823e042c3a7425f8f1e057e08f8d23166e27b45018d81144e2884512822114563a440af4221991644220afc11f1832288c6c08a210c322cdc5018d2313da07e43a5868d1432289469d89191d7a1b5441987770d820a244e0411f823e1d3450d802f0f1e28aa08fca1b005e28ac3c7811f1b02288208fca1b005e28ac3c78017144e0df44f682ed0af60dec50181f90d3a047c50c83b90d7e1b5486c411f943600bc5158a2706fa27b434e837b140607e43c78017143a145c2bd8f2905da287c082892f1832288c30c811f02be192445b88b9171a1ed440d88d5129614cc12f8703019601243958dab0f7a1b6c263415f8d3a07e41768443088a088440b885b04be01243dd87bf0df631dc0628833106a1b04376862f02be06dc1e587ca844311142218b8d118e1bb4334411f8c321a740fc82fd0442407c40b8b8d172222d4323410b98ea0df44f6837b14063e0c5158c8b144e4424510847f023e377204bc34f002e28742bd8a1f1442289c6df890b18c6242460d87af0dae27546458a231ce225dc6338619186210fc25c89ed16f21ad450183cd03e6289404b87030e2a1c4c65e80190a12142c0c38489138a117c3394097805e286c5bc8a0319161d6c085853b190e025a25cc017143a15ec50f802f1436289c6df890f0f6e242c63189090f5e1b5c645875b125e44246598d831162280c38186510e7e14344a844a7904a1eaa116c22d07f20d22101c59b098d06ee101800714b22a6c4778b570d2a23d4631897711f21edc5738a3f0b3a166c49d88db0eca1cdc2128093098e3d5c1758705083e1aac3fe85510375024e33189630dce1ca42728092884b23e43db88ed157e0fec00d84188407001c52c8027147e16742cd893b0eb61b543b086df0dae080c586862f14a2226c3128809084a2a6a14aca9b11f21edc47a8ae711de2e4434a889f06423acc17e82c9045e19c2101c203147e167449d859b0dbe18bc40484c70ffe1b5c5288b0d0c4a1b540038a59004e27cc46d82950e8e10964778b9108490a5636b8a510daa1a9c4a68a090c4a001c52c872317ce287417c876b0aa23f7c5c883fb10b60a52101ca3f0b3a24ec2cd86df0c5e202436b8a51161a18943ae86d5000e296401381eb0406140c0ff82fd1be6127e797852719ed112638f818d12c5109652889f30a5a1acc7618a09093e0c8a0c6c417031a107a1e3cf570ce218bc0e48be28587001c52c8551147d009e46d86a112d60bb447a88f918c62d8c3db802705720f1416184171c161d842638bf71592220c6f042c385da25ac47c87b711ea318c35082c317ee1d8420f81af1d821d6c2848b9d0b063d4a1e2c3d122950b0e1f882c285c7170450342c38e061d6c4e48b9c85731b747794027804e00ac12f429f8e3a139c3b286ab079e11ca14ac1bb083d09d636f829f0ec9034e069901284bb0be44778b91064623e43db88ed157e0d1c5e88d1b0c5e0284715425394be154c64889e0843329140178a790f1e04140fa8a6914ea2cdc6918d73141e27e44af8a230432217446b82530e0630fc4a5902e84a70bb4522802f14f21e3c2bd801714e632cc36a87791af60edc650841712963f448894219941e0be44fc8a6903f2251c3d78819106226ac5b58db1094d07d602c857b002e29e40178a450d5e1d3c6ec845917b237747a18993135a171c314819d0dfe098c0bec2191bbd05564e18dd882132cec29c853b09b2171c0bb8ada81fb33b44dc8d20819b0a4c6678d171969025e05f8c7280bb02841a54039803217640be402f8af60554400802f00ba17348f98b7902aa005c00387530b2600e43b3890f0f6e025c4608b8317d9025e0aa8593002e001c28b875300721d9c48487c301fa00bc02e8b790572025c06640fd805a00a429940cd8b261d4c3b3890f0f6e242c63185f50be60334895841e819b1b5c4af8ac904e900e6017805d0b9a47cc5bc8155002e001c15c80970eb60edc1df80f11ec6033407e8dbf0dae257c4858c630a9e17cc74080391a8103f604b82b9005e01741df80f1076e05543ad85cd23e63d8c0668a2114d22de44fb82270d2e44ac2a785f313be00e41bd83350e5e07ac7d340cd96f2230455486af009a42e42358019021203f202ec1550a9e017415c802f012e055400b8007124627544f081f513be03341858b8313c5017601780cd02aa0ae404b8017000e1d6c02e825304ba36fc36b890912161ebc6318b6f024200e4659827593da07d44fc403986f61c0c01c865084bb094c017805d0d1a0dec59b80cd0616) (ReplayFast.packedGroup 6 0xa7c79b81bb0986148c223429f87a2103c26384bd0e61024e0038a590d3623d42444031800e296434d86d70e8e23bc5c68075162223d46318ae712b63ec415f861911da2afc5ab833f12760e3c25c82b915921cc4175809309863cdc01882bd081e28240fe8307069620144ed80eb0d55024e34d86d70e8e23bc5c68b1111ea0afc5738c6316ae0fdc3af842501260a7c2eb43f78dae3cdc01883d110e90ae61c7800714b21a6c36b874711de2e3403a8b1111ea318c573895b1f620afc4768abf16ae24ec25e82b91e6e3b7401883d110ea131c1d483c587f61b9a15cc6d7000e296434d874711de2e3403a8fb1097a12e41c78b1111ea0afc30c88f90f6e2b9c631875f084a024c4038889053e275c0dd87210a46107c1e285fd0b3d0a7e34d874711ea318c36b8ae712b623b455f88ef17222e347658d691e5e05ac3e04075800e296434d874711ea318c4778b57171a24ec3e38a2f0dae294c03a8f570e563a0417382b9071e0a7c39986470c8a0fdc25e8a09079a3cbc018842505a205ac3cf87a0853f001c52c869b0dae24ec3e38a2f14a61d1c47a8c6300ea0ae47408aa5097e0a7a1fbc00714b21a6c36b893b0f8e28bc529874711ea318c03a872b05720e3c1738e811eae0fdc4768abf11de2e343ad86470c8a12f414f8d3f0e1a139215cc00714b21d1c4768abf11de2e343ad861d0946191c1f881f314122954185862b0e1a138a03aca53000e296434d874711de2e3449d87c7145e1b5c52a862b00ea071c30e864703e62824185890080eb001c52c869b0e8e23d463186d70572139c39882eb12761f1c52a80750e060fdc52988ed157e23bc5ab8b8d145e1d6c1c784b90e66191c32284e514120f34797803105a205ac26187a104ba17c41f887971da51396315831d061607f4402880d04620d241f884e38f1a2b4476982910977177c3cb44b99276001c52c869b0f8e1d1c4778b57171a28bc36b8ab1154a2824185829f09f6130a14fc93b000e296434d87c7145e1d1c4778b570dae2ac4504830b0eca0f3c1db8aa502da23d463188ed157e0e3c2988b8d067e131c40784b916220fdc1188349081e0fec395829f0e610fde0038a590d361d1c47a8c630dae32cc56484e705710e3e0038a590d361d1c4778b57171a0cfc36b893b0e6e0bdc39d82f9154a1d9432384c3141205b41db83cf03d60fdc43a910b138d0ae60038a590d361d1c49d87c7145e0e3c1e68a0906160ae2251cf8106060d2215cc69b0e8e23e43db88ed157e23d463188ef171a1b5c15c8aa50e6e14c4385889d11a2006c1fd8813083a0d2417684a285731a6c3a3838f079e0f441e683b711da2afc47a8c6311de2e3419f86d705721cec1818647098612e643a81eb049e0a9c01342b98dae14c4385889d119a23441fd84c710260d2415c84a39f0208c21fbc00714b22a5c4778b8d05461b5c34d893b0e6e1cec0e68305154a191444884c313090e3e4768abf11ea318c4778b570dae1d9439b8531084a2272183c1eb1276001c52c869b143a1f1c517830b076e128c51f821d054d0af60038a590c322fcc1e68a09087e293c0038a590946154c51f8a9113b507b62a989da83131acc5ec41638c2e186452886b31e85030654783ac8147138c477805714b6028c1f98a1d018204fe5c78a548183295c05183f3143a062452b80a307e62874060800714b21a8425d89f28183138c477813f149e030405183f3143a0fd41fb800714b22e4456682fb07720c8c47c87b711ea318c4228a571276107c0b181b903da27cc5b5879f0e5e2b2415e824314a50af617d8b6b07720c8c22487df1042153427b41ed883e06e44ed81630c6e24ec12786f914a607b4152829b0e560e5425c896283db1e7c397873108921fbc4038306827f028c1f98a1d09c623bc5c8813f1ca103061c480a307e6287427188ef00ae296c1dc88f90f6e295c2468b8f0182107c0c4c2ed13e604fe527800714b2154c64889da8183028c0038a5909c623bc5c8805714b60e241f98a1d091a2e3c5278acd03d60304728893108b23672060c4e311de015c52d838901460fcc50e848d171e293c0dc89db035e0bec1dc8b91064602fc0f640a389c623bc5c88acd03d6015c52d82fb07720c8c47c87b711da2afc4228b8d14ae0e241a38419082e38cc4f982bd05ce1ccc24680a314a21acc70d40a3835e058c1dc82fb000e296449d81f30d3603046f1838f0312028c09f87f10fe61fb4384863f1226110432240c1800e296434d80bf1276209c411881f0c76244c32284410e1202840608c4b13b607b450e42bd8772138c47c87b708320bec4778b910646058c1a38acd108a0e4415e8e1289c7295c0038a59152e2a6c4b58a5114a627cc6568a3f0aa20b044ed44d3995a28fa25dc00714b21a5478e8a53195a1be42478a3e8973028c6f644a3876e07ac0038a590aa2276c2518a1d06123db2251c00714b20c74151869b0dae148c49d874707a223bc5c68b5709461b0c552852b004e191430e88748947001c52c869b0aa2276c3a388f518c623bc5c6893b0f8e28bc18583d10a9a0a8c36b87332372131c44184a31966378456444a3876e07ac47889f2891f15444ed4489800e1d1c52c447f802e001c52c893b0f8e2874745801716ae015c4288a0914aa46b41a7437d877e1d540038a5912761a841768b5b0e8e))) (q (ReplayFast.packedGroup 6 0x7fc6d886190c8a109c2234213800e29640138a4f014628bc1f08fbd1292295c34a8a9b11de2e343c487730426185c3128a510c8a10fc2a68537147d084e0518a2f158a1b2c14884a115ca00620cac25514ae001c52c8027149e028c5178695153623b447c8abf0f6e065410983f1080a101c2018d1b12da105c20c89b3143a0b9c0d984e105f22f44373854d15e202846d44213832a001c52c8a9b11ea2b9c34a8a5514b6103c255870321e6084c17b873b05f219c40a78a1c8427028c5178a5b1f7a12dc1ef88ef172224ec190821306a228fa109c2a511de2e444768db108e6212c30c81f3042512ae52d8a55081e296c0038a59004e293c0518a2f1f7a252c3b98b871b39103e0038a59004e293c36a80a3145e1df42078b750516127e56b8d9c881f1b540518a2f0ef21dfc3898cc908b506560038a59004e293c54d88ed157e23d463186950daa295452d80a3145e24ec1db83c9079606543bc848f0e061dfc8798187011e0bdc1888a1d045a1e7c397840f09e9123e1db8489814628bc5ba829108ff3a143c6419587960f241db800714b22a6c47c87b711ee1ee44768abf0daa295452d80a3145e0fc42018a1d05f2381c5e8822d13e6336c0ca42138f4a1fe20cac405080e26cc2708403143a009c527893b0426131c373819503662f3c39286008427001c52c8027149e1b645288cf30426367212ac46d14aa0f340038a59014628bc23f88ef16ae2e4455886d504aa29446618a5688ff001c52c84890d1a413c5ec82b888db001c52c8181804e060222dcccf21c60ebc1d6814b052226ca1beccc924410d561b08f8680e718cc31886c909fe13f40398ed08657160c29b8b9c80eb276c0138074860f250479682c385223a1215ec16314a905662df815882c718cc0b1863301460cac51741639a6e28220a0c6eb0512083c8e3845b126104fe0ba801c8127069c5554031896604fc11e89f3043e12ac517800714b2295c05186a105da2824184809311ea23e40188b630f6e1e3412b83f106aa07ac5eb8d78827f12ac51780310f1a265452a846d12b9024e0138a4f000e296454b854d09a62942018c027149e001c52c80a314121c5c38c8995003203d40f64027804e28240518a2f0bb600c4940814100a6276a018c5db0282276c52a80310f1a307c87940318126009c504813f143a001c52c816314ae1d1c4778b910bb6028c51788ed157e0af452d8f5f018a00c4528876b079a0be452988f90f6e2d5c1f88405080e382c4b889cd093e1d9a15ec9751fb63c0c44b83f1160a342c5e84141800e29642a88092827f024c29185db1b1e0af2013c13f004e295c50e8a550616050452d8031042f2e0c528413f804e28740038a59042e27cc52b896b11f21edc2f88a2f06fa244452d83b7027d05062f883dd027f1e440a04027842e27cc52b85f1061204fc52d837d145e29545e6800714b2024c52b89f312d6148c0138a550be20df451788f515ce058c2ed8a531e5a1c0c8798c890586087c1db86710e662d6a161c40312821af466786c50c1509965e68a54842f085c848821704ca1b546dc42659f3a294c5288619000e296452b80930a46176c1328a1d1b1e0b0c0f58bf285870dac18490ab181e087c7c28239180a3bea132ca5104ca28bc7ce8a530c32085c127831d02c6001c52c8a5701260fcc3a3830117e623bc47688f9171a2afc3db84a302321f3c3c888810ea24312132cf9d14a6186410b8163000e296452b809306160f7424488ef171a099419a8377091d09960f58211157a09945ee42179f3a294c0b1800714b2295c2ed8a5b0e8e23bc5ab821714a200c44288a1d145e0dac79681bd0e0644fa10bc00714b2024c2ed86b323e61834805848e82c7295c2ed8007058629620a7c21f191103566948f1e812728fc7ce8a530126295c0038a59143a2a6c4768abf01aa1c0c2ed8b4f1cc61e3407481a91896314c2028a2e81ab001c52c8a9b11ea2b9c34a85db01aa058c4f9822715d219da06ac00714b21a542ed8ae90101024e7ce8a3f01aa29540038a5914a2294c52b8695067e176c0a78a5b0dae024c3608c6315ce0afc4ad847f145e3cb438190f31e22415c0c38f811389053e529814f1f8d055649c9056829f001c52c8a570d2a29540a786f3056e0ab410b8a5a829f2954528800714b2295c34a85db1386053c0aa8a5b0e02144c23f8a2f1e5a100c87986bd03360ed20aac9c30daa1bc455d815504bf305c12f4155800e29640aa853f087e2bcc61841558b8a05fc0708fc1060d03567ce8a57147e03540aa86ef14a9085e23f8941145d05560aa8a3e81ab055422c8a53000e12e425f82170cbe1d0431486270c9e02c406a8f3a842f001c52c81eb042e28247308ddd1536296c05f88ef079a3dc225fc4592202295225cc6b319f112ae6b38f2c81ab035402f8386858f305c16343f78522189456843d186222fbc1c7ca8f07690c1e50480a3145d0b0e34a8e1484ab047c5c1407185220a2c0388019094212ac12a42bd8586276a15cca510d22294a14fc00714b21a6434f8a53195a294203ac075149d07c606f8aec83772d7c16340d38cae07b203ac0070aa62962021c6b3042a034c6a480428063001c52c893b0d361b5c049807500622a5c3608c6315ce1864006822b060623bc4768fb1162233445ab8abf03e20d241fd896310ce) (q (ReplayFast.packedGroup 6 0x1e3c65d80a2816f3a1479640a58d522ed468740a38f1e02da04cc0991ee6218203ac81d083e46cc1e48598806303c451d402795ae097a003ca57006229440038a590d36099452d81811412029447c87b711ee1ee447a8ae711de2e440138a4f014601d439b8733127621ec3ac81ed14a6058c48983cb12da06dc19182c9083e11240b587250cde065c300416383da294c49d800714b2009c52780750e661cdc0c08a0904ca296c05288ef172200c452880a310f605a44f98a55171a30c421f854d0aa628fc4ed81630a6e26bc29d804b0b7a145448f41ed9276001c52c80750e661cdc0c08a0904ca296c05288ef172200c452880a310f605a40f689f282d307e4777882f064205a448941ed94aa0636356904e8063060450480a3145e099452d807514aa1bac43d875914ae06345298031042506361328a5b0dd618940c689f304ca296c0138a4f000e29642a689b1147d06361328a5b0302282405288f90f6e23d45738c6311de2e440038a59004e293c0518a2f00ea1cdc399893b16d60bb40f6877d00b60f2c239850d1d821c0c6c9849e80b70bb434a82c9083e06340db879f00b507b61db8fbd083e12dc0db84728303001c52c8181000e29640138a4f042e29541328a5b03da16fc55d8ad7004e293c0038a590aa614ec4ed8785135e0bcc89141ed800e29640138a4f1e8207b2132c07513161d6c69f8007004e09948798797080e0a567e8878a84cb01d43ad898b000e009c3cb894a84ab1a543828e5a843718cc5fd40a5800e29640138a4f0a9a154c3a38a3f13b60a7c4f982c113620ae202ec0a500b906561b683091a02170c5fa407588da01d452881951412001c52c8027149e154c4ed80d981be3772069c19d0ca6459203ac00714b2009c52780751b3902ae185836d0806170c5d2817b06c501d60038a590c6e065450480270156296c15e80d313e63a5c4778b8d00ea037c12a83b7077e28bc18580d90676294c0f5821b1bde26b45ef4255832a282403a800714b202ac52d80d313e61a7c8ff8b5a83a3037c84e40d3832a034a06cc19504ca2822069ca09000e296401380d3149d02ae0038a590c6e06545048f1d0156185c30c80d91526294c52a8a1d0e862f343a38e95145e23b41f98abf1ac2087c80740ab800e296431b81951412295c54b88ef171a02ac50e83091526074414a825521a50a560038a590c6e3c740f581dd0422192452a8ad7087e34d460841d18612009c527800714b2154c4ed82e501be0db48ae40ab800e29640ca8a0914ae02ac17b8301145e07441f882551a4e445c0f58ad717ba2fca12ac027149e001c10b8a5883a328240038a5914ae009c52781d117e607ac12a41d187ba001c52c8a57152e23e43db88f515ce318c0138a4f12761b5436d829510de29545298ad7011e16bc1458149090a26cc10884e1124a27ca055c00714b206545048a57152e23b455f86371e3a009c527893b063e1b5452a8163015628bc185829510de294c56b828b19fe12141f88211216d02ae54b88ef110223e43db88ed157e21145c6852307e6324c62580ab06a2192421381d108320ef4290891283a31b6436d81b70a52244c1cb81d10df50d4654b88ed157e312c05580e919260fcc47788450a4607ac0e483510842105a1a8ce9500be0cec6e280bc863f001c52c81951412295c54b88ef110223b455f8b8d0c6e3c74291893b17e619140f58427063e28bc1f98c4b094602ac20b431f800e29640138a4f04ab349c10bc0df03d906560038a59004e293c12a8a5b032a294c0188a1d05f2085c52b854d152e28fc4768351063e1fe21a8c0a3145e185c06c8a551b26439456b8c16863f001c52c8027149e028c5178a570c6e3c742a68a3f0e720a5452a800714b22a5c4778b8d0c8a10fc0518a2f0c561c346c98ad70a6d0a5636a8a550c561c345708d930d9a0e7c1fe421784aa296c10b8a510dd6295210bc31d014628bc12a8a5b032a294c0188a5114aa084e311870d0a923bb4366829320a213f479c82f3131a340a0cac00714b2009c52780a3145e24ec52a819514ae1a5454d88ef11ea23b447c8b9118c62afc3db897704260fc42028407080625b450e82f917a2355c1a380e904560a5418f902321c6085c4408b8d0c8a109c22d431f8c3e19ac37d87290a1a11ca14aca9b11da1a5405580ed0ff21e7c3358ec48427001c52c80a3145e095452d8a5514ae1a540ca8a9b11de2e3449d8213199e0a5420783cb091e1bac37886f314a218643228647087e0c7c440842708b6146c04f8a3f0c6211c45728351136614f414885c50761116e30c864703e61fa420bc00f0fe9103e14a80a3145e103c17c83071439103e14a800714b2295c54d88ef17222e3434a8af1081e105c51f80c50fd229443758488882f028c517835119e614dc528843f22ad0d46748876f06a1103e0518a2f02b636c455d8a3f07c31df41a8cb7505162b5a14ac027000e296452780a3145e295c34a8a9b11ea318c4bb8ae712761c0c38990f30e521cac22d8187011e1434285881d08421b9c17b831107962bc450e80c319a21e62109c027000e296452780a3145e095452d8a5514ae1a540ca8a9b11ea318c4bb88f90f6e2b9c4778b91171a24ec1db8fbd096e084c38190f317ee1ca439581870a160bac40e86e70dca25b44038867102201dc14a82f919a2) (ReplayFast.packedGroup 6 0x15ec002812b01be0b944728f93152900ee2bd89dd005e290400280f116ae015c505833d14ba214414740098af64364002c10901ae00143288009007601fc0ec806d0426044c049809714e627ec0e28a108213035c0028a6a807715ec00280d7007629ac002802500da035c64181130012257c694879311aa005c003875b0af6194404980970b12335c48487af0c8a10fc29b853b135a02fc68c89af1fea3bfc00b830b0e8631ec0f381088227001400480930226291c017807f03b20dfc7704113800a06040028a470012024c0368005004a07642e580070a2e035c10986511906025c10c8a1105f22d444fd4009800a00245bc8a1082130ed40a88db28013035c00280170012313403f8093012e0be418e8d29004a0f3479880bf0a7600242bd8c4d135e04842258ff521c60422004c009000a15ec530854f0705035e06b800500b2060206bc0d70042189c2298113067a20e432a411381ae114c29d89930c4e316c7b940d7a4be035c0588ddc81af044c8718545017a017c06b8d811a42116435789bb204e005c6ec89ad0b8e098c0b4817c8227497c0598ddc819f0be4396406f9a62092a036c09304b6181c49e8d3106fd00ee0028a608013291c002c57b00de01fc017803b000a0bd45224005800a0edc004830b007601bc03f802f149229042e5800718ba290c63381eb066a419462b400580de01fc017803b0012024c17a8c5d1486291404b85cb000e1d4c5ce87671216318c524890918361b5c4ad87af18622904633868f0b5e24dc0368303060a033c1fd83410dca2e9c2118004819f1d9c48787b70baa04640d981b711be1b9a036c03b0b96001c037807f0ea600bc5ce87671216318c4848c1b107a002452489370126025c1168c5d0036290c30c86d70d1e1fec4ad851d0a3e1b941b091d8801300ec037807f005e292452089370b96001c3a98b9d0126025c1c48745140e0be45e283cd1a3224244858903121a243c483883d1836318c43187b90f6e01b4522822d0036028c1f880cf0b9a173c3c686e50dce1c0c4048b230fde04f400481130e7214741b0842d0cf1044e3fd8571039e10bc3844009907a0be43a980090a3e02843fd8f870c32199c1138f5703fd033e067851f0225033e0a380cf1a8606e4286850b00e9033e0a280ce828f06dc0ae8601083e15b428587210e4e1ce428e83610ce105163ef88930aa9028e5038af712da017468d80cf111603ba00dc01b07f61752036c06d0e1a45dc7088a4280df1e3c4a584db052900ee03780a31c4600ec0de814504c900ee12f8e2300de028c01d806b1aea05640a38265a1c630cc8724147807601ac69a844f094a051a0acc0b31a6a18c425283aa8077097c71180a3051600ec29b853902b21d04871843321cd00ee051825f00760f7c145806901260994766874121c6439c5658cc7086e171c2a385430906260c301874c84cb028c12f803b1c4601bc1d08d35029643ca01dc28b075a0ec43a090e321ce2b2c21b803a84bf01bc35c86bb0e8643940b1c44b028f119c470406f80de0a2c0a3874121c6058c0b4806b037b112c4c9416989ba25520b1c6cb153e1294162414781462ee4037828b04be028c0a383af00de0a2c0c1806b09b214ec03780a305162b5c0a38d350ba62ffa0a3c06f01462ee469a828b028a02cc035902901462ee469a80b30a7101be0518bb900de051c3a0917921c5051e69a9173076901be0518bb9028e01bc0accd3501660ed2037c06f0e82438c36984330a6d01be0a380a3125a05640358163056e2aec65283ad07621d040bd806f0a8d058e5dc8b750d9a3cac7de87410c6202cc5ff41478a72051c0acc4dd099e1b3a0a3c0a30a7224b40a390e51f16261c29d4147814601ac3a08cff0a7215ec2e3412d89620bcc267853c8147101c20289af0031024e00b83110806024c1b992731f1a0d8c05191c102f603360328175028d028e05184030622024c1b9836302d23e342bd8d35229202c45d28d6f0a71028e20180931a3a05a43c78e910145024e2018169062203340ac81630f1e2ad40968ad71d22141c04983df029200620b1c159019a100c2bd8311135a058c0c1829f1d4a2d9c0bd83b505a6092457091c082c7100c1888941174a05dc0bd836905a60924570829682b30334201857b02d20c440ac89ad02c609940de829f174a05440bb801c853f060c1f741bd88060c44752829f16cd058e667863305262c3a066c4030622058c0de82b915a6333c8b3829321e605d482d8b672436033215cc169062206f469a8163080615ec6378ae11706168c08441bd82d20c440de8743057203fc21a8536857305a41888163080615ec5b3836306ea04220dec403062209940de8369010633645fe817502a200720dec163080605a4188829f037a3a941ba8b3b0a710a7e0ef838f19b10996188906082c7100c3c78ab50cfa058a10bc633062d084e4af8a6d14d21a5c4fb41ef96ae335c53041ed99ae1d941e68a0a832f282c52e85b913e905ce5da8e3703dd05a60b4807f005e172c00387530f4615ec2018b9d1492065c48787b703da281c1718173250507b60178a4113e244241e68a431be244f20cbc02f000e1d4c5e2876702e6281a0c0c07f005e291a096c78f025905a605280a3014a3024711863101fe24a42358169010a10040a58bfc82d300643c78b4c82c7))))) (q (q (q (ReplayFast.packedGroup 6 0x2b0c4b5402f802e499c6244025800629f200dc0030a760cdc19d843503ba084491080ff0709004654884d903a224148268f2b1f2500266048311001202f40a5801907fe0d8c1b4902b05a62fbc0019033070d002618881e3234a0da2002c0bf01ba2d743be8535074a233c32c4003804a001402c8c87012e03c400d802f07e601b43a68d8106fe02a40018a0f14d22da44fc4003804a016400d800900da1d341bf80a9020a360401780050a46005c003800300fe00446a983b71c422842008c059012e00242bd8025003601b43a6837f0f0a02140bc82bb002202a40828d810e96001407883f30a46005c0038757190e0ee46b6892713ee186401f80e90a8e117c240846702462e8c05f81c7064620cc4168ae710861fe461683930e0a1e1a01fc61907720fcc3ab8bd109e620ec0db8b911102363428f872c8007016404b8011004a001407883f30eae321c3a2914d0b122ce46778b310baa35b468c8909000602840db89f7106200fc28e872c80db009400d8059012e0024017800501e20fcc00b80070eae321c008857b0f1e01fc03690db229a162491480a9133a082405f89f913ee14ec4af86191fd500be0378c188013006c00b800700b20094017807f0f1e3e0c60c8d810e9a1a341bf8017000e00bc03f80250f1e002436a8059012e00140788757190e225410c809913d63d2407d907281330ee46b6892713e227dc86b86191cda04244408d130886211c46b883b117a256c3e8402f80b2025c00280f107e61d5c0128011005e16245248a07041227c200dc00501e2005c0038757004a016464380970022313403f802f229a162459c8909121e20c441e87b7013244b450383230036028a04cc011000a3134012807f229a005c0038b39121e1edc484883d10621ad402c8c87012e03c41308c6916360c8c0f583f31aae35f46aa80bf043e03a4170853b231e151a02cc0590a4605cc874802f00fe00942bd80050f1e36046428cdc80b3016404c80a514890266121809900b20094008800501e2283c0fa83b9013a27840dc87a322762e4c791409980b229d400280170966062c2a18545177611dc23a810100fe006481a83e31fdd016602c87a3004a026404d800500fe45340788755002215ec00b80070b122ce4484890f18361edc4d78995013a09048c286190d1e10ec21f89930a7634545928e8d206a117c89a409d8af638e471481a0813700942bd80fc813300944dd8663067e0094002878f1ae632143a682870b7e345481a80990a7610fc012800501e239bc5088e9314d5016633187a300b21e3c6428a4680b30094002807f148e0d0c13c40518f9a0242012c02500a226f404e4051804a2cdc04d802f0f1e01fa01dc017000d00960128b791eee009402c801700da001a012c607007629cc00b8007004a00bc03f8b9700a10096303803b19060094008857b000a155c0288b7901362e5448d868d0f1e01fc83e8589024e1da4484890f0f5e1edc12086470c8a07ac21f8be92112265a04dc03b148d01465bc803b13f6025c00280f107e600140788097060200ec30383a9107e2b9c64186510426308201dc60700220014078809b00a2035c01d8a4513b229248968b7913e243748c5403b8c0e0144874809b01ae00ec0838097000a03c400387570022145c2a78b7913c2277c76489d10c3235aa084c83d0ff618649234107800a1abc48b40d78c0e0dbc12c8d210b45014665780d7195e2de402840d78136035c06dce9523e6119c0d5854681af34e4163857b1a6a174c06b80db002e26b206dc0051f22182206bc78f0c29026e1bd809b0e9a1e3c04ec0df06f61d3c2bd812b000a00dc2438ed706723e4c29f409b802e0dec303857b000a348409080a9166e1e3c03f8b9d005e290c36b85a30299024e03280db07c902462b985870add01b603f80110b12025c2bd800501e23194087835d16c900ee03f802f0af60014078912d16c1004600280f10af60244505803b13ea298c0498017000e1d5c008807f221229841a18a5c802301b401d8011020a02441bf857b0f1e32145304091800a01b41b7857b106e00ec4fa8a6305da00440498a5f122a1a5c41f883d16c6217404881110839024e2bd8011020a00ec0f0406d8af600ec4fa800501e2005c00387570e9a1e3c531807f077e348452e91090cba2984505883700a316dc2d1403b84b200ec626807e807715ec00280f106f2282c02b885b10760dcc04b805114ba004453186d7179200ec04d4051802215ec00280f1189a1ac403f8755005e0efc5208ced1686025c8f28a0b00ae20ec42d8bc9002e2a9c4848831064600ee0838d7c802301b401d857b000a03c44fa8051013a479450583b9002e1e3c00486d501ae20dc0498a5f14c223a40088a5c81af00ec3c7857b1bf902762bd803b16322772028c03b0af627744de857b13ba27d401d80051416014452f878f1ae6025c41b810d1b3d0146002857b13ba00ec0288837012715ec4fa803b051e024c52e86a31f05024e2bd8a0b000a03c41dc91e505da2d4a028c78f1ae500ee2bd89dd000a03c403f806d13ea00ec028885b14be2a845058093012e0dd471e828f12f62972049c9f5000a03c404e8a6280db15ec09089dc80a315ec4ee807f005e29043318005007620ec48a83751c7201b4346800501e21d542bd8d21051e01440cb406d9c72) (ReplayFast.packedGroup 6 0x1b543818a110c4a1b3430988ff1262041a16ac0fb0be21acc718849309aa376472a42c581f6116472a42c3858232b40018746857b3a14080909e8577145c7758ee285731cac260872e855f177c6868018854f039c16c85c080030bf4000429780d2461a14ac06524d50a4e2ab85c6803b155c00e401f8aae007a147c55709690a362ab84b082af155c0ab4007a2e6001a145c5a9000d0a1e2d6800684f316ac00342718b42001a134c4ad000d09962f1800684c71d6c0178ab284c31d6c0178aa484bf00ac1e3425b8c320e6a000c00111b907b63a981ec84b31cec4b8402d8c96258200ac02d002909362c684ea81b700dc06d424b916603f2124c02f1f55091684a81088157495c06e4017802e02aa120c0290cd101861b6806084731c5418742378056236211ac02b10e908660348dfe8427423408442098bbe42820fac63108e1079e015850283c302145aa41dd8c561c420ecd0670211010e1bb804280e30a4c03841d18b7a2e1a0e2c6290619070e8fc810c838309c407e41bd8c1e044a0d5d0990061068e81e81088343382407d41979a3e03720c5ca8901f9060654580fa82fb03e46c78a9d0bbe08e41b3817d05aa0b743a09035086e1b4a0bec0f906e20d920bdc7470c1e154c2a68a8908b237641d2858323e101fe910807e8007000c1344179800644a2081c0030205013e001804e80f7000c03d4173800611f20b4c0031f3d057600188a882b3000c0e14155800648fa0a8c00323190536001916a8297000c85641478006431a0a2c003226504fe00182a6825b000c61d412b80060e12093c003070d048600189fe8227000c53241118006254a087c003145104360018a808213000c542410780061e5a07ec003149503ee0018a1481e3000c4f340e3800629da06ec00314dd035e00186b681a3000c54340cd942e162450540c19dba2a8c4cf40b7800632447bc40a99a1a2652052c46b08ce26544da40a181fe151204dc46b19921172041c8811b1a0ea428f86fb126901be742878319cd00460088f4080b301642018311002e01bc042809b06d2020c1698245075a0ed44308175003d026e037808900b2100c1888017005e0f4416982d7051a3cb407f901701f230242ed8435004a0cac8338d2912fa26044848b81013501be1888017080601bc0528575014102968e080a5018101be02c84030622005c1b4806f047a08d48e0815110c2033400f409b8e8e347c348825280df0c4420183690e86078c124867f016d0166201831101360da402c8cd912820b4c0378c07049101be04d831108060da402c894105a601bc5d240598622100c04d836900b2077c16983a3238101661888403076a026c1b48059023a01be11e815100de341c00c405981360c4420183b506d2005c068805901520224750824881a30c440a88b4715c902a6001831108060da456f8fa1081a3cb204dc09b01fe189c60440a5a3820a5c032817a8143416c02c409b86222bd2046c0031ef101661d6813f076900be0178017038100be0018733002e001c0468753150a00bc38190f30e1a101c53c84f10d2a0164188809b06d2087c3388ae72495026e01790f30202016600b80070ea6028402c8a71089a000c0548017000e1d4c54280a1005e1c340468a7909e21a548798407014a1c5438187330e8e23d4573866f08be026c21e40a98006005c003875314560edc017871501420084386824d00b229c453c8a8509e21a5438187330152285c15789bf113e28040f586b301c502a600180a1002e001c3a9808d005e43cc20380a500b229c43868a79150a13c434a87030e663cac22884a51c5e0202050c017000e1d4c017808d21e6101c02c8a7121c602a48b380a118ba2ffc05e40a9802e0234871802f21e6068c0a58003002e00bc389808d000e1d4c38690f3080e029402c8a71008a266c1798ccf076e29e454284f10d2a197c0f581d7041e0da48f140a58c6618c40a58264814710fc7ba409b8d8e026c1d84097a1c60ba202cc0590006005c0038753005e1c3453c8a8509e21a5431b870308be025a050c017011a438c01790f320b60a4c6ed409d92263e0204dc1a31fd10266001870302aa2a1204bcb3f08c901660178fd10a8500be00b808d012e0164017863105861b32017c02f012e005c04690e31e4a3a12017c003012e005c003875300b200bc542808d013218c405985ed1d0a176c14886cf025a423204cc6cd00e21b2a04bc003002e001c3a9808d1e5a28ac04c878d07e22a1439b809714e218ac53c86911dc902663c6801700b21b2c04686cd0522101c00c84fd0a85025e02c8017011a189436686cb05222b9400c84fd136d01fe06880bc80b3005c003875300b2384402240598006005c04680591e5a10346274059802e001c3a98a2b0006016400b808d129610343c6406f80061e2425d878c80db000c76984bb20a901660018017000e1d4c542903d011a1cdc1f88405080e00643a388ed157e0d2c0748003011a252c5d88796807f1cdc702402f802e02341498633043600bc7e08ac524ce005c010808d052618cc6af87b3177200bc7e080070ea6086c2688f2b142e0edc27e840507e22b4c515804509e208dc4ae8a01043e23ea017c003002e001c3a9808d15a628ac5428bb90f66008414986331abe13f420283f104361cdc017804509e208dc4ae8a01043e)) (q (ReplayFast.packedGroup 6 0x5de54e8467197101fe54884531d2a2a447a084d9052643540bb820f00fd068619b833b042a04aa079c1a101e5010631186a7047617a411e8a990cb21c5c2188b0b132a40d40208368849b135c046423b8c52323211cc4590a6e099c4c9820d18f601a4149422986fa15120d3cdd9011900562ca80cb002a14ca0abc1a702ad088607d8f5d021d08263d5862e836b06dc0d9859883330e441cb857702721b9a054c4ef0f9a2694436408983321b5402380a9054e08246dc8085036a0092042c4091fee0214044830900761c547e487430c6203fc42a836905a63334367828d00ce133c0ab877d065e02f2104d07d190a050c2ed810681530664054804683a72b3c87940a99d0a028405485050e3502a674280a90f1906d69018a6081433a141848e250e8618c405041ad9c4a08220ccc1990343265438b84b306310666023830901e712cc750878d1d622d1c00c40cd801a1a9c0d68a11013b077403640838f2206b4110878a80a3176c1988ae525020062023c00d00a203ec346874711da2afc356804708de090c50181b50cf601c658e80e901ee0d347f68b7280a32844827800c808f0034508862b191d003607d892b0076283c0238a0d0d22284c54b88ef11ea21fc6318ae7019a282c0418737001a095438285cf0db21b6c82b8ba903a603cc274846100a22812006c0830e7a0bdc39b80cd141628445098047141a03ec54b88f90f6e23d463188ef10fe2e34006875b141e1a447a4892b007602740cc8bf3057e1914398843f0a1212f40d0841d083e2f4c1f8838b076e28143d68cff075a0ebc0ad806b00e22aec2a684df0b7a281a0d0c4bd036617f42fb86e7047615a20ccc09d010603345058a13008e283407d8a9711f21edc47a8ae718c623bc43f800d0eb6283c3488f49125600ec36c86db033206dc263863b109a06cc0db873d0e6e1b9c4b182c90e5e0f5c2fe85f7071906665088a13008e283436a808305ee033450580fb152e23e43db800d083a107c1f8838b076e281467f877d0a9a2b5c503409d810603345098047141a03ec54b88f515ce23bc5c68a0f0d223d24495803b05d60b9c17689eb013a1c7c82b8ba903a6066437289c510120c141b0842304b5066604180cd1416284407d800d030e43cc2a681a1140e32440858c86813b0bb417382eb0e7a1cdc50580fb152e23bc43f8b8d17e619140e6843f03fa201440586ab10d617442a68a07128a2c8429b40838076020c3ab8a05019a282c5088a13008e283407d8a9711ea2b9c0068a0f0d2202745d487030216395204ec03b0eae281422f80cd1416003450880fb0a9a281c4d78e231fea009c379809c81e7117c0668a0b1422284c0238a0d01f62a5c47a8c63001a283c27082551fea1b5472a809d83a23ef42a18fd107c1020e0668a0b1422284c0238a0d01f62a5c47a8ae718c623bc0068a0f0d223d24495803b1102363428b851f140e03cc04e845f033226bc2a18e850bde3f440fb82550e0a142c36a90571d823f2410f89eb0302009c5018daf07e2020a0fbc46310da21c43cc82290d15066601d800d0a2e281c0668a0b1422284c0238a0d01f62a5c47c8187036617448798199140a042e4d781d103ed027601d800d0a2e281c28f80cd141628445098047141a03ec54b88f515ce23bc5c688f9141e1a447a4892b17520b2c38189af03a2027408585d1033228140fbce231fea3ef401386f307c1042e5088a13141e03ec0238a0d0d222a5c47a8ae717521c143818ba7001a24ac1b084290216280c0e38180813b2ea43828ba7036606dc1b084290d5602740854181807626bc0e88995004e1e343798e8522460a1414686310d9903ce01d80471e9203ec5098a0d152e283c47a8ae70d2224ac074854708be2e9c10f80f3014a280a079c34501072a5c47788810a3e145c6c688f90f6e23b455f8b8d0d220d2411586fb10ca020c58886490db2111a041c3490456046404140cd9422284c0238a0d01f62a5c4768abf001a2e3c50180cd06be2812066c00d0f2207da006c047141a284c50b86d7005e03ec50786911e9224ac01d8a9704c22fcc47788f50b1216342c78591171a2d5c6318ae70c8a1d944ad83cf0c5e21a42f58447001a08d2023ca11058a281411c8a17005e03340238a0b01f6284c0c08637141e24ac01d82bd14062a6c47788f5111a2d5c43f8c6315ce3d5c6688295140e145c2c68ee31eb61b0c61a83b708e618bc2ed86d5178221a492f80f30f1a43cc04b84210df6093460940f39fea03cc3898a9f03e90a562ed854301e6375421b829513850b165098239142e284449580fb03021f1c50182bd808e282c1628143169e387c15e42c5808e176c5054239808e282c5098a0f14221e4483d83b70b7628145c78a031ada2c7c4f540cd94221c0c0238a0b0bb61e344d78543169e26547fa823919c901e632c865f0d6623fa023c079030203ec50980cd009a27ac0238a0f0b4e087c1138a0303db03e40edc0a50a8d03362f8804b034101e60c080fb058a17c416a87470302283c01d88ef11ea2d5c6318b6305ae1424245846b08ce284403c86d503da011203cc625142627ac17680fb007601e40178a17019a041c5ad914d0c263fd47e8815c80f318944f5803b126236dc0f588ff051a095c3668079043e089c87981db1912280a16bc9eb01f6284c0c08ac91d82) (q (ReplayFast.packedGroup 6 0x7cc3d5879b0fc6029c05e882b017e0ee447b88f90f721edc1d38f6908320fd4372850b0b9e37e43004023812e00246438067006e011c01d852300463af4068874711de23d447688f9171a2e444228ae7157e1edc5c58f15017602d406d87350a3e147405c80ac816b1ccc30c861b146a288c4c7915b077204144b680b481b700ec4408757015b28d4013c03b03a226bc056828d004e1bcc14f91230a8a376c00c40ad935e00ec0e8828d0c661d0c0f280ad0da6117c47340bb873a28c450f8a5f106e298c1c083b9159a08b430c8391192a08ac6f187ab1045008e04b8009190e019c01b804714c2008c05e88ef17222cbc05d40bd81a21d1a05dcb910076147428f852311f21edc51b83b9159a0c8c0f9879b0fc6029c5e48a24814f06dc05340239906123444088ef00461d1a033c24300cd02e61dc8acd15e207cc3d586fb10461f7413e85531cf1019e05d8009012e3af4315874300ce02e458e406795c218ac386803b03ca41c47c586d300ce13f414640bb801200dc04b824314d6321c023803b017a1ce428f851d14c2154c05d869b11c607e44f182c113f502ee29189e501760b0a05ec047190e123453d869b152e23bc4408617146e3bd41dc814c817723bc5c88b2f11f21edc51c8a270036353c4b68d1b019d02d6709813b019d02c62d78aeb0459025e0e889af1f7a3fd40588e910216388c3bf90f30a86119c04b40b183a23ef44d7803b016a0a3c0a4816321c502860f987aa810b38647b98c3880cb11e42a140378f220592004c0a10011006e8978a388013006c30a800901be00ec01b8ad70b7a1dbc29d844b135e1e141469122801300dc00d80650c2a1dbc0044065806e083456b80b1003600dc30a876f0512017c31880db0e850136185808f21e6364a01bc0bd0037274c02680df006e368c0328ad7041614ec2258743003618d2032c03701be07c43be82970df901367a389d3009a0c240328ad70b7a03cc3a1404d809a274c0428ad70163036c07040858efa14f422a844b0dfa3a54070404d9e8e274c01d8085063a148c032858315ae16f429a8299009a02ec64180d1135e02c428a80db02921d0c0bf8fd5091a173436a82b5027e0cd43a3824f087223bc02f8b8d10fe071c7a781970c8e19140fe880b10d625142b4851f0a3a1e72026cf470612426c3a1804d1c5a03fa05dc03b1c5a443c3a1805f06160504149406593a61dec3be80650175050614784ff0a023d3207fc0d71c61038619d820b067608440bc4085810a02860e88d00810b03840128615061202f43b78ae1010a028205ed1d3240d002614482790b7e0c2469a85d3125203fc2358009017a055c2a240f38c0a426c0268309135e03cc28a80d71c62302c29a81530c69019618481d1135e1d0c37e89950a720b1c15682b100ca078c3bf82df1d09038601281410b6a39a407092071a0234e40dd4141821a009430a814101ba043c08881130076081406f8f4115ae16f43b9876f13520a64090800305da00dc6d18ae10a7607ac15480e30896186445f82270e061c1c38282570d9e2d8c40c828d10be235c27f8ff907e22492102c0250c2a081456b877301b61d0c1198285042204aa119cd350ba60cea102c0251a720b1a0bfc3e70a89006e00d8b1c829326bc0a48ff51d0a40fc92740bb8ef60b1c05d812b1a5902ee163910f0175006e716801a828308340128cf3028206ec68041178ba21b9a07bc3f90789031e47c87b712da097205dc1d101b602d46808211067602c60588064816b1bf40bf40b18bb626bc0e885150162035c096864d017602d407b82b70ee6031a07bc047017e03442f789af214600943a382a711de28cc4f78a35047e286205dc05f1a0234b2058c1d1022e0a04680821101b619342338d3304da0cd2032c1d10f2226bc28a8aaf0a8a150c23380b100ca045c10286571a02450c7b7889704e501960128aaf01ae15142a184670162117c64180d103a21e444d7851500ca0c748f980df1a02082c696804d027e0d5c24980890f1a10fc381874711de23d45c68ae70c8a19bc53440658a8a150c23380b100ca02fc01d80471d1a0a9c07b8785003a02ec51b411780ca0af414085451d1a02c40258785022e081411982f104dd0af62338d15009634ca153c2fb00064962140c77f1d0a0bc475382a7050202d2063c1d102fe26bc01d8dd90a6e14e43be91c7089602fc1db8fbd008e0a3406382bd146e0bec57882d381a2000c162caaf207e1c6475342bd83a205fc29c8537089600ec4d7828d004a031e881829f018d0a9e74287830efe45c475380b5816a21820bfc06b15ae14e40bf877c853f17bc74289af22463f447e48026831306240124293889618b2142c7410c6618c434442698b1a3a7212dc189016508f614887150d9908ee7428fd11e250476315870f023905ee2ef904682e30a344b7411d84d21b2a066c6970d2a0482059ccad136205c46ee86b31e86189c0588545016611640ce87410a6e02fc18a817b169e00bc01d80cd1d0a0a4c08e80691a2e0ecc6438c7314fd05ee4d881711bba1acc7a18627016215140ce80b30e8202fc22c85370daa009425c866113860a7c0f580cd07663a1408e8c87064a2e4441888ef121205ea107c9951fb505de22c810d01c62e6432f807b024207ac6f2412788b200ec11c8e1f132605dc0938d1510a9) (ReplayFast.packedGroup 6 0x45dc372843f088200b40258b2308c619d410f8217013e119c0fa832880df1e7c47b87b911ea318c263809b12c61804037872e807f1d1c4778b91171a35a447c87b711ea2b9c63188f711da00ec26185630ac2156c2fd85f90b16131c317800100ea061c1fd8bcf0fa643cc01f82e101d2087c2a3846b1fea359400c407590d201d44b182550fb63dac36a845f08c2087c22387090c9207ac10b809f0c6208f46ad40718c5611bc038406f882610540634061877206aa026c1fb07922fe2024c7911e1100e64b48d451459002e01d8005063a01bc07e8517001618dc848808d020a010c09a812101c601840878227011e18940868c5b019a0bb4018809711fa1d5c41f83bb20e62d8c3108c0104ae012410088070f79002e002803900de037401d800501fa145c088831d021e023c09d810d0226161404980e301a21864026803102061d5c1f990730ff2200c3fb87fb115e228442c887d15ce211c2d7811b0db21b6c0928cd1175202a40058461085601ec2e8856881531d5c05441258e0a1c7c38e81b50c02106c2bb809a8237186428b87570ff6211c3fb8ae70ff2234c4578e6d0c8e256c22281991bc60a6c0e58206809b024c002804d011d024e002808f027602345e6870d0c5611bc1608035059e151c1f684cb07d63e2c245811b0125045e44b8ae481af344482080210519026e2e78116811f0094037c00500de00e601c83e9011900e63c88fdb2062083c2f2840b0a2200e2037c005024e04ec046911100de010c09a862518b606ac2c083f306021a3409c87470a9a0494476406f800a049c09d9111011a0504068874711da23e455f87b700de06ac1f98301189603a404789150a9a04e2047c377009638ec09485ef035e08a48f98fcb083101be0a08005024e013609d808d07ba0c2c04790f3129601bc7b18229003218cc7e087b3094201342e284cb213a035c04d4141824e04ec00291110e1a2f3401a80670356087c3a38ac1192504ee3c890188273291470389f0826b010c35282db180d049e002803721bd042e1b582150a4a039c85540ff971a29045058a5d13ea01dc52f40f397021dc2070c3ed0069036e37587771652060c31286cd0d960aac57c806a817b06f43a340bb85f60ee47448acc81731b4414682b3199501860ca80610dea115c13340b380962662056c6a508de188c7d940278d66009a04bc0310b02010c3528155024101ee30c86ab03ee20142218246806b11bc01a40798a22124203bc1f906a5019e3468c6101a1008e37386ab098e244c2228c308013177c5574005800a00dc011800901f60094375862508b201e436690f31262044c0f58703030e01dc033810e80ef04345cc812105da32b422c807b01c6044417c8177044e095c40b881510322e4455f88d71d662dac116829d0e5d00160048047006e008c0028459195a025c375862512622e6403c807b03d61b343a3870321e623bc47a88f9030e2e446318b630f6e2cbc5668a35146228e44f782ed24e23b0412b850b044a089c03b82a0812f008c65680050012011c01b80b314f637746ec80bf15ae1bdc0938c87146e0ee41918af117221a5442d8190810b0d1c12c40058012008c0028cad0dd6189422c807b126207ac023874711de2e445c182f71bd60c92002c0231dee002404b8ad70b7e16f43b980471bba26bc0a48ff505ee001404240979bb2008a013c1eb1c35008e013802300cf38940c08fd103a5016e3ab81392289008e0118024804f008c03380e30012011c04b80370226037401d8523021e034408680251d7a016c45e802680b700c41f9861907720bec3ab8111171a2e4442288810dda0c840a581f300b5019e011810d048600dc01181130012011c04b803100ce216c1dc810f07e6244468d80f105820482033c2430012011c01180dd012e00c417d83b917220c840f981fb108a00ec3ab80370226044408783f302960e4413d810d00ce185c012861b1b8618f438687cd0da6161c28684950991019e4228009008e008c04b8031077200ec3ab82fb021e0fcc0a58b91006e044c06e81110a46220402dc13502760fcc1dc851d0aca157c3e680cf0a1a389c7268d428047025c0048047007600dc291875b00ce008c52e8a3314d21d5c17d83b901a229b43a38af111de23d447688f9172221146c68c6315ce2afc3db8acd074e02b402d80b902322f4c152829b07ea06e412a83950d0e1f8c73c40b98c2e2b3405f83b912861d0c81a80b51d32277c07c8d5c816b073c1e1800f0f320bb446589630e560ae4374405b94ba0e9c1dc875712863254164851f016a1eac02d86e5054a095205ac1c90cea117c54e819680b71e6437d805b248102b65198b91159a0bec4a184a91442029c1a3805d04b1029e1dc82fb0eae2e444228d8d11022b341918e130722147c09a81cb0aa61e6c3f191ee8047008c19f8067001200dc04b8047007603443a388ef171a2e445c580b5015a1d5c053861904a63c8a056c009006e025c0338023015a03443a388f515ce28d471280270302119c38a8d5a816b1d1c47c87b711ea2b9c4778845172247941ce8a3114be298c78a83b912322b3430c8d8d059232540f9851f0f561e64411880f04fa08bc09c896320ad02b6023848d1906298405e88ef17222cbc51b80a7808e0ee43eb82fb0076148c5c888811e2a2b34191851f0a3a)))) (q (q (ReplayFast.packedGroup 6 0x1c340ee8095013a1a0c2ef8087033e11a4289817080ab011c3a388ef00ae29ec51c804d8e1a014201fc003005a011c01f800a8093008c36e858f1869010608e8cf0807f27f43a381f911de2e345ab8b91064d00e616091fc806734a40f7402d80022a0a005c00b01ba00b4068810d0002008c08480fd0076163407186190dae03ec21d876308862424485890f0f5e306c6318b7103e60b440a889771e620bfc4ad87e9009e06c4098816e805b0004011800b01ba042408686d701fa03ec01d858d0ec624243e18831005a000c01982c101e100b600080230016042406e80fb021a1b5c07e803b0b1a1d8c48480371206218c4858c63107a20c43e187af0a2e198c0888eab005a203c0a891090486043c11082f90a62032c062826904621f2430d8c931aae11cc38480f70fe2125a019c58d0a2e03247a886410a6500b628c802d0b3a032c019853305fe110c3cc402d8406131c0168445018a14ca01bc3d303f63ad2005c023000200dc005908b001600e401d858d04c2417a01cc0010426002e0008023001600de5038a43149a330c524400b8002008c01b8a71210e002c0688b5b0b1a00ea005c001004629c41a7858d00162d6a01bcf9d01a200ec023874711de2d5c08a802300021d1c476803b0a2e2a0c53c8619192a1fe451e82f705f2154451589e90bb6100c07c80991e59002e2a8800b000500ce01183d50b3a032c914402f80460f545ad816b15e1009e0008a7e8047000401740158d5a3182005c2c113bd00165138a1314ea0be46b14001800200ec002800b006e023412180f91922008c37586250029008e012800b000200ec0028127171e1bac3128023011a02dc07c80158a8e119c052846b0c16077c0eb898912621334146400b8002002c023803b004e04340878033007200c41dc80250dd6189400a80e31ada04843598e1b0cb23dfc62f8457135e0a3201cc005011a000401c802480670004005803b0f2241ec0248ca100660094013c00b0002011c01d8005007e321c020911103560fcc1dc90df002a01342a6818b0272009c44f404d87721d5c1f98a63148206f405e8a5f0a2e2bc444f88ef11da23e464a80c517222afc3db8084808300fc000800b00761e4483d8ca1006600fc02087911fb6443467e8b2a8083020c000403f80020014024808d21be00e63758625047a3a1492d40338dd6189406d803321061c4c15580b88047000400586eb0e1a01044b3401580021c3470840018016001401b8001022603f42a7808d01ba011c086803f01a2005440b8023192203e409081f905da095c10f81da8047228c42d80e30c3200ec2c285170222011c08782f9004606dc06583cb1b62107c41688350ff21ed43e585330ace04cc22186010e4a1c84342402380720be405888d5117a228c41d803b0b0a0444026879f0046173c382860117521cbc209845f069603a42a3404d85f222f4451885b1076161428b85d103660fec5e7860106961c84392818f01da2ea434287e9085622bc431856a8047161428b80230f3e1b9c35586e5116e1ebc26389130fce1ed422287d50a6612640628e4906a90056071811301fa02340888047171a00546488077024100560718047171a1bb45c8888d0c3203f401d85850a2e044408782f90162220401280151b621d5c09080310096015445288a7115a20f460d8c630f6e0134011870512b62ea46688dab08c209042998643064901365c882f91b6221fc2c285170ba20fec0268bcf06960d24489871f031e03b411586fb175210ac2b540558076186428b804705f222043ab8b911b6202c45c686ed10fe161402a80230f3e13842e787050c023fd40378323018a1fa436c89130fda0182037c1af008e0edc20a8411199e1cbc11488d71d0a20f41488bd1076203a4670812280c30be428b8bf9064607cc09e8241093615aa02acb9105f236c401d8585030e17440d990f30c02013436a871d0e4a086c5e7822910ba3a1460d823d175218c422f924c809b0be45c68517162230c43f482d101da04dc057403f821a00ec28b80dd0222090c160846f021e048400182f903f20bb400a881704ae087c4ae8024802b07e45c6888d172226ac00a8b6b064a31dc239852f03d100e63768b410099000601b800b008e0014000808d016e03e41218f0b0e8e23bc47a8b8d17222d8c5c580ff0a9a290c8bb89f114922b3480f81ab043e223a000c00b006e011c01d8005024e023488882f90002145c2a6839d14ba298c54b88ef11da220455f861900e2297a000c04705f2484c046803b126e290452181c114921d1c47788ed11ee2e345c8887f157e1ee46b4807112d2291411680390a3e147401f807500c201540db8001094e1e64372809b011d01863a388ef172224dc909808d00de0184067403f8e6a15642af855d09860004048403983821d1c4768abf008e0be40468071148a08b44b488ef172229245218b8d1ad223dc3dc8a41126e484c01d8039110200fc03a806f00aa056c0db83cb0002227c19181eb22ee030c03d85cf011f142c300407b817e1b9c37287990fce10847248f87043e085c1148edf016501d63a388f90f6e23dc3dc88ed157e00ec2e881b307f62f3c3008bd10e4203a45a2808080df1d1c4768abf05f208b44778b9114922e346b488f515ce318c520893700de12dc36c8dab17e6256c7d8896303d6) (q (ReplayFast.packedGroup 6 0x8c1dc80330286009a011c05700520204037800d05f200b434a8af1004e015c014808100de003417c802d153623b455f822d007623bc0708845172202140028143006604c404c802300ba08ac1ed4029800a00bc014813b0d42096c4fc413b801a015c0148a2305f20f340a3411f83ce097a014c0570276001400683cd005e2a6c4778b9116ae024c36a811f005223e43db869501b600ec0248097029e23d45738c630b2218dc0a18743144a185c44f89bf04bd00be0028a75005e1a6412d89fc805f003402b8a2705f2253c1e680050c6e00ec3a380db005e23bc2c78b57012604f4464413b80ae001409d8153128e288c51a87c502ad054e09d8057190e00341e68695028f036c7208f2e8277001409d800c82870a540a0c077014d0336066825b01a1032e1fb847e81431864428808f1205015e02b80a1017700942ed8b4f0202050c0d640a180ae016e03b8c850049015e05d800d004e321403b85db00ae0edc1dc803308060c4479683af228e43ca02bc0bb005a01bc34a8a9b004e321403b85db11ea2b9c00280570066100c1888f2d028e055202bc0bb005a01bc34a800d153600ec02b80710a2e009c642807711ea318c477884517220214002863705f60284566805b01c215441918075018a05f406580b48177003402b803b02a602ec5229211022a24245c08141029502ee0a9800d079a015c01d86951536012406d88ef11ea23e42c4858d16ae02ec57387b7148224dc04b80930806016418885db029e1e340aad0f31912040410f8b450ced054e0068057007629d452481150aa224244f28b81037e05061898c9080af0034002814100ae01bc01680330d2a0ee417d8af1017e14ec2298611004d015e00680050282054c0aa8a3500ae23bc0abc25b029505560a9800d079a001434a8de901b5054e0068005028204ee12d813a829f399c2248167098d053666b80510b1a2902015c55100e100a6014802b16da24ba0a5c96b153627e20a4c25b0385051e0138cd50c4a011411d4141865a0162075c22b19a20d340758962827b0f4c44f82a5008d04ee53a8a3913fa1a6419941399466328c51840bb96ae3b8c05d41378b12290205dc0bb140d04d6200801281970f0401c40bb80e2015c516409f8a9a01c2041c193010500de16980050226037401d807b021a36fc48486d701f600dc0a88eb503e6009403b810d013e43ec071409f822600ec03d8dbf1206210c4858c631212306c36b858902221864059895b013e00c4053cbc712963fd47e880ca813f0bec04f87ab0f0e208c0534023804602ea03fc02304d10006000807e8267008c15d413180023692097c00103b10166000805880db00040364129804609d2093c00124cd04960118980823b008c4be411b804630d2084c0230bd5041e011890681ff008c88440ed800205ca070c0231b19036e0118b5a819f008c36140cb80020572063c0012001030e0118d18817300040d140b7800247c2059c023188d02c60119252815f000483e40a98002051a053c02304f90296011908e8143008c64a409f8046362a04ec0231eb5026e011843a8133000469740638046018a045c0230115025e0118e58812b008c443409380462ac2048c0230ff5023e01187f8810f008c44040858002255a041c0230ad102060008a2a80f7000408440778002041a03ac00113d101c60008a4c80df000453c40678002299a030c023072101560008a7080a3008c3b1404780461d9201cc001140100ce0008a3c800b008c0008039000a29a45388a6d153623e43db8a0d11de2d5c72c894301a200ec02484f9098e2ac484384490066015c51988ed157e2e445a785db0cda150c0748a210b62117c1a6876b0102089c0f34033800200145388a6d007200ec5348a9b11de2d5c52e858905dd0016000803900a200ec0028a7914be16241308a74800b000402380510072002c34886190e8e23bc5c68b8b000a299c0138107000200ec2918c8502fe3f444a58a3d1b4a029a002c691007201443a388ef171a2e2c023803b0016148c019800500aa298a002c023008e00ec348874711de2d5c27c8619171a00fc02b88ed157e23d4573858900c236fc88d87670c5e18ec1db882700ce0014513873d0f5607cc1158cd106920754166827e80cf0c44183870321e6053c7b5406180461b842cb8c3480a3008c01c800b0a4617c401d804700a21a443a388ef171a2d5c5c88b8b00ce13e40308ea915621b84317866d064e028400240678002008c01c804700a21a443a388ef171a2e2c4768abf11ea2b9c422861900762a0c2ed8b4f0a8603a422f8a7f17520b2c0b9870507e206a45e88a2b0cda050c8508a3d0492071c3c38c9480c31a445c68057171628e43488054800b008c00286d7025d0146000802300a229e202ac0230c321d1c4778b571d522e3436b8261025e2dc43b284c303e605b4104898480a3330c53a403f80461b8c3b282a30c8d00e601f870d002a0004011803914da00ec538805114ba16240ac908716b5014601c803f0e1a0144033874680a30004538870d008e23bc02b8051146500fe53580398046011c01c8cc3007e0634013403f800200e434d8a9711de2e34023800b140200fc1228da70e7610fc56e882e807f000453f870d0c561b54366824301c100e601f8039000200fc016803b001601543468a7b0c56) (ReplayFast.packedGroup 6 0x27c29c80e700b9001e003800c80831b5402080ae80cb01dc0068065014e437a032c07900ee0034034803b014e0192034c077001a01a4078c0a7015d00160af800481130684002400180020012005c00b011103be480800481a7034c0024017802e0012039c0730009010e021800481d3174c00240e7979a0012070ca8d0009037e78c800481b3087400240d7833a001206acc0d0009033e62d8004819b3a5400240cb98aa0012064c00b0469031607a8004818715fc00240bf8432001205ec921000902de88b8004816b42d400240b1827e0012056cff7000902ae00587ac815334e400240a59886001204fc0df0009027618480048133002c0fe409786160012049c3d9000902461b58004810f0db4002406b86ee0012034c00501be003418580110a72160c09240659a520534079890880c700141388f4080bf0034002836d0616039c6c380f9026a3f92003c00501be3d0429d82870516112c03590b50416001c10c4057800a00341858010807b1a547e7401180220012014c64714d50036014800d002a009a01bc47b023500d62c6813680530014006802909ae3152014c035007600347ce82c5000600a201ac00d002b1c34315803b08de090c87d8015006a0b3c03b83ed0bb61b3482a84d101ad00ce001811a803709946c7400d801a006c03a803300de00dc01580050bb647cc0168b4f135e150c0748fa508be119c0b08069007a096c6ee8459033a017c793826b025a0d6415681c4807b1a5402a8a9b0c3223d44768ae7157e19bc6258cd5132a020200dc005006e176c006806f006600b401d803d23e60204180801b00e22a6c054851711de010c043861900a9006e002821d01510036002803b001a006c8fc806500ae042c35985790b1a018c4848b81153647ea031c0051a8e0144312917480af00dc2ed800d00763e8c02b814b11de23d447c8b5718c61edc031858d0aa202da031c05700761a84024800d006e291449b8a2d1e3e0efc1768c6d134e053c20f858311563b0202bc00d007629d452486990b1a018a00dc00500ca010c082800d007600f400d814b11de2d5c048879500ae2912048c01b029623d45b188ef16ae003451a8933145a28644f78695013a033c60182270252131c77e401b94ea28e400d89fd1c2e289a032c00d007603443a388ef16ae02c42c68a2d14862144524405d8b060472006c00d006e096c22c805d029623bc5ab8dd9000a160c4e18dad1a8d0176002800d14ea28e46928de918d9003601d80d10e8e23bc5ab80b10b22163c2c18b8d11da2afc47a8ae718c600dc2f8800d038e0174055806510a20242032ca3906be289a02ec03701a21d1c4778b570162160c02e85db169e040429b85391d5e0192048c00b01a22e2c51a8a3318fe18644ad8b71007e042411a405d9e820012022c74716b2029201bc037025e00dc02e80450119017602e8037146206f46368583034d018e6368a38808b011402ec03b01a231ac02e404580c60114477406380421d1a022c00500762d5c66b86d5132208e201bc03700ce027c0028657007a02a201bc063008a01e48e281bf11da2afc01e8037122901e606c800480c7011401d822311de2d5c02ec0b102721624531885114b90116002803b0cae010c06881ab0e8e23bc5ab80b10b1a011202bc9f1143644b470b40458732290201ec3e9000900de2a69245035500a66948747023623bc2c48b5701aa28c2010c68d004100663128018804700f44fe4021898a001200cca9300090036163800480170c74002c005001a03f407d8019021e01ec01d858d01860324078802109ae002a006c00d0043001403d80fb021a037407f8121058a002a00cc2430015001600c8005001602b41264019800a0036656800b8076003402b801900f604440a8810d01c6043c17c8021001603f431b81150b1a04cc484890b121e030c083861f0c4220f463187b7018a032437d8799100a1f9401180370cce0d240148f86806f188402281ff04b200dc03140459c163d5c01bc70501ed008e36e86df0481008600c80e3021a033400c80210046050c012402380ae006403d81890289008600680570032043c17c80e3021a01ec0a88111007600dc06e8b4f0c321b5c13180e91212242c41e8c1b1d6a02446318bd103e6147c28e895b0f3203da00cc057000a0064037802d0076008c0388517001a2a6c0138625008a18dc04082f911de03840438021077200cc11e81410aa201d4017c9af02f500863108a9b11ea318c17c8695010a227c2128af1018a1e6405a8963095d00660118057000a003401d83cd005e29d45228a23242204542c682f91212036c0618107026620f45c0868d017e15340f58617029602f402585db0452017451a81e10042045c00c846b00f1008601090e3001a0be410b821f06923e1c1f880e90196459c091819b21e5017602b800d005e288c17c83cd0076008c522858d020e04cc0e78115121e1edc484883d1062001431b915b04a2324a017c00d079a008c02b80050c6e00ec01786951536012406d88ef11ea23b447c858d0b222d5c5c88c6315ce2afc3db89371436025c049876b1ebe0be40a7811f01c208dc1138184805f008c00683cd00ae00ec4a78a49144e04542c6855105f2242406d80c3026620f4062861f0c42199c3cc83491f0e1f94014c3fb01dd008e014800d000a))) (q (ReplayFast.packedGroup 5 0x3400080970e86050400586310c662d3c09580bc80470004908401b800246ea004c0090076006c69480368037002401d801b0b1a00040e1855104c2277a00dc0090076093c000800d126e27645248829148625a45228a9b009209845f988ef11ea23b42c88b8d16ae318c57382bf157e011c01f895b076e11cc26380c90d5607340c380eb21e60c1c50d40098012006c000800d00b200ec08d85830b1229842ed8539022e3dba00dc00d012e1d0c31880e91bf2046a008c11b0e8e160c47780a30a6d0026694800d0002025c00587430c6203a40a08ff1169e001e48e80be8003003404b8001005a002405c80070d42010401c40098002002400680971706009a004c001005a1d1c47788f511f22e3463187b7002200e400480c715921c0c0008055001a252c03b85db0f1a0fc4202801b00a601ba00dc001005a23cc61884bd003500260008011007200243a388f90f6e23d45738055010200b400686d5015e1b6436d801b07e200bc011806e805f3bb403640238c3203b4610401b800200b41768085001a0e246bc8f170155004600d803b049e0004004874711f21edc47a8ae718c623b44778055010200b4042800d012e00440388517004601bc5cf8027009a01da011cb8d0c32256c5888c31011e022c22183030f3a1e6440580f70232026200dc6d5015e00040068097002201c42a6804b00cd00260068009010e003404b81ed1b0e04d400d807c803f025c315870d043603ba00bc7050211002604b808700b2100c1b180c521e62b4c23f91af0cca005c0ba801e800f03440218003807a008a000c00d0002000c2ed925a800700042f8800700760024017800300661d1c2c688ef11ea24dc5248a4313e22d5c6318ac91966139c04a402f858200ba004c02f0002003436a80af1dda0022017c0350076001c00085f101a200bc02e80330e8e163402b88ef11ea24dc5248a43148a2d5c6318ae700bf2b244ad809480bb00ec0038035005e093c02b80d10235015e068858d0b1e164449b8a491436290c1258969148a23bc47a88ed17e62e345ab8c6315ce2afc01f895b098e032407b84a2805f034401d80070002003404b88290b1a036c1db85db1ec600ba025c5db00d6012c114821b0e2643cc7fa835b22cd00d602f8000800f00040068097013e036403185390a763fc42c185b30126030c05a8277006602bc05f80b7034a43cc22586cd0d9e01cc146400180ca135c0008007006a019402b807701e20032020c06b01bd001e0068065012e301c03280070082015e160803280830004006806501ce42ba003c00d00ca3a3c0204001800e000402b8065001a000c3a388ef16ae) (q (ReplayFast.packedGroup 4 0xbb401d80e301ba1b5c068811300ee16246df80c11216243c63187b724e225dc56487030e0a14343c48c4f036a0fc401883bf0835004e00b801901220274157840b0025006620480ac802f000402d400d80320092005c001021900260008024800b0004088400380f60006001800101960014141800b000700340028003001200040118695029100360048021000900260688005802e009c006803b000a000404b8009002e01643a388ef16ae0c6c1db808901ca02942038ff51eca2ec40464009801a005c02c8001001a001404b874301a6035c29e80890b06002200bc00d012e2e0c0024009876e036a002c005000201d40158005004e00240068001012e1d0c3368b4f002218c4074891d017e270a004c005000204ba002c001001205a400680970012005c6948004802f00ec04b862b003e1c34077812717720354203801c800b046c2c180050a71002e073800c801300ec004800d012e002c6948c8300b201141118125076e23bc2c68b8d148e02c40f58028801700ec004800b044623bc47a8b8d16ae318c5738b8b002e049466b858d1492290c522805f13e1005e00081c30dae006a008c0970e8614e431880e88017002401d822311de23d45c68b5718c62e2c0058cd7002227dc5348a6d002e2fda008c00d012e1d0c30b80108017) (ReplayFast.packedGroup 3 0x1200040738015000300040128001000600140068625000e033c0a24007800a189435980e1089a03343a14005800a0004001800b001a043c07180dd01a21b5c30c803b000e03f42c6807f01360144182830308861114484890b1206003c60d8c63057e218c43c895b009e1274001858d0a2e020c7f14007800200940098097001a05040088d3501522d3c4e180e92442001a009c0010006002c002803b01ba1b5c068800d021e038c018810310a20efc1f9884901422424485890301661ebc60d8c6310862c444ad806103961e1a006c001001a000400981210176002c00280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  intro h28 h32 h44 h53 h58 h59 h64 h96 h100 h105 h107 h120 h122 h123 h125 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z870,Z4046,Z870,Z870⟩,Z1572,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z309 71),Z3686,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1031,(R Z4162 u120 120),Z1031,Z1031⟩,(R u100 Z1835 100),Z2639⟩,⟨⟨(R u107 Z519 107),Z3868,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u57 Z1229 57),(R u71 Z2000 71),(R Z2805 u120 120)⟩,⟨⟨(R u70 Z677 70),Z3965,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1423 u96 96),(R (R Z2328 u105 105) u125 125),(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z4070,Z902,Z902⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z370 1),Z3758,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1073 6),Z1881,Z2665⟩,⟨⟨Z574,Z3902,Z574,Z574⟩,(R (R Z1291 u28 28) u58 58),(R Z2086 u43 43),Z2869⟩,⟨⟨(R u71 Z721 71),Z3983,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,Z2356,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3579,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z4115,Z937,Z937⟩,Z1699,Z2557⟩,⟨⟨Z424,Z3789,Z424,Z424⟩,(R u7 Z1118 7),(R u6 Z1921 6),Z2733⟩,⟨⟨Z609,Z3924,Z609,Z609⟩,Z1333,(R u107 Z2214 107),(R u121 Z2943 121)⟩,⟨⟨(R Z786 u96 96),(R Z4005 u53 53),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1486,Z2376,Z3372⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3619,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,(R Z4142 u53 53),Z986,Z986⟩,Z1758,(R Z2593 u122 122)⟩,⟨⟨Z466,Z3835,Z466,Z466⟩,Z1163,Z1958,Z2770⟩,⟨⟨(R u6 Z642 6),Z3943,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1370 u123 123),Z2284,Z3178⟩,⟨⟨(R u65 Z832 65),Z4026,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,(R u127 Z2418 127),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z4054,Z875,Z875⟩,(R u127 Z1578 127),Z2470⟩,⟨⟨(R u71 Z313 71),Z3697,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1037,(R (R u100 Z1846 100) u108 108),(R Z2645 u123 123)⟩,⟨⟨(R u44 Z531 44),Z3876,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u121 Z1246 121),Z2011,(R (R Z2830 u53 53) u63 63)⟩,⟨⟨(R u7 Z688 7),(R Z3969 u53 53),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,Z2332,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3546,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z4074,Z911,Z911⟩,(R u1 Z1650 1),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z379 1),Z3762,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1089 70),Z1889,(R u100 Z2681 100)⟩,⟨⟨(R Z578 u108 108),Z3906,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1296,Z2126,(R Z2880 u64 64)⟩,⟨⟨(R u71 Z729 71),Z3987,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2360,Z3325⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3596,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z947,(R Z4119 u120 120),Z947,Z947⟩,(R Z1716 u36 36),(R Z2565 u58 58)⟩,⟨⟨Z437,Z3816,Z437,Z437⟩,(R u7 Z1127 7),Z1926,Z2745⟩,⟨⟨Z616,Z3928,Z616,Z616⟩,(R (R Z1344 u28 28) u59 59),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3096⟩,⟨⟨(R u1 Z795 1),Z4009,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1492 32),Z2380,Z3378⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3635,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z4147,Z995,Z995⟩,(R u100 Z1775 100),Z2604⟩,⟨⟨Z474,Z3841,Z474,Z474⟩,(R u32 Z1174 32),(R u7 Z1971 7),(R Z2778 u53 53)⟩,⟨⟨(R u6 Z650 6),Z3947,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1374 u123 123),Z2297,(R Z3182 u64 64)⟩,⟨⟨Z840,Z4030,Z840,Z840⟩,(R Z1529 u96 96),(R u127 Z2422 127),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R Z4058 u53 53),Z882,Z882⟩,(R u32 Z1590 32),(R Z2484 u108 108)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3713,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1045,(R (R u100 Z1850 100) u108 108),Z2649⟩,⟨⟨(R u44 Z545 44),Z3881,(R u44 Z545 44),(R u44 Z545 44)⟩,(R u121 Z1255 121),(R u100 Z2042 100),Z2845⟩,⟨⟨(R u7 Z700 7),Z3973,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1450,Z2339,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3566,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z4082,Z921,Z921⟩,(R u65 Z1670 65),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z396 65),Z3776,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),(R Z1900 u69 69),Z2688⟩,⟨⟨Z584,Z3910,Z584,Z584⟩,Z1309,Z2135,(R Z2885 u64 64)⟩,⟨⟨(R u32 Z742 32),Z3997,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1478 u125 125),Z2365,Z3333⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3610,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z4133,Z952,Z952⟩,Z1725,Z2571⟩,⟨⟨Z448,Z3825,Z448,Z448⟩,(R u71 Z1144 71),(R u70 Z1941 70),(R Z2751 u125 125)⟩,⟨⟨Z625,(R Z3932 u120 120),Z625,Z625⟩,(R Z1348 u59 59),(R u44 Z2239 44),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u1 Z804 1),Z4015,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1497 32),Z2386,Z3385⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3651,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z4151,Z999,Z999⟩,(R u107 Z1783 107),(R Z2616 u59 59)⟩,⟨⟨Z503,Z3860,Z503,Z503⟩,Z1190,(R u7 Z1977 7),Z2787⟩,⟨⟨(R u70 Z661 70),Z3951,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1409,Z2301,Z3199⟩,⟨⟨Z852,Z4037,Z852,Z852⟩,Z1534,Z2435,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z4063,Z892,Z892⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3739,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1057,Z1857,Z2656⟩,⟨⟨Z559,Z3898,Z559,Z559⟩,(R u121 Z1261 121),(R u57 Z2072 57),(R u127 Z2850 127)⟩,⟨⟨Z709,Z3979,Z709,Z709⟩,Z1455,Z2345,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3572,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z929,(R Z4086 u120 120),Z929,Z929⟩,(R u65 Z1682 65),Z2545⟩,⟨⟨(R u65 Z408 65),Z3783,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1105,(R u6 Z1912 6),Z2727⟩,⟨⟨Z596,Z3918,Z596,Z596⟩,(R Z1319 u122 122),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u32 Z758 32),Z4001,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1482 32),Z2369,Z3341⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3614,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z974,Z4137,Z974,Z974⟩,(R u100 Z1733 100),(R Z2588 u122 122)⟩,⟨⟨Z457,Z3829,Z457,Z457⟩,(R u71 Z1153 71),(R u70 Z1949 70),Z2765⟩,⟨⟨(R Z631 u69 69),Z3936,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1356,Z2277,(R (R Z3129 u53 53) u63 63)⟩,⟨⟨(R u65 Z824 65),Z4021,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,(R u107 Z2413 107),Z3401⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3670,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z4156,Z1003,Z1003⟩,(R u100 Z1826 100),(R Z2620 u59 59)⟩,⟨⟨(R u107 Z510 107),Z3864,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u57 Z1220 57),(R u71 Z1993 71),(R Z2800 u120 120)⟩,⟨⟨(R u70 Z670 70),Z3961,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,(R (R Z2323 u105 105) u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z860,Z4042,Z860,Z860⟩,(R u32 Z1539 32),(R u44 Z2446 44),Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3479,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z871,Z4048,Z871,Z871⟩,(R u127 Z1573 127),Z2464⟩,⟨⟨(R u71 Z310 71),Z3690,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,(R Z4163 u120 120),Z1032,Z1032⟩,(R u100 Z1837 100),(R Z2641 u123 123)⟩,⟨⟨Z521,Z3873,Z521,Z521⟩,(R u57 Z1231 57),(R u71 Z2002 71),Z2806⟩,⟨⟨(R u70 Z679 70),Z3966,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1424 u96 96),Z2329,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3521,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z903,Z4071,Z903,Z903⟩,(R u1 Z1644 1),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z373 1),Z3759,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1074 6),Z1883,Z2675⟩,⟨⟨(R Z575 u108 108),Z3903,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R Z1292 u28 28) u58 58),Z2117,Z2872⟩,⟨⟨(R u71 Z723 71),Z3984,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2357,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3589,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z939,Z4116,Z939,Z939⟩,Z1701,Z2560⟩,⟨⟨Z427,Z3791,Z427,Z427⟩,(R u7 Z1120 7),(R u6 Z1923 6),Z2738⟩,⟨⟨Z610,Z3925,Z610,Z610⟩,Z1336,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z789 u96 96),(R Z4006 u53 53),(R Z789 u96 96),(R Z789 u96 96)⟩,Z1487,Z2377,Z3373⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3620,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z991,(R Z4143 u120 120),Z991,Z991⟩,(R (R Z1768 u36 36) u43 43),Z2594⟩,⟨⟨Z468,Z3837,Z468,Z468⟩,Z1167,(R u7 Z1962 7),Z2771⟩,⟨⟨(R u6 Z644 6),Z3944,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1371 u123 123),Z2286,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z834 65),(R Z4027 u53 53),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1525,(R u107 Z2419 107),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z4055,Z876,Z876⟩,(R u127 Z1579 127),Z2471⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3706,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1039,(R (R u100 Z1847 100) u108 108),(R Z2646 u123 123)⟩,⟨⟨(R u44 Z534 44),Z3877,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u121 Z1249 121),Z2019,(R (R Z2832 u53 53) u63 63)⟩,⟨⟨(R u7 Z691 7),(R Z3970 u53 53),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1429,Z2333,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3547,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z4075,Z913,Z913⟩,(R u1 Z1653 1),(R u121 Z2525 121)⟩,⟨⟨(R u1 Z383 1),Z3763,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1091 70),Z1890,Z2682⟩,⟨⟨(R Z579 u108 108),Z3907,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1301,(R u44 Z2128 44),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z730 71),Z3988,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,Z2361,Z3327⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3602,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z949,Z4120,Z949,Z949⟩,(R u100 Z1721 100),(R Z2567 u58 58)⟩,⟨⟨Z440,Z3817,Z440,Z440⟩,(R u7 Z1129 7),(R u70 Z1935 70),(R Z2747 u125 125)⟩,⟨⟨Z618,(R Z3929 u53 53),Z618,Z618⟩,(R (R Z1345 u28 28) u59 59),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z4010,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1493 32),Z2381,Z3380⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3639,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z996,(R Z4148 u53 53),Z996,Z996⟩,(R u107 (R u100 Z1777 100) 107),Z2607⟩,⟨⟨Z480,Z3854,Z480,Z480⟩,(R u32 Z1178 32),(R u7 Z1973 7),Z2784⟩,⟨⟨(R u6 Z651 6),Z3948,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1403,Z2298,(R Z3183 u58 58)⟩,⟨⟨Z845,Z4032,Z845,Z845⟩,(R Z1530 u96 96),(R u127 Z2424 127),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,(R Z4059 u120 120),Z884,Z884⟩,(R u32 Z1595 32),(R Z2486 u108 108)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3726,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1048,(R (R u100 Z1851 100) u108 108),Z2651⟩,⟨⟨(R Z548 u28 28),Z3895,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u121 Z1257 121),(R u100 Z2048 100),(R u127 Z2846 127)⟩,⟨⟨(R u7 Z701 7),Z3974,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1451,Z2341,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3568,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z4083,Z925,Z925⟩,(R u65 Z1673 65),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z399 65),Z3778,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),(R Z1901 u69 69),(R u100 Z2689 100)⟩,⟨⟨Z587,Z3911,Z587,Z587⟩,Z1312,(R Z2142 u58 58),(R u57 Z2923 57)⟩,⟨⟨(R u32 Z749 32),Z3998,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1479 u125 125),Z2366,Z3335⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3611,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z958,Z4134,Z958,Z958⟩,Z1727,Z2577⟩,⟨⟨Z450,Z3826,Z450,Z450⟩,(R u71 Z1148 71),(R u70 Z1944 70),(R Z2752 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3933,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1351,(R u44 Z2242 44),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z806 1),Z4016,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,(R u107 Z2409 107),Z3386⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3661,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,(R Z4153 u53 53),Z1000,Z1000⟩,Z1784,Z2617⟩,⟨⟨(R u107 Z504 107),Z3861,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1213 u96 96) u120 120),Z1979,Z2788⟩,⟨⟨(R u70 Z664 70),Z3952,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1410,Z2302,Z3200⟩,⟨⟨Z854,Z4039,Z854,Z854⟩,(R u32 Z1535 32),(R u44 Z2440 44),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z4066,Z894,Z894⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3743,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1063 6),Z1863,Z2658⟩,⟨⟨Z561,Z3899,Z561,Z561⟩,Z1263,(R u57 Z2074 57),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z714 71),Z3980,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2346,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3574,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z4087,Z931,Z931⟩,(R u65 Z1685 65),Z2548⟩,⟨⟨(R u65 Z411 65),Z3784,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1110,(R u6 Z1915 6),Z2729⟩,⟨⟨Z599,Z3921,Z599,Z599⟩,(R Z1320 u122 122),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u57 Z2927 57)⟩,⟨⟨Z761,Z4002,Z761,Z761⟩,(R u32 Z1483 32),Z2371,Z3351⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3615,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u28 28),Z4138,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1736,(R Z2589 u122 122)⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,(R u71 Z1155 71),(R u70 Z1950 70),Z2766⟩,⟨⟨Z633,Z3939,Z633,Z633⟩,Z1360,Z2279,Z3158⟩,⟨⟨(R u65 Z826 65),Z4023,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,(R u127 (R u107 Z2414 107) 127),Z3403⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3672,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,(R (R Z4158 u53 53) u120 120),Z1004,Z1004⟩,(R u100 Z1828 100),Z2623⟩,⟨⟨Z512,Z3865,Z512,Z512⟩,(R u57 Z1223 57),(R u71 Z1994 71),(R Z2801 u120 120)⟩,⟨⟨(R u70 Z673 70),Z3962,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1417,(R (R Z2325 u105 105) u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z863,(R Z4043 u53 53),Z863,Z863⟩,(R u32 Z1540 32),(R u44 Z2448 44),Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3488,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z872,Z4049,Z872,Z872⟩,(R u127 Z1575 127),Z2465⟩,⟨⟨(R u71 Z311 71),Z3691,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z4165,Z1034,Z1034⟩,(R u100 Z1838 100),(R Z2642 u123 123)⟩,⟨⟨Z527,Z3874,Z527,Z527⟩,(R u57 Z1232 57),(R u71 Z2003 71),Z2812⟩,⟨⟨Z682,Z3967,Z682,Z682⟩,(R Z1426 u96 96),Z2330,(R u127 Z3257 127)⟩⟩,⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨Z905,(R Z4072 u53 53),Z905,Z905⟩,(R u1 Z1647 1),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z376 1),Z3760,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1076 6),Z1884,(R u100 Z2676 100)⟩,⟨⟨(R Z576 u108 108),Z3904,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R Z1293 u28 28) u58 58),(R u44 Z2121 44),Z2875⟩,⟨⟨(R u71 Z726 71),Z3985,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,Z2358,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3591,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,Z4117,Z942,Z942⟩,Z1710,(R Z2562 u58 58)⟩,⟨⟨Z431,Z3792,Z431,Z431⟩,(R u7 Z1122 7),(R u6 Z1924 6),Z2739⟩,⟨⟨Z612,Z3926,Z612,Z612⟩,Z1339,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3052⟩,⟨⟨(R Z790 u96 96),(R Z4007 u120 120),(R Z790 u96 96),(R Z790 u96 96)⟩,Z1488,Z2378,Z3375⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3632,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4144,Z992,Z992⟩,(R u100 Z1773 100),Z2595⟩,⟨⟨Z469,Z3839,Z469,Z469⟩,(R u32 Z1168 32),(R u7 Z1965 7),(R Z2776 u53 53)⟩,⟨⟨(R u6 Z647 6),Z3945,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1372 u123 123),Z2289,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z835 65),(R Z4028 u120 120),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1526,(R u127 (R u107 Z2420 107) 127),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3498,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z4056,Z878,Z878⟩,(R Z1581 u96 96),(R Z2482 u108 108)⟩,⟨⟨Z315,Z3708,Z315,Z315⟩,Z1041,(R u100 Z1848 100),Z2647⟩,⟨⟨(R u44 Z536 44),Z3878,(R u44 Z536 44),(R u44 Z536 44)⟩,(R u121 Z1251 121),Z2025,(R u127 Z2843 127)⟩,⟨⟨(R u7 Z694 7),(R Z3971 u120 120),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1434,Z2335,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3563,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z4079,Z916,Z916⟩,(R u1 Z1655 1),(R u121 Z2528 121)⟩,⟨⟨(R u1 Z386 1),Z3764,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1093 70),Z1892,(R u100 Z2683 100)⟩,⟨⟨Z580,Z3908,Z580,Z580⟩,Z1303,(R u44 Z2130 44),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z732 71),Z3993,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),Z2362,Z3328⟩⟩,⟨⟨⟨Z188,Z3603,Z188,Z188⟩,⟨Z950,Z4121,Z950,Z950⟩,(R u100 Z1722 100),Z2568⟩,⟨⟨Z442,Z3820,Z442,Z442⟩,(R u7 Z1130 7),(R u70 Z1938 70),(R Z2748 u125 125)⟩,⟨⟨Z619,(R Z3930 u53 53),Z619,Z619⟩,(R (R Z1346 u28 28) u59 59),(R u44 Z2235 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z800 1),Z4011,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1494 32),Z2382,Z3382⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3644,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z997,(R Z4149 u120 120),Z997,Z997⟩,(R u100 Z1778 100),Z2613⟩,⟨⟨Z486,Z3858,Z486,Z486⟩,(R u32 Z1181 32),(R u7 Z1974 7),Z2785⟩,⟨⟨(R u6 Z653 6),Z3949,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1404,Z2299,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z847,Z4033,Z847,Z847⟩,(R Z1531 u96 96),(R u127 (R u107 Z2425 107) 127),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z4060,Z886,Z886⟩,(R u32 Z1601 32),(R Z2487 u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3733,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1051 u69 69),Z1852,Z2652⟩,⟨⟨Z555,Z3896,Z555,Z555⟩,(R u121 Z1258 121),(R Z2061 u120 120),(R u127 Z2847 127)⟩,⟨⟨(R u7 Z704 7),Z3975,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1453,Z2342,Z3302⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3569,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,Z4084,Z926,Z926⟩,(R u65 Z1676 65),Z2537⟩,⟨⟨(R u65 Z402 65),Z3780,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1102 70),(R Z1902 u69 69),(R u100 Z2693 100)⟩,⟨⟨Z590,Z3912,Z590,Z590⟩,(R Z1317 u122 122),Z2161,(R u57 Z2924 57)⟩,⟨⟨(R u32 Z751 32),Z3999,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1480 u125 125),Z2367,Z3337⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3612,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z972 u28 28),(R Z4135 u53 53),(R Z972 u28 28),(R Z972 u28 28)⟩,(R u100 Z1730 100),Z2579⟩,⟨⟨Z451,Z3827,Z451,Z451⟩,(R u71 Z1150 71),(R u70 Z1946 70),Z2753⟩,⟨⟨(R Z628 u69 69),Z3934,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1353,(R u44 (R (R Z2247 u36 36) u43 43) 44),(R u57 Z3112 57)⟩,⟨⟨Z814,Z4017,Z814,Z814⟩,Z1500,(R u127 Z2411 127),Z3388⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3663,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,(R Z4154 u120 120),Z1001,Z1001⟩,(R u107 Z1786 107),(R Z2618 u59 59)⟩,⟨⟨Z506,Z3862,Z506,Z506⟩,(R (R Z1214 u96 96) u120 120),(R u71 Z1988 71),Z2796⟩,⟨⟨(R u70 Z667 70),Z3957,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1411,Z2304,Z3204⟩,⟨⟨Z856,Z4040,Z856,Z856⟩,(R u32 Z1536 32),(R u44 Z2442 44),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3515,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z4068,Z896,Z896⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3746,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1069 6),(R (R Z1875 u5 5) u53 53),Z2660⟩,⟨⟨Z564,Z3900,Z564,Z564⟩,Z1269,(R u57 Z2081 57),Z2862⟩,⟨⟨(R u71 Z717 71),Z3981,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2348,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3575,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z933,Z4088,Z933,Z933⟩,(R Z1687 u105 105),Z2551⟩,⟨⟨(R Z417 u105 105),Z3786,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1113 7),(R u6 Z1918 6),Z2730⟩,⟨⟨(R Z601 u5 5),Z3922,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1321 u122 122),(R (R Z2168 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z772,Z4003,Z772,Z772⟩,(R u32 Z1484 32),Z2372,Z3352⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3616,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u28 28),Z4140,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1744,(R Z2591 u122 122)⟩,⟨⟨Z460,Z3832,Z460,Z460⟩,(R u71 Z1156 71),(R u70 Z1951 70),Z2767⟩,⟨⟨(R u6 Z638 6),Z3940,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1362,Z2281,Z3166⟩,⟨⟨(R u65 Z828 65),Z4024,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,(R u107 Z2415 107),Z3412⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3674,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4159 u53 53),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1829 100),Z2626⟩,⟨⟨(R u107 Z513 107),Z3866,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1225 57),(R u71 Z1997 71),(R Z2802 u120 120)⟩,⟨⟨(R u70 Z674 70),Z3963,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1421,(R Z2326 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z866,(R Z4044 u120 120),Z866,Z866⟩,(R Z1560 u63 63),Z2450,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3489,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,Z4052,Z873,Z873⟩,(R u127 Z1576 127),Z2469⟩,⟨⟨(R u71 Z312 71),Z3696,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1035,(R u100 Z1841 100),(R Z2644 u123 123)⟩,⟨⟨Z528,Z3875,Z528,Z528⟩,(R u57 Z1234 57),(R u71 Z2004 71),Z2813⟩,⟨⟨Z686,Z3968,Z686,Z686⟩,(R Z1427 u96 96),Z2331,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3524,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z907,(R Z4073 u120 120),Z907,Z907⟩,(R u1 Z1649 1),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z377 1),Z3761,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1077 6),Z1886,Z2677⟩,⟨⟨(R Z577 u108 108),Z3905,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1295 u28 28) u58 58),Z2124,Z2878⟩,⟨⟨(R u71 Z727 71),Z3986,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,Z2359,Z3324⟩⟩,⟨⟨⟨Z141,Z3593,Z141,Z141⟩,⟨Z945,(R Z4118 u53 53),Z945,Z945⟩,(R Z1715 u36 36),(R Z2563 u58 58)⟩,⟨⟨Z433,Z3813,Z433,Z433⟩,(R u7 Z1124 7),(R u6 Z1925 6),Z2742⟩,⟨⟨Z613,Z3927,Z613,Z613⟩,(R Z1343 u28 28),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z792,(R Z4008 u120 120),Z792,Z792⟩,Z1490,Z2379,Z3376⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3633,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z4145,Z994,Z994⟩,(R u107 (R u100 Z1774 100) 107),Z2598⟩,⟨⟨Z472,Z3840,Z472,Z472⟩,(R u32 Z1172 32),(R u7 Z1968 7),(R Z2777 u53 53)⟩,⟨⟨(R u6 Z648 6),Z3946,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1373 u123 123),Z2292,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4029,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1528 u96 96),(R u107 Z2421 107),Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3500,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z4057,Z880,Z880⟩,(R u32 Z1589 32),(R Z2483 u108 108)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3710,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1043,(R (R u100 Z1849 100) u108 108),Z2648⟩,⟨⟨(R u44 Z540 44),Z3879,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u121 Z1252 121),(R Z2033 u36 36),Z2844⟩,⟨⟨(R u7 Z697 7),(R Z3972 u120 120),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1449,Z2337,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3564,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z4081,Z919,Z919⟩,(R u1 Z1659 1),(R u121 Z2529 121)⟩,⟨⟨Z391,Z3775,Z391,Z391⟩,(R u70 Z1097 70),Z1895,(R u100 Z2687 100)⟩,⟨⟨Z581,Z3909,Z581,Z581⟩,Z1307,(R u44 Z2132 44),(R Z2884 u64 64)⟩,⟨⟨Z739,Z3994,Z739,Z739⟩,(R Z1477 u125 125),Z2363,Z3331⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3606,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z4132,Z951,Z951⟩,Z1724,Z2570⟩,⟨⟨Z443,Z3823,Z443,Z443⟩,(R u71 Z1142 71),(R u70 Z1940 70),(R Z2750 u125 125)⟩,⟨⟨Z622,(R Z3931 u120 120),Z622,Z622⟩,(R (R Z1347 u28 28) u59 59),(R u44 Z2236 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z802 1),Z4012,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1496 32),Z2384,Z3384⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3645,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z4150,Z998,Z998⟩,(R u107 (R u100 Z1780 100) 107),(R Z2615 u59 59)⟩,⟨⟨(R Z496 u43 43),Z3859,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1186,(R u7 Z1976 7),Z2786⟩,⟨⟨Z656,Z3950,Z656,Z656⟩,Z1405,Z2300,Z3198⟩,⟨⟨Z849,Z4034,Z849,Z849⟩,(R Z1533 u96 96),(R u127 (R u107 Z2427 107) 127),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z4061,Z889,Z889⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2488⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3735,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1053 u69 69),Z1854,Z2654⟩,⟨⟨Z556,Z3897,Z556,Z556⟩,(R u121 Z1260 121),(R u57 Z2070 57),(R u127 Z2849 127)⟩,⟨⟨(R u7 Z706 7),Z3976,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1454,Z2343,(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,(R Z4085 u53 53),Z928,Z928⟩,(R u65 Z1679 65),Z2541⟩,⟨⟨(R u65 Z405 65),Z3782,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),Z1905,(R Z2695 u120 120)⟩,⟨⟨Z593,Z3917,Z593,Z593⟩,(R Z1318 u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u57 Z2925 57)⟩,⟨⟨(R u32 Z755 32),Z4000,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1481,Z2368,Z3339⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3613,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z973 u28 28),(R Z4136 u120 120),(R Z973 u28 28),(R Z973 u28 28)⟩,(R u100 Z1731 100),Z2586⟩,⟨⟨Z454,Z3828,Z454,Z454⟩,(R u71 Z1152 71),(R u70 Z1947 70),Z2764⟩,⟨⟨(R Z630 u69 69),Z3935,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1354,Z2276,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z821 65),Z4018,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1506,Z2412,Z3390⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3665,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z4155,Z1002,Z1002⟩,(R u107 Z1789 107),(R Z2619 u59 59)⟩,⟨⟨(R u107 Z507 107),Z3863,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1216,(R u71 Z1991 71),Z2797⟩,⟨⟨(R u70 Z668 70),Z3958,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,Z2311,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z858,Z4041,Z858,Z858⟩,(R u32 Z1537 32),Z2444,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4069,Z898,Z898⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2502 57)⟩,⟨⟨Z368,Z3756,Z368,Z368⟩,(R u6 Z1071 6),Z1880,Z2662⟩,⟨⟨Z567,Z3901,Z567,Z567⟩,Z1274,(R u57 Z2083 57),Z2863⟩,⟨⟨(R u71 Z720 71),Z3982,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2351,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3577,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z4114,Z935,Z935⟩,Z1693,Z2554⟩,⟨⟨Z421,Z3787,Z421,Z421⟩,(R u7 Z1116 7),(R u6 Z1920 6),Z2732⟩,⟨⟨(R Z602 u5 5),Z3923,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1322,(R (R Z2169 u108 108) u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z778,Z4004,Z778,Z778⟩,(R u32 Z1485 32),Z2374,Z3353⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3617,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u28 28),Z4141,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1746,(R Z2592 u122 122)⟩,⟨⟨Z463,Z3833,Z463,Z463⟩,Z1158,Z1952,Z2768⟩,⟨⟨(R u6 Z641 6),Z3942,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1365,Z2283,Z3168⟩,⟨⟨(R u65 Z830 65),Z4025,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R u127 Z2416 127),Z3413⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3680,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4160 u53 53),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u100 Z1831 100),Z2633⟩,⟨⟨(R u107 Z516 107),Z3867,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u57 Z1226 57),(R u71 Z1999 71),(R Z2803 u120 120)⟩,⟨⟨(R u70 Z676 70),Z3964,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1422 u96 96),(R (R Z2327 u105 105) u125 125),(R u127 Z3245 127)⟩,⟨⟨Z868,Z4045,Z868,Z868⟩,Z1571,(R u44 Z2453 44),Z3470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
