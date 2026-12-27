import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2434321 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (lf 8560118005452542083208) (lf 55531042021443) (lf 55531981545509)) (node (lf 117110136283283) (lf 12819226791) (lf 113813212455107) (lf 1941613)) (node (lf 6241361947) (lf 35737953443865) (lf 123709085573321) (lf 132507192107217)) (node (lf 6644080675) (lf 139101174472877) (lf 68725987057755) (lf 3195157))) (node (node (node (lf 13423149193) (lf 109962437656616) (lf 13423149193) (lf 13423149193)) (lf 102816082649251) (lf 125908377215173) (lf 60480119652422)) (node (lf 86871620378770) (lf 106114751783081) (lf 7315497035) (lf 68726792429613)) (node (lf 2214846491) (lf 34638710399027) (lf 679955) (lf 811059)) (node (lf 55528357437477) (lf 106115691405487) (lf 105181121517887267174711324) (lf 3178789))) (node (node (node (lf 13825851550) (lf 1572928) (lf 13825851550) (lf 13825851550)) (lf 4094009381) (lf 647239) (lf 62129454227497)) (node (lf 119309428007061) (lf 1482805) (lf 5436465223) (lf 139104396091597)) (node (lf 12819095707) (lf 1548349) (lf 118761551593620) (lf 141304224686273)) (node (lf 1026915284316102818) (lf 106115691421857) (lf 53332690051105) (lf 3309875))) (node (node (node (lf 29138736029715) (lf 131956428636256) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 128107668906181) (lf 1925227)) (node (lf 87421711769747) (lf 101167217803412) (lf 16040714439) (lf 132507192090799)) (node (lf 10625756950164884652056) (lf 68723570810909) (lf 1794139) (lf 3178761)) (node (lf 26940786647049) (lf 4765294659) (lf 1153045214564909216) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 55531042086981) (lf 468429893160960036)) (node (lf 117110136348821) (lf 1450033) (lf 129206375243971) (lf 62129722712109)) (node (lf 4093878293) (lf 11511056563710483300376) (lf 132505178579145) (lf 141303419347177)) (node (lf 3615787041520735256611) (lf 7084401006900703232156) (lf 51133398294557) (lf 3162391))) (node (node (node (lf 147339658756124) (lf 1376296) (lf 147339658756124) (lf 147339658756124)) (lf 837765199746654370) (lf 1026937276696404162) (lf 60479716769830)) (node (lf 18143619751945) (lf 132503030833321) (lf 6241755205) (lf 132507057873125)) (node (lf 2080595991) (lf 279256166205636650) (lf 51132995625029) (lf 68726792364093)) (node (lf 10773348923201055662114) (lf 12819325103) (lf 53332690034719) (lf 3162407))) (node (node (node (lf 3422724115) (lf 138551887888456) (lf 3422724115) (lf 3422724115)) (lf 11879686315) (lf 1646665) (lf 7584161865)) (node (lf 7969822190145161576596) (lf 29140480991253) (lf 7449731147) (lf 8855504637150434525356)) (node (lf 14966841503) (lf 68723839311931) (lf 6308905030) (lf 141304157569216)) (node (lf 3154452519) (lf 141300197728441) (lf 436900847076114464) (lf 3211583))) (node (node (node (lf 46732801122323) (lf 131956697071716) (lf 46732801122323) (lf 46732801122323)) (lf 4228243499) (lf 7969930299079227113608) (lf 495455339820105802)) (node (lf 120407060603027) (lf 1515687) (lf 53331750412365) (lf 131407344681134)) (node (lf 123708011454623) (lf 106115557187765) (lf 423388948615282714) (lf 3195149)) (node (lf 3837174995301750308872) (lf 5570617411) (lf 827491) (lf 3318163)))) (node (node (node (node (lf 1122313) (lf 125354526933016) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 112713432342723) (lf 128108474179749)) (node (lf 1237015) (lf 62125695672361) (lf 129207314800843) (lf 68726792478797)) (node (lf 10805813403) (lf 12953526441) (lf 1080978823360118984) (lf 141303419314353)) (node (lf 93469629776035) (lf 9298010295745849426076) (lf 68725987057749) (lf 3162395))) (node (node (node (lf 13691617436) (lf 116560715481146) (lf 13691617436) (lf 13691617436)) (lf 1417261) (lf 4899528771) (lf 7047258185)) (node (lf 252219172996677640) (lf 1080961229026328744) (lf 13758980293) (lf 139104127639781)) (node (lf 6375596055) (lf 105016045559963) (lf 50583239802948) (lf 68726725247036)) (node (lf 99517413499043) (lf 35738222010417) (lf 6376087583) (lf 3162411))) (node (node (node (lf 5570224147) (lf 125358553464916) (lf 5570224147) (lf 5570224147)) (lf 11879686309) (lf 468414498119122952) (lf 132506789388489)) (node (lf 1269787) (lf 270246767524986900) (lf 14027448523) (lf 62129856929871)) (node (lf 35736342749209) (lf 68723570860077) (lf 123709622493385) (lf 3187075)) (node (lf 11342766243) (lf 141300197630113) (lf 141302345490649) (lf 3227973))) (node (node (node (lf 46732801187861) (lf 138554169589866) (lf 46732801187861) (lf 46732801187861)) (lf 4058562945784431853606) (lf 8560262142083443753096) (lf 495454789460115498)) (node (lf 120409073901723) (lf 104465954029718) (lf 62127843418185) (lf 62129856716849)) (node (lf 864779649745649816) (lf 103916399665325) (lf 14899962058) (lf 3326221)) (node (lf 128104984289447) (lf 13624713411) (lf 876643) (lf 3309933)))) (node (node (node (node (lf 145140367032329) (lf 1245208) (lf 145140367032329) (lf 145140367032329)) (lf 129204361732267) (lf 125907840311491) (lf 1062977070777794724)) (node (lf 1252017190694215698) (lf 11216124826914795126824) (lf 1053962173398212802) (lf 62129722662957)) (node (lf 12684894365) (lf 106115288703129) (lf 5704933443) (lf 9445818464107209818288)) (node (lf 29140078338083) (lf 35738356244511) (lf 68725718556749) (lf 3178785))) (node (node (node (lf 148439304618014) (lf 116561118134336) (lf 148439304618014) (lf 148439304618014)) (lf 7315234859) (lf 598087) (lf 860233)) (node (lf 88520954912905) (lf 3557187603) (lf 15906480325) (lf 139104127639725)) (node (lf 10805829783) (lf 104466222637210) (lf 119311307415701) (lf 17181941948)) (node (lf 125905692598437) (lf 292768064666468384) (lf 123160269275294) (lf 3178801))) (node (node (node (lf 10403094675) (lf 123159932829786) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 128107668906183) (lf 131957033566408)) (node (lf 50031738740763) (lf 103916265447573) (lf 13893198023) (lf 7449960527)) (node (lf 53328528777241) (lf 68723839311925) (lf 123159866671304) (lf 3260675)) (node (lf 1384489) (lf 9445602264933595480224) (lf 141302345441489) (lf 3342667))) (node (node (node (lf 99516071190675) (lf 2064508) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 58829979607107) (lf 130857723322538)) (node (lf 981886983952629915) (lf 4362543157) (lf 12396716465226540220488) (lf 508967238281003056)) (node (lf 1335331) (lf 139100906021021) (lf 14698496154) (lf 3260687)) (node (lf 128105521225897) (lf 46734143692867) (lf 7181459491) (lf 3285391))))) (node (node (node (node (node (lf 548883) (lf 92369177608216) (lf 548883) (lf 548883)) (lf 8560118009301034123400) (lf 46734412161093) (lf 59930162274341)) (node (lf 99516339658901) (lf 16040452263) (lf 120410416455883) (lf 62129722712165)) (node (lf 2214830101) (lf 4362543145) (lf 132505178595529) (lf 141303419363561)) (node (lf 2886000675) (lf 139101174472861) (lf 53332555816989) (lf 3227925))) (node (node (node (lf 368669) (lf 125355600674856) (lf 368669) (lf 368669)) (lf 129204361715875) (lf 125908377247941) (lf 60480119652390)) (node (lf 1253401) (lf 132503030849705) (lf 5436448837) (lf 110016382146554406048989228)) (node (lf 2214846487) (lf 33539064487979) (lf 6107586627) (lf 679987)) (node (lf 55528894308389) (lf 106115691405471) (lf 1826911) (lf 3195173))) (node (node (node (lf 1204243) (lf 123158724870216) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 113812943986883) (lf 7047258185)) (node (lf 119309428072601) (lf 31339638579221) (lf 6376005711) (lf 139104396091565)) (node (lf 14966579355) (lf 35738222026805) (lf 14295793812) (lf 141304224555201)) (node (lf 1026919682631049378) (lf 141300197744829) (lf 53332555735073) (lf 3211577))) (node (node (node (lf 46730922074131) (lf 138553498501216) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 128106595131529) (lf 61030211084331)) (node (lf 102815008792731) (lf 103366241058964) (lf 16040845519) (lf 131957436268750)) (node (lf 106113677910173) (lf 95507501207548606221221916) (lf 51133398278219) (lf 3211529)) (node (lf 57727649128485) (lf 5033730115) (lf 1153045214564843680) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 11953868503918762827842) (lf 486445941139210276)) (node (lf 810733705035423890) (lf 62125695688745) (lf 129207314784459) (lf 68726792478821)) (node (lf 6241361941) (lf 12953526453) (lf 132506252353741) (lf 141303419347121)) (node (lf 11208532131) (lf 9298023808194401697964) (lf 68725718605901) (lf 3211543))) (node (node (node (lf 1417373) (lf 102266661453876) (lf 1417373) (lf 1417373)) (lf 1053937981860438178) (lf 1026937276964839618) (lf 1908841)) (node (lf 252219172996694036) (lf 132504104607917) (lf 7315497029) (lf 139104396091627)) (node (lf 4228112411) (lf 279256166205636634) (lf 51132995624981) (lf 8389492828)) (node (lf 95119098552483) (lf 12819325087) (lf 6510338127) (lf 3211559))) (node (node (node (lf 5570207763) (lf 1638472) (lf 5570207763) (lf 5570207763)) (lf 11611234469) (lf 44535120453701) (lf 7584161833)) (node (lf 7969822186296669536392) (lf 33538930286629) (lf 6375989319) (lf 9298240007368015970476)) (node (lf 8191210140627843104918) (lf 33539064504365) (lf 6308904982) (lf 141304157438144)) (node (lf 3154436131) (lf 106115557105825) (lf 53332622835744) (lf 3309887))) (node (node (node (lf 29139004497941) (lf 138553766936676) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 8560226109437932765320) (lf 495455339820105770)) (node (lf 120409073885339) (lf 12819161239) (lf 62127843434569) (lf 1974385)) (node (lf 106113677893785) (lf 106115557187757) (lf 414381199000682522) (lf 3244301)) (node (lf 97318121824421) (lf 6644359235) (lf 7181475939) (lf 3342687)))) (node (node (node (node (lf 40134926082057) (lf 128653061865496) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318609451) (lf 117111478853827) (lf 130307497435301)) (node (lf 1677910035) (lf 62126769446957) (lf 129207314768067) (lf 68726792478765)) (node (lf 10537361557) (lf 12953526425) (lf 1080987069898670284) (lf 9445818464107210014928)) (node (lf 1351717) (lf 9298023808193998979228) (lf 53332555767837) (lf 3195163))) (node (node (node (lf 385055) (lf 123157785346106) (lf 385055) (lf 385055)) (lf 3288703019) (lf 4899528771) (lf 7047258153)) (node (lf 88520954929301) (lf 1080969475564880044) (lf 15906480331) (lf 130307900350669)) (node (lf 6375858207) (lf 103916399583387) (lf 50583239802900) (lf 68726725247036)) (node (lf 125905692565667) (lf 35738221944865) (lf 12913153249393756454942) (lf 3195179))) (node (node (node (lf 3422773267) (lf 131955623329876) (lf 3422773267) (lf 3422773267)) (lf 12685025453) (lf 468418346611163144) (lf 132506789388457)) (node (lf 32437673631771) (lf 252230719546621972) (lf 14027448519) (lf 62129856929839)) (node (lf 53328528793625) (lf 68723570860061) (lf 123709622493337) (lf 3195139)) (node (lf 11745435815) (lf 7121298999747529801888) (lf 123710025179297) (lf 3342661))) (node (node (node (lf 10182836931263069331474) (lf 1917034) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11879702699) (lf 1663051) (lf 130307900137643)) (node (lf 120409073868947) (lf 1515577) (lf 62128917192781) (lf 62129722695761)) (node (lf 1008894837821505688) (lf 103916399665309) (lf 122060489179290) (lf 3162383)) (node (lf 128105521160359) (lf 13624729795) (lf 811075) (lf 3342701)))) (node (node (node (node (lf 110512261243017) (lf 98967321215016) (lf 110512261243017) (lf 110512261243017)) (lf 102815948431523) (lf 125908377182403) (lf 127558718357668)) (node (lf 10268893331) (lf 11216124835161333678124) (lf 1679437) (lf 68727060930637)) (node (lf 12684861589) (lf 101716973658265) (lf 5704933395) (lf 9445818464106941382832)) (node (lf 55528357404707) (lf 1432179870104240158) (lf 68725718556701) (lf 3211553))) (node (node (node (lf 1433759) (lf 125357211287616) (lf 1433759) (lf 1433759)) (lf 3288703013) (lf 5302181955) (lf 860201)) (node (lf 101715631349909) (lf 3959840803) (lf 1062963875027697860) (lf 139104396091621)) (node (lf 12819112095) (lf 855787295844155546) (lf 14497259716) (lf 16980476092)) (node (lf 125906229469349) (lf 292768064398032928) (lf 122610177917086) (lf 3211569))) (node (node (node (lf 10403111059) (lf 138553095848026) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 119310502125705) (lf 131957033566376)) (node (lf 50031738707987) (lf 103915996881045) (lf 14966972619) (lf 7449960495)) (node (lf 53330676293661) (lf 68723839311917) (lf 123159866671256) (lf 3293443)) (node (lf 26940786663461) (lf 9445602264933327044768) (lf 141302345441441) (lf 3178833))) (node (node (lf 117108257235091) (lf 11745452199) (lf 12175256455500821782594) (lf 1071986469458493610)) (node (lf 981886983952621714) (lf 31339638497305) (lf 12396716473473078771788) (lf 508967238012370992)) (node (lf 2617548835) (lf 106115557138605) (lf 122060489179290) (lf 3293455)) (node (lf 6789194545579406164104) (lf 55530236715075) (lf 1876069) (lf 3309935))))) (node (node (node (node (node (lf 548899) (lf 102264782405656) (lf 548899) (lf 548899)) (lf 8560118009301034107016) (lf 55530505183301) (lf 486445941139456068)) (node (lf 117108525703317) (lf 16040583343) (lf 129206509478091) (lf 68727060930667)) (node (lf 4093911069) (lf 4362543129) (lf 132506252353743) (lf 132507192074449)) (node (lf 3422871587) (lf 139100905971885) (lf 51133398294605) (lf 3277077))) (node (node (node (lf 630813) (lf 128654135607336) (lf 630813) (lf 630813)) (lf 129205167055019) (lf 954875284611965122) (lf 57181181886502)) (node (lf 13745439023113) (lf 132504104607919) (lf 6241787981) (lf 110016824881924623630434348)) (node (lf 4228128799) (lf 33539064487963) (lf 6107586579) (lf 6577340466)) (node (lf 55528894341157) (lf 12953575599) (lf 6510338139) (lf 3227941))) (node (node (node (lf 1543675923) (lf 125357748158536) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 13826064583) (lf 7047258153)) (node (lf 6789122479188201341064) (lf 33538661834789) (lf 7449747535) (lf 139104127590605)) (node (lf 12819095703) (lf 35738222026797) (lf 118761551593620) (lf 141303419248833)) (node (lf 1368103) (lf 141300197744801) (lf 53332622934096) (lf 3244349))) (node (node (node (lf 29139004465171) (lf 1835104) (lf 29139004465171) (lf 29139004465171)) (lf 7449485359) (lf 128107668971721) (lf 59930565173323)) (node (lf 120407194837147) (lf 846777897163456660) (lf 8781650092566125297862) (lf 131957436268718)) (node (lf 106113677910169) (lf 95509714830349899919622172) (lf 51133398278171) (lf 3227913)) (node (lf 3837174995301750325284) (lf 5570601027) (lf 9445746397715736690848) (lf 3342685)))) (node (node (node (node (lf 1597603) (lf 119856968712216) (lf 1597603) (lf 1597603)) (lf 58827831861283) (lf 11953940561512800755778) (lf 130307766132933)) (node (lf 954848893111279762) (lf 62126769446959) (lf 120410416439491) (lf 59930565189709)) (node (lf 6241624093) (lf 12416622761) (lf 132506252353737) (lf 132507057660081)) (node (lf 11476967587) (lf 9298023808194401697948) (lf 68725718605853) (lf 3227927))) (node (node (node (lf 1679517) (lf 105565196386356) (lf 1679517) (lf 1679517)) (lf 1053944579064430763) (lf 1026937276964864197) (lf 7584161893)) (node (lf 252215324504653832) (lf 132504104607913) (lf 7315628109) (lf 132507057873101)) (node (lf 6375596059) (lf 279256166205571098) (lf 46734814781461) (lf 8389492796)) (node (lf 99517145063587) (lf 864796144299262110) (lf 6510338079) (lf 3227943))) (node (node (node (lf 1812127763) (lf 119860995244116) (lf 1812127763) (lf 1812127763)) (lf 12684992683) (lf 44535120437257) (lf 62129453998121)) (node (lf 7969822190145161576584) (lf 33538661720085) (lf 7449731143) (lf 1957999)) (node (lf 1318945) (lf 33539064504349) (lf 5503500310) (lf 141303352131776)) (node (lf 1324083581899038754) (lf 141300197728433) (lf 53332488618016) (lf 3350935))) (node (node (node (lf 46731190542357) (lf 1867876) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 8560262138234951729288) (lf 495455339819909162)) (node (lf 102815008776339) (lf 1564839) (lf 62128917192783) (lf 62129856946257)) (node (lf 123708011454621) (lf 106115557187741) (lf 423388398255423514) (lf 3260685)) (node (lf 92919941079177) (lf 3615931174303144902723) (lf 6778806339) (lf 3178861)))) (node (node (node (node (lf 145138219417609) (lf 131951596797976) (lf 145138219417609) (lf 145138219417609)) (lf 10994736881380184383522) (lf 125907571876035) (lf 129757943210180)) (node (lf 2080579607) (lf 62126769446953) (lf 981897982156300482) (lf 68727060930661)) (node (lf 12684861595) (lf 12416524441) (lf 696403) (lf 9445818464107210014896)) (node (lf 29139809902627) (lf 1564735) (lf 68725987057741) (lf 3244315))) (node (node (node (lf 647199) (lf 125356808634426) (lf 647199) (lf 647199)) (lf 3020251173) (lf 5302198343) (lf 925801)) (node (lf 119307280507029) (lf 3959857203) (lf 14027432133) (lf 130307900350637)) (node (lf 3468267126628559306774) (lf 105015911211163) (lf 46734747664404) (lf 141304224653501)) (node (lf 125906229436579) (lf 292768064666533936) (lf 123710025195727) (lf 3244331))) (node (node (node (lf 5570256915) (lf 138552693194836) (lf 5570256915) (lf 5570256915)) (lf 15906250925) (lf 468418346611146760) (lf 128108474212521)) (node (lf 50031738724379) (lf 270245118056103956) (lf 14966989007) (lf 7584211023)) (node (lf 53330676293663) (lf 35738221977645) (lf 119311307448473) (lf 3219847)) (node (lf 11745419427) (lf 9445602264933595545776) (lf 123710025113761) (lf 3162443))) (node (node (node (lf 10182981046451145187346) (lf 138554572243056) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11879702695) (lf 58829979623499) (lf 131407411765419)) (node (lf 837756402579759250) (lf 35737953542185) (lf 62128917192777) (lf 62129722499121)) (node (lf 1008911880453079196) (lf 139100906021045) (lf 14899962010) (lf 3211535)) (node (lf 128104984289445) (lf 111063963566275) (lf 811043) (lf 3162479)))) (node (node (node (node (lf 11275534473) (lf 102265856147496) (lf 11275534473) (lf 11275534473)) (lf 129204227498147) (lf 117111747322053) (lf 129757741613220)) (node (lf 10671562903) (lf 97318524526761) (lf 5167996997) (lf 68727060930605)) (node (lf 846764701413228692) (lf 106115288604825) (lf 745555) (lf 9445818463007429755056)) (node (lf 55528894275619) (lf 1432179320012783646) (lf 105180088500219139439820828) (lf 3244321))) (node (node (node (lf 1695903) (lf 128655746220096) (lf 1695903) (lf 1695903)) (lf 4094042157) (lf 5302181955) (lf 7047028777)) (node (lf 119307817394325) (lf 3959840787) (lf 1695823) (lf 132507057823949)) (node (lf 14966595743) (lf 103366643761306) (lf 118761551593620) (lf 140754468831420)) (node (lf 125906229502117) (lf 292766964886405152) (lf 1843297) (lf 3244337))) (node (node (node (lf 84672462880915) (lf 1785946) (lf 84672462880915) (lf 84672462880915)) (lf 8707709976289488486564) (lf 119311039013061) (lf 128108407095464)) (node (lf 10404224882845128286226) (lf 103366442524836) (lf 16040714443) (lf 13503521126143666798638)) (node (lf 53330676293657) (lf 68723839311901) (lf 119311240331416) (lf 3326211)) (node (lf 26940786663433) (lf 9445602263833815416992) (lf 1153045214564909264) (lf 3211601))) (node (node (lf 99516339626131) (lf 12819226795) (lf 12175328513094859710530) (lf 129758144315562)) (node (lf 1286173) (lf 3825639465) (lf 114912858317001) (lf 508966138500743216)) (node (lf 2885984291) (lf 106115557138589) (lf 53332555817045) (lf 3326223)) (node (lf 8560118009301034123428) (lf 46734412128323) (lf 59930162520133) (lf 3252619))))) (node (node (node (node (node (lf 141841429446674) (lf 105563317338136) (lf 141841429446674) (lf 141841429446674)) (lf 1400875) (lf 55531042054213) (lf 486445941139456036)) (node (lf 117110136316053) (lf 8781505959783715651750) (lf 120410282221763) (lf 62129722712141)) (node (lf 6241394717) (lf 3825541145) (lf 123709085556937) (lf 132507192074417)) (node (lf 6644129827) (lf 139100905971869) (lf 68725718605909) (lf 3326229))) (node (node (node (lf 630829) (lf 131952670539816) (lf 630829) (lf 630829)) (lf 129205167022243) (lf 1026932878649893058) (lf 60480119423014)) (node (lf 18143619768329) (lf 106114751766697) (lf 7315529805) (lf 110016824868412175078228012)) (node (lf 6375612447) (lf 34638576115739) (lf 1744981) (lf 2072701)) (node (lf 10773132750418941878306) (lf 12953575583) (lf 53332690034767) (lf 3309861))) (node (node (node (lf 1812111379) (lf 131954818023496) (lf 1812111379) (lf 1812111379)) (lf 3984766962290204688420) (lf 13826056386) (lf 57731139051561)) (node (lf 7969714099905612644488) (lf 33538661834773) (lf 6375989323) (lf 139104127590573)) (node (lf 14966579351) (lf 35738222026781) (lf 6375923735) (lf 141304157569248)) (node (lf 2751782947) (lf 106115557171361) (lf 53332622934048) (lf 3277117))) (node (node (node (lf 46731190509587) (lf 128658162139236) (lf 46731190509587) (lf 46731190509587)) (lf 3154468903) (lf 8560262142083443769540) (lf 59930565173291)) (node (lf 102814874558611) (lf 1564857) (lf 1712209) (lf 131957436039342)) (node (lf 123705863954585) (lf 95509714816837451367415836) (lf 423388948615282762) (lf 3178765)) (node (lf 3837174995301750325256) (lf 6644342851) (lf 1153045214162190496) (lf 3162463)))) (node (node (node (node (lf 13020446866) (lf 123155503644696) (lf 13020446866) (lf 13020446866)) (lf 10994520702001000833058) (lf 11953940565911115702338) (lf 130307766132901)) (node (lf 954862087519248530) (lf 35737416605737) (lf 129206509461699) (lf 59930565189677)) (node (lf 3394471143134332141588) (lf 12416622745) (lf 1008921229322191048) (lf 141303419314385)) (node (lf 11476983971) (lf 9298023808194401632412) (lf 53332555767885) (lf 3277079))) (node (node (node (lf 1679533) (lf 1474612) (lf 1679533) (lf 1679533)) (lf 1053944579064422562) (lf 1630279) (lf 860261)) (node (lf 252219172996694024) (lf 864788446912544936) (lf 14027432139) (lf 132507057873069)) (node (lf 4228112407) (lf 270248416591036442) (lf 51132995510293) (lf 8389361724)) (node (lf 125905424130211) (lf 1581121) (lf 6376087631) (lf 3309863))) (node (node (node (lf 3422740499) (lf 123159530176596) (lf 3422740499) (lf 3422740499)) (lf 15906218155) (lf 468418346611163204) (lf 7047028777)) (node (lf 7969822190145161560200) (lf 270246767524986916) (lf 7449862223) (lf 7584211051)) (node (lf 53328528793629) (lf 68723570860085) (lf 6308806678) (lf 3162371)) (node (lf 96218610196643) (lf 141300197728417) (lf 123710025179345) (lf 3178821))) (node (node (node (lf 46732801155093) (lf 131957099724906) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 8560262142083443769480) (lf 486447590205374506)) (node (lf 120407194820755) (lf 1368215) (lf 53331750395977) (lf 62129856946225)) (node (lf 123708011454617) (lf 139101174472891) (lf 122610245001371) (lf 3293453)) (node (lf 128104447402149) (lf 13356277955) (lf 6778806307) (lf 3195245)))) (node (node (node (node (lf 145140366901257) (lf 138548666662936) (lf 145140366901257) (lf 145140366901257)) (lf 102816082665643) (lf 117111747289283) (lf 129757943210148)) (node (lf 2080563219) (lf 11215908654132681343016) (lf 1053955576194228418) (lf 62129722662989)) (node (lf 10805813397) (lf 106115288703145) (lf 6107603027) (lf 8892402629997261095088)) (node (lf 55528088969251) (lf 35738356244527) (lf 68725987057693) (lf 3277083))) (node (node (node (lf 647215) (lf 1523770) (lf 647215) (lf 647215)) (lf 4094009387) (lf 5302198343) (lf 7584161833)) (node (lf 119307817394327) (lf 3557187619) (lf 15906513101) (lf 139104127639757)) (node (lf 10805829787) (lf 104466222637226) (lf 50583239688212) (lf 17181941996)) (node (lf 99517413531813) (lf 292768064666533920) (lf 123710025195679) (lf 3309867))) (node (node (node (lf 10134659219) (lf 1736788) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 128106595147973) (lf 132506789159081)) (node (lf 50029859659795) (lf 270246767524872212) (lf 16040730831) (lf 7584210991)) (node (lf 35736342732825) (lf 35738221977629) (lf 123709622395033) (lf 3227907)) (node (lf 95668787273890) (lf 9445602264933595545760) (lf 141302345490593) (lf 3244363))) (node (node (node (lf 86321931657363) (lf 1966192) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 58829979639883) (lf 130857723322570)) (node (lf 981871590655615122) (lf 35737953542169) (lf 12396644407632502292552) (lf 508967238281003088)) (node (lf 1008911880453079192) (lf 139100906021037) (lf 122060489179290) (lf 3244303)) (node (lf 128105521160357) (lf 1613893) (lf 7181459523) (lf 3211631)))) (node (node (node (node (lf 13423018121) (lf 105564391079976) (lf 13423018121) (lf 13423018121)) (lf 129205167038635) (lf 125907840344261) (lf 7449665575)) (node (lf 10671546515) (lf 132503030849709) (lf 6241755211) (lf 68726792429645)) (node (lf 1302559) (lf 1531963) (lf 680003) (lf 811091)) (node (lf 29140078370853) (lf 12953575611) (lf 105181121531399715726917660) (lf 3277089))) (node (node (node (lf 1695919) (lf 131954281152576) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 581699) (lf 7584161893)) (node (lf 119307280490633) (lf 11289668610479358230546) (lf 5436465227) (lf 132507057823917)) (node (lf 10671579287) (lf 104466155389082) (lf 14497259668) (lf 141304224686305)) (node (lf 810742502202319010) (lf 106115691421873) (lf 53332690051153) (lf 3309873))) (node (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 128107132035269) (lf 131957033337000)) (node (lf 10404368998033204142098) (lf 103366442524820) (lf 14966972615) (lf 132507192090831)) (node (lf 10625612834976808796184) (lf 68723570810925) (lf 123159866572952) (lf 3350935)) (node (lf 31339370061861) (lf 1597507) (lf 1013431976446263456) (lf 3244369))) (node (node (lf 117108525670547) (lf 16040452267) (lf 12175328519692063703115) (lf 130857655943338)) (node (lf 1946378261) (lf 3825639449) (lf 123709085573325) (lf 141303419363565)) (node (lf 3422855203) (lf 139101174472885) (lf 53332555817037) (lf 3178773)) (node (lf 8560081976655523119240) (lf 55530505150531) (lf 59930162520101) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2434321 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d663fc87588eaf1ff43ab47a58ffa1e923c6c7fd0f191e0e3fe87828ecb1ff43b247a990021fba3d1c8010f651e2640087a28f0320043c0477b8ffe1ec23b8c7ff0f511db63ff8788857f1f0415f40398ef600e2014c77100511dae3b580288ebb1db401440078eba001a3adc75b000d1d663ac80068eaf1d5c00349358c6224d24d1c5e913c5246e367891a84bf18cc4d142338466097a4ecc4b113b129662f485f30bea1d3e00381a90e9e1ffc3d04a5782ba0bdc1db4a5580360332529c4910ae1283650685e294a3138c26a871a89af1c5426b871c949f006c2374a4d8b46177a525c0eb0ae9292600d80ce948f06e41024a4582220f5a521c1430671290635686af006128fe34086f8947b087c19b4a3b82161cba3b9c773007128e6127822a934f10e44d3440f88a611541f0840e946f165c51ac3610e5d28ce1b0872f1463042c168476f80521fa43b74a2f8a3a1522516c71f0c0928ae342872c945316044264a278e2a12dc38d4a2587ee113a3a9c753000d1d5614b80290eaa1eea511c02908161dac3e8c7fd0fa1288611283369427064c5094a1f8036031250ec18f066d286e2c0872a943313e4448c8910071285e1138336942b064c1674a13838a07ea508c137022205ca507c439140928360b7855d0bb92816502862094170fdc273846894130d043964a078a3a2132502c71f0a99280e3a2850d0e35280618881bb122527fe20f861493fb024417849fb867e0cdc08a889e920f1afc48349f9852e27de01c87730f7127d6320898493e700b401586c893e315d42b8825b022a22ac01849ef8872153a4f6c5970e5e04142e348ad875622b24f5c5ab0b9627a6260854893cf00b4017838893cb05241d649e38c5e18924f0c5f10e4924d62f4893493bf06bc30b49dd8a2e228a4edc25307111dce3ff877293b30fc424b49d7823623da3fac7ff0fe91de601c80990ef21fe43c749d5856a0b3a4e9c407089d2746345872a939f0a5437e49cd863a0f4a4e5c15d0b9927262f48724938f147449d49c58a3a16942a449c3887213d4227444d889a07a24e0c651120526fe15a82d0937b194438e49bb8bd6181a3bbc777007126e621c854c936f14742d2893a936b14742d2854a93671a5430249b1869e1cba4d7c6950e5526b637386769357021c06749a98d9e269e2f88620930310bc4c049a587ee15024d1c1a3117926860d18608933f1a04302499d80de0b4a4cdc4f50b8926660d182ce932f0d0c1954995885e15224c9c5151275264602f8978931f05742e3498d86821cba4c5c1a305ad262628a85a30a95261e28a854a930b0a5437c49838a2a14c24c0c6cd0c4125fe2f586830c0d25f632188be92f70d0439d49798a2a14ca4bbc1530b9525d628a872492e713d437e4971887218924b7c4050c0925b628f875092d70c3c1704969857a1c924b3c5910e5525961fb854292c71a0439d49618b26257e28c851b112d25762f5868d081218124adc05f05c12566345872c92af1cb41a082dc92ab17ac34189538c7e18124a8c0070f561d4e4008752929f056c3bac77500712536120823b0779252e27a86f6894319c433584a108f5252603582d091cb01bc472494785f2251615a8343059d1d9e3b3802892871a1439549418a2a24fe0378532927b190c49a489b85721d463a8889a927710e42a4493986b21cba49bc06f05a124d620386048fab1ffc3ea438d87e212c4215438b871a00ac1c549318e8224c2480c50b1201235e1c188d692671b1439b492f8e6e1b14363892e92631cdc36186c1125f00c41c18738925b0bec495c013016124a618e816f019917962ab85e4924f0dfc16f49258d021852491c5a50b8d24862108544923f0534066491d8376194c30b491b8be218d448cc4390c41245e0dd86530d52185a46dc31711b51f9e3ff87e6922b0a841e9491386d20b723bec317055a0f4a3afc0390ebe1df2488c34f0655243e27a85ca921b1c8c29a490b86ea1cea484c36f0e71241e35e8030920b1874340872c9207108430a49018d7a1c7247fc39f067123de36088f691fb17a431048fb8bd2189247cc281008123de361803091eb107429d47918ffe1e423c9c8010f2523ce24083f491e30dfc39c48ef855a0f6a476c4230a8623ae16d861c91d30d6416b48e78be2188a472c5150a69238e1a4872e91c30dbc19c48df882e14ea46ec6c70061236e15683dc91b30c3417848d7870200c246ac4210a75234e2c0872e91a310dc31048cf8bd218223d6c7fd0f5923362208549099e1882465c6bb11931cfc39b48c78a3a16bc462c4410a91230e22085f10db21882460c2b5069e0b3a45fc4070c1122f62f4860691770b8c45cc37d116f0dec018425f84be083a45ac61b0c2e12e435f8030915b138445648b3844e19fa458c5eb0d0619aa457c5eb0d1619a2456c285008122ae2598736910f221c00348a980be14ca453c1930c39229607985749147101c2984895800e069444a48a186f2223a44fc6790cfe096c25980308eeb1dd43b4c0290eab1d543b4489d8d9e188a44dc74f000d22660388897800e2256014874f0ffe1d9a449c63f0c0d22463b987ff0fb5223e35c86b7006122361b4833891171a54444c3590e59221e01c875310021dd2442c7750071220e1f8867691030c54066487f810e150243ec1bb0c3521ee317863510d1) (q (ReplayFast.packedGroup 6 0x24da5b6c51f0a912dae148869d0df12da6048898696cf14542a44b5589ea172c5aa815e962f0bec4a48b16955b0d0c5564b6589ea2b825b1c4d9092d2d1e5a3857096c31aa430a4b5f8c3a1f0433e4b5d8b2601c44bc4b5b95aa2a4248fc44909ea00842ac891f0b952d660cf852909e617125abc5370a6a163c0cf4b4d8b062d32548c5c70b8a048c0af84f315212d5627a899b020e172a5a9c5cb09e61682343c4f10d0e1bda5a8c4210abd2d3e17e8add0c8a2b6c1a08962969b03542b44b4b88fa15b25a4c01308a12d1e0a18578968b172c25285c69687044c02c808a968314ec29f85750ae2017c089805901ea0fc425882d1007a0d0424b8b3f911e1cea518c2b514612cf62fa872496771ac439d4a31869a28c259cc19505a52cde358861c92930ad41a6894887fb01bc17d82b515a60b4c0ca83fc966b0bf45714b3386a21cb411c832896631a843d9443b887620ba597c55511a92cb6257850e96230d24552c15d076d10ee21d8aa514ee26c2514c59114512c3e23e80290fb12a9641482fd161e20a4432856108762cb4090404d8252013406f412193620d3c15a82d100be2a9442b8add10da28dc2ca85430ed610843c1832b10962c440238129024201d400980ae965b2c3c432843b164e20a2595c1330b562212594c5e90c661822593c34f136228dc3968595069e215c56e886d056a275455282d1032a1dac3b7805f0f061edc2a183f70842212c3278b2700ea2c64009845107d60fa43924b27808e012c197872504d22c72592c59d0eba1f8a54eca9d00e92ae62ca8ab89647153c2a4805101312c8602285210a952c7e0008074963b199c1084b1b8842186258cc9d5154a065444b4b17954a1da258ac521009a152a589c41b0a752c4615a8aa505a21d74023879701bd2c3e21d8b0b10c92c3615a8ae305a201a406f44cd899a1522585c591136110ee21d882e961301b405843fd8ee6221456a83fd160614ca1fec06d00c61d9c1fe8752960f17bc2f687528877219421d8878960b2b5449f8b038a32146c3a947a38ee622143bb87570ece2b541fe444b831e08a221dc7a30876112a580c34314ad10ee21d882895ff17c4439443b856a158417e8a8f15c62a94436892f10820d0c4a382d1032a01a457e843b15ce037c195443b85fa0ad4547886d125e21041a182d100de01a44a38195154a2b8c1cb839915ea16ac28a854b0a92026421d878e95fb1e543cb87570eba163c1fe4afb8b7e113a323c4070c8e14c438f88be95f3099413681e495ef0f9c3924af58ee61ddc442876715aa0ff45798756951f0ad40d1864515a22a3a579c51b00d214ca1fec51907fa14c2578c53115df0fdc30e4ac995920b42576c0d10ae92bae37c86f7051629f2574c21d0cf12b9e1a18ae582aa0eda571c2b5069a2b6603882d08f47112c56c88788f271e4c3d18211065e011c06f4ae18026115256cc31f1052215c17e87390e6e27c41a0825b15ba21b449786b115b20e2256fc69709e61bda56ec1a313a92b6e0d1860a8b4300a43f285a093e31ce44f8873695b3045408d85790a862b5e26d89d895ab164c2c7876895a70bf4552c2b515492b46169871f0a5a18220cfc195033e257a567c57d0a2e24fa566c5190a361d42565c5250ead2b261a08738958f1a9401487f2958b193c4224ac38bee148c3924ac1856a17c439285250a462afc31186db0eee1d5c106819503112afe0e481c7110d2af63b987ce957715fc55cc4ef0b892ade14a83b4954b0d2c54fc19f059d112e54f8aa50bf62a14432885710ba112c4174ab58a2a2782559c51d13c11e3e3ac878e95631ac439b4aaf9276212a556c29505ea0ed2552ca9f10f220bc54282b510ba14743928549154a251c0c985f110e61ac421c861d155710844254aa98c2e186c34086bb084221dc425864b154f0a544b94aa58a3a0ad439285f115352a7e4368879105e2a7c42e82b5154714743924a9f8bd62a7c414424783420d141478209048d2a8606d8896953f1fbc54d4a9d8f061daa54dc8731526210254cc5eb0e49112e15a844a952f103400387d2952b0ad439242478d1e091a549c7370e720e0c447444b8afa1474392853112f2159c1f38069093a112c20687cf0bea1d42225c54908961712548c75d0f3d2a3e15a872505a627542f685ef00e201a41a587510ece2a362c78a8b881214c2544c7570fad2a1e2be897890372a1c18182f910352a1e40f82fd10591fbe1a187ee950b21942d2885c9507086433d4a8189aa137c2374a7f844e27ea53ec4f309da1dd222ec45d08c21c5a53dc08906fa0b7a53cc307002607a253bc8650b02217253ac86d0c8a20a2539c9070062108c30e4a7184fe0a0c0c84a6f948219da536c03f09b619fc3f4822894d7137c26d83f494d3137c223486f90de299e439868b10d92996439887714c71b3c3344a61828603d2437c87310de21b252fc5e90d161812437c5eb0c092006400886f0d1621a252ec4e30dce296e01d85b893c71c0c38486769333107423448e1882611a2400c6850d2a219a3ffc0850a7d1ff600487fc8f8306343e047fd81021fe617082df04ae07023f7c2b505ea26623f4c677049e19fa3e6c15d06020ef23e0c24b037d1ece0d088bc8f630e7c47040298f9a00a2003c7cd000d1e1e3e6878680731fa401c475b8fd21d6a3aec7f90eb9) (ReplayFast.packedGroup 6 0x2f6c14c4c0186ae056c1db4bff844a0cfa5fec7a503512fee13d867897f3161c49c4bf784560cf256cc35715b12fd634f8adb09521caa5f9c04701b92fc61af8aee8f8f1d743e34bef8b321caa5f6c3e308f50d8e3ae87c706c52fae078857497d30dbc19b4be786d20cda573c39915cd129625184a513052f965f183b70207041c081897897c70434084897897c306745814bdf8e861ce25eec34f0e592f6e27a85cc97b3074c1d282f097af06941aa82ce97ab089433c45fd8bfa1caa5e9c5290e49180630085348bfb1c942fe853097a30b4c3018536979f19140d18606979b17b42f7875097970a540f24bc98b32225a5e3c071178b102420088969787136c2bc4bc18d420d6c39949bb834a26ea5dfc6b50d6600c25dec08705bd2eee21f8441110d2ee61c2838700612ede25c8736976b1cdc1bb8379097200c25d9c0eb0af12ec61f78446975f0a641de4bad849e0cf25d5c339067e09341c94ba98672093419f4ba7826e177a133c2670306083a51cc339067a09f451c4ba58376185a5d1c2950c961bea5d0c35d02ae0ef25cfc72d0e560d741ad84a516812e7639082ce973704f40b84b99893a102a5cbc1bb172b1ad435982dd05c22e4e08d8030912b067444a4b9186be1a843964b8f8bde0adc3924b8d8632244a5c5c133110910c628f84310a992e260308b8785720b4245bca7b116d22762f8889c95bb0bf456e4b8587ee14ea5c1c50b0bcd2e060b78313019d2dfe28b856896fb015c0454b7b85561c625bcc73f0e712dde0be823504212dd631f8822830306040d44b7389e21bda5b2c28d07692d6e12d838896b31f6c27b4b578d061bda5aac05f16a7154c29f48dd8d8a23725a8c1170bcd2d3e201844e90cf17c44334b4189ee00a43f04b358d061812593c343156d24862a8892091ab154446a4b1788722c36310871f0a912bf62cb8afb86a61cba55cc9ed15721d9a578c35115df1a743964aeb87ee260a0f3c26504da079a560c2430e592aae349872c95530c040ae83ba80cb01944174a8f8bea071c311492d87e212c4213479b8aea04865a1854280cb20a403289b110ca0bf45858581164e048221dc439089d025e0ae807480cb20a443282fd00ca215c04b8a8f10d9067e2e281270b99025e43c88651052019442b8ad305fa10ec04b819f0e8221041a189470f36215c0c986bb0a2a2bc23cdc5c115aa0edc1cb8b2a833f21e4032809710ca215c21d819f0e991e4e27984ab0ded0ff60c98aee833f21e441488770c962cd456982fd056a0ff40cf8ab510e5067e17e82b516760d0446b82cf05a2126c0c98069033e2c6430e872507d60fdc20f853115f6212a1fec3af10ee20a415a86810d6221cc3c9806f00d20ff428a87250bf217dc3a987570f361dac27985cd024e057a1fec52b07fa247e2fc87248f2721cc43b82d316ae1e4c299871f033e127453247938b7e1b3c37b409790ca20a421d809710ae0ad417e874110820d0c1688069166a2b4c4a3819515fa064c35d831f0e76279c3c9887307fa171c2e2815515e2251c0ca8343166a2b4c17e82b50a2e067c58684e906560e5c57a47938c3a185c3818651110610923c0c5170a611b1e2fb872487fb163c17dc52b0ed61c940f1c5f70ead025e3a683af10ee2194414885703c620642fd8b3515a60bf415a898701222a445ad858f0f361dac04b88730d622cec1a088d707920b3c48f81931096107c30e40978fa2261c28a82b50e4a17dc2fc875700d2025c29a8b550819078e2fd8b3515a60bf415a806f05f60b4c1a0834316ae21043a088770c962d6449f858f16761dac43987d10e761c9434085f7081a13d449686f702a61b4436983fc80cb20a417e887908761b1c3a0884106862b7443681e3155620642d1874110820d0c15a82fd05a2017c4a3819503262b4c35d852710ca0c7c5428561168215c42ba85430e76155423984b101a204541fb884b006209343c9887306561e041cb806516561d4c218851f0bee0fb23c9c7411082227c3818aa88f0303442d6831f06560e5c59587810f2601d4330804313b200f407a4aab90820d0c15a882905fa0b4402f831f0146168c5428b4116a2150a0f1c865105221e421d86c70e8221040f1834305fa0ad440c852710ca251c168819500be2c8429f85551096229c03a877f0ea225962188b6c914f056c08585c683c70bf41a18add10da0ad44c7815d15a6251c16889490b960edc3e6805f00c212941cb839903c62aac58c8b170a4627ac44246c790f220a44538965105221dc21d874d0d8e21dc43288290c960bf45a780a30b460ad42a1805f16860b441a08b3b10e615d442e85a70b522b02453c82908761d3443c88a712ca20a443b86c790320bf415a86c70682235c16884231567017c2a146c796761cec43986c50d8e00c4042853f0aaa246c42548a7905221e4453896590da0bf415a8964914f219441482fd10ee192c43c82b508762d3c55983410e6a229c1674ab3905221dc17e894915a621e457582b516762acc4394aeb90ca21e42938b3b0e7621cc3408aeb02a62d4c2e34aeb9052192c5758864969f0fdc2108b65109525960d182d300be25945a74ac19052192c5604aeb8d9e2baa2a0c5550a812dc62918b1d8be61c92555c5270b4212a4252854315c22aaa0c3c1871639265628a899496df12c42bc42fb85f6))) (q (ReplayFast.packedGroup 6 0x2de2584c157161136061fb89549aff1e943b54d7d8682234a6bdc11902e135e601884230a7535de12882b09aeb06d41704d378b6e34da5a7c4a5169d35ce04182de9ae30dd448582df010623da6b7c5870ad535b62ba857101d6122c0184aa5860a2a926b5c377147932061868c80907b204c182883c9737179c5cd85dc9ad306bc30d4d67835a0b726b2c6c11771088e11180409ac717c454a4d6183a2197a6afc70f0bc135761b6836b0061356e1bc8d5986ee00c26abc7390e6e0de446e4d5588ea1dd26a9c73f18f532ae1228caa980709046014d518dbe353e37080409a9b19dc33e827f0dbe01026a5c62f034a22f412282ce9a9317a43178604994f17ac6534d4785ee2e226a2c1bb174a186c25c8c8080cf1f6c3ee87df0ee61da40e580670ead350e44786788e0300c424385708dff1bfc3804a438292290a6a0c53f0a8615442134d3f8326181a69ec67d0cee09fc1144d3b84fa08a263ccc790e6d34e635d8736891f0034247822a9a6f122c01880e50ae9254e09f89529a6b045c0b84d33829234c24e9c64313a534c60a085749a5f03ac19e4d2d843e19e2689c6571a2534760a48d1c9a570d246054d298dae2eea693c1a7039a1dc43d04d2584ce1dec3b34bf38ad6159c0968bf29a47195c38e4b2d89a22cb22eac5d502da290438c405380a60372690c4df11f1347e3b3877b041d34762da80408c6310e431888fc945320d40d1881c92a7016c07a48598bd2254a427ca29109e161c42c4d1b8a32067444c4d198b5a2afa68bc38d0ae1345600d82049a27006c1014c918506010249bc2ff126d318e3168c6293771a3c4dd46e5822600c2371c6e3007e1b92644c48119212a7e2f58c8894f30bd454f47b38c661eca536c4e314d9193e3278a78966318cc5984bd986222f625ccc3e31731061e11c8186889709ec2254c61831a3182269c46d09a611c261ec05b187934463a687389a1f10842a14d0d8682017c16f494f82aa253a030c06105a5342e4ec85709a13004c18081e89a0f1f0419b4d058012022a681c439089e16fc49d4d01810e33fe18d82e099fb1cb41a08cfb861a0b723e3c18d03810d9e3e3836699f3101c0c9853700be0b9267bc2270cf133d62aa853e85330edc1de8263053133ce31788bc945b28b42984cf186b61cb2677c5ef02f6181a4a8c951039925fe31f897e99db03d42ba4ceb86fe1cea674c3191779339e005808a99cb12b425385cc99c717a4311468b8d1617ac4ac8ce18c0e0d040c982dc99bf1a643b34cdd8d561cea66dc2050406062c0e14cd98d561cda66bc107076d26ae2a989aa99ab2acc1684cd3801203d2668c12f0a95326e3a28c9b1419333e1ae8ccd8b361cba665c35b0e5a08fc1de4cc98b32100c2984c3b851a30ea663c69d05261be2662c6150c3a07dc32f4cc38ace1cac23986810ced33062fe840c8fd71d7c3f585b295df0d6c5774cbf80de0b5a65ec69d0e5a08f437c44cd899e133265dc1b505c532663548c98924b0fdc4924cb986921cb265bc08d05c5267626184cf0ded1806300899c996b124c2b84cb38dce19e2658c4730ae132be3258984995b0dd44b1490d85fe24dc037890c995708fc1da4ca982a20eda653c68b0c0d32963c1807294770d8451d82d69947150c02c857499431f7427c4c9f8b0e1caa64ec0f30af1326e2d1893a96730adc59c4c9987ee185264bc307002602b264ac4f90b95324e043853e976311bc5d8847099231acc20c867709c20fd2647c39f191a044c4464c8d86160b7a645c2ad0e2932263418668990f089c33e4c8185c20b7408d8c80990b0b741b9c37106e600c2641c2e105ba185c30d811b0972320612d803098ff1cac397869b06a61d9a565c523159531f615d872498f71ce439b837911ed31e644783870e7131de2a1861305c531d628685510bb925be34f896e98e71cbc2e083b698e314343a285e698df00a43f986a297872f0c2ba4c6d82b6164c2e34c3b85261dd25b6c3e116d92c16037815d188a30ec0588b050ec60062635c7250e5628dc1f285950b22288a24bc4b3092d31a62aa808a818f1554063449589621252633c2530565319608a80f498c71a5445e4c61849608a262fc74111e1317608b83d898b7070416e4b8b89862e2a62cc1931179315e1ac8732912b1024200889498ab2334629c43f08fe0fb2627c5e90342312457c8c4e98a31534265854a989322f43d98c48989f2afc44281e5047e1da257cc1c915f2188a626c0950a96049c0554c4b8e862a4a0d0c1a11893065c44b4c478a2a14d40d18c4508020b4c16b872105722f8c3038757048a1daa622c19d056e0b4a621c31105e131062ea8468987f0a3c3e64c3d827e0282380c7010bc530ee1aa81a505ad30e604a8c38826b03641cc8134987316c44c34c378c6610e42038b48986b0d74619c58d0e5d2fee0eb828317f530c61eb83d30e221d1a2f6c3fb0bda1822617c4e708d530b63b08014985716444c14c298b221cba613c5150a9930962f985f50ead308e2b88c2189c619da60fc2b90e4930760b485de98370c341704c198f56073260ac26b1829305e0c2817b059d305613083b49827146c3924c1182ba263c607c5cd098613e2606c37505c5302e2c3872e9813145c2c38532980f0a54602c4f50df52a7e1aa8a9e980708ec1da4bdb80460d5c16883bd0216) (q (ReplayFast.packedGroup 6 0x34c602e800e94db22e416f422f90e208ba19ac8710e5508be3958b34845b08b41178a6d066a37fc698841b1a66384470d4b5196a214fa698c22f066a37fc536822d1a6205247048df7082a003a6fbcd31029208bc6ff8e150cee138c0204b6f86e60b8a19ace191a6629b46988b6f1c1208bc1168df7125a0cd270dc8a5001d3866536822f071a0cd633e83350af104a6094877494db08bc6ff822d1a6229b470bc149008134c61178dff1a62294e5298040877f38541df84249bef104c0074dab8ae215d44968dcd1bed2dbe6ff822e878b20dc4df882e877f00bc69e422f845e0efc39d833106ee0de45b78030877f08b41df822f078a106c685cdab156b03cc00743c5845a08bc1e28ab50752342a708c00f1c13010426d8c9c9a170fdc02088b78b6a375a268cc9d001d0f164528e0d0ae108be6858e09077e0f141178421078721cc425891b10ed08be1df8653078a108c6858ab50c220e9411783c3106e01042da806487870c2c45b82dc845f08b468583a5045e0efc1e284230c2215c46d589d909ba134470680e900622dec15583c304b9364e42588291c22206268ec8371b2621e21e2cd0b07ee0e9468e83c50ae1347668e8dd6878b0fdc4ec84d11c2a11841e24e1589620fc42124d9390e621dc6c9882e9a172ad41df8611075a00fc4ec8d0b1c2a1cdc2bc8dcd0b720b9c2e882e10a7e1d0270acab5075a00fc4ec822d04ee09f41df86111c2a106c211800f1c320b9c2bc82e101d2385a70cc08100fe385e1c5825d0061385655a83ad007e27641df861105ce15e46e682e10e81384e4c9884a9c2310e45a44d0b956a342c1d64de590e61a1443b4ab5807a27646f24997856a265a3a0c857106e21cc41782b515690efe1df87411b55383e3a587190cb138361f8800e877f0efc6998de70e7636ac39b8dcd078614fc230892d0ae2174470683ac945328a44154e0d807e16e22e7c5cf0ba21c62685c03f1a15382e02d80a09c070c6c16f450f88be12d42874df990da21cc2f589a0877f0efc1c685790e830cc439d8de6877f0e346f2842d07ee37e46f383ad008215c42718e050e82380c1df873c9c131cdc1e1873a9c071d0438c4df980760e346f3857104ee0a1401f842d07ee381438c873f0b71373602c82ec90032004396442d88be12d42164457805a00bc1c7428188ae0fbc214422d845a34cc0208dcd050237fc6fc42818c220a026fec1b104b937e66e6822d1a66010414083f71bf937361168d33008209f447c8dcd0c2206426e6cdff007637340048df908c214fc1768daa9bf308b44ec800d1bf2109a438c80110e221aa6fec1930c5637f26e6c22d001a373470186110502010407881490ae627642458227084a19e432886e685030a04703c2210321380e6e6822d07ee0e3464385710292010447c8e0290e321c434188749c0b21b4439895510ed380e110862b032238060c98dfd90da37244394dcd845a37f43088dcd13b237fc02081491bfe34c40204dff850a09f433c4dcd9b9a38040a48dfe9c0315cc0728dff808223e413e81909bfb0034215838d1bf300b46e64de98e8a1c626e6cdcd1bcb05240a085729b9b00246f4422d9bca37341168461007a00245e1853f05db044c07a422d807a379401f80091bf2184417684db09c619dc11642ed94a600f401f8009045b2f0c07a802b045a0bb26fdc065106d37e601e8de5001a0024213802d01ea2f0a4b8c971109537de230853e92230ad44884dcd9bca00fc01e800d07ee373424184d109b6109423083ad1bea0f166eb85dd078a177a6f6c2dd05c60c3c69a4deb8196033408b808e9b9b37946f6803d007e0eb430883f71b9a15c42da84e30cee37ac20f8dd71beb235c39d4df3917237c618582dc9bdf14544184deb801a10946b08191005e08b26e6c03d1bca37b400680090ca237ac21248519b9a21426f6cde5007a0e34004800d085637ae0168de981ea15e26f2cbc3066a379430882ec9bcb2f0c198873b1bca136c6438de78c560fdc6f14de597860cc4315857109220fdc39d8de390de21e26e9c87910ae374c4324d8790f22104417881b1b0d26864d0882e9bb7376c43c4de18c1221b24d0c829134221b26efc2af1bbb1d2c38c4ddb905221b45338bcf105d376616e82e3061e023259ac87510e22cd443548678bd2219a6ebc8791bab219461588569ba7164429842ed85da06426e8c87112fe21aa6e7c73b0e6e0dbc3a64dcd8b22217a6e5c2dd05c60c6c0464dc98bd618226e3cd5b0e75371643a887112aa21aa6e1c3790061370663a85510a1a1d1429f8d350bbd34be1b98d2e872300b401783909b7f07146dec62f19c536ee18b82e49b73054c2e38131015d36de0e48db58db6188a5c1c745170536ce34a86069b630a846d7c3a507b536b6203895d1a3722fc57985371a3614c26d5cbc313b215e26d4c7390e6e1ac446e81150236369e5e1857913b2150a6d2c7190e2609cc1248653055d368e208846b095e0fd26b9c031117235ca2f2c50d0bc936863298d44924b1bdc492844e9b3f1d8c00a4d9d8f960e72550c0d51541366e1818ab69b33050c19f8a43049a08aa6cbc79101b9365618982f09b270d3c5154d91803e07ea6c7c15d06b2222c14c4d8d8a8602d429d4d8b8ba214ea6c4c09d05e1361e1ac83b69b0b05744324d8391ae1cf26b2c7371aca) (ReplayFast.packedGroup 6 0x210421c83490606088c39686910d261cbc2288b2503ba157608383bc878f0fdc6eb81b10432194421284b500b618441fb8741078e017c287c85701de14d21e3c96b0aba0f1a10cc05b0786016c0d88611083e08646f98d1c844721cc2f88970827f051c09f4219906e21e44208de5197104fe09f857281df145442b405b8362088c0b1805b0c2203bc10c8d4f0cf2317c28785b90ae908660b18d4f0431143e5d38e3714e508660b18c5f0cf201040078e4904e6086429f85cf14e603a42ba40ef8362088c0b1842300b6194c30883910a1e03bc1e8cdf31bf503be1c886510c561d2c0778da50cf103be5a386cd0cea03bc2ba85a314b903be077800f032207141dfcd4310950e462db8575103a04dc38187050bc5088e0d8805b0ca238541df86770cfa1b7c5a3822282c71244611405b872206c4308822d07a2197c2bb805b0622108c416874718620f5415082a7006229140b18bc3008120b632f8e431ca636440078d610446064202dc83107a20e440d88611045a197c2bb8cfb084620b429c805b137e16e4529c491184126fe01e803b027a051c0a186e700ba0474574405b8aea15c42488e3f0abe0c5402081d305e2016c0078a7118bd20b629f805f10f220b4419c82f05f22102416c837105e20b44df48318e920f441c881b10c2208b432f85770846390c7298511106214e42a988330ba60104723856f023a00c410c829d04b920ce3a485750bc6044459a48318a7e179c69a80bb00f602cc1788d61001d0f461c881b10c220fdc230845f0842195420f8c911be6215c43c83d100ca20cc2c8883087a3195420f86111be6108442b845f08c208b41fb8c1d07a2168c2da8515130614d42318599164215242a5809114a60bcc178804103aa2fea529c837105e0d3c5b443d188be118460e841f0c22388c2ef816d07a200c412e821914a532466eb87490bce17742db8ded10ae21e44c18599103614542d189870a9214d42318045106e20b45b4c837105e20a421f8b1894bb2c5c42545779c2a10941df86770cfa391c01680090aee00f43734391996606c4308822d16d2395432f83111c9a0e4472b8c91092219dc52e85709caf00f401d8e3f0dce15d433c8147049a112c1784e558682108432a841f1172215c0328879185220ca5b4ccb3036218445b4865f1c9a0e447218e53192332446c8c3110082074c5ec82a101363642729ce430b6e38fc2ba4e4d9172306c2588e3096d332cc0d8842110ae0fdc72185150a6a017c5b44e43892216d42b84b698a2a118422f8c1d0caa1844648800900822fec7238e4301d215d402e85a316d1390e1168e190ade254c71183c905e138662ba805d0b4602442a54c919922088c0074c918cf2324470c4c1d8b6e3072659c38b08ae06c43088e4d1ca6109432f8c1b1c62046c0408491071e09347218cb29ca70fdc2108dd69c9b0e2c22b87490362184472684250cbe306c29c8e310236021c2488511173539361c58611045a118422f8e230bce16dc2da8119071e2e6c126896b061e19e40598c9105e139161948e2f8256037a11fc6fb047e1bda6d5c32f065609a41084d438872189a522c1151489317608d8c5c974f03a40074b299afe069a231c535021614c20d8ce450362118c01e8b4713b2122c496873b11ae118422f87370e9a16dc5d3857488c739140d88e4d1c5e2ca439d87371b560d042e885b50a7e017c718811b091624b40188bb908c6094c12b824d0cb6350c64881fb05e60f12594ce4d08560e34016802f0af22ca407a4e2f9c9a39140d886591c5e1074728c7371bea1d32727c057001d39360d88e4b87ee38122bbc0f50446138c2bb4e499c8e122c62f8679043238d2723c67704fe19f2722c1b107ee18ac4d9c86d0bd226ca721c219001e073c0c84e418d2a3522063c0c701960c740ba4e3f80761b9c40e487180761b9a117c871045d38f60db82dc966b1d242f1813702e108be1178b350c0a214271dc4dd13b10f1e17082e308ae0f241e385e69c7305a46384e339bfa003a715c83710f220bc70fc34f065d317e111867894c3051c02e41b198be06c470f8657005a00bc2588a611c4d207607280ef15d106c662f865d08c238bc20e853f1c6238e440e86cd0cea1c0c71585b71bf602040078089036200c2715c41d0aea388c3728059001e37ec0d8c1b1032236fc436481d87ee38ac2db8e3300ca207271ccc5f0cba1184717853f1c62124420e8d4f0cf2088c71a8e378432010271ac03100ff01fc0074e3381120204574cae9006138c62b88e2d0af138be215838d005a00bc2b88a618af22984594c0091a79207641a881d14522ca2715c5750dca0164574cae9001d38963a88ab898bf379c4648de71c4a38ac32b862b18bd38b60a18dcc98bf21b44148865106e219c2d183f700ca317c39d884117720e1c24d84b1083a15e442b8de114c231b402181a10a3e10fc2a44e2b9bce3894116892d084e15e4016873b126229844a989e700b238a632e830d183607be0f782f09c47118422f85dc9b83324c2b88e231b81389e49685709c4b345c2b88dab1c4700f44ec44e58b6a13925fbc3a917ed38864c18856936721b443b89b310f1387e3298657084d387633c867d09221b9a70dc6cf130937be28a8854906301944188def0a6138660c8800e9bef05146fb482d869e0d244164df78282)))) (q (q (ReplayFast.packedGroup 6 0x281630e839f037a341a45bc84b10ca301443b48318d3e1caa400c1b71b9519c63b780290f6e1fc43ec82670d4e11ec33847418be21892116c33704e60f52028c05107e208b42b8429d9abe177a116c05107e2002c116829d0af22d1c632873a8dc703bc49d429d80a208b41f8813f053a379a2e1c2a500811096156831107a50a7620d861100160fc42bc8b4718ca38c414e429f90ae2194420859111c50a761718740845b08b402883f1053e15e4075829d0822109432c44e58e76105c6ac442580a20fc41168b4707ee18ac14f8411082e10946a985b8884b16d4212429f80a20fc42bc80eb09ca08b214ec41909c908b602883f1027e0fdc3158de300a20fc409f829f0dc615e40758b47045a0fdc20a841b0832197c45b803100820a7410b857383a60a1a214c273066d0926124833685d313542718718853f01441f88579168e04fc14f805107e204fc6f3429f81d60f7c1fb862b0c22105420d8653083200c445b82310082085c14f825d06e620bc11188790a1e215c41481c7130601c40348bc8827f2d1c0b18a4480b7046c5d5405180a2016c116813f05d2014402d822d142e04fc02d822d08510886110856f03e20cfc10f82250062046c0078a611c1110a621484d0885b1b9c214c56f06710ba611084b10ade07c4110856f067e0ba410f8147001e00c408d805c85d308842b7833f044a3842110c579066619f209fc05100b635b410f857501e215c4248822d066e229412b800f14fe29c40204051844215cc0bc82e910ce04fc3158429085a170c0ec86570e7624c41a08841106601420e7c1cf050d014642585a312e227bc4b2893b182a01444a845c385d204fc31583f71bf110b61748de68853088402d857305d2219c09f822d1c4e20c432b821b066e0ddc6ed422185d2196402d8573045a18ac2168ad70af22d1c07582210e7618ac116805b05d215cc32c842d15ae2d1c2bc80eb04421b8c32d83331b9e16d402081cf085226b2110c3f71b8a20041a08337043608840188041083a16d4117442d87ee20c410d833706820ddc4008dc485d3016c09f83f70c5618442b980090b86194c3288021085a354c39d837706f229cc70a8579066606442ac82e905de37ac6c9442d8c2215cc2e1865100b608b4315842d15ae15e45a38a0504360cdc129836b135a135427185b51bb9281607583f714e622dc5268a1d066628140c8442d906210b4502c1c50445170e02d85730c2208b42e18dcf0e760ddc41885b50b6e26b22e1c5c3137f19541e148318ae215d4258877d81d600c22e1c62b0cbe107c3be8ad70b8615e23bec62b0aea170e075803104360cdc1b58a5a8ae7342c02d44e580620ddc39d442d84360642214c1f5050d078e0f1877684eb1d1450641f9843600c20f8c227067d04fe02d827503e2118429c81f9125a327409f842888570da467444298cba10a40d6800e8853197467f855e827f08b413a805b03e2118429c81f9105a24b464e813f1c5107e6308842316dd07c613a853f0102003c02d8275045a242c649853f011202042728429085612c42b885791422107400f865d168e12d421681ad137e138c09f81f10efa0b740fc8e0e83e319741b482d91c1e07c41784429885a18442118a7306e610a2216c42d0b85139613a805b045a14fc2728081192620c42b9892d0cba007c7138b470b6a003c4dfc1ad008208840e782a3066e0b640fd45738a7e020404485729063139404080890b8719642b9c41d085513960408089085b108c215c373006210a619b821b001d0a0617180c105b909d6502805b085a10a411685c30c560a04272865707ee3274215800f190e00bc0168e011062242c64385730e9609d401f8ddf09c6345a13ac041149a29c413a87188ae700f401d86e91bbd13961408a0500b6242c11685c3193a0fdc315800f190e08be433822e8503281402d822d0b860fdc315857305023534700805b045a170c2b98c9d0ae216d44df428180b608b42e18573140a0a042168c9d0cb6003c64381ad0dc6139452e457381e216dc2b94a5d949a073c0204a5b90f221dc414884110e6379470d4a4d9c0e0102522ce470081281602d890b07ee28146eb46f1993a1bc2502c05b045a170c64e86110ae216d42db89bf801e26b6020822103aa0642418c369171a32da378cc87001d1b9e33b8e470dcd170e258838d06e6184419b833916de03cc372821b1c1904fe09f80a08aef00fc52d43c79c26215a10cc03d1b9906c672381631359016e0d8805b0e6e1cec1e3821908462ee446b874d0ca637ea10cc21907ee18ac212c84b10ca0f4642b80ef1a06260a1e3c1b100b61cdc39d821906820fdc315873f0e86197c1e8842317720f1a1e8c6111c2a10944f38e3118350f1e41b8877109620bc419884108720ad4168805f0a7e11442278553103202a405283bd0de2281210cc34107ee118422f84210caa107c3288bb911ae1d3440d8857106e21dc41480ef105e2104556853513aa0a541cc839700d206541de8bbb029a29342a4405b83620864329865100b618441fb862b078e108c2bb83d1106e21e4414884b10ca088c420843906920c0c397844f08a2170c0ee83bc8aef158431583f70c22194432984230aee20dc43c8829105e0d3c15a82fd05a22d546c945778b7a149c6f98576905b154c6494577906e21cc43c88291096) (q (ReplayFast.packedGroup 6 0x215a074c057093e194c35d88cb015a37ec07483be837f06fc59d43bf8ca620a431586511096232c4328dfb0d76127c43985f10e6e1cec3878bb90976121c30e8971036a0b6c4d3800f0a861b64021885707a20f1c1fc8d188537122c6fa41bf84ae1ac40da8bb9091634f20c7c30b06fe0b74307873a81d318740de81b51a7a2cec2458bb880af127c02b80e90caa063c18686630785063e074865510f206fc41b805710ee127c315882f1a3a0ad45788bdd13621a0434d8cc5031e1b3436b86d50cf2081c7158267025604043ba418f909610e41df8b0d141e07142d1809105e20e54576891081d321e40df883700ae21dc32f88290de221fc07486cd0dae1b540c782f306160c3c420881906920a543968ba1076a2bbc34d83990ee9063e24f829b0c3a063c33c8677037a06d46308d3b091600ec21882f10062382c048832110ae26242ba40e9905220dc43b862b0ac203a4179830b061e210440c8349052a26145d083b50f9a1bec34d8a8f072e0e6457888e30ece1da45928773159a2e2c46240e9893e0a6c4a1861d037a06d469e800f091600c4190807d01d203bc70c487f905221e441b8877105e019415a82fd069e0b4446a885700e201a439689b10d3614ac58e8b188de320a443c88770c5621cc6f28d1d0d9e2614420830b14560d0416f85f10de219a23afc59b0b321d9a378c4731c611afe0498bba8ce3155443f466383762e5c30e4431928618740c781b505e20cb604d800e8537183c5ca41d58be618820c7cbfb031e075470e405d8dca150a02bc1bf093e194402b86a910960a6c30e81bd036a34f424584930062003c19080e900fa017442b429b90f220dc32986a9093e20bc15a834f0c3a20a441782fd1429017621c829b00b90c86044854282531d7c3f08128815f04c4057429b8122309a0c7c18f17f5099e1a782b50651088e1838013012a153c057c127015d04a62288453094613ea02bc267037e194432986eb0c5620dc43c88731052212c11181c9134e1b6402b829b0e5e1cb425686930cc60ca41968723020204a44dc429b88720d041a8834906a6210418582dd05be064c0de805f05360c8440c8bbd10ae03bc613813112750c8604a8c968537210444280390ed21efc24d829b1ae6193c40c40578392071441b839500ae1cbc39684ad0d260c84048812f05e22214179830f0ed22064085810712550c8621c854d086227bc2908133157d015e1ca81c506820d24190884113c20c2c077851f0a420bc416f8bbd157e015c08f80a0893f18340284267837e194c2b088371bf621e44398829105e0ad41a785bd05fa0b444f089b117ba2b4c2958a31095a2c920dfc0ad04ce1acc5df80eb085a127c34081be893f03ac1b985790ce60cf2133c267137e0c7c315849f10f1099e056860f0d521afc1338906885b357447f4267949603ac133833914862fdc5e189ac84cf1a041a0872d10f106fe43c88410367222441740ad80a202b40d9861d12161cdc0df894304ce2cec1bc803109161bc2133c257167506fe32987030f8219e20d9c1b3137e02b4028861d10e606cc43b86cf0be218ac32f8829113a1884220843f1b9e242c41782fd03261c9c18f85fb0ac2235439b873b10ae1d0c1a0837906ee210416b8031052a01c424d86f90d1219c20d9c0ad0ca6014430e890b0f8206fc0d9818b0e6e1cec38787030e220de401884bb0906099c143c3ab07520102133c33f050e03c402041bf8ca602b4028861d121606fc12b873a84430dcc19c40ad84ce02b45308a53044237fc70b422194a61b9c249848b044210b2530c051015a099c30e88a514c206cc6b64a6180a2003c4a1c49307ea19dc27086e684cf02b443c831f04ce20bc028862b0c3a06ec24fc82910e621dc36785f11bca250c5158a650cd62dac311810d093e3492133c87310ee1b3c2f88de50c56250c5158bf114ca19ac086849f0ede1edc133889c8bc3150c634853a88cb178c23285e0815b014431586530ca202b436f8a450082212c0788a5d0b4605242db81f108722c3449d86cd01de19e410f861d0efa06fa52ec6df148a2fac0204a5b863235ca526c515137129163708bd48dbf124436f8676943b2d0c19f40ad8ca2212c329882910e602b42d1862b0dc6088c21c89ef038a0244586896512761b642908abf024602540978819111a21046c38303076e0c3c1a08bbc911b0e7c6ca46e38b461b8a1c9c35f155502b6328865300a218ac1c980ad10f2088c0e2888d11d31df4417488d90520bf429d85430abe017c0608d8d05e20e7c30e8841032623a23bec53b0a86021c2af40ad8726194432986eb00a218ac2de853b0a86154c02f88731052212c40c85f108720c1c009845308a218846db80ad098a128c04a889109f50e4e328862b0efa0e4c50e8369073e0c2c647888d066e244c16f8c3101e606f40da808d016608ac13dc27b05e1287643c885710ca088c425882f01de16441cf81c50872153449f80911b2a2062506c2b70313071c0c44a0597ee0ce23bec6510ca601441c982750a163574502877d0ae90a760b7829c90372dec01843938ca2194c028862b114a18742b8857501d60e4c0de81b50062121c007439383261f041c98337072a206c42b88731052212c43c882f01de21046c385f1119a28ec57c893b111210e45a781270d261dd21c9c2570725) (ReplayFast.packedGroup 6 0x71435f88fa8717294c1768bb900ae21b40e786c100a21cdc38784bb08e6126c5bd8873078e21941608837068221043158857048e212c20383d0848f2194315885710da17a432b88290606091c6db838b0b262b543b3876b0f060cc46f08197159a14d439282bd034201cc1f6815d087a0edc199c39911090cc620085290e4a0af415d8750839f294c17680570cea0bb4529837906ee1c04452800f1ab61b04028837500ae15d42f0857113e20ccc19880f10cba120c3818711039e010233acd5b0d820de41bb8701114a003c55583751066210433a8d5310c90e2e31586eb0892195c41483031b6e0e2c44d815b068e173452e83b691371d9c3b487730fba055444d44ef90ca18ac42b8837108220bc4198dfb06860ad457987ef128e2b8c32b8937112a06744258b6909de260252ec3991431294e17688af8e721c2439d4675905e18ac4368873137617a442b895d047e164c3b3876b0b92195c425840712fa0674566853500d215c43a8847315f51726417886d105237e40d184010a5e2ce4169847f85721d5a11fc8730c5621b44ae882f137617a4375823e8723242c3848c7a847f2bcc6d6884b0cae20a46fc81a31b6e10041c5823f0ed2313c3ee85ad0b910e2e36c86210996294a176c05710da21e41c8834112b221cc457845708fe0e2c3968681196a15c402882ed0a8603a4366867505b6003c6df8190915f21e41a0895910e622bc12d8d6c915f21e41a0895914ba21ca1c8c8791082015c43688af106e0d2465c89590d02299c34f86a108fe149c2ba80d10722219457e87670ed61da43bd87830f761c1c417883315ba0ad41688d8f163e36aa383c571091615d465a805105da1c1c33a854301d238cc372439180a20e4402e447f80ae21b443c8841106e32e4350869f0692256442b8ccf0ece1f5442b85e90c5615840778975119a0af415d847f0ea2100421f83ec915f050402b8bb310f2299c396810d10820d6c444882f10e60c7c43685e90c562f242b88be108e62194457866f0c0e165436d817d1a3d2f86293805710da17a431585610b7a0efc592896f10952f265d98879063e21b42f4862b0ac2215c2cc87670ef61f545f0887310da17a44148db717912f8642b887914ce21b45eac657127a212a5e4c8790b3221cc533886d0bd2378c200852913c2181c0bf820f0cd619bc36c847a8283229465a800f044e285c19e814101d6290410e4bb390f22eae533872a972f09f419c4b95854a1b842ea44e799b21cdc47b89d7022a369a14ec553053910ee273843a950729043708a82971735741d083d895a32b443924abf801202324b0c2b5033a29bc4b0872489df13bc3b18abe96f71aac02889a718f21c3c3e34b6b82ba01ca5b4c72517c218225aac5210e492cd6350860704821cb2593c493176606aa58ec39f10612bee21983ec95db0b2429a48038a16200a574c40714bd29be2038d1a930314dc298807112bd0dc6357837091b70d44396481d836e33ea154c11304bb24b42a1405d8aea15c4245805c843b1b7c02086e118bd07ce3a288da8357124c1fa898114dd03d62ba8cb5055200ac01780f5001e20740a081370356087412e870307160f6c0f98190872300bc2ba8cb5072237346a0425d8356087412e4abf802a1152559c31d02de0f72556c74502d2236a555c48b190d29c6697803086e30dc4154821f036e0972530cbb90e71294e63685c50ed213043ee85c892ef00a43b487e1110a13e44bb4a4b96da102a2e4c88509f205542e44a3f843a37f2510cab305ad20c66ae8830942b1ab42458a0f8a12107425d42ed8aea32d40748543103a0bb2506c4c10c4126fe355848b0a1212ea4d6c8311ad6370a4d3cbb90e7526266ae8a209287166c57d483186720cdc0758830925f057467285cd09463522495c4ad130523160cb86030a6e14c4084895e90071ab40288802916f1a84678489b89f2173243fc4ad0c0920c610f803090071ab43e347f186ba335c39747ed8e7e33623e3c48b09751bc61b08ccc8d4b165441846878aa214ea331c62b07ee267c028460f84961f1a2f2ccab0f6510de2cd8be30e5d10c6204869f0c090fa60ad85cc878f1cfc6b243bf8aa2370429d434d8e8a05bc2f2429b85fa1a943f687f10ede01c459c889b05a508fe038835705ad05c609b811102e1084e3e9840a837f164451b8af30ede1dac3db8757042628320c7c39f066d034e65888ae815b320422b8cfa80cf0c0c182880280af015c24f8067125e1d0c06986b1015a18740df8dfb037206bc14d8d3c81a7015c033818f00ae019c498887710e61b3c497874310ca0ebc315882f077e20dc6fd82b503b2195442584f50d0e22dc11f89a9113a10dc13082970f721eec3b98769069a034c0a7832b0266172a1dfc05700ce02b446e80eb0f61019e02b849f1082019c35880ad0c3a20dc0c981bf128e20ba074c0810a85019e033865501d20f0a033c0e910ee21cc36788410c5620a414a8067147e03a443b86cf108220a414a83bf106e197c22485f100ae18ac39d83411772126c39b874d0b7a2e8c6db89a91b36130427b839911210efe07488770c5628fc0564067908203a443b8829052a0c0c32f844910e617c436780570c5620bc5d186f91352227425384c10d021a24056873b106e37ec1a08a95056a2c9c2de88d507d20b441cc84f700ce))) (q (q (ReplayFast.packedGroup 6 0x21cc1a08bb912ba091c360850908e612ea0d5c84100ae0174069865d01d2219441483030c56168c42b8c6d10da17a433187270dd606ac41789a103462f3c255840103e619840e7829b072a17920f9c86d105217a44178bcf0c562684255830310e608fc4dd85c90ed5073e4df89ac83570e4406940e9905221b40748931108103d64eb873681d30f1c417873f0fde31ec41b40d380ba168c02b886d0bd218ac2b0887901a6195c42580e910ca198c07a81ab10ae073c41b89ed0efa20bc15a8b910e4a2ae43c8897113de2594290804d0ea2060c70f41cf90da17a442585a312e227bc0e28091037f0c441cf82f083571644203897d0e5e14dc0c9834100be0b346dd882e81eb18ac02b886d00ba168c0698657109603a443288790bd2210433180f5105e20cc1ac8b9112e224ec4b28c170a42389207ac62b10da168c32b884b10f217a44b788410efa219443c88570b2231b42038939131e2f043b58dd30a6e1e0c28d807281d3034c02e80e90b6a16dc0208657109610e42d1854f01222f62074c0d300ba16d42db80410546195c425843910f2168c02b886d0bd218ac4208b0d0cc624ec366872301de03a4417883306b23352074c82d0a76007c2e78681061a0fb2069c87900ba015c43685e90c561974414844901a620dc07480f500ca06fc293866316620a742a185290112285452081ab117200c400782ab147d06fe432883710ae16441c5872e81eb21b42f4862b0b6a16dc2868041045a03d4331868681eb158442b80ef0bd21c9459884311a920af41df84010e620d4c62440e981a620dc43c80570cba1124414805d0b4621b42f486eb0c5621041a48add0e5e1cb441786a10cc603a443281cf01ea19c440c40e98d0e20dc2b0885701de0efa069c0570cba1124414887900ba168c43685e90c56034c0f98865037e149c074882f03460bf45e7869f0d4218245b68a3b144503a643283af063e168c43685e90c560b041b48a430cc62cc407485b909b6138c10e8a6713da1cb4395859506c5087659388b3001d06fe18f805d00ae21b42f4862b10ae164433189d110e6087441782fd037d08761b48a4305da03ac0798a410356087400742ed86d223fa0f9c0d300ae197443c805d0b6a16dc3a2850d008208b4414886d03e6097c417422d854a1a0453386e11bd107ce2da85b700820e841b4830b0459034e02b865d089220a443c805d0b4621b42f486eb0c56210418186631662034c43281cf01ea20643388555105e0d640d182d700be14f207ac98f02ba16542cb80f50b95073e2d185e910ae10c42c88c6d0b8a03d63b487dd09f2131450640d3908221e434385b50b6e010441485a310da17a4315885701de261c2a4843f01ea200c0e7837301a5073e436843110520c0c41789a1127214bc62340f590da17a42188a67199e1c940278c4881a7200c112833d14e215bc0758a8280bb073c498805710da17a443c80d3106e0bb40f9866309de20bc5ee868114ce017465180f489df015c43685e90c5607cc33182ed01a621e40e783170a860224345887309de0dec02e41f383e60bb429380d3106e21e40e7805710da17a4315865d1052019422486631662150c0448529142a22e4277452990ca21e457e8a6710e6378c396872b0b2a1dac3e88b99081619bc1f283230e4913be520870688771554649429d86161ff20f9c2ed01a620dc43c81cf00ae21b43a28c750cba212c0f9882f08760a7440c443b856a0d3c2f4862b05fe1c944b78d4b171225244608767033a25b20f9c74518ea07cc45c837d0a16178c0b48ced1c4e03a21f6c5e90c0e284c4b841f3955a07cc0b6886d0bd2198c0748cec85db034c41b8879039e015c43685e910ae0fb4432859113621cbc176882e87db215c069883710f2073c02b886d0c5615841f686571096101c21d827487db1d1442b886d0bd218ac32e882908ca05bc40c80ef0e4a10c459882bb077e38844bc840100da05043b343bf8bd21c9415d82bd0862166c3b387d506621d4452f8c5485db0d041c58657062e0bb21c5c86510ae18ac57e886d0bd210c41a887670e5620a44628de10802050415d85150bf9050656689690ea1034e43c81cf00ae21b42f4862b071620bc0a08a6710e6376c1df86570ae211cc1f680d2887b0bfc40c40d3909621b443c88731376299c18f85e910ca378c2028607033a034c51b866f0db6347a1f6c84b10da26ec2f485610b7a1cb41b0896f164a27420a0c8a5028232d46ae800f0d5a2aaa1dfc87910da299c5ea8dda837f21b431589d10bd210c44178b9114de212c32b88291342068c2008af9037d0e2e18f8879039e0ebc02b886d0bd218ac160836907160504533887307da0efc432872d0c0e09046f189d10952165c1b143ed90da17a4315865d062e0f4669f82dc8717073c1b482c1063e21e41d7805710da17a431588570282299c43984310c0e27444ac82410b360d8a176c84b19f225f20e7c05710da17a41768a53039e20dc1a0838b105e20cc15a8add05a220a402f86631a96150c41b8841105e18ac4a386571096215c1e887ed10ca13bc2c7896087a320dc15a88730e4a14ac6d6438b80ae21b41768a53039e0d04420862b078e2ee41c2838710ca1b043808051071615d42a180e912a6017c0438dcd05b2003c40c811f1a6605e4182815d01560ef41db826305e2) (ReplayFast.packedGroup 6 0x6f430b4675837633ea331c52112d905de0da8c8282773854089ce4718c219f2046c11d027605da02cc05902260232300c72311520b7a2f2c73912662ee22f0c9191095173e01e88708b93215c4a088188b3f21dc42589190adf1b3c4394549880e212a29ec19312b5125e0c5800e839f01c40e7447b91d61cea232c1bb18350f16254887e871f17c4531438b8d2a32e2116c89f049a0e3a10ec31714d906c615383d2827f120c2b840f38d1e1eca057c16d0bc5022e1a78adc80bb124c09f405780ba21dc02b886d0cb6076432c862b01e6219411683af036221cc1c58857043a02bc4f983c512aa0fdc2a18b4301162f0c2bc800b092d0f162aa83919c9614ea057c21d105e02bc315805700ba196c0ec80f310ca08b41d781b10716215c32c80510e76373c29d85430682155402f843d07890e2e43b88730d9e21b4341897f05da381437c889d080208ec14b817b0f721eec3a8878915aa2bcc0d341b1845a0ebc079886500ae21b42f4805d10ee02bc32c865b03b218ac10e882f03621a0444780fd0716215c1c88607034a0bb43318543168615d45e185b9023e29f437b86fd0daa27e21c8c08519e90e2e2f4853c85db1b5c67182610df106c60d8822c859b1a5c3b38c4505a62b343018534847f2a444c3419f8dae1bb40cf8884843b08b402b886d0bd202bc02e865b0c560dfc18b821c845b03cc432805710da17a402e8877015e1964224865b03b218ac420874d045a21cc34186cf059a20bc4198955112636f437b8193033a071427986f913520a2414683e1047e102c1c587ce847f11240ec8b051032006c11f42cd90ee21cc367886d0d060b044bf86f9113a0a34149817b1a4d08b6420886d0bd221dc63c882f1066198c39b8681111e0f444498d4901fa20dc1a183c500be073c2a18856839f01a444a41178d2e2602079c05710da17a402e8877015e1c9c32c865b0c5615842de80f3059a1d0c4788819105e0bfc331868710ae03bc0378941189a311408b88730d061b3c4d4889d039e1be4086826117122eea08bc5bd0e4e18ac2b084650d02223c07e81ce81e716f402b886d0bd2017443b80af0cb2112432d81d90c56210408b88730d061b3c11680f3105e224c4aa8dbd0dee067425182ec81e721cc43b886d01e6360434340f390da17a42b080f3106e215c436887710e61a0c2f480ef1c0a1024200897f0e4a29940bf82bd119a2a2423d40f393e621b443b88730d060dd4449819301e508b643986cf0d0621042de85e9089218ac028868710ae08b4417889312aa36f437b819d08120bb637c89a9051a0e42116c8730d9e0bb44d3411780ae21b42f4805d015e196431581170d02223c07e822d105e198c34388570a7b094c15c8c12845b02bc02b805d0cb2045c447868110da17a443b865b1126064c116445f906e0d0c1e2411790ee21040288117134e20bc419868710ae16f443687270c56158422f8837056a0d0c4a38ae31a960f140348253112a1a5c01487e50b3e260a294c7390e6e0dd45dc84b9096613be718854289cf141c23444658e86014408b8d8288bf014408b8dc687db1c8c56c42ed8a0e0bb425d42538bd2094a1e8c8a10e710efe2458e3084a722f444a8604836302bc02e82530362235a0e7c2ff00de073c38f87210c01073e4498605034a073a1c8c4c109ee1f6c1c5c7710399073e20488950052073c57941b1891606c2198c82b05fe2012176c473153d0b3618e874302de11942da85b71b62010214ec5550a750a6e0e881fa84a71cec057424784ae094c0fd423f862a07ea079cdcb001203cc51c422d870e33ea10ec73b0d020f4208bc5070f8d034e39d8e030106223a057c05700ba1964224865b0c5621b443b88790bd21a54057886501a6045c4178893034a26cc0cdc72d058a31aa08bc87710da21e434a85e9062e36cc0c9895681a7017443b805710da21e434a88410366017443b805710da21e42f4865b0c5636cc0c9869519f902be2de805d10ee015c43688790d2a17a431585611366318c116887900ae21b402e887718c618ac4d985bd0d2a17a42b082c1015e0ebc396872b04820434254821d164902be43c805710da017443b8c63032617a433185bd0d2a1964224865b03b218ac42087491972045c41b885701de10c446680d310320c1466780af130e152404a8093047e331c0cd8d28847f1d9c3b487730fba1b5c27b86f6815f16f422485610b4602bc4a6814d08c902be3b387690fce1d8c2d98019015d034e18d85570036034c2d189870a9202442178c410199034e2ab831b01a63212116c82f034a1cb43958361058a12a45e98b24843b1cb439582410b360d8c198876683e70b2430441e19c7a00c20eec029039f1f942cf41ab844e064208bc551105a14fc29d808908be2e6a074c11702320b7a069c5070bb90176069893101d2195c42580d300ba168c0d588af0682139c3848051039e20bc4198cd50e4624ea0e7c0d3035622bc273870900a21cfc07486570ef906ae074865710961b8c02e40e981a624c402b805d01a619740748865089220a42d1886d0bd218ac42083030cc606ac2938543115e14ec02f83410aaa20640ae8aa50f9a2d142e580b1015604bc13181e103ba18243118b6d098a2af420541ab80ae21b42f48829108218ac069865d01d2198c42b81ab106e37ec3f78b7b115e)) (q (ReplayFast.packedGroup 6 0xc74493846d0fde06dc018831d0036080c04d837f027e01e405e8497045e0f3c1e5409b827e15542ab80b3063a0bbc02f8465143e053404d865700ae1b3c208885510b615f44914411909e2a142e343cb8822010422183ca89ab18bc43643cf83d60f3a177c13f0aaa155c177446d81660c74041816b143d0f3e1d389cc85df215c43285150a6608762c88878827f02cc52a813f02ca11b209fc4d5043a0bbc1e782a7027e00c21e7c0b300360c74065805700f2087410187ef0316003c0db84431b4600c2177c3cf016629540a6801b063a032c03c808700be24a4289850317920bba281c31d00360ab428182030fde11bc0c58443001d144e32a865705df1c74367880105de21342a389c489ab02cc00d831d0196021c02f851309be135443a846890030bbc2e3884f10a9144e0598a5502ca006c49485b8879f0f3c059801b063a032c03c8087043a0bac0078a5502ca110c236cbd900810f3e00d831d0166032c03c8087043a0bac007837f12520f3c4008030879f104423684690cae13f4289873a843b0c7404180b582d62922059c31d013a10ec505805f010602cc10e83cf016a21d61fb850e879f14042838041074a0f3a05ac01b016a10ec0488469085e218210ec43b043a015c0488874941710ec10e80570cae195405a8091063a006c5248805029a05bc38ec6cf0e3a1b3c61389b5085e216c4278c2b1416173243ac857150a261a430cc2710ad1c764da884c85df145417785328d9f2184431885f109e26ba175c1ad06fe372a10ec09d013602d418e801b00f2020c059821d1c9e0bac236844300820a84555421d801a0872175ce4f082222e401882a705d50f3e45c81b100610f2e27e846a866b15f42d286ce816b0c7405a85550aae0cd4172834106fe215c4328c2910f10dee18e8926866b06ec0c980b5063a249c19a865701350cd643c8ab910ed0bbe427857d10b50bae10182eb07a508be01f803b0542080c47c83d2843b003c063c1ad03a2080204dc31d00360b7c170821d035a031c10182a10796031404e80410136003c2218da2818f031c00d831d05de0312063c31d05c207ac0d6819305be0df41bd8369043a249c6a2801b02de05941e782ef018e074c225804109fa08bc23584e1113e289c432885710ea164419a422f87ee0e3425c8d3d0e3a21ec117406185fe0ae403049d1994e06744dd85eb13a225641e282c506c21c943b58acb16491b3e4c189c50b8a0fdc3674c4f841e19ba334c4bf0cd1312618d898c8a93215c2a4886c925712ac4954c478f6e083a5f7c6910d261daa40fc81f060e201a5cfc28b0ee527a64ce89e90ded24ce34d8bee8ebf2e7c4e7434b95e21d7c49942098ea21d5c3b3879504120d2c06f832e98830c346a24c31849608aa617c1bb06360b725bac44116e91a2614986890df12ece37c86f7094a30ea4c2c6830da62612148c68905221be25bac5ab16cd21a620187748c8b2dd4322886896eb192c5ba4847976621a43218846976718fc5d948b5916a06e40184c2398761da41a283b4984312942e24b5b8e722d6c39b4be18e162f822b9c90713810a8e15185728c8b19144134c1d8d022162609c6551ad1295618e8a548f370a743cd4c05836a187202dc05b06712fee25484a30b892fde00e846a84e709cc6304bed8c62217a45dc08911752fae717832e97c309cc33c4bdf8c6a18e44234a47854e291a5edc62f0c7221125eac8b919d12f4e46e80310e76095c30b4b9785f22e5a5e4c31b1a892d6e4f98b5a97872ed439c4bb38c92211243acdd110e927360b289cc9753190c3228820972f0d64168467f925a19fa509ca13067d2e5643b882913ea21b2357c21f0d5e19e25bdc21b06792ade4208ab710512dae20f8d5a96d335741eb4b398be219aa593c72b10f12ba642b884b10da2ba44394b1f844a27ea0e1c25903852c1630d82590c292bee43b8ae58d2a21b256ec06f05a92ae6631886c955b0a8c555c1d304052a465cb833c855f1c743898279055d146628c8537150700a43e9840c94e31e840d44a6f8e7612ec6ad43d187a21cda536c4190c29298e248857894bb18dc70d4a538d7a27fa527c02b037a22d2511c50908d528561b98c8505be06f4041803080a31874028861694272ea411546a794f21a9a0eac43f03a926fe3a887cf0fc926ce2c989b182b2171a4d6c62d126d0fa61f4876893430a3437c4997862e35124c6c6551a8926066368b6b0b8d25c6392898d0c011b863a282a50d521b8438a4513896e144a4b6c2a703721fba4b4c5570a1a293a17ac7670ed61d443d2806905a20b5417a81a892c30e644cb495b80e2164c299495780e214ca49bc699034a22f2499caf118fd031e00d80c68baf05242eb48f18a2e35ba462c74317be24cc46b46338c66313a166c699059922ce0ad8bda818f155406342ed8c5a0bb22ebc03b1b3117562eb85d4839717d40e548af8bae2e52454c5f11b6d229631f8db291370be4600487f856a387a438c3111b6120161858926891f00fc2474803893a2fb224ac3f109291ff63b48767110a072c3a847ef863a34523f2c79308191f361cc8ae48f8f1ac430b47bb8b5a1cc60aa85c683971b5c0e586228e231b5c60a86228e1f1b5444246df8d521b7a383c0471b551c063588615027704ec30b46e390ce1c92367c42f185d1afe25986c88d0f) (ReplayFast.packedGroup 6 0x17ac35f849b097220bc419889312aa06940ce8b8710ae335415c8a9f0b06056c42e854313e214ec2bc8b430b461554487884a953f17ac3b7876b0f6e1d5c1f18a9f041f19bc369820e970f164c2978b87112932063ae876b0f2e1d5c1f18bf2961f17142768b0f0acd31fe230872f10f131ee082810901612e4e12b8b92955706bc0dc8aab006131de2838c6b883e11c2272c53f0a76021444784e498d3219448788768f3b1e740b04c6582d223c2143c287066d252e43b894b10c9221e04a8093110d04fe09f8608826b025409a4c6190f220dc1c586950e5a2f741a0882f18c62104560c1931be105ce0b9884a86bf0d7c5608b9c848f0e9402081b103a6091a11dc6f70dfa08ec13287548e0f01d4000870688f711ec46e8089070e31da23dcc6518c211ea632c54318c3108c4d344e98b4e15fc27485c498bf16343b5470f8dae1c3a5c2cb850c09152e28e85b1012a152a140c587050125a62cb872e8197006c063850d0aae25a423883ef00f20cb4065426d8c4a09b4310496b861e2ef22b4c07b01950c962d285810e5e091428e854b12d6171c39285690246013c3b383251b2d2f863a282ad0a1a348a51ac58d14690e8e1d180f106712f2e38a84d70dd1253e2ab8c70874b0e941d3804085571d1445c83d707aa05b4155803087d317142e384a7129d067e36a86ed07d2067a04bc04b012d2f1e2f4872518c60b14396485582de1d1442a4ad192f214c45798bc68c9b19344e7466d833a19b45c7499f933e1cda267c4cf15a12d5e27a894b0dfa2674568c2650ee5295628b85690ace11b406e803508f926162cd84c691031a641aa81a5173a224a140c281181119b638f872315a119065df81bc83c719b433786d30da2078a070c09f01c234c20edc02703b518b62f4862c85ef19044c242798c7e2d5a07bc2f714a9020613c8be0801f020400740e781ce003a070c0e1001d03b6076800e80ef01dc007407b80f6003a03cc079001d010e021800e8017002c07b40fb801603ea004c00901ed028600480a086030c045e5480d9016203460588168e6315f4398411980362202088c1190222281a62acc9f10ad248e49188408c6f038c0f843dd8c6e273a13bc3dd04ee0f5a555cba70ae9039610e886480fb039441b86810d622efc072805710f21cb465c8bdd06822104417830b02ee0b7c03e8aab1c6130ae0bb8a638e0a0b7a072cbbf01d6298c0758a2700820eac19f867301c930a60b785570bbd304e31d8826980f1c8c299427784ee35da4b5c105021a171a3e7c08712d5084e003821284671f3c3e9877b0ee61d4401482330b5214945a64aa7908221944148aa710952b8608d825705b60e22434c28b10d22b82505ca0b10ad2ffe23b8d54816f02dc17849dd8afa27725fcc51d10b903d639c80f50a7d2f6641b82b5105d027e04f800e972b044c1704a5382de1d141ee44298ca2294a158c0570c2909261e9824908520ac2047c11b011e00240eb4b5f854a36ba589c5f50e4a06143124ab98e9a1792555c493001d2836041830f05bd1c1603e800e89c7138c2dc467b87ae0f7413b82b0892b0c546c442738e261c54282849504e619ea09ec7050e06179c09e85dc921b34dc5a342cd80de0bfc34c8a0d0a6a243439182cc941b01bc17f8c450c06018416b810d178918b631686d5141a1bda54ec5fb0dd62e5441484c50c82273a53bc67909ba19f252ac359197d289e1d48bfe943f301c42043ad807a00fc1d643fd852a19344e7868107f9282e2be885c926f10e451241db8c5a24dc34c81da82e72194420887709ea272a074c0e902e5281e113833c828f33a40438147117102be3a280ae9407108460941bd8c2e18540de84230061273612c81c084fb34ec13e8999874601024b0c1f507b924a618b8a7b11720782493c5491ba912be257867681cb03942bc492397f2215a48fca09023923ce680881891e335741d183d891df05bc47742cd821a0b32477c55714a915162ab801b0a89218e35d891c90b706740008c45059e042454e46658cca159a42ac31d11dd213e32a8902909b1bbc1de48018a3a15a23f9c4b90a751b9629d853f09721b9238ec3750e710ff668483fd15c11b3e348872a8d8f004c09446a38d622d7a159c2550565151e1ba86748a8b143432b846e8a7b0ab432b8a0281b303644b0451f8a0e2662289c6b51a59140e28f86c689a3154c589421d843a215a263c06d0a65125e02f80870a66215a150c05d09a10a0628b8c0b0e5614c4122810909561d9c3ae80290f0a1f4c3f98497098e01cc163828105421c92263c0030092330224bc5170a6212ac20383f90d460a040398049008e1c9433288f0850314c42558af305021d42236c003008e23c45bf84c708f9118653b887888b3299c43c44119092101c43541758a2a281a09bc119026e05d21e7c69719bd0f2e0de803086f7160c4d841db917a1be4677823b03b62ca2177c84f10b6218c2be885485432f342fb86a285032e3c15b891f0d45051e20e8544827f14f429a40b3828e16e204dc46d027e1554059809b06fe0a04230845905420bae40e803085430c744938bd900f20bac00780bd06fe0c7415042a7891219da150cdd903ea0f4c1d388f300810a0604d837f08da04fc2aa80b3063a006c17782a7054200c41bd807905d6003c1e5828103d60e9c17842ef8136))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc41d7823e817b01bc29986f10a3101f61d08e47091620c2028c865109621dc27a8649000e1d1c02e887900fa0fdc22a844f10da1a74342869b0d020ebc05e8729133617342d184cb024e04143b3876b0eba1f543b987a50f3e057c00980a9105214dc42b841b0846014442e81cb086606a4565875108fa01842b580db06c501465558050817b017443c886d0d0231fc02880bd01ca1cba05ec87900ba37944328877109631fc43680070e8e01f424f84f50c920fdc22a869d0d361a0420d842302c6206408780bd0ec620bc51b876882c7064c0098829174a06e40d7882f00620bfc4608ba7085a20da087c007103200540ec80bd163a37ea05ec3190c820df45de407d90da21e434e869b0d0201f4158846080fb219442584f50c9221b443c83af133617340a681270e5e0d04082876b0eba1f443cf815f017a215c32486150c3a064c03e88290026193c22984cb10d102f64368527081e185430e8013105201f60fb896080bb21e4395886d02c6118402b861500fa05cc072886d02c6118429d805d1096155402b8543000e12cc25b857909de15c405e8b4309be28045fb40bd968e16e42b8405d90da03940b184610a76150c43c88650b2a165c2c88747000e0ebc43b864909ea25cc4a582650d9a0174017872d068208f43aa876b03b21f4420780131032030405e867a80bb21dc436819f00fa0174087419f90da015c0b9c615160a1b2a0b1c747000e21dc4328b2708c2039420d84230842212c324894b0d9a15bc087c64910f225cc144807d00a219e40b1818d049609f40188c5d174e15d42d1890f029a247a003c8771082001c087884b02e6067c43681e3084208ce0728b2683c721b443c88651436217402b8889105e1cac07283210c3619040dd887314ba20a20cfc877000e043c0b9887910b226bc420887910ca03940cf85950b2e16441fb863f109619c440c8543060a057402f88b701621dac3b287d10032102c4e785bf16d9067e445882e82e7043c003887710f21a54436869d0d361a04425884102e6067c02b81b38c2a0fdc6ea419f81ca215c43c884110ba05d4397853106920d743b3876b18121e443e88bf307c610320b9c8790d2a21b434e869b0d022194210884f12061874414862b00ae064c181829510ba1184397835d03ca067c0e48ba309da29f42d483e8821f001c43c884110ee2194087886d02e61a0434d869d036620bc0f1805108c22a144cd41e390f21a7434d88650c9213d442081bb1052287c1fe881903c603940cf41e3810e24dc2a141b390ca112443c82f906b206cc0c982d7059e28ec49c805f05721dac07285910f0601d429f80a30abd06ce43c835900a231fa0b9c00710f221040d9810f10da219400388770c92112455388791436217402b8bc9021e21b4432800710ee19242248aa7037621e450d885d00ae25cc144801f061a0812087c00710ee21e422485fb10821a54720854907ee222447440078e9a078c003810f0bf605cc2a48c791c0905ce003884b10ee1d340f1810f0bf619242948c7910ba21cc702868312fe1014553819311e6210443b884b10ca25cc149815d02e631a42c185a916ae1d9a087c5e510d9001e0f1810f106e1d3443b88650892001c119886d18f221cc12d8857141605d431a85f10ade14c4392862105760af41f089be84b710842a1808911ba23ac39e4233800e078c420874d04b631e42fd8e0510e621dc31f885d0892219413c88730bd621dc341856f14ca239c1768adf11621a2437c83e3173233bc119425b821e20dc003885d03c60b0442088650afa145c29884010a66083c12d8721057a05043bf85a513010b862d4873084b7001c42e85171391083e2f78c7c800f078c087883710821d3443b88650ac22ae463c852910da21cc42b863f0d0617ac3038e05041e096c54c8279000e05ec44e40078a36100400387d905c109e627686d104f10b8643985eb10ee1a0c2b0880314c9096e200863f0d0617ac30382bb057a301c00385930fb22f1411a86890cde1b44401420f88021a0c31f85eb0c0e064c420805f0a5a2a6415d82bd05c60b843a9834105e60c3455b820f153a0cca0f1c74d10ca043c4178dfb10662f640f18857106e210443b894704b62ac4436834305a2017c2a183f7183a1cda12dc873021e21943a6882f1bf620cc5ec81e310ae20dc420834310ee096c436895507ee335212dc1d90bf636a442e8873068615bc31a8d630a4a148c34488e7182e1d3a0f1c1d9106e21041a18877128e0b4403481e310da18d412d8ab110e615bc6b18689159a29c212dc86d02f622745588872841f0a3460a83970da6082c13841e3908220dc571894710ee18fc440819d112a045c2c78767179a267a08bc1171459043e3a6810f07a221ca087c8650e9a096c0878d5710d9043e4208877021e1c74417410f8bd61a0c31f82f912aa224c08782f90bd60c7c39281e300962b220f1c2f912aa17ac31f872507ca1a0c449819d034a2f3c3ad80070f6e1efc3e981e3153e0d5c56c815b08160ef414688b283c71e4c24e820e821f06740d285eb0d060c7c15c82c9058a043c54f879307fe1274369875b188e19ba087c5eb0d060c7c0ad83b7077a043c1ca828d01a204ac19f839d040e1f2c0f1866b099200e212dc31f108221dc6ab886d07a21cdc39c88730d02096c1a08d5b06ea) (q (ReplayFast.packedGroup 6 0x1fbc40c806f10ae24842a8823884670d3c15a82d100be04040ac887700960cac43f839502fa08d442a8819171201bc42b81e304662f8449085510d0208e643689a51a9108ce1ca8855055a064c0c0c01f0301078e0ec862b00ae194c32b885d10da212c52c8b7112de225a095c55118e104060ac8877069e0ad4160872f15fa0404518886506560bfc419839510aa206206fc34f0e5e012c133891102fa1594019405580962f741a7872f095a090c3b382b5058205cc3928065159a08f2019c04b17ba090c1a7872f095a1dbc3db876b0f4a1d743cb82b5035225646d5805501be00cc095823282eb0ad4025834f0e5e2f7425681630e4a090c2de82d10a562c940258bdd04860d3c39784ad02ea317a0d9c59905f506be06280c90aae00820afc16f013f141426b871b14a21bfa025c159069e1cbc5ee84ad056a0b540af85fb0216027c637804b13c1027e15a834f0e5e2f74599809f15ba164429386930462057c0d989d50e4e0bf44a388290ca606bc4078813101a201c36f86e1121a01020d7c395035e215442041af8b22219204fc2b5069e0b545ee8239065e011c0688b3302560e54349815f0e5e042c34081b300be275439382fd128e0bfc41480750efe1e4406f856111a6027c405883910aa0bba04fc653063e185c30a81af083634c4196809f101e204c4038d510e8a09ca025c2b5069e0b54397810b17ba2754295804b03c608e4599832f0256159406f87950f0608ea0f1c04b0a56042c256875d0f0a08ea0afc2b5069e0b54397810b13aa057c295804b03c608ee17f807483c70d3c3978bdd095a1e143ae8b9110d9057e1a789d505fe0ad45ee8a670cc20d3c16a886d069e1cbc0858bdd095a0ad45c88b8f0eba1dbc3cb87850f6e1c1c6d5858702bd06ce43b8159869e0ad45ee872f14562fc425681b30a4e08ec2c6815913aa0b543ae876f0f0a1edc17f870682b308ec1a78a2b17e21cbc5ee84ad0b1a1dbc3db81e301b615943d3875d0f0a06cc2938695056a0b04392815903b20194087886d0c962c6416883eb02a6017c38389211692212a11dc1b30a4e0d3c3978bdd095a2fc4160823b03b20bf40328a31047b16f4592423b84762f7434a834f0e5e2fc4515823c836706cc1258856847b08f4080887f03c605f45fe87b4847b2f7434a834f0e5e12b45f88a2b056a1d743b781630f2e1e9c3db87250352078c02a823c849708ec5ee8695069e1cbc2568bf114560ad4378834b0ede1e443bd87a703c6057c16882fd0352000411ec17d1c89057e378834f0e5e2f7415a852b00d21c9406f812b02bd08ee1a7872f17ba12b45f88a2b056a275416a82ff02161d743b7876b0f0a1edc383852b00d23094392415f84ce24440af818683670d3c605885682eb0d3c397858d17ba12b415a8175036508ce5bb826683c70d3c15a832b10fe09a45bb41b382c61c920b9c34f17ba1cbc2c68bef095a0d3c15a817302ea1c920b9c5f90d2605ca0cfc6531915066e32982ad03030c4410241739586199c0b941758aca2b2c0be887e82e72a841974163848635fc0ac415f8066037a0acc5ff0301054e1f28af6829f2e2c020414d8c7620a2087c2fd105104161638c06804b17a4012405d86f6024c3fe402590ee18fc028800710ca224c302819300ba041427a84ed021e00944178007017a0142012c86516ba0b0442583f710ca215c0a68561004a21945428b6d0b8e102c0a782ed1579053642e853b0f3615542d189b11031043e43b84f5109603f401283f7032616fc2c988570a8614ec05e8555105e339c682819d16da010c1094105804621dc31f889303260ebc37e86f704ca041408385cb017a20bc0d182970f7216b426741058c7e1bdc37e82650046224c0c983af0b9a17140ac814f133a206401c88850f7e0a5c5e78197105e0dfc18c82e5010e125c581885680bb21dc31f88930326181400383af10ca0174013849b0952128c56f8bfb0b9a1bf44ce812704ca00e43df8297179e37cc417405d90ee18fc3028893000e0ebc432805d034606740d2823b0ece1dac27a87650032041442b8895159a307a082c4f510960fdc2a1805f020a0a7440c410585fe02c40a98104817b0dfc6f8405d80a2001c43b882f06fe2b04449405190ee21e40288695046621dc003805110f21a5431f83af10ca017442584f5017a20bc08785e9114a2f3c4b7823a817b014400385e910ee21e44528c6103260c2c489405d90f221dc0288865000e01742f484490d2a149c31f83af114a18141fb8671103226bc39685970b2a09042a187670ed602f402f87d1060e065c205866316da31344ce85bf0ee60a2c37e405d80a20174432410f86c2165c399410585da29f205ec5950ed608ec3e885bf1495017643c88770d2a20bc2248c63135a17a40cd885880a321dc436805d00a202f4340890300ae118442e887910ca2a145fc89ed0d3a1a1434d83250be62c3a05ec05110da21e402e88770d3a1a6c432885701ca02f431a810500ae21740ba8c7f181216a429881090ed61da43e8870f021d041634081b2817b219443b805d10ae0394003887900a21a7434d85c50b8e1bcc376814d017a20bc082881913661dac3e88dd5021f11243f283e707c21882082c00700ba21e4028886d0d021d1c04d83191baa0fdc30a861d00ae09dc1a08c7e817b219442b8449017a) (ReplayFast.packedGroup 6 0xf401d82c683af08940eb447588f211d444b40758dd606940ce81a31392145c56585230a4a1ef43ac8785106e21041a1829905a205740ad80748ce30be45eb46138da6268211cc5430472108c30989a68c8f1da465045838d5219e44e08677165a369227acbbb05722d520f0cbb9141a078222ac76b178a1e0c2c143b382aa04bc1db40178c8e036c00b83b303d1101e39d834119a9045e20385e90c5e13d44be8d49034606940ce811708aa0b3456a8d9e8cdf19dc59687168ccf0da417182df062e0702332c69311b501c617c802306ae2b6403882d70e460adc15c85350a66101c1fc81070ea20ef43d082950351193e0c98cad112519363bb8641857a1d5a2cec1310fd504be097859c8acb07cc29a448f91da0dca094c773185a04a2226c29515b6068c226864c82b305642b2437b82b20dea0afc2ad02bd08be28686510e25038e33b8225043e038c0208485091e08ba257c4b7095d18f61d089988c470ab418b83d487831a7c3b442e980b223fa09ccc7b12d103a618583a507a603a409c803b07fe0bc2050c929095218643a28b830bba05a417483c10c42074405082f08c43237c1bd42e992520ab41ea83a50fe60ba230cc16f0aa62e0c5ea45ff8bc6168c4c944259422109218ac555016a0c5408cc165023117e634a82cb8c0e0b2c39645f7855a294a157ca4f055d179608483628b9b075452c862302f625422dfc599130612ac62b45a9899a27a22cec133130d160e29a846300e515a62d1879b1509159629d853f083a38d22aec2390a721872296c0391b3914a62c0856708ea14a2295c5eb15450f266dc83c88a53160450d86650649146e30e85198326288227ec5e911f609b41f244f394361a7c2f4832489df0fec30244ed8a7e14ec042842317a5019e033881e89d3000c54141258dde1c3c1da812507790d761ae855c89af05bc1878369073e0f5c3a2824884cb009c2748adf0d2e13cc2bf86fd0b8a173413285a902ba27e2264cd5b167512a6185850b0a0a0e94155449f855a2aca24ec3d30e160f5a24bc62f1956300c45e44618b2a1b3a207c167013a033207fc7830eed037602380ff01b903b60768338880b10242c28982835707440d543ff8316075a1f8c3f10c290ff6034889887931dcc15043bf93a61bb449e405780ae0efc358888f0d6e022445d8543084e003449489cc877f33ac02b407d97da210a02bc3bf003e10145498c4b1262015c1fe80250d021cec03e8381079a0f2466d8dfa877f0ffc625893110ee219442589c3136e0fdc42e8543010a223c03e83bf1ca110164258c4b10ca26dc42e43ff926218ac1fe8846816b021405a43fd8d6218541f1c42307c5084e39082b70572084c30440b5863a02d21f5c35905ae2e7402f89a50c110c5600d831507d601040e983fd0095046604e811887d7006c18a83eb0062134c20983fd03a20cb42b443fd8402094410143eb883a13f423843e9862a2922065c65701950f9e6f485050a16319402043e58eee1eb40e643e391ae2cea1e5c1491a410e8e47b873a873b06b460d437b801e14fa1b0c7ff111d0d3e3608a0e85df108c177433f8ca63102199c3cb1be50cae28584ba86432b8430e42fb807e0c441d28914858f0b1c02042ef8d7a1862172c1ad01150b560868b24858f0eac50942b19b7a21b2150c6930d221d9a14ec1b517190a5e59e875684fb0b6c16c820484f31d643cb42779aba0f52139c63d123109a65d48ac51045099e2ab8bf6804b0094436425b82de253a0a3c555028d092e1ba896a81c7089c10f80ed01c61224018423d807a0a1a11dc599151508e62a1842317720b8a119c2ad046508d6329899684670c74689422f81ce00c20f1c587130506ce4558d5a832b154c5a980851af1060612786e482eb05bc18885570caa23bc00d8a4912da027463b8031023608bc0208501150230a20b9c30d1319058e0dd80bc82bf194c4804159882614ea0a2c7c70d62185408984b1134d04061078b2881bf1be44f48b9e81b7303c2e340c9906e00cc417408b862e244a03ec07d0116122c2488d5d07460102045cc870541015602a858d0b161dba02ac72f0e560d7434f876e809723d40184033869e0ad416080331052043c032808b05a221b402f805500962524571881910ae154c49080211701012e160803300ca16f41a782b5021e0b440258829032a2b4c045815917ba1cbc256875d18de1f8c0b9859d00d206ca02ac2c1006601942de834f056a043c168804b10520654569808b02b221045ee872f095a042c3ae8c6f0fc605cc02a859d0bee0bd2019c2c103b2040401980c9106605d2019c10103b2012c1a782b510ca234c5ee872f048612b43ae81630f2e1c9406f8033000205f45f540c982b221dc156810100960ad43a280c905fe206442a83a5072a057c133891100ae05f411a885d01b6078a064c18110da0d3c15a82d10192056443b804b032608e400f819a8193056443b818110da194c1a7804b03260ad416882391096017c3a282ad020207640b7831d10aa057c0fe839511f2099c0a2817d046a03240d485530f4e215c0778cc90edd06061a7804b02b221dc15a82d10466011c3a282ad020206940ce81e30302206442a815f0749060615a804b02b221dc080819d069e0b441198047034a078c0c98239055a028c0c0423980be0ab45f086570d02))) (q (q (ReplayFast.packedGroup 6 0x221a0e0c8191b0a0eda0abc219096214fa06ac171070e0e1402583c702e22ee4190849b06ea0d0407c82c10946070409a86611082211c43b8819047221b441b884b07320e5c28e877300721ddc10787a10f6e055c1de8293052a30ec0d3821101aa17b4320832e82af1dcc0ab8767079e10e43d984fc838307040b844a382e22ee424d834101f2070443b881904720fce42083b5076e05443f74239909610d42d78a2e83830f0c5dc837509161cc40e04219843214fa0e0c5430fc62eda09ac8471096210440c8837026a184a0b8c1c102e1080608882870a0219aa0b8c1710876080210dc3f30a8505c61008171043608e439d85430d020fce1fb8808874715e456b85748437154429f400984362dec11e800882e302240b882f7874634420b8c201089216f42a8837b02e2086446a83c70d9e1914420887310da381440c887710521a0c2a5851d0b520bdc4e7877309462d6210cc731043214ea0b8c2010aa20dec044804b04362dec11e828702e2002428083f28c9b1694400420183820802309c51d10ee21cc4368e050d062a6410785a907f6184c32642018e761ce44b588150402207c3a64815878e0f0a246c48d06c920266a4886c84731ce411c874c8a83021c2a046c58a8624b408941c199ba1b1439d8b3f16761ae435b808905c60b7c18681c1001a3502362c74d18f10c865dc83750d8a108c19085428d9f06b467d46918c4200c2258c48b0e610eb6245857884731aec4d382390e7600b401782db14e503e607c824b8d222102100c55f0a7d03e64118201005a0bcc3e78087049625ac2ae81ad0a8612c420b832d1a6204dc06281ed05e237dc1d680f90b7215c22aec841060620a22a0c41d0a810806416883906ea0f1c41180670402064c57081bb0d9e150c18284b1097220c4089883c8403208c016802f05e6019c0258839078e0804362855d1af1080600f8659101e08040e98c668d9f0f1c40a8823005a00bc033804b1012192441c837503262b840dd85430d9e204241cc3c7104600b4179896b05ba2cfc0c9883d00ce06ec4188305102a25fc4084831907e25fc41d482385e62ee44b582df05ba022401881b700cd207e04488f683eb1c4c38c81f50cb9203e00f865904092036243800e900f20b421d874d0efa1cdc25c8a608fff05bc2a98b828ffb116444488788153017c0548b5310311fce0998cd08fdf055c61d47e58fc62d0c2bc85750962362a3f1c53f0a86174425885708d931b24018853f02361cea154cb3f16760aa2115c00d007e322411541fd83f607f432b801e8f97359c00747c5891619f23c9c4930ced163e2c787930a6d06c60b7843d0c7a1f141b581b08f8b05bc3de848b1aba01dc01847bd9c8e01042db85708f731ee433b46af8cee1abc3dcc48b00611ed639989df055d038e0788d5101c51eb6302860b0bde0904594407781d6281c08e8077092615e224ec90702d60db424e466b9502177a30dc4910ae110f624883658b6a15c215ac48b0ae108de075857880bb169402e407f91aa001c21e8a030f5a343c42788dd00fe0f7c07e84210caa186c0c9868110fa017c39383af105e0b5c1698721056a0adc15c87570f8a0d9411b88730f3e19aa21ecb2f0caa108443e843d105d1eb646a80508f3f15bc43b479b8c7a0ce22eec05b1a610abe36f8574818724742868651055d02de2f185dd1af6030c05b4785861e28523adcc7d02811d66575826689c311bc2708bb08eab007c523803089bb1d1428284dd015e206a0afc74502bd09fe152827f0e311d3e07885b70ae91d1e28285b50bc50fce2da85de866f14344de42838ca61d141568169120223c20ffc3f316c5067e3a2849f0ca60ab40cf801f17960a0c0ff420d8852293c6b94189841a0622142c65317961c54142827f066d1cf636f873b14da356a1f8c65313be15d436f83f10ae11cce20d86148a1314246354593867a2a440c644c78b26131a398c5711c5a15e210ccad713b208642ba445d95ae12c44968e3b0aea269c22e811513b51c762aa88f48e37284c2bb85748e172b2c3b5470780c62f1237fca6719711bce2f88c151b691bbe2f886d911a11bb61ad87688dcb161c28b8cc28dc3185430e86550f8114a628e852886630b0417f83310066205a312c6f9094e1bea07ac55301e90f96312826d07ca00043bc41db844a0a1a011c02303b516ee15b885a80a71c8c0294249873e092209ac1510269038e67b80e28ac315842dd40098ac20022005c561001503ee2b080fa8933158424c40f98ac203e22bcc57910b915d62ba885c8dbf2ad442e46d3974e2172246c48d10b903ae075885c81e303c442e4487890e21722dbc5b710b916d62da885c8923124442e448389062172249c49310b9122e245885c8d6b161c52a4209856a0822124c313049111b62c3846c81430c5c05041358b6204d2123c311048d0be617c888081eb1cfc07a404b8aa2012a233c6531169099e133846681970c3c06541e1861e078205ac5550169031e18680c68a3f154428f46878d6a1a1a323c44917b515c62b8885c8af715ec42e412d8c8e272a029c5670ad604b402946cf87ee233a365c43f03aa09b436e46bf8a0e11aa071c0e30cf11a461828818854708941d482a28cf714c4299806d17891496340884110f220a443988f714ba21da291c341158106360c68c30858f) (ReplayFast.packedGroup 6 0x21443680d517b220cc417883710820d0c00482d100be19c44a380070dd637ec0ec886500ea2b9c1a185270e4e14fc2aa881902ba2c044a4803f05320e5c2d589f6810b00244368865001a02fc28e89c50b4a231c21f85e90012035400386eb10ca21044178449171e1c9415c80850ea620643ee815d016e325205fc00910ca210406a882f0a4e1c9c05f80851032057407a83951136295c1aa803e810b155438e853f1ab6021417b40f581ea035407d8d5b06f2107438e85431686341438d40fb85ee03ac19c40f587a21d34060c6ab0e7600ec6ad40bf81aa168c2ba80eb05ee356c20e8568817724b439840b984d60ac2054c3bb180202a43b340b78afe24ba054c4cf0ee60984158406b8c8e13ba01fc5c7168a1682006c0d50012002c006803f105e21044198bd9106e21b4432834300ea275201fc00d0012035401f882f108220cc5ec883710e621b4432884b068617ac32187cd19aa1c94168850307ee24b429089470c0a15c40ce868d0b46229c104403f801a002c00480d519b21aac39d834104220e244ed824d04ae10d42a1853b00be157c05f80c1113e1c0c1028065145220ac41982d6801b002c004800d0d561cec6ad81c10077122c0718578801b002406a8833105e2104439886d10ca212c2f58643137600342d28abb136a14745518965009e2e3c3ab876b06ae229c01d400d90e603544178009106621b44258643137617ac43288410a4e003417b83411ab6126c01d805f0a7e150c2af892d014615c42dd85a312ca229c5908896807721b462282d113161c8c49d8439119a16b427e400d81d60e8c2a1853b010a157a005c0070013002407a8009001a232c005400d8e7e15441a7400b81aa00246a987ed001624b4006886d17b214ac439400d9aa603542bc8b79119204543618388801700242a18b7913ae2322004c0d5001600242a8853f00be0862004c5510a76104c20e853f11aa356c39d803b089a021403d83270d920034004825904aa14042da85710bbe07fc05d80b908de0a6c32d403b8a7610741908b43064d002e005803b0aa613445a984ed0a7601ec042860d0c2235846bc8191049a1cea01dc00b078600ec59d834101aa20bc420883310ee212c40c8bd919aa18d421c82d107ee01ac228844f0152029427584f1076e0ef42a78133187500ee005803b0aa60e1201dc00b01aa0f0c3588b3b06ee356c1bc84231af204d42a1400b8016154c06a8b530a7602141fb803b1c0a223c59f8389049a10d201dc00b0aa614ec4968b5307860d842728386801b1cec0c0828680170484005884701aa04dc07d834113ce070c2a18d4107be0034366882f108220cc43b884b10da20645ec8837059e19c46a3819d12921d5c3a883cf16e61daa006c00d125a19fc44187e9089634ec1148735007e00ec2888561016d070e06a812101f6279c08d8ce7084e070a07dc00b024204dc4238739167e1cec01680fd00561a0410d805f0a8614fc6a085db001a047407d803b023e08a433f86cd108221dc42582390dee1be42788c3a8437048406a8219905e2104419845e8387048406a882f108220cc5ec88370686335209bc0d5038608441c4888f049a1cdc21a85431b1604da108c11b022a150c496857883871ce40b8892d055208420b8c7310ae2174429f413587a2176c2ec85d102e1048606a831f0016048409a873b0682356c24d8847108220cc43b886d103208e42a585e90e2214b411e41718e760de46ad8b430a722df45138a6f090a01040a5c3ab029504d600580d50d02228409a8b43043504d63408847105e289c50383390566070c40c887705ce0bfc407884110960b64436412187a2048410c8b3e80170e44005813501aa2d6c2e8825d02e1002e06a800b0e6e1cec2ec81211c0a0fdc2a188330e76356c24d8379068203545a1853919ce34145378499007e12f450983950479002e4f980d500160d0409087351ab62f0c24d84b70a862d0c68282c71a6a178c2b0803f097a284c1ca8833047b21dc1f988188017002c01784b90a862d0c6828a04801700c4127833d050e08f45a18d4100161232226c71d06c2371a21ac92d0cf90e1e643807a870b14ec27684230c1a371a1a7c50d16a22e6a193cd5b0d922eb439d432196860c8408d83771a0a0562190cb3f140e00ac0ac42d9889a20a212ec5711686097210cc23701d624b4108cd8b0ae905e608d81150746150a0b8c5750746362a090cd5b0fca22ac5da81210af104de5a1857481ab05c45dc80d50a82021c19083750f9e04dc35b86c4826f05c45dc80d50a8205e409b81c190ca055e2d2851d155d04de06a830f0f9e05e40b88bb90a82021c190838706ea201c0ab85430d8211741d18571026e254c2bb89e5018a0bc40f68020828715e40a18d4c82f320b406a40f982fe2ca206ac84102f203540b88bb904221124190849b06ea0d0407c81c11032086463c874d106e219437583970f9a14742d2815d13d628642e5421990da20dc439800710ca17ac28e834f0b4a1c9423983270ad905e606a81711772084420e832106ea0d0407c854300be0b64398848b090e003c0bc884103820e544368819106e21cc43283970f9a057431780ab0122024c1788bbb038a1d02108c0d502e22ee41ba834101f2157c3108157108205e40e08819106e212c43283970b4a27144da8965086a)) (q (ReplayFast.packedGroup 6 0x3201fc131025100360048857001621cc436800d078e20dc31785eb10662f6441787250cda25744dd8ae312bd009e4dd8766802b145c2c48956801b354c005c0150016003441981730ab900360058015089216f4004884110ae21dc0068837008618d404288c7014a20a414a8027020600fc6578ba30c4a03c465584f7072e2242052c65502e61f1c41781931289009e36b88c70c6a0a54081803f0ee61e643ed80a5004e0d1405f83bd048605840f48301014e187c61340a58ece034c49583dc810b1ac441b85bd0e4e1cec011834117722f644178ad9059e064c3e38b370caa0fdc414898315a6077449584a507b9010e00688370012215c07788771082005422485bd10e61e7c2f88635113a278446681d50d120aec15e80a50ea60a3414a8c18801b002442b80ef10ee210400585fb002a11242de87270086021433086b1121600344178635118e1b340ea80f510520a546578ba30c4a13dc3ee87df0f5202dc35340f58d6219544ff84c8810b215c077804310ee11242de88730f3e18d44f081d5113a231c34480850149010e43b84490b7a010c439879f0be218d40ea889d119a1a24052808513c1034e2528b40814b189437d80f109ee2f943ed812f04d61dca042c185051a0a54414817b0a8e1eac41782b90ea5008e283841f0301003635886790dc22dac59d400b80160054004884110ae21dc43680ef0c7e003417988330aba0c1440c85570036078428386b70bd204fc1fb84bb08d21224042400d801221b443b863f01de00342f488cc803313042618b66801b002c4368023001a20dc00488770c7e215c0778841002a11242de801907322f9405288290bd2075424b81a5061a048c09f40a58c7e27d414a8198803318fc22485bd014a2b8c2318be5020620bc1fb8397052a1ddc414876500322c2447e8819085e155c0f0801b09cd029607a86971765003641b800910ee18fc42b80ef1082005422485bd099a1b5c0698829052a040c05283990776049c0064103868e040c1de40a58ee6064401380a481a720dc2f4885701de034c1cc8be5092e05f40d2cbd912e905f62f4863f061a04fc0bcc401024710243ad876681a707642de86d70c7e215c07784cd0d9a112438787770ee61d940d2801902460fdc20480a501fa2b8c584888f105e20642ab81e10036141c15384bb08d20216242844680472104005802310661574182837501a62062011c31f001221b443b863f10ae03bc420800b002a11242de8085056217a4466802302fa20a414a81c901e205e40e1417d8c7e008c2f480ef119a11242de81a7105e05f41468c1506ae03c20e1c52d17ca0642042c31f0c7e215c07784490b7a13342f486d7038620bc04281a7080a20a414a803f0ee614b45f280a483871b5c2f4863f01de133417c817d90ae03bc4ba8b8f02fa07cc28741a786ea193c67d403f825e00fc1dd41a58f1214545f283cf1846009c20486050a6a182c2f78b0700d2069a0ccc69901e318940784191910a1dcc3b483cf081221620c0c48b097505ee0c281cc810b0dd44858b3f0d7203ac0428a91148616d4020400b801600240bd887310da03bc5ec8a9882f7002c00a84490b7a0024160884110e6215c43b886d01de20dc341863f0bd625fc54c82bb1c0a257420081410f421f6c0bd84f70da219a20bdc6fd139e0a4c0d3400b8012002c0bd887310ee1a0c436417b90f6219c420887310ae21dc43680ef0ade20bc4198e051b7a224c2d4817b034a0bb454c817d88020ae405b8bc50eee05e60978be48017242c1ba80090e4e27cc439887710da14944bf8193181a0b7418d800a81ab168c4ca40a58fb60352038c72515da22fa00ac1790012215c43b884b0c9221041e185bd01de264c526843902622d3c038850f08c6113c2288045014a13ac59d8c3b068205f43b08799002a058418183bc82fb1db404c407180e20e54004885710960f0c0bc8a4d01221ac41fb8b370c2a197c0fb81ee80e3002442b8877109619241e1817908722d3c5268993026203bc35888410b7a01c41fb8e150a1e118c22784510cee011405284eb0d9a2cec61d891903aa0d042fa83b90eae1e72038c00910ae21dc4258649078605e421c8b4f149a264c09886b110822cdc30a81930cbe06ec417883300e2251c59d88370682010c1da8239187505e6004813790da215c43b8133109504d624589a6826717a43188439077d048e137885701de118c0978773079e3522090c0eb00610456513804081f716dc02040f5976630ec34c80f196821bea06cc04101e215d206ac3cf017f13dc61d86fc812f223c3dc40858ae2122c2498d5b00620abc0758a0680b306ec32f40438d6210f439d87bd0916356a01fc5b1001b048c4c3400b957e016451c40099082003400586bb1382025c042800d00161aec37580d5001220cc29380bf10ca212c41b8dfb17b218e41a181d90ca6277c168873300862dc44a380d903261f1c43989e10de61bbc3bb80390f061d5c3df803f03322eba05fc097010a003400586bb01aa002441985fb0e760d044f380bf109620dc6fd8bd90c72251c57381d90ca6101c0c987c702f20e8c439803101a21bcc3778231065e1ddc0be8bfc817f002443240b7856e11fa04bc085001a002c35d80d510661cec1a08d5b0846146a042c0d5105d01d61cb8b64807f056c04b400d801a) (ReplayFast.packedGroup 6 0x1a602189b710c9017620d86d2802b010c43b886d0176010c432806910ae002400a8dfb010a1ec42be80d10c99005643b886d008621940348857001201744178015022e212c00d80250d02021400483130e6e036c39d401581460ebc00a857d0b4a26b411f406990ee21b402180bb00ba010c0048069010a02d2034c0430012017443289b5012201a46fd836f073e02f44468a1703ad01a6053800880bb21b402188770176010c432882f1032017442b8acf05fe21dc436808517b203d202ec04310ee21b405d882f10320bfc021886510da21dc00480a91bf62f6402e8069004a1a0439d8407083a235a034c55f00d102a6054800880bb20bc40c82ff0c7e0764132851d0a9627144da85e91a96233421f805c817721cc3418024816b37ec053c0a7016a1c7405d40f5804a01bc1668bd0812f00243588b3b11ae0e041c1848b012e1b9c2e784e30c3503ce00480571676235c211848b0d45030600480c10f61036e00488d707020f343e2848b0896044c0fd40d980120f8c59b40c181d623746e740578d6200244278056817f121c39840bd80120e7c5f440bb91ae2cfa054c7b1168600243d8839f06de285c59f854300ae104c07340a780ae0022052c61b01b10216004836f0e762cfc11b84910ce618f45f440698a76019605d853e808700244628042808f1ddc44287570ed2161457940438012312c43d804300121d0c43380ef10da21cc023882f00122a544848836808f21dc341800918b202f2021c009118a00246258743075e21ec43388770086154454d886d0d062e12021c86710f6167a013c72505722f142b2400b96e20a5a004c0470016019402180270d56002442b88650a2e15f429883f700d2185459b86510ca61f046fd86a3010a29dc38181b3050d01a642b8865105e145c2be8531150e01a442082e110da073c4a380db0a2e14c42008b8f04f2029a023c065004e010c00580091082215c43285170afa011c2ae8305122e206443688a31096006c32b8334808f01940048857001621942be85170086009c355853107ee011c30a865102ad011e032800910ae002c432857d0a2e21042988a870582009c330804310da2a3420080a5106e083c054856716fe171425f847d008e2a22054c57d0a2e14c42008a8d11460b8454386eb0b4e02a42f487250eb601243bf87db182201ca052c027014a010a032c0270086002c00480bf018203cc07f806501e903fe06086ab0ca6277c38087c70c2a10a4089841508ce1244369873b0aea2e4c07085b881eb010c01380c1106d03ce3558c79028a04d44f140dd8f1e026205fc8410086009c06086610dd6002c004872710ae219443688370c5e02fc4198bd9105e19c456c834305a201a41298ac701de2a3205fc02700861aac4d3848b02861aac15a89a6814b1aac4854027814a009c0058009017e210442b887310ca15f428b88370a660b8402f85f113c22a545ec82bd08ca20a431d88a90b4a263c2b38b4d00e611dc07f40bf814a002442b800b10ca15f428b887310820c7c01389e105c202fc41785a50a2e159c0538479016e1e5205fc5170afa14cc02f82e110e6278418f854706ea180460688290b260c3c31d80d1103222a45bf856b098e2ffc2d3828f0a5a2aa2053c517017d029643985f1014e009c021800901de029441b80dd10c6069206ec00b10ca210402186bb0aba20a44ba863b057a0aec45480dd02062eec5b340dd8b5a16ac091854d0ef2131c3d18345187d0296053800b10ca210402180270d7603cc419882f014a2dd407a8b67132610fc42580dd105218ec4548103110a1ddc05b8a7915aa30843b4410392f60eca06ec6510d76277c06e85d70e7a16e426d857881eb2dd4052831f0b4616b406e88290c7622a42968975056e0ae427a8af5184e0d54552877881e7010c35d890a81bb1aec1f840a78012215a013c00910ae002c432886d10e617ac4208043014e145c2be89dd080a1c9429980dd106620bc052802681bb012443288410afa145c37582c101b631b44c7856701ba171206dc5a510c902a60ad810901b60ef41db87db04c61dca053c00910ae002c432886d10e621040548c6d014e20cc41780278c5e009c4dd85eb0cda0582053c0a910da21cc2f580a70012215c436884100860bcc2ae83051032078431780ef027e2d9c1fb8549085e195c00d8a22814f02a4439800910ae21b4317895d05822104005886518da17ac0778725130e013c0538837024e083c0aa809502521152053c00b0012215c5b3843f130e013c4328b7510da18bc4ae82c1108231b40218727063e040c40c80f5105203cc0538632820702540814161959a1c9415c8bc50a6a0b246e440a9815221ca094c68f129a22f2054c00910ae21b4317895d0016219442080ef0b5a2dd40938103106620bc336800d13762b442e080a8820720dc0048857001621945ba884100861c9c16081030aba0c1407a8818824f17ac3178b750e4a0af415d8123184e09b427e8779110a03cc56a867a824710fc5dd875704161b6c3eb84a0820721b4317895d001a125c5f283670ece1bcc3b940f5863635c206ec47709f201cc3c387e0817f14cc06e8b7e81730c3c17840a786ce0eca013c95d004d02961f6895a810b1ac433c86770f82385459b40438016001a006c7f30a5a09bc05c400b80161fb4005873f1a72)))) (q (q (ReplayFast.packedGroup 6 0x194c0af88d50622039c0b7816d0ea9039e3a28747074a0f6a02dc05b00a217ec42b80a710ca049c4178b0b127220dc42086f102521cbc1228341020a039c43980ef13c1039e375866118de129c25585c50a62168c28b80e6828b161c4a08280819f025c0f886790cee1abc3c9822509220db406740e7812e15ec248879a80b7014402d80e7014e2194417884110520d6431d872f0b2e16544448681028a21cc45482a1029e212c21c86ef0e821dcc0e385ad0cc624ea0a7c4210ca2146458d4145814e21044448681022617ec37586610b0631bc4e086cd06be1782073c05b00a2029c432882f105237ec51b863b01ce21cc2f88461115205240a2884b08721bbc3a081c502b61dcc0a7415b887216b411189ef103202444464149864a286a0a2c6510289039e35489c1109626dc07140b38b020f2450d405b905e039c0288653014e219442080331272222441b85810d021ed44ef87330dbe15e426d85b90166052402d8d3081cf039c41741558cca11843b440e781ce029a0a7c3930ecd039e0288653027e050c07384210ad221944398529028b240c214890701d610b2073c07b02860e7c18882ad0ca6007c2af8203155a066c0c5818d0a76108c20d8d5d08ce039c19d407b873e0c44329849d13be1ccc196807b1a621854073842308cd050e32986a916c2277c399842308ce039c216413f806620da08ac74f012e10f408a4135873e05bc3ff831316d104ae2a8850d025638e412d8c7502da00742b084df148223843a2855118ea14340958e3904b629a40b68d51003a147c40d400980120cc2072c00901c904a60048b2680b7002402d412780120872091c00908b1046e004822c815b002405641198012115a08bc0090e91044e004874a8207002440b40f98d420f02068c571014a122c4c440c18012030443540a98e8a040a028c86d001202a4028800901a202a443c882f10ca210401989390ffa20dc2c080970af215d4249849101f20104059814903e2177207cc00910f200cc513883681a3002405480a70c5e17a459a882f0066219441b8a370d4a1d9c07c84590c0e1cb40ce80d081f31dbc3fd876b0c5e17a4375866101ea147407140f58e4a233436580b680771ab401d40ed892215ea071c097075a10b2054c5bd004a149c05380a910f620bc43b85e917221a544d78bc718c61cb41e2819d021a1c2c16a40a98012029c05480e3105e210401987fd106e03b404b874f0aea35442da82a3008103b631788890d3e17a459a81d9146a01543b587af0c5e17a428e8b8f0e4a02dc21f89a304da0732071c0a7015200943a282ad01da20bc07a80e3109600cc41b86310e9e025c36680f881eb20bc07680a9014e0094019883701ea20642f4862f055a1d140ec851d171e23342a584fd062210e4034884b1aa214f2081cde907ce142c4c440ff86a630ca07cc5750af217542da848b029d03d63a2849f0ffe3572076c0a70b7a0094293862f105e274443940e38aa214f471c8d50815320bc07680a714ea16f40128527172220a42f481a317ea318c071884106b224e41f582cf017a15443918b251096231c05440e39052068c631887704be1a0453a8033106e198429380e301ea1d3c32e80f881c7068c63185e915f22fd45c8851d146a1c943b380e30fea231c36e40f98e8a354438987150a0a170a07ac7450e9e31d409585b5115e0102076c0a70b7a009429380ed105d03ce3b384750ef6313a076ca6710ce29d45e789d11049038e2f4827303aa084a06dc69b0b161caa06cca670e59034616286630e49033e07680408183286c42f40bd8216043416b40b582da0052042c745062605bc2a98b5f0e8e103c0204027821a181c1e2824116490096012802700e30024028402790ae21b40128027105e029c43b888b1081009e4368027004a20bc042807110d90216417810f05fe20642ab816f023223bc00d83e90122017c28a88610a6a10bc1fb84690a02141c02082470062046c17d407190f602140534027804e20ba012c85710da01c405a882f014e219405d85e9004902ee2c882c3180d02d642b886d016a20ba054c62f0e4a2e3c15c80290ece1f843a884fb07f610cc227407190ae01c4436409781d629040714071905e025c013cbdb00e217a45ed80270a2a2e3a038c0091bde212420885e900e1025e4178097015202d6053862f010902a6419810f069a151411983cb10a9029e0048878812f20bc0048879103218bc17f80858cda17a4013cb910de210c43b38acd004d01fe3048d49048603e2021c57109260aba00ac36d0085002600a8931001101a60b483a707b5010e31e83d8804b03bc39240158012010c43b8865002a0dfc01285fb00d2215c03f88290c96201402f8b3b0e76143c439879f11ba26a41f0891b0522163c54780fd09d22a5a041c31902d6020c067407f804a00240b1801480d3009423d8014804b002400a837f0086258c012405784a229dc07440158086005402b8dfb0182015c0218dfb017a1f04417800906de0054432806910ae145c2be8acf0a6220641fb82490c3a05ac46e406980ae010c6fd80bd0f82081c004836f002a0364439879f12c62ce202bc015105e010c0348057018220dc07780971ac621ca02bc0f300ae0f0a034c04310ca20bc00a80691096195402b88570a2e15f449f881900360cd202bc05700fd) (q (ReplayFast.packedGroup 6 0x421e83a5061629ec520807a80af0004185868b10e629ec038886514821a940a48077117224a46f9803112d6183c02b407780ee000203dc2ab00ef122c3988b9480df002460585e51811018628b85871812083c031867a80a300042548745061601a43408a67008f354438c4025800206dc0d6869080171cbc2c0886480130b04000c025001200040538833105e21dc420888b0c6a0d643978bf111121a6c01a800b10ae166c3b581d5013202dc54782f480170004419800910ee210441780a706b218d43978bf111121a6c01a800b14660d7405e82b9052a0a342e6400b80022104417800910ee18d441980a706b21cbc5f888890d3600d40ea852700a216f43b58b25016e14745cb800b00be0114490807a806b213409281070ed100ce359848b087a1ef2011c6b3004500561b58a3c8003029c417806f0c6a00040128009021e0bf417f8033027e206428e801510da05d41e1884b0872271c4dc8bf1146a231c58985b101220f940df85f3038a189c36686d70a26011c01a40158c6a005201ac19510ad00ce00082ff021e0094004813f103200cc0308175078500ce000806f0c6a21b400ac5e90bf1000641780c900de009400a83af0b7a0c7c51a863501b62fc41cf851d0ed21d9c3b587c90ef61f5400088290066075454780b70eae278410a8035073601dc2d788850516072413840778c6a271c4638885051603c201ac51d006a16c406b8b4a80671b342b7870f14fe16c44fd89c70dca087c42588570aa20562000ca3517e218d406d80510ede1e9c3b587690a3a17ec0ec807703aa02dc0058001035200cc1698819008a05d403dc9b9109501de366856f0e1e16c44e386e51096235442b4015811e20a40378bf10c6a032402885fb004a0e7c00a885701de1bc4499807b0ece00a43b587d300ee2a3c0ea80b70eae0ff4579850f05a210343948993149a04c406f40778d9a15bc3878b1f023e01da047c02500de014406481d917e218d42fd839f002a215c499808f03aa10dc04cc76f0ed61e9c05b89750bea0ff40d482d2811f1b342b78b1f014900561cf8025001223541e1884b01a2005421c85a30d9a2c3203dcbf112661bc43b44077887a0102037c00910ed018618e816f03622efc1b6807680671dbc3b587a7035201843ab4025801201c200ac39f13f6087c00a86b30846122c25784ba802b04842164009905e00cc00a810f106601bc3a282ad05e600940af8009073e09da012c01505fe043c419806f004a204429385e90c5e0bfc08182f30e8a043c15680690b7a00244e882cb073e204c3408d51015101be3a282ad10aa05bc1d2809f0a0a194c01285530bcd00ce417801505fe20640198015021e20cc03d808f002a0bcc419810f006601bc03d855901321aa432982ad073e19bc6a8809d02ca125406681ed0c2d0266019806f002a20cc087807b01cd01be00a8833021e00cc03d806f011f029c432885701de21cc05d89e080df043c329807b0dd6029c42b8099028a01bc5b0407b80f60262019c015021e0bfc41980250066023c40c403397b621b40538865109617a401989b7059620dc0718122811f195c18a40858d52354438b405b887203da01cc0130165005600a8051010a016c053882f0bf61bac420884b06b2147431c84390e5e1cb42c5858d118e24ec2d8808f0eee221401c87730ed21fec150835f01e9023e1ac86f304da0d7c637405b810a005402d8051105e235449180a6810b041400a805b0b7a01443758745105e1474042811f050620a431d80af1096008421c88c71372024407b8819026a023a057c51d014e143432888d510ae161c4c1893f07ee206413380d50699021628e80a701d6212c31c88c7137224ec04885b1015e215c2c389790b92017c0b78085062606ba057c84b087216f437580cf015e206441480f78d8e004c0e481e70c4d03ae05388d510ae161c2e480a711aa215c2c386510a1a0d34042856109be1d62057c74502be050c1568d5d01d605b45c580ae81d7057c48380310372067a057c2ad0ca6057c3a2804108ce141452880ae819f1d1409a4099827e029a042c74502be357424f406f883e10546ae842d031e03ac0fc86de802b0414042805b0b7a01442fd8857014e20bc00a884106b203bc2df89390e5a166c03788730be21a4c5f782a113c21e343d287e7056e0ae405b843f16ce153409880990b6603dc466863b035101be34085fb0dd6198421e87bd148a31bc2458493008208c465585b700620e5431b82ae802b215c2de85fb019e21cc00a85f1105218ec07789e1056e0ae445488cd00de212c4c987eb026226e2037c0ef014e215c2de844904b620642e4806f11ca16646268a970fd62db2052c43d008216dc05240c5944e01042db8167013a052a047c39f0e8a05bc189888d16be031404783d6819f1aa421e863d019e1d3c6a841058192029a073c6530d5204ec5b04085810a016c02888d50a4e16f4053882f1082212c1ac86390e5e00cc4448837095a045443986f30dde1a4c5928a330fe21c8c3f9852c816b18ec31c8820810b029c02d805101ce032446a80210e8a04143a78041054a02d4042839f0e8a241c093850b084609fc50e8542824f35740188217050d041628285b5015e15c4483848309b9039e02d80e700a10056156815f0e8a3574142890702da1d1c00a40e7855a) (ReplayFast.packedGroup 6 0x215c0bc8dd480cb00044b587cf068222e4307872d0d021f14091400f90ca000411a800b05e621b441b85e90c5e2bf459a8065001e206407780e510ae3754107870712f10196000800903b20ebc051809b0612212c3e1896f0ed1003e000800f0abe01943be400f800224a41568657083a150c29d80b105b609f40fe845b03a2003c24383f481630004494841d0a8602fc3e540ab92520002054c64310dd024642b854903c5021668689788103161c34e872a80eb0a0442940458872231c02240598002194c5e4404d9b420002022c54b01ed00e6140880a806b1bbc4548038804720b40004019966a0d8a005c0a700020064011800b106e210403888770692238c06d858d0b0e215c5788075105a1d9c40c8081118e1dca005c0230032002c41b8841006a34ac42b403580020d2437585fb067e20a431d88e30b02162c2c68865197220b446a88191096004c040803518de1da437986ef110900d6147824303d1008e00c800b004620dc420807110ee0d242de863511c632e457880750d3600d40ea804510ae03bc2cd834b0f221dec3ad81870e4217d4194832f0ea204bc0268b1518a21faa022c8770d361a0403885bd0a4e2354592884b01fa0d7421c80590dea289201bc0010c5618ec31a8c41104d008e00c800b008a02a441b88410692215c2de802310e617c407789750e5a0aec4a182a10ee21f9c3ad843f16ce153409885b3006e133446686290c760732040c3991951008e00088410692215c37585fb0cc2245c01180ef105202d4425872d11c626e4256859b012231bc655828f04860e540f28d09038a02e440c404198820002011c0010a1a1944354802316c21a1c0618617082a00c40da8705087a03840208081010902a60228019013b0a7c41b405d923a0002022c0010dd6002c02285bd11aa20b442588190c7210e419f88290026088c22980f7098a130c58640458032002c000883710820d24432833f105218ec471859719721f3402288731152055444284410b561b6458640458d0221942cb85951082044c37585fb0cc2160c63789c10d9a332c42585c1162d0066053800b106e0064022805d0133215c03bcc0b068200042c389911919017602e807100b700041858a7b00b60cca02ec8771bca21cc3cf872b0e5a2ce41c785f10646158c39240458002006402e88570a2e161c0058235105218ec37588370bf602a42de80771096260c4bc843907f22c4c4638a2f149a16c402280f701b901760058019013e219404e81568033000404c8877106e2bc431a80710b7a002c02e8857128624cc1a587690fce02ac2248439132629341e18131005a1c3c2d988b9003219d432f89248157002c04c805d10ae01c443b8635106e250c57889330ed603bc3e885bd015600b46f2879f0dee02be2d480d2815700042fd88b9066637cc64681b500be1c1428783df08190176000807111aa01741e1802d06650266000800b046a20a437588370bf6020c0548099095203bc64d884a8153000442b830b01ca1cbc395834106a60d4464682dd0c02017c0c985370a6612ac0a9871f0ece31bc0c481408107020c030405b884600bc359804b00b100b6016805b091602a45df86e6815300f42da8cd30af5016600081bd00b2187203bc00109520c2c11a865100d2007403b802d06fa30ac1558415074a110c235409f80021d1418584a914f6241c1998423180a150c25d800f090218741d282db07ae0f540b485c2813b00041858a7b0ae50266047807680230184008405d800205b41be8089023a150c65d805c811f00043a2830b005a05b41558747074901de000823500d2007403b865109521d144838333066e08bc20f82a50d7e12ec26c86e881070004254830b14f6241c1998423180a12ec406854280f70004041800106660c2c02d848b0e6235d2008c65100d2156c00e8509000201a400e8651061622e41998df31856105423884d30022185203bc001061619440bb868716c210a401884151172298a034c00106161944106406180020c2c53d89070666108c4e0877c80b700bc5df848b1a7900ae0158a5a808f0b7400040118e1a03a2005c0a7008e20dc43688410bd218bc1a488e3078a0e2c65c8959166a002c0778857041e166c46680f90ece1fdc3658140801721b4023862f0bd22cd441b88410692256437f838b11c60f14005801100aa1474463858d0ff61c9410786cb0ece0af43a84011800216f42938837108232e4340838b10ee17a459a83c5164a20b421e80fd0fe2042c083835d10320e5405880ab05120044048805b109610e400988fb1052071446c405b800220b402b850d0aa2012c51f8b9b17621c0c08d400b800221b431785e9166a32e447183c5069221940058afd0f9a03e43b3878b00b62c446398819164610ec21c884a80b71e442f483971656221422088cd11f6153c3918663009a016a023c047014d016e0c1832e80af00042a8837a808f21b400488370bd218bc59a804701de215c10787250862250c15e8767178a233422a87d50eb6297c0308c52808f000431785e906161a2c439805700ee011c43b869518c6148c396404780020c2c53d87450952186452088190a96231c02d8069008d016e000861910321d1437585bd055a20a4095805b109501de00085bd06161a2c4398527166a01dc43b89af0d2a0f1416a872c80ef))) (q (q (ReplayFast.packedGroup 6 0xa43b587d90f0611b402640c7802a005c003407f8c5a1d7a004c00900fd031600487ac800319d400040c38f96000205fc785000102f648b8000817730bc00040b99892000205bc37b000102d6333800081670b9400040b197ce0002056c81d000102a66468000814332ec000408b8116000204ecdf1000101e603c800081370024594409988ca0002048c00906c5023e1b8800081131df4000408796de0002042c37300010206642800080fb002415f407794f6000203aca01000101ce489800080d70c2c000406981120002032c2e30001016616f8000809b0024039404b86d2000201fc1b5000100de0dd8000805b0c5c000402b861a000200cc30f0001005e05380010dd6028c01580370056005c02c8019016a212c41480010046215c2de800b0f0a00cc4398993149a22a4377859c8057000400580170f0a1af40158001061e215c07280850e5d00ae000848f12d5006e11080008033005c005800108521e1200bc0a70032005c00d80230121006e00d801904d2005c005802b022a2ba200cc02d0dd6028c0058019007e0002016c00b005a005c00d801514ea21b4414884110ae03bc667823b0bd22cc4014876f119a1f643db804b012e03142da80ec809721b459885e900160c7c533887310de181c4548803032e313a00bc6eb0146005c00c801b0096000404387cf12d6183c1a0872d0d02299c21a8542802f1bac00d804b04d2013400a80a310da20a4420855d002d013600d802b8002021c005830f12d61fe41a0802b01b1012e00d80150dd6028c4368a75105221042ae802d002f219435280e510ae04a45e0872f199e03e43b387630fba005c3018197159a14c201fc96b0a820dca016c43b0001006e053800100361bac051802d006f20b400c402d805a0054089801b0dd6028c00c800100161f3c4b5834106e61cb401f872f0d0216040fa86cd00f900b6000801b08761bac010c0a30031006e053800100160084416801b022a152443680a91095006e0008021105a006c32b85570a1a151423883ef071a29a42b8402b8002025c01540218042002c0168926805f00040d681aa805b0004043896b073a0dcc01d85430746105c36f402b844e281c1b986ad0f890086000843b10ae0024051886d01ca03bc09484370d4217f44bc823b0ed601246524015814e00040058369002a30bc26b80710002002c21580a30dd6006400a800b00d2000414e831906d20b7c50a802f00f2106424383f5031e08ac22240158002002c00a84d7004100560538001002a026c005842b10ae0ebc051802b00ea161c28b800b063e26bc298884508060204037402b8002005404d8847001610ac574800b004205bc000836905f60292010c071002b0054053401f8002002c1b4809711fd00661408856802b0004005801f063210ac1b483af073e135c53a8019002a285c62d40198012002c18f8a671756219c3968851078a043400c401f8002002c2158369063217dc42b86eb0146029c14088ff012e299c4b38864801f0004670872c8017002c00f855d003e002c1258001003e008400781bb08ca02b402f88750c39003e01081d9001e012c41b40218002007c007882d000d007e005801f00f6029c032802b0042007c007804d106e20a442b8877006e0d2c0358077005901ae2b78873151e07542f8814080570004015833280cb01342de8021003e003c005883710ae191428a80a7105221b443b89430266318c2f48b310d2a077c466805b81a61bf2010c01f001601ec00f800b05e60194010804d000205bc4d5401f814e000402d801f0cea22e40268173001e026401683c280b7007c026800f11aa016c1e1401f83b2003c41b801f0097215c05380090a2a21ec21b886d10ee318c2f4823b166a040200fc0a70002003c494804d00160bcc53d802f0096196441b808f003e031c310849b10320f0c436884b10ee01ac3188af10dae1b5407f854b0ee901ae0008929091615c40b8806b0ba621c2047c001013620b409b404d801e01c201fc001096a1df2007c00f00161574007800b0496000404e81d9011e1bac00582f30146032c0268bdb0b7a21b442580ef10ae10e452685e912762334136803e813b0004005800f011e20b4125408f8016003c2ae80a7013a023c0078001014221946be896a811f023c04ec00f01390286125800a811f0004007800b067e092c000843b12d61f3c08c81b7042200c2007c00f014d01960a38000801f0194005807b0002003c25487450c3205bc047884b0bfe215a047c25b001d01ae2da80fa80cb000411a82ad001e002c0288065011e20dc62a8001046a21b425482f3014229ec2a8884b0c62000440c823510da147415686cd1bd2290443986d90db610e42f4872500d60aec443854c811f000411a800f055a014404d861910da212c49a885680cb003c0008235055a0144254874501620194396834104ea02cc311406580022f843a28065096628243118365074901960478064816716d41d240b1800208d415680510b7a149c494849b0e561cb416a8351048233cc41a407b90520c1c40c4065800222e4175400f801e0194030801103810196000800f046a018643284f310d9003e000800b05e6003c414830710320194030806901de039442b80210ab201ec57f897080cb219441b882915fa002c183881910da01942f48b3101de) (ReplayFast.packedGroup 6 0x215c1e188d500e100160048003002a002c00780071082206443b85bd000a1474463854b15de30d406d8c3b0ece1da43b587730e1e072c0ea80f10eae024c4dc40058066021400240098032004c00a85270012000c40c887301de210466788c3003a005c61c801a803b22a437988290682000200dc00b002a20640018151012a04bc62683b7130e309c526805f068216b4217884b0132028403288650ca214342c98267082a1b7a00cc003017a1984009852700121bac0058841199e00642de81150052161c3288c990f01006600a8819000617ec43280e51baa057439584ab199631ba00bc773110a0a84395872d0b321bb2009c8570016000c00d801900121bac00a8819105221cc42088c30026219446a884b0872088c07b4013918622a4005831f02ba11846658017002610e409c82230ee9005e00e85ad0a5a005a00ec9ed12ed006e01b865300ba0bbc4838069010d006642b80030d5202f400486eb0016270400c801b0b7a00a200dc6a91382070200cc097022a00ec089858300360eac6a840098012149c008c00b0096005417480a88013002c00180750032215c0418009013e004441488651096004c09c803510e50066001800f801601d4006c00b0032012c00a809d00d60e7c47f83ff187a0bc2004c0151031000e00180a6800b10f40ed80a480070024533800d18aa0034004886714ce001400a800b063e149c007886d003a1cac39686070b1616341a0835b03261dac03286050fa2017c414881910e6065c4548acb01e61b8c001804f192e102a006c00910ce299c0028015001a007c033801d0e561cb41ad810d10ae20a440c880910e603bc2cc88a90a5e23343b48c4d1109007e004800d075e008442b400d801600244338a67063e149c007872b0e5a043400e835b10da181430383c5004e0fdc3b5876f0b7a02243e8800d0892065c205800300fa054a00ec83b10ce299c005831f0e561cb459a83c5021a0242004c009002a007440c8005001e019c420854b105221b457d8877052a2cc465780db0e1e2e843b44009802a007440c80050012215c28a8437003e210400385bd105221b457d8877166230dc05789ce803f0074038800b00320292004c01d000a002c2938009000e16f44368afb0bd21cb4013872a803b007400f8015000a215c414886d103201ec2c3898312f217a4204840100da018c0d0860715f230e446380f91109007e0058115003e001400a8067003a215c414886d1032219442080e51baa25e466785e916ea1eec497897508020124319401d8016003c00280230dd6005403380610b7a007401485510a1a02dc01282270d5a2904042811104021c242f34029802a20a440c8045109500962a8850d016e33dc6a8813d09c1008e01d8097010a0cf419c860f05ce011a007c00500160026025818f0c1e0272002c00510ce299c00481d90e5a2eac42b810d004216641ad80ef10da181c0518724800b002400288570046161c007402395f61caa007c00b005e00ac2c8804310ca168c05289870752074c4fe4005801e002433086eb10ae009400a800b063e210428e85871812302c01c8ccf06b614c439580630956320463780290eba001458985fd0fb21e5c35a84cb00450096004800f002a1bac42b800b022a03bc4368819108203944328dd50a6626145e0823b11461c1c2f788cd0259008e23e8052801f00241d788570042002c00c800910ae0ebc007801f014a01c2007c587001e1caa010c86714ce002c18f872b0b3616643968091166a21b200cc3a1044a02c2007c5170b0e002c18f872f0a620914255806e801b1cac396810d0a4e005459a80c50c0e2e143b5809b0abe1f4400284490815002600680090056219c007886c801b00340048019022e1cac3968341004216044328015001600ac01780ad00b2015c03480c30062105c24483f5088a00f453584ff1a6a178a010c00b005600bc0568059008601a40618a430062105c2448a6b07ea16e402b844480330064005808f001200ac010872d0682016403480c3148200c420b848906550086010872d03260d040234021917a0302006c00b005a01dc045804b002a0e7c47f8c3d188607ac1ea83d31422176c012400995ca2bec00a80090046092a004c02100462104533800b0cc2149c0ec8015063e21b440c851d0d421a7c2f48055118e152c39287fb001a1b2c3f880f90ed6002444287d1081610e4136402394ce002c0478681002a012c01682ad016602ac05a80c3082e122415383f5115a23fc02884248043299c57d80198016005408a808f0076025c04280ab00620ce4034808c802b005405340178fe21dd200ac0c910ae00540108c9e802b002c00a80c90042006405f88570e5a0d040238059007e01e420c848707ea03542b840158192008c0268021018e16f400a8857002e21b44208829026601fa011c023004202ea011c017018e008c0ec804d004216f400a88570e5a2f8c05c886d108204cc316835b0762016a05cc015009a24cc010872d17c61454005831f0b5221b4420800d0bd2318c24b8975014705fc04d4017802e21da026c017014621ea010c0c90172002c05f849b01960084342869d10ae161c28e804d0e5d032e00580b9017e031c00b80331bc9032601180c68173005c57d40a397be02e405140bb941202ea051c6351825013605185330212)) (q (ReplayFast.packedGroup 2 0xe00180010c560102001c4d50003029c0008005002a00441254001800a000c00382f3000600540058067006e0004040834108462412003c00b05e60054025807500e60e7c47f818f001a30f413d818c800b00240038005086e14541e18de500e221dc3cf84490dee16a42de8cbd01a5001e0048003000a) (ReplayFast.packedGroup 0 0x1814d0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434321 : (runProg 6 (evenMask 217) (s2434321,get4 s2434321 0) p2434321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h43 h44 h51 h58 h61 h63 h64 h91 h110 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u60 := (R (R (R Z4166 u63 63) u124 124) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2434321 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1001,Z1701,Z2551⟩,⟨Z457,(R u71 Z1153 71),Z1879,Z2753⟩,⟨(R u6 Z642 6),Z1392,Z2042,Z2888⟩,⟨(R u1 Z802 1),Z1522,Z2332,Z3413⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4036,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1041,Z1733,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨(R (R Z522 u67 67) u107 107),Z1194,(R u6 Z1915 6),Z2771⟩,⟨(R u7 Z688 7),Z1429,(R u57 (R u43 Z2080 43) 57),(R u57 Z2927 57)⟩,⟨Z858,Z1562,Z2354,Z3488⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4101 u63 63) u127 127),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1074 6),(R u51 (R u43 Z1763 43) 51),Z2660⟩,⟨Z569,Z1269,(R u7 Z1965 7),Z2793⟩,⟨(R u71 Z726 71),Z1481,(R (R Z2167 u105 105) u122 122),Z3305⟩,⟨(R Z894 u66 66),Z1616,Z2439,Z3560⟩⟩,⟨⟨⟨Z424,Z4143,Z424,Z424⟩,(R u7 Z1116 7),Z1839,Z2700⟩,⟨Z607,(R (R Z1319 u89 89) u122 122),(R u71 Z2003 71),Z2836⟩,⟨(R Z761 u8 8),Z1500,Z2276,Z3351⟩,⟨Z963,(R u1 Z1644 1),(R Z2484 u110 110),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1013,Z1710,(R (R Z2565 u58 58) u178 178)⟩,⟨Z466,Z1163,Z1884,Z2757⟩,⟨(R u6 Z650 6),(R Z1396 u27 27),Z2049,Z2896⟩,⟨(R Z814 u145 145),Z1528,Z2336,Z3422⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4047 u63 63) u127 127),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1051 u69 69),(R Z1743 u66 66),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨Z538,Z1202,(R u6 Z1923 6),Z2780⟩,⟨(R u7 Z697 7),(R (R Z1450 u61 61) u157 157),Z2122,Z3178⟩,⟨(R Z868 u2 2),(R u91 Z1571 91),Z2386,Z3498⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4111,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1086 70),Z1799,(R u60 Z2664 60)⟩,⟨Z576,Z1277,(R u7 Z1974 7),Z2802⟩,⟨(R u71 Z732 71),Z1485,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R (R Z3312 u124 124) u127 127)⟩,⟨(R u51 Z905 51),Z1626,(R (R Z2459 u64 64) u176 176),Z3608⟩⟩,⟨⟨⟨Z431,Z4149,Z431,Z431⟩,(R u7 Z1124 7),Z1847,(R (R Z2721 u61 61) u181 181)⟩,⟨Z613,(R u123 (R u91 Z1357 91) 123),Z2013,(R (R Z2858 u115 115) u127 127)⟩,⟨Z775,Z1508,(R (R Z2299 u61 61) u173 173),Z3373⟩,⟨(R Z977 u148 148),(R u1 Z1655 1),(R u57 (R u51 Z2490 51) 57),Z3756⟩⟩⟩,⟨⟨⟨⟨Z141,Z4025,Z141,Z141⟩,(R Z1027 u5 5),Z1720,Z2583⟩,⟨Z474,Z1176,Z1892,Z2761⟩,⟨(R u70 Z661 70),(R u91 Z1406 91),(R Z2060 u72 72),Z2903⟩,⟨(R (R Z840 u89 89) u113 113),Z1532,Z2341,Z3441⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4079,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1057,(R u43 Z1748 43),(R u51 Z2650 51)⟩,⟨(R (R Z553 u44 44) u140 140),(R Z1212 u72 72),(R u70 Z1938 70),Z2784⟩,⟨(R u7 Z704 7),Z1457,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z876,Z1598,(R u43 Z2395 43),Z3517⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4116,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1095 70),(R (R Z1823 u44 44) u164 164),Z2685⟩,⟨Z580,(R (R Z1292 u58 58) u154 154),(R u71 Z1988 71),Z2809⟩,⟨Z745,Z1490,Z2260,Z3318⟩,⟨(R u91 Z926 91),Z1633,Z2467,Z3635⟩⟩,⟨⟨⟨Z440,Z4160,Z440,Z440⟩,(R Z1132 u151 151),Z1851,(R (R Z2726 u61 61) u181 181)⟩,⟨Z622,(R u91 (R Z1369 u89 89) 91),Z2023,Z2869⟩,⟨(R Z786 u72 72),Z1512,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3380⟩,⟨Z984,(R u65 Z1673 65),(R u57 (R u51 Z2499 51) 57),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z4031 u63 63) u127 127),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1034,Z1725,(R Z2590 u113 113)⟩,⟨(R (R Z495 u3 3) u27 27),(R Z1186 u8 8),(R Z1904 u69 69),Z2766⟩,⟨(R u70 Z673 70),Z1413,(R u57 Z2072 57),Z2909⟩,⟨Z850,Z1537,Z2346,Z3469⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4091,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1067 6),(R u51 (R u43 Z1754 43) 51),(R u60 (R u51 Z2655 51) 60)⟩,⟨Z564,(R u57 Z1226 57),(R u70 Z1950 70),Z2788⟩,⟨(R u71 Z717 71),(R (R Z1477 u89 89) u125 125),Z2158,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z884,(R (R Z1611 u64 64) u160 160),(R (R Z2433 u107 107) u127 127),Z3545⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4132,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1102 70),Z1833,(R (R Z2694 u115 115) u124 124)⟩,⟨Z596,Z1307,(R u71 Z1997 71),(R u51 Z2818 51)⟩,⟨Z752,Z1494,(R (R Z2270 u107 107) u124 124),Z3323⟩,⟨Z951,Z1637,Z2478,Z3670⟩⟩,⟨⟨⟨Z450,(R (R Z4167 u63 63) u127 127),Z450,Z450⟩,(R u71 Z1146 71),Z1869,(R (R Z2748 u113 113) u125 125)⟩,⟨(R Z630 u69 69),(R u60 Z1388 60),(R Z2034 u8 8),(R (R Z2881 u64 64) u184 184)⟩,⟨Z792,Z1517,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3386⟩,⟨Z995,Z1695,(R u57 Z2506 57),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4015,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1002,Z1704,Z2560⟩,⟨Z459,(R u71 Z1155 71),Z1880,Z2754⟩,⟨(R u6 Z644 6),(R u60 Z1393 60),Z2043,Z2890⟩,⟨(R u1 Z804 1),Z1523,Z2333,Z3415⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4041,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1043,Z1736,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨Z527,Z1196,(R u6 Z1918 6),Z2776⟩,⟨(R u7 Z691 7),Z1433,(R u57 Z2081 57),(R u57 Z2928 57)⟩,⟨Z860,Z1563,Z2382,Z3489⟩⟩,⟨⟨⟨Z368,Z4105,Z368,Z368⟩,(R u6 Z1076 6),Z1773,(R u60 Z2661 60)⟩,⟨Z572,Z1272,(R u7 Z1967 7),Z2794⟩,⟨(R u71 Z727 71),Z1482,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3306⟩,⟨(R Z896 u66 66),Z1617,Z2450,Z3582⟩⟩,⟨⟨⟨Z425,Z4145,Z425,Z425⟩,(R u7 Z1118 7),Z1841,Z2704⟩,⟨Z609,(R (R Z1320 u89 89) u122 122),(R u71 Z2004 71),(R (R Z2853 u115 115) u127 127)⟩,⟨Z768,Z1502,Z2281,Z3352⟩,⟨Z964,(R u1 Z1647 1),(R Z2485 u110 110),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R Z1715 u2 2),(R (R Z2567 u58 58) u178 178)⟩,⟨(R Z468 u66 66),Z1170,Z1886,Z2758⟩,⟨(R u6 Z651 6),(R u91 Z1402 91),Z2051,Z2900⟩,⟨(R u65 Z821 65),Z1529,Z2337,Z3424⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4049,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1053 u69 69),(R Z1744 u66 66),Z2647⟩,⟨(R (R Z550 u44 44) u140 140),Z1204,(R u6 Z1924 6),Z2781⟩,⟨(R u7 Z700 7),(R (R Z1451 u61 61) u157 157),Z2124,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z872,(R u91 Z1572 91),(R u43 Z2387 43),Z3500⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z4112 u63 63) u127 127),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1089 70),Z1800,(R u60 Z2665 60)⟩,⟨Z577,Z1280,(R u7 Z1976 7),Z2803⟩,⟨Z735,Z1486,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R (R Z3313 u124 124) u127 127)⟩,⟨(R u51 Z911 51),Z1627,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3611⟩⟩,⟨⟨⟨Z433,Z4151,Z433,Z433⟩,(R u7 Z1127 7),Z1848,(R (R Z2722 u61 61) u181 181)⟩,⟨Z616,(R u91 Z1365 91),Z2017,Z2859⟩,⟨Z777,Z1509,(R (R Z2301 u61 61) u173 173),Z3375⟩,⟨Z978,(R u1 Z1656 1),(R u57 Z2493 57),Z3757⟩⟩⟩,⟨⟨⟨⟨Z161,Z4027,Z161,Z161⟩,(R Z1028 u5 5),Z1721,Z2586⟩,⟨(R u43 Z478 43),Z1178,Z1895,Z2762⟩,⟨(R u70 Z664 70),(R u91 Z1407 91),(R Z2061 u72 72),Z2906⟩,⟨Z845,Z1533,Z2342,Z3443⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4082,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1060 6),(R u51 Z1749 51),(R u51 Z2651 51)⟩,⟨Z554,(R Z1213 u72 72),(R u70 Z1941 70),Z2785⟩,⟨(R u7 Z706 7),Z1462,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z878,Z1601,(R Z2406 u63 63),Z3519⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4119,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1097 70),(R (R Z1824 u44 44) u164 164),Z2686⟩,⟨Z583,(R (R Z1293 u58 58) u154 154),(R u71 Z1991 71),Z2810⟩,⟨Z746,Z1491,Z2262,Z3319⟩,⟨(R u91 Z929 91),Z1634,Z2468,Z3641⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4161 u63 63) u127 127),(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1139 71),Z1852,Z2736⟩,⟨Z625,Z1375,Z2025,Z2871⟩,⟨(R Z787 u72 72),Z1513,(R (R Z2324 u105 105) u110 110),Z3382⟩,⟨Z986,(R u65 Z1679 65),(R u57 (R u51 Z2502 51) 57),Z3817⟩⟩⟩,⟨⟨⟨⟨Z187,Z4032,Z187,Z187⟩,Z1035,Z1727,(R (R Z2591 u113 113) u122 122)⟩,⟨(R u91 Z503 91),(R Z1187 u8 8),Z1905,Z2767⟩,⟨(R u70 Z676 70),Z1415,(R u57 Z2074 57),Z2910⟩,⟨Z852,(R (R Z1557 u27 27) u63 63),Z2348,Z3470⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4095,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1069 6),(R u43 Z1757 43),(R u60 (R u51 Z2656 51) 60)⟩,⟨Z565,(R u57 Z1234 57),(R Z1952 u110 110),Z2790⟩,⟨(R u71 Z720 71),(R Z1478 u125 125),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z886,(R (R Z1612 u64 64) u160 160),(R (R Z2434 u107 107) u127 127),Z3546⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4138,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),Z1834,(R (R Z2695 u115 115) u124 124)⟩,⟨Z599,Z1312,(R u71 Z1999 71),(R u51 Z2819 51)⟩,⟨Z755,Z1496,(R (R Z2272 u107 107) u124 124),Z3325⟩,⟨Z952,Z1638,Z2480,Z3689⟩⟩,⟨⟨Z451,(R u71 Z1148 71),(R Z1874 u5 5),(R Z2750 u125 125)⟩,⟨(R Z632 u69 69),Z1389,(R Z2035 u8 8),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u1 Z795 1),Z1518,(R (R Z2328 u105 105) u125 125),Z3388⟩,⟨Z998,Z1696,Z2541,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4018,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1003,Z1705,(R (R Z2562 u58 58) u178 178)⟩,⟨Z460,(R u71 Z1156 71),Z1881,Z2755⟩,⟨(R u6 Z647 6),(R u60 Z1394 60),Z2045,Z2891⟩,⟨(R u1 Z806 1),Z1525,Z2334,Z3417⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4043,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1045,(R Z1741 u66 66),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨Z529,Z1198,(R u6 Z1920 6),Z2777⟩,⟨(R u7 Z694 7),Z1434,(R u57 Z2083 57),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z863,(R u91 Z1565 91),(R u43 Z2383 43),Z3491⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4106,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),(R (R (R Z1797 u67 67) u107 107) u115 115),(R u60 Z2662 60)⟩,⟨Z574,Z1274,(R u7 Z1968 7),Z2796⟩,⟨(R u71 Z729 71),Z1483,(R (R Z2169 u110 110) u122 122),Z3310⟩,⟨Z898,Z1623,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3601⟩⟩,⟨⟨⟨Z427,(R (R Z4146 u63 63) u127 127),Z427,Z427⟩,(R u7 Z1120 7),Z1842,Z2706⟩,⟨Z610,(R Z1321 u122 122),Z2005,(R (R Z2854 u115 115) u127 127)⟩,⟨Z771,Z1505,Z2283,Z3353⟩,⟨(R Z973 u148 148),(R u1 Z1649 1),Z2486,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4023,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1022,(R Z1716 u2 2),Z2579⟩,⟨(R Z469 u66 66),Z1172,Z1889,Z2759⟩,⟨(R u6 Z653 6),(R u91 Z1403 91),Z2054,Z2901⟩,⟨(R u65 Z824 65),Z1530,Z2339,Z3425⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4050,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1054 u69 69),(R Z1745 u66 66),(R u51 Z2648 51)⟩,⟨(R (R Z551 u44 44) u140 140),Z1207,(R u6 Z1925 6),Z2782⟩,⟨(R u7 Z701 7),(R (R Z1452 u61 61) u157 157),Z2126,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z873,(R Z1584 u127 127),(R u43 Z2389 43),Z3501⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4114,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1091 70),Z1812,Z2666⟩,⟨Z578,Z1286,(R u7 Z1977 7),Z2806⟩,⟨Z739,Z1487,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R (R Z3315 u124 124) u127 127)⟩,⟨(R (R Z919 u3 3) u27 27),Z1628,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨Z434,(R (R Z4152 u63 63) u127 127),Z434,Z434⟩,(R u7 Z1129 7),Z1849,(R (R Z2724 u61 61) u181 181)⟩,⟨Z618,(R u123 (R u91 Z1366 91) 123),Z2019,Z2862⟩,⟨Z781,Z1510,(R (R Z2302 u61 61) u173 173),Z3376⟩,⟨Z980,(R Z1661 u161 161),(R u57 Z2496 57),Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4028,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1029 u5 5),Z1722,(R (R Z2588 u113 113) u122 122)⟩,⟨(R u43 Z481 43),Z1181,(R Z1900 u69 69),Z2764⟩,⟨(R u70 Z667 70),(R u91 Z1409 91),(R u57 (R u43 Z2067 43) 57),Z2907⟩,⟨Z847,Z1534,Z2343,Z3445⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4083,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1063 6),(R u43 Z1751 43),(R u60 (R u51 Z2652 51) 60)⟩,⟨Z557,(R u57 Z1223 57),(R u70 Z1944 70),Z2786⟩,⟨(R Z709 u143 143),Z1468,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3199⟩,⟨Z880,(R (R Z1609 u64 64) u160 160),Z2410,Z3521⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4121,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1099 70),(R (R Z1825 u44 44) u164 164),Z2689⟩,⟨Z590,(R (R Z1294 u58 58) u154 154),(R u71 Z1993 71),(R u51 Z2812 51)⟩,⟨Z749,Z1492,Z2264,Z3320⟩,⟨(R u91 Z935 91),Z1635,Z2470,Z3661⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4163,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1142 71),Z1860,Z2742⟩,⟨(R Z627 u69 69),Z1386,Z2028,Z2875⟩,⟨(R Z789 u72 72),Z1514,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3384⟩,⟨Z990,(R (R Z1687 u105 105) u113 113),(R u57 (R u51 Z2503 51) 57),Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4034,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1037,Z1730,(R (R Z2592 u113 113) u122 122)⟩,⟨(R u91 Z506 91),Z1190,(R u6 Z1912 6),Z2768⟩,⟨(R Z682 u110 110),Z1418,(R u57 (R u43 Z2076 43) 57),Z2911⟩,⟨Z854,(R (R Z1560 u27 27) u63 63),Z2351,Z3471⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4097,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1071 6),(R u51 Z1758 51),(R u51 Z2657 51)⟩,⟨Z566,(R u57 Z1235 57),Z1958,Z2791⟩,⟨(R u71 Z721 71),(R (R Z1479 u89 89) u125 125),(R (R Z2165 u105 105) u110 110),(R (R Z3210 u110 110) u122 122)⟩,⟨Z889,(R (R Z1613 u64 64) u160 160),Z2435,Z3547⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z4139 u63 63) u127 127),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1105,Z1836,(R (R Z2697 u115 115) u124 124)⟩,⟨(R Z601 u5 5),(R (R Z1317 u89 89) u122 122),(R u71 Z2000 71),(R Z2830 u63 63)⟩,⟨Z758,Z1497,(R (R Z2273 u107 107) u124 124),Z3327⟩,⟨Z957,Z1639,(R Z2482 u110 110),Z3690⟩⟩,⟨⟨Z453,(R u71 Z1150 71),(R Z1875 u5 5),(R (R Z2751 u113 113) u125 125)⟩,⟨Z633,(R u60 Z1390 60),Z2038,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u1 Z798 1),Z1519,Z2330,Z3390⟩,⟨Z999,Z1698,Z2547,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4019,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1004,Z1707,(R (R Z2563 u58 58) u178 178)⟩,⟨Z463,Z1158,Z1883,Z2756⟩,⟨(R u6 Z648 6),(R u60 Z1395 60),Z2048,Z2892⟩,⟨(R u1 Z811 1),Z1526,Z2335,Z3420⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4044,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1048,(R Z1742 u66 66),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨Z532,Z1200,(R u6 Z1921 6),Z2778⟩,⟨(R u7 Z695 7),Z1440,Z2117,Z3158⟩,⟨(R Z866 u2 2),(R u91 Z1566 91),Z2384,Z3495⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4109,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1079 u150 150),(R (R (R Z1798 u67 67) u107 107) u115 115),Z2663⟩,⟨Z575,Z1275,(R u7 Z1973 7),Z2797⟩,⟨(R u71 Z730 71),Z1484,(R u43 Z2188 43),(R (R Z3311 u124 124) u127 127)⟩,⟨(R u51 Z902 51),Z1625,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩⟩,⟨⟨⟨Z428,Z4148,Z428,Z428⟩,(R u7 Z1122 7),Z1846,Z2707⟩,⟨Z612,(R u123 (R u91 Z1355 91) 123),Z2011,(R (R Z2857 u115 115) u127 127)⟩,⟨Z772,Z1506,(R (R Z2297 u61 61) u173 173),Z3372⟩,⟨(R Z976 u148 148),(R u1 Z1650 1),(R Z2487 u110 110),Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4024,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1025 u5 5),(R Z1718 u2 2),Z2580⟩,⟨(R Z472 u66 66),Z1174,Z1890,Z2760⟩,⟨(R Z656 u142 142),(R u91 Z1404 91),(R Z2059 u72 72),Z2902⟩,⟨(R u65 Z830 65),Z1531,Z2340,Z3427⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4062 u63 63) u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1056 u69 69),Z1746,(R u60 (R u51 Z2649 51) 60)⟩,⟨(R (R Z552 u44 44) u140 140),(R Z1210 u72 72),(R u70 Z1935 70),Z2783⟩,⟨(R u7 Z703 7),(R (R Z1453 u61 61) u157 157),Z2135,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z875,Z1587,(R u43 Z2393 43),Z3505⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4115,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1093 70),(R (R Z1820 u44 44) u164 164),(R u60 Z2667 60)⟩,⟨Z579,(R (R Z1291 u58 58) u154 154),(R u7 Z1978 7),(R u51 Z2807 51)⟩,⟨Z743,Z1488,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3317⟩,⟨Z925,Z1629,Z2466,Z3632⟩⟩,⟨⟨⟨Z437,Z4158,Z437,Z437⟩,(R u7 Z1130 7),Z1850,(R (R Z2725 u61 61) u181 181)⟩,⟨Z619,(R u123 (R u91 Z1368 91) 123),Z2022,Z2863⟩,⟨Z784,Z1511,Z2317,Z3378⟩,⟨Z981,(R u65 Z1670 65),(R u57 Z2497 57),Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4030,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1032,Z1724,(R (R Z2589 u113 113) u122 122)⟩,⟨(R u43 Z487 43),(R Z1184 u8 8),(R Z1901 u69 69),Z2765⟩,⟨(R u70 Z670 70),Z1412,(R u57 Z2070 57),Z2908⟩,⟨Z849,Z1536,Z2345,Z3446⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z4089 u63 63) u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1065 6),(R u51 Z1752 51),(R u51 Z2654 51)⟩,⟨Z560,(R u57 Z1225 57),(R u70 Z1947 70),Z2787⟩,⟨(R u71 Z714 71),(R (R Z1476 u89 89) u125 125),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z882,(R (R Z1610 u64 64) u160 160),Z2412,Z3524⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4122 u63 63) u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1100 70),Z1828,Z2692⟩,⟨Z593,(R (R Z1295 u58 58) u154 154),(R u71 Z1994 71),(R u51 Z2813 51)⟩,⟨Z751,Z1493,Z2267,Z3321⟩,⟨(R (R Z947 u67 67) u115 115),Z1636,Z2471,Z3665⟩⟩,⟨⟨⟨Z448,(R (R Z4164 u63 63) u127 127),Z448,Z448⟩,(R u71 Z1144 71),Z1866,(R (R Z2747 u113 113) u125 125)⟩,⟨(R Z628 u69 69),Z1387,(R Z2033 u8 8),(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z790 u72 72),Z1516,(R (R Z2326 u110 110) u125 125),Z3385⟩,⟨Z992,Z1693,(R u57 Z2505 57),Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4035,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1039,Z1731,(R u51 Z2613 51)⟩,⟨(R u91 Z512 91),Z1193,(R u6 Z1914 6),Z2770⟩,⟨Z686,Z1428,(R u57 (R u43 Z2078 43) 57),(R u57 Z2926 57)⟩,⟨Z856,(R u91 Z1561 91),Z2353,Z3472⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4098,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1073 6),(R u51 (R u43 Z1760 43) 51),(R u60 Z2658 60)⟩,⟨Z568,(R Z1237 u27 27),(R u7 Z1962 7),Z2792⟩,⟨(R u71 Z723 71),(R (R Z1480 u89 89) u125 125),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3304⟩,⟨(R Z892 u66 66),Z1615,Z2437,Z3550⟩⟩,⟨⟨⟨Z421,Z4140,Z421,Z421⟩,(R u7 Z1113 7),Z1837,(R (R Z2698 u115 115) u124 124)⟩,⟨(R Z602 u5 5),(R (R Z1318 u89 89) u122 122),(R u71 Z2002 71),Z2835⟩,⟨(R Z760 u8 8),Z1499,(R (R Z2274 u107 107) u124 124),Z3328⟩,⟨Z962,Z1640,(R Z2483 u110 110),Z3691⟩⟩,⟨⟨Z454,(R u71 Z1152 71),(R Z1876 u5 5),(R (R Z2752 u113 113) u125 125)⟩,⟨(R u6 Z638 6),(R u60 Z1391 60),Z2039,Z2887⟩,⟨(R u1 Z800 1),Z1520,Z2331,Z3412⟩,⟨Z1000,Z1699,Z2548,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434321 ok2434321)
