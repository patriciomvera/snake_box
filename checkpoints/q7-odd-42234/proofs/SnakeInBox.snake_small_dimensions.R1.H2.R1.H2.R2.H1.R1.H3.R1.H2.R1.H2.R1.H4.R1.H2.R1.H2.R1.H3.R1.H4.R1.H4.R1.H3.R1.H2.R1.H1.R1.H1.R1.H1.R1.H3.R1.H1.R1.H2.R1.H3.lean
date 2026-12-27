import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2476676 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7584194609) (lf 155653) (lf 155653)) (node (lf 55528088969251) (lf 11274616837) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860061) (lf 136904298930391)) (node (node (lf 9961593105864873607174) (lf 3449251) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 792726454291169416) (lf 16644104312) (lf 792726454291169416) (lf 792726454291169416)) (lf 13624729795) (lf 139103322218653)) (node (node (lf 47832447049751) (lf 3391797) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226791) (lf 126455112319016) (lf 12819226791) (lf 12819226791)) (lf 7969930299079227113608) (lf 7315693605)) (node (node (lf 6241361947) (lf 3375461) (lf 6241361947) (lf 6241361947)) (node (lf 3825655861) (lf 138552693194836) (lf 3825655861) (lf 3825655861)) (lf 114912858317001) (lf 62129722662957))) (node (node (node (lf 1089541) (lf 68726792364093) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 1835013) (lf 99517413531813) (lf 99517413531813)) (lf 851282596235411612) (lf 8265118743802991411352)) (node (node (lf 1187977) (lf 3244303) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 13422960712) (lf 129205167055019) (lf 129205167055019)) (lf 117111747289283) (lf 69825364418591)) (node (node (lf 7896026202252887867526) (lf 3277117) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1080961229026295952) (lf 131953475846196) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 129207314784459) (lf 131407143297191)) (node (node (lf 14832607389) (lf 3195245) (lf 14832607389) (lf 14832607389)) (node (lf 3825541145) (lf 136354072559706) (lf 3825541145) (lf 3825541145)) (lf 5704933443) (lf 139104396091597))) (node (node (node (lf 1368199) (lf 1720444884026638398) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 1187847) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705567) (lf 122610379350219)) (node (node (lf 84672462880915) (lf 3195163) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 16107315312) (lf 7315365933) (lf 7315365933)) (lf 56630687899719) (lf 140202699612319)) (node (node (lf 88520954912905) (lf 3457353) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661834773) (lf 139650191573046) (lf 33538661834773) (lf 33538661834773)) (lf 13758980293) (lf 8120999977)) (node (node (lf 14966595743) (lf 3408249) (lf 14966595743) (lf 14966595743)) (node (lf 1116994424628740264) (lf 128658296356966) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 121510599237829) (lf 69826572574799))) (node (node (node (lf 9887797121271134814212) (lf 1144052860462170336) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288670247) (lf 14228185172) (lf 3288670247) (lf 3288670247)) (lf 4228358177) (lf 68725718556701)) (node (node (lf 117110136283283) (lf 3162411) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 125354526933016) (lf 4228259887) (lf 4228259887)) (lf 8486466154191170060422) (lf 15101272273)) (node (node (lf 10404368998033204142098) (lf 3473751) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772796951) (lf 15034024008) (lf 31339772796951) (lf 31339772796951)) (lf 6375989319) (lf 15906726059)) (node (node (lf 1008894837821472912) (lf 3383707) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 103916399583387) (lf 1540278906820018198) (lf 140203907735759)))) (node (node (node (node (lf 548899) (lf 16175194289) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 12214255621) (lf 55528894308389) (lf 55528894308389)) (lf 8389107757) (lf 136903762043033)) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 17046757502) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 8265136760400524181660)) (node (node (lf 87421443301523) (lf 3522869) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 138549740404776) (lf 1450033) (lf 1450033)) (lf 972891882211803272) (lf 15906676933)) (node (node (lf 4093878293) (lf 3539301) (lf 4093878293) (lf 4093878293)) (node (lf 3825655849) (lf 125358687682646) (lf 3825655849) (lf 3825655849)) (lf 132506252353743) (lf 68726792429613))) (node (node (node (lf 565253) (lf 1711436585126035516) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 15435874309) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1135011022027194524) (lf 52233044189259)) (node (node (lf 1204243) (lf 3178773) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 14362484822) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907840344261) (lf 123710025195727)) (node (node (lf 18143619768341) (lf 3440961) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 102266795671606) (lf 3557187603) (lf 3557187603)) (lf 981897982156300482) (lf 6913040457)) (node (node (lf 2214846487) (lf 3342703) (lf 2214846487) (lf 2214846487)) (node (lf 94300641405253634983526424) (lf 15436873830) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 5839151123) (lf 9298240007368016167116))) (node (node (node (lf 79791760605864921497911300) (lf 17114587327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 10201653272) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 122060556427466)) (node (node (lf 46732801122323) (lf 3211553) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 16912621692) (lf 12684992683) (lf 12684992683)) (lf 98531217821735768226848774) (lf 8265145767599913156766)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363446580124630417428) (lf 119859250413626) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832771277) (lf 7583899689)) (node (node (lf 12819095703) (lf 3506553) (lf 12819095703) (lf 12819095703)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (lf 120960776315076) (lf 69826438324303))) (node (node (node (lf 1286277) (lf 139654621692128) (lf 1286277) (lf 1286277)) (node (lf 89462576903014139050622984) (lf 14630838362) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1441185969646010400) (lf 123709890977997)) (node (node (lf 117110136348821) (lf 3309867) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 136349643374616) (lf 7449468971) (lf 7449468971)) (lf 40136939708425) (lf 1892581)) (node (node (lf 120409073885339) (lf 3391835) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437233557518980268054) (lf 131954818023496) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448519) (lf 15772246187)) (node (node (lf 2885984291) (lf 3506559) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 122610110881943) (lf 140203773485231)))) (node (node (node (node (lf 1597573) (lf 1085498367919390896) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 13422362629) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 95509714816837451367415836) (lf 136903762026697)) (node (node (lf 1695903) (lf 3178765) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 11275477032) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412161093) (lf 9298167940976408625308)) (node (node (lf 118208171548823) (lf 3473719) (lf 118208171548823) (lf 118208171548823)) (node (lf 7583703085) (lf 109963242962996) (lf 7583703085) (lf 7583703085)) (lf 58829174300739) (lf 129757741613220)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136297) (lf 136353804124246) (lf 66524279136297) (lf 66524279136297)) (lf 132506252353737) (lf 132507057873101))) (node (node (node (lf 1613957) (lf 16980353213) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 16107044869) (lf 1368103) (lf 1368103)) (lf 8523341883) (lf 52232909905995)) (node (node (lf 5570207763) (lf 3227927) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 1835153) (lf 3020251173) (lf 3020251173)) (lf 8412634141899923931268) (lf 140202833862871)) (node (node (lf 10330428896601853558792) (lf 3490115) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959840803) (lf 119858981978166) (lf 3959840803) (lf 3959840803)) (lf 5167996997) (lf 7584145449)) (node (node (lf 4228112411) (lf 3359091) (lf 4228112411) (lf 4228112411)) (node (lf 101717107875993) (lf 16913268860) (lf 101717107875993) (lf 101717107875993)) (lf 51132995625029) (lf 9298226494919463764140))) (node (node (node (lf 7379454313395251101828) (lf 17114833121) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875298467) (lf 12080701492) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833775) (lf 122060489179290)) (node (node (lf 46732801187861) (lf 3227941) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 98966247473176) (lf 15906250925) (lf 15906250925)) (lf 118211393167559) (lf 9371950412022486253726)) (node (node (lf 7969822190145161576584) (lf 3391829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447573) (lf 128655343566906) (lf 103916265447573) (lf 103916265447573)) (lf 15906611405) (lf 1925227)) (node (node (lf 1318945) (lf 3375485) (lf 1318945) (lf 1318945)) (node (lf 94902964506261946789871642) (lf 139653681234026) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 120960574849172) (lf 110620845065368920025317422))) (node (node (node (lf 1679517) (lf 3195139) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 15301927012) (lf 101716705222823) (lf 101716705222823)) (lf 1597507) (lf 139103053766869)) (node (node (lf 7822230220957885309060) (lf 3178801) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91277957943850287122169894) (lf 100066832859176) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 110514274869385) (lf 1925351)) (node (node (lf 120409073868947) (lf 3195229) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 117661971955796) (lf 101717107859607) (lf 101717107859607)) (lf 16040714443) (lf 68727060930667)) (node (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 4094124085) (lf 118761685827734) (lf 9372026984762366017710)))) (node (node (node (node (lf 1335443) (lf 25233924152) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 14362001413) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 123709622395033)) (node (node (lf 139273) (lf 3293453) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 12215001142) (lf 129204361732267) (lf 129204361732267)) (lf 97926681079912863791333380) (lf 52232909938719)) (node (node (lf 118209782145171) (lf 3359035) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849705) (lf 15033860148) (lf 132503030849705) (lf 132503030849705)) (lf 12175328513094859710530) (lf 1612349146650951718)) (node (node (lf 12684894365) (lf 3391851) (lf 12684894365) (lf 12684894365)) (node (lf 8120639541) (lf 125358956118106) (lf 8120639541) (lf 8120639541)) (lf 8855446076609906933904) (lf 139104127639725))) (node (node (node (lf 319495) (lf 210015244632158) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 16912449541) (lf 56628540153895) (lf 56628540153895)) (lf 8523341871) (lf 12765570287955625001034)) (node (node (lf 5570256915) (lf 3424537) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 15436226662) (lf 4094042157) (lf 4094042157)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 119307280507029) (lf 3162439) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538930286643) (lf 128655075131446) (lf 33538930286643) (lf 33538930286643)) (lf 6241755205) (lf 8121098341)) (node (node (lf 6375858207) (lf 3506547) (lf 6375858207) (lf 6375858207)) (node (lf 136901614280873) (lf 131956697071716) (lf 136901614280873) (lf 136901614280873)) (lf 1531274456545771540) (lf 69826572574827))) (node (node (node (lf 630789) (lf 16980582641) (lf 630789) (lf 630789)) (node (lf 8486322024707295297670) (lf 12483354682) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1144019321196298398) (lf 51133398294557)) (node (node (lf 99516071190675) (lf 3227943) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 116558433779736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023044291) (lf 15101321377)) (node (node (lf 50031738724379) (lf 3539285) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167217803412) (lf 139650460008506) (lf 101167217803412) (lf 101167217803412)) (lf 7449747535) (lf 1630363545496281130)) (node (node (lf 123705863954585) (lf 3473789) (lf 123705863954585) (lf 123705863954585)) (node (lf 11584825526706189451290) (lf 138555109113976) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 47834326425623) (lf 132507192090799))) (node (node (node (lf 385041) (lf 3293443) (lf 385041) (lf 385041)) (node (lf 101716168319113) (lf 15704580202) (lf 101716168319113) (lf 101716168319113)) (lf 11880072519325024026691) (lf 123709890928845)) (node (node (lf 30238650343447) (lf 3162419) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 117659019165736) (lf 16040468655) (lf 16040468655)) (lf 119311039013061) (lf 1925283)) (node (node (lf 981886983818403986) (lf 3277151) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101167352037526) (lf 126458065109076) (lf 101167352037526) (lf 101167352037526)) (lf 8781650092566125297862) (lf 59930565189677)) (node (node (lf 1368227) (lf 1089553) (lf 1368227) (lf 1368227)) (lf 33539064504365) (lf 119311441764553) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 286725) (lf 13577312605488510795824) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 11275378728) (lf 55528894275619) (lf 55528894275619)) (lf 4094074925) (lf 123709622509721)) (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (node (lf 828755251310133384) (lf 16912449543) (lf 828755251310133384) (lf 828755251310133384)) (lf 1630403) (lf 139103053717709)) (node (node (lf 84022336846697872777953286) (lf 3424565) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452263) (lf 128654135607336) (lf 16040452263) (lf 16040452263)) (lf 936859236700815496) (lf 6778560549)) (node (node (lf 2214830101) (lf 3391845) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813353) (lf 139652204838996) (lf 31339772813353) (lf 31339772813353)) (lf 132505178595533) (lf 68727060930637))) (node (node (node (lf 73733) (lf 208915598770268) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 1835141) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022429913260) (lf 9150593986187843141784)) (node (node (lf 1319057) (lf 3260687) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 14227767313) (lf 129205167022243) (lf 129205167022243)) (lf 125907840311491) (lf 12913148743045081579550)) (node (node (lf 7896026205551489900678) (lf 3350935) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691421747) (lf 136351522422836) (lf 3691421747) (lf 3691421747)) (lf 120410416439491) (lf 130857387475110)) (node (node (lf 8117414157133615939732) (lf 3309933) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8120639529) (lf 138553095848026) (lf 8120639529) (lf 8120639529)) (lf 5704933395) (lf 139104396091565))) (node (node (node (lf 1630343) (lf 1720444884026638398) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 1105937) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672815) (lf 122610379350171)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 16643981329) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687883331) (lf 140202699579599)) (node (node (lf 101715094446217) (lf 3539273) (lf 101715094446217) (lf 101715094446217)) (node (lf 29140480991253) (lf 109963645616186) (lf 29140480991253) (lf 29140480991253)) (lf 14832738507) (lf 6778593321)) (node (node (lf 10671579287) (lf 3424633) (lf 10671579287) (lf 10671579287)) (node (lf 1116994424628740248) (lf 131956831289446) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 121510599237781) (lf 69826572574767))) (node (node (node (lf 1286289) (lf 139654890193136) (lf 1286289) (lf 1286289)) (node (lf 3825541159) (lf 14362001415) (lf 3825541159) (lf 3825541159)) (lf 4228259873) (lf 12839352759550854397980)) (node (node (lf 99516339658901) (lf 3195179) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 126454038577176) (lf 7449485359) (lf 7449485359)) (lf 8486466157489704943750) (lf 15101272225)) (node (node (lf 120407194837147) (lf 3490135) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307581975) (lf 125357748158536) (lf 34638307581975) (lf 34638307581975)) (lf 7449731143) (lf 130307900137643)) (node (node (lf 1008894837687255184) (lf 3408255) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 105015911211163) (lf 1540282755446259734) (lf 140203907735727)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507191877809) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 12214902838) (lf 55528894341157) (lf 55528894341157)) (lf 8389107741) (lf 123709622493385)) (node (node (lf 1433735) (lf 3178761) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 10200743953) (lf 58827831877675) (lf 58827831877675)) (lf 46734412128323) (lf 9298167940976811344028)) (node (node (lf 100615582834835) (lf 3359031) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719401) (lf 139649252048936) (lf 3288719401) (lf 3288719401)) (lf 1663051) (lf 15906676901)) (node (node (lf 6241361941) (lf 3359079) (lf 6241361941) (lf 6241361941)) (node (lf 3825655833) (lf 126458199326806) (lf 3825655833) (lf 3825655833)) (lf 123709085556937) (lf 110016382146554406048989228))) (node (node (node (lf 1122437) (lf 1711436585126035516) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 15436128358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564735) (lf 52233044189211)) (node (node (lf 1543675923) (lf 3227925) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 14630469649) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377215173) (lf 140202833862875)) (node (node (lf 31337759301653) (lf 3522881) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959873587) (lf 109963377180726) (lf 3959873587) (lf 3959873587)) (lf 1053955576194228418) (lf 6913040425)) (node (node (lf 4228128799) (lf 3408241) (lf 4228128799) (lf 4228128799)) (node (lf 101717107974313) (lf 15705309290) (lf 101717107974313) (lf 101717107974313)) (lf 6107586627) (lf 9298240007368016167084))) (node (node (node (lf 110512261243017) (lf 140203706269886) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 11274616839) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 122060556427418)) (node (node (lf 29139004497941) (lf 3244321) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 17046683665) (lf 15906218155) (lf 15906218155)) (lf 113812943986883) (lf 9371954918371161194654)) (node (node (lf 7969714099905612644488) (lf 3244369) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464594523139899412) (lf 15033909306) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906513101) (lf 8120770601)) (node (node (lf 14966579351) (lf 3539321) (lf 14966579351) (lf 14966579351)) (node (lf 33539064487979) (lf 131957099724906) (lf 33539064487979) (lf 33539064487979)) (lf 990910679573102740) (lf 69826438324271))) (node (node (node (lf 1417349) (lf 138555110064352) (lf 1417349) (lf 1417349)) (node (lf 97318121824421) (lf 1835015) (lf 97318121824421) (lf 97318121824421)) (lf 1441185969645944864) (lf 139103322218715)) (node (node (lf 6641530511650192507012) (lf 3457325) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 138548666662936) (lf 4228243495) (lf 4228243495)) (lf 12101424440460528091144) (lf 1925349)) (node (node (lf 102815008776339) (lf 3440987) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835849238) (lf 136352864600136) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 2886000675) (lf 3539327) (lf 2886000675) (lf 2886000675)) (lf 103366643761306) (lf 122609976533143) (lf 140203773452495)))) (node (node (node (node (lf 1204359) (lf 679987) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 13422862408) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 103916399665325) (lf 119311307448473)) (node (node (lf 1695919) (lf 3195149) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 12080021521) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 1826911)) (node (node (lf 118209782161559) (lf 3506487) (lf 118209782161559) (lf 118209782161559)) (node (lf 7583703081) (lf 116560312827956) (lf 7583703081) (lf 7583703081)) (lf 58829979639883) (lf 1892455)) (node (node (lf 12684861595) (lf 3178857) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136281) (lf 138552827412566) (lf 66524279136281) (lf 66524279136281)) (lf 8265082710607389065360) (lf 132507057873069))) (node (node (node (lf 1105927) (lf 139104060407996) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 16107217008) (lf 30239321546787) (lf 30239321546787)) (lf 4228309039) (lf 52232909905947)) (node (node (lf 1812127763) (lf 3277079) (lf 1812127763) (lf 1812127763)) (node (lf 4094009387) (lf 15301640209) (lf 4094009387) (lf 4094009387)) (lf 8412670172895966150788) (lf 123710025162911)) (node (node (lf 10330428900450345598984) (lf 3178821) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840787) (lf 15033876534) (lf 3959840787) (lf 3959840787)) (lf 6241755211) (lf 8121016393)) (node (node (lf 6375596059) (lf 3391859) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297257) (lf 17047486590) (lf 136901614297257) (lf 136901614297257)) (lf 51132995624981) (lf 9298240007367613317292))) (node (node (node (lf 237585) (lf 17114800369) (lf 237585) (lf 237585)) (node (lf 127005875364007) (lf 12214255623) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 1810525)) (node (node (lf 83417800140907063963435012) (lf 3309861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 100065759117336) (lf 12684992677) (lf 12684992677)) (lf 127007486189767) (lf 15101321437)) (node (node (lf 7969822190145161560200) (lf 3424597) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 131953878499386) (lf 103915996881045) (lf 103915996881045)) (lf 8707854109071898132676) (lf 61030211084363)) (node (node (lf 2214846489) (lf 3391869) (lf 2214846489) (lf 2214846489)) (node (lf 11584834534455804051498) (lf 136355548954736) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 990910679573102740) (lf 132507192090855))) (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (node (lf 101716168335497) (lf 15435874311) (lf 101716168335497) (lf 101716168335497)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 1237015) (lf 3211569) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (lf 119311039013063) (lf 1892547)) (node (node (lf 837756402579759250) (lf 3277149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642742935) (lf 119860995244116) (lf 105015642742935) (lf 105015642742935)) (lf 14966972615) (lf 62129722712141)) (node (node (lf 11476967587) (lf 1106053) (lf 11476967587) (lf 11476967587)) (lf 4094124077) (lf 999917878962077846) (lf 8855513644349823500462)))) (node (node (node (node (lf 1597587) (lf 16711884985) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 14362386518) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 136904298930329)) (node (node (lf 270353) (lf 3326221) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 12482723857) (lf 102815948431523) (lf 102815948431523)) (lf 112713432342723) (lf 69825364451407)) (node (node (lf 118209782210711) (lf 3391803) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030833321) (lf 125356405981236) (lf 132503030833321) (lf 132503030833321)) (lf 120410416455883) (lf 16040911047)) (node (node (lf 14832378013) (lf 3441003) (lf 14832378013) (lf 14832378013)) (node (lf 31339638497305) (lf 126458467762266) (lf 31339638497305) (lf 31339638497305)) (lf 8855446076609772716176) (lf 139104396091621))) (node (node (node (lf 581639) (lf 210015244632126) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 16912523388) (lf 56628540137507) (lf 56628540137507)) (lf 8523341855) (lf 12765570287955625000986)) (node (node (lf 10134659219) (lf 3490073) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 15704342545) (lf 7315267629) (lf 7315267629)) (lf 56629748359235) (lf 140202699612375)) (node (node (lf 101715094462601) (lf 3211591) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339638579237) (lf 131953610063926) (lf 31339638579237) (lf 31339638579237)) (lf 7315497029) (lf 7584129097)) (node (node (lf 10805829787) (lf 3539315) (lf 10805829787) (lf 10805829787)) (node (lf 136901614280857) (lf 136354743648356) (lf 136901614280857) (lf 136901614280857)) (lf 1531270608053633044) (lf 62129856929871))) (node (node (node (lf 368669) (lf 16980582625) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 13422362631) (lf 1384489) (lf 1384489)) (lf 1144019321196232862) (lf 68725718605901)) (node (node (lf 117108257235091) (lf 3309863) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 15101305049)) (node (node (lf 50031738740763) (lf 3359063) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366241058964) (lf 116561655005256) (lf 103366241058964) (lf 103366241058964)) (lf 5302214727) (lf 1630362445917274154)) (node (node (lf 123705863938201) (lf 3506557) (lf 123705863938201) (lf 123705863938201)) (node (lf 11584834533905444192282) (lf 139654620758136) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1540282755446358086) (lf 140203907735783))) (node (node (node (lf 647185) (lf 3326211) (lf 647185) (lf 647185)) (node (lf 101716705222793) (lf 16107044871) (lf 101716705222793) (lf 101716705222793)) (lf 13356277955) (lf 139103322218709)) (node (node (lf 47830836387863) (lf 3195187) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 119858042454056) (lf 11745452199) (lf 11745452199)) (lf 114912455598217) (lf 1053968771944300706)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (node (lf 855785096552431766) (lf 128657088397396) (lf 855785096552431766) (lf 855785096552431766)) (lf 1712209) (lf 68726792478797)) (node (node (lf 1400995) (lf 1187973) (lf 1400995) (lf 1400995)) (lf 33539064504349) (lf 136903762043093) (lf 1974385))))) (node (node (node (node (node (lf 286727) (lf 16175194349) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 12080021509) (lf 29140078370853) (lf 29140078370853)) (lf 4094074909) (lf 136903762043081)) (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 828759099802173576) (lf 16912539772) (lf 828759099802173576) (lf 828759099802173576)) (lf 1663171) (lf 139103053717661)) (node (node (lf 84023517438318590189256710) (lf 3473717) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 131952670539816) (lf 16040583343) (lf 16040583343)) (lf 972888033719779464) (lf 59930162274341)) (node (node (lf 4093911069) (lf 3424613) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813337) (lf 119861129461846) (lf 31339772813337) (lf 31339772813337)) (lf 123709085573321) (lf 68727060930605))) (node (node (node (lf 172037) (lf 208915598770236) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 15301640197) (lf 125906229469349) (lf 125906229469349)) (lf 1135011022429913244) (lf 9150593986187708924056)) (node (node (lf 1450129) (lf 3293455) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 14228267092) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377182403) (lf 12913288357382577569822)) (node (node (lf 7896026205551422750854) (lf 3375425) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 138550545711156) (lf 3959857203) (lf 3959857203)) (lf 129207314800843) (lf 7584145509)) (node (node (lf 1302559) (lf 3342701) (lf 1302559) (lf 1302559)) (node (lf 8120639513) (lf 139652607492186) (lf 8120639513) (lf 8120639513)) (lf 6107619411) (lf 139104127590605))) (node (node (node (lf 1122313) (lf 17114718431) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 1187975) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672799) (lf 121510733373595)) (node (node (lf 29138736029715) (lf 3277083) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 16644186232) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 119307280490633) (lf 3162443) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464596172608782372) (lf 116560715481146) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480331) (lf 8121098313)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (node (lf 1116994424628641944) (lf 136354877866086) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 119311307415701) (lf 69826438324327))) (node (node (node (lf 1417361) (lf 139654890193120) (lf 1417361) (lf 1417361)) (node (lf 3288670245) (lf 14362402902) (lf 3288670245) (lf 3288670245)) (lf 4094042145) (lf 12839492372788972978204)) (node (node (lf 117108525703317) (lf 3244331) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 128653061865496) (lf 3154468903) (lf 3154468903)) (lf 1646665) (lf 15101206689)) (node (node (lf 102814874558611) (lf 3539287) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835947558) (lf 126457259802696) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449862223) (lf 16040943819)) (node (node (lf 1335331) (lf 3441023) (lf 1335331) (lf 1335331)) (lf 104466222637226) (lf 12617996332616565440534) (lf 140203773485287)))) (node (node (node (node (lf 1204357) (lf 16175177937) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 12482723845) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810925) (lf 136904298930389)) (node (node (lf 1695879) (lf 3211529) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 10201735192) (lf 58827831894059) (lf 58827831894059)) (lf 55530505150531) (lf 9298167940976811278492)) (node (node (lf 118207768879251) (lf 3408183) (lf 118207768879251) (lf 118207768879251)) (node (lf 7583703087) (lf 100067638165556) (lf 7583703087) (lf 7583703087)) (lf 50032947060803) (lf 15369543845)) (node (node (lf 6241624093) (lf 3408231) (lf 6241624093) (lf 6241624093)) (node (lf 8120639543) (lf 128657222615126) (lf 8120639543) (lf 8120639543)) (lf 132505178579145) (lf 132507057873125))) (node (node (node (lf 1220741) (lf 16980484317) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 15704342533) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228341815) (lf 51133398278219)) (node (node (lf 1812111379) (lf 3277077) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 14630920282) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 123710025195679)) (node (node (lf 84626873552489231146975240) (lf 3547567) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3691405347) (lf 116560447045686) (lf 3691405347) (lf 3691405347)) (lf 1053962173398212802) (lf 8121098343)) (node (node (lf 6375612447) (lf 3457393) (lf 6375612447) (lf 6375612447)) (node (lf 101717107974297) (lf 16107962480) (lf 101717107974297) (lf 101717107974297)) (lf 6107586579) (lf 8855504637150434525356))) (node (node (node (lf 6198790635083801870468) (lf 17114833145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 11275395112) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 46731190542357) (lf 3277089) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 17046839422) (lf 11879686309) (lf 11879686309)) (lf 118210990497987) (lf 9371954918371161129118)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608667668) (lf 125356808634426) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738501) (lf 13282196226605658472488)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (node (lf 34638576115739) (lf 136355146301546) (lf 34638576115739) (lf 34638576115739)) (lf 120960776315028) (lf 69826438291535))) (node (node (node (lf 1679493) (lf 3162371) (lf 1679493) (lf 1679493)) (node (lf 101716168335525) (lf 1835143) (lf 101716168335525) (lf 101716168335525)) (lf 1441185969377509408) (lf 123709890977949)) (node (node (lf 7822122132367603810436) (lf 3522861) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 139648178307096) (lf 7449468967) (lf 7449468967)) (lf 114912455614661) (lf 1876163)) (node (node (lf 120407194820755) (lf 3490139) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091751) (lf 138551887888456) (lf 105015777091751) (lf 105015777091751)) (lf 13893198023) (lf 1941613)) (node (node (lf 3422871587) (lf 57349) (lf 3422871587) (lf 3422871587)) (lf 104466155389082) (lf 122060287959238) (lf 140203773452463)))) (node (node (node (node (lf 1335431) (lf 24830951474) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 14227767301) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 136903762026649)) (node (node (lf 927837191354318982) (lf 3244301) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318601250) (lf 12080783412) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 55531042086981) (lf 52232909938767)) (node (node (lf 100615985488019) (lf 3522871) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494582086001678942224) (lf 117659824472116) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 58829979607107) (lf 7449927751)) (node (node (lf 14832345243) (lf 3228009) (lf 14832345243) (lf 14832345243)) (node (lf 3825639465) (lf 139652339056726) (lf 3825639465) (lf 3825639465)) (lf 8855378520966094717072) (lf 139104127639781))) (node (node (node (lf 73735) (lf 2089087) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 16643981317) (lf 56627600613411) (lf 56627600613411)) (lf 4228309023) (lf 52232909840411)) (node (node (lf 3422740499) (lf 3375385) (lf 3422740499) (lf 3422740499)) (node (lf 7315234859) (lf 15302008932) (lf 7315234859) (lf 7315234859)) (lf 8412670172896167501956) (lf 140202833862863)) (node (node (lf 10330428900450345582600) (lf 3195205) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 92484965266054652776169490) (lf 125356540198966) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7315497035) (lf 8121016361)) (node (node (lf 4228112407) (lf 3424627) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297241) (lf 126459138850916) (lf 136901614297241) (lf 136901614297241)) (lf 51132995510293) (lf 1957999))) (node (node (node (lf 368657) (lf 17114800353) (lf 368657) (lf 368657)) (node (lf 6715398561535624495238) (lf 12214919222) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 860289795624386718) (lf 51133398294605)) (node (node (lf 83418980732527781374738436) (lf 3162407) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 102264782405656) (lf 15906218149) (lf 15906218149)) (lf 127008023060679) (lf 15101321433)) (node (node (lf 1269787) (lf 3473749) (lf 1269787) (lf 1269787)) (node (lf 103366442524836) (lf 136351925076026) (lf 103366442524836) (lf 103366442524836)) (lf 1695823) (lf 61030211084331)) (node (node (lf 2214830105) (lf 3416479) (lf 2214830105) (lf 2214830105)) (node (lf 11584834534455804051482) (lf 138554572243056) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1761367) (lf 140203907735787))) (node (node (node (lf 918828892453732484) (lf 3227907) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222821) (lf 15436144742) (lf 101716705222821) (lf 101716705222821)) (lf 5033730115) (lf 139103053766861)) (node (node (lf 30238247673875) (lf 3244337) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 109962437656616) (lf 11879702695) (lf 11879702695)) (lf 114912455614601) (lf 1892515)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954168998) (lf 15034122324) (lf 104465954168998) (lf 104465954168998)) (lf 16040714439) (lf 62129722712109)) (node (node (lf 1351843) (lf 139269) (lf 1351843) (lf 1351843)) (lf 4094124061) (lf 122060220711062) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597603) (lf 16711876792) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 14630469637) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 136903761928345)) (node (node (lf 401425) (lf 3162383) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 12483436602) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 69825364451359)) (node (node (lf 6715326495144419672198) (lf 3440955) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 797232803100295312) (lf 126455917625396) (lf 797232803100295312) (lf 797232803100295312)) (lf 129206509478091) (lf 16040911015)) (node (node (lf 12684861589) (lf 3457387) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119913) (lf 128657491050586) (lf 66524279119913) (lf 66524279119913)) (lf 5839167571) (lf 132507057823949))) (node (node (node (lf 1122439) (lf 210015244501054) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 17046683653) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705591) (lf 12765561280206010400794)) (node (node (lf 10403094675) (lf 3522841) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 15704662122) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 119307280507017) (lf 3227975) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638579221) (lf 136351656640566) (lf 31339638579221) (lf 31339638579221)) (lf 7315628109) (lf 7584129065)) (node (node (lf 10805829783) (lf 3252619) (lf 10805829783) (lf 10805829783)) (node (lf 136901614182553) (lf 138553766936676) (lf 136901614182553) (lf 136901614182553)) (lf 12544200348022960848916) (lf 62129856929839))) (node (node (node (lf 630813) (lf 16980517089) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 13422878792) (lf 26940786663461) (lf 26940786663461)) (lf 1144019320927797406) (lf 68725718605853)) (node (node (lf 99516339626131) (lf 3375401) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 119856968712216) (lf 3288719403) (lf 3288719403)) (lf 7896134315035445444742) (lf 15101305041)) (node (node (lf 50031738707987) (lf 3408215) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 117661166649416) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989323) (lf 1630363545428901930)) (node (node (lf 725166411895472272) (lf 3539325) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 105016045559979) (lf 139654889193596) (lf 105016045559979) (lf 105016045559979)) (lf 12617996332616565440534) (lf 132507192058063))) (node (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 16107233392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 123709890928797)) (node (node (lf 47832447000599) (lf 3277107) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 15033761832) (lf 12819226795) (lf 12819226795)) (lf 119310502109321) (lf 1876069)) (node (node (lf 2214830107) (lf 3342687) (lf 2214830107) (lf 2214830107)) (node (lf 104465886920854) (lf 131955623329876) (lf 104465886920854) (lf 104465886920854)) (lf 12396576851988690042896) (lf 68726792478765)) (node (node (lf 1351717) (lf 10200743941) (lf 1351717) (lf 1351717)) (lf 68723570860085) (lf 119311441764505) (lf 7584211053))))) (node (node (node (node (node (lf 548883) (lf 16175194321) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 12080685108) (lf 55528357437477) (lf 55528357437477)) (lf 8389107765) (lf 119311441666201)) (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 828759099802157192) (lf 17046683655) (lf 828759099802157192) (lf 828759099802157192)) (lf 1613893) (lf 9298167940976811344076)) (node (node (lf 84023517546408279781031942) (lf 3506485) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8781505959783715651750) (lf 136350717116456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 972891882211819656) (lf 1603340847750348836)) (node (node (lf 6241394717) (lf 3457381) (lf 6241394717) (lf 6241394717)) (node (lf 66524279136309) (lf 15034138710) (lf 66524279136309) (lf 66524279136309)) (lf 132505178595529) (lf 68726792429645))) (node (node (node (lf 303109) (lf 208915598639164) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 15301910628) (lf 125906229502117) (lf 125906229502117)) (lf 1135011022429847708) (lf 1794139)) (node (node (lf 1712273) (lf 3326223) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 14362001425) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747322053) (lf 123710025195735)) (node (node (lf 1253401) (lf 3408193) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 139650057355316) (lf 3557187619) (lf 3557187619)) (lf 129207314768067) (lf 8121016421)) (node (node (lf 2214846491) (lf 3285391) (lf 2214846491) (lf 2214846491)) (node (lf 66524279021593) (lf 15302656100) (lf 66524279021593) (lf 66524279021593)) (lf 5839151171) (lf 139104127590573))) (node (node (node (lf 40134926082057) (lf 17114718399) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 10200743943) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 122610245001371)) (node (node (lf 46730922074131) (lf 3178785) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 16912449553) (lf 11611234469) (lf 11611234469)) (lf 98531217785703672605851654) (lf 9371954918371161194702)) (node (node (lf 119309428007061) (lf 3195211) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608782356) (lf 117660227125306) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432133) (lf 8121098281)) (node (node (lf 14966579355) (lf 3473785) (lf 14966579355) (lf 14966579355)) (node (lf 1116994424494424216) (lf 138553901154406) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 121510330671253) (lf 61030076833871))) (node (node (node (lf 1679505) (lf 139654890127584) (lf 1679505) (lf 1679505)) (node (lf 3288670217) (lf 14630469639) (lf 3288670217) (lf 3288670217)) (lf 1441185969646010416) (lf 123709890978005)) (node (node (lf 117110136316053) (lf 3260715) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 131951596797976) (lf 4228243499) (lf 4228243499)) (lf 4899528773) (lf 8302034753247350751392)) (node (node (lf 120407060603027) (lf 3359067) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579666835947542) (lf 128656283091016) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448523) (lf 16040943787)) (node (node (lf 2617548835) (lf 3473791) (lf 2617548835) (lf 2617548835)) (lf 104466222637210) (lf 122610110881991) (lf 140203773485263)))) (node (node (node (node (lf 1335429) (lf 16175177905) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 12483338298) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570810909) (lf 123709622493337)) (node (node (lf 1433759) (lf 3227913) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 11274616849) (lf 58827831861283) (lf 58827831861283)) (lf 55531042021443) (lf 9298154428528259072156)) (node (node (lf 100615985504407) (lf 3424567) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288703017) (lf 102266661453876) (lf 3288703017) (lf 3288703017)) (lf 58829979623499) (lf 130307497435301)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (node (lf 31339772715033) (lf 131955757547606) (lf 31339772715033) (lf 31339772715033)) (lf 132506252353741) (lf 139104396091627))) (node (node (node (lf 1351813) (lf 16980484285) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 15704563818) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341791) (lf 51133398278171)) (node (node (lf 3422724115) (lf 3162391) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 1835025) (lf 3288703019) (lf 3288703019)) (lf 7822338331541218279556) (lf 123710025162959)) (node (node (lf 10330428900450345598996) (lf 3424579) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3691405331) (lf 117659958689846) (lf 3691405331) (lf 3691405331)) (lf 1679437) (lf 7584145481)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297269) (lf 16644833400) (lf 136901614297269) (lf 136901614297269)) (lf 1744981) (lf 9298240007368015970476))) (node (node (node (lf 7379382255801213173892) (lf 17114833137) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 12080021511) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 120960977551514)) (node (node (lf 46732801155093) (lf 3178789) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 92369177608216) (lf 12685025453) (lf 12685025453)) (lf 127007083520195) (lf 9371954918370892693662)) (node (node (lf 7969822186296669536392) (lf 3375445) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447589) (lf 126456320278586) (lf 103916265447589) (lf 103916265447589)) (lf 15906480325) (lf 13282196226605524254760)) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576050203) (lf 138554169589866) (lf 34638576050203) (lf 34638576050203)) (lf 118761551593620) (lf 69826438291503))) (node (node (node (lf 1417373) (lf 3187075) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 15301640199) (lf 92919941079177) (lf 92919941079177)) (lf 1441184869865881632) (lf 121510733455565)) (node (node (lf 7822230220957683957892) (lf 3457327) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 98967321215016) (lf 7449600047) (lf 7449600047)) (lf 119310502125765) (lf 1876131)) (node (node (lf 120409073901723) (lf 3178845) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091735) (lf 139651399532616) (lf 105015777091735) (lf 105015777091735)) (lf 14966972619) (lf 62129722712165)) (node (node (lf 3422904355) (lf 1105925) (lf 3422904355) (lf 3422904355)) (lf 1548349) (lf 122060287959190) (lf 9372026984762366017742)))) (node (node (node (node (lf 1597575) (lf 2039929) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 14228168788) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 136904298930377)) (node (node (lf 1187857) (lf 3260685) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 12214255633) (lf 102816082665643) (lf 102816082665643)) (lf 97926090784102505085681668) (lf 69825364451415)) (node (node (lf 118208171532435) (lf 3178809) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849709) (lf 119858847760436) (lf 132503030849709) (lf 132503030849709)) (lf 12175256455500821782594) (lf 7449927719)) (node (node (lf 10805813397) (lf 3359083) (lf 10805813397) (lf 10805813397)) (node (lf 3825639449) (lf 15034171482) (lf 3825639449) (lf 3825639449)) (lf 8855446076609906966672) (lf 139104127639757))) (node (node (node (lf 188423) (lf 69826438225983) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 16644087928) (lf 30239724216359) (lf 30239724216359)) (lf 8523341879) (lf 50033349713947)) (node (node (lf 3422773267) (lf 3408153) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 15435874321) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 140202833862815)) (node (node (lf 101715094462613) (lf 3342661) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 126456051843126) (lf 1482805) (lf 1482805)) (lf 6241787981) (lf 6912811049)) (node (node (lf 6375596055) (lf 3473779) (lf 6375596055) (lf 6375596055)) (node (lf 101716973658265) (lf 128658162139236) (lf 101716973658265) (lf 101716973658265)) (lf 1531274456545771588) (lf 62129856929895))) (node (node (node (lf 630801) (lf 17114734817) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 12482723847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1144019321196298414) (lf 68725718605909)) (node (node (lf 86321931657363) (lf 3211559) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 109961363914776) (lf 15906349229) (lf 15906349229)) (lf 118211393151171) (lf 15101321425)) (node (node (lf 32437673631771) (lf 3490133) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366442524820) (lf 138550948364346) (lf 103366442524820) (lf 103366442524820)) (lf 6376005711) (lf 1630363545496281162)) (node (node (lf 10625473221738958618640) (lf 3441021) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11584834534455803985946) (lf 139654083887216) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 52232641470487) (lf 132507192090831))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 97318121808009) (lf 15704342535) (lf 97318121808009) (lf 97318121808009)) (lf 5033746499) (lf 139103053766813)) (node (node (lf 47830433718291) (lf 3309873) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 116559507521576) (lf 12819243183) (lf 12819243183)) (lf 119310502125705) (lf 1925315)) (node (node (lf 981886983952629915) (lf 3162463) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465954168982) (lf 125358553464916) (lf 104465954168982) (lf 104465954168982)) (lf 16040845519) (lf 68726792478821)) (node (node (lf 11476983971) (lf 1187845) (lf 11476983971) (lf 11476983971)) (lf 8389107771) (lf 123709622509781) (lf 9372026984762097385646)))) (node (node (node (node (lf 873787397950718084) (lf 2072701) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 14630821978) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 9150593986187843240136)) (node (node (lf 663569) (lf 3211535) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 13422362641) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 69825364418639)) (node (node (lf 7895918115861830975622) (lf 3522875) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026328720) (lf 128654940913716) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 120410282221763) (lf 15503777959)) (node (node (lf 14832345237) (lf 3506539) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119897) (lf 131956025983066) (lf 66524279119897) (lf 66524279119897)) (lf 6107603027) (lf 132507057823917))) (node (node (node (lf 1237127) (lf 1720444884026638398) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 17046741118) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705583) (lf 12765570287405265141786)) (node (node (lf 10403111059) (lf 3162395) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 16107044881) (lf 7315234853) (lf 7315234853)) (lf 56630151028807) (lf 140202699612367)) (node (node (lf 119309428007063) (lf 3342663) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661834789) (lf 138550679928886) (lf 33538661834789) (lf 33538661834789)) (lf 14027432139) (lf 8121000009)) (node (node (lf 12819112095) (lf 3375481) (lf 12819112095) (lf 12819112095)) (node (lf 833265998702641304) (lf 139653278580836) (lf 833265998702641304) (lf 833265998702641304)) (lf 1531274456545656852) (lf 69826572574823))) (node (node (node (lf 630829) (lf 16712081633) (lf 630829) (lf 630829)) (node (lf 2751782949) (lf 14227767303) (lf 2751782949) (lf 2751782949)) (lf 4228358193) (lf 68725718556749)) (node (node (lf 117108525670547) (lf 3408169) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 15033630744) (lf 3288719399) (lf 3288719399)) (lf 8486430125394151096454) (lf 15101304993)) (node (node (lf 10404224882845128286226) (lf 3424599) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 119860189937736) (lf 1499191) (lf 1499191)) (lf 7449731147) (lf 15906726091)) (node (node (lf 1008894837821505680) (lf 3359103) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105016045559963) (lf 1540282755446358038) (lf 132507192058031))) (node (node (node (lf 647215) (lf 3416479) (lf 647215) (lf 647215)) (node (lf 828759099802173604) (lf 16643981319) (lf 828759099802173604) (lf 828759099802173604)) (lf 1614019) (lf 139103322218701)) (node (node (lf 47832446984211) (lf 3375413) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452267) (lf 125355600674856) (lf 16040452267) (lf 16040452267)) (lf 972891882211819716) (lf 7315693637)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 136353669906516) (lf 1515577) (lf 1515577)) (lf 12396716465226540220432) (lf 68727060930661)) (node (node (lf 29139809902627) (lf 10201636888) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860077) (lf 123709622509769) (lf 62129856946225))))))
set_option maxRecDepth 524288 in
private def p2476676 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x328e651842b196b0ddc1d58cb499cf1e8403a4977939a25da662c4d50e8a2842632ccbd01f203cc51a8393143200a40128819137e2704444887f1216277c4a88a21198a17dc2ff8a15142216ec632881319ce28f442b87451461339e4fa89ed086e20ec41e83650aca1a8c17688a792fa21f6040887d114d331651a8393103228844e0887f12a226fc44489df1432339c51e84371989339e65b8d1b142933165108d1b1976285265eccbd01fa28240798cc519cd33fe1fe83d4998b33fc6778cdf18c210ac1d08a01049a28a451088550c1a28f450a8cc5183e33a267fc397140933be1bf881c99cf32f407e80f31412009c0118a2110b6217c42a8a39146228f46928cef140a337c63083af199210ac118860d142a339c67483ef08ca25441aa887f11be09a467f8a0099df009c0128023080e0d3467289010856118c43f88df06ee0df41d9823119dd349642d8a39004a008c09a88b710fe25446928a051a5a3322692c4071a4932f650c80f308be32f44fb89ef07160e5c1d08a09140a280466f8c61049217c42f78573039a025269dc8130b75330623d84de88bf286465e845e98d310dc1bb8a0888bf330463481b50856286407989f5000227b421b84391412041c66f837711620df450283b310ee08c450088a108be020444485551972277c69c8a2911ba288269cc7cd107131a650c8cbd198228640798c69142a288468d894f1112277c65c883c98d3286407989ef18b217c42b98d391422288442f86d31462172423d84df0e7631a269cc6930052009c41e89df11122604510885b10be1b4c51c8a310b9212ac512877f0e0d34de0b883ec99871e7403a48dd93ee27bc1298cc30129117e01380250046237447f826908be0d3269ac30108b534ce69888268f471e843d14d3197ea240a697cbf512a534b63068ce9142934ae22583e69a531d1c5008d27849a3252692c027004a008c09a834d1a3a22da691c301012933066608a3c983f307c4ef4d219a3a249a2acc5591071347e45d88851392206268ec9d51201346e6328a1d1a331a9c2f7498393aa260a3d1c7a300e9345e40c8135139234564bf88ba9a271efc41d4d1189aa17ca687c7c50e31343625385c89a17242c4f08924910322044e14d0991e222fe4e688be9a0f270c4e289289a0b073422e4d03907a159441d4d018102058444f88c1939e230267fc24d044a28a467ec725144933ee40c8cf9990620f267bc5db0ac620e267ac7c1107133ce4448cf193be20f2677c269140133b620b83e699cb009c0128407069a23fc4808ce51205339e42a8a3d10be28c46738ce9142a33ae306881c99d300a40128ce099cf253c4a8895319cb222443f888113be249c4eb883b08ce1ffc4124ce3895a01d2670c59d0b75337e1d7837699bb0fdc4134cdb8d7214943284cd98942172266bc7a700e9335626c85f499a7209c668c9c1199f27544e94ccd990223fa665c5fb103933261d7881c998f09341bc4c65805200946324cc590be20ec3df8a3099871acc2f74cc190aa288265fcc0d11fd32f63008a209977288441e85f719731a4c2f74cb78bee1ac42f74cb58e6a2802659c6bd0be9328e4fa89ed103226fc44489df107a20ec2b28ca2996300a401289bf1382222443f89df12a216ec50a85f70bde1a4c358883d147932a6654890a995f17dc2f74cad87660de2655cc97107532a64448ca7937e2062652c6670c95328e3e780809213221c4844c9b99362542650c88913be20ea64fc349193b240464dc87f1933270440c4c979906206264ac3ab06f1324e4428956992312dc2f84c8f8b76261c4d78954991b25fc4834c8b93aa2542644c3b91039321e112827e990b20ec641c9bf190327844ef498b931626fa63fc6bb0be931f64de88d898f70f4c48cc889123131e63ed872298ef0c9463ac027004a0d22639c4d518c531c6255850898df2224636c9b1102931ae4af89c513c931a63748a24927b26f449e4c678b4a1a5426285da98cb167c2dd4c638bf217c261dcc3b120131861d7837898bf135430285f091cf23144d388e698bb0c941fe8344931727844c54c5b81c2173262cc5fb0bdd315e19189df13ca222444088ff124a243c1a3846902520d9a62ac2dd0521314e23a85310a2e1264628c945139a24ca622c5751889313e3f68575012931363b7875898971ddc3ab4c498eee30043ab8c4793a227844cb4c45860a0252621c48518831bd400f4c3f8f6e2ea261ec29707d130ee4ea89c09873040407f8bfc986f2b7c0678b18932326bc4c84c35818616e2619c44f0d8a212a618c1a107cd30be1f38c2d839a192a615c1710c9530a64418986984f03f41b34c25892616da611c23906c930864ad8c1f9112253a609c00b0416304a60ec67500e9306e20d8c0a9833227c449c06110e6224a436c86d0015305e37b86f9003d30560058c1380c221b44e68890982320bc1f24c0f937e30364f0890a98171e643cb807498131494603c6bf0c91301621e883a98071dfc600c40710492ffe26a85ec97fb08ec11e8bfb8016020443889cf113d2fe644f808097ef208c5fac88113ad2fce08985f097e3039c2e74bef871a20625f6cb1d0e5a2c825f5c3a315e12fa65bc872d16f92f9e1bf835517cb0e341cc8b0c97c32f845f1cbbb178a1c945e94be197c22ed43968bb897c31c9c5efc7391785) (ReplayFast.packedGroup 6 0x364e2ce85b69b0702940508987876634fa4aac89f11fd220e6c98882916f1ee441c4883916e2af45508d830b3a124c2dd89551106261c6cc87069b5b16742dc4da9814a02841bf83931ab936361d288189ab714ac3284c8f993a0d324d8c9eb125711a4443c887125525466478706916f2af40fe895110fe22dc4f18d5b158a36bc6d48a9104122a544d88359018636cc5548d8d151a0e846d680f301fa2a641bb842b08962b3441d8ab10f72217c5604d8d8c362ac26bbcd2f105126c60fe8da91522082454a806500c62a746d880c31b662aa46c68a8d0c2a187409c8aa51542167424985bb129e22244d88d9115320d541bb8d77084d36365488db1018636cc55481fd010a020c0328063074236b407980fd06aa2a642138d8d06ed36ce3008ab09b6307f41ac4daf9ab6206c5624dad8262011c6ca4dab86560d9a6d4c0a501420a1a5facbf51309369e1d783549ab7254443f89c103fa029405087411ab62a426d2c5a710d9368e07e8d85885a0d9a608cd85158125464a88ac5182236863a08a909b3f21745604d9d8eee20926cbc5a10b4630526c2c85d156125466088a9104122a544a881fd1b0a206c6cb8aa90c0a36726cbcd97154a18446cec7431541366e48589e1116936663bb876f159221645604d978b3a16ec06183589b0b36146cacaa11b27185c5584d91865620526c7c3ef06a935de04280831aed3636426845a9aef213420b845a982307f405280a118222b1440d8286982335dc55c81fd014a02840428065050208c4123824d054e0a1c37e87391582361c566837f1532029c05280850106019c0328819137e222448589df08ba10dc1b2883b06561ed454e881118221ec2274c5e109d204c2438c9cf10e1306660c80809b170af415bc2b708cd362625b85e09b0f029c052806700ca1f6c42787b1102136162498d83954a18345584d8186460d9a6bbc9511aed35fe3bb8c009afb1f1446f4d7b90ae2ac26bcc0cb068d35de0fe80a501421c9c3948703050e2b1455083b90c22181430e8a95154a2aa45468ce1819e33826bac3f108d135ce2fb8ab09ae30e6419283f1068935be1928a9c9adb21445584d6b8e7e2a82448c89100c135a638185ba9acf101c1cc8d65904e358e66888189ac32fdc4e14d5f90fe274c6a44d5d850a093454c4d5b850e0dfc40c4d598b3a355e06785b89aab215c5604d53873e20626a8c87f13a63002437c42b07c921b6437886c9a9f13042ed4d4d8db61a426a5c9c9192616e26a4c407104d351e06783469a8b140c5504d4385160a3c31d863902b2057428a850f182920fe218883e928b27344a2442588fa15042594423884a01bc2114d41904e274444489df180934fe12682849a7b15342574d2d9a522d843008b5c9a53181430b8b869a4b15342594cbd997a349457a873d16c534963a4873b15fd346e5c48725171532f665e8bb899cf284c39b874319cb28ac3748a26998b2e542fd8b82997b2da43a18b04997732ec5b28743160132ee3948cb58e562bd2658c6510c9217d405f867702e5328e2f784f30be9307633b8c1c932f20a44e88889132e26c43ab8631102931a61cc881898cb090c1414c43848a0de24fac23106c9250651687771449240625b82310e45237e21b883a910b322c2df487784620de222fc88912b6176a134c26908be28d2439c3631045117e1bf800310e627f21b1cc8113a109a651a8885140a03cc22f82691442216c42f8855147228c451e8ce5085631a2134c885140a000c4fe8027004a0ed41de8a0914020c8c1a488ff1202222443f89b113be237c4938269147a25044f64269804e008c4298a31062609a41b1884d10ee119a22fc45f146927b621b883c91f731ac2ed48dd938a257a45dcc210bb5227e4f0895a910b000c4fe83bb10e7207430d8a2088c30eec02cc6091039000e65e8a35074a016407e8a09197a28d4079800308c228f22bfc41f083a339a230c127004e009440c89c110fe24044a889d319d22854510846110e623745024461889628344288857147228c41fb88250efe1dc42bf8a24800732f451a8027004a008c40c89bf13822724444887f110a277c48088bb026a2884001834d08c2101c41d8a3910ba28c43df87b914521bc45164003997a28d402c88191442270443f895119d228544df888913be03f4504812701e627bc0108a05000628a4439842b107a1a4c34b8a1d0cce19243748c43144a038439f85cd0c162842439c9f713de00841bb83ab140201343a3874b0e8228c45088a250c161644638400380b232f451a8819140a03f450489bf1112277c4d880fb01e6328c44f887311f6000c65a842b107a25062eb88148007000c00083350e4e10c4512883b0f8a15fe3758a2c80b303cc65e8a35143215fc02c48dd869a214443bc407147115fe1cf8027004a008c40c89c1139221fc442890111760d341a4813508c2204c6588a208ab3009c0128323193d016665e8a3518ca282450280f300b228f4510885714621cb46948a2880b332f451a83a5140a31945048a1901e601644fa8029004a008c00089ed103226fc4e089c71392222443f8883110a277c4a88941117604d40d48107144222bc458886f10ee25244508ca31452237450a8d1b0bfe1b5450885f5096e13ac2ab8cc50afd155e2ab855891bb288465d85f7085617bc1be86af11b9)) (q (ReplayFast.packedGroup 6 0x1cfc3a08ac115422a44608882313ae27144a989c30b6e20642438da91b6a18645464e458102040c45189a71165390e19283449c8303cc2f04e3f88960df24c2cc8d130938f61918c269c771ddc4114ddd8eda208a4c2c8891bba261271cca9d1c6f194c66e498580c6019c34888a1130a2ae42ea80a70142291404386db10be2b0471b8aa11c721c9455a4e398a12141c24f84e29c6f261455c8e358e5e2b024c2c6f1130938ce4e289530b6d381e3bf8e069c6327144a94e078926360e2db8bf797ee254a4c2c98513bf217c5584985911226146ee8aa4930b2af46468ac915821dc403380630ca616bc348882310aa274456689e10f72277c41d84371532360c548873d1c0d257e4e289849173271445c48a19112257c4504e2f886e37c26f7c3bf103922864448ddd114135363b48650914322845628def15322b2403180670ca61a4442f885515822b3421b8d4d1076278c4ea89d31c2a208c55e877f0dd62ad26a6cd4d158137c61918d49070238a26f7caa911422b1444486531562199c3008aa51bde2a345648d6b19922a526b5c407019e0e5c6a489d7138a254c4818347102616e2450caa9191a2282636c5f917fd228663688a1102e35ac4324c17810a01944fd8a45182d35ae6dc86db0bde17b408c8df109aa1ba46b54e2d8e7e2ad26f8cab90e661c9c5508ab5099a37c2450ca9918da2b3456488a11582029c0528653071a10dc40c89c1138627544e289d313ca208c41d876d1b3138ae6ee88889c53275c48783669c4703841ab4915925a24526fcc437071a32aa6aac9c513ca20ea636c8a11582213c63688a11aa937c64fd8a450dde007a6f0c01b017e356a636c06300ce1a444508ac118da2ae46c3c6f11b0d35ae6b58ab49b0f1ba46c34c6d8e4e1ccc55a8aa10bf231b2450c889114237763338ab09b931da41f64d4d8f7e1ee46e44c1783f6305c15348a19112257c450806300ce35326d9c01b09b204742fa4d6d8efe208a6aec4930b7d334e215883a991b22244afc66b156122863a28d5d15412226031806711122ad445086890d1e217442d8ac10e722b12450ce2300c6019c3468889155a194c450895f1589228655a885f11422b04554873b0e4a37e24afc0a7191a018c033868d155a2b244448ab50142194c39f87390e4e2a845608ab90a0e215c25b84d5159a2aa434b85a51822208c4af89d69823029c052876d0eee20443e98abc91432b2455a885f10aa2b04566877f0d2e208c4e889e113be37c441c4889991a018c0338c110d1a1a3c6b68c8d1822018c033868d0d1e2ab456488891b72194c4508ac50dd22ae4636c73318d929061f78cd29143217c2f684b7114123663da883a91432b044508e151b6522865608ddd13a227844ef8ac11482025c3748ab90f7e20ec41c81b908721a6c04088a1137a23646d987bf13b226bc4ce89d7138a263c3b88d0f0eb207ac398823e9bbb27444f089df086e20ec3dc8db38dd62af2444cc8d00c6019c608868d0d1e22246b6cacd10aa215c5628d6d158122265568c8d00c6019c608868d0d1e194c6d9888892bf27144af85da9b670fbc55486971592209c4e889e113be20e46388aa11b662b1442f8df1158136ce39986e9157135b63a28c6d98e22a82444caa9155a1a5c41a85a5191a018c0338c110d1e2b243298c6d13ca278c4e289d51386274c4b4863b02aa22246a48a95199236cc5624c6d810a020c0328063107a10ac2188a9d07ca0f9c0ba80190dd60a9a608cc111062389c5628c8d155a194c6f08aa11ada2b346368aa91abb029c050872d1bba141a636c0a5014231b440c872d0e8e0dfc1c68ab91aba2a42636c6970b4a27044e189bf13aa27144f0896913ca31b26f0ce270e8a2b12636cc6d0c7620f40aa842b079a3782638c0a7014231c24d6c9af1359389e42d8ab09c4b054c5464e238cf62ac2646c6db1561255e4ab8c8d068d3886218883a9c3f1efc2608e1d91f620e261cc36718720d9270dc8a1010138661d38da91521385e39687391c0e2ae270ac7711045384e49384689c23006c0b88d5a9c1f1cec5504e0d871a382a704cc470eb121fe43f8e089c17358c6a44e0993a6208a703c6e9156938163758be09c0716946d74d339a660d12700c653104d37fe1fe88269b7703cc2ef4db390320e341d28dbb15322a3408580e71b6537f61f788269bf72774484834491132a645668085010611744f689df1112274441383ef07ee37826fccab91bb22a826fbc0e702a537d61b188269be70d8c41c4db5814e028439f8db49be322dc3df8dc89bdf028c05081131bdb0ed40a84c9181e632426f5c323068937a6070835a9bcf0f141ac4de58782039c1e24de38ece0fb2678c889085633c26f0c3e71539377e3df88389bbb135455c4ddb9112277c4f64dd9814e02846ebc4d50c0a141a6eac6051039374e06783489ba310dc4f683651b9f2794487c9c5121d37364e2898e9b9727a464985b69b932ae43788abc9b8f044c0a84dc5871a2a626e1c3f107a937064b1897f122536fe00c801b0df536f64ae89d5136530862ce84c10926176c61085b6988329144fd86f3188136ee05180a106fe0e940a88a8c9b731b4c55848bb917636b26dbc209069936d62848aa09b67028c0508083148a047c09283ad02a536c644f89be9b5f03f42ef495592aa0d1a6ccc7b51021) (ReplayFast.packedGroup 6 0x17641b44a3b83e628ea52cc20918b929560708a5186b20d5c169822a949b149c290864109621722524c325072a08241a24a45885a0e242334a438c22207251dc2c70451287e195842d071208e41b289f39a16119a00fca33003d275650d89d4939f285c4e749cd941627324e2ca3b138926f651189bc937728dc4dd49b9947e26e24dbca2f136d26d650989b49367281c4d949af93fe26ba4d3ca2b134d268651389a0932b280c4ca497f941e25fa4bdca1f12f502564fd809492e327ec4b8496d93f225b201ec02b007900ce4f880329247008449149ef805e3a1a4f0c2f31d1101460158050809b00ac026404f8056013a024c099006a012204ac9f30129005e00b8094802b005404a40138026025200fca7d003d2756532801e939f298400f49cd94aa007a4e2ca85003d26f6536801e93772a0400f49b99512007a4dbca79003d26d652e801e9367294400f49af9492007a4d3ca75003d2686538801e932b293400f497f94b2007a4bdca69003d25c6522801e92db290c00f408b8116007a044c089003d010e021801e8083010400f403d807a007a019c033003d248e4f7801e811b023400f403f807e007a030c92300c1002e491800a810325ec040487992f621e244bc9a7112d21ee4d3887a90eb26f443a4969937a2652468c9bd11a122c64de88b0915726f4455488f937a223a4b3c9cf1341258e4e78970928f273c4a348e3939e238a451c9cd114523864e688e091ab273446a48af939a22ba476c9c511d911e64e28478926327544d9492f93aa25a248dc9d5123524b64f08966858724b4161491f925a247a45ec92d117922964bf88a491fb25fc4b648f992fe258a178c9af05e1226e4d7889a902b26ec40a48ef93722052476c9b5102923ae4db881488f324bc23c48a5926211e219ac8fd0669228e47c833485e323bc17842c391da0b0a44dc8eb058502064528080912f228c04040619136018244ac89500c121ee44b8060801721ec005487990f2002a43ac87500153b663968ac114661cd458282250e662da425586ed14fa1bbc00f80e10ba20d6c0d0871105ae154403a490b8726242a62bc38518ad2ff601c8bfc9da720645d74e61808639826d9c0171b6515fe3cd857e9cbf010c72f4e81877a3a022acc3870ab1313e0218c4e820b00dc0824315813a0c520ebc09b03ad035601280d48423009c108420d804e0832109c0270425083e013820e820f00dc0834103806e040a120c039048108fe01c823e899300ec26444c78076131a24cc0290931314e0148c52892f00a424b457d813e15f2024c0230091034e01280d29d0f0b1c7434e89814a3b4a660c043198134f60188d3c9a4b00c46924599814e1662271c04309c5137602184dc89c3010c27044df8086137a028c03d00a1166e053859a8b27029c2c94597814e165a2cac0a70b2903ae01680ea81db00b407640ef805a03ba18ec0a506390c86052832083bb028c0ee41e181460782026c03d0099078e05181e2809f00f40274c55855e3152622c0431889047601f811c823f00fc08f4123807e048a090c03f024109560208254824b00fc09244af806212ba078c02d01e10c7e052831e83bf028c0ef42598082096212bc04104ad12ce01884b2896300c425844b5806212d2117c02f045d08ae017822a845b00bc1164229805e08a26dac02d1d11256e2a08db4884b00c4212490b81fa20644df89e11216256c76bc36b06ce08c44098d899b121c8a76ac21704420a9a769c2c5063d3b460d086911d9f01cc2144ecd8a4a1922765cc831aa53b261b28dcf10753b1e02585069d8b14942bc499d935e2672761c4d50bfe13fa760cd631b393afe221883a9d7b012c0a94ebb990222da3b1c7630c9d3ae61a28903938a240a75bc7711d593ad62d288fa9d671a5c5b94eb1938226664ea8998938727144e188189d5f12a43884ead9032274c4e04eab838e0f9a754c5a516e13a9e3c8879300e93a9614e83e4913b22740404ea385960a9a750c40f104d3a7e17782ed06c93a760c58346913301844bd88989d371a5c2d285da9d33067c3734e978ee2209274ac32301fa0e141b48dc10bc53a4e667895c9d2312dc2f64e8f916e0d8c70a487190e2002a746c0c3068d3a2e4098dae926b273c49a4e89817a06440774e8783e608ba742c1f707c93a0e15383e49d03012c30e81509cff03f456c4e7d98d636ba73dc04b0a1139e61b1882493a727544e988249cef1f1441c4e75899a17c2739c6bb109539c63298e149cdf0fbc4124cc38b4a2dca3d5c79f19851ea63d480730f5524e64e689389cdb09341ba4e6b865610f41ea4e6984a20df2733c07100de1eb222cc1c9039a316222bc459011e115a732c4451aab1a8441e498f9aaa263a731cafd175a2ecc5a583130862119a730c4dd0ad215d44084e5f8892311272ec2ff054d396e342868300e91a0633f868100e909e613c85089cb301c403984209caf073422d4e5586b20d540ce80ec9ca70fdc5a84e518712393e195842d06c926ce4d988149a4701046914e4d805a00c42e74e4b859e1082724c32506462ca2723c5fb0b9936f654080949b2336446de8dae913b273444e4db588fa14aa6d4c02d033a1e8a646c8151b7a176a2bfca270afe2c6a608c02d006217424a9cab9191a2b244c28ac5156a228444486531562199c552859d0e72))) (q (q (ReplayFast.packedGroup 6 0x20f4681883b1f5e40744be89d713a227744818919110e3ddc1ea846903663ec67f881d692fb10c45108aaf1e9a20ec5358dff0cae25f45248f9d174d3d361ca83fd064a27944f189eb1206333c48d88871eee37fc1ea84690cae197c0d38fb09a030e5421883fd0b5e3f5468086271e323f346ff89d713ba240c4438f4d18b93f562d7839508620ff45578a21064a20f44f289e31206333c1a38fcf0186189c7ea501d87fa0c941cd901d11fe242448c89dd07aa37fc0d986571f4d3f3619286530c56391c1ea80c31f9940964818346a04715f44014e6395fa2abc5358325079221645d6843107e20e547318929124e2494481891b19020fe472183d507a620f47efcd03107607fc0d982e917f21ee47ef5021999e243280fcd311bfd40761cd8d46a03734c41a350198956173a80bc5a70bb540566678cb8a02703cc7bd5011896e403e2ce85daa01b04541bb500b8c3a20726f6c1130c1237b2804c60517fd401e2188f3d87e23cf2802c6111f75400e7238feb0c9540062b6852a9fe73fcc3244fff95fa2ebc3a08735174e3ff63748ba89ff703446d64ff991c20a4a7a7c3f11e9d3fde0e380c09feb3fac3274ff3838e193a7f8c89711993fbe07981309fdb093c1ba4feb832202f407543fb864a0fea7f4c23917853f9e49889c09edf0c941a383d507a603240d98f6e9fcb033c6a54e9d8f2a20ca1fdc3fb1d393f8e78d88189fc314f44494fdf91c60a4a6bcc32507f635e27eec3ff104a0ad41e94f3986563ce27edc3d307ae0ccc0b04fd98a7e164a7ebca950026005c00a89b29fab2e5c1928dff0ca6391c78c8b87107a16947924fd38336054a0d7c363107902ce0d780b302c134065578a2114d60c941fe8fcf13ae2744481891919020d1c1ea883b107a340c0bf80ad1f5e06cc6804fd1918205827e7c32507fa37fc412853d18f63f240c0818b07aa3f361a38fcb920624727e4c66310f625ca64ecc9d068d3f1e00a89949f8b00544dd45598ab2282263dc32518f52fd65fa88249f871f145e24fc18186391a7dfc5fb0c2a2b6a011c0250046000c0984fbd89561c427ddc4ab0b913ee672183f91f6f07fc60a4fb58b5202cc2ef4fb3894a17227d8c32507f20d1c43d80ad118a05827d7c7cb0f9e2eac7d6c6f117513eae45f88909f4f0c941fe8897113a23147d38dff104a197c330889118f70fe415a8c7b11fd3e9e19289d713a2240c48c8fa707a93ea63048f549f4f0c947bb8347019205827d2c5a3019216e267bc69f19ed158e2b185da9f471a7c47d8d38891722742458bf89f432c843df8b1c9f3f2c7c3dc8b208917224424588709f3b1ba43758f9b97523e663e28baa92fb0e541f88431064a23fc4838d1d12323204649892707aa0f4c41d883d08d2119c0d982e90aca05f4187889d17f221f44638891118225f40eb81610d46033c2d48dad0a7216ea7cbcbad0f722eaa7cac5a10b4621c265cc90d13c60d9c41e80f319713e4e2ce8b949f2310b45a04f8f9f1609442fa86b91ee53e3630384d50be13e2e12884db1ee53e260aa864a9f0f0fbc0aa83d49f0b168c0648d4a8917168424585b69e53220448e410586ce3a7c794810491cf058447382929f072ee43dc8bb69f0318142844f7f8b4223b27becd21068d3dee2ce85de9ef316744764f77864a0fec7bac0d1068d3dce00b801300813dc63ac85350eb93dbe1748d009edb15bc4ad4d4b9a9620627b5c7cb10753da648f89ea9ecf2ea43df8bac87f30c941fc4f658f7e30127b1c5a10b4621b27b0c69301e631627afcf5312623d762d688749eb72adc5398c189eb31d2c5b14f578bfa3d5608985ee9ea716ac4984f5187e20d1a7a7cd711e9b09942334f4b873a20627a4cb071e7a2f4a7a3c31308cd3d16089837687f30fe47a1c2050689117e22f89be9e8331ac41c4f3f910e27aa79ec313072a119a79dc8ab11853ce621e83669e6f1f1449889e310713cd6220843f18311de610383f3061e0a2c3bc415d82ba3052799c8ab11293cc629e8890955b2ab400b8013002a25ea797c313143d002e24c800b126d3cb619289309e573c7c0af47798ef2226a794c8b11c353c9e7718f259262278a791c03b0ab6131c005893e9e4312542db4f1f91822fe278ec5a50bbd3c6e1d1839915dd29261f88a489e332ecc5cb8697170d3c5e19583649e2b0a643b54f138b9e11ec2f84f118d861b1400b4f0f8ad615cc2834f0d9df6120c2f84f0b885a3c261fb84669e0f10b41ea4f0589f22042781c9bb134227344db8bef19a23672780c0fd0bc53bfe59c877716693bf65df874116153bee021803f0be13be60e581229def2b547718ad28b3315ac2cc4ef58ade14b2779c57309c53b967728ef1886220f2777cbd10eee2efa776cee3167622dc59c4eeb8f6e1d5a774c1c702e53b9e1fb8d9c9dcb27b45944a8195022f2c3bb8bb89dc710f441e4ee1969e2cdc195843d07a53b7e04786ce8d9700bc01683588d8f1b2c04886c69dbb023404486ce9db7072c08f4e89894e140261fcc3f17553a1e39e874717752a260fa835480a302840284a85950a2bc41c58ace950b0e841c48ad295031dc43bf8bb694fb2cd452c8b0c94f32b7407e8b3094eb1bdc37c801e94e329b434685c894db173c0cf85c894d304641bb4a6581ce053252ac01914a929861fe877f14b2297669888248bb3) (ReplayFast.packedGroup 6 0x227c68a84e8a24700340078011138a282c88e8a1b01fa448c32991211be1448e2038a0b223a286c07e8323070200c401685d3142e033c1a388ff181a0d9c890c437223f215451f511d8c02393450b80cf14160c8c1c0911d068e347442a8a3f086e32e288ec011001e0034203885b1389446e1918381019e44661a3890313ae352274ac23909823a5288bc7b9189944563e4889ca1f71cd487d486f851221ba222c44506ce06dc41e5113815a057a888c2fb054d443e2069030a21b111407c8366a21720646d885e0a21300c401585910bfe1422883c031005e1c42649c8ef102a324c48485bb0e060d22882c031005a440e33885d0924321ec49051018d2e244c47c8daea1ff197c41150fd997e0d1a28bc4750a2d339639c872d19c943ee3748a2aa1f3012409850f788561a4c42550f58f821a7c420418588da061423350f390a228fa878d0ef08d2061c0c18daca1df06340c48dac9c3b1a7c70e50ed87ee2092875c3fd1d5943a66b08818a1cf271442e8a22a1cb0afc60c444388863a7c41d50e390ae288a870c43706c9437e40c89baa1bb07340e383e8a1b722046c650d99ec6233c10650d782a6053c08881dea1ab01ac015802f05060a1c17a831ea1a7322c65c50d18e562652867c407068d297652e8346a19b1cf451350cb86262912864c61b1039431e42d8a22a18b1a5c51f49558b3a033c4aa8daea187054c0a781bd03bd43063bf801ea17f12542478c14a17b35244d950bb98de274285cc56f0c9d42de3c48409105542d62fb85cca1670eec858c0e706ad42be038806f0f6142b61f7835aa157130c2628bfaa153107420f8074a14f10b41b390a5922a20524abc59d019e255c2dd50a38b22141a850c47b09c5427e2d288eca13b03f4576509b85960faa84cc3e705920fb284bc3f71e5d425617281eb0521424e1f383eb05fa3a8a848c437064638a4600508f88160754237494d86ce41cc21a889c8a6f2094411840b081214dc4a64a4da096199c7f5864b149a193a846c449023d422e22583e4a11314c424b50879562005400989bca10b0c9c4764c138406304a841c453023d42062068789104941fe1938930a0fb0ebc1ba50758076224c83a507b8d861fac42550798386047283bc6f30dea26da83ac56103722fe2839c36705d60da2838c24d07660a0a837c0c506520d1a671c5cd0b9e0684671506d80961412835c4a71e9941a600a8017007d419e34d8d38a0cb00b401885d2a0c717c42b98cc0a0c31a6c41c505f8d2e2e2282ec59f0c75410e05d80eaa07721745d143f987f2247c582843120860ff44f18ccf104a1dfc3b88aff0dd62c0a61dc0cf1aa630ec1a35039872e03527efc1e905620a4a7e7c62f11d938763e084bd1c393f3639c8afe9e9316742ef8c7b9b62206248fc3f91fe23d247ef8c7b0862247a650cca113a1247e1ca891e9f4f06047e4491f9f9e3f3448f903b1f4e249481c4fa79bfe1984819865f113223a41fe88250ee2195c192891919023e9c1e99041000a0a4a82dc8dd0bc1247e81d8fcf123d40ee1928c751a3a249c81c4fcf94c22acc39886e9156d247e48f8fcda076277248fc3fd1bfe3f3c34b891f14be3f345315057819e04c263dcfdf14f628c455f843120ae186c3068ae716fa0e6c63d5057957e28c453d9057072a31ee1fe832518f6275c4e889031232320462e834707a60f5441d8d0303fe03240d982e91c363dfc43a4c7b87fa0c946ff88250cbe198463d88991126268c82d878b14b223fc48c8c8107a60f5441d8d0303660ba45fc505b864a41544818f7f068e03247dc5055923a279482a5057872a2df41fe832520ae275c4e8890312320d1c1ea80c320962e7c82cc63311d9415e5be8abf14620ff46ff8fcf0d2e3f345c74fdf9fbe0ff41928a7b14622afc218883d13ca278c667891b1bfe20947ee83d5072a060429e889512060ff41928c5d068e07fc05688751ebe3dfc7e4491f8d3a1a6c1fe83251bfe40cc315865b0cba0f54449891f17f227ac8204fa787fa0c9448c8c8107aa410468181b31f4d41561e987551075414e4f288dd1ef541462ce845ea08b247c4ee43f99fe241141fc885b1611413e2dd9049992623ba6a3c3971a8d0fe682283251fe2412442d8a83158e2f5421883f1072a0fe2826c47b0961412e33385cc914f229c3515049a08a3fc442d8fdf17a9411e240856d09b93f7e1ca8fdea08b3d245838b051e3610c464b904390761ee43df8b030de22c027a3c6b30d5e3dca1fcc3f91e8d410621f87c31075335e3d28cd6a07f19ec2e6503d807600dc2f0494d8afa01844a6503b910e40e62188f469fbf10c47a38f3f10793d3e3a58b689e9714842ca4f499e9610c47a7883b13d6221c3a38f489e9f3d2c3dc87bf0e8e2f343788bc487f324a449389251206246c64083f91c860f547ef83d29e8f0fc47a34f4b97a610c47a58bd3073a27044e58d1d110e3d3a81bc60b0cce3eea5ffc5ff17fd3d261f88f489e9f3d3c5e95035903e219a200c401104d40ce1ff90318f0a2092817c77d10493fc67f88b18a05b181c7aa502b84723c5a814c5c9204f11f42a084b0a03b3fac2e84fff8c2240627f8c97d17653f562cf85b6897312e480b4faf89563d362fc85c89cc717f42e64d018ce217324bec3251ffe29ac5108aaf15fa398c5d883fd08620e546808b751e9a)) (q (ReplayFast.packedGroup 6 0xcac4bf9163138a455c832882713ae220440c9128a0cb02ac503802d005e0d6c1f790652253217c51b5065801a003c00880ab140e282c8a8832b12fe458c4e2865320ca285c32f86611cde28fc21b915713f227c40108819138226fc4e58ccf1902221c412883b1a0620f4234846705c606b415d8c189cdf288c8949151001a003c00880ab140e282c195897f22c627148ad865320ca285c51191470cae25ec8b383ef22ae21544dd88191396221c73780110d56455c036916508d2289c0e886e70dd619242b3852aa2cf02ac503802d005e0d6a8b2c00d001e00440558a0714160cac4bf9163138a20943bf9128a2c700b40179161882e0d6a8afc9af22bb03f41b5515b8156281c016802f22b6451e511915713ae220440c9146a2b742b44135159891e16da8a8ca231416454421b8a3f001a0044007885110ae271400f8e6f8022003c0068e6f22431dc43bf89b70dd6289a737c011001e003489089bb22ae20644e08ccf0156281c016802f1cde0d6a890d121141545468a891578156281c1bf86caa2a302ac503802d0022003c006802f22a2243c48a89291396206451b835906b60ee41f7899508ce0c4c519915590be288a8a8c011001e00348a889291102437c8a88927199e282c1b380f30156281c0168011001e0034017835906b60eec1f789af01fa27547268a17144634644bd885b138a454e32b88269e673ccc069515194160d940558a07005a00bc1ad83ef224e119a8a7c59f0cae16e27a1c4031e85453622683e4856f100c15b8344a297092c39140ab8156288a8a4c7d510d545162fe85cea26f216451950739a922712766c2a107d913a6468820e815701ac034833720e610a40558a3f001a00440078ecd13aa1ac427489ff22924514505806b0022003c006842b085a25fc1f2913710954526301802d00560764088814aa28f215451b514594160c8c1c0800d001e004483989c509d227fc76689d5015628fc8a280f306ce24544e5885521bd45162038603005a00ac008800f001a052c65b8d1903a2285c4bd84690cae44ee6af892681570034007801120e6271420384e913fe3b344ea860314160c8c1c089f913e200b4015843722760d9c079814b03a211a44948925120632041a3883b1a0611140558104a277101c4fc89f1004224344878ccf1a3a24a44f28c011a920d148968469107a20ec68182bf0a7a061c17181ad183141ce0068011001e216c839513198fa090288fc30508b93b367669131223d44ce150844d07d944c6008800f001a13a44ff8ecd0c3644c450b859d14160c8c19b806b00d244ec4e28429214a13a44ff8a0b086e101c2ce8323070200b4015913302960744234914391da24a28a0c407086e0c8c1c089e513d6240c4878887068a0d9489fc25d225944f632b8697035e352289dc85b1d9944b62038466a1cb0a9c1f54ecd89d227fc008800f001a26ec766861921ca44b451f4fb7840a3eda7bac4051ee944e642889c4a25b284c3a2912990ae28ca893c309046200ac01782610502280a683c8191a0e11a225ec69f097a176a872c00d001e00445059131142e26ec1c088191382333c68e89bf1902303464584371396221c878832306ce0404872912713894396505843706460e044fc89f10042101c41d8c011a920d146818e9f0cbe4392893c011001e0034839d12713753b3619b84e913fe175489483c10022003c00689bb04b644c450b859d1416175427489ff06460e044fc89f1005a00ac010800d103227044df89cb1a3a303444f88871d9a44b40a580f3024a44cc83983690bbe17840d283ef0ac20d1c1a28e1b0192079c63e90ab048135d61c0842d1ae944de17f80950fce0a9a896c1d114160c8c1c0802b005e44b41b2846d04620c2414051358f7220ea896d12d14153b3650583811032272c44389bf181a13a44ff833700d601a4016802b0022003c00689c50852101c8998ecd029544ce50585d506460e04008800f001a03cc09281c306ce072421683e712fd3b3627489ff14160e0403580690022003c00681d103b211a4215842d086e25fc51f83e707ca05d4355884b05fe1b7c1538ecd012944c627489ff0c1e3932894c02d005600340a781531c1b06f409244e9941638340068011001e0e0419184e9137644a44e2911d139e30463298c10a25f00c401685f70b9544b621b90f2a257123c43a5129801a004400784e91376288c893c85d224b339400f4f85907a340c4534e0d8022003c00684e91376282c1c08e0d142e033c7c2897b2247167c6a54f8594460034007801114160e0419184e91376383450b911d138a19ac06781271b1a30ec7c28d4b13820fbc20184050b3a16846458d1d133227542df83490d4e192c32490790a16448c4da85ff1a31448e4fc89f1004235742488a27112a3a7443a8833145e07a43b6875aa23b101c61d4e0d94460044007800d006200b4706897b0cce1742706ca0b223a10dc51f800d0022003c51184e91376214470689c4a23b448c892911d147d4496008800f001a13a44dd8a0b0702325c4f6512394460044007800d223a28fc34b89d50bee393288eca2314160044007800d10a227146f880f301fa32dc4ea44e989d2288a483c853146513a642d8a0b223a286c07e832307020044007800d138a101c891860d0c2e285c50980cf0b3a255c1a388ff120e) (q (ReplayFast.packedGroup 6 0x1bc44db4021819e01a45138337024e025451b803100560044007800d0042459c68e89c1005e26541e38743144626d430b85090b22202c00f4021819e01a45138337024e025451b8011001e0034010825b04120f1c365895912120d3420389c500d2289c39e91368d97434451580cf0042025419b812704b60f1c365888d0b751b2e0348a270022003c006859d13aa1b2c3a18a12911b008404a8337024e096c1e3881b00d2289c0108011001a003c24989b5006200ac284880b224e28ca405c06921991b2e018802b09aa18142824021a1a228ac04a8a3701560044007800d14060ecc4dd802f1382272468a8020805f0044007800d015602541d989bb146e2062010ca03019e01a4513803100560044007800d1916347401083491eea080c01784950926123c4da888d13aa1354365402f991602ac1268069144e00c40158011001e003401785bb0b3a1cfc4ea8739136a135414085031466202c3914021819e01a451389f90042204c2dd84950926123c507888b112201240ea8134911b27e44f880211122224c436888d01ee43e28b3c40304160d328b2c6bd0bdd458e26f85f4a1a301a45138011001e0034055809521a20ecc39389baa2bf0044007800d0ca619ec83950d180d2289c008800f001a43428adc5e1046203cc1be51578ca635228aac0fb0d323dea8a8c6db0c9544be17d83eca2531a7441e5125886242b2884c11b06f9441e20780cb069934e634f8d38a1ab1c9400f50c58b4a4352856c7c5107530461848810941f27c40108329064e21b204ac011001e003486289bb012a4492365d1650a09025604a800f001a004486289bb215a283c007800d00221b2c4d983f1218a26ec0348a27146e00ac017842b10321d044e58a03110e0a1c50bc30908cd0256008800f001a02544ea8a17136a44245114a178022003c00690c5137601a439f8a26812b003c0068011218a26ec0348a27012a1cfc50940959822285c008800f001a43144dd8a37103226fc44f859d015644a425b85e1220e03cc515837706f2094c2698449012944a6018802b0a06449e2c88a22a20f01a43938a2690ef03cc43b50d58d2e177a862ca23001e00340088069144e217c00f90d51c171cf44ca4c11982233ac5114c11801e003400886cb136628dc4dd8a23182244bc329867b1c162712608c011001a003c86289c50022003c00689bb146e20644e08ccf001e003400886cb136630446a450f388763062862c011001e00344dd8a37143620644df889f1902288c055910512f61694879837701e6177c42890c4a1e70034008800f220a25ec21590f321f71a5c41e50ad80d2289c05587270e8228ac7368a02946f003c006801106fe1b2c4d98a37072a265251bd0ad146e0dfc8aa90d4a1c702ac015802f20e1431e2ce85e0a15b0dfc016802f07320d645034f318fce1afc4254e6f835606b441e490785ee0c7a437c0cf229d03d608986031a3101b66b18c0080d70c0412b406980d203d48638a3680d301b44838a3f001a003c00889c501ea28dc73789b300d601a4018802f0e2210a43b6878d0dd2300451789a713b227443e2899d190238843ac883b10de25fa483c0f5146e241c3fd806c9cdf02ac016802f075e0d62036c06b006201b401787110dd61eba6f3c31308ce33964128a0b999e249a4fdc7b91c4103d6008800f001a03d487d899481eb003c006801113f626cc1cc80f493f702ac016802f0aff0eac1ac40f580220034007802d005e03d41f7835b1366101c4e291250f36441a07ac031005e03d43b6871085bf0bac16f448b83da079c1a242df85be119a07ac011001a003c8928011001e0034883879b091502ae4fd802d0022003c006802f0156281c8ab91291376339451980f5144e0d6c1f791070eda15fc245cead138903d6008800f001a44a44dd90e31416455c0558a07005600bc40c89bf1396303444390ad08ce0c248a889b522ce286c07a915b050e08c41db915e81eb455c8718011001e003489489bb1cde20644e58887215a11a48a889b522ce286c4df8c0d01ea119c89382bb113e270464589951bce0c2c50b9163091627fc30c8a22891716748718a0b22ae27e44f8802101fa074c6d7836b0bc21584119889d1e62122a8b3ce6f22cb17fc51140f5a1c6282c008800f001a39bc8ab832f06ce03d407f89ff0c0e27528b1c011001e003489489bb1cde455c40c89cb110e270464590e321e2288c2ff89d4a28f0cbc2d18930a24f0044006800f22ae438c89489bb1032272c44390ad08ce449c8a34de7a25239bc0558a07005a00bc3098de6a2b700ac0178280a2a30044007800d22521cfc4dd514794160044007800d225226ec8ab8819137e303487180ab140e3c5c4bf8ead22c62712856c0ab140e00b401790ac99cb0044007800d225233944dd512189123052871c0ab140e00b401790ad224228cc505843721c628fa890c011001e003489489bb141602ac503842d12fe458c4e291571d5a0044007800d224144a673780ab140e00b4017881b06b1419607e8f7a9daf243c46e8ed69cdf288c006800f002202ac5038a0b22a20cac4bf9163138a00b4017835906b60fbc832801f1cde44844124e6f941639bc51f843722ae02ac50389d713ba2204443881908ce28dc18983b9140541960558a07005a00bc1ad83ef14160034007801122a2) (ReplayFast.packedGroup 6 0x361c6bd88110e36140c8d2860b10c90e764418985073a207c36a8864873b220c562839d15421ccc6d0439d956236544418ac5130a2b341ce8aa90d26207c042808300ca021c03386a7155a27a47dd8ab50f621ce45608883158a029c05280a10e4e2044283871b157127a64418ac5157a2a9470b859f0cae36345468d6f1882305c55c87c51072278c667882719ba0fbc4f48a9c9adf2af44418ac5073a2aa440f80a301420214041806500c6021c00c82a7021a052c06c8f8d1b6a3f5c2148ab907d635bc79b4e178b3e195c4e089bf199e24bc64088230c721d4c41c4d9591062b1437886eb1572360e3938ab49af7019403386f10dd21ec24c2c9851af62b024c2c8831c2e2b12441c985110636524efc7711b05220e4418ab50dd22ae44ef8e349c1f195c4114883910646826ecc81b0509220e37e8985014e029405080670e4a1cec39e8ab915422a443788dd90c3a18445548a8d154a469428188830e3e033c14283b9152926164c280a7014a028403280671c1e2a942e485cd08fe277c56091a9156a12c48d586f518820384283822f0e3e0a0439e8a90a35746a455a89df15821c9455c51a993be2b044c28e0f154a1ba48028ab90e5e2a828d3c7f91021468e50584689c4f1b342f74e0fa342389c55a8e0f00ce16bc71391a3234b11fc25951a3814e02842844e279c4e46864ef8ac09c4f1bbc376897100ce021c375852b157a261405380a3010a020c7138ac90ee22ac437388550d262b3445b89e3199e208c412865707ee2ab454e919f82e2193a8cec2590501466e23f84b0a33311fc51b51979262243461351958b4a3c9487d4e2d8186352a712c9c117dd08ce196823321c10e761ce8aa1232a368655c86e91c5931c60a981510176049254cc76d10210e768ca8c7112a6389455a8ab90baa029c05080670a0e142425b847b09660e7440c89bf1902227c2f180f3107a10ac8cb8a8d1e022a641be824d1b41465e05180a10296036c6204e25814e028c3498e198dce2ac21cec0a5014602840428083010e0dfc70c8a8d02a2054c05d812501ce25c41288fd7050a0e745484c71a32a2ae405380a3014231c42838509154a12dc243859d232e257447c8c8b139216ec40c80c306fe386471251978b3a465455c80a7014602842ed85e10d2603cc55886e70ca616dc64589c110320dfc0a88e19151946562ea8713014e02840438733231e2a828c9c0e70b9946461238280a31f141c8508508a31b105c1f2518b8ede1d5a2ecc8130bb1462641389d71c62220447685b9067a20628c3c88708cd46161bc806b06ed460e0cf8d3d2303006c076517b86b20d540ce917aa2ff0d548bec413082a01d28bdc2d700e945e61dc83bb009945de310804d0a0527a61f283eb08560554421905d11fa27a277ac4851de945d637586f1166a1c9459b51718d7a05b4325516f8bf617227aec551034201d22d5c5ab1eb945b626a8c730e461bcc08686f5008145ae2c884d50bfe3b0c374916b08fe45b425984250a9e45bc8b8915f0d6645ce37381bd0be545c63ee86af0af145be3ef872305ea20428b6c5ff0b223b0c23f916b18e61bd44e680bb0b9945ae37485911d8611fc69286d318d945a6497863920ba20f42af81b1015a05fc17788971c36231443a815f066224c2795c63f0c7206c40c08f2aa2bf2a6400a8013002e273289bcc6d18e6072c08e51279076340c73782e317f144164fe8a8b113143e68a3832d10e9439e03089a50f15438e07080e902e942e685c864aa1bf2a3400a8017002626ba868c323219b0e041b250a9833a03aa834c7b7163d40ae80b836506ce08e407e8ae2a03f2bbc58e8b0d16423cbc5875017971640ac5a34f8f862230627c5c473202d003600690a89e8f00347a34f73801a41a266bc00d19ad338e0068ce29e1b00347c54efb801a3dca76ec00d1f1d022e006808a9d4f003476e4089801a022201fc00d007d0236006808c808300340204e5b801a3bea021c00d008539560068f0c9c9b003472d47ab801a1eaa340c00d0d01339e0068ea6983b003472a47a3801a1e8a60dc00d183901d60068074981700346054c13801a306a51fc1a1032a0fa251bc54f096128ce34b8838945f15142954a2b8c2603aa513c6130295288e2a0852894370b3c18f4a13832605ca507c9e5140f0e344e14a03858e0a924ffc19502e927c64f889bb0f1e007c3ca8739134127e61ab835b077208aa4f8c85b13792236350843b108120ae203882a901712542478c128d971c9c37889a68157164428140958bc215842ef4069840e080460a4021801a010401f8323064a273471f897e8023080c1938348801f407c62e400d80d2289c0558011001e003404a802113fe0ed41d886cb13750086008800f001a02540558021140e0ebc4dd8069144e0eac365c741132900b63c4802b88122092010c00d0022003c01089cf21a228ac51b802b138a00b444090df001a00440078069144e438c4ca88590e7a007a016c02d21a21bc4515402f8386047a016ca2f13ca275c0068011001e00844e7802b138a44144bd802d005e007c511915f216a286c4288a3f00631a5c45b402f801a00440078021139e439c015d0d1145600ac01789d7180100be8688a2b146e0044007800d1102437c008800f001a438c4ca8ce70c223932015c069144e0044007800d0eee))))) (q (q (q (ReplayFast.packedGroup 6 0x30344e0891b199e0fdc1958cdd21da40cc78b83d507a614f40c0877111220b7c0f58ff8a22718f431c81b3222549c608b8088a4df275c936ce311b2549ae0e480c084f7018c13d804ca4d324c465c52678ace3f62932c9e31809498e0848088a4c33fc458751cda39a208a92fc7251641497605b815ea4b71c9458e52598c0a385a92bce2106c643b292ac2470505494e30085eca4a33204710524f9262278c421524d9be638ea925c2d307c949260f78292a48f1a8441e81b50bc94916876924386c63bc2920cef1161d48fe392885f164148f6587832b161948ee2a1852a9b0b0e046c25239a176208a91bcb4d04122bca53eca7d15e148d61c0839515e1407e58783f7203d48ce0e48454a4631944324819502e548be0378690a45b2d4c3bf8b4ca457033c8eb5229817e05ca913c77f1a922c6a912c7290e4a2da2911cb21163a1cbc588522180c6004c7b95069964241a458e521f8e561c94582521d96ea195c5cb521ba432194432481950a921a4290cc5670a7e165a90bc4250ca219240ca854d0d2148561248374a427077c0f081970096053a908c19d0851483e1d983ed03ee095a87ed0fd184d48360318015002e004c4e2520b8a0a141c2a384b2a4130bdc142520797121cac57c520580960a12901c3031df5480608d85ee9df7018c77d4e3d80c61b1478880150026457c020803f06f9247e12d891e98770e7c61d43f9906a0fe2450c38b1141255619189548fe30e1471e47ef80c6064403a468b8fde024c3f846878d0e01c4345491f906a247a034c02700d1202e013880aa15700ec85543f9866e0fe24bec83512f944761d2911ca1230e048484955870a25527adca291eb53d0e1ca8f429e4711dc79151998bee40fa844c4752111385e2b68e168e131c248cc4a0383e6280a83cc0bf20f141de3789076a3ff14142b48508a3fb018c00a8013002e269a8fdce07165500be05f802ea3f32c1c1268bc4a3ef036c0604d2380c6348a77dc0151df547d645e8958a3e70ed480551f1890e1c428f7c4ab0ba1326e64d85b6a3db0cac49851eb887a3c5a6f5c407070237aa8f4c0c30b7d479e6458d92a3cb03141a451e3877620728f0c44b06e9477e08983ad06f1477600c80eaa3b730741ce8019230947663038508a3af0ff452e51d5819e0e141a351d387ee432a8e8c0e7239f0edc1ac4e2b86460e0471551cd9bb627428e5c3fd104947261fb8eaca38f391c05d8c58a38b18548e1c3bd1039470621b90d08bb317646d751bf8b3a381a8dec1f30455248620b88328823248420851bb8ff621aa8dcc6130b9946de07385d0a36b039c1ad51b3848a0dd26d5c42d1b5546c61db861301ce3af2170c46908de0b8418a51af803207c460e51ad86460da28d5c93112b946a63c38c18a34f006c07551a19bea20ea8c4c81b06ed436e30a881ca0633a4c4114f8f85760b0423742b985720c52799c3ad06a938e621d883c9c6b07c41154e2b880e37ec6004e19850e0a140f8822e9c2f120426f4dc5992e3bc26dcc18708d136863068d9f876620726cac4071b0f0c8c1a34d838b4a1a5c6a74d7b907a35ce0da85de9adf102c6a2c661104d124632f84910b6d34ee24385bc99ef45044f64c41876a2072566c15507cd2b261c6836a958b10248184ac1861a3e3a55ec44b06ed2ae621588d8956b07dc1f64ab198c21172554c38b019e101c19190fd11412a96067834c954303ec35085de8ac715942b14a9d913e320467b4a95843e0d6a548c4390f9e20ea546c657019e27de6a4898b9a5e453a4c2c6571fa925c6112835492a7102423348a1886e309a444c5270c91220e144875880cf436c4f240639562019c55a8883158a018c56487391b3d0e761ac80bb1839029e1cf8c3b019e34ea052c48309bd028624184e2810f0aec233408583a611a2033c6e915721bac0318ac911062b1405380a5010a021c3968ac1109e1e6c8d3406391062b1405380a1010e018c32988a10baa254c55c839d154a261437684e300ce275c7188d93090e1ccc6a24067930a1bbc376897100c636e44448067010e1bac7088e38930b018c4a98ab91106360c56249538e261ba44a9439d9c56018a051c9c10107333c66e406582e20faa031c39d0146029c70c839d010a020c0438067130a1bac37686ef0a5625c43248aad152a2aa40318a8d00ca2a9406d8aa10ba1025e4c5881880cb2a342d286ed0dde25c405486eb157a220c562809713ee195c0328a911032352c4e08c8b199e24c46c99153104614ec87783410efa3cca548c0a301420dfc0a4810b1b89019632b8883158a02140418087018603648a78d4b1fae253c8c4833918dd018e4c28883158a02940508a9101060214043839d00ce261437586ed0a5619245568a95155216944418ac50dde25c403282a7103e018c40c8c4113822a944988aa10ba202f40708fd7064a2a7421483ea9543220c56286e9157212ac3998aa0952b020c0428087073a019c4c286eb0dda14ac3248aad0dd21bbc4b88acd151a2a546208d7315492a564418ac5014a0284548c37f073e0e9c54a8a91044a0a1a620c59f0cae220c56286e9157220646a589c10186033c6678a9522a60fbc1ad82250e6a2a424c2c81f1309305e1fe8346959b181c086916293d3196c4114985956a220c56280a7014a028403387390e7e1c9c5608aa11572) (ReplayFast.packedGroup 6 0x4c529f1cbb527c31cbc5b153df87720d529eecbbd178e1cac58453db96162efc3958bc8a7b32f0c2608b68a7af2dbc5eb93d58e5e2f229e9c72516354f465828bb90e822f4a9e7c73917794f361aa835b076e03b297ed2fd17114f2e59193c996421ce458d53c7883601d29e2c7bf0f7241dc4d353c382d206741f54bfd97fa0d9286ad0d513414a068be9280a78307240e183eca77f070c05f8124a77b2f1c32b8b9aa7771ba42f885ef0ae602924dcc015137117664ae890d0bb14ee685c93b792b6193a64ec5d1018632729dac7d70fb248829d9cd930b6e167c5c253b1842e49529d7c33318dd1f963f2884aa75b030c0a953ab8bfa464a9d4c5fd274e039c2e6854d1c9a0034110835ca74f039c8a2415d82b205729d2c4d50e454e76362939ca74731b463986c50d8648829d0d34718fd4e7e08680c0a73b1b0c77d539b82160f1a9ccc4530d6e212a9b9c1c707da3aac16482a69c7b4dcc36188491c7a4dbe129936ea72b004c1299292a6e74dcc00c9367272a1144229935aa72b4d9c425872125254dce9ca884b26e639a49ba85f4a72f01041be539588a2114c42386f525ca1bcc046539387fa472c9c8d04507a94e3e06190b4a71b0fb417d837ca7170ff474b53898bf249f29c3c24906f94e162288453002d4e0e2e78a6d01d54e06124837aa6ff174409c85c8a6fb1b549be537987624de29bec6d30b914dee0fd8ea2a6e34d9c36293709e23005c26b8f10a5d31fac974537988a64dde087837aa6eb1364021537382364ce29b8d3670d86004a9b7c37d25264d1a884c45322114db620384689cbf136c72f844708924b929b5cc7326d304649a349b98026005c4dc5367823217d29b2d22106f14d8e3ee87df24414d864688894a6bf1b1408d87210be9461e8c389dca6bb0eac736535b89b2136c0098042a6b306640ee49d5802e004c00a89d4a6af094c78685f4a6ab1d1c580535399ba0f543298f88a6a31f8c3f08f72a69f0a1414182cd063d4d361d59214a69701d425685c8a69301c40cb85950dcd4d1e37a86f3007d4d1660e80ed00de08aa9a1c6d50b994d062b484dca67f183c94e85cca67b087c1ac533b84a611441ba53398fd61fb4910533785a6109a788cf110be94cd626885f2a667112c42553318fb24cbe18c8810a4e7079c17282b124e54cb62ce8c8ca22b1f2c88a532b8cae18f2994ce4722de06742a78074a64f192c32481690a4201d212ec40705be119c1a282b704ba49ce1209273041d3f86203892913ae279489684691802352415d9127030e3f82690c4671a420d12992c3b507660132991c5fb0bd94c8620c8ea4a63f18446cf531d875645ea98dc3a5071a2b4a98cc3a515c94c5e228928aa62b085c1aa531387ee10c466e90ed08d2119c32d865d010e224c8935251a4a22742988c72d17154c3e66b8832a61b0fac0e28174a61723340eb530990664c1e20d841900e94c162878c18a60710dc59753018e4e2e2a97fc4870ba54bf639c8b8ea5f7112c8f0884b06fa0ec476d4de586aa37941ad52f99b3a1ddc70440878582021a119c38904654bde48d8e6aa5eb05d403a81c508320a6c1f252f38fae1f6400952f181b646e2977d2ef15fe1cd45da52ef8e4e1d045804f5d977a1d04584406380c63d728bcc06322f145ee031917aa2ff018c8bf517780c645da006c06300193d1e0318f469ee7018c7b94cd780c6335a671c06319c53c360318f0c9dbb018c76e401580c60052009c0630025005e03180169e23018c7884e4d80c639323d5c0630f55397e0318e5e8d03018c3404ce780c6339a6d4c0631b511e8e03187a29837018c60d4c4f80c6313a026c0630099013e031804e988b018c622407580c601d2605c0631815304e0318c1293ff0fac1f281c513fd4bb62ce8fe79fce2062975c7dd25d3134c39152e7974643ec5ee52e580c63bec0098017002a4b8e02187229b8f0ec46e352e1861a0ba440152df80c619cc3378074a5bb066485852db875a4aee07392ba82af22540ab8e1aa5b30b4c11752d7996e1ac42fb81190236212c2f6857524424a8417f83ed032605d296ac3b11e894b4e1cb906ea5a31bd437989baa59f1bb4966c6ef13754b2e16a835a9f8b018c00b8fc49b7b018c35f86c11b794b2603192c90d8a1b0c0094f4390e2224c1938f42a593018c36286c3002a3c444dd52c78a9e15442e852c5886e2f5a961c5eb1df14b06599823917514afe21b8366a57b325c87d517d80c645f295dd0b106b20b4c95cc1a1084d4ade16b82d506b9282e50590eca56b018c28184ff0c3a0132959cbef1ff310b47fc52b18bda17d4303811c9f8f018c00b8fc6a55f1ac443552ad8ae24aae3288c7f0c924aa60ca9228a54f1cb459d52a58bde4a8e05d811ca54311341f282ff10953aae0e68eaaa53f17342e8860b09614a7603186790cfa01d294dc66f0c9d4a6603180150026005c4bf42a5854a1daa61cc42d071a30e2152c6f905fa0a9294bc19f06ad3fde0e58ff6a52b15b42408528a52704641be5291811e024c947c4dd251b006c08f528b8fda212a914c1c324514a260cb81dca50f1dc458f5283839a4a0a942c3f7161d4a0e0e2864aa50305a41f5527f85ee204293ec4d10bd949ee3e28b1ea4f30e94568527787262c3293acb23071a2c32939c8d5119d40ce204831108cd3fe64e58887137e)) (q (ReplayFast.packedGroup 6 0x2bca76fc0931dbd5636a6c85ccab17022c046808921a956261698356ab0f1c945a65097a12e2f72ac2c3f91635560e1298374ab03409ca6c557f8e562c2aabec66710cd55eea6c93b912b655e604893f6a12f2d645e48bd71616425c5a055778b3a2e1aabacbb51602292458e5573a0423372ab8c3af06b207d4528556f96862d3cab6c72f16a53a5674a8b20aad716dc5ba556787ee559aab4d55b1761559e7978b2caacb2bf484b8b32aac70d6c1aa83bb01d955866358d4ea487490c66e555f9382333caad555d96aa49469288cdc9ca308e4728555b904e0fdc6a48b0eaab3528c739857509bd555e1fb8407161d5556aa89410a4df194c9378cdcaaa7043c9105551904e208c729877119ba2d4aaa7c6a70c91553607e8f38a24b44945a5554b97565516aa2952eaa930dd409b837caa8f183c8c94f9b9f3620e2aa2c7c51751550641e9541297d550e77d922106f555063e294c4aa7f15cc26f553d90762ccc21e8b4aaa773a5c5d6553996a60fe4590553796a20fe458f5535817e00fa943d28716413e467c88b58aa672d645ee945121d954c6a378bda9f273e4c5c154fda9fa20e2a97ce21169554b607285ccaa5710c45a5552987322c9aa93c3ab06a95496a6f86bd0c95548e29286a90c9154864708292aa3f013c1e1827caa3b2e2c6d78ae2aa372ea4a8cc72d1759545e5ba8b871632338456f429387b20f541738292aa2b101c911551396561ccc59b5017968e2cbc2169016aa232cac6a78b36aa1f2de45b88d4f16b54d869b0820caa1b10b459d550b885a2cb2a84c31315fd541e1958b3caa0b1be4a81544da89a2ca2a81c0bb007d54061e28a50a9ff0e1c1cf8ad2a9fb53ec3df8b3b1dc62d4aa7dcb4f1dc62cda86ac01323fa005486a54f9966a2c6c1c38346a9ef2e4c5c08b2519c22baaa7ac1df144d1fde04787f6a9e705b40444f739ee650ce124837506fa0ec4a1954f1909653a432454ef84420d52a76c6a70bd953ae59a8725167553a62b8895aa9cf1aac43554e5886e2ca2a71c3fd07b153862f880bb1cb5537e0b694d4a7370df41ba939b007d53762f894db82321be401f54d98c92534432754d78e822682a6ac6f9011148f6724923ca9a74ee468094d1838e4fdaa67c11f06ed5336129837c9ee7004c7b98efb06f938360a98a551c1a053aa65cbbb16d61d0c58354c98bee3462a63c431169953162188b4ea987409c258854d0c9153062188b56a97f10c45a854bd8ce23492a5dc01302e552e6a3e88271c76394aa5bd4b70f7e1ee45e054b797861f145e554b58d5215e2a56d323295a17c2a59c2fd05ee0b62872c44721c952c64e08ccf10462ec2a57cb35070e2c6aa56c6b9244152ae22e9481839a5202a54d0790be5522637c9488a76b48849da85250ed5529e5c98b25167e1fc45754ec58d7e1f9c76254a581fa37c2a51c6bb0bd9528659c87711675527e667949d9a92525280fd01f1649526e41e8bb2a92f19b403a5453a92e514c4115499970216745c9549396f6524c5c154979bfe52565908e15163d524e8568b78a923067c0d0835aa91f2d1c07e8ad4a91b0eb41ac548b83920714a44548787e2521a822c3fd1bfe41141e9548981820222a3eccdd169912d62a684b5204e12c43398651003651f2a43cb57167e2f1c5ea8f2f161152166df8172a907209c5d85481812207144ad8650a8072c04a018bb4a8ff0654a3ec1c502e551ee8be835aa8f32cec582914116410e4e59a839315c151de1828f15054951d661594410c9151ce009856f233d51c600b908684bb122c12e538b96aa2f345ec8bd327162c8aa37cb6f0e662f22a2cd3f10b3a5162a36d46907f251ae5a78af30e622d4aa34cb2115de1cc458e5393864a4e4aa33c5f50bda182483c4f9f9f3e2c9aa32c54108fa12baa31cb4f0f7e2d4aa30cb5517b60fe45915017965e405c57c545f96aa2c8c19283d4a8bb038406f842305b201d2a2dcb5717ba0fe459254598ee22e32a2bc39d06f1515601189fca8a72d443b88b52a8a32f443b88bd6a89f2d6c5bc872f16f951369f48b471b5e2b526e1c3251b85512e5bf8b55179a2e445e28b23064a1674a24cf252159511e0a5836f02a551167f88b5898ef31dc506511d97062d645938aed17b60c9488e544381261152a20c95b08fa023291bd237161d50fe2fb9438a87b50f4326527ba4f62c72a1ed3f70b9950ee35c80170026396aa1cc5ef0bda488408c84d7008550de5a991d7164150d623d84dca86702fc08f5431979e1f145e3542f8e5e2ed2a16cb4d16aa50ae39c8b52a8530edc1ab5427845a0b62a12ce5b1d4d508e009801ea8430e641c08b3ca83f071422d53f7817a4fdaa0ecbad0e4a2ea2a0dca81104950665ab8b2514922c22a0bc07100e6109aa0ac4071635504e6a889e2a8232db45e3872f17a93a565e18b0516d22cec5738e95171d503e5e9940d978a1cbc5b5540b8bce1372a03ca81280e2ef2a04c44d089e0052a03cbcf0ede2f52a02cbbf0e722f5aa01c73d178550063a08af8a7ff3d9c41d53fd839a071432653fb88a6114400a53f98122024c22d53f7832205ca9facff116954fce7f88b5699ff0c9467f40ef829e05440cb80eea7e32df42ce8b8ea7df2f649f6cb090e6a2f1a960d2c115f94fae6708ae6a7d32d1c2ce8b449f873f0c5e653e7976e1f145da53e58772) (q (ReplayFast.packedGroup 6 0x64c2135713969e2cdc1fb9712ae67146c03a57318a861942b97c64b0ba207149fb5707ae0e192ab96c857175d5cae7288b3cae531144b1057278c46173ab92c2d528f55c8e00a8017134158463219610ae43130c43a571f803614aab8ed22f2c095c6e2e88a5106b2086c96f571998022c62b8bce3b174d5c565da8b772b762e226add4bb002e356ab89c32b07a95c468768b4cab6356c45d3570f90ae2ec2b86cccf17625c2e5a58ba72b6243b264ec3f107320c9464e57098df2022aa6bc9c1199e43b44e08ccf18022c3a7e3c01329ae3f1a684c1611a120c52b82c013002e5c12b83d3f70ba135360b88d4d00c958ce0379632ae0b5a744e2570396c2124c5d35701999e5bf2b7fc10d007d5bf666e8b4aadf7032440556f98352075ab7bc9e5121e22824d8c9b121595bd67f585ccade73fac9dc56f1961e0e7c56a56ef853a0192b76c2fb03ee0962b75c17101195ba630985c8adcf148498356e59c42237c59456e3981620cab70c39916391d8e0b4876325015b7e28d851f09c55b7630c83b701c6076c75e45018b2e1402b6dcf5523be3d1435c86bd1a454e7e0b8939eadb35a9c96f56d780c225d433256d5870e3602b69c19703320d5a9e6cad519ba2baa9e1d3cd27860d6ab68c72516f95b3e3928b8ead9b184c8c953af9ec64ebc43656278ca2067cb1356cb85fa0f9ab64c32518dd5b1e14b83e4ad8b4ee42e856c399ce1f6478a56c1803203b2442c88513815afe4709094ad7b1064b5dc29d07d55ae61f8839908cd5ade5a3832516295ad65a5832516315ace55788a6ad6305546e156af87322c42b56c9e31de15aae1db8ae8ad530d0c2dd539f81b64e7a6cbc5bf0b6e03446cb56998f265a62b53c41329dd5a9658f83fd16a15a8e245823ead430234295569f8366229ab4eccdd12fd5a6e0cf8074a0e741cc4d9526bac5249ac0095281a50201d2b4cc41306360a7411082d8ad2f05bcb4ad0992c855a4e0b8962919b60fb435e82a100255a464eb8fe121e710e487952498892111cb1043d787ae49241ea568fa5be4c9ab41d17d2d055a363c885210b1a129c3378552ad170ccc855568980263f1ab43c58d0aa54f1eb419321278d5a16006883288031984200568387ce0f940b4829d00e936e64e588871382333c2058db9104d5a0660d9326acff10e441d567d8a42154a4a9c30f12a559ee29d88229a8b103c6a2561b8c16586a8dec2c7237943ce6b790f2a1df19848778826acf3157428b56778376063c0ee56758ba2184c7f55673a12a1d72b15c999199e38ecb158c4a9aff2c746bf8bb4ace3209c71d9414acdf04642668042a63b4c74a0b9526acdb0e8c1d28aceacd72d3c3e28b50acd3194c64e566781c21742b32cc950dda540ab31ce21168959864cc87571755597e356864aacbb142c3ab565b933a279a5f8c61317e15966085803eabe72f543df95f2acaf590c96f901cacab2c441c38b2aac6703a4b195651836e5942b29c3fd064a0f4ab28c1ad0265593e0ea8c18ac9b20f441c95a10f7e567ab25d4b7107559264f18ccf2822591e6009222ac8b4b7c85c5591ab222f6ab21d2df0c953f16227844d00263f12b20c52b233d58fe2608b60a8e751cc6154fc5889a113c7e2560fac1e301a7e2d1fd1f8a1cd47e3563d8a161d72b1dc449088e0052b1ccc81175242b45d5563787da0c1c0b78014ac6b24841138c1a90e721cc41d5633a5be1742b02c1712c0a30aab18d5030b9d58beb158756ac5b192c32481690a3e01d2b15c6530a161922b14c171185642641f3865125be525c0d096278a861a42b12d2df1457174451585c8ac47333c74b562180263f12a4bc669292d587e19190e0a497492c1145163802e48848b1561d8efa00aab0dc6670b9140be206902eac331df460a56178b9217440738622ac2b089ca3d5613a6ce581ab08d09925bd583e291808cac1b148c00b522f80e648bab05c6ed2c131bbc4de5607abf217d2b02c6510a8645f4b01c3e707d60bf41535601957629dc5168fe1179d57fe1698428abfb269c4dd8735132957ee36d85ecabf31bb4377803eabef352459355f5802e05bc32855f3a98220eaaf8c5ed0c0636caaf7c40716455716ae28256abdb10c47c855eb8db6528aaf4d17d2ac5579e57b8239165957966a48b1eabc708841ac55c3a8f60b1cae155e18ce221aaaefcb0517aa2ee45a98b2115ce08241cd800eabbb2bdc39e8b76abb7563ca2255d99762575e9218b4aab8b0becae24c3d883230f2aeac14b0789574e4e08ccf29722ec2ab4c9c1199e55a2ae8c29b07d9573ea0e8ba6aa7754ec5d554ad8bf652b2ae6c5770fe925565be8b8f1676255457355cb878e0ddaae4c42d16995506aa08838ab8f2c4c1048af6ab8b0bd416c55c3a2fa0f92ae0c83d2b7222dcad055bf93da2cd2adec249060d56ee2ce8d4e97d70e345f555b993da2ce2adbcb39171a255457255b59cee2c0a6e4c6471b9156ce58087c5160556c63bb8baaab5f52dc41c55ad82d210a2ad5c6490c9615040b48074ab5310dc59c55a7883220caad2c32316761cf457855a397922c2c39b8b6e9c131dc47048e969c17382c00f55a1a58a2ceaacfc437166d56765c68ce115c9566e5e19599880e3a5aacbc2a307d9565637a89bcab2712b4a3d5591886e2cf2843c089210d544ea898b3cab1f3fc4a9c8b4d0e7a) (ReplayFast.packedGroup 6 0x2ef48d4885f21831c945ea43d7a3525ea442a982b306a55fc5128bb517722acc5bb83f7177e5f24a63925124ae388432986610cbe2a043b8878513c62224a91889912365494860864b11d20b6c0aa83d6aaff5ea48d4979d2f5246a430085ef24a61754c158627099a55fc5e1877f21da2744640891910aa2f24b4f8119134e495c37c94b6ad3f2f24a628bc3156e29ccb2697132082340cb4f557faf5246a430085ef01e660ac42a96d12afe1c945eb8a3114f62afc59d950d30762b9cc1191e31641608e1958381304560ee55f8a7b146260cc5908c89305f1cac58257a9b05646a4c1797a9176a2ee45c4983b0c2e4f82c1dc59d176a2d34c1591a910aa2efcbe494c710762794c1c957f166960e619588ecaf5360acbd49835ab0e2d3abd4d82b2f5260d45e198378e762d92c1ad7a930564892c18c61b23855ea6c1591a90c2e60c4bd48bc318821dfc87689dd110e185c59b91d323862c02bd4d8312352185c62098312352185cc1591c32f5160c68d48617305e60acc188a2914e62adc5e18b8b15c61dfc1fb882513ae27444878c811b462cdc42a8bc9298a3884a5b9833163a3224bd0583387ee0c94c0e4da386560e2c6d15831a352185cc15983110aa55fe40e83b3075e55fac18d82b2d9e46a430b982f30562154c188c892f5160c62ce923d11da275c876877f17ae2b9c59d8aa9164160bec15982da5ee2de2c15c85f235160a6218981c9f4f3f747d383d4b04f55945d651a9974e46a4a0e58258e4a2eb294bc651245e150c95c92970d2146a642991a8abb33de44f252f7ada22dda8d4d5d923522ea45d88a2114d62abc5ba8b4b176610c41fb92f716325ad47f8981d077a2b7a97bcbb3075e0ee45998afd1ca2243497b864ab02323b47f051a9abb22ec45108a6b155e2dd45a58bb307ee10c48d4981116325ad4c0e8adf1f52182459985ef070203ccc11cfe13043243c6c2581d872e033cb9ad0251fc146a65d48bb3174e2ec45a58b75155e29ac5108b870b3a5cd458c96b51e5a23b44f189d72a5e34e47788c011ade00b43e786a123515cd6aec8bb32e6a607440e573596ea2e1c2ce8b4b15be607cb9a8b32b03f0cac498890d114160765d38ba90c3a606e3948b60b0330e0465c58178b3a60567788f2d13c53eaec07835706b2505c7d5581385a601d2c08c81d0c121814beb97358c96603c1ac83572ae20884b9a580f817a064407655d9a45e4ae4329862717522ec45358aaf16ea2d2c5d995d92dfa0fdc21892510aca275c4e887cf1c622464c0696b506562ccc1d79806b01b0f5447681b30b3a229ac05c609238560265858f3915e1601e4098c3506ad60166108b6cb0071cdc57f580197121cf457c57ff96361dbc58f57fd96365fee39e8aeeaff3006cbc08650afef04648c257f587e2315abf9cff1169d5fc682485b6afdf1cec5b057ed90b62ecabf5c8592fd3216c5d657e7974e1cac57e4dd187123742bf2c3131a415f8e42a8ba893e727cc86852f782aa4bdaa43d48716ad5f8642a8bb0afbf21545a557dd90aa2eb2bedc59d2d6a23b2becc209072a003abebc64b0c92385ca3357d59112192470b97cf8df217d49b3803eaaff5f4cac397cf2afe2efabe9d53917ad5f465dc872916d15f3e3929584af9b0c0412c57cb97aa1efc5ee57c997721efc5df47f781221fdaba1d74315d55f1e2a887b2af8b2dbc8df8b94af870224046808b1ab5578eb3380e12bc64b7abe0d76310951406021808d0a015efea5b87b717a15ef6bb88485270a4aa466f57bb8cce18342e457b9aaca2d2aab3d56716895ede00a9422af6b0eec86457b38f7e495abd8d50314a15ebe16682cf06b55eb63978b6eaf5719a432457a98e4a5ea2b91c0132e455ea65828b3b2e9a2434728556796fa559c57b5587ab0e2d4abd3c83510cd383607383bb0c2a3832bd2c5fb2f355e8e1958b32af375e6c2f757a1875e1be4ab891850dee540a892d12517555e7e00d811caf3b180468c979b8bda385c9545799972a1f145c65797a4f62c9abcacb670f8a2dbabc9d3e7177d5e465bd87c517055e3e5a78bb517822f1c3bb8c4b188e43b2954c64925521942b45c3312d155bee06896faaf1b5ca4bc5d50711d95e2659e939186560fdc876842d27215ca643593992e52212abc3cf7917215e169f896c916415e0e9fb8650aedf0c4cbb757818ae214aabbfcbc316763944582577d97822ce47288b02aef708942bf57798ce25c1abbbc41d2ed150aea158b4caeeb399c41954438122510abb9c45110955dc6048801b0a4605cc328576fad722c627d5c2d3032601d2059cfab016559d6b3a85c891cf119c23482dd034e239abb6c42d22bd5dae60d88312ed30884a935767875a047abb2cb4f16a62d443b88eeaaec7024404787f2aec3180c08e575f969e1ccc5a1575d83b61b9a956c5752559378605f8de10ca2150c32555559382333caaa575b8a163baabacc4d129455d5e5d68b612eab1cbc5d4562fac5e208a61cc32b18715d4e0df81c902a15d463bf90ecae9f208c41383f724594306009801521822682ba6d3f123da2ceaba5c7f310955d261958c6eae8f4f3c5ea574586fe0de2ba1cb8117263564592572bae562f12ba0c44f2c520222b9fc79f0f5605a4b21573d937e227cb9dcb61170e2ea4add8b74ae7306ec0c794baae6f089c96f9616ae6b)))) (q (q (ReplayFast.packedGroup 6 0x279491e8f799ef22dd292cd46b252e5b44325864924b261ae05f95f8adbf3bac5d552598bde49642fa56d1a52e51ac1eb885b24565b44b6f9869b0d22d2ab6fc3af103a192c324980f24320d641ab82250e1a0034b6f9176b0d30f5c42d8b8724560f5c42d986516ea10c49ff97db13c9619684b97ed07ad5b461eb885b16960f5c42d8b87212e48ac1eb885b2bda61949ff89e5121e5b4442d8b32b0cf20bc757800cb0cb2e545768f93214a2d02c31c4850df55476a8e8b36b0c32dc456c8da31659429619590a4b0bb61744198193084161762a287aca8d70f5c42d922b212e306c418946b30ba0eecc31805930c2089c1aa5861b0c22d2ac31c3bb1062306cbb5881d06aa0d5c10d8139230961865d994b71c4227945ba985f17162cdc2ce9838b0bf0eec5d6900b27c31c949f0585da8d60f5c4168831183619d442d922b252e089c38886ed27be0d541ad84af009a206cc0786512432256c2b68506b0a32ea4c10c725174d5c4e71089e5121e5c4aa35d29707ae20b460d885b2456425cc10946b04464fd2b37c6050bde59bc2f65821976652dc5a58bb316322dd4bf9c3251c4257645c357d3afa63fc4c2597f2b01355dc5ba546b8e221bb469e86050bde17b4268985aa52f0f5c42d8ba7283a48ae42c83d6a24b5f9c5d45097909a0f5a73fce7f16e10f5e1eb9125252e180442a881d0bde217c1bf80f324560ebc1dc86eb212e52dca358e2113ca243c79c9809167657ce3988b36a45744941eb92970c0217bc915945b823257e2915d125252e18042f780f307ae217c40e88550dd648f41bf922b077a425ca2d97d32a6e60843b88b0f21222ca2915d22b16ae2f1c5928bdd29822bac59f97f52be548ae91e922b30422c3c5a98b2916a21dc48485821a96e3884c28925713ca6084a50522b97062c9c5ac8aed28a248aa94bd297224a617440d979ab06b60d45ba585da24a0f5c30285ef0bda1344375985b9bc257e2c2ccbb324c225f4c1a8b44b0af615c39b872f1609615e5b4873115e954ee5998e5115f94a5ea9d9125103a182494b553ba24a20743048b752a762ec4c1ad835169554eea9d8bb0b0ab480c142553ba24a214c5ba881d0c126154a9d8b4ab0ab1bac1eb5853844a549a6d2c5a91b4961366978d58af6714e4b6b50fd819e0e1487e546d980a2cca892d12528da2d5c5e38b932f6621545ee885f2f9638844f2890f30a6613459f58539b4639445758b093087186c64457b3a8da2e4c892984316ae2c941928b810b3a2f1c42a8bdd1e4a57caa36d12528da5eccc26c3af309220748a8cfab22a15ece1eb912510aa217cbd98b4f168a2d1c9f48b59308f2ca43759846b0971cc45795847886e2d4c3df883b13c6333c6b7899913ca373452b8a9b141a55445a8865f0ee23a5c498875908120cbc1968899112223a443690950986343abd9c3d7224a215442f86eb2f65610630b8c88af67612cc27984127e23e4ca2c97b2b0836044a5b8e2124ae2794c1c94a0b0232d04a99832b21755d9611283b90dde0a1c141831904b151b689283d70dfa189cc21984728da6124c20981115aa2d149f48b59161e101c3758b53169e2d4474b89d713b22744718899d153a33843978c532ec96046c2383d730861bacc0858498c363102c08d84b309e6144c0893f11f265164bdf9256b0230c94c2694b71e4a3882a36c3d70dd648f4c23946d141a2a6c52b93e916b22c3c594969f886e0e04c08546db086611ca369125309e5a7c5c78b952f3261245c6569fb0625a7ac28cb21164e41a4c248b1eb09f2f245e08bc3296e6122c26d79d2a65612e5bc8b8316fa2decbc898498ee2495aa36d46d212d611e42a9124b087217c892584196e22d1c50c8aa714c62c545ca983315b55a7eb4f983f165a282454b8a5316522d045868ad3306710c4c19583f87020e2c568569fa47a5a7c5a28b59161e60a65948aa915a95a7e1fb969f307e282454b8a5316822c34c148ad2b07f10b42ce983f214b42946d1583f95a22bb44fe8a4715166042b4fca151546297c5c18b13165a542c56c80fd304544965d88ba916960f5cb4f98430dd660fcc23835f075e2074310812716ea28845578b8717662d845d5859d224a13043e2984113ca495c928833311ba1dec3be86612b76178443d86a11166040ac23c6eb16ea2e1c599859d06566102c22c0d906ad610ec1f83d716ea2e1cb5a859d0dd661065d98f25224960feb4f885330772d843978bacad3f2d2cc1d97c930765a7c1d79296ad3f5a7c5ba8adf170e2ecc599983d8b3a607ac1dcb4b2d3e3fc4abf8b75306b2b7cb5a83f7144229ac5578b1930522ecabe4c3bb20155a7e5a5885307ae5a7cbe48b7523e61baca9dc3f72a76275c4818b1907ee0c94c15cd4715bd5f261d7900b252d5e76b6489d0ad3f214c1eb8b752f3a207490d97c922f25a7c1de9826af93141c28490a10aea5ea6a21884aaf3b0f5c4298b750c3a206cb4f92979f564a5c325552581225d8c42581c52a4907860d181bf03c15a7e1fb969f0856212cbce97a92f923cc43f4976caf9348f4a9d89d71206351c58c57a9885a2b4abcec6eb2ec55a7ebce923d07ee0f540aa969eaf3b24744878b872e272cccb68cda315bd5a7e91e864b0ca6556c4eb8f79170d55fe1de900aaa4b192c32885432a471bb429551a99a16368a1ebc3d7178e) (ReplayFast.packedGroup 6 0x337c0798bb320a63bc26e8c1cb1dbe48842b798772ed600bc3274d1ba8962dd454c963f04f61a4c6e88b15172a2e3c597964d13ca243c7288af9310a346a6e8d44b16ea58fc13d869328ca2ecc5998afd25820cac6e85465a89609ec5ba8a992c7e1a4cb688bb316665194195987730bd62161dc827b1dbe0894377825904fe286c1aa56d197ae5b44b26563f909a58fac41c451269962065708d91166961fe3988b08ac7f09ec3498a992c7e09ec36086bf163251c45d68451269a61f63988afcb0f31bacbd04dfd9916333c4988dfd300d605e1d997a390924854aa1563f9762605c5c3859d2f4658fc6465817b04e2e1c58c8c890c3a2ccc2ce8d9115bd2a6613d885310b23b7c72b86931632605c66f81cb244215ac2bb8bb119be41f41d78b8715322d84394881d174e1884377813904ae0894a464a998b3a03cc40e861d0bbe0e744ae81f1199e095c876826b1531605e34998172f922e1cbd1985eb02f2b7c5c3859d1b222ccac0ac257044a0e72abbd34d2f41512e7d3944b2aee1aac5aa8b7f17221674349981517b555de7d38baea7030ec49c04fa7a89655dc35586931f4e2de45c58b4f302e2f227d3d44b2aee1aac3498fa716b2216c5ab885f16a6561c3df883913c6333cacc86eb16a13e9eabb885b1f4d617e2ce88ef126223e44f195bb30f13e9ea2595770d561a4c19286271f4e617c5538b951432298c5c9924308620fc432f86611de227944f1890311da333c48d85a30b4216cc7ee83d3069622540f48874b0f7351c576585f8b3a0c94c2f8c6f13a243b442f981528a22f5c3bf86eb177d61e67788b6e9f4f0c945518a1517062e041f8924308624914778853d13c6333c48d8fa6b0cb2ecc70f8b60aaef55dc5d457f79ab22bb2bf9c013002e6192abbcb4b2fee2dd4abb97f2b0ef18740258f0f0d9e072c0e08e80afe72ecc5d687bf2fe561d62d98346b0e7004c00b8015136955dea259577109a2ec2c34c39715a5619600a89ceafef512cabb97f710b22d5abfbd44b2fee55dc349885310b2617e5c9981717b95fdeabb8859170155de5a597f70d262dd4abb8b87064a16744988bad12ba56ec5b091f320160ef4ab2582b8a96165abfbcb4b0d260c944298b75170e167447689e51de22ecaabbd57707ee0c9463788ff3055512ebfb944b04f62d545c88b7f0b3a2f1442e8bd310a22f6c79687bf13c63882763c6190b223b1ac11c891112a21b446880c9068e0d2c1ca820ea89709ec5bf8b5517b20c945c8859d18de274419b944b0ff6300c9c586eb1775512e13d8b5507e22dfc5c8859d064a31bc4e8882519ba14f46b788ed13ca5fdc5e2833717a6608c5dd985b17b610c4375944ab0b7215c5e9582394fe2b0c51a87891126215c5ed8e211de21f3c3508fa317f1607606885b8afef09ec5d751698b3e45a2beac4073039563e41a958ea9eb012ca7a4179803205e287ec32321f95efe00c97f6a9a719c4a69543b8d7a50ea9b9c1cd26e5522637b9488a7530edc9d4532b8b3e4caab89c7fb2e254ca6031932897fb0d9c08080ff17f945a601291689edf15947b74f0790263c1a29bc09f0a6d570621b98228ec71d8c03a52f5906a5702935c17124d5449e04e912693e70e044f94501807a1402822c325208905e697a8178a5670e349594fa3898a3e8ab3ac6712ce95ace53596b2a1b3009c86c55f189b257c2a19c08f2865534ea6994eea1ab005c86a5373811e4dca9a4c19f2691247e19b891eab8701ccae1557b8b8e55eaa2cc5af28b14aae35d92aaa5af112c96b51d7864a475a6c2c3231b093b761298edcadb70eb4b6d56c380de5b0ab89c7132f7d538e19294e2acf317dca76532985ae4ca2786c2531e1957b61e495eca9df19c42e4540b8a6259e28c1c5732815145e29885169447171c8c1447d88fa288a031c2d700c551ae04d809d08dd48ae8d9824508a24d3a84bccd118d13e2685d955a87af212c1bb87e30fc2554a13dc3d724563e2442d909704f61baca35979b10365c4cbeb8c1b10622ea4a7797e6ae275e84bb597d4a8d718142f7881d255245e490c84250a1109ee1eb885b16960f5c42d8ba924560f5c7c4885b212e09ecbcd860930ca2eb43df8b7516325ad456f83f11c4233346a3427b90b618142f7881d2552486437584251f024c9409d83bf20f209ec13c864b183620c4416876905b1425e9158f89212e1bac9f05097b0d25f24c34909724562eb4a358b4b28cb51945d4546b87ae3e2437583af2f425dac3258649301e14840068356a8cb2e1c3df9712a4b355fc9fa5097a12e2eca7c4d22b212e0f5c42d92591f12182402c85ef0bda5e6c1de83bb09a2616caed4f89a4b251ac1eb885b24563e241da881d0c3a617ca3293e1a7c22ea2a32c6ef28ca61c6112986fa30a61b608595f8a7c34f845d6585fa456425c1eb885b176652dc58c985f169e2de45c595d9864a5764710585fa4b23e241da83d7103a187442d922b30753da62188e211ed2370a7c4c3d710b62ea492c8f890776402cc2f83d7245649647c483bb28d651941129856a8cb1924a3287110f4a45eac2fc3d72456216c92c985f1f115b46ba689e2a52f2f24939c73116153e261eb885b1f122d2a770d2731dc13e26915909707ae216c5d994b71c42278c48d95ed28d64a5c58a8f891b854a5e1eb885b212e48ac5d994b71c42)) (q (ReplayFast.packedGroup 6 0x1b04424801307da0bcc17d827eb1431bbc376803d008262641dc8282b0e31bbc8888bfd2c161bac112987131331bbc376801f132a1cc44d35871844e205c54c81712c0a580c36083530182048cbe49756b0db01c403787aea223205c54c8bfd2c161bac1d7844b23c2337c37686ef2bf2540c0b895c322220fb2b05c81715322ff461686eb30da61c4c4c98a10dde582c0b898a521321e7c113922f08264a0ca599472b14b58140b88ef92c060d4406058a3a2fa01d40b49602b14362645fe86eb30da205c54c86ef313e01cc376881d0c426254254858d044a45dc77996050085627e8be917f06ae089cc079602b13361b45fe83bb0dd661c440e97c9313262765d48afd31371cdc5b05899844a5d948e7c145239d61c640b8a99075e1bbc40e86ed30e21884c4a8225044e1c340269185005e57e4b01960522fa3bccc4bc58d0a0562568bf988f8f3a3abac38c3af0dde1bb4c3896350f3a1bbca46871101b215347539474a4e749cc5eb587da33e26f2c36cbfd102e2a646168866ac6b0eeca0ed17d22fe0d5c11380e300e930b620b884d0dd65074616882d0cee306cb1a956302e201946768297295752ac3884c2d882e248466b87a50f4e05a49408ced21260a7c616845ca83b1bac20b83af0dde0d54b1a8cd702d2424a5fecb87175250745fe8f9d176662143758c3e9c7f3bec9108e3f22bd2ff65fe89e513ae2dd4a0e8b1930da2ecc4268bb11802623cc42586d955e29ac510888d107634e421c8bf930da2ec46a48c011ade14f4449877d311961b640b8a99107610dc599842b10b22eb4c3e83b306ee61b41d9837504920ddc8d9802f0dd6624e1f69099054d5c86219830d08d9597659f91f316d92ff658c97212cba373446e8b750b3a5074398872f15fa2ff4261871911da08c41918b331c8232b2c48cb6f23e62d025fecbb3155e2884487859d31222ccc7d18bfcb1232d845358a211c62167437e91f315be545c6ac88ed0a720c9c194800aacbb2c644268bb12e42205c54c941d120638c45ba8407311e30044ec899d0e621cbc57e8b612afe2b7c6ac8d470ca61bb437786eb0042467cb2e8baab11f1dc4c46c6eb17556226c279470ae432c64c428b75283a6224c468dcd120638c42ce8407144229ac5578bb315fa5a7c1ca873716662d848f98adf019e35648378d47069a197c33086eb064e081412f8bab112a5c846875889b10a2dd4a0e881715326224c46cbad311721645d858899b9a23742ce8a2114d62abc5d9969f16660ecc40e988b0c3a2d8426085e101e6622438c588b876620745358a21080e096c46e89031c621bf440b8adf2a2e18841cb8d5920de351c27286ed0dde194c193874f137a264c615886d0d263e2ac44c2311959621e5b38737160562164298bacac3f2bdc1ca8b2d2bce587ac3bc7fb10cd2ff6191843707022ff2c27c44f2d9d5076a0e8ba6a26760440b89132ad9f05bcacb9846a83b5b3ca0e5847811e1b04ba095f58a4e57d2c08c6f72e115f1e35f8f310a4a1f9c6038651245e5f1c1f1876aad9f216458c8bb1170e214c5d9984716ea2e9c2ce80930122205c54c8ba9144229ac557969f1666613c329947330c2604434996ceb0c31bdc37c808cb08f2c6440b8a9910a6611c76f86cf038e072c0e6869330c22ec2907c377241e0df2c30cbb3170e2dd45d38ba90b3a6044acb8a2114d62abcb4f8b3330bf0ddc1be83b304ad611e58c8bb1170e2dd44298bb3174e205c54c8ba90b3a28845358aaf080e5a7c599984717561bdcc27865318561be44de584f8b3a35244eb8e311ab22b7c1da900b184a2d82c23c7c51b3a4be44e8828919021cac41d8afd08560fb40b78f72ad3f0c8cb4f5843835e3002c08c407175639dc1b18d9cad9f194c5d586490f8a142c624568b864648e2ab3d62b13c54906b678b889ba309ec35586931ba22d1c5a78b0f27d22d145ac924110b62d5c42f8b530f7e20e44f288dd2b762d0cab39587875e5daaab3d847168d49065a7885f2b0d374613d86ab2482374442d9567178e217c375984eaacf5a2c13d869310be3bc44f289e311ba333cab383af2ed6610cc2f95bb3021617e5b48b6d07ee3a5c3758b66b0872df4bd6c72f16b5559e42f827b0d265a2c77889e3199e279448795672f5a60465c98b8f07ee3a5c3758b8caf5b1bac2ce8ef113c6333c7938b3f294243b2ab3cb8130c2610cab3568b84f61aac7c9885f17ae5a2c1d797ad2ed7185c40e568b8dd660426e8cdd12d16216c5e3568b976a09ec3558bc90d2649143bf92f790be2f0a6e8d24110b637445c4885f2d9d374697b859d04f61aac35486ad0d26217cb45976b1ba2404e8608bbc9ba33bc44f18ccf13ca23741d790d507ee506c6e8830120263182bb5c27b0d565b465df872517ad5a2eb68968b1e4e1c9459a568b97ba2efc5a083f70efe0cac85d8824a5ef217c97b524184f61aac59386ad0d523f5c16d8b15163a1a4c589859d152628149208f2713ca2c3446e95bb162247ccb458ad0a47f2c7491f8b1aad17237447685db15425a2a793c32b1e4d0da6486836895332a645d7563f844a51963779053850e0a0c17a82589ba34d341bb8fed0dee5ec268dce310b712a665d48b4b04f6512c5ba8a992c7e3b7c72b8d1b20a62c545c78cdf0e5e1cc45ae8af91ba2219a829d63f04f63b7c72b86931632) (q (ReplayFast.packedGroup 6 0x2c6a776cbb3021228bcc0588591dda5d943028c892ef94826904959f107962b656c8b811626101c62b58378bda17bcc5784d131a55f5642c977cafa717b42f78e1731595d96517885902123bb4c05804f2eca5df65ba8a2114d62abc5d88b3315be2c6421b962786465f52a7ec2fb06020f92904ce772b713bb61d992150dda1bbc8958171023229a40608449306e51cc35c9626945f3bb48928eed24e63bb4be9804d24120424517827b0d721a4ca7e89e5121e37345d498e10c0a1bac5a5977d31c612dc9608d0eb1c7141c28285470b2d5dfebbf8b52afa728bcc708eed2f925f4ac70d8571ddb4824517827b0d2604247768605191248f4c058bb329fa637e4f2890331872d2c5ba8adf16320fc46a34eeda41228bc13d869331864f8402786eb1dda63761dc963e9ddb2d2c5d98b3315be2c6477684312fe9636e1da8058a41348240848a2f04f61af435c98db0bd24fd4c6cd8d918c1636e9048a2f19924fd2b6dd6db02260ed4bdf80eea413042490486051b3d48261d98109145e09ec35e86b91b3e18242f4804f241163666918cdea413635c124920906f5635e77d934e945f28bc4335857b0ae2f0c580874916c95c76084971d2fad63565d68bb11756566458c58d3a0f248ee328923b0c9563465ea873d16115fbe5d397ef175928be51795ceb197487cc6556d1ada22f2272ace55319f07e41be58cd8a0a11fc905543b8d721af400a943aa42b111c90a58cb9786632639e8b00b18f2f043958b02b18b0e041c48aeeb187602c08458c193ca62fe48797ff966610dcbff58bd9836190c41898bb852e0faac5bc8330aa64c1abffcc2d16313606bff8b20985b0e046c04a2f985a28bc5ba4c2d8dde1bb4616960b0212182430289bd316e19d433b8c1b1a7a4c1c66b8065058e1c42c5bc1711856467c35c85e90a56030403880f0b16b19dc60d8d3d19ae37be1118710945f1bbc3768c2d2c16042472d8171316a1ae435e8013145e62e46f786ed0dde396c0b898b50d721af4009810d277603046ea8143316e467c4ad92191f0162e60b88fa90232111c06083e7199b06740784a2f8212582c37686ef1cb605c4c5a86b90d7a004c3498c2d103a0dfc1d983bd316e467c5178cccb16f306c418829700c933360b8919f1066256c20d871101e207f406080f3176622d44f28ccd16660c8c58c4ccdb172333245ac8b5316e567ac5cc90f257d62de45a8e772b5133365868b39166e2b4c73b8ccd1ba562d62f685ef1bc215b432858b38a3e4c1ac58c81b269d62be2f685ef090262b683c8650b157111c22490d4b15317b470b8648b14737d4b26588985f20a12c1bc119300b111c2248efb06f15f1e16b8428ad07044c621560b8dd6573a7d4cfa902260ed47a286b92c7646129f2cd2306f144ae01f804106f1444676a91bca11b38c46ac410982122e1a60ec22527bd2ff671888ed0b6e0cbc196912a8213042488891248213582c4298b7517522ff4b058859021230742ce9111102e2a645108a6b155e2e9c5d98bab16662ec421b87c50eee20eca2489e3065e0cb46678999104620946b7802d0eae194c32f83ef112a142c8cf93e510ea11c44de4c1d97522ff488881092c160ee45d3881715321ca45b0900b1b7e307410b8221137a628c24d84830b1a140c137907d211a3182b3ec44b2365582e88895ceaaef0cbc43a54838e522ea2939d27317914ed61a983eaa5e72e9c5d692818e7a2bf2843c725306d33ce5da8bb915631cc457f48b5a96e2102084cab10df2214c5fe881715325f1c27e8edf1562205c54c8bfd2222216408497a12f8e22d497984fd02e21174009947321320f9c2b58063063a204245ac4fd1d5607347fb83ef1b92030c8cf865329062dd227ec1711a9a61c4328410997fa2ac440b8a992d325f1c0b881091dbe0a8432885212501042640b8a9917fa44445588859210e5f1c0b883b90dee0424979845d002651ccb41962907ce194c69280630b061a4c77983ef10222dd427e83590186520a27ec35304ee030428180f30b3a3dec4ae8dfd178e60145de4109902e2a645fe91111562216484397c702e20ee440e969901220424b0598890c424f7c829917f0186163427e83ef008a1e44290967d0ca2194c349948317062cb473f8ad9086e0e2c67988b50261421e37b88171532421c9da84472aed4ed6c5492f307721bdc00994730a4a4ed49ef835900c6540c3b583dd19bd4ed6c54801302e21494328856b25e60ee437b93b500ca0d5c3b09503102209ac63053b5b152004c0b885250ca215aca3992f306a6018c06093b510220f74135907cb153112408a8cde9177167445d54839b5a38c44eb9482ac1705c4048810931120d4c0328eab2c1562260b880c11df249aa084c0d902120302be3c6f7210f618404590869563444440b8a99156244cc42697c731112ac640b8a9917fa1bdc37c88670ec7105c3b196ef264201040458089007e2ac23b1cc1b12421e5c3b158718a4245f2b05c171264e58a432883dd0a425a6c1ab5111ac16214c88851778eda47c2888d60b0dd64444c389176b14f2de45be98a18e622bda8bbc6ef0dda205c54c8bfd185a6284c53917707766294039922f233e30ac2b7852aa2ef1bbc376881715320d641aa917f103a036420986212c0a12a477987110a9645dac53c17127be0ee420996050d7e) (ReplayFast.packedGroup 6 0x5f565c48a2514de2acc58d859d2d3d5e4621b8efeaefb1d0c584571d863a0b1416783e4ae1b0b54117564985965f1c1f5532797262e0459290fd15d53e9e615829f052e58b40454dd1a41a2754bf989b922be437c5548fd685f34e5c376817105f2467a4aac109102e25546a6cfa71ba1255608489550da635324aacd4d0d2625549938109305a4f5cb2492410b3a53acb2689e511ba36bcbda9522ac9353acc16964d248227942ce92232c8f0c8c476532792aa04246a686ad0d521a4c99393d72b6e4354c5594072e1a591c9a69856ab6f216c084544f876632b46918376a64f25540848d4d0d521bdcc558dc90df2467cac549558212216c6a686932c92013cb8e86eb12aa6374c2b4955a7ae56bc4f18ccf2822513c9939647250e20844aa8e972b6d591eb2395aeae3b04246a6971d30ad0be6295909905f15c761d996db8daa2072b24c1090c36470cc2b5241a4822e2a8eac32323a9548e5718ae70e4a2b82a51c2272bd14c9ea0897d72c96567cad095a92f2238527a5d497264d3536084885b2a465c347a594eb1a9a501c91294a32836208c1f78653086e5924615864b0c9205a4ab181f530c53536a75970d0df23dcc0b89629185610ac3298d4d09fa0fbcb6d80c3018203cc41389d7121e30b49114f738dee562a7a5d71d0212216ca919225296e501cb868f4b1ee610ac223964910760ebc4f18ccf2836208c1f7865315121924b0686fa9ee75c74a918dbf0d163d2c7b9958b03f607e41f6837d2efa0dd27b9c10909061214328864930ae3dcc36e94b4ae3b042442d95232c69591e4f18ccf2c8d58d637b86f92b1605c4b1486510a4a62aaa91c1092e3a19a43758f4b2faa58d422e80931c22548ab1ad7d508560424b8e86690ca6216c37586ef2c6a5f5cb2593d6afaf278c66794111a92488ab1ac3af2c6a627abeac10910b658a4a91c6ef2a455e46a51872f16555926a5b964910755df61da802eae3b1bbc61595238dda548a9cbc6ef0dda57e49cb55f59cde11a2a91c9b5003e1cbc4d34f4b8212216c29f816f2a4653acb868f4b15024894a5188230ca6192aa51c9d11902237a912cbc9244a2efa46fd4b711bd4ff60b7965e9e97548c048808f0212216cafa8f4b294619a433694970df20a74ac5806524d645f40784f4b8212216cb0395f52a465c3429f94eb0122023c30d8f4b0ca6525c37c829d2b16019493580d907de030cb6d4f4b837e02449fe8f4b0dcd5c365e3922517795b6eb679222a9d753ac59b56cf86460e0488c5607abea05bcb149597011157d604780912be9548e08486eb2a455496113835aaa4705bc04894a30cd2548c32854a382de192a29fc16f08924264a4b965e85f301c42144109821214fc35d827b05f21814a5185ef09a2133442688532436458c910844d2c52511437792172a4a047440e813b0a1154963028cf71b3e01347c042f98a7e214c17c5163812230cc22796cf2ec50be69f081090a7e1aec13d86ef2db60be437581090a7e1aec13d884d2fae48bc8b182a73132581c7688064a2c7213435d844d1bb358a4c4c42f9821214fc35d827b2db61bbc426980b2fa6013ca9282f901260964c5842f98d76458c2268e7324060be46ec55258dde0244c239524adb71bbc42686bb089658a4b0986ed00854d9677d9364a4bf2c7492f8b1aad975e445bc4c19945a29dc55d8c18ac7728945378ab3183154ee2a887aea88b010c01f85f4a7cb0e146e94cf782260ed49f28f44945f0c6412482848a7f14fc13d869319ee28bc5d48bb31dca279448792c3aa762d2a517ccf7145e0424644980b0772181496153f3ae1a278a961c04f2c7e4986c578ba89ddb2f1c3948bbc99ef28bc084853f04f61af435c83af31b217a440e4a2f821214fc13d8693145e33dc42c8eed30164fcca228ff124c22bcc59491411dc93bb6bbe8bb299ef042429f8a2f10b233dc9f98eed23e66162776c53f27e6042402898350c125b6a67bd80b306a2ec229fca2f2faa04243028eed10b2207429f8cf722f20eecb1d98cd09a2133496198371b7e4f7437d86930d7a00540fa96cb07de63949ed56cbaac605a4a1d52c38df2010c0b884fd0d7a4b0c00980c106a250eab1dc3bb0c0a1bac37786ed306e509435c86bd02e2004ca1d917d069e623a67bc53f2faa28bc0848605103a3bb41df8cf7224a21643028e550d721af4b1d86ef0dda396ab1dc171021a004c06080d70f5650ec76895ff233e256c388543bad960faa72ac5ef021a57e267bc1092faa1814517881d0a7e3bb41df88590dd61be472a869327b633dc9ee4e558bde1bdcb7f453f82125f543028a2f103a216477683af264a5c74a1d98cd1b7e134426680432c7607ec1f28e551da217ac32492170a5614fc7c0543b8c0a1bb43778e5b287659bab8ec1090c0a1be437b966f284a50eec5c943aa8cf12142419466ac0f1bbc37681092e3a010cb0353b597521cdc57e51dbb0e21daa7d4cfa9075e5efc8ed81f522561bb4ab891bd301e4ed2beaceed313933de5998afd19ee2c62776cbb3021228bc77686051912602c6cf97d4b1cf1ddc58f4e759cb6047473a58e5b1ca27446409208b1cb56c441258e18eee2e9aa33d4670ca161d61918407086e0e0465c8ccf1a3a24c4c3a8826aecb333cbb258d3845e414a776cba91dda62bec0d8ba6aecb208c6a495e50eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fc353827b0c0217bc929885b10be27cc2418eed09a232247d48f7329d64f7427e927319e652dc46f9567318d13f637c84fd2b153dce3758de131313bb608486a704f6494c30098a91c2e19a433694970ca245f40b895630436010a6e8cce70ed527ce084853f0d4e09ec42d86010bde494c4f9982d24be374426884cd1dda1a2c6df804303f607e49e092211ee610ac223811d30164d627b9d63707ca0fb416795ac9ddb03cc37c96352b16540ca75969302e204349358381064610aca1d836707de243468e8dd9a3aa548a6e8c1090a7e1a9c13d885b13e61804c5486531ba237642158d4d293e48926ecc53f02121a9c13d885b24a627cc30098a90ca637447768e170ca205c46ec98569ddb53ac6a69225086e527a6ecc3b32366120c8954dd1821214fc353827b24a6385c328817110b627cc37c963528ce562a6a6ceed16d927ce35386010dde27cc72a966f0dd660da4f9c6a724a618042f78e170ca205c4afc453f8212205c29f8d4c92ab6134411453f8212217c4f9853f0f67632c679453f8a7e37447b987b313e62554084885b1bb261b486a917d0f5e528c8edc2cb00c9435608489550a7e27cc6e88f730f6637643348545233e62626ecc6ef31325f24bb58171314a104c113943b29551ece084885b0dd643546ec917d0f6601bcb7795e8a1ab1bac37c86f72b1605c427e86a90d5a435488f82fd23b650ea7b9cdd113e614fc0848f73306a0fbc20b917d29d64f746ec941b13a2320446f92729bb319a4290919f1bb13dce6e889f30a7e25543758f72a4b71cc45814f7382125f24bb59899003205c484c98a49ba314fc084958712a93336c688bbc93e714fc084984112a914fe08489550a7e4fac6668f7313e610ac42d94eb305a56dc9ed92410b3a496c6e88fa128b33004993c3232175496ebea877f157e29ec518969f164133364f993eb0a7e10ac084862710b64c9cacd94b5282a101c92d8b2093e74fac29f842b0212216c66695b713e61baca4f964b0ca627944f1947927fa243c667845d2fe60bf4a2c882507de0194c4c5459a9424a1c3b89459145a29dc55d969e93e72f245eb8b41164e2c2c2038313047227caadbcbc717ba2cfc5928b092f966314191959d84723b22666c10910b625549f5853f0856189c7b993270dd6566ca4f865327fa117409182fd311e05c40328ccd0181566e5c18b9516822c9c576840721f9527eb25949f13c54c9e5c98a3917ba2b1c59f8b2515d64c9c3f884050806243464597432f6653da7b9c61700960ef4ba9845d01263dca9f5c53f085604244aa86170892111c6cf885b27d64354354963526b34d64b6853eb82122554acd885b0c2e367c29f8447089210ac375981124e60134b2589e3199e4fac411865328e6567435485850a0e1b9c2b696770c99567600b95b6a7d7278c66789e51c624a1cc3185850a12121cace877116fa4fac5c7559dab3a2deac31c017002a004c00f9599136d60465e3987f17a956de8fe80152d121cc400f559bb09204229acd407296e4f746e8c83b13c6333c41284070db35ff4590453f8a7e1b64084935910b653acc168dd105b65b44920859d2b6e6044a91843701fa592c4f289e31c62243c46e88ed199e451c67487f1154202542f0903d065a566c5498bf9098621c2c08cb2511be597e1918f24ab6f1b64adb96d0ac0f1c945df55b7a6b23744150853f0db252d41f783e4a96b4904a75982d2a4610dc87e925ea7a74f4c58e53599ba2023c049853f0db2255408495b7305a53ac7b993dd27b610dc920859d296a1a4c9ac9606a96b53ac9ee84372c9a51e4a5a877f0e4a39e42038b1ca96b28945378ab32d3e2c6a9acd62930213dce30b804b077a463c3728c709ba304244aa8dd110b614fc36c86171ee61a2cb2f90d50d521614b1494b52b164d641f383e52cee0a6ca4b86e6a6b3501ca7583ef26b21b9c32998631f262f74b458b26b0c753aca5b9327086e4682993c437264d52d62c284cb2c1a52d27b9c10910b61b647b95013a0262f1a6e8c53f0db22554084885b305a53ac6e893dd27b610dc920859d1ee6581eb2589e528f223b419197fc9ee7581c86a86a92c52376637c8f729ba3042430b91c28a7f1b6408489550c2e367c29f9849009a024c08486170142633229fc6171b3e612442d853f21aa1aa4b14811f06fa07e412b46d98212255430b86d930c601346e88093231e1b7436b8c2b31313746c3186d90212216cc55965f1bb23742c55c85b0a7e4e5cb1486a90025627e2c286e6b0c71b6408489550c2e367cc31808f0246623c0b880c1199a50eac47c6ed0dde022aacdcb1d2b362f02c38cd370115618e4aa81090c2e367c36c885b2cbe3744354962930b31bb4377808cb00761b4be3565f90b61ab40b796290242073c36f965eac0f1ab4b0346d98212216c4aa86d93006024c3759899003605c4a1d909907da10a403894970a566162c01d1f310b6600cc318dd98d523762c31c017002a3f5c4dc91fd0026457cb449235003e10dc19182390f7e3b22c01c6ad1bb11b668f981090c2e012c1de885b3006023c63886d92c5204940775803a69e096410c8e8514360a1a4aac10910be255265dccbb30062d8ac2cc3e10c9d60d61f383e502d205c48de9562b007600c5da57f396f2587c5894e799cf220f2bebc37d005e0fb2af4c2d52bd1) (ReplayFast.packedGroup 6 0x406ac88d1330df246a4910501ba80e406ac87c4072d9d406e5998b191057101c41583230702406ac17c47b29854866714885310aa60bcc8786110956640435f985902e2194490c84fcb08f010cc71582f90aa214cae75821a3861ecab75d82117592ac63928ab0aacb2f0cc178bb8a90f194c71d51a98d7e149432886f72dd5066e00980170079065e0ef81970336173280fd01b10553c06c238e3e9c5338a430a881d077a214c426990710aa407cab294869c5346a4429884d10aa3c042fd8c592f4a41e4c1b864b0ca61bac5d885fb103a0dfc62c80f316662d2c195842d1c525d3a780c84d10aa2ec4c87991110a6215478059118c2246a44298855200a12acc80866f0b9e0244a2186eb30b24fdcbfc884aaedb5db494c56f5ac864b7cb7a590f90a62154bab590d909662247988571321736fc9185889b1ae480cc4451a990a6213442a91a91762559630a8ba9175a2d2c8e19564b213036c2e759078c2a478a8d4c855109a214c35d91a90dd62ec4780d905320517664eb8ccf11ba17647805905975a1dfc5d35903970e2ccc5a58adf1b46274e1fb89d3121964063089005095619bc050859709fd63563b88baaa353215442688530d761afc8d48b8716662d2c56f98d5282340846d151a9a3525044bdc804f31b9504602694110c2240148c7866f0b2d46a68d497572f73184464451a9a0262eb4bdc8ae316022e2c5a78b372352474ac79d23d13ae240cc798b18b1ff44b458c58f9b1f248f44eb8903219f433c58c58fda04e1c243b558fb8dee599c04558f9a1da20ac58758f787725a9a685c3671a164db2c7ad575169d63ce2038344b04f42a41f45411aade5044c138ba8b0532c3cc148b44b1df1ee45c691bf16cd63465a18b532f2b1d245795345a68a2942753c52724611f9613d87f51d4e1b0422787e50dea4ad60b7844f31613a9e3fa88530fea09ec75398d106be112c37a92b5003605c4bca83e70d7e38fc426933b22660ebc76858d18fea634435f86bb1d4e09ec37a98ef003605c4009943b0fda113489983ef1a6e213414482fb1da21c8c37484dd2f922dd4a038171024603040618ba717562ec46ce89d713b238c44ce875b0a16467c32998f19b5a2e1ac77c7f531a21afc13d98edb1d263ae42292e4b1d31bcc04558d19d4e5e54c6856d3ada6077abcac27b0fea639400c81711856004c32885250a362134bca58e5889a4a2ac68c27b0dea4ad2b20c73b16d95426a848466a72b381c5b052b59d4e4f6c13d4ea790aa1fd613d87f50dea1bc4753816f039a62c2753d8d12c824ad442c827b0de21bd437987f51d4e1ae49f58013088e4e52753c6cf1dbe3a9c2b9856b0aee05c4a398723312648bc126831d21ca63660318810b18f094c3915641b1a24ad442c827b0de21bd437987f527d605c4c3880930fbe3b7ca1d8ed12c821c8c69198c6ac8317ac2f380c106a22072768cecf1da2590209dc6e909aa1814c6685f1103a04ec02658d190be4ad2c5ec90f1859596eb2d875cb173306c768587188ba624a95ac27b0dd21bc437a86f30fea1a4cc5c92b50e3615cc02192e50d9e05c42f585e72876030440e83ef01860d440ce8867317a0dfc078919f19ee0ef4285956725ea2794c688f9f30e256b2c68d2f513ca2eac4f189990eae2e9c6c0987192065696ad28346a56b09ec37486f10dea1bcc3fa9871012615ac2bb808d02e251ccc498d25256962e613d86f10dea1bcc3fa86a70d5262e426e9871b0e2348cb778722b0e361c497287230116631e17d8d36b0e3573417f9870b17309ec3fa86d70da61aa437486f10dea1bcc30b881d10b662e438d804325ca05c48cf943b1eda14ac28491791d9d62e628384ff007a10948cf58b1811e624a6facdf5107162be21b8b3eb15727b459958a5971e4fc42ed589997ae2efc9acc73b16dd1fd69ac885f04f61bc437a86f33132384404580890fea4b92c4cd35910b609ec37a86f30122024c04681712c5230ac328845d0ae215b4391836d0db62072c3fcb1b30db2e2459a87f115c161a65ca8b2716821fc4576584db0022e3aa5ad4b516f960d626d92528687257c383834311d95fde5c197f717295fce39d8b10afab2da43dc8b66ab5b3e0c5df535984f64d6442c86f50de24fac0b88c2b1c22194491780930a3656b2708c1711c2230aa767c0711d9d5ece8a0883aaf2b48bcad6c691054e06840325359a6b209ec37a86f3011a05c4328856d0ae248643748c2b1a4a024c04895ad256b1174391824d256a32f2b98c29b07d53846b988e10aea713dc14056ef860a1fd2b68c7b90ede5a4e3ab965b107556b6ad688592c524fac13d563789262d72090c12103c6073ab1ac4d3256957e600b8015288957a637986f5288956b613d93590de61bd404681712c5230ac84c8c1aaacf559c5eb559b81260244b068648ab172c6c1918b34ab0f0c8c5995567961652f639e8bbea6b34d6443354b58f722dea7cbcf97176552ae21b8ec8a9472bf4a4fc73d174d4d66935827b26b21bcc37a86f128ce19d4a5e85971c22010c01e8502a8cf30ac3249475008600f490c8502a89f0ecc73653eb8dea4f6e37989bca6b35fbc935c6e904f5489600e888928e909ee13d885502114356c1f98689f5319440b898589ee7237c4f94eedaf2a2d924f9d221289d237e1d9921489fb15b427f427b8212)) (q (ReplayFast.packedGroup 6 0xdb4425419794fa010417c86110dd221344299407055621545218f31093a55ec91d90a10a0205b400981970fda4c5c9458d230e4613c40a592068a03184437a850094fb010417c86e9109a214ca0382ab10aa290c35f86c1108a4b94798849d14fa50d637a808a94fb184452186e9280e3cc4abd85cd0c86194c53e931f19920ed4a5195dea7b72c2439e8bbc94fb18442e68653090e1ba4a038a4306fe03040798ef92f92470c53e8bd5167e2d5c216901a94fb514c4eb895f1206243c9ed8a7d16514f6e91e8367085a572491b87069e630dfc30885c90b9e194c33780c30b2e14248bc932531f22ec2155c0410c220be442a885314861bd41558f3131ca4f6c04887eb09a64ba499986f304aa519c04691c304e605c409185050b8e03029edce110a03140424e803d308d14062e4866f0a02165c26784fe9e630aac17c86f50082184435f86c11092211497298e902e258449dc85c880830be402086bb18b24c8c26d84d91e621bc4850d2a90a5648ec03892289e630be435d932309b2136c2fd86f50556384472d404185f21bc402042ab8de20be2020c2f90dd242841558041204e3cc2020c2ab05f23c0415582f90dea409c35f94351c52467c42286f300821c8a714c66f23350aae42990a105560ef465e42abaf7653342e485cf0186194ca77940721420dfc15582f927b60ee45d88e2916654f6e37a83bf01c24f6aa66c81b214151fea3d8413058e0faa850c2f90dd24282a2ec84b038a509e379923aa143214c850522b909a48aa9eec7eb2f514e5e37984dca143436c8508855109a0aac915d407240f640c5d850a185f21ba442990db21420be402786bf0d82481c65e52198d821afca385207903a214c42298d704961c8c3799182a143214c15590db009e207465e82f931ca2134429934f048e403480fc01b02e25d040918c2b0b860302806c6f300810486227816f024138a658c89958646101c80f42ab85f21bc417c86e9132a0aac8138e291e63466c337881b2b193c0637994c29c53409c17c86f506be1bcc8cd94c30cde1afc360919f011638fa155c3af07660ed4714881b05f21bd411694ef0b92173c9c1866f1fd602ec15586bf0d82004c762c45129990aae00d923b0126214c15583210f525172714c3af076a112c40d94ef0b924e0cb089628932b0be437490db132a409c40e85c127721924017884906ed265617c90db132a013c71486bf0d822124ac195429c530be437a9317109a214c3d489af064238a4b198a552f7a44aa714c4232cae32d615594268ecb1d9491849af849a4d3a4cac44b0dea0ddc99d802f31251d96b0686f52d410be64298e2905f21aec3b2966f263e1bbc3d9476585f21aec99185fb1c525e9422584832ab10be67148853109a215417c8611263e32d44ca8f012f4226bc1bf83b5264a1d947628c091e621494329842b2bbe406c35f865102aa403280dcb09177a2d5c592831304120fc41928d20a01b4f4c203882713a2246467f8b4a9d8b4284c7147659c5226bc99283b510aa214c17c8cb5263e2654bd086f9045a18449c187650a0a006c7794cb58c222074255932523fe64024cace2905f24c7c3088853109a26bc1da83af132a127465a957b0b9a194caef93dd19e6514c4eb8725120663d265ac44b0df607ec0fc97d694c300bc1be49af94860be24cacdbf05f2184480d938285f3213442a8bb105f21bac7148853272e26523b2d6f5109a38a4780842310a6173c7f586510eca1d7c3b4884b05b21144190499585f251fc71486f9109a3c044298855103a26bc349884921065e844ca90270b82193c0179184932b108c11686f7132a46141ba80f30176174432992df2b8a1db441189d7169623744819575240e178c2608cb516c526be4298e29109a0be4780947f103a1be442a9219201a5e84b2b80730b361bdc2708ec5132a461495481150eca5dcc9104995803e26544d089af136625fc1d08a60a01b38a440e92190df24034af186f722554866a6185c1111140367148853109a3c04a3f804f24562154b2b80730b361bdc2708ec5243264348068088a433114c22898d69e030d7c22591330df23cc478042f99c52213490c82f90dde5b641d786ed225603841ac8357044e1c34b198426adb3214c71496d9299e206c8419856af470e5456756d990aa214c58c8e2924321bbc17c947f009e533c40d97a32dbe4614954850b17562eb43b896d8af4721544298e29299e1704324850b175a2c64c6a96d8adbf595c111828705a21c42b6ccc0113b226745d58eeb1751533e40e93978766615a17cce29109a112c9cb81712c5234ac35f961105f24ee4b33547fa73e38a29cbc44b272d48667149219273f1854620521990a638a4c2b83b321064864999844b1b7e5d8ca6752199c522154426885320362c64c2b83b32106501c90c850b175230044ec899d2dbe5f4290cc8530c9219443398dbf28fe5f040b950838d7e1b04bd1501b9c520ebc6df901b03f201042429083049211fcb1991632f7a5b6432451638d7e1b0400b508384ae0c0c03591851db6212a80dc3af18c2420c1ba4e29909a21545d88e2910a6213490c86bb0bf631648b19911203660dc72a9820a03738a490c86bb18b221344299163322217ec42a97d33152641c9cf865320361bbc72d84a5228a04de09b881ca0374c8cc1791450186) (ReplayFast.packedGroup 6 0x52bcb9380e706b93c0e35592189aff1aac35f87e3089a3c0a4d3c2c90d561b0435f86bb05f201044d39621189e35fc9dc84a5095a164cb0487ab02ce4b324d3c2c90082269c42786bb0d5657a44d9957b2772129425686ab0d821afca3886ab0d7e164cb04876d0f561c3c0b3808b2cf2064c1ad56799762535c40c837f1e36090c18c827eac131f8c408831700ea059cc4749b3ac2e17442e4862301b61bb4377897f193a26caaf4c6ab05f25742a73d4e72b895746a738ba6ab8b2ed4a8fc73316c5539e393873f16c9269e17c8041134e313c36080410d7e269cb1086ab0d761bbc6bf8f6d094a467c0454d7f8ba2172431180db259d313e5b58bc5157b1ca45dd49a78d56269c7b6919f157a1294b044abd85920be4627919b0e121f8c2a38811063232ea4dacd7f1781269e17c80410d561aec55e86ef0ba2172431180db0dda26d439989a6a9971f8cb91872723f92af635586bb0082585c16482f9109e1b0435f85d10b92188c9bf80e5028e051455e94cb0b2601d4977831b30aa534e18d828705aa2042a65c0731d9e4accc698cbaa813621c5e052b3802a0a7ca0483e49dd32f1c53ec72717790b2602086ab05f23ba4164865325be19bc3388a7d25654e06aaa8beea5674accabd8baf2aaa2fbc40c951330ae0e64111857f24454ace5d795551032615c1bf82230e2245ec8edc39917d929f6164864325be1afc53e94092ba129f635f8ee905921bb435586c1137a38a4009464794522adc9598bc685931aac16494f88b3311449c042c980821aac5d780410d761aac774859929a6188c32393b9095a129416486ef2d0a26f40b38cd68593010435d86ab1dd21664a6986230c8e1294b0480410d761aac774859929a6188c32393b902aa12b442288490d821afc17c81670026335c03a883307de0b24167830714fa5d7a8b8cbc322c71ccc5b44e0b8e5a1d145b24a7da4460c941cc88191382246c1ea842d2a260924c2b4647ac2e1744a6c80e501b6335c37686ef10663964b50459994fa3ba435585990d76010442486ef0c8e3db4252987c8c8f17442e4862301ca036c66b8e0b316e022c32398929dd30be40208be09b6736fc50997751dd1313e36086bf22c6005437d44b5858a204217cc6f10dd20be435d91710fb662cc17c86bb1b6645c43ed8e7323b612d433792df0ca6213c627804126ce4b94691859308a20bdc37995e9102248ec05e82d505ae45146f4951f29954d9e35d809309b64f749b38764a3b745c46d982f90fb639cc35d8649204e5cba6d9d17105f21f6c35d98e52b8a30cc97284db0bea17b42fe8db320f20474b21801923b553260b6923aa2e345c4338804105f2313c4355171a9920be435d8649204e5c1c8b895e8a9930be462786bb29921fac70895e8a9931aecc728041186621ac97286712bc5313e35d94c9194a59e405f81c309b6136462780432142502473942f98de20be2780c0412bc10be637494e705f23c043338ca50c92409cb8398d982da60bab93d31b10313c06a738f012e4d60863ed886aae4f608433897270fb653e2be8c74516c55c9ec1086710cde194c02094e705f2212cc59972729965f44c6c84510ec9636637998d8afa3006cbe898d8a997532ca0c98eb9e363262c6cc84b08aa4f7418084dd0e455c9ea7398b305f2611cb9358b381225172c23c84b308e114412692e50ada1c8ab93d4e710960be402092a90ca207149fb9847198e0ec4b93584788aa4f74ba054afa95e2062c10d4e705f21924813972f10961f6c17c94e7008219248139617304221aab2ac73b177552beb2a873f295d60be37986f50111608632490270c96213cbbc985d012201cc379852aafaf2e4c6d18b3eafa34b6c0709726ae2336745a84c4ba80e333c4cc97c12836394c6259710af832f545e7918b17795bd6b97884aa9cf1ba4b7a884f0fb6010435586c10d7e0be4972974129ce194c96f866f062e164cae9881110920b2c183825329965ef6a29881915fe0e4459a54e7adea1b0435f87db25ca010435586f50de6137439182f529ce12c451b85471021506668e8ccf297250645de57a5a1da2d343a08af2adeb1afc3748cbd2dea5d063f6939784964e5c39156f58d821afcc7556d99c9e2ccab4bcccf12363004aefcdc316ad0be637882f89c531134b084e0b99ae20ccc5998b685f30be43748f0105f21afc3608f6d0dea1bcc3748e29233e022cc7542f985f26394ae28e0b0fb6212c22792e50de6577caf1cc2b2ab1577e97292df2aeb1bd48edc08d02e219442b3856d0e46095418d881105ae476a705c2f90dd255d470555c5b1ca0d7c999844b0fd65a5c71f5575b1ca01043338ca5185605bcaac98732c421cfcb914e0b85f2639402094f90ce253bc32591030c9230ac311816f028e0514b068e0b2ab31bd4b074e0b8dea5c8cc6b8e0aa9f3010443542f980821afc36086ab0dea0be43ed92e510923c0ca73c5d10b92188c06d98e8a99b2f345dd877717b1519e5de941529f1514e39f874115e93cc659e8bd916466314af78a5c9e074b7c3378643052e0c5c2c998d907d10be653e82f929dd29f602094e68a0348347eb84071e050be602086ab0c46539c33886bf0d821bd42e880db31d90aae5d38baf032f1d0457e404185f201040cb86bb18d9065e17c86f105560be40208a4314fa065c3f593dd25d2))) (q (q (ReplayFast.packedGroup 6 0x2c6456f8c3f1aa63ac43ae54359a6e50d2b12d6852bd21eb217cc041175e211417c4c51a112314428b52b3a2fa4acaa1ac5c90ba2184c7f5982685f33c0436086bf28e20b2402082f9286a599c07084a72772059c03a886b2bd35a1400692caa86b01049668be085f30be4164943525e257a4abd93b90b9a13bc35d802f00825894228837728660f1ab12d727279626fc60695c917c21ce4391824b27a1572659a95c930d957a6020801b0d7e1744a6c852b0a8a569443555a7999e5e92ad2ce59106550d61648041286a127404595138dea2f82a1ac2c900821744515819d1cce20cc43553c7809a140a17cc6c10d7e0be4a3852cd8de650d2627cb1f16423a5c5924c3d81b6172e30985ca85f301044358c3d089a0b24020892110660fbc98384190836129cb1282f9220600649788d370186540c11789e105f60df498d83c32e4e270468e8ba704fe569458c4c3d889a01043d48e67187a4634676829f02e2022c3798be0987b113436086bf05920be461e852b260e467c959808a987b129c2a296750c9d0be600d849d2c4a59d461e42c9abd2215caf48667278e544c16480412b4e4b34020951305f2313aad3d5e90592199c60480412a2658843f486eb0082544c16495e90cce30249e388512e522cf45ec8ca502aa2f4cad38b5517761dfc9c852cd9112192c0b692ccabd30104a898baeab4f544c9e382c900825a3c89991a92b4e613cb105513aa26215caf4573797aa5b7e3968bc6ad5f2224a6f864aad571cfc5da5697838a212a8d4c6f92351407680e864aacf336944984f099e122d92323cbc3169e191c59b55a78ce21e64ad3567190260f52b04c6eb2a3d535e58e8bc729ae31a225ac4b50ed5575658e8c9d169d56268999470a78f010435593c7175d55561d68376aa270be49a853c785f21aac9a8cb610e662ea296dc845109219c49e38dc90f2e1dac32783e11065458e1108280957b1cb48b142c985920be40208abd16d62f14397985aa4332f043968bca957b0b2417c885724322af45b2521985f20b2442b90738e663c263a28bc2957b1cb45b449b3967a5cac6d196ab160d0b261648041175d0b2655e82f905923c24bcd89b30b8641cc96f8671176242f44eb888110320dfcac483589e132af483989b30cde45f433892df05920be402094f91bca3c248cd93a72fa6170ca3d835704420f12839c9b30ce22af432982c905f241ccbcd85c10bfa013c5d8955b13ae220440c837f1e365b84b6f951ea0e726cc3388abd0cde4b7c32982c929f2379483993511e135cfc377919d0dda51126f2c44b2c112af66f282f905922af402089b30ce24b7c3398f0920e642f44eb888110320dfc90c92db009e4e0497787ab044e1c44abd8358a7030c6c1108286a43320641bf92bb2e4d42f633792df0ce6194ca5c8827044e1bbc37683ef1bd25f0a839c9b30ce22ec2784c65327025554a89881925b63ba61d28ade9bcb26cc3388abd05f2194c5d8955b13ae220440c96e10e665aba55ec9b30cde4b7c33980411bca17042e38abd22fa570ca3f947b06ae113c22593bf0442077c02895d4957b26cc6f286710cde4b7c32982c905f22af4774842b08962f9478488192e7e12944e089bf0dde333c6069073217a46760b88e112ff219442b38811058a0b3c032507397262cfc59289c50fe230b40b88aeb01e647da774c2f9059258a4b048be51e12206425289c1199e1bbc8394de5808226cc338866f25be19cc32982c905f22af46f2844b233a45f4774973f2e6e1c42774cee910325c9c1bf90b09dd327046678ee924325c5c3938bb6a4332f0471d8bb4a33b0be402082c91e125cfc38886ed2bfe088c16380650dde57f2784cbe51e1220626f2c2f900820b24b149609243245f4ae183e501ce0a5c16382c50536013c8ce8de4ac130d7c99990990fc61f840b78e3ea4332f9490c8818a6a32f9440c9765138148664e08ccf1e121bbc37690729e1327046678f09136a59c45b38729176d3c26a8f8bc6957b0104af089b385920be4324864b1c2e2af4af489b3315217d42fe80bf0386488483c93512c1e4cccb8386ef204d26ce90c8041059219244d9957b204e256c2e686231e1253c4a21870d29193c2690c89b305921924813895b0ace1504a7495e9109e192c0aa94f108561bbcb07870902ce204403a830906363c6c40c89c11396333c48d88872b8a556caef8f09161d577eb4b882108cd5716aef8b24a9972cfc5928b57085a3ca24d9d21905925cbc4d94f29abbe3ca463449b3808257a442782f9243226cc16486490a16571442587b50e4e5e3a90cc2c90c92486481386ef28e948661648abd0c9605bc61582f92996616490c54cb808257a442796170592192455e864b02de58340b48c2b05f2532c99985010a36583c03a8cbb06360854b04551f8e4e547ab04c5d10b923fac0fc81450501140600a8500a9971f84a6555e985f245c67059170a43347f43999872957b2af416486490126256c04797071e071f8c6bfc44d10952af6020886b01260b24324895b0c960be40209103017a269ec478be085931aac35f89a70cde164c96f86730592010417c86c11afe58845b58bc50fc60c5c40887ab157935fe16482f90d561afc4d3866f0b264b7c3398653109e3c0c3f183171afe204442480630f560b2c16a83072ba62064977837f0492) (ReplayFast.packedGroup 6 0x3c04918414d8e4e354c570412189e6048402082f905925cfc75886e90e224b7c3378223043a1bb48ce95fc82433b4c279804105f2213c0a686430ce64b7c6f294f51d12407c3f0812120d9407e02082c905f213cc32192df1bca3a240a68ed3109e0f04ad34e8985f2213c164901f1d11569e1e192df0ce641b42c395d52b4e4e0aaeac04d0a06572e2698c3cab4f161c18d94d3102213dcbe382cb0af219141f55569854e422aa52cbd917222ba4a528b3c829b13cc16482f90c263a240a6816f07821944b4b880709fd3a26708817109fa19420a6c4f305f20b240208ed30c263a2496f8de50ce6194c427814c8783113c425414d8c26077c83685870a1213fc02584d32ad24e241e080c3024a0532ab4d2ef1c5141b600b85009d1319243258c2b02de583427e80150a56010c0cd858d1d1113f62c384fc9da7010417c884f09e60b24049808f0fc6190c329867325be3b4cbb9906d0036378491d815527ee4f34a7a95690f561ba438881fd04462a149f798f32ab555a67819788a9eb0b242fc9836a79b077c30994f4a0db3b4c321866f011e024c2799231090a14aa781d727138226fc6678c0d279a52e4aea4ef98c2641b2769c2f909e63c0a714cb2317b2533459e94211329190e2798eb1059113ce02082c905f261b435f86c1002613cc3f18f6d0c863be4ab48e290ca612ac35d884f1da65dba77cc4a72772467cac6816700ea0c5cbb28f049da761b4321804105f2213c16484f309561afc36080132d9a194c7148ed32575190e02082c905f261b435f86c1002613cc32195691c52194c25586bb109e3be4bb7556985f24b7c18b82c909561f8c2288dbf04a61c8c18384ed0596204277cc64305f2213cc3680190d7e1b04009801b1c524b7c2798653059212ac3f180410df655a477c8b0716462d545dd97d917b13be678d8ef8aad30c5c12593930e460b542768810a727092c978c04b05013be6ae98818987b4bbc5dd8bc50e562c1a321c2f90d7e1b04c368013059213cc25393b902ce01d418b80bf02aa62a4020884f09563db43f192f12b1a3c143b682cb10920c1c6df95cb0496190c5918b5517b22cf421693928c875c9c7ae95a7138113cec3684f30c86599c07092df2596621a321c04130da13cc17c86bf0d82004c42786430ca619cc96f8e290f561c441118baf2ad23f8a321c2f905921f8c00d80193152174406f94d90f5614ac38880730b1a4cbc11444f385f21afc360986d00261f8c35d82c9187a599c0708bf125be190c2e780c125960c5c77c8dbf04a613cc63c4c3d85f21afc360986d002630f496f83170032006c71486530fc61aec42782c900823c04bb78dbf08a2572c99d825318f2540c1e383070b9e27bcba94c3d8d7e61b43608013315230f2ae5c4512b9513ce2798810987b0104164986d187a1afc360801305f2213c2e880bb1dce3b146df58a980360be44278171233e11341f38ecf0a5561b636086bf30da51c2c43c2270e2161b6c47986c9da70dfcae98ed2aedf5dbca08cb5517b22e4459e8ae9282252e2c3ed76f175d61b6020986c9dcf2e9c5d797271382333c5d58bb11dce2d2ac36d2cd30bb2ebcc2dcba730ab1c9c5d4578996aa2f64a669788b04f1144127837caff33c142e657d7829a289c02583c0af1f3ab4bbcc3f716955dbeae99726ac4b0ec40258a2ea9eb53d41e0814cab974b6cae55467ab16519aadec39723ad327618c95bc85f30be464e82c9206e5892bb2c2d705aa37a2b12c0412c495ca6025918eab93572458d4c9d80820b2464e84ab05f258963788be0abab5f5c5ab52cb80c64b2aa7cd1a9309e004a780c613321132767808c9ca9ab02442929230993b327417c8c091112192ca7c96332cce5754af094d52e0d57860b79470abab023c8998172a9f30b2464e95d4a4eb508493a4c9d993a53e296dc451270d49dea7f927715a1305e68e923d17ca2c645a58c171761327617c80410ce2440c96d94d90a4228acb198c0b2d0928ae5d78b4b193a2c6217cc2c905f2199c355860b194a1924515895b012216142b686e70a0e063c0ee8141209528ae17c961b05910be617c8a2b2bc2010416484ab094e589443556e9a9e2520422a5625aaf619c4b1242f9a9f2578451582f90ce2192cbbc96750ce2599cc179778abc301045d7804110d60b24af084ab14560be4338864b0c92256cc2e809100de05cc6df95e105f219c4324895b29d20b24515957b1a0213bc32581550956010439194f127ba10ac1268f1b103250b44e089cb1236221c9e88dc32ede2bba794cf2916495a5e2b684812475578678095e0aceb5d8cb4b55e185920be4aeac64b008259d4435543580e2147c04481729d635ba480e4a2b9d6228ac16484ab2c6653e43388cd712413ac6a7c943505f201043388eb0a29b1134b634fa79f4e4532a1ac04105f228ac5f080410dea1bcc435867112421924b3385452d41407e16485f90c26006480f4a2b85920be4a1a84ab1e02192c61581691455544e227816f213150d67809434988f1d5c623941aa86b0be402082c91856192c0b48a2b1d63544ca3a42f980822ebc02095e105f23ac416484ab2cce1b0435f988f28e13ac617c82c909563ac437495d50e5a2c8464e8b529d632eb45d582c905f221242559435051217447dd86131fd6193c374850b1d6141a6834875c9d63)) (q (ReplayFast.packedGroup 6 0x2d540078bd88ebf48f44e089bf199e30341b38b3f161a37fc5944643975e048cb9380c11382030c60b45018592140417c84e30c96048444487d52266023c9fb968d0b9a1d940b397088a030484899808f2e0e138e36086bf09c651c227cc30908dd138e09082f90a02138c164804102420be4b4687d50df2190c255849d0116038437885cd09f21d940b3864f0ebe4cc49778bae8ecb339c03a83171e09190e37c98fa8a034b7c32096c289c701045d782c90242138c25584f38de2616a271c6c10d7e010417c81210faa138c279867325be1be4375864119ce1bdcb61876b1b7a3bec0cd8a03058a0a047e344f389c6010451544e38d821afcac48120843b04cc5454121824213cc16482f9043a19cc96f866f09c612ac24e85c709fa140496597af0c861f6ca7487e10df64aa49fd98ce8c870be4164977310962044a4085871ab514062798121043a19cc96f866f0592138c24e85c709fa010417c884f0956194c28084f30242087433992df0cde0b24271849d0b8e13f402082f9109e12ac2e086430fb653a43f187e10ca24aa4b9c8a65144e46c41bf84f127de4aac85e89d7121e405c97789b316a9190e2798121043a19cc96f866f0592138c24e85c709fa5ea42798121043a19cc96f866f0592138c24e85c709fa0be432194811095190e24e90a10b8e19bc96f867303be356c51392cb062e13ec40844fd85f20b24020917d1bca51eca3f951306ae088410d817103be0f1401e803f144d138e10e92df0ce6048417c84e30f56621a271c4e3059204845f8821d0cde4b7c33984f305f2190c27e87db0fc61f846ad88070eca5754050476589fe140c2e1804d044215fa27ec66f0ce60be416497731096114c6ad84fd1b7e03849748ef906da5c6a27ec6732ee2161c5f8866f25be48c40b997c32d2e13f410d85030b8615fc026464380820be442784e3059204845f8821d0ca613cc280d4f51e065042271c2c902422fc410e866f25be194c279804105f2213c8be8de52a264534744864309c61f842804643ae7e621a280d17d229a194c27185870a0251ec96582cd1021140632985c30a12013418d88110eda52c4b938bae89c74acc71f80172c424834b9189b717de334471d421d824213cc16486490c960874255895b0122138cabd85011b7e510450981f506b51406abd864b05925b34324895b271200bc04984ab2dd21bd469392e929e20db452844e380820b242798649043a256c25584e2843b048416496cd09e6192c324804105f2213cb338f4d005e08743ed87e30fc25784b9785010dde1bb4a1a96a08a033b9c1be848503f21bea10ec4f32dea04841648f4d2cce13cc325864905f205bc10e98590dd21bbc376988f0142066cc4b96a0843b13cc020821d09c7578cc2e421d8c9605bc425844d28e104861648121094e127425584f305f2010410e957b0a021f6ca7487e30fc2192432892a92e72194c33994bb187a532ca4097c30c86138c122837c8c87012c5134501843a0b2409084a70956010417c884f09e6140432986730c86138cbb9884b290241b2321c1210a021704339821d2af60b24253849d095613cc020884b2902077c3218451288e356c27884fb009615e461e864525d21d941b991f68c87510c85093cc8a03048410e957b05f2213c164849d0956010427986490c96256c0aa80910126161c9c48501005e190ca78842b1da62ebc50b901f1382272cae98ccf110e26d4794806f215e059c408808d06120c74122837906fe577c7804f298956521250bc4ab1df2173478d8fe31382272cae98ccf110e5e943b68821142e3c12769cf2917b1190e27981210c92256c10e944329e114061648121043a55ec8dc421d8592048424e84ab09e60be44278041043a53a43f187e10c92194470892df02de3794280421d85920484253849d0956010417c884f09e64ccc10e86530ce64b7c2e383c10c864f34a7a884b085611347988ed3294a2c8a798d33305f255d49724643a6660be442782c90c8611349109389277e0494b24919c8c874cccb148e7302490876279933305920484255804105f2213c324864b1856256c2b6955902de05a42c39389277e08747f5864308562ebc769d727138226fc6678c0d30fe529c39389b48c8756aca3a829b05f20b241f282d7059e5fe210ec613279a141c061804b25de2c8ca668b3d06463cc2090c1211da613cc16482f90c8619cc96f866f043a1eac37787110dda0b34be194cb0fc2161c40854cba992356a10ec21d0c86194c09084f305f2213c02094cb10961f6cae555d58bf24802ae5cbaf2b4f574c80fd01f1031532e09086430ca60874271866f0ce63b4c02082f9109e13cc164845320db356cae98baf10323f8c77c901fadc20534780c72716353be612692e889c70be4427804130f90876321866f0ce6048427982c9043a1bbc78086ed2f85087616486130c8619bc33981211da613cc02082f9043a3d5c2718d5b08a6212c3ed88072e5230f2271c5870a1213fc02595ca843b0b24309804105f208743ed8c3d0096201c284421d8592184c321866f0ce6048476984f30082087404898b3187a3be402584e3038a38a6b4b865089c70be432192df0082213c3298121187a0c6c76984f31ce6138c00e84810b9e096432880c3050a0554714837f2996358ca5c421d8592184c17c8d5b09fa) (q (ReplayFast.packedGroup 6 0x1ba4b91418f831e0aa402086bb8de209ea25ac0371c890aa635d8b8700821aec15484b50d26063c8998a9910d6189c473835f175226cc39a96091b1a30f24d9c0410d261aec0c7913305522a6425a886b0c4e239c2718ba9137e227c7bd80f30e6a4b6c57e48e78ea2239c5c38b4b17522fc401d84c5098626cc39a8c872c1126ce4e089bf191630346748aaf13652fc65f8881914cb0e3459948e796e22e045a28b2d07ee542c1c68bef065636e44e089bf1396333c48d8c0d113e221c7ee83d307aa3c5c0f58fb511cd26ce61c8b32896b213c25a42aba1da2d12154c6f1031d0a66ba68b52831f0aa442986bb170e0a6435d804105562a640c782a90d2626cc5ba8a651032305c39a8c87903236341c68c3d95fa2b7cb128b32982f36341c683a315c62cdcb128b0094cb27044df8bf1113e2ea47bd8aaf1756130c6458ce90076333c2ce8931016a28ae5a58bb12dfa43b41988d6f0cbe58624fac9bf16325b245a542ab975e1aec5c382a9031e0a64155985b1456623a155c2ab1fc620641bf908317c90aae020869305520a644278b750b3a27044df8c8b113e33a4807903d155e333c2ce8ba917562c645d884c3180224c46a2877d0ef60ca41938c14831f010435d8299031e4d4454c418f975e0aac22680410d760a64360869329ce5cf440c837f031e26d669b988e831f113417d82f323c25c9c643818e85571aec14c80410d260aac5ba8b8716c22ea42ce84c12d6a32324d9c84f05510aae5d782a90d7e26cc15486bb0fc626d47f1881905562f924dac0410d261aec14c973c8557092497d42998dd2010435d82a90d260a6442782ab0dea63a45158a6513ea2eec5c48bbd0b3a5c2c4da89d70746270a4faca65175e1f8c4fa819697e326fc44f900f170d27d68a584b731062fc45c68b47165e2e4c1c689f497e3403c4ae88f9199e2724b858819071a2cfa532cb7f168a2e041fb864306fe0e3499d8b2c94571f8c22681711a6e0f9c179917d0b1a20440318545233d289e7ac8afe93eb0fdc760464396fe2dec5bb8ec117010a6615486bf0d761a4c02082ab0dea63a400d89b30532190c12984512735190e32187e3247a289c5d389f528022e424fac59d13ea24c4c758b3c944f48f43218b55168e3c6c97642998dea1f8c18c824b2296289c9c9828104fe0f0c27a8451193a0a644084a278fc627bc42483069367006c0208171109e3b44a1d42ab8d761afcba082aa8c872dfc30fcb770e822bda0c7c0510c3e31c40ef818f03320f9a154c6bf0d761a4c02084b504f61f9451382a90c864fc45c78b5314ca2ee45a993f116420c945158b051492240c4eb884d2e162f52321c041096a1f9451386bb0d7e1b0413d89b305525f24321922a93672dd44d994a294cb190cbe48b3b1b222b9a515cb8f0fda1a4c8a584b71919289e020926a93eb10b4c628c8d102a12dc48a89f50e4526ce34998170fda48f48a584b7265a2e1a321c3af267512d65d786bb170e26cc35d8643096a010416d869317d216745138bc3157a1cd4582822531062f0c5188abf0b3a2cec5f789bf113e177c8078daf020203fc57390ab076e012c0f29052944f1cb43a2874716ca2c04c418225166e0e3440c89bf113e54741db804b28c926ce5f08643975e12d432186bb1366285e5c787390dd22e224d9c7d50d761a4c020859d142e2d4c4d986e9177126ce3f68741160a452c25b900f12ba26ccba64a178d261d1c39c86e9136b1fb457f8b4d229612dc646832b166a26ce228935c8fab01045be87390ecb1ba45bb475fadb22d2a322cb4b12620cac7628b328c8711344358ced02e24b3225acbaf096a546a27ec72d1751138e0208b74896b010435d8693096a138c5e98b2316aa2dfc19284fd0bbb1ba45dd44fd972216743f684fc8a0303cc2ee44fd8e7a323458384b72295138e25a80410d761ba49e484fd27e22d4c2718c6889fb1ce45bb8b89169a31a42ce84e3ad9226fa25ac6e9175e11343f680410d761a4c9e486f531d234dc17d8723096e12d4c528db118d112d639c8b771712414463442f9896e1c8a164cb690e7e2ee2154d74119790a6616582a883372d7439d8b88824363c45ba404185f2215c17c81210faa1be437b84e30c86010404494df01c203040e4884a808313f432182c905f204843ea80410a024b7c3398ce7096a1be43298299109e5884906819b253233744eb888110320dfc1d193812d1113f632182c905f204843ea850125be19cc67384b50df21bdc14c84e32d1a213cc2794f909fa066c02185c70b861412321c50105f204843ea86f90dee194c14c84e300820b2442786430c8a02245d7884b037e114c919875f1762557cb93475f8c26036cbeb46458242010416482f909c60a642808643109e1f5496f867319ce12d437c86530c8a588225ac5870a4a12d2322cfd7212e5c12321d2df05f21f543398ce70df2213c02091a9309e0a749728efb03361dac42586451f8a0fac18d95ff0501140609084e32d5e0a6460494708533138c02082c905f204843ea884f011e44ccbb986f10a02194c33992df19ce077c37b96c305320c5c37c86eb0c8a2044045884b08561d7c32180e10182048c8d892bb27de4bbc5aa8b912ae626ca321c42305b207f4321822c8ebf17e42f685ef09da58c2321c6430c26036c8fb8ebd01e60dfc3af88191646) (ReplayFast.packedGroup 6 0x4346ad4c0780821894bcd43d78166063c1f98fe307ae32cc60381c90082071432586510a421a440cf948899670f5c3758cb31f893a9e9618ba899671bc41ebc0b3031e0fcc7f18ea707ae4aac659848521410f5e0c780b307e63f8c1eb985b014a133491d816d0dde010a71ec35f1c790f5e059818f07e63f8c8ad914907ad46763a28b2aa2b707240e28e2918fd45261f980b31ce6063c42787f31d4e4524850871b18fd45261f980b31ce6213c37987f2a0db2ccc6d883669fc7004cafc4ea781660fcc0c78e112bf205bc95a801d247502ce0598bae981343b45a542a58a4a1f9c02094d518121944917816719ce0a92059c0b30dd63a9cc2d4fc5909e2f82753c6f1016530e60b89860980f452442549f58fce14946039681105a242e14e876a89c70e1c6de40b381662eba1ebd821109502ce5c3906d1216063c7f184e3016601047e283f313ea20641bf83d71d4e2ea43938d8d0e6a02440c78ba70dde616461c918502162b3a61cc0411872089491792b92a4d3d665738b0513670364bbd43d790320dfc1eb8ea70dde45344d98f5906ea60541bb514d88a64e14009912a9d4f2064515c39916310f5e40c837f17c25c2c4e88a2b1d4e407c22983d6945728ac3938d8d2e462b842298f58945747f46c684531eb22b8a4fac4e30b3a41b4485818f1fc63f1405989c1138e26fc4fa8ccf1322227c5d4970b1e5228ac04897010ca630e4899c73515f928ae6458ce9199e16741f9818f17562d2c4988aaf28e20ccc2298a2b1096130c3da915b0e31431e06c9858987330e4bbd4fe3970e138c7e2890b01660fcc0c7906d10d61f6c425845325ca3f8c3298bab1696323457e83f707463ab43bb90bd8dd22e9a7f1c6e907e61f6c0c7884b08a64b94b8589d71c6222046d6881901860dfc8418fe3212f1bd452850839096114c77c8cc7308e4aa2836cfc51761323642584531df2611c603490b81660d7c7e283f3031e4ccc225886b0fc238fc95a816f03f60fb2059c0411f8a189c4858b87191a02ca7e6c2250e2102ce5a2950b0165242e5c38b331f8a242c271985b071a2ec440c89c1199e322c0c78fcd20da420c3298c2b30b1420e0c780410242209c06183ef06b6087c113960530b141b61f994710dde4ad2828c1692e65242e83683f3031e242c9ee8bad0fb6212ca2e845492172e1c8288fc50dd20fcc3ed818f1096113c972890b17561f6c59983f3031e212c22792e517de2704667818f174e38ec32995e29217063c3ed884b0856010459f8bbd1eba242c39f8aeb16da012c2698587242e140a836cfc5237541467e2886aa02f0894c3395269fb30b1c1534fc5975e3f144278bac9f8b1fec7e2951a9f9b2ccc6de8b189f8b213c7e28bac9367004c77d89b29f8f114c9fd938528453f165d786e91dcd3cc61bf884b0fd6550c798935d06ee043c5674f319e363cc45684fb58e722dda7acc10f2aa93cc612693789e5300ec01b90c714c53c0e19893ae9dcf1ce45d34ed38e722cd2768c739176d3a9e4ea92991fae1674b644e898e8a1d1c57a4e3785221d6a6f2c7eb28e136f619192ec9ab71bcc37a808c99a34f447438fcd160d30f661e82c917a530f66ad8c17acaa2daa5f8cb6b09262eea5f2d70316e90fce02083f304f61bc4049804107e609ec0c7928b0fca1bcc374884d08a248ec0aa8a7d9bca2d2a3f1c08f09fa024c708808b0d7f1bbc5f044fd8036305a1f9cbaf0d7e1fa40c797730dd61bc45d48c3d1382333c0c78bf109fa1afc3f48cd107e62e1c73986f117520bdc0498b4b14fa43b43b686f928ee20446de8fd9194602fc71b864a8d7f13f45f8818f19a21f8cbb98e8917523a9c5f2818f19a21f8cbb98b3319a22fc40c78e890fc60fcc27e8b871ce60bdcbb9842b1696270466783011d4e26fc60686bf12363b161958ec187ee4d4a35fc08f01262cfc9f7832b071a0d9c0798c7f0bde1afc26f84f70c0e0a14140822507853a9e5d48c3d17522704667970b14f902ce50a8aa317022d145bd8b2d07ee2fbc195838d138226fc6dc8ead123630343bd877d07aa02cc1b34e898082063c1f98bf109fa2e1c66887e31ce60bdc18097730126023c37990a1247631fc2f793f709aa189437486f526ea059c74489d711022064a5797bd06fe50a499b827e9d135c2c5b0873f177937965d88b3317562e9c3bb939099a321ac27ec84f09fa33447024dbd811e3a9c0454cd1909e1bc427ecbad19a213f235fc01b0d7d36c65a5842d166533466688bf10126063c37990a118fe13543748d7f8592356e39c97d09a6f2d0c39d8b4c99a30fcc5c34bf1831e11345f8886b109e063cc72951a982f133495843f3975e01040c78c1716ea0fcc3f1977319192f9640c97270e660dfc5f28bef17d62cac64ac04b2c7d32365a58b3306560e349764c878e5a2f5261ec72710320e3459a4c39a7ee192a60bc18f089a0fcc5f8c7e3109519160478093008227044df974d182e5e121f9c64507e62fc260bd77308a2480c4da4bf1975217540209519153126d64d98de106f926ce1ba976706f90fce226818f07e635fc17f89b487e719145f043d187e6119c15783d08c8b138c2ce818f2516114421598e5175e2ccc5a5832b071a20644e089bf181a0d9c07986448d831bc45d546bf890248c20c7c6bf0d82063ca3848e79fae3254b4442a98e72))))) (q (q (q (ReplayFast.packedGroup 6 0x194c33489f5292d26d605988570122063ca3989b4942702cc322885705520f0440f86ab14260e345a8844b2c5226d25a8c72d166d284e0c782a90122191440c89c1199e385432994730166215c1e089b5b0b22f821e0c2a90fd602cc355933310ae19140c783c116722fbc4e08ccf136a194c374881f280e208a4dac09128e641da1e0c0b310ae285c32282a9078202cc35587eb2666024442b859d136a194c33494970dbe1b6c4fa837f263631c41c68beb1676012c8ce49f5903e20646a589c10186333c70a8823104e501c2039615164126d60c782a9012251ccaac47d583ae11b21e0c0b310ae1f52154c0b310ae063c35582a90fe60f040098017002a47f4396801e8553063c32282a9103e02cc355844f2c5260ba154c0b310ae004c00b80150552007a4d3d4970c92414432546458166215c4288bd50c8a5b7a323d3330ae215d4af5954e8c8b02cc42888570dd25d1a0c7c08f01661aac42b8851031e19145e68bd917a61dc43f181550c8e2d54876939113b22cf44ce84512ee64a2c1818bc525263bac28592308c8f063c3f180b310a219145ec885717a62f343b8804116fe1aac22698e513ea191c0b48e73178a275c4ec80f50f6a38c4481899d15d24a84398875707de2c1c285934d2a9e600caff8b230ca6351c06788130b7a47c45f047e381661aac3258e292bf5191e32280b310ae2f4c0c786ab31ca2f1439787e316d519163228451031e02cc355977306064a4c9458a128c8b063c059885110ae19144d389b50c8e2cec7128b532a1a333c48d8c068c8f1cb432349b5934e023c04980b30d562ffc94595f10856428468c860326365c9c4e089c9199e246c68a9455180e26d455d8b511ff22ce2603c0b30d562d4c7628b3a936b333c74b86e907ee34da4d3cbd52dbe02cc3558bff0e8a2db2322c0b310ae214435598e5089a58a44d344fd81661aac63f97610bd9063e02080b310a2215c0c784fd180e26d4322944b16451916b9b86451ab636063968bc08c8b02cc3558b53164219146344d5b8ee21cb4a6b49b581661aacbb9830308a2023c04989b499b72f145e98cb58e622c1a27ec0410166214442b8cb516fe2f345c88b3d17b22f4c2ce877119b613f45aa4cdb831e32d45e28bcd0166215c5e987b710a22f643b88b3d00822dfc35589f52542275c4ec9787133a0c8c3ab8b230a165eac8be4cb5831e0104059885110ae301c646c647254e2fbc4e0872d053130e69888b8e980f02cc42886ab089a58a40c78a1390ae269a4fac0b30d56385474b865307de3e9a0c7c0410166214442b86ab31ca1fb4bb986e9280e063c5bf8b91167a2d545ec859d09fb0cac85d90ec88ab3ed45be418f831e0fce7698b3a831f501cba3818f071a3ab20c7c3f7285502ce02080b304f61bc4059804104f61ba40c743d7a922558a0c7c041031e02cc1eb809104f66364a1343d7808202cc3f2827b07e613f442383d719624b921ebc4fd07ae02cc02087e504f60fcc0c78853108e11544fa92e51df2485c90d963493eb010405987e507e613f422a884710a60f5c13d818f0de6284c32986f513e9284e0208b7501660f5c4298bad170e2ec42ce9395174d27d63d480410fca192c32493f713ea023428d816700ea301cab884231425301e02087e5191a09ea509c321196927d600994350a5513f6059804104f60fcc0c78de510950f5e42680b286bb2e1c59990a515bd0a9647c85e084ef3cec06940b381662eba135d35f221105ce0b7923a816702cc0c783d709fa27d461c886b02e609acb0942758f3e2042135c18f255a02441f9804109a215b426b85692462192432892a9245e34f40b387ab10221c4418e827504d60de20b9c9f5031e02cc1eb92ad1ce630e427e886b054a32c4215804101220fcc90b8cdb18fe4aac9b8811306de146c2b38c070a0601340b9864b0ca648bc95c86910f62067c408827706ba569a0b9c04d02aa4fdc5098173215e204413b835d203e2704667891b2e16571266dd2ad1ce621ac1528cb1012215b4c854cb18122136c9b3851b255530e60c780b307ae32cc4fac4fd07ae063c4fa8cb1266527d661c86eb187213f44fa83d699631f8443549f5831e3ea4377852313e930e61eb80b3196230e466d4cb18166063c6ad83d7012232c46df92b12ba1356e65883d701661344ae84cb189fa0f5c37986f513eb0fcc0c78041011a30ac91782a72c0a62e403244fd93ea1bac0c780b307ae27d427e8d5b0dde02441f98d8119624dc428d85232d4136060c780b307ae27d427e8d5b1b02213c02084d10ada135c32498b530ad360604884db26ce146c6584d5ba66615c47d444fd93ea0f5c059818f19661bac27e4cb3a55a510c73944fd93ea0f5c059818f109e02441f986ef0dd232cc63f85ed01e6356c27e86072562540c83c8c2b0ca2624c60d86751062142c215947f00ca5c9c14489c1137e26646068bab16665b548344d5b8166063c1eb89f5196631fc37786e91ab6043404685231f5132ce2b68fa893eb0f5c059818f109e32cc29289f52556136c5f04cb3909e32cc5f04d5b80821894be94cb387ae02cc1f984db19664dc49d04cb38166063c1eb84db18fe03cc83d842b109e02449ee8cb3023a41e49519727185619444e089bf183619d4418850b13323034a3f83eb17560a2459996d51b021d6a659c4db18fe) (ReplayFast.packedGroup 6 0x3ea6951811d0b9a006c34184b09f4f173c9c180bb00363164a9f85f09eb344dc6398c6d0176045c68086cd1e1e15dc13993a49e771854c844f31a13e2e92781cbbf1e061cfc5ed4f039766217c27298989da7089c03a4ed19b222d02762c1fd069939ce4818e31072e049c5c191d51a8e033c5a08813064a0d345ac87f5174a2ecc30b8e73161601341048bbf10b62f7432b97f70b7a121c28486d70dde59ba739c6171b3d39162d78615213a33126efcbad1752377c5d94e25a43a2ec2702c6af26693796203973499e333c44e84dbf894e174a6c0c81d049a331c09e934e9ab7119c234830b2c9d32d60e586c8996721f449f859d1ef6176c7228007098d32c62c68cb10fba153c40846c98d9201043674c8d8b3e16745c24c65803a085c3778c65002a3234268920a9963134c2c08502991b00fc0928c7f842e09141414c4b873e0ca48f24c39912a16ac7e44c17815e062460a4c078c1a2eca0a9c0e90776185496e815297e30c7417982f707c92d4640e8a1387662d443fa8f9107722c9c5a08b83077a2bb45ac83f121fa284c5ca4b5187722c9c5c183b316820ef457680cf174a2ecc42d8bdd080e195cb674a13964e2d041918aed17061fd45ac83f11a8e23fc6068d8501e634645d949b786ae45fc07482d500e9269e402883291cf3b941b1955a8fc721545ac46bf880e0c4c89d84668d57101c21b8d491fc22774481890f110e0d1489f90e08c8f0e5c21b88a10bbb243c7f044fd96aa475c59141a9835606a41b344d7862606143ea40b397e22dfa020c0b310aa01021e0c38b15d10aa62c28e7a808302cc42b80410de2381214cc0172f6d063e9108efb11cd020e3f4977280cb194c0414041936e0a645e680b310ae21445e98bd90ee2010403283c116aa32c48768bc50d7e276436d899d2eb6553a032c0410fc60a64059885717a626dc04886ab196605c427e82a909a25032020c2990166215c5e985dd178a32d414c8065167a01045e689b70166215c5e9885117b217745e2877101221aac0c789d9133a3bac28584d728962c8c3928bbb2f065dea26bc2990166215c5e988510bba2f140328b3d0d56112cb148725259e2eea0c7c299016621445ec8bcd10ae2f4c3b889b70122063cacc8e1521da2c8c3298b55075651ccb3e960e80cb0a64059885717a617745e28cb5053201045bf8bcd136e02cc42b8bd310a22f645c885dd178a135c1918b2306562d543db8771134e27644ce875905121c945dd822500ca104c3234065808201949e149a7853201045bf8bcd136e02cc42b8bd310a22f645c885dd178a135c1958b550122063c70a865328e64b3c5f044d78f6e16743b888ed1336275c26b45dd853202cc42b8bd3136e269c5098b070e7a1772509cef90dd2305a4ddc1a702fa3ec24d3c6f5136e1bcc05986ab0fd6212ca2182990082215c5e989bb0c8e578c0b880730db61b7471486e9234a2eec27f89a6936f063c14c9621179a02cc355885710a22f4c5ec8771136e1f8c8ad81552cea070c0b6816f18fe2d549ba93911cd22cf24dbc299179a02cc4288bd910ae2f4c3b8804116fe063c3558b910b3a26dc5aa90ed13ae284c3f9978c94270a64059885117b22f3442b8bd30ee201044db8b5521da275c48183f716fe063cb108a1316a22c1c39e82990bb92d46229824d26f24d745748b23142f0c946a34a13853202cc4288bd9179a215c5e98771008243b44eb8b7f17221674bc549b7936e063c14c9621089e02cc42b86ab2e9526de14c80b310a2063cb1086ab089e58a496849a78e762daa323c0b30d56269a322c77b0efa225226bc0b30d5658ba14cc2990c8a063c26b87e30166215c35586472cea3f8c9568cb31ce603d435f85ff0db6013caa7856d18fe0dbc1b9934f30ad1afe05986ab2eb25e6a323c7e30166215c40f86ab19623f8c8ad81c302da39cc68c8c7f0f6a180c36d93752a9e39a4285972713821bbc62544d7853202cc355818f0fc605bc7f18171078213f426b80430552215c35f43c181661aac32342a989b641ec22584fc853302cc42b829917960aa46c042c9802e004c00a89b6855302cc42b86e91da22f2a14cc0b310ae0a645c793110166215c50b42998c8a0aa40598857031e1aac1e0829907320e941c683a316422cec58282c914262f847ac985894273f1cba542c9a6ba1ba41268fc725d20b2214cc0b310ae01045be8b5307ee4fc45188a7b157e207c41a862710323ab44e089bf280e1dec3be8ccf113e35bc44889770532284c2aa8b510dd22f0c49884c31e05284e05986ab1f8e212c37487f287830aa405988570082191440f818f0782284c1bf83a50746301c6468d5b0e5a2f845718b01218e5dea603c3c101661aac3f593dd0e72420c3748afe9427191415487711d5a0fdc39c8b4d0dd21cb45a743c181661aac02083c106fe284c42b881f0fe632349cc936494270e8c1d283990e72284c798884708a64b92509c38d0dd22cd21e0c0b310ae01043b8881f1d5a0fbc1fb8407250a1d1c39c8af3169a0894374952719190aa6059885707820aa490c49f58f0643fa154c3c10166215c1548c38936b1cb45c742a987820aa405988570c8a207c3558a13136a0dfc1c683a316762c14225967d2c5202343768be0936b0f040598857008219141548be90b3a27d44da4b51b14a442c0db86a493eb)) (q (ReplayFast.packedGroup 6 0x436c521804f103a17ec42c885310be1ba49ae824d198e28bc838842b0de21bcc14280f3005e0724888880908b60fac39183ef096e460c7148f191db547de5c3900d96662b7c6d18b4a94ab217c37486f314aa56526e7c6f30dea60bc966808d25c904e63748dcf075e04e48fb8a55305e373c1d786e9027247dc52a8cc90bf6436c08f837904a240328fbcdcf075e04e486d8a43009e33242fd885910a6194c42f86e926ba09346638a2f27024ec421581c90de24d1c07980bf08b60a9c9b1947307d61c8c78c83ef096e3b6e76d8bab2936278c6678d9d174d3b6e5c992e718d6178a09ccdcf075e21644298cc90ca6217c3748e251db604e46639137017e4d1a09cce250fca0ebc664957102720de466f91f704a6507a8fbce250fca0ebc329837919be094c72b864a9db7217c6e783af10b238943f288531992194c3748fab226e47dc76d85e90d7a3b741bc51f790be194c6e783af10b238943f291f6a363294405d93449db70ebc76f8e5720fa337c12897b100363b6a89bccc70c96193c2f4856f1969373e42f86e9226e0ee44298c8910b2373cc0585fb1c4a2ccc3f28b4b2362481c90586f12e15482e4e88c811dc62eca903ce250fca194c34991f79f56192a8d8c85f3115373e42c885f176244dc6448dcf0c2a1ba442f88591c4a1f945a58b330656602437890bb2e15373e89b885310b2217c374865316662ecc56f8b8712ca46c434989ed1b9e3a2a8d8cb3315be2e1c07e8bb3218a2e5c5d88ba70ca646a48d89206a38f03f45d990c5172e368c5a591a9985663dcb16959492cb03f41c5843712ca237448a89e51b460dac87d883b13da2d2c1188b970f6a1a4c61587230de61bd402151378ca646a48e39136a3e35104a12808928ea50f289bc81d0776217c3748afd174e095472380e1226e4792745ce8b1141471e8d486e91036295442f93eaa353214c836c8591d3f217c37491a908c217545108a6b155e2ecc57e8adf16662dd45d38bb1071610dc8e386270fca2d2c19583f71d3e197c836891d125227941ea89531dca340c0d98d5aa0db2ccc5a5832b15be0e2c5d3890f20da03cc62f91e58e862d8274fcb3306560e2c8dc924324a2275c2b2890f221a3a7cb5951c790be2ec43748ba716ea38945cb859f2372275c718813b23772dd45f285b6a37338ec36051b18eee1b028d4c85f0dd246a43f28f1910b238948d88b8717662b7c5998b752f9227b45f2926d13c946c642f91a90fca330c78c8b8717662ccc5cb84371b5e23744f290faa353217cc0491a92f920d745a551a990be46a4093885917663e445358aaf15fa2ccc5d88b4b07ee0e2419591b1123a24a44f283d307aa11a4a978d0305d226ea8d8cb3330722d2a8d4c85f0dd2188412a4f939f260104661519d88560f947c8515b965a2dc45c18e7f16e64314635883a9987330c6468b709f233e44af694e4a2932d34b888b569dff3bfc59f4eef9dde2f7289fcb9917461ddc5ce513b94f22e12884d14f0b7643fe5b684931779433e21b8b30a18f43b45ac4cc3991a330a852d5ed1e2d305635986010bdd201e2e2948a84ab1bcc42f885917623324599881d07762b7c5c380fd10a62ecc21b8c8915fa2abc5358a2106fe2e9c12a87b50fa6429441d8bab13ca278c3bb890f199e21ccb498233184e00b46ce818d0a7211d41978c1484ab217c42c8bb1103a322457e8cc91666214c8bc83bb06fe431c37a89bd01c217342e7854d0962201c12a50c795be2e1c07e8bb3086e2abc5358a2116ea3b5c49489d713ca254c4f68d031cca3c643f28b4b2dfa0fdc32f8d5a900f13b425386f10dea201c021876d0f620384b929206a14b1ed43e9883b175627943bb895f121e1c1c12f836a900f2e9c5d886f10dea1c6c5d5804310221ddc07097af240e08aca3d4255974e2ec4378920b0a0e14145d584a7100e1ddc39192070dea09548be94fca1432c448eb8b429efb0c8c7be4ff5880e29720ddd09924220f9a0ccc1990376077a7e2c9ed086e62f44f24f599f8a1a4c62c80f31fea556c3298e4701865ffc65f8f589feb62fc4eb4fc58bf63f1406185cd0ca6239a789c5fb1fea17342e7854d0962006c23d8f13023a072c2f64ff58bf63fd4349932318b202ec9c180eb08f601c42584ff59fea23fc64098ab17653fd608b85fb103a0dfc0618b191fea101c5d84ff5ab0e0d1a7e3cb27168236545ee4fc59dca27944818bb11eb348f486741178bf62164426885b103a602c644837f0766045c7ac8ff51f8a1a0c33888310de21bcc37a919b0b9e030ca8194e118b2136c34986cd1d5648f45d992f513ca240c7e38ad11ea22b5284ec925190224a44878ee51ec24afa7e2cff5301621342fd881d0766216c08b8f59009e322442c916f1c8e409c7e2909d1f5211ec26d84b100e201cc07591c70d9a023c18f871f05013ea62f885ed03963ea284ed19b210701c403980eb003208ba7fac6e9022f17ec40e83b31912602c42d884d10b241dc84184ab094a3ed408b8e471f633ec49514117a0f203cc41886ef0dd6396c08b8ff5287661c2841d16f1c9a20b46f74f7d87e23df46ba507790b641a642c95cea0c71c945e45051a60e0f9a7fcd43b08b93fd65d994b731825b927f1d5a1164230b459d4fc796962c641cb8f509f8b34043388ff49f6b17ec8318c589f6302440e58cc12645) (q (ReplayFast.packedGroup 6 0x322c667892f137a273c2cf865722a635bcb4e88230b6e0fbc2048e3f0a760f9c4488433086a055444e905d0aba4caa4dec97b137226f4642c9d5244232dca384c6792f626e4428947093e3335c3d3879508363a0a4dec42b12f626e4020825b002e005400989bd138a319c4f8818f2ed927c67eb8017002a004c6428ced13e205d40ca892098cf25ec4dc8017002a004c01086472c420e640208aad0b4a3f9a4dec97b1372010455685a504b6191cb108017002a004c91989c1137a5db40c78021126126f6323962124662704667897b137201042158017002a004c71f8433086a319c642986310ae26f2642c01500263f5cc49817500de10547414c678c8e58844bd89b91c7e0e3491989bf113e27044978ccf00822ab42d28015002e004c4b6892300661bc48fe8c67113a32141f7840908160f9c44881550cb6344e31e8535104532160098015002e191cb10897b1372010455692331382333c4b68923104e3ab432e865b11221e24375972292f7005c00a801324423bec4e6897a934325bc29e88910cc60afc55245198b4a1a5c79585db08ee14624bdc015002e004c642897b278a007a4bdc017002a004c019892312da191cb1089a11102344c9068e5b106a096c4bd818f08b9396e1cc8fe092f7191cb108d13241a321472d91fd0f9e26844df8c811a0620f44e58887181a270448d8ccf002e0054009896d124600cc955915f071a25ec4bf832b07ee4c4c222846907aa229c95889ba92f7191cb1089a11102005c00a801312da248c0198d13241a4aac8af838d1fc23f5c4df8c81107a1a4c95482c928e25a6495690fb1e9625ea958c89f181a309c07e8813065e0cb485585e0a55b26844df8c81107a1a4c00a8017002651144ea52ab9a2648344d08881002e0054009896d124600cc9108efb06f60dfc1d58fe11fad4aa64d089bf19024aa48568e5b23f94aa600b80150026488477d89cd885610dc1be89cca4db07541704d13a442005c00a8efb002649b44e68d1308560df2689c0150026005c954801f134226fc640913505921bc468991fca5532174a38526da8e249b48fe92a910ba0a62954c6470e5a5882936c4371cb726844df8c81002a005c00980431df6236646c8722990b191cb108c85246527ce32396210e721cb4b9186e923f9268632392332c41191e00a8013002e49b400f86472d122684374873123f926863239689002a004c00b926d003e1cf44d046478c8e3f5c9368017002a004c01e83b931ad191e72d89d5255226e4a388017002a004c4b6803d124600cc910885b241a4aac4f9915f06464a2c32380c321be0ef430d814ea5574aa44dc947110b6483400a8013002e49b400f92211df65a241898395255610dc8a093c510754aae4e6837d278a10ac79fc83b1e7e44b2954c85528e13d0686286971e81387e2d286971c3d396e72d860128e1396e00b8013002a396a950c3230c8d46ae19191aaa533185c851528b886e0e041918de4a50b1b5c283526d90be51c2919c017002a004c40c8bef074648c61cc922f831e2732915c60b0cf63eea365c017002a004c365521b8b4e24c290cc3b912c9485e2e7854d1c8d484642f8bb098b7072c62d811e9a2317fc688520b89aa6332903c8812e4d3196303804b076e04440868c650085479e87f8fd51745479608686f5007d471e6978d48a2d345a441c51bb87de454a86bc965075e41b26f6c5fb0776054c07390d6837f0eec6f68f45037e5b4a785d3691a4d32464f2890f1b9a0dac64887189417282c78551b9a2fa51ec3f783eb28761d849bd51a99a3a0fc4192834701861bd4a4551838a9a0d6ca4885c70d1144465a08b9515da36445ac494d912225342198323065a0dac11b93609f572e94680957b29dd1f1e28987c70ead3a7e5558041159506266678c8b0b3e454c41185b70582062429d887b115a3a7c069834112613a7e05789309bb7391c2e784ad0d192f96306904a8273217c09c8a5590a62eca12ac06f0d1904e64b283b9075e207c41a8e9f14aa184409c885f0dd22e9c5998255237231b44e886931bb529564b283b910be1ba45d391e515f9259609c885f0dd22074429885912ca29548888bb317622dd4b7e8b4b13ae27441fb8e31121e320448c91830c4e46a45c381211b26030c5f297c9201a0d647d5835705a64ae489b9096a35338c42188b75155e29ac30291bb1026388468183d305d260328c1cb751e322e5c302859f2375444652a896510b2214c40e885f0fca3c643028bb122222dd252ac96510be2dd452a8859103a214c09c885f17622ecc69495d72223217c3748ba712ca04e43f286f1172e2eac2cf8e3b1a5e46ea76dc7e51749295642c885f17621ba442f813910a6259452a97c91db542de8f3895c9db717545108a6b155e2e9c5d98b7530122f949218d931696253c71887e5190224b454e89d7172e20f431c8823216e14d48794a558baa1ba442c896510a604e442f8a5517622ccc5ba86f51db6275c71888dd02423dec06180f31a4e294276dc85f0dd22e9c09c91b89cfb4bac9104a558baa2ecc56f98091cfa27b24b2c81d10b2214c09c885f0dd2436c52185fb009e29549c08edb16662e9c5d98adf17622e1c21b80fd071625948e689ed0eee27945d587d31dad25965d88b8715be2ecc59986931e324b7c4b291a9238e4084b7e4edb94aa) (ReplayFast.packedGroup 6 0x124406680c722410a8e15183eaa59b1f3c21f883aa5875d7c5aa52bfa69e023cc4452bb899e4ae624e84fea56b2f64aae8bdaa5674a749a552b1837a1b9a956c0e90cfa1732955caed0f722b92954c82317b935de8a786571aed48ce32b8b84a46317d42f784d50c490e4e1c98818a45f1ee45e948fb8b4a23ea910cb9901171ce45cf40898112022a046c89f190243ec53c85e0811702340458012a427195c87450a593a642920b1c1630c9d48365c191fd8cae359a8dcc9ef0501460e5bf86571741457e3ef87dd002544e67a385f499a7334c1bb512b8d2e2e8a87ccb4f166e368c57150e397b237d45ed50df97321cf457d50a3827a013a7ebc81d264a3c3a7cac6c30d8a135477dd14b00253ad664b8ee29c7f0eb47a24e278c163eea1b4c0f306d137a60738dc78c1e40fa68dc59f2471321687d8c6b218923ee34b88fb21f5319e2a68c6583421a3260ec4cd18c927fe1d596a71c9a24824f9c8711f2a11cc2dd49d588a2114c77c8012939f24b44e841c180963d540898dc70382484a4e6c6971d69271601b8039235a294a4dcc83905de20f24dbcb4114662cba4bfca43095645e428486dd20091e5e58183b316711c2e3ff846e8d13114c00943d7971262045a6418f81261172076c85b10b20f5cb75876301da006442d8797031e1bac385418f8ec61e5c4db885b031e21341eb87131e32105c60e804d01da21640b280bd19ae0d5c49083af10361a242a4854d0a121bacad1897f116926de0c78417183a01343cb876301da006442d86eb0e16059405f80bd19ae0d5c8b0892110361c3434485490a124eea385c41707d6580c03789b887af216c7fe83d701da1d8c00c885b031e105c38589b7301e03741f589b91f5a580a4dcc07305961a2449049b78ec603b400c885b082e27e4039806f0d1257a2385c70b01da1d8c426885b082e03846f485fb022e1164ab891bd08ba0fac04980bf1c4d0f5e42d83d7170d25ee1d783568f2f03b420b80e11bd20d5c113881b1c9a17321ebc85b1ffa216c426876301da21640c784170e1610ac1eb8bb28ec703b400d8019109a1fd44bd8c2b233e599c3b18f6c8e1703b400c841719da02f4ae189f887af3c641eb80e106ae0ee497943d799862e5c56f8bad174e2ea487d89e511ba177c6d780f31666349c94040ed90b2063c20b83d712421e5c38589b706ae03b4c078e670ec20faa4dbc70b0f2e0f5c4908417077208acab1807100de46e24bfc9e511ba5cea115c2d503ea08aa385c70b07ae24843d38795082e1e5c0c7980f12471bbcb01470b87ae248438591608f2f0f5c49084170f2e335c3d280e9136e458440d870f0ba51e5e49183d7124225fc3cb892110b226e43d689bd8a9e17224dccc0b01d217323cbc85913c2063c20b881b0c220d544db804f03e646f43cb82a705f60a124bfc92307ae248442c884d10b6105c8c683eb038a25fc1ab89b721c615142a7864922de53bc76f861108ba2a2489586f327c125fe1f5881b12db17242e6854f0fdd248e1eb892110b2213420b807300de0b2c3d398f7136e46341f58021075e05bc22e92cd0f650f5e426885b031e105c416897b13fe0f5c72698f7058e0a6c8c189230e221bcc89243d787ae07cc163892312fe1bb44b6497f924603b437689f892f719c43fa496d80de067c4fc418f882e0eec1ab80d906aa42c43f280e3004207cc49182c7109a063c4b6808f0dee0a9a4b6c175287611741f34923811a022c04486468043105c01046cb90b621345d9418f8776105c1aa835701b2063c10f86ed2255063e42d8859175a2e9cbf7873d2afe2bf2019cd1b13c90086986918c803f17ec26a8c6d002f3c3cc7140158e762cd2009c015002e004c01089f3003d00860108033137100863239621246626fc64080131df6005400b9221004247f40c787b525c50b2632f877b10450a664fa8892831f273441d404381f20daa01ec60b21450086323962100421cd4b44403390ae51c2010c033008625ec4dc8017002a004c01086472c4220644e08041155a00f4055c5a5126100f600a8017002627144e7897b190a26e2019c0332e461ba48fe86472c4248cc4e58887137e3034055915f00665c8c7eb82250086005400b8013138a273c4de897b137225b401e892324423bec1418281076e0c2486f846d03a651c465b89d501fa4ac411e836a8157096c0c7404384b6191cb108017002a004c1c69230806726f44bd89b900822ab412d86472c42005c00a801318ce4834919803300860e34917404392f626e40208aad2442005400b8013138a273c633920d0c8e588491989c1199e0b24a388cb713aa16944918ead081226f46dc896d1046196c44a88d121da25fc71f80331306096c021803d12620cb410689f30e7e1c1c14c9873090e02aa164c6472c42319c90687770d960b22019c9cb110e270468e896d124600cc1cc8021056e359c2038db90cb60d1444a8f5f84063d7a7a5c2d1063d27164bd89b900822ab400b80150026271432b913928e13a0e2cf8930938b005400b80131d06319c4e24e8392f626e40208aad0b3e191cb108017002a004c4b68923006648cc4e08c8b199e24bc8a785b71ade5a7466e8823104e38fc160853b1122225445f911308ea43e449849bd92f626e40208aad0c8e588400b8015002625b449180330856319c90692331382)))) (q (q (ReplayFast.packedGroup 6 0x5a1428f808903f20a0c97943d78ce253647f590871cb242e4b8f41df833a0b4c1a98420826f03ac42d867110b20104abd93b91a02055430a881b0c22013c09b84ad0dd20f5c00681931632108416982cf050e077a1ebc6710e1220ca0efd273169652dc7b4413781d655ec68086110ce24ee442c90271fe619246d9867101d655ec6808611204e192442d8e471fe61b242bb804127f21a4c9dc8615005e206c0aa84870b5e2164384919b06ee20cc1f78e5906b207f45d580411f2204dc5ac8cc51da22bb45a08f07071603f476b891c826f4bd44f1891b03be04dc5a98e6b1675077e1eb8b4d1e0e2cd209bc9e512be1dbc38340ebafd6216c3b1867110b2010409b85fb0c2a077c881901d1fd63b7c85c86cf250630ac07590a9210e01bc1f491f18dde0a9a615c671003230aa843c0eb21525dd20efc1370c22216c33893b902d205c4a2081df1d031bd4379808883bf421c5d3413790b619c43b188590b9234049dc816902de3fac0ef944123e204dca018e81210e4f8aa01ccf30e4a500a09bcd010ec619c42e493b9026e3faa8f8c6710b924ee442d817100821bd437991f0a88701045d95441895a335c9844c2b808205c461590b91dbe1b3c9419892a87b217c59954358f7e52aaa15c3230d570e5435554278e922bf24fbd21d13ed273e4e7863aa037406c5ea5425924e401aa11d4232f462b42a11c39707422bbaa0fc74317795046c1f90d516195036a008ba8a237101c88d540195fa1fa63988bac8fcf1f9c3f48012a6cb2c84bf98b1a997f602c65f93651ceb007400d8dd50c0a13341d985ed0be2072c73a536590b2216c3749756a697030cbbd4cbf90b21ba442d85d5175a2ea465f8d9f0e5e34b265fc85b022e1ba49b2823130164d4c9a5875f96662c64191983f318632fc3af5365822e1ba413d980b10b64d949499353247a630c58c8b75172e2ccc47f859f26194a4ec058859076637540278285269e0bdc7f6929301114d4ec0598dd07724d4a9b2c6ef01124d949a5c11710b6213437480ed04f62c645ba8b9717662ccc9a5859f26bd4d9608c8caca697216c5d986e9175221645d686ef0d261cbc5b0934b26ca59bc4f280f3317d4fee3ac8b7aa60b144c982514da7f645329f5cb9b0b3e2de29f2cafb0b3e2bda7d4c5ed0be23ea40e592a30b9d3b465ac8ed115d94f862188b48a7bb43ec58a40c1818202227fbcff7305d04565ac8325164d00fe08a803ea79b0ee41ab53c997161a5c5cd505fa0be2e629e2c85b1695461e5a694c728fa0fdc8c353c3999e24bc413863b07de05541f453a196061ddc57f539b960a2bcc4fd8b02a72b1cc43888225160d0e3e07e838f1b5e370479c539381fa3d027e9c0e31fa5005e00b85eca6c71bbc11446b781c60eb41ab40dd81ba022235ac6b50d6d3eae30b88550c022d6c5c18e1f16e13b4eb7b883a91df3b4c1aa46b78d6e004a27bc5730396004a05dc6f1049a1bcc9ca8b2702160dfc1d9939b06fa03cc9a38119022a02fc5ca93630e4612dc05d8b59064a0fc49c982a51f2616945d28fab1c521b542b986ce81770934379939b06fa1bc49ca810b06fe0ecc1d89347022a4d8c39184b717b604645ca80bf01761bd4079989321320c64948822f050213dc27885cf1f26442a152c2a511dd4e4e9c98bdaa3530dfc8d4539b8de64e5408583b317b60dfc59386f1049a1bd49cd92eb2742457c0098319088e2d645d98591102221743b690eb17b94e86a458449038a07340618b5924760c941f88ba5068e23fcb6485a50b3e2e546368b82a7372efc9ca86f302160ecc5ed93418e7e2dba085c24d1cda331c0e49363268e1bd4391811902164e6c9a0804f29a608bc141539b849a1c8c9758013063228bc13f84f52e1a20429cac6f10756349c4b28bdb268e042c05d8aed06ae0fbc1d28bb310ba4e4e5ee8eef1d594dde1d89376a70b217c5d953838e1a17423ecc74916dd1f5e3eb87d900254dee8b3834900220d341948405217d4de61d9881d129b185c43342999252275c8198d6f053102561c5877f13ca278c4af890f11ba333c6138095154235bc4fa802d065a0cbc44990bf17f22534383537195ce2cec5c7936981fa32120c7c091031d4d9e58b8b27161a2c5458986970cae473253cca7921222cc29b2c6050bdd1236438848d11254d8640d85eea6bf597c4f64aa5880e2a9277dc54d0b9d3b362238ecc9bbf18541dd80e7029d179e35c86bd0bce622477d4d8186520ccc58c80ed16951a1e5b48b630e4a2d92019c7e50d0e03b458c8d810fca194c5ba8b970b3e602c56f80cf0066377a9a9cdd5009d377e3f2868710b221346c08ddf26972ecc5d685d51a5a367c599843710763e5c3df8fac9bbf1f943438859175a377c5d386e92ea9377e39d8bac9b031f94343884d10b203b43298d8117662c645ba8f19172e2e1c56f8d59129e32046ef8a330de23e5a6c0c7e50d0e03b46c08b18a68b0fac1f281c508b94cd66358d829b031f946618687109a216499a88df2afe36049a287e50d0e21645d64d81877a36029a2cf19175261945c353378f7e28ca99ac7e50d0e21345cb8b33170e2ecc191843723294cb6227844d00251b163628012a61b0c8c63752fb8ce609ea974c0df01114b8e19193e4a5bb22246158088a5a336d40dd52cfac722742890c98b1c1d12462cf914f0b6e) (ReplayFast.packedGroup 6 0x5b621b9842826f03ac05f804102da183409b822e84e7388c740422f81d647140b68611009e183405f804104e6206c11745e7a2be1c8a117c22f10cd0b461d98c1a84e705b407591c5046209343068b19017e18345d894111666183405f804104e624344878ccf080e0b44412843731c25802139c323235a4384722422f850a0a0c37a831b045d066e21b8b2682db03ac8e280bf00823224139816d0336219a0b6c7df0fba05b2168cb271dde3002139c0eb103a02fc02085e705a205b4269872304e6141c2c2858710cd05b664491c5002629f40b642d18bce03ac40e83b306fe32248e280bf0082024c125914b274a3a0453e8bb110ce3b7c18c8e1108ae0b4418384f1237129f65f297bb0cce3fac9db45e781d629f42f38093272d29f640e83b3191247140208f130d4e199c80145e781d620741d9837f017e32248e2804103362ec43798e8102da11741689027096219bc8cf958c85a317242e7865301863fac0dd955b247a275c48795c917562c643bb8ff482db3a0437a80bf0082207443383b3176232240b685e70d2607347fb98932af6172432988e72709066e5f297bb0cce5bca075c0eb077a402c07583bd04f601043fa819b198a29f4168845b1cd93316049824b0e461bccc0584dc94fb3314075827b00821fd405f801330621f6490c923d14fa1a4c35c8bb31dca27944f188ed199e5c2ca4c4a7d80821fd413d80eb30621f6490c80bf301629f40aa8db30c95331607583bd2192010413d80eb1a6e1fd405f8bb3198a1a4c77289e3199e5c2c5998b5729323c9a6d9c653247a2ec4c048f88998b179c740419b81d609ec02087f5017e1ed40cd885f22be0b446624d378c1204448b24cc597664fccb7242d1877a043c663419b81d60ef486487d881d703ac13d82d11a6e066c80493a50d7a457a0cdc0410fea09ec0cd82d118563e4407580bf009e36cc1848cc506fe217c5d8970b13ba221cc7f4db3809e34dc0cd827b05a230ac075828510be0dfc02087f51f2248f405f8bb317625c2c5998ccf103632e269bc0410fea09ec0cd82d118563e4491e80eb017e34da662c0410fea09ec0cd82d118563e4491e80eb017e33141418d378462217c5d8970b13ae243c59990cd16313316075831b04f6066c37a822e98570ecc6ea86f5009e306e8388d3f059a08ba168c0bf033603ac02087f510be2ec4b8589d716ea5f6c5c340eb833601043fa80bf05a2306c9bc8c2b01d6185c5a84c2ba80e331469b8c2b1b9d34de5ab94991726607c59f4c2ba47a30ac06783971fe933165738d3715d5306e05f9407033601043fa8c1b185636cc6e78cc51a6e2b9a662ccc5019e56f45a94dcf97062d14a5a92569b672efcad69257169934de57692ab24ae2b52662c0cf0e760e5c8504c2b9f3e2c9c92b8b0e98372ef4b208bd485a30b4413d87d90c021a9c68c98351bc11f6605f87638082219a2f3c01b012253221ebcc01080e43546fd40eb81d65de45d8419b8772322402087f5017e066c36a9150833702fc020827b026f486443340eb9766501c5d8882513a232047cb953c81bf185c02740bf817e306c61580df083a1d8c11093de81bf02fc33580df04f601043fa80eb288604dc91e83b3049a1bcc7408e6d198e4a4c9fc8cb51bc104de05f866b0082037c3fa8b4b017e19ac09b804110b2037c3fa8bad0862637c69a40eb817e19ac07541378bce02fc60d80df04f604dc20e98451d0104de05f866b026e194c06f827b00821fd40cd98db0dd22dd45d38b6109266024b5a97f0833702fc335813710b2037c13d80410fea4fd4c0586e9313201045d6923d16ea066c1eb45e7817e19ac02080df0fea0ef41dd93f4817f216c06f827b0dd202fc42c81372fdd066e2ce819a87af3e445d68f251a690d763ec8b0a826f037c02087f52f92496205fc85901be09ec02087f507ae216c6158137017e3e443b183b90bce5fb46ea86cf06ba055405e8cc507de4f321aec04101be1fd442d885904f60f5c6158137017e3e443b185e72fda0ee46ea86cf1a6a279446e864b0d265134c04835c998b34d44f1891b169639ac59945e790b2037c13d81370ec632241dc80410fea0f5c42d8c2b017e013c31085e70c96055405e93cd07de2eb47c88bb3198a34d689a8baa998b278c48d8d371cd600523b1c85b185621649794015802a2caa05fc01900821fd41d7875f236202fc89b8c888ebf010466f8c61250634d209bcc2b10b60f5c42c80df04f601043fa875f0c9e3fcc32480bf0ec604dc6628edd195a576a662c6211b3e576a09bc04118be04dc3648e5723123f5a3b1c69310b2037c13d80410fea1d8c62f97ee8ec748f43b18b8725ea3de44f2475f90b6010406f87f518560f5c00d885904f63314bc0852b0ada576c391824d01be09ec02087f50e4608c43af4cc58a8a5692615c0df24d51d8e7c991108d9f2f5c210cb53171e2b9c59d93f1303d0f5e06f82d19d0209ea09bc0411dbe1922075c85901be01043fa95da81bf2164020867101d6216c09b94ef22de440c30a94d90a160f5c419876d05a2335c3d380e901be595c3498edf2b9a373c5d994b72b5e59844f142d190b204dca7786110c2a013c075867107ae20cc88194d90a8a1eb416a881b05a20a1c65e43d7826e53bc30a8611009e19c4075910329b2206c42d8859105e077c38883d72cce)) (q (ReplayFast.packedGroup 6 0x2d1c08b8b572aae51cc1de8ad5169e5f7c9efcb2916b23e443df90a09da751cca3b83b9247a2c3c1de8ad5169e2ca49ef8b53169621545ac8f910f7e3b4a9efcad5141a2a6c52b885916ae4a849ef5477a7c6290cab754739b3e18345a548779cee279446e8dcd0bc621dc6875471aef6519637794638dda0222a2ecfb50b9d3d662fd885930163224a08885f1eb151369e28b56a89760c45a55447872a0c8c21b959ca88b09341be54418aca0b8c44e5403a3be3ddc1248f46a4a71814644804d1bae135400b86d724a54fce42d8b56a7c7217c5a553df90a62d629dec6b3022234429dbc661275b03346a5539d818603029cbc8191382333c32f967b0dc94e566b782c9112243cc88a883a9aab10ec6aa53758f8659fa0c4cc8b0312453a0e0c3b10c0e07021a4c32901920d229b8c8db04814d1e37986f52a054c0e30785cd1f66036a96bc5950ad21abc2f652c59dd618a44114f778c063d52719c59f1c65356e1d08d5a9edf3ddc7b7509d86be4272077cbf301dd17761c085dc87af0cdc1eb4c478ea2311a949c8353145342e1918d0aa4b320d4b264f3b8baa3cea60bc025182d46e639693948d7f0e5435f4f7d87023df2836d21920d946b60e39674a33f5ad4c614aa5872e2a925a8c04116a1435e0b598b08a7f486486b4175808214fa070c04125ad0226070808882cb0594044416b82d6022208cc1190111035e06b808881b7036c04440d981b202220b8c171011102f605e8088815302a4044401b803605d200cc01902e9047600c811c823f006408f518990aa2bf2788cafb0cae2bda4c5c98b22a526ce71f811323be114c2288f11273a4d5c37782571366022286ad16521aa2f0a8b2c72d26a945463968b52a26f1cb45735111843209fa4cac38b019e2652881c1d10dcd440639690d58e6a2c12866cbdd2f963f0441d4c87990e2f62861c6b1176142a6049808f0d92020a850cc571075421e6c18b8ea09320e47789462a03b014457350038186453a7fbc61b17653f5e6618ba3167e529c575910117253f06c578bdc9f33066c5864f8d8e622bc27c4ca3114f62afc5ea8bd700a22c845738b3b258a589c5be4f7993ae38c4ab54f3baa3a54442ef8d4f01fa2b5a783c731169d36465a58b3315be36445c34edf8d2e4c0a762cb0915ee383c57d4e059c0a2f5a711c60d10cd38369de8b789c0b4dc45cf4df78e622bea534ca69236602226f6c38d1675059e0b380889a03555c756445f8b3a117c40c4c9b8b3a2a724d0c65f080e272c44389c11a3a2204b48889d1f1e231c4d081d694eb171ca9292de8dcb167464d436990661c441f78ec4837f17fc70241bd8d2656ba010c19f1c9a19c407082c70041054e1bc81f923090146028861b17590146bf486e502a609ec5cf8e1116d22f0c0de895d00a22e3c6c187f480a31184590805930160ed459d832300a106f664586e502a609ec5cf8b7d17aa195c2cf8127157e28c40de40518dca2f0c708815316fa09ec5cf8bd516762c140df8b2107760e2411c80510b3e0da4824914e86d31b940a9827b173e2df432b8127157e28c4061818906d2053a0dfc6570b3e0c8c85d8d4881df044c1da80512f7e06fc07741bd831216e20a9c615273e2cec0a98b21037a2e7c6ef804110ce18540de8b9f1a0202fc06d8a749bbf01045eb8abf14f628c482580c32516216c5ea41bd82a62c849cf8b3b0c2a2afc53d8a31175a21545eb81bd171e169442d969f17a906f659d843716420e041918abf14f628c465c8ccf1c45054e708939f024a1854644412581ce0eec0288153024a37b470684ad2162604c1ac41259bbe0eec30a8df7037a3cec9d381249d03039ca464e11aafe5f7458286e517863a0459d82390712384455f8a7b14622f5cad085dd2f922c822eec5dd21a13b461c483231dbd3a06c248bac8feb5f745eb46e5975a1b94718885b17aa3a04bda8b7d13ae2c84600840722a62e7c3fa86f115013a06c838e8116411b963728b21077643245d646e5866e5f745eb8ed1171e1b945dc8e8116fa1fd45cf8bad10b661245ea95a122791fd6bee8bd70fea54e41de881d0c36219c37580be8dcb1b945be8e819c224714bee8bd7066e3b445c7881f10ce3a045cf869730922ceca3c89ec9d0318548258cb381b63a02372c3372fba2f5c7688b8f0e26049c55f8a7b146216bc783848709262da430e97e917aa219c6598b9f0fea54e41de93791cf6012c59d86e5275a4a2a659c4070b3a1a5c89e9153086e10ec21c89d713a2237454e8cb29e0f3b445c7859d0b6e38442d783372fba2f5c40f865710ce2e7c30d87f5238654e276fc2091c893b46bee8ed09dbb3e34086c10d268d37b61dd8609232637b436f8df69da3118402c8bf316762c841c092c506462f5c3048abf14f628c41de8b050de21ba437a8e811772043410485ef0be2391426d8bd510b602fcac793730d993ae60e698929c8b3f842038eb89c4737ec708d7e917a937ee6a4928b0ca63f026f0d80b19792fce1da86091eaa2fcc26d8de1039a33da6f0ca6926ea17ac7344dcf83fa41c26d9d2df0b9217349dc84a70fdd34de07390c2998b29f45d44c1b90be08ba53ecf9917651f7e11781370f8a217c5d447d98bf63222117c0bf01d6501c09b822f06fe0ee41d9925f29d60c8c3ec8be501863fd4809422f808202fc4338ceb01d5) (q (ReplayFast.packedGroup 6 0x217ca6694f51022215c18488191dde272c44394f92812182ca7e842b1cd20ddc1be83c704a60224bd7831ca9fb4af4236913f03a2199c37354f99032272c443859d2216117c9db80fb0d3e4e5ca3b843908da119c09488211a9553d6a58881f23524f1454087b50fb61c84777837d29e310ac65554b1a956513440f91a9278a2a04a7884b7099e53d4a5894cca9eb03cc88595b1103e16742d29409227e182c37a9503209553c637a94f10de600faa78ca810dea46a43b6915f0e461bcc1299659002601342c3850310220c7403991a5007a56c2a55c6f5295613542f885ff2b6146a640f876d150253c4a7783ab27be101c1d994cd06fe093437a86f3007e20641be89c10892333c8d49148a9e353bc1d9824d25d6004c8af831910224e942c888650d924c5aa77c24d25d639b466381c90026457c17b8a2f229613d440854ed903e53b440c93c529de043c693839927bd53be1d29236a9db26fc640883b107210ac349905f174e531c0b79099292e192aa74d51f2d55539635e86b90025537e5da8777178153664298ff0a9af0ebc4b254d5903e3bfc5598a2514de5e442ee54cb8cae06223a9c7530c715326a6694bb950252c642f95b0a95f3fc404a54ab8de60462a53c4d91c3952961968930a91f0ec4a47410d821a17c28f2c4d923c9523e0898cc6a8ef51cc5db8789183151ce3be87772c7535ee3508d7aa89b2e343bb8b88a8132dec3bb8b76a7e72d9c3bb8b62a78b501c9e28b0907464844a6653c5a7424f141d194cd280e4f8e42f8ba6a78b4e849e2837f280e1ddc1d18395299a4f7c4b2900b28114f169e293a1074248da9efd8e716354f1658483a115d548de572877715c148b691681c3003148b6a9a81c300353d862fb84db0bd938e62a684b09b9f02546b38b5498570e1c1918444983f10dc72d482b8d3a38e23f1c40722a502565a587e3278a2d5c6e78f6127c648b441189d712060254594882b23e62b545a286171b3e332458792371549265606789f69057025459493e316a62d0c41594771695239e7858c2a90572d2c3f18b4516864fa49f18b531b9e307c42d8b571c0e4f7a04ac82b183e4f145ab80950dd22b549f18b530fc62d146e78c1f169a48b44ca8b0f24a61cec5a14095969621543f18b4510562b545a3948f06be4fa49f193c516ae0e2c5a98c1f141a2a6c52b8b591f220252415c82b161e0eec473881c90575134191833727c62d4c3f18b451b9e2a6c52b8f61169a48b4aab8381180620ac69989d7199e5bec9f993e906854fce1c0832306be18245a5885516b23e4465c4f618dd2307a473c61b16951f8e60f86e90fc62b54a398b0f1b9e283454d8a5727e64f145ab8b4b0c1a21546cf8b5916524a844738e2f1ec22d1aa40c69318d94fce5798b4d0e7a52023f1c61518822d2c59491c515e651cc58793f31b9e283454d8a5728561f8aa42d7c9024951ce5a5885f0c1a52141dc947312fe6342a39caf328e62d4aa4dc43503a611b2a42cb4b183e290c4b2860d19126342630c3af04a20dd4630910f8392047a6e7cc1f1b9e2d145a5860d221e367c579885f16a61cf49ef510f9696373c5a28653141a2a6c52b8b2910b621545ab8b591f22443c587928b0702030c7f08be5216a243c5a48b47185a43eca479141238a2bcaa3cc85f24a5443e6e78b45169618346448af310be2d4c887897f28e71cf45a651f58df20222887cb4b1b9e2d143068c89221d43d630a91a69b9f16bc60f8a0d1536295c5a58dcf10be2d4c8fa97c90c2e216c664885515aa32245ab8b29150a3e445ac865716923c1c5a393e9291e025687a809527bd43d65948c1f141a2a6c52b8d5526ea5b9487a8bf90f6a3b5c14c51f5983e2d2c42f91f510b61ba45ab86571692512e378822ea3eb2d2c887c85f31a13b4e2dd91f50261373e5878b4b183e283454d8a571b9e2d1c300885510b61bcc5ac8b570cae2d2468c80f31da62ca47c88381317a3f82769cc1f1c3b1bd408c4dcfa21e186c76993f315aa2c3c1cb804f168616742d78c1f141a2a6c52b86570cc2197c5a4804116b260a46e789d713ca3f846008d55289643cc44c88910d3e2a7470e89a31072253c88a8ce109261e2aa25c02d27bf1ba45a64dcf961e307c48193df1b9e2a92887ced3168616745878a0d1536295c42d8b570cae197c5a4804116b2443cc24969f1651443e60f885b16ae167458785af141a2a6c52b8ad530520e5c40e83b310be4f7c5a989d71fc2387488790f29da7307c30b885b16ae195c5a4804116b23c1c5a3865f161e283454d8a571da6612456a83971b3e217c5a993df13ae27947f0910f21e633d634f8cf4a7bf2c3c4818aa50dd248da783c4d529d93b4e32b8b4900822d645878a0d1536295c5948f91247a0e049458fe10b6623b260fced3168a09ec5a4947916965204a398b4f0c2e307c3988c8915e5307ea39885516b22d3ca408f0715aa3b4c13d8b49168a2c3c60f8b471baa4f7c1d9984a983f356460f93369e0f512c5798f0729034f8c5a954798cae5132077c60901dd51de3008d9f2f2951ce5a58b4f1686217cab653df90be2d4c56a8b4f161e216c42a93df2aae2d5a9b1c1191f69165e255982b0b2e1c4403993629da74f8c5a98ed31e0e2bcaa23c7bf288d3b4ea398ed3168e045c5ab947716a6214c7ac8b58a8ef51dc1dc8b0f1da6) (ReplayFast.packedGroup 6 0x2a0440f87dd10ae3bba4a0c3b71a6d1f7650792ef2b621f741d28eff246d1f767309361137e320454889c7132227044cc8a0f12821f743938bb715664f9c3be90ad1cee388421d8c39112251dc83a88e10aba59cc6874c39a3524fcc5408e610e4e2edc9b089bf190227046678e772b621644349881f081635bc41394090ca6197430586e7227e329461c9676a27339bc89c4effa3524fcc540881f06fe0e341cc8eff18fe4f7a9b0cd8d246e46a49f98a0f1502207c40c8bef25de0dfc1cc8eff27be56c463fc04b18fe164430c8ec70a1211ec06c9659029d4ae626692b8a40b1abc9c452018d66480261cd1a927e62a042c88bb70b5e012c284849d094e4d84a0a8c3907624e8407280db00ea091418d9204987350549ef8bb70efa283c9f38ab314de39844a087dd103e3bfcbc894d52d3e4684495823b18714e8654091a927e63b1c0258591106a39845078ebd03a2076c4d880752f22534cb1285750ff14d8607383b727024cfa94cc54d233549fe21d95f4a3531394507881f297653a4a6650b1875a42c28d1d1a3104d3c4e2fd83b5075e3e9a3ecc7d930163c4a8a4c0db029d1b1636186c49d4319747504e61a9be283e40f8a0f299134860b880c0941f207c50791491ddd283e40f8d211dfe0e34bc88a0f1b722fba495c40b107646844f581871255283e690881f1dfe283c7305139862a11b2730cd212f221f746818e6100ee01e4a3b4e619a425e4440f8eff071a2fbc73089cb110e021a730c7dd1282224c464881f1a423bfc4f686932f2220ecad8838d17de26fc4e58c0d110e398403e87cb05da0b8c5db8ac908da03cc0eb80fd289a344439f93f29cc3207c6908eff17de26fc60689ed0d265e4468195b1071a1c4c4a087dd28ee35540db8445289a2b241968e6117fe4fca730c89111aa1d2c1204d21903e348438f93a1297646a23eec7870ef62eda38fd1492272513438f8d2109ca2a043b691870de6398426e87dd29ae0ecc08551499502215cad85139a2724a648a48f0d294e0df28a4c11b2292207ca66913902360df412693a10e96348289cd29909b649fc0098d21227209349d095b10236207c60a91a8a2734a6440f84db24fe004c0e281cd02361364540837906fe1bd471485ef291644fc06195b110be17dc89c94cca4ff4a64540876d103e023c1298451278a529c93f837926c2219293fc4db294e49fc37085eea78b4a6440f84511dde094c2158a810d2617ac1bc837f2b62217c67d94cca7331abc3598012a5332a0438f91872742348440f95b110be46a63a594cc91b31bd4379811911b1461e12687228e3f461c540915f0e3e5134ad886b3023617d28c3c81f15021f6c7779187299a457c38f944d02361ed4390837906fa0dfca7851879502457c38f944d0236452660a95b08e3f56c4540885f103e2a043ed8eef0baa457c3da8d21299a1cfca764453903e2a0442f94cd0eda1bd4379871f1022457c38d871d007e0de41be837f192e114a38fc6f3103e2a0442f94cd1a421394404871f09ba1c8c126874b27411c7e37986f515021db440f811911b21c7c1bc837d06fe49fc35981c5291617bc71480c30bee44fc89cd4090b3e195c6a548d98e46094c89c47dd903e53348c38eef103226fc6408d55103e53348c388191396221c4df889f19020c2404986f50de61f749d0914911b11f7637986f515021f7440f824d0e4615cc8d480f32a6a4314714913ea3530934693837d27be10ac8965187903e4f141d283990dea48dc9ef86f32cb2349a690ca810eda207c9f991a9278a52aca268d2101261f742c386f50de62044a5d94cd2b62215c64b881f1dde4f149d08d552292236440c5149863a0b3c162971d07d610ac0b890fb227d34863798a8127e634848a4915f318e004a8a4d1a9230e013491b881f27324f7ca0c9299299a45246a95299a5322a02a0cc6f50892435a94cd2992b61320e40c8c8314654e6654086f5103e46a49e294d7299a506440c89bf1902114c86b9149834a52aca26881f23524f149d08a8111b23bbc3ed93992b6123664e08ccf297214f441089cb110e26fc640881f22923bc4218869f1b72119c185947688a710ac229836d11b23bbaa0cc81f1502535ca6694b1295651348d493c506ee10ac0e68453038a3bbc95e923b227d461e37a91a9230e03641d68a50a30f2a04a5891870dea207c8d493c529f20ddc1be83b504a6533400995b10b2218640ec85070286326440f94190ca61b9c0e380c0a9f353f4ad854f5a2be348c3915187a30e60141bb51878dea461c1be825321ae004a8c3c36d0892179a690d3f3296252aca26881f23524f149d08a810eda53d4ad8859110be5334a7c83ad27be53f4734837d0152094c39080131022215c184831d1dde0b141678d2102d60fa2690c741080e2edc5378a2515662d34a6391870ef63f84192912d1206348449383fb24363edaa7ec81f1502217ca6686190b2246a43b6927f089253f293fd15f24fe004aa7ec42b27be101c40f93a103b2073422986e71dde194caad91a113a21d0448c8bb7169a1d54b2954f9a9621c7c1bc54f5a7e656c4540881f29ea53e442f94cca9f31a4c54084b7296252aca26881f23524f1442b88191dde26fc640889f107a176c21585a506fa44fc12986ad002553d65408591235248dc25b94b12956513440f93c50eda))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x16bc41a92ab26262f3c3e087c3052a0ebc1dc8b392b522c0c18987ff124e24946678c812b721a4c4c7941b158a4a0aa0dc40b0dd2506a941cabb145a4a0c7e4498f8f06196c4128b9d131e394a3ffd033211e526c60c865b173a1ff65f282c38de61bd404442958ca61ee45d5860d103a0dfc41a92ab26262f3c55d8a2d14ee1f043e18f9f080e1ff44eb89dd1206221c837870b0ffe51dc32d94c90cba3064560808117f240cc474843708621e5c7a1820500120a5416154c98876074c9b647ffaf765bcc5f2470b8ffe1e0c3c2870b211e074c60c47fd8f724c4c5e787fd180152ee25b8e9aa96304642f854ab81e610ac6425477973e1ee45ce5313906a4c4a9c1c5a5070a0c8c8cb4dc19b82309a989c85b1f2d4a0e4158c18987f4c4c61f94b7250530fe61f9712a62752dc3fa5283979230fe42a8c3e9b931bdc6e4525baf962f1a91bc4ed0ba5372637c92dd02e23b3432790b900264a0c6e44c0596662ecc7cb8c04a313030c8c452258c0240d2903d4d710cd46261f7897a91cf1ba447350879236333c1fb8cdd0c5e0f62830c0dd01813cfe3938f1f8de22f22617cc2f2876192c327856f002530be0b78c2e86171ee48c541ff872a0c2c21c87cb1e7d02160ff8205072a0f2455f8a3114f63c7c32d865d1f6e224428a88e10522406c4f189eb1332221c3ae91150876021280dc82b113a44548304f1f957e28c453d8205072a0f246a489d113ba3204496888710563c7c132908e9e3f4c1431e863902be1a6c78f4ddf866e21545eb885b17aa406c5cf8ddf045e54e280dc62717962ee480e860d072e1f746ce89d712be421c24385cf0186475c80d8094a10f421c383501ba03a0e5c203833710aa2f5c3068b9f103e2afc5188a7b00a2030c7f581bb08563f8448188dd069a481c32991a1203652dc3749188a40f40741cb80c3080e21545eb8a31157e29ec40f833700a23fac0dd842b1fc2240c1a6860d23121ba480294cea3132ee4843c2091b3e2c1280dc85517ae1bac3788bb917860824582931f16d20fa48434ddf880e1f9480d89030ec618348c48ddf160a367c59d4763903e1d8a8c4c7e5203a0e5c19b80512f76199c5f280c31fd60d349dc82090dd62ee280dc7e500822f5c80e8397066e2afc5188a7b00a2207c7f0842b206a2f94688cfeb037532be1ac822719c60d5a34ac6950d32386a2cbc4ab0c22142428285690b2d263e3f28be50cce5eec65286f5244a02f248ace4d083a2452286c50d122b3934113946506b514364908cd70f4a03a49c1947a846f2bbc80d8b23046e1cd458e4237a0362c8c5688b0d318a2bbc5498a05149e263c48a9207164a5c9c4e089bf1396322c667892f1902221c91b8b1523122c9c7cc8233262627b44158d031b72254c3498b19195e03cc1b3836b10260cbc11b889717f22314449887102be196c286863c995f2a4c5028a4f1a222c442488caf162546265868aef318a2b4480d8b23131e24549038b252e4e48dc58a89c1199e46245878b192aae36ac8a980f3196e2c4a8c4cad120362c8c4c79207164a2c345779727246e2c5492d89c1199e46243788b1ea313639457791891866004c3748b1b1c762c6432b8f611625506642b8b18a3131f6c8c4525b8d622c6291bc9bf113e03f48628b19164e215c8c45207a0362c8c9038b210e8e2bba903c85d1631245680d8b23122a272cb93498fa0362c8c5688b0d318a2c5c903898f122a272c6c6498f961a2b4407e8b2300822c9c4c787b51f3222841b5881304625c9c4df889f1b11481e58a901b16462bbc903874b162217fc58c5207962e2c5480d8b2315de0104593898f0f6a01343a58b111e0e1ba426a86f10dea1bcc2f685f10e4663347f88db324e21ae483c8d2321322c3a8c4c7471641420e3f28094a0370efc80d8ad121062c4c6758b18a1072c3407e85af0b3a420c5938f99190a2c5c3f2981f0129406e80d8b14a107215458c498f906a3e6441d920713c908e611c898f1a1d413659087491621406e58c8f518c022072622c85f16313056203925b1d2e1cb44ec899d13a21dc43988eeb14022a3c5258afb27ca2c1c2898515182a46245854c1599024dd4637882b06520c9c5fd4453903e48dc6a48f1108a6195c3988b9e88a71cc45be43e99bc21804a0c83e90da619e433e8c592646410c82685ce87d3506442d8de1009e180442a916f216a030c7f5947708f612c4038807321063b3c8ee950318b23ed460a869326b6114c6cf86f104965044a038281120e27841f48095247a311497a89e513c6240c66790ed1ea22c92622cbdd23ae2c9a229d16f28ee11ec85a8de1283212c403891dd2a063ed460a935b0a8e28dc81386d92846316460a90b50186114c1df96da88a71abc42d8f0d06fa10ac2238c4505fa406c04a876b08a6475aa3bcde1283242d48b7860128ee01c48cd54a78e4a6322a3bd1a723ba5382a26d2a32f3e12c42e754198c02322465e5409a81257cc5785409886e52dc439877124b62f02a01d68328054fce0c8922c9bc34f146f053df864610dc80a8c00a78b18048e186e930ad4e867e095b6a6c3197444a5237978e2f0c40f8bc11c1a38528d4cb671d2e2da2248c65709213bfe56e80cf16e5398614483ea9a6f3c8c2f24c398fca2c4c7078b1695030254a9c958507f25fea507d39f28791f7640f94c92b62) (ReplayFast.packedGroup 6 0x2c0a61cca43077a187402891f318722bc439886e9166d30e626e835d187230fe21b8ca12b3130e64bf86e928d1262e028835d23e62cb45bd8771086e495c41d809513c6333c60097c9187121be26e886f0cae1ba48f980510c3a470ca04486faf9213742cf835d23e61394b2e8b2506463f04792883a8ffb50047fe44ddafda2f5c26e8f030e5e3a4a26ecb6f131621bc3fe8b2717ba13744eb84071ce62bb4c4883231f2d262e4378b9510ce1ff45938bdd17a22f5c3b884dd13ae1834203898b1b3e2d04191838114ba030c798486f90ce1ff426e89d7120621bc61f83e90dd21ff4437886709ba275c48193d7187f2f5c5938c3f15da18041cb898b1b3e3f1c0618e471ffe1b4c5df8c6d20c5262e5eb8b0b1316559a749c6e9179130feabf8edd252d21be433860117ba1ff426e89d710de2dbc7498ed7177e470c61f4ed78c022f5c39e91c316153a4e5ee8b2715da101c739486f9d262e945c18b271c62139478193c510de2bb2749cb830c022c9c481827b0fca3c1c04a811516de0ff478193c530f51ff65eb87fd161652f43fe8c3f96162f5c4c5c6e90e622f223fec7fd19122ecc5eb86170dd24f545b747fd977e1ff4bf68bdc8ffb2f5c40f9359129a322226ec98b0ffa13745c18c3f2f72626261fc7fd2acd262ebf68bdd17a2262c5eb47fd9766216c5e88bd717ba1ff44c5d599164d1ff65eb84dd17062ecc306897f16de322474941438956332c0a1914481f703ec07b8bfa89bb2ecc4c58bd117ae1dc440f85af1db64aa21aec7fd10aa0a5426e8c3f06ba2f446ef8ed7216e2c9c87b8b0b1912185c5b786e90e7656b287bc7fd10aa13749418c3ea16f21545ca87712b32101c191838113ae29740618f971e632f947984f979f2623b276bc7fd052a377c76b8c3e9db754cc32b8eda9daf21545a0881f1dae4de437495669daf21545b786e91e053a4e3a48b0a9bbf0a543fe88551317216c5ee47fd8ffa0d745c347fd8ffa262c7498c3f09ba3e5c6ef89d593aa513a6efc0410f6a55fc56f8b970b4a2eac599838b01fa3b5c58c97b9243a38546ef89d69daf2e5c2d28ed6a0e324d424c4ddf91ba377a804c093011e1b24c724f9f93aa4d724c5c98b17613e0e85b900e9daf4c9c3af4e9389ba30fc711cb610e7642f26efc5df21ee3b5a310cb8716662e5c58c938315bd04f66cf824d18d6188409e8cac9ad70ebc5164c6ba0e209341d98d3f06ea0b344834ac581120d5a516c6f50de6022484b435d987e1ba41ae881d0c021814bf7435d987e1ba41ae8855187e1ed451697ef1f2a4022516c35d10aa528c26e4a138bf6391c94c85ce86bb262c61f886706ba1ee44facc7318da4d1c4c7c6d321690d7614a8c3f1316219c3008a130276137414a898b10ce1804509835c9317216c4268f968ffb30fc26e87f595fa1cf485e475fab322eaa385cf9518d9137614a87f48843225c98288c502be18f214ac29505324c4c5ea4299853252d414a901d106a10847cf80cf157e28c453d9833080e2d4c3f2898b28ed1086a5b86e9052a407426e8b3b0e162e3c07e8299296a207ca0384210fca51dc8628e931c1d108602884208e1720d438583b9103a18047cb470b852a0144a5b92531979137641a8cc9244a0a643ff881f280e33241d794b5052a0144a5b87b518c21374391824d2ae246c40619121173e1f945d686db0ebd137614a8051296e1ffc3858cc9075e2eb430b804f09ba024c4d78cbc8e171bcca5b4299903e0a5402894b7106a0a647cf88670e162e3ca3c87b98dd20fa2385c295106a0a647cf870b1992568459d94b7103a0dfc80e87b501fa1ee4a3b85a50d2e43ec4f2890f11ba0dac48085e48f7320d440f94b710ce0a643fe8f9e8e1720d440f8e228533207c41a8e23052a40741cb840717961f2c41a8abf146229eca5b8713103a0a6412d83b316765684950928b1fc217745c780cb1206122c12093df18fa191214cc295296e207441a881f10ce101c19b8051077e1ba46ef42958f720a5414c94b5238a3e0c5814299853220743dc9313179e16bc38582950532263c19b95370fca51dc32b8b03076a56a435f498f906a478c7cf47ff8dd252da385c29523860a6614a88350c363e5a14ac7b926262f3ca5b883517560a54a5a870b05322c0c64486170c021ba4ad6822f31de195ca3b42998f722eac38582991992185c3ff47839aaa31ac55042998f7220d495583a1052a52d49898bcf157628b453b87c10f862ce4ad48299121e1e0c4938925199e32046b789f52b72263c5628c18931f1a7407c8b9d1e72420a3c1d4b70f721c2c59c87c30f8229dc5168abb26262f3c41a92ab052a52d4ad48299121e08cc71883a10626526c8e9908f2066025460c87e50f06197ca3b91cd09221a5c5b3925317190a661d0831312520a64a4d8bf88e170a54a5a87b9106a4aac9898bcf0f821f0c7cf898f0cae2e743f280952d4a0c9406783971a8e475c68e89270e15263e41a8f9f052a52d441a92ab0f724c4c6b58bce852b1ee45d5883525564c4c5e78abb145a29dc306881d06fe0a544c78f9f2bca27744438f830f2e10dc9458df1283704a49b64f83a96e1cf43748f82a5071ba4941498f8f722eac306881d07722c0c41a898f25071cf4ad6498f8f722eac306881d07722c0c4bf87ff8e925f5214ad4b70f722eac306881d06fe)) (q (ReplayFast.packedGroup 6 0x940568899112a224446988e9115622fc48f883f180618ac721839714b20352315c1e90c56083a41fcb7d1a8e4072315cd49030210c419b83c904b654e4acc8f3d1fbe249403e87c319020584315883e923f333c6008d490a7a246c2188cff03020c947ee80f507fa3474b298a17004a2254455889911a6224405680c30ca616bc72380d5072e31740f4891f041e1dfc53d9679171d285e1a3834b072a0e5c01381e9203a22646018e0481eb285c56180f515963a7e42a8aae81eb03d45518a171586027404d8d1d199e0ff419284311a9211ac329892519023a7c5478fb901860d1c7be8397152e2a2c30a8d9e9f73391c55390fb155e2f945554e9f886201ec03c807700ae026c029805507fa29241ca8ab30dd61ba460c89b11eb5285e02b805300f201ec02a8077142e58ec68e8ccf23961c046b84b518c5e24c250bc0f5154601ec03c807700ae014c02a8d1d199e0ff419283c9142e2aac8e588270eda194c74f85d109562d4454f4e9f81860d2c0fe87111af31bacabd4b518dd21ccc7ad4a17955e3cb42d28aa701ea2a8c68e8ccf07fa0c941cc8d49068e194c9c740f5999e37fc68e8657155e3a7c07a8ac3142e033c545861b10be470c1fc4a1787fa0c941a3837f142e43245454a1787fa285a07ac65715562abc68e83fd064a30ec5458f2d0b3a16cc553834701ea0e1c54b4a598b6624c21cdc39b07fa41bc52c8d791f7229bc39a83918dd229ca12cc0411fee0e440208edb16a22e0c7fb8bd704b22efc3298bb30cd6185c30097c517b93fde02091e916823b6c329925304f641b45a88ff700822c9c42c8bdd0fca04545c18aed019e0e1487b52538082494a99ed2df2c22426483c8c58a64f12748d385cea627641c0279380a3d301048f452538cce2eca1c8c6712af909660208259072247a676d8d9f0db6510a749c6e928e209ea1c8c04107224c9c7494a75876200ba1c8ca752886525c111879f0e22121c020866717062f6c9298bdd04b20e4432988191382322c66785bf26964cf253ac04114ea2c2a6eec3ad301d29d65ed86e90e6a2f22348c17107d50966020825924a62f7212cc6e900821bbc37586911db64bec13d84dd0f564b7c3378667238a088c18d87110956013c140825901260c0c2c982748d2301041c88bdb103227040209313199e194c40f8041104e0fbc6ee807300de47a434895f7044e29d438851e9999e322c32980410cce2e0c99e82270e220d6c24391e8a67b194c02095f6a64f2f5c3968bdaa627525c5d952998e6a2c2a1d3c6531acd0e460208391164e0dfc37483a717b6207413d8615072e2bb21d3c0412a520e461bf804125324cf41ac82251db62c2c5ed8391074e2d0457692ab8dd261ba94cc04125322f6c76d8c890db6170c954c6e902114a6602086ed0dde036494bc3a515d94a0e006835506b60dfc06188851031494e3359442a36f51d47b6864e823b31b463981cb0239462637680d8a11f24548db4edf81d2335a762c33118dd3816469820e82c706840ce81630a4e0302617c66727f91ff606d85ce8d9f0b4c0ce8074852b05c432796e7185d08e611c97c9129a494c14a8e050fca1b3a14ac2391db61ff43788294956310dc87d47fd84720214be49253129a3b6c2ab87fd182a2ac4aee4c1590723b7c41d4ab193ca278c46e8ccf15621dfc39e8ec49563417c5708b3520ca2e223fecedb0aae2a143f280951f225b944f189eb199e221cba883f72a11155e5758fc1167e2e4c41d80fd13ca3d044878ba31b46420a11cc08504725592229c72b178510860ea840b234508e6042823916021cf45da4239810a2ac2102d05f0e4a4f22042c6eb0ffa08e44378edb052a1ba413d94693022508c1028b0515ce54e45be8b9f179607fc067859f0cae101c229911913ae0ca44818085154908162108557040a30545bc4557982a2e6a210cc151781081632b8e1513ba221c4e8892d190227644d689d712061dc42cf8407182a51ac5808ae3145229cc18986bf200e2a9496994c9211e200c21c82050aae10821b1c3631c1d30e63748b8a847349ac11c453795ce2cec6d18b8e84733b6c37582950ffa2534437804d10ce14dc3749811314e30e432b940923122c14ad08bcb16762f0c25b8238987330e45cf45379db61bac14a87fd129a21bc29b8ba3167e2e4c9c98aea8a6f1ff4437894d1c0a3b6c375829509ca4a0c7598edf1076278c4f38ccf135a4a5c57d8b85143a2e7434f8771062614dc40152978d2e195c70a8b8c9dbf3b7c8674e05ab423812941c6eb1db61ff4437894d25ea279446e89e3199e4a0c78887310dd23832942cb9d0cae2dea941c823294210dc7028e1516f62b948328b8ca44b162c25485089d673acc5b8494d929a33228c4c605250a17b2437c7fd0dd621ba8a2c73117511ff642d87fc9db73b6c5d951218b9e14247f5858703763b342248012995f039c65750f7812a0ff488c50b7a2a646248a75063818625ea7cbc5fb264617c40e5944c9e63217c5eb4f0381b6173276dcedb17922c2c42f873117ad3b6e42f86f109b93b5e32b8e738d2e37d26fbc3e50892328622380129317024c04786d090df01444c585af10de55fc3748c3984f637dc5cd498ba3e61874433898b170225fc52183bd0dd24e824c5c86709ba0d748f9861d131625fc52183bd18722ce4ad48b1f2f66) (ReplayFast.packedGroup 6 0x26c68f8ab32ef6030c68b4d1f951633fc04c809b1c8603cc68f81329c8710bc547807b00f201dc02b805300aa349c3938f5a9c1b349c37a86f32cb133fe5578cff071a2a5a67fccff074a2a2a67fc37f07b20e6454943d999fe0f647068ab3156f1bbc8c443d9885e2a3c63f8abf0e5a1ce41ec8ab699ff10bc547807b00f201dc02b805300aa5decb1d8e0d19fe5232706c73f153d33fe11082170c32012cb6e814f00ea59642c5849b0a11269607391d104424cfa217c07700f2015403d805300ae10bc7ad89a50e6a2b0a10ec0f3043926964d28abf00ee01e402a807b00a6015c21787311eb53396203946a96a3217455744dd893a1722217c6e909ba2b0c02a805700ee01e403d8053085d1376378805500ae01dc03c807b00a61ba4b1d8c190e7a2afc42c8ac728e62164563813909ba2a4a4d2c85f155d22b63f28aaa89bb101c1ca8ce528d510be3a0963a87f703cc63943d98dd22aca1a5c34b15850e6e563834b90b62aba149ca671466298a0d8cba31d362e4a0bac1750cba196c44c4175904e208c2058787113103d603a929d1a1903569c284dd1e3e4e145eb84dd0dd6581a05cc53f10cd02c62ff8f06800b10bc31580b117b60cdc05c80d52a52001206ac42f01622eca05cc42f016218ac5ed8d1d199e0ff419b88272a520fea058c0b101ea333c1fe88271a3a0cdc78d80d512f902c607a8ccf07fa209c68e825b01620e641fd40b1864a24c42188ccf07fa209c058891b2ca633fc0f4862f017103d6667862b23960ff4413853d01620afc01380f512360c9453f84312ca633fc0f4818110f622444b989311ec605d205cc0b1199e472c15f83fd104e14f407a8027113223a444a88d110f6231448d8325041e367414980b902c201f40d88f3081ab0fec002c32501ea02c40138ccf07fa209c8e5853d12620afc44c88e9123634741a385b31f920354317800514be0e6c14940d58162333c8e582bf07fa209c29e802701ea26949b040b1864a24c45a88d1d064a0ff41a58ccf104e062c8e58e430c5603d448d85b3016222b43be82b51fba0f640d8862f02c2230c45580d5073e1bac5e648ad816216cc0c5853d004a21ec456903896a3347419283fd0696333c413818b004a390c79685b3016240e466783fd104e472c29e842f01ea246c19288a9115a22fc43d9081056a3f745df83d9088218bc0b049a5999e0ff47068826885f03d448d8d1d199e0ff419280411d1a472c413853d1ebe0e6463a8c5d068e0fec15f887b1132231447489a5180e3a5c7fb80ad085e2d440b0442f80fa10bc798cfdf2ca5301e5cf915316f9269668e8325199e3a347af839918ea0ff441383fb01ea472c29e8c5d057e01844d288950b5e3f247dc8a7b1e62301c3c54fb9999e0ff44138d1d1ebe0e641fd80f5064a31d48e5853d18ba0afc44c88e912363a5c7dc8ff787fa0c941ea94e305ce3f7a7dccccf239634747af839918ba0afc1fe882707f60c9463a853d01ea16bc5a88fc89ebf333c746881f0c56472c5e9877f17760cdc1e486eb27153cc607a8ccf07fa472c413865d1c1a19121cdcccf239616bc3be83fd1b3a209c329853d01ea34741928c7518ba0d1c1fd8fc9018619147a985cd11a2183c7068005148e0e6c1074e0d92360c9470689309db72ddc32b8b9897f729fc51a8bfa9d1b215c6ff4e0d8c5e16ac0f494e29bff333c1fe88271c1a472c29e80f51a3a0c94746865d14d6288476d8c5d057e22546ff90e71262421c14785aa9bff0ff46678e0d1bfe2e9a76dc62b07322eba746c041172d38360208b970c5603d466783fd2396209c840853d175e19745358a21112a301e68e83251ebe35c2315c62b10aa25d466791cb10a66412315c97500b2333c5df91cb17661dfc798425984b2016466783fd0c562e948a98b828c570964667881f10aa18aa50bc56f0ed509664ba805900823b6c12c86f1026d096602c804104b234741fe832504f6268c02c8c0692eb285c020805912ea34741fe8325180e2e0c5d9861b30f5381642a8b96815702ac5c34a1792ea016466783fd142e2e945d991530c1a2e0a50bcccf07fa215450b8dff9d2e623250bc855310925d602c8d1d199e0ff440f8325103a0dfc8e58827068e194c06186e90dd6173413d92851c4a1dc442a8f30923f07f46f54877898221da315ce251bfd016648d8ccf064a30042188d4919fe18ac02c86fd0fba247c378897504f62d445b94975999e300402c86fd0fba0c946a486530de234741fe89a30c1a18444ba49a3903a17341bf8e8c92eb606c5d4491f999e0ff42d791530d7620fe42f8b9680b318ac3fd8ccf1a92246c2188cff0302300429e83251fba03d468e83fd103e016463a83471132268c3c587510fba1ba441f85af0b6609eca248e0c907f333c6008325123610c47ee8d490a7a03d467f81811a3a016463a806112ea05d66678d49123610c467f8181180214f419289310c5e198a02cc62b199e352419b837f072a20fc02c8af721b6508a02ccccf1a923004315883f072e0e041bf87fb123610c467f81810a7a594c1928fdd01ea0ff440f891f10be016486d8b771c4a1ba40ba491f95a644145238ad913fa367c4d188911f7e1e2c14790551b4a23b241fc81f0b5e217c712926b174d18ae6678d49123610c467f8181180214f4b2983251fba03d468e83fd142e))) (q (q (ReplayFast.packedGroup 6 0x29cc01f915f12c31ce453d4943812e29cc9b584eb885e29fc04b8a73006a00dc52f8943151e292c2758a47074a206453589bf1392227c68a8f29026225840618a4f152e294c126977b1a4e4d74537811b1346296c5ff93a50de21abc8af96ee952f10bc53f8943150e13ac52383a5103226fc6068039006e2a5a275c4eb151e292c4a18a8714be10bc53f809714e600e401b89bf181a227c794948f14a62a5e21b8ac8934710bc39f8a7e89d710bc53f84eb14f61ce44d144eb885e29fc04b8a7309d62a3c525842f14fe206404b8a73085e29fc1cc838d149e294c1268d272c4a4bacaa94a8f885e29fc4e2c74113470e445374961806a00dc82b49439286298c04b8a7312c229ac3588bfe92c3025c539842f14fe13ae2758a5a9287297c2178a7f1286294c1c685d5085e29fc63d8f289287175452f842f14fe3ca447c89c910320dfc2178a7f012e29cc1d183991496293c4a1935d14b64cec77c914c928710bc53f809714e613ae374873f14dd10be53584eb14b6215430b885b150e2a0c42f8a7b072210bc53748bd90be0fe2275c8bd012e29cc39d86e914dd10be3bf842f0e7a292a217c0371b3e32245299091149d0e4604b839085271c4437786ed0f5603741ad4097812e293c2178a7f05262a0c3938a6f0e5a1ccc39a8a7b14b6292c3cd82251f7a1c44c338a5f090e12a4419865325050a4e2178a7f0e4e207c04b8a4f085e29fc1498a6314de13ac1bf83a507460e345238a4b14a626cca01886489d729bc4a18a5f12c229bc2758a53128610bc40f8865012e293c1498a63085e29fc399873514b6292c2ff82250756500c3779457073a09247a385ee89d7250c52f842f14fe00e401b803b12c22a1c21b84eb159125860208a670cae167c2178a7f012e293c39a8a4b044a20644e08c8b199e16dc8bb8822928710bc53f8097149e0a4c531872714de1ccca328a5b115b17e480c4097885e29fc04b8961150d025e2178a7f007200ec1cc88ad14ee025c68748ad885e250a275c4eb122110be2178a6f115a1c9453d442f885e292c535885f0e6229ea217c29314c610bc5278c890c0229aa217c29314c632fc541842f150e1c4c4d18a5f04f6299c32b8cbf150600dc7178a6b14a618046cf49a3997e2a0c01b85fb1996367c1bf8a53138a0c8c717890d080e194c68e89a285270a4c543842f05262a1c53f89618e5a29ec42b8a6a87373ef41118e4c85270e6c53385a5007200dc01d86970bca25844c88d0f14ee0a4c4a1ca7f0e4e1bac537429394d600ec1cd8a670b4a00dc34b85e511ba27942ea82930f7e217c53d48bd94f622b642f8a6a885f2154535439b94d60e6c53f8041150e175401c803b0e66296c2178a5f1e521c9c4b08a6f09d7264468786eb14ed10be1cd8a7f206e1c9c537439b8e2609ec535860d0cce217c53d87250e5e29bc7dd8a5a86971bbc37687fc843b0cb4abb41358756349c9a38356813f21444268bae813b023c0488df72689026e8958b9280ef01dc59f407980f2278c667862b2106026603d8c031db501ee913882280f330543f296e480ef47ec59a40578cbe3c8202ad25f2f721a1a029c05500a6015c03b807900f60274561821d1eb610bc555827b155e026454f9037152e0d2a04cc42f15560274561821d04f62abcbdd848717ca030c30688ad07362a9c03b807900aa01ec02980571eb6026404d809f098213ac4a188bd19de04d2217caaf00ee01e402a807b00a6015c10e8f5b07362a9c04e8ac310aa2b2c2178617153e387c5474a97813a217c5614a8f90be2afa217c09d158610bc5478aa31b3e2a5a551c8ad07362a9c04e8ac310aa2b2c549c0fd151710dc64248ad813a2b0c2178a8f15160ef48648aae87370274561839b085e2a3c04e8ac3115a0ee454983b3152e0c8c1de8a8b06fe101c6728929124e240c66783471a8e030c5518e011c8d22b6557809d1ea22b0a1a5d63b0e4a2afa10ec21d106a10bc547809d15860d2c4568a932432219c04e8ac3085e2a3c4568a9324322afc644807b00f201dc02b805300aa185c3748a9f0e7658ea456c42f151e027456188ad152e367c557861b0c2e217c54dc04f18d522b610e8abb154e0d2c563809d158610bc547809b086e0e049b68d0b124e249407e805919022a2c54d90fb238a22b255dc21d06962b1c2178a8f013a2b0c55786011b3e322454b8a9319fe2a8c8e2885f28222afc9ef87710de22aea67fc21d013a2b0c2178a8f155e18046cf8a9719122a4c1a58ac7106a026c2d78cff0cae2aac68c87e501e63e44685c3811a1533fe04e8ac3085e2a3c557860119122a4c6cf8a9706962b1cc05911b15150d2e04e834a843b2b2c04e8e9f15850276557805500ae01dc03c807b00a60274b1d8739043a2afa04ec07b00f201dc02b805300aa027455f86e91a2d027667f8819155e272c443809c96a317e42558a6c87b324542e884ad001a0d6a10ec21d152e02745038928813b087454b8cff013a026c236843710ae2b2a10eccff013a026c40c89c913963454443846d08560f642178a8f0132026c1ba837d076208721ecc3d91a3e2afa1ecc3d9152633fc40c89cb110e33945a88ac69a3f01dc03c805500f6014c02b842f151e093468bc72d1eb529d61ba8a7506f92ace165896c87b310bc54783ab15660f645574ab3951610bc5478cff0132) (ReplayFast.packedGroup 6 0x2128b4c04f257d458e0e3920ea29b024c04786c885e307b40f782f0a257298c893cc7d047d446e0ec926302954456146828b1c35443e349864d1e314416487954c9f633ec47da50f98ae64a9287bc061126d43ce2fd8f131b3e439e3768fed82324612282c4471fd9028625585050a1215a4050421183d20842423c451108e21242bc50e58c2a0eec65750dda1ba1b320a1c11710b2216c2cb814300993c4e87284a51e25439678986ef26c50e6e7d78b5119ae0e6a361c6c32711095603982548aff085c2bf4a618896298469550d9a68e1732864c0890b9920b6416952d181542fe40d85cea157206c2e6508785a24c7c0275083877e332a83ac82d073527c666b87a7105e27c40b290e4a0db52ccb63505595be2e1c59980fd2ffd37be72685c11bdd050e0a18596a09b1a0c3d084a72d0d114e2298b04a07b039c1db822506b13e162568f84a07317bc9a49042a04b2d743a48b8e9fc33f845b0501b96ba1cdc5c54ff796c22bf47f9c74917593f8639b8ba89fbf41345774279895615442a482791f793f76a3898dc86e30dc40604689adfe052a228c4510d113f261128fbc834703940d14fb982e246da7a8c35d1ea13d7e7af80129f6f08941d598949f0b1e743884f83a2fa50ea7b1d163144d3ae60c68a6a910721ccad488832339058e7b18163003a05bc0478eb902de058c24286509edf539471493229ec71bdc0b14f5f8892624a617cd6302e71f74411416382de058c32586712c86010484c8173053a02742098c2f0892072432986f90182030c5d88b33321e2c620b1c173039a072cb0881631fe505ce0488173039a05bc1f681fb21ad3d469178bcc82c705bc1f390990a42565c0b180749e8f1bbc37590d69e871bac9dc4f358dda1bbc3484599822616649644f3182e2193a795c6f922fa0a743484f2989d631ba790c77d0ef6224278fd6ff0bdd3c1e0168d6f11213be65498b969db721d45314ed1a1f22e2a765c86d112139fe73f8c849d6f10dc07e8aa9190a2c5a74fc89d11213a3650c8b9319fe2c5210ed59f16022e6c8a090fa840b2c043928afe82eb490434b8205173d00d601a821c80a7014c0ba4bfb80a62fea72dc05321cd307e01a8053183d1a5601a80530d29391602994ca81f700d402980fa9c8700d40298f849c5f00d4029901a9343014c01a89a09c37014c01a93049c03014c01a94409bf7014c01a8ed08bbb00d402985dc9bcb014c01a8e449b4b00d4029942a8313014c0c44d97806a014c9ca4d5b806a014c6fd49f3806a27ca246c053006a12326a1c053006a3eda68fc053006a4dea248c03500a6124260bc03500a6305a68cc03500a645a268bc053006a396a28cc053006a1462685c03500a642fa67fc03500a64a2a672c03500a63792654c03500a6356a63dc053006a4a824ddc03500a626ea322c0530c8912d602984b498d700d46d24bfd806a014cc11400b806a002a5fcc03500a65702565c03517f92b1e01a80532d3d2b0601a805315812b0e01a805330652afe01a93ae9577014cb6b4aaf806a014cb484aab806a4362453c053006a229a553c03500a643ca551c053006a365a0aec03500a6057254fc053006a3f8254bc03500a644520abc053006a055a208c05308212a3e02980351e852a1e01a80531e5516ae01a85aa950700d48934069806a014c034480b806a014c4054a7f80a642aa53dc05320e929de01a8f6294e7014c01a8f6e94df014c01a8f3494d7014c7e44105806a014c0824879806a21e2438c03510e121d601a887490db00d44364a67806a014c5fc4a63806a014c70d489d80a600d444e487d806a014c43e4897806a014c44b4081806a014c040487b80a621ea44cc053113101860298060912b014c44a489380a6224a448c0531121297e01a80531a85296e16a917a94af0fc481248bb80a600d434b865714661c5445d900f1f062574247916894a715dc3684a4f80a600d450c8b1515f22e4ca158b2e9497014c01a8b1116da284457a942b16551aae029803516362cd4ac58a2515fe1aac5de4a47907a10dc5784a27a8a6289a4e2c619278d268e1bc910f06e9258694e90b492871a4c927438fa03a2c145cf85a50d2e0e3a275d50716a910bea7d8bc887232f6c5aa8f27167904ce37986f524e1025e26a810c807703641ab4039927e131a01bcb9f0cae2df201ac42f14fe00d4529838d14d632a42178a7f006a294c04b8a73007200dc5648437150e1ba442b896114dd00d6275842f14fe0e44523803507460e645258a4f134a29aa01ac03b14c600d4543804114ce1694217813314fd0e4601a8a870082299c01d8a630b4a10bc53f83a5026731ec81e403b94d600d4543809714e613ac2178a7f0d6203847ab8a57148e1bc442883a514ee2a0c42b83f71d6e29ea01ac42f14fe00d44e28a4a806b0e442178a7f14de00d439f8a5a806b025c53989431346133c0998035148e1bd4b2c403594c610bc53f84eb006a00dc01d83a514d6206430589bf1392227c68a8e9b0262299c061904a8267250c531809714e610bc53f84eb006a00dc01d8d27288a331c527842b06fe0ec45238d53257a29ac4df89c914ce182c44f8d150cce178c09881330d26030c0e892370dcd268e04b8a73049a10bc53f86f50e461bcc3da89a31a4e51146638a4f08560ec441d8ecb148d268e2178a7f012e)) (q (ReplayFast.packedGroup 6 0x2eac4be804130f23fc2501c10915fa010406a8571012a10c4501827b175242b44f1800516320ebc521989a9407042402080d50ae2025440f886712fb535c4be8b188213010406a8571012a10c450181090de23482501c3b3103e010443380d50ae202542188693238a4c7c0278a2f1a421be437586f72986280c58c93812c66022421389f89407471402780950082035419b862b2cae278c3c9831b10760a1c3da8a0329a6499c3b54d219756348486d8ba89a43010406a86930f8a42b44f180052c562c647498ba68ae3010406a881f10ce1a4c3f281631e562eac6908dfb22be4e7c714923b195a0ecc7b981f906ee15c421586510c9258e40b8865313a21bb4b8b523b8d26207c02088670fca3cac6fd8d21273e38a40b1915f15fa01340a9881b254a4a82714c7e502c600bc94686510ae248ea6fdc81f0082219c3f28f2b1a4237ec57e8693273e0134714881b075e4a846d9806f264e4a9437a82cd02e248ea952cba901421cac5d352a195fa2d8495292a09c531f94690939f103e010443380d51e5637ec40e8e2903f2268a714c693257e38a432586512c86194c2a185c3090a4264060947f08560dcc58c8723259e352295fc02f02e21bcc8c24dfb8fca2eac0b1804101aa1a4c1d991c5263e3dcc0278dfb005e32b4663837703f210ac1ef83e302e258e479a959b13a2521c5d34dfb8ca2590c2b394d29a43207c02088670fca3cac5998d21175204e46fd90db8dd204da6fdcb1901aa2bf437483810646101c21b8ba70fba37ec0128a5c9a43010406a8b33086e207c43387e51e562eac0b186930f8a42b44f1962b174e1bbc86d90e502461bb4a328d20a1b72ccc58c928b2282436c1de8afc9e57058c349968f0fae1be40398793053a1bdc96e876b1e5605c43298525163242646a480130856275c766890f166630b4c8780f327394aae37681712d294a9657e86e91fc14a863a18ba6a51727944879054a0b343b49c8905913ad4a0e43c93708c6b0fdc9c88635188d3a9e75383bd2019494e1018344a323012c8c852378ca6030c97f519d8d0a1e8a0bcc6831c9a19c498381792e614526255834a9fa71ce45d64941876259641bc458180960edc7e98940859b134c2c38506850b012c1d8858100ea47fc24e8283048a59648a4428385060b341424581894e1604284516387623af2783cf0704cf2e9441f8ba1074620644e58887137e3034640843b1cde20f423681b704ce09841b54267907e2e841d188191396221c5d2843b143a26fc6408d551cde11a41fb8b4907de11b441e869311022a7c58b8b85139234542d7825b1662458c1338adca2c7180c0898e3f075a477c2f98e5f06aa01ac10f916284cf099cb284f07907e2e841d18819174a26fc6408b851e0e1a4c4538a9117362ffc3a58b5e9e0f20fc5d083a3103227046678ba5137e320441e89b9113a3c1c1648b9d0e821bac5cc4f07974a20fc5d088191382333c50e8aa71e0e10245cc8ead0efa437e3758b9c9f6b10247c78eac934320644df8c811aaa27046678d6f0b3a2a744408d671a2e300421c89a0907f20fc7028b9721be3ed26f3c77f1bcd458e1ab8355237a0fac04e980f0322006400d80d8a10f184437b86f129ba1be4268966f02321b34047844922c53ec637a82d0907f46747028b99246e2e7c7d8883f1c4a421c58b8c890c2e1cec5af50879f6220fc7129831246e2e7c7028b9917463ec441f8e2510aa300c4ee888713a232044eb89031c62101c8438b9b01aa2dcc3308add072e4b4c55291d52992202c598944f19c24dd42158e42a46f3ec441f91e990be3892843cfb1107e38947028b990e4a3ed642f8b9e9f6303e48e28adc9adb45bc7238fb508fe54126aed16f1f62391a53cc6f5210d03e60938e0517322e5c42a860d01aa217c42d8b9f17461dfc6448d9f162e2cc4867840714f2424462b80f926ea390a41fc83f246e2e7c70291e9162e35745b98b99143a1dfc8e28add1ada27744438b9710aa183406a8d9f072e2cc48678cff28364242925c5fb22de29b434651e9877235745b98ceb172d35765cb8d5d30622b728e8c84d1e31473e77880d49abb357458b91cf23a22d7a8e7d1e91c0a1cec5cc4d5d819e38145cc91cf16be35748e39236a39f473c91bd19d1745473e06791c71ab216e45c288131baa0dfc20391189adb38145cc8d6d173d369e37782251912369c8e7804ea45f2154913c6eb0ebd381677f8e0501a947ee99280a0a3d320fc5cf51b78dde4aaa77fceff15f62e5c42f8b9f0dd21cc45cd46dd90be021430884ab0142142436e916ea02b28ec9254effa33a2e8c41a91b7202a1bbc77f8b17077208948f4804f05060a1c17a8da710be14fc37593811c4a2e6c8298b9d2ef6549c37687c5301e03741f78427234210acc494da7844a0ee4141828705ea1ba450d8da720a547a677f8b1723d2322277fceff238647a630d8b969dff40545b991b716be46745d18a1d15ba013c77f8cff172e2cc442f83b3173e2b0c04a88df135e1cbc5cd5015a02a367c3068b96a02b46dc8e2804f233a2e8c80a8b170dd2637280acadd16620e2c8678a1d064631ec5c285fb1ab740546ad51b7a33a2e8c50e957f23a22c5c8db8b3119fe030c7ff8efea36f0ecc8db51d1877246debb58b96a33b216c5cb51898dda3fb408c881b277545ee65f88590286) (q (ReplayFast.packedGroup 6 0x5f84058883f0b3e2f7459f8fc1064603dc5e38bff0686250a07bcf252199002650180092fc22f7416885570fca333411c8a808137257446e8c8b13ca364c2dc848f1a3100265c980092fc220fc5ee8a330686496a004cb9317aa5f842ab8bdd13ca278c46e8999036200243e084c50ab62f1c37897c08013155c5de8a0317022e4cbf0883f13ca38c4178949917ba026c09588dd0362279c4d68bd505a2139451c80f711261e0418890c1178e002426389391292408c1a1c6f11bbd0026bf08bdd11ba06c47188b93140652641688b810aae2ef451c80070012123c1a189f281ef155c5de8a0317022e4cbf0883f13ca38c4178949917ba026c09588dd03622f5416884e5127603dc3c090c1098e123c2dd83439b260d0c71293db30822c92178c4950caa364a095c9e3125e279471886590b7205fc31d40f797265f8441f8bdd13ca237486289eb110e279c04d8a0329322f545c08557177a28e407b8aeb1a9a2cfc7e0810115823c9c476935f08220d8423340f79c621e0c07b8ac114ce1f0c21c88ed05e2342c2dd812b025211b26a6cbd505a2155c30e8d9f27b52a4e41589b914cd0b462ab8b6d177a5df454985570766363c6a68d9f198e1bd485182d09b1f2a4c6c78b5711be155c5b68bbd1bae2a4c1d994d7049a3824027934e9b1f155c5498b6d177a363c6eb94d70e762f52704ca931c52367a6c7ca031702363c7288e091612155c41f859f152643fc59283252d925fc44a78e2529ee186c6cf4d8f9c122c245498b6d0aae2ef47498b25064a363c5f98dd69b1f2a4c2ab8a03170243fc57588e7019e363a749ca931c122c242ab8b6d177a3c2c6eb4e5196da280c2ab8bbd2efa3336760827a9527155c5de8b6d2efa2ec45498e51199a155c50186011d262e8c760c6f101d53a4e5758b3f172603f4bf08bdd1f823212549ce51199a2cfc501827b176218045498b929ca33334714c61b176133366668e0923862c22704c557283e2db26fdcdfb03ad35362ab8d4c999b155c5b68bbd199a375e3948bc695275f8441f8aeb15262f72666d7e11406155c6eb8b250a7e32246664dd7afc22cfc5758fc117ba280c5c080cf1bae189c3f2809524220fc45ea90fd18ae4dd47be81d31c85375e2ab8a0317022cfc5758323019e0cdc1c597e11f822f7487f883f1fae167c86985ba9b1f280c5c0827b107e167c8274a03a422280a690cce7053a05c43b58ecd0a4a004a50dca971121280e50d85572fc2348450185fb1b1e367c43386f307d204746368c732a061b4c2e64d8f9406348450d804d1b1e007e00f8c6d0dae375a6c7c5571b1d37ee44b88cc9407311c501860d1726348450d8aeb0aae5f846448d9f164a2cfc7e087f1121e2794a2592e69b1f0fa45d84d218aae404a50dd1c51435311e2ab8ccc9437286c9088bd494374f6c2abd2110aad280ebf088668aaf2f542ab8b6d0dd21cbc5e34557afc2155c302921110ce280c25585cf26fa1bb4377950318b1280ebf085572422219c50180b1816209ea501c5571baa4844bf0808507662cfc1dc8b2506462f745c086051f820dfc77f859f24d1155e37485572fc22ec4bb583b30dbb4c9436e4557afc2155cabf97c924224e822abcb3f17262bac07e97e117ba2ec430b885f24b6155c4bf9037164a026c7e2497daef646124bdc5290ed5222626a885310aa4c8c9d1801f108a452c02647df97b22f345e98bc50f6e382234cd14d109505164718a66827b042478c8853175a04f457e949f027a2bf43988ffc827b042441f8f1910a604f45d48145174e2eb434c8b19077208943758bab0ebe38c43978b6106b2290c061921d02411d7e3b8899b13ae4b1234cc1091e32214c5d68145174e1a644eb92268d332e1c084883f0b4a1a64b238b328d33101c19b81091e32214c41f8b87175a16940a28ba707661bac1ae8bab0ebe38244e88c6f05125ad4225908b07da0ddc31ac193245918ae1f783f712f602542258d2b27e6337a0a2c13d1752042478c8853304904f63748ba7021220fc3ef86310c5218ac64483b90d263c6409e8b330de22eac429835d0dfa1ddc71d863513ae025471890090d320d541ac8a1b186a0a1c0a2804f2f722dd234cc1091e321bc45d58777107e214c1ae87df0c5238ec4ec899d0eb226b44eb895f0d2604f459989d10a2a18c4287851303fa1c1c0148b870d322eb4637873b006a252c531857d25c11f7e315869302123c6409e8b330de22eac429835d107e207c3ef821704420894a038635012a311c80483ef1daa27e4b0183e5032202f4227801a8fbf18ac1dc81091e321bc45d5885306ba207c37494071b1e311a315c69302123c6409e8b330de22eac429835d175a2c643b884070ebe27644ce83230eae2eac0848f1910a60d7441f8629132d15c606480d11d9504f642983b3262e367c4ea89af009e185409e4109903e010443380d50ae20254084897d111204e458c862b13c651b437886e90fbe2eaa444c04112fa04242b8809501aa09ec8e28889163218ac4869054911325f440f804110ce09ec8e281090ae2025434983b92f724c4c02792df31ba280c37c88892c86530ca7997069407010406a8bab0fba1f7c92b497d8ae202540848b330656010406a881f10ce2bf47f88139175239444868ccf123610c43498ec08213010406a8571012a207c43381091406) (ReplayFast.packedGroup 6 0x1efc5ff8b3715c6101c8ea455b9f32156c4e88c81107a20ec3498bff1f41156e375949484b3189c12c8b1515a23adc586425984b22b6c56984372279096632b80cf0fc6643c4eb908d165d02c605c885f017221542ad809501aa18741fc855b0c3a02e42d78259016220fc40f88550c2e1d8caab915313a232044eb89030c560254192861710aa03545ff8edd1b3e1a4c6a38ef68c3b02e42d78259016220fc40f88550c2e1d8c2ad955701aa454c66780950db2602c6cf8431282248f465c8b0c84b3207c2d780b910aa185c3b1855b012a035412c925f16362c843bf92570de20a6212cc81f0b5e02e442a86170ec6156caab80950c0a470c30e85af04b2278c49380b910aa03543c08ae11b3e1dfc218941115a641049c88d0313764db23c0c0b910aa03541928ac3072e00a44ab8a188c3b02e442a80d5146201445618ae68c0b2a0406a455b903e16bc05c88550c2e181442f87630fca20fc32b855b08c201ec4eb8e3112061e048e1861d107d1e0641f865708c202e442a85af1636367c3bf93668c3b101c30e8adb1b3e4754597461d8cae02e442a80d50d2e35641a186f12a4511865c78b2100a21184573455b8172215440f85af0c0a217c30b87630fca20fc32b87810ab6014430e47818172215440f85af0c0a217c30b87630fca20fc32b87810f0a187630e8b208f0b02e442a80d50b5e1f9441f865730021a5c37883428f0302e442a80d5103e16bc302885f0c2e1d8c3f2883f00a247cc355c65700f62744640881f149e1aac34b873d148d1d8e64482388c3b35244eb8e31120618746ac8aa51712082457c461da03a2b3c39e8ae08c0b02e442f881f0b5e02e42ab87e5107e195c30b86050c3a497c6a4840713ae240c3154637864610dcc0c462b9b3e602c6ec94ea8c3b155c30b84d51dba17c45ff8d9f20f21b5c35786b31d86004c8d28ecf287518162d7813b0f65156e10294a70e622ed22abc61710aa322442f82388a7f00a401285bc893343dc24c40178c0a135442980168a632fcc47343cf815a05fc0af434386ba37cc0b9412182c2230453340ef9596298a05cc343206a048458c80ef0b5e010441f80b92afe265456f40b986862eb457e91450dd202e2090c0b90dd2048457e8343228a2eb2090c3cf008216bc90e80ef0172048459997c906862eb464486051a521bacc6a855a879f0d0c81a412181de0d0c40f894d0b5e03bc05c83af1baa602409e8cc91a520d0cbe48adf0dfa2eb42728a21008220fc90e862b22a6275c4ec89d113ba38c449688871b26048431c863b08ea14c406180ad02fe12641ac977b126624dc0fe8afd117e018418983a10f0a254c44d846f03560f3c0af40b98686573c1a18bad174e1dfc07785af0a7e48742ab8d290c3a2b7c05c8955163102e61a18bad174e1dfc2d7853f243a03bc2ab86051a5218742ad8b33103e0ebc630882313ae38c409080c314a2275405c455b95be04f481890648aaf0d0c40f8867174e0d0c5d680ef0aae27549404557974e16bc29f921d107e167c1a18bad0efe2ccca518c892d162c6229fc763068703bc2d783430c0a375429f93250aae4aa4905827a8aaf03bc1a186050a7e367c57e8dd5075e2c641da8c3715be4c942d7883f243a167c3f189d71c62240c2de8aa5090e07f41048509174e2034388453f81de0d0c6ea837f0c0a214c06a85af166610dc2ab8b190a7e0ee45d48afd25821cac5d38f9d192220ea2abc0ef0686214c06a8b33086e28842d7833719fe177461b957f02764b021a1ca550b5e0d0c13d921d01de28842ab91f3201655fc59983bb15fa369458c4557906a0d0c5d4855714fa2e1c2d7827b243a20fcc048adf132a2c642ad83af0c6e22ec3758ba68c6f37f44f1455b9df22cca2abc3430b5e09ec077855715be16bc90e883f027a2e1c4ca8df514663d0458c83ef13ca03f47188b3320c604822abc13d23e6402cabf8b3310720eec57e9141163111868e38d58868729541a1883f0b5e602409e8b87106a14fc58c89950aad0d0e2d7813d00821f9406a853f012a156c58c4189870a553421e910d2082390a077ca210b5e062458c8343175a03bc56f8c3710a6035431b87e508c118de2d789f7107d03be0c48343175a214c09385af01aa18dc30487811666367c0774781831261d458c463783122c642d78b87027a60242ab87e5012a156e12c96ac8aaf101c51085af107e48744fb913d1c8a37d4064843b086e10e44ae8563096a4312230cac30129062631b86e90b5e09ec41f8557175a214c31b85af04f620fc2cf921d01aa062423083af1bfa16bc4f1989d075e08947ce839d19a511860c4804f31ba62720c4c5af04f6487441f8a21024e11842ad818912b918de9308637008220fc2ab98848c6f16bc40f80b88687388c58c87fb0b5e09ec41f83430fc6275c46e855b0c12470ca06455b827a5cea2abc6570b3e2d842ab87fb1b4e3fda1a1c55b06862eca2adc81f106a61da2abce07174d0d865b08e1f170d0d0e5b08adf284e01045cb859f0b5e48745b08e07174e1fec3a28baf1b4e265458c42f190b60022168cac108cd0a2e1928e211ed227944f188ed1332167c31b830b16f5005600a8b3a83630d9c6cd813082571454287828b1d9503de43a88e480134844bf0886705a200243028c471b3e0b440048605188e32245928a031702))))) (q (q (q (ReplayFast.packedGroup 6 0x548ca088323086e315c41d87bf146231ec6ad9240853302e4306885f043a03e414c8d9f29d51aae33397bb17ca3724ac0429987d2215406a860d066e09a43338a4d04b233f4028426981aa490440b883f02ea16947e28269158d087607c80b90fba30044e88c810532217c60d885501aa592cad78437043a05d214cc29901f2217c90f8cf2853303e45da82990af7529c97b429981f202e442f8c1b107e2f0442a80d50fba30044e88c8105322f0c5198c3f24820876a75931f07d103e6203885501aa02e4306885f043a096c8e28d9f103a1bac14c86ab01f22f0c61f8b3681f3215405c860d043a367c8e2885f080e035407c8ae7167656842bd40f990aa035420380b910be087412d91c50c1a367c40e86ab05320cdca0887712b3230fc92b89d713b227444ee8a0915a60254481899d1902221c96994c90d763bac45a937501f2145428986310c52299c91c832710e11aae3cb95a915ca15ee62b964a843b02e410e885f0dd615ec30686aa8f0b074c21d89b08ec7101c4eb89e51a9220940a8865d1e411aae7dd98568af7215406a885f05320fe404a86bb1c0a101c30683370ca619f494e8d49234237d415689d713b210ec21c86930d2e1a6c6e6899d14ce238c2bd8051171e3164821901930ad15ee3988af9160617b43b88759096e425438c421d843a02e442f885501aa18345e18b0106261aac32986eb1a920a645e089d90ee226b44019857103a15ec25593250a111aae05c885f0d551afe4ba94248d574014c2b421d8172217c42a80d507f2025435d86ab178628a4580959f166e33fc35f821d0186194c85a8b8a8d77183433397bb1e863ecc37781708d57215406a80b910be101c3068337103e381435586531a924a4c6678697149e18dc59d86eb28111aae06a92350c563e3459d462b880e0c8c21b8259004e28c4bf28a0084b333fc06185cc817301dc13d8b7904b202e230ecb2d2bce156e21b85dc84b3096403b849300ee628212cc07716e6215406a885f006e1efc12c8b2d1f56367a12cc077142a0cdc40f8437158e20ec661980b315905464159067113902e603b80b900ee2ddc0a8885f16fa1dc43758b7a82a301dc5bc815116ee0964249c85f16f9096603b97ad10aa035403b861710be2df404287bf10e6367c21b8b2c82a301dc05cc6fd0163217cc164077817201dcbda80b081d71bd437980d9212d02c605c885501aa18ac0a886f1053209643ee8077016216bc65e8c8901d6180441f8e0f092627445dc8bb720be3aea0a8c2590c5601dc05885af0172215406a827b0d0e20fc2cf86570ab605444ae8cbd191218040ba92412e2a176c8df93d88ab7096431580770162156c30e83b91979156e31582590b5e09ec41f86570b3e02c434389d71c62156ca178bb88c3b02e442a80d50c560964058881f0b5e09ec41f859f00ee195c6fe89e329d6454c0b983ef0df21bdc1ab80c3301e540c884894f18de0cac04a83e7085643ec920860100f5096637482588927195c2d78cc30c3a383c3bf8b69171e124c6e58a328c3b275c4e88e3119024ecc51996368ab73094343446197122cbc57c83f70712379a12cc077016218ac6d3985682a301dc6458ccf216d02663a48af080f717c42f786af014901e60ec810f02a101de05c885f08c202c465e80b100f2013c03b84610b5e207c6668fb1107e548c92f859f0cae033c8e3910880f302e4c2480778172217c03d807908c202c440f85af0172215406a8f8900ee186c6f080990fca20fc8e186aa813302e4230807900f601dc30d88552386181203bc81f017221542d78f890d7602c440f85af0172215406a883f0132167c32b8259199e180431b807680f701e4230862b0de2497a03cc461017201e442f80b126c901e603d84610162207c2d780b910aa03543158de11f120a6403c407b88c216bc05c885501aa01ec12c883f0fca03ac04a88bd046d01ee23080b910aa03542d7885f00f6195c41f87e501d602541fc823680f702c49b2881f017221542d78f8901aa01ec66780b10c0218dc00a44618162207c2d780b910aa03542ad883f0cae118430e885f1bc23e2437486eb0ec62744640964b2b3e3e6454687818e5e2b5a3b1ce152bc91b6642f98568c3b1874315c85f01711876230855b107e1b6430e862a8db302e442a80d53062096230ec4610ab61ba430e462b907e195c40f80b910aa293c06a461d907e02c405c885501aa1a5c30e80511d291876058883f0cae207c05c885501aa18743158e1f149518ae05c885501aa087459b461d9622387c58e44618ab620fc05880b908c2180442f8d9f1fbe02e442f86011b3e61240588a8d159e2b5c3a4901c88c302e4c24835f0ab620fc058885501aa187432b80b910be1184058885501aa2c4458a8e1f0dd22c7230ec6570b3e1f8c4eb89d11c622374640882b1aae195c2cf8adb15ae44f425e90c51f4a10e425a455b8b5e49aa058c5af0162156c935883e8ab7207c05c861710aa02c442f85af0ec602146cf8f890cae156c70a86eb2bc9156e05c885501aa207c2d780b10c2e217c0428d9f0ec6195cabf82590ab63e2430e84370172215430b80b110be16bc042957f01aa207c6cf876304b2195c2ad89d7120627644ce8e310b3e2b4c0678aa50b7a07f424387110dd61db41ae9803110518764e88c8113ae240c41e883b0d26) (ReplayFast.packedGroup 6 0x21445cb416187e220fc5d0839902fe272c4438469064a270468e83470306099c79e82b71ae2246c1e98dc303d2069c05681611186234439c820e84cf0fc41e4883f17420e645cf82bd174a4f8416e8e211de2340c090846908ce39bc171889712f205fc13386a282ff20fc6348ba082430fc41928929124e240c48d834707a6370c17481b3015a05fc09042dd87e20c941cc89e513c627ac481891b110e35c41a383d31b8611a415b846704ca060c16e81a7015a342215ec2bd173d27360028c98857b20fc5d0839910322704002884f1745099e5a489c1000a2e8c133884f057926ee4788314857b20fc5d0839916920c941f889c11a3a0d1c4e58887137e320448d8ba527c21a8423384691b86060c54180ad1fa1099e5a489c1137e00146408ba31de2213c5d24213907e2e8439386f11735084641f8ba115ba36344e08ccf191607f41088407180245dc05342118dfa250c2ea883f17422b746c689c1199e35bc4df8c8113320e942d781fd143a2c5c4dd83ef057a0fdc44888991692234c109821106aa0d6c12d83c5301e34ac3758ba51e0e099c5ce8a97107215743ae49bb8dfa20fc5d08a1d1d5a0afc37488991736234c39a821292ab20fc5d08955131e2bec0258edd076e2e6cb1f89958e4e2e624c7c83f17421d0439a89759732255e3748b9a92ab20fc5d0811323be38fc1d69403037e2bec6918735277a2e6a4a1c83f1742250c4eb88811b1a20645f78add06fe0e8c1cc8b3115f62c5ca479403173607043998b5e9287250c16490df1731253639a8b9a928720fc5d08787092a197c41189d71c6222043938d8d0e822e6c56e8afb12862cc49d9824d107e2e848ef8d67162d250e41f8ba11ac22fba49dc83f0e722e8249cc819137e2a749cb8e9e926b0c8c7f346cf9fd61b3c1f549338d263c6496f8eb091cf57bc3ef48e3843249522d3c7d3102112360e592b087af17242e684a725d201d214ac6710dee0a521e7d46507b10ef65998099167a182c595874510ae2cea1b2c65b06c90c2e5218611077e519480c4203877e290a04cd43d16660c2c5958b3b04060262185c2f100ee2cb43068b3b077a080c5788a43077e25fc39e8b3484072ccc00ac3cf05e201dc596860d10be239c00a820318da31cc36990d884070bc403b8b2d0c1a3224586885516820ef4569881d06fe217c59d88e7166a300c4ee8887299227446408b2f26ea33d453382f100ee2cb442f8b3b0c1a322458688e7166a300c4e88c8110aa2d045978cf505e201dc596860d19122c3420383bd15a6217c59d88e7166a300c4eb890325a628244a3893510aa2d044e88c8126ea2cbc40e837f13ba221c00a84e5125a27644ce88dd12be1dfc10183d7220e1c1c62e8327090e1234844961b00be40cc18585191661080e1788077165a18346448b0d080e0ef4569885f1676239c59a8c0313ae240c9698a0911c621545a089d119024dd459789d9133a082c10188710b4e23b41928291222e45d459c48e78dd20f3e1e78b3305e21834644816d16190ef61e78615077a20721e7cb2d00ee0f3a1dec3bd15e20eec586943d16761cf459a8b33117b1ba436e455f9f66173437780da879f0bc4599400f9a9234c42038d33001e0d3440983270c7618e46fa817f0abe0f3a44dc6132291220e256908e89333a0c5bf4001800e000424c436592d6275c689423d847a10cc1b2480d901a196c32b8a151125203650e8b730cbe224a0d5c467035611ba274c89503ce13a23e0c5ff0f811f564e58887137e32044e08ccf154e2244449883b1c0223243ea47c3a4662dc23e0c4d50dea1bcca584797956e0d6236ec16d05e108a61148fbc8d571bbc51d82291e6a09521b4c5d101860da2348c4ab0c161644343850904460132343c60b253a3eea315c50f0caa18e22d5ca0f04f515eeada8b00879f35244e8892d107a10ec4dc84071526298c46085ab0c760f3c2bd42699a22173413485ce8af74464194815e89f7088c7de44f580261b342f792a320f217342e78c6728750a6673a88671b3e1bac37c82992f9a063c22c80130fae0c64150857b25b24ca4140881109ea13eca7085ce8af71a44a1d90dd2a6a17ba14ccd110b9a173c99e82698a9a1a340ca8c30843b058c37c87d71b921bdc97d8d2125bd05d63068d9f10aa1b74521416d8172183442a80d501f205d45da8a29043a2cdc42f8cff1786030c3bf904b212205b4079869318b24f2210ec0f902ea2ed405c860d1b3e15ea0bac85f0532215406a821d01f202e4306879702ea53ac91a862b0cce09a20bac0b9043a215406a829907f2025437b881f01f21e5c920860d066e1be40ba87c10d2620343e186870d561734260883f037610ac4e6883c8f83215405c860d01f2035414c83f9012a08743cb86f70df205d44418cba82eb0354920817102ea1f02441c337103e329476681750f86173406d92e90376112400981dd313d203637c86f710aa0354203860d066e207c34987c11d9a1f0c2e685c91b924ba40dd84a70856112403a8e790026294c14e876d142d1f0e329929d1a9233c484c47c182aa05c405e883f0b9a169432989cf1a911e5e42a80d507f20254306833707d2481437c8797240259bc0098cf71d9a3fac4c74797a9d648d419184370c5632e43298d5e8533215406a80f9080e02e4306833710be0a646cf957f29d6)) (q (ReplayFast.packedGroup 6 0x2e1c498862b09ca55fc8078d81064e545c261800a92af01dc00488591bbe0bc404585af0dd2255c09d897d0766331c0798f41170d25f603b8979801225d642c82f125e504ee298813a92af1ba403b800910b20bc4bf7495580ee0bc45d4494d804a009c1a6494388fe172487a85d08d0b02fc40f82f1109a3c6442c8817118256bc4f18999125e1b1c345835d01da194c41886850d0605e437d8483090a250ca1d8f5f0af2166c3088d9f264e528c70849438116055400d863b013a16941448b8f171a31345c4493b896e4f649918b8e91e7121c2a948ef812a2d52467d46507b1230606a8bda908b14542878eca8b5339341eb44d986f246bc8c243d98ba20f64256870f2d09119653f83290b510dc637886f50de6435c08c935706f9051e0898f550bea136472f8f4506fa39a40a3837102d63c32157c431150611944608893055e3f6a35bc3ad001a1adc477483fa8ca1c34ac9480d8dde1ba455b9659075a25f23ead07114cd1e5e07394288e3f20cc1f2829d1c991a8e19488748bbb31ac46743ff8efa0ffc75644dd8ca6172471242ed89b6179a0bcc68502f1084e0c980188117022c5cb421194065be20dac1b503723dea045c21117361ba441f8ba1129a022a108c83f17421cb4045cb9f12f2084c5cc808b12ad0586b0e8d968117084c5cc8b9f0d461e5c41f82ed1662022c5d08a1d0e661cd45af8afb0bba05845c289cf134213747db8b1682c3084c5cc86a3107e2e7c1768b31011605845d08f7715ba36344e084dd042234747db8aa5162d17764eb8881132913764e58887137e3204351808b1ade1e5c2d78b4927c20fdc2ee42138d461e5c41f8ba10116287440c89c1137e333c640871f09ba2e940168c9b1aaa365c1098b9c8e3f20fc5d082ed16622e1438f8b9b0f82285a38fc83f0e4e2e82351d03b173d14e66d691670b7614e4247889110ea0ca47ba42ed973e40ec5cf8979086e20fc5d0838d011620644e58887137e303464089c1199e16bc50e8d6f107627b468185dd08121a8c2ea8e65272e2a043ea82ed22b91a8e41f8ba1011616bc1c68b9f1032270466789bf1902272c4438979086e35bc2ee84091a0627b441a8a1d170a3c1c4a18891112625dc47986a300fa44e22eec469104a119c4138087101a2a0a26ec857173d023630783ad195d022e045897516bd022e0458b9b107e2e84046872d173d0f5e26e83d6811b2dcc3058591011a2e642558509131e2bec7dd804b253a1a4417cc79f1f79023641f8ba101161c9c5cd408b907e2e843748b9901160be442e8ba30f2e02343788b9d227e358c6ce8c0107de04d458b44f7882e04d217cc83f148e2e82045cb73011602364c78afa811720fc5d086e9173202345d1885d011502363748b9912762e7c4bc8b31107e05846368b851742287486784f7137e22046408c0d183e20ec58b87b5134a2b7489d88a11592204c11882f9011913de41f8bef1741058641f8ba10f2e206434988450bba292c4aa8ba5149e1c7c5298b9b0dd22e642c8883f13162e140b089c1137e333c640802d13da35544dc8b3115022dcc30592bb14a215cc27b80131cd20df41bb9445038e0dc406d8089078d2a063cb883f17422e1450e8c8d1ade24e252ac4dd2191265641f8ba1139e2652529c83f174225545d286930e4e2e644e786eb137e2e746408e768e3f20fc5d08b5f14a625545d28a4f107e2e843cb8b5f103227046678a55162e300434989bf190227b45988a8115f61bc4374871e94ab25545d28693107e2e843cb8b5f103226fc64089ed1662058452a935d0e962bea540c83f0e962e8252acb5f107e2e84529c7331735293e81d8a4a92ab215c525494d8e722e622f5c3ad19da603c8b045dd949617745d18797107e2e843588ba5108a1a4c2f58b31219e27b44f289e313d622046678887129a101c58b897516be255452a4975907e2e8439f873312e9253641284670eda0c2446cc6d7102117ae3cb883f17421ac45d286930bd637145a445eba73205842f5883f17424e1c1be8afb04a625322f5c6af27320584422883f174217ac2f486d1149e236414f8b99173604643998b5f0b22127c27f46d19bee18d631a83ec8bbb21745254161909205820e6c1d71a0d05862ee830101260734349883f17422e943688a531692115c0b08ef1162e27948ef888114ab363456e4a53907e2e845d286930bba111c598838d085633ea2eec1cd0856211434986b5155a2e9422e85730bba29465cc8a4f907e2e843a0872715f6461c5cd45dd99f2273a12ec4070bba0c8c12e4845908a2e943da8693107e2e8441c89e511021e5c40c45a98b5224c2526c3230885292e41f8ba1173e1cb45cd8a478dd24882507c787112528266368c73216a1acc9514a0390f623324fbccd921911e5e4fb837f107e2e845078a03173208941d2879715b9280e41f8ba1140620fc5d08a0913ee2e5c507837f107e2e8449d8b9f18fe285e39f8b5e941f20fc5d083a315f528261c68b3094070e9456e45818c261604b6649f7907e2e841cc8b1685d70bac89549f3844a1e5a4e7c83f1742273c57d83a31031273e41f8ba1103220fc5d08399071a0e9458b8b3115ba2adcbbd497990ae2e9221ac43514cd230e35a886a857b44c453141e983d20a42133c3b7192905fe31a83e482c30f240bf89c1000a2e8c0b093e1174a) (q (ReplayFast.packedGroup 6 0x1bacc2897dc823f00fc426822d023e00fc225885504aa160c0d0847520fa337c91683ed05f6095c37898928b07112c8458d2b032a48b41be82fb04ae1bc4153422d823e00fc429885501f205e412a86f90dea08b423a8d2b235a065400c4475834210a2116c03f089641f41168cde823f047c37c80f9007e047c37b884d0896215419086f10dd65e8468882691c8e174430890a92336095c7678a60823f00fc225885501f2047c23a8583023211fc8b745838b0654d4017847f26fd160e1f690993126397434c4475807e03e4426844b10aa337c1bb83b5103609a208fc03f10a6112c37a811f06fa609c742920f032646b400c411f807e2134429844b01f208b48f0907d076a344423a8e47023d11d6bb181cb266508b60fb86351d0900fe01f800901f208b423a80ed05da25d2190c6151e050bb68e28a78845b00fc00482f105da11d493080f901da216498f8611045a16a403783210df6250c99398db0d090c8620c8799053a0b64836832088eb00fc00480f901da1ba423a8143148618448fd4475807e002442c80f905da1bac6ef86ed0dd203b417880d521e63c643638b1908ea56bc1d988df238a20744f289f1009e37bc4818dcd10664d3c9838231175212b438c836912760e5c3c04475807e0024374847485db1bbc176447590b2615a176c1f901f200fc00482ed022e0ecc9cf89a285db00fc4bc41758dee536a01fc175103e219c23a817505da03e401f85830bf6367c89245838fba160c4f18ccf24c25c641d78a428b0704f406a8cc5107100fe23a82ed02ea207c07c86f7148e1be44858ecf007e129c813854726c61b1c270858307ca0f9c150953530bd160e224844712f900fe48580f9148e207c37c86f705da05d4528803f0ffa17241348fa70a92150c22484470d8e13844be403f903e05d45238a5112163b3c07c87910df21bdc23a82ed0bf6185436384e1009e00fc2e88feb1a223b341f5844900261da43b38582807f03e430a85fb00e61bdc2a485430b8600fc060881b230a0ddc70c83e310121daa01fc02f007e3b344bec7d70af2004a485c0f9148e207c37c86f702ea0354176808b1496242c5288a7114a618540278a810ba21a340ca81a1018225f41f34a8181f21bdc974950300ea461414e831b0d9e0a1a529c0f9103629c2528c0f9148618441da93252241242e07c8a47103e1e4437b847502ea12c4521931f0c224e7c99282690892111c3eb80130b0e141c408929512160c72525c0f90dee0bb40ba881f210e4d8c925479188ea291c07c86f7103e05d43b6879119ce5c644e88c811496421c51b924a94971bdc06a813d0df220f40b2842b0ec20fb2523c47501f20ebc52180f90dee0bb40ba86f923ea5e8450993cd0d8e13848be8a47007e3dcc3eb851d0b07160c2bc4a4799be285e1ef80c088eb1bac40f817510ce207c0ba80d505da022c07c847517562d845d48a170bf604f45c393351ced285e6cf989c88eb12ac5218611264a02847c0858d24950bb637482ec86c3275c46e90c5170d0bb6378808b01aa05d45278361103e5c644e8892d1902275c481895f01f2285c9cf8a7928460f24176813d10722c645108ba715fa2b7c5c38bab080e082483785a521f61f243e5800f0e0e441c5498a870cb611d4547436d880e2c62176c0f9273e17ec13480f919961124223836d05da191a50bc81f02ea219a1b0c175103e481a0bac0d501f218341b0817510be1ba46648d9f149e022c07c8b1b1802274464086f1142e4c9440e4a1797722edc0188cbd003e60020bac0f90c1a285c6cf885f02ea615a50bc0f902da0d843068cc916350d8637e80f90116035440b8361142e291c525885f171e35ac5908a4f1802274464089a11465293e37887dc9497291c42f98ca948f368407c4a1781f218346cf80d50ff60d84c65877f0dfa03e43068cc90ff6022c40b980109b226863788f5089b328cc4f18ccf18025ff21b0c6fd01f21834900885f07d24c7c9028cf73196013400f413b90a6230207cc361001201dc50b80f9148e2c4a07cca17134204ec37c80f9075e136437591b0948f002403b8a1d82da2dd250bc6f1027526861b0800900ee03e457b83b520162d6c4ab8077132904ee1b08009027601dc11cc85516e904ee07c8361001201dc57b8239131e217c4d08085027660b24d0c0771341255e3a48b7c847303e41b0898f001201dc57b89571626217c11c89a196fa1d245ad49578fca022c1b0800901aa01dc4c78b7116f6217c5be8771282600c21b0c0f90fca022c40f885905e22684bf58b7512ae21345d480d506c202149794957942e1f94426895701a9285e40f82f110b203e437592f292fb03cc215897c934321344d080ed01f21ba48bd86ef2311280e37b876102ca0faa4d0c0f9103e25d24becc85170d03e607c881f05e2268442687e512fa2164b0549cf903e26be1788b7493430ecc3f2808b0de214c4126944f198e478421580f301aa32144ab8b7081f3002403b80f9132b217c5ba40f981f2002403b88df0766263cc168d9f135e612406f498f8012262e03b8b7481f3002403b88df16ea367c00480770c2e217c07c8da7162503e66cf83b33092185c42f80f9009e26ba4bec08b01aa207c07682f120ee1bf465f8f1919862164ad789e3125e279446e8e31103e0bc45d68b1917522eac5ba8a2106c2) (ReplayFast.packedGroup 6 0x6bc03a82031bc61bdc05e41af8df203e414e81af045e391a0d7c0f91d4a1064209829d00e61be437582950de206ba0b1c5511379048e07c86f9045a0a7437b86eb05320f9c17e8123219217241eb919b1d9e03e437c86f1007e0bf437b8321045a0a7409183d71aba13842e6950325d21bac2e4919b0a8e0a643b481630542216c42686c703c615e40e7864682471be437b82fd06420a64116803f0de21da42fd860d02462164076884d01aa443c9459258824703e437c86f70532048c18f80c0824718342fd80f90df208b40b1808b007e1bdc17e832101e6048c0e5884b01aa00fc04c8a8b170d0bf607c829907ce0fbc37c86f7045a058c045829d0ca60684726929d00ea002417e836f0182080c0798cb5109603541b0882686df08b407c829d1c9a0a6437b831e85fb03e437c822d053a393414c83e7034201d437b803f01220bf418fd1f503750bf610e80c0853308b401f86f90de25bb43b486eb0dee058c04582a1053a02640b280bd07c205ac03a89f90026080c4f782fd1c9a4a742a68549001204f42e786110c2a0a6217ec6f90de200fc37b80bd045a0a740b2807504061bac1f089f913de0a840b580132dda1da43b081630116026419085cd1066174430686110012151c09e8299809e13842bc86c710a6206c18f8bad04fa600411b85a523563cea0b1c2a1053a058cb4792df002615bc37b8f30845b03e437c822d052b1bdc0b883ec845b03e437c822d045f1bdc05e83ec845b08bc11685510a861daa116c0f9045e28fc116422f8b9a174430886eb31f908b607c80752b861bc43759321045e06be08f868c81f300fc07c83e3038a1bdc37c8171017a059437581af045e08b44268c0b0d06063c4bd422d81f20f8c37c86f7017a1bac01f81c5035e08bc0b28171045a063c42a868d0a3a4b1c3b5422f8b9a174430898fc845b00fc07c83e30dee1be40b880bd02ca07140d7822d0de21bac1ef822f0ed64b1c03a82d506b6047cae7422d99ce1dac116822f8a5211f42a185d0845b214c0c741098646465207cc6f90dee042407c842b007e1bac378822d0ed20fac14c836f045e3b3c42a85290ade214c14a865305f90dbe01f885b10620bf61908620853308b43b483eb05324c1c418854122dd0a662fd822d0ed20fac08480f9045e3b3c22686c5252a17b2116c6f10dd6042407c842b007e08b442a844f089a004c426885310920a5432983210c421b0c6b6429590aa0a54a8180db18b2188214ac00910aa026406080f3175a37c49e9422d845a00fc0c7822f2d7a393414a8013039252249748c0b2dc60f743b5429585fa50ec609876a845f00fc0c786f10dd6042407c842b023e08bc31085fb08b213d2117c03f01b60c840608255039211d47fc411f823e0022116c6f1021203e4215803f035e116422781c929121fdc06d885f0c41087610181230c2a3bec19042038bf6485a084c6f7007e1be437591f50182072408481af04060a741ee89f884070fac3b592c722f906be3f3911e82131da41f5917d0a8615042e840f9807e01040b1845d01f20bf41f5917d0a424a6a07cc6f9052a00240b18041085600fc0c7845d223e0424325864f0a4e1bac19086f101f2047e0b6923e81f31be414a8163008200fc3648d5d0bf603e2084c04101aa1be414a8009007e194c33392df0dee50ec37883ef00c6209c78a89d10c82320441e813d0bf631642f696ff1c2e03e614c8202807f03e401f80410212372437886710cce08744334109807e03e405f811f075e0ed40d78d110212426496f96c4821300fc05f80f9021208b408f83b5075e06bc6888a13005e0df40fc817108fe42fa0d7c11f075e00fc05f8009045a04241da80f9008203540b1842b088e004c0d78feb17ca284c09e822f215506be05f8009008203547b790b90ca6199c09e81ae845b042408f83af007e02fc00480f9008203540b186bb0dde1ba43768f1302e208b421584472c72004c58c89d122ae42e2116c6ed0dde05c4c49914d2555042608f9325076a0ebc01f80bf01f218446d9806f264e042437786e9203205c468880a1088e3dba084c03f023e03e41d783b50c2236cc037822d23ba2f9437a8109224908b608f83af076a03e4308803f1b6601bc993932502c605c484c844706de191c06090b90b8e47fa08fc0f9148603e466580f9007e33ac084811f0dde1ba43768153103a540c11685c11f7108b601f80f90dde1bb40b88109017e01042e8866f0ce64b7ca3f88670f561c44aff86aa823f00fc05f8009027a03e402080d502c6047c37a86f302e208b421584470c8e42e4117c653035f06bc0b9422dab06624a08fccbb021300fc05f80090082035407c8163263e0ecc7b9811f08564e7c40e8ccb009e18340848867045a331cb1c89d1045e194c96f8b8731ee0c6caf282871c76088c1b98b62845f047c21580f9263e0ecc01f8ccb103a183402080d502c63dcc9cf804f045a331cb1c8981195a07e405f80090212155431385af217205a40b883df0dda250c3ee952703fa08bca418b8906e72ed443b8bb6845f3bb45b18b672d263144383422d86e600bc1419644823f237c1d9803f01f2058c1af944f23660ddcc4981710dda120c11794ad0b5600ba01fc03f0896047c1d988df2cfa0ddc11685c3b12648b42c1c06f032655a2116c03f10a6112c08f944f10aa)))) (q (q (ReplayFast.packedGroup 6 0x3a2c4098acf18462b8a076c0ed103904de3298835016202e401983c92f2e2c7458f8b1b162a28143ac90052d262c4429984c1112204ceb5f8d0e81db0ee40768fb30dde4322076c0b127c633ca05cc13301da02c405c885f224904ce05c80b101da1eca05cc133016203b405c81372b9d04ce05880ed017204dc019811700121f742fd803f238a32244299411026504de08b800910be0fa4272816d00a902e6058813703420bc430080b919122c4a0d0cb75026f00cc03b82f1175601dc17880b1175201dc0048109909a00fc04c87e50116167c06a8109064624c44f18d7c821301dc00482f1035d03b605880ed026e1b6409b810902c621644c741638162503209bc109016200fc09b40ed821202c401f80ed026f32fc9a9800900ee287458940ed9baa04dc084803f077e03b42ab898e826f058c09b419badfe4eea0b1c6092386215442f886f1bc104de09b8609238602c442c940c826f00244c581098dda1bbc0844133807e03542fd809927be2c62084c1090bf600cc09995030b9a04dc03781a12c0504de0999503040601d4b0a81332a06080c03a81372dfe00fc84185fb0b9a194c0588033007e026408b80091bb605b442a885f2f2e066c06a928710e504de09996ff2a0622b402785fb0b9a173c1018109016200cc01f881d267a3dbca3f97cd05ee1c3414083be826704242fd80b1006600fc62c85f1018215cc04492e901b6137c52184ab02864df409980411b66219c185879f09f504ce7dd82550d1a09e40b18228821317ec05886ef017a54d4456945c81631ba4058810900661f744bc40b18dd204dc42c8009016204cc084803f01322e9c5108b1915fa0c8c104838310a6035421b8de4826f02c408492f281631ba401f80b1021204cc09b885f07d2290c76e83be826f04dc045803f10aa035401980b110be0d74178860d0266042440e83bf309a13640284137816200cc33397bb0dea1bcc7dc4133816204cc30681370397022c161904a826f1ba4099810910be32f401980ed016204cc42f885501aa04dc306800912fe0d0c0b2c6530dea295209bc6270266215406a80b110be183401f8109290a1a5c09b897f28f2417c57c873d171d04de099885f021204dc8128af8826f02c40f1813381da0024099813910cd04ce42981090fea2eb208fc13d1c062e1a084c0b1006600fc04c8817238a04240768c890dd20ee4bdc9219001217ec30687dd009e04f408f88c120124d3c139823107de2e1c56f88250716176208fc0b1021203b4644860d24325e9a084c0b1238a00cc01f811f021205940e5811d0dd231b46398e75026604dc9a39535043a61c4723943b0da631920e5c0b10396078e42f87b8839702c401f86e90fb105960588109023e00248e2803f282200cc04c885511121ba43ee971913ae240c58c812301863652091c5fb0406173c258847b1f2d0426374803f0246215406a80330162217c1ae8165182a278c4cc8ccf0116183408f8009238a02643ee8173104a194c1f785cd01863fac0dd8e8d07d610ac14481090eb22c7a0b2c0b100661aec09b41238066436c3748b19007e026408f80090066022c3ee971913ae0c8c84f8b86823f02c48e2803f0066216405f885b022e0d7442681ca816302c403b8009109a02c403b800910b20bc45d687f501aa02c403b800901da0bc43f2811f197e3c640f1411f816201dc004803f013200cc42c835d01da0bc421b883b13ca243cbf797ff2afe03cc62f9054816302c44d740f9909a0022058c995007e02640588b1300662dec40b835d16fa30fc07840b181f22bdc3f2808b007e026464480b116e903e612d80f9162604e45be87490e7a2d6c5bb8239010903e612d803316f600fc04c83370eca1ddcae38e2a81e308e446040b190aa035421b82f100ee180407840338dd600cc178807701f21bc405840f18c3639fc5b840338066002403b80f916e900ce07c87e5109a035401f8099023e03b442c816501e220cc019829513ca243c04586f128d20c8c476859f2c3e4faa078c16501f2048c42680d5007e084437c80ed10b2106c11686f70de2602c92c89e3125e27943f2808b01e2055482e8b7481e3243c01f80f1018203ccbff422d87de059407c884d01aa00fc0768859045a0a563789258845b1f9401f809913d6221c5d68437318a119c1898aef27ca4d7a0b2c81702ca047c076885901f200fc04c8bad163208b4419803315fa511c7d6422d807e026407c87e5011610dc0768b1907020c8c510869d0d3621645d68b7507de4c1c297822d107627944f58903110e3dd4168422d90b208b2108c11f01da216407c87e5011600fc04c865310660fbc983884d0a5e035421b8211045f20ec116c6f11ecd084621b89e513d6240c487888716ea2c6451097ff23aa19641918381056e084423441e38fca330c01f809926be2c62091c84d035e048c07c87e5198600fc04c935f01a906be0768b1882cb2134460412381f21f948e8411f8df2304c5018c0a81f306bc09187b501f21be40f186f70dd6059405e817102d61bc43b387e707ca08b4117885b253a570c08f422f8ca60fbc06a8f19045e1a0c6fa8008845f4c1c346422d82461be40f186f702d61f5c37880bd0dd6173430695ce83c7048c07c8de28397035478c928b107106be09180f90df206bc37b81651bc506be37c812301f2) (ReplayFast.packedGroup 6 0x5456f800900ee47145ba40df802a2b7c03b8b750c2a00cc04a800523c62c62058c015170e2ea45b08b1901621304020808b0b4a00cc04a85db12ba001407c40b9802a0166426898e808f0fdc07c401f90b200240238033012a214c66580151fe20ebc00f404780ee00545ba401f8172026200ac2f100ee215406a8033012a205c00f8431008e0054589805902721ba45be8b770efe268492b405985e201dc42a80d504f62de40458c890c02185c5b88b5b00a3130447d4015808e0bc403b801f142a1b7400a983115b100561788033012a215406a8059124e24341fb8431024e0e5c23384690612014400a8d9f01be261a028c3971e7204a467f40478066025442a80d505e201dc00f8af7008e2c4c02c8927200e124a023c01f05e201dc57b881f0aae2d6c42f8956803f217c00f804700a20bc4019809510aa035430680f11b3e48f47c88099238a50440768cb900b2555c667881f0dd6313a078c01f008e0144306803310aa0424176881d238a02647c8837f01da27d41f440ed85e200ccaab881f10aa035404a8a19162a2b6c746805917f204a470940518c1a3222023c60d003e322400f860d10aa03541788033012a011c08482ed103a471404c8f91247a0dfc02886f11835011e00f860d10aa03541788033012a367c8e280991f2248f4a08804700a3022c87d89e513c6243c02c8c2715a1011e3068033209635e4bdd401f90aa03540198095003e0fe47ef80ed0066025442a80d50862014400f860d02c604ec80e8b6901e2011c0b68cc9013105b680e885501aa1834019809506560e3c07e904b018606c20b1d0e510aa035401980950c1a2b3c40e8cc906fe0264aa6890f13ca1bac9cd413b8c1a332487285d50066025417883f710aa03542188099150a0cac8658929121e1ba481540ed81da0144019885501aa54e409d88bd15dd04ee019809505e2215406a8051003e1afc7ef40ed8c1a332402890e50066025442a80d50862007c04c8a85065604ec5828b8f01da0d7476486e91fd104ee028860d0066025442a80d501320cac8728a8505e20fdc218801f02762be40768cb92c462c0a09dc033012a215406a8099065601448728a8505e20fdc8658f2f213a30e2028c0510276007c1f48033012a0bc442a80d508620fdc0b1808b02da2be46f38b8882db0fdc218869721f649144f5877f110e54220b1c033003e183482586672b025eea028c13b003e0fa4306885501aa00cc582805102da3324a9c413b8c1a33ba00fc01f06fe290a078d01d07422c1200fc60d103a00cc04a82f1003e0fdc0b1401f82760ebc8bc83bb01e22c145dc816d003e114a0b6c033012a0bc41fb8a3110aa035404c8f91171e14dc486890f199e246c49489e521da5d3c52284691aaa43ec29e8187055d058e42a803302760ebc7c88099077603c404a82f101aa05b40b1846082db00cc04a813b075e0264195917901e20bc442a80d5003e42748e9820482c7058c5678aff2a9a4084ba841639bce474c5709105125104ee078885500661812084c2f102da497a078c60d05e225fc374816d28d103b642f86eb07d102e61af8033012a02e40768a84817300cc04a80d506be02e4076c1251fe102e60198095065617ec21e8cb9199e0d7c6ae865310b200240198cdd012902c609e80f8810b2c64002890c80ab1844042403f83e63f62019c03300aa02c44aa4033807e00cc02a807705e22eaa01fc05500ee002401f810880ab00fc4e7803f016203b437e982d006603b4004803f01622dec3f280b910a60354b658eb323d2493201fc0ed01e21ca402a81a1102e04ec02a80b910b200240b1813d006603b437e87dd007e026421b8b611cf25ee41b641a182c603b437e97e701e1058e42f805581e203b437e80b102c60684178816d0e5201520d0c0ed304a03c20a2c1450521058e05898cb01d903c60588ba901da02c40788bc30dfa1834178816d24be1cf46448b0081e3217c0d740ed8162205c07688c12fc6205c07688c110a6205c07688c100822154078884d174e058cc1d8611200a290c255827914e1058e40b80ed118221540b140f1902e03b446080f100ee03e2078c81701e203b605c80ed05e206845c341af81622ea20d0c03f013200cc0768009017e022c05882f1086e21649ff89e30b4a06bc09bc323126103b601f8099086e04dc4f289e313d6240c48788dd199e221c07681a103c6080c1918d490702101c8a090d118ea37ac15b825d0ca6315c11d8ac7041e09642ee8fbe840700cc622928683c700fc04c8437026e279446e80ed034200cc3ee90e503c65ee418541e3807e026421b813713ca237407681a100661f7487280b1009e6374c2b803f006603b43ee80b1013210dc09b89e511ba0684872804f31ba217c5b080b110be4ed20d0c077007e026421b8835017202c43f28a1519863acc5638b132a1e00cc05896cb0fca02e401f97c922b503b601f8099086e03b409bc0b1007e02e4019964b2412217c09e40ed93c6333c03b803f013210dc41a80b1017200cc4118825031a102407687e52d962dcc50a8b7b16e25a4c32d8515232a00d444a40ed93c6333c4128409104606341f78653180226644f28dcd007e026421b80b9026e42cc076860d0c2204f40d0835728ca2e9a0d0c0b9016200fc04c837f0772068480d8af88343237448784371e76)) (q (ReplayFast.packedGroup 6 0x112c020810903ee03c41be410987ca084c1f640f181da4ce45e382ff00261f840048c8681db112c0208091011e03b40e186d103f63d7a076c44b06fa03b49999373038e2ad2076c6e90122023cb8787f281bf00243938bd881af00241bb837d04ae09c4408886a81ab035c06040bf8012230c42540b990fa26a2058c2a1088e327204cc4133175025630980a0810b0e6493c407780122eba02ccb0f1b9e2d5a02ac00910c5011e19590a6806700246d78b90803f40a43b540178082022a00ac759222a1d5a004c0150066025406f8127010a2bf402a801f175a005c5c38047075e0264806890f1252474c004884d00aa011c1d78015003e2eb401980df024e005c5c3900d121e27946d880d5045e34d2023c015010a00cc04a8ff1002a021400f8bad15fa527c3748015010a2bf406f801f175a005c5c3949f00660254020808b0b4a049c58c804d0162165c8cf96c911fd005e00a808515fa007c5d69145010a037c0938017002a2c6457e801f175a00cc04a804701aa401c494892712060014524919f00122e9c0a18ff6808f015404280df024e005c71e83be802f00cc04a8055075e026400a808515fa007c5d6881700ee230400b8ba9008e3cba00bc81700ee230402a801501be049c042804d00b2005c37483af0586048a02cc015102e01dc02c88c080ef00cc04a8055075e026419580151b62021457e801f175a037c1d08077017238844f2890f06ce03cc62f8ff681731bc41ae407797524b04a1a401f80aa037c00a808515fa0e840938a210066025442c800900ee0fdc5ba80b910a6035421880bf1752007c7f883af01320c2c960832b143e42745d38ec9061e11a485287cd03a61e1c65440bf8066025400a808510b2002403b8b750172214c06a843100aa037c57e8127017e5ad458c83bf000a278c07688410d261bcc70e8c5881db00cc04a80ed1206292485e40ed80660254218885900120fdc48e89d707a630043aa86c0817f216409c80088173005442c8009027a02e44f288530066473c04a40b9802a2e1c42c8033012a015406f808515fa049c481890f201a0ebc58c8a49174e1ba400a800900ee2dd406f808515fa0e844818033012a01540938b87121e40341d78b1914922e9cb5a83f7068e030c7ff800513c604f405891ce80ab021400a8033012a02fc05c80d501da2e1c02a8bad10b200247f88077027a04e45ba80f11751015600a8055010a528a02ac015010a2bf402a8ba90fd2005402a8ba9017203540768b87017e00cc04a8859001201dc09e8b7501e33bc452189e516c223746a74055817200540428033012a01545d689651fe1015640e80b9002a021457e87fb00aa1d245b040ed802a021457e8dd516c2332c5ba8077001221647f940b981720054042885301d902fe00a80bf1752021457e87e9002a2164004807716ea02fc0428afd14863f8205fc085002a00cc04a80bf12ca536205fc015010a2bf45d6881d0de202fc004807716ea03b65218ff6817f02fc04585a50e9234b2042c015010a03c40768ccb16ea01dc00481170212167c04586f1017d042600a808501e204240768ccb16ea01dc00481170a62026401980950656216449889e30de2301208bcb7500ee41a40044109909a03b400a8085001201dc6658b7481db03b40048109106a1b2a084c0df024e0ee40198015010a03b40048117233e23fc48c8c0d190221645d6809516320fc4b5a83b3013203547718189261a18cc73540ed802a0ecc042803300ee2dd407688531eb20352076c015006602541dc8b19000a249c48683b301320dfc0788ba701be2eb43bf8d7501da475a078c08501be00540198095102e32fc004807707ee2dd42fd8ccb1b3e32241bf80991b625ad458c8005121a249c65c8d751182214c5d6922f13ae240c1a380ed82523612042c0df024e0054019809501da03c442c800900ee04f45ba808514860424429804f1fba035458c8ef1000a278a042c0f110b200240768015170e00cc04a83b3077202147534109802a2e9c0788859001201dc5ba813d006602541fb8b8701da2ea45108a4310a62d8406a84c1086239e4778924311f603e63c3878913ca278c53588dd12360604b388d4e81e300545c380ed17522eb407881090082022c2d280f9170e00cc04a8077027a2dd498f8b611a9e257466780052ea22c64a388ba68213005443380ed0066005407888170212022c54c80bf0dd64c7c930410981da00cc04a80d5002a10c49ff89e5120603c41d98bad17522e1c06f81271c3e2d8498f919f0e4a2e9c4b8822530cd03c60768015170e037c09380331b62403448789e501e24ffc06a40f181be049c0198015170e403448988f901320104045811f01f103b6076884d01da214c00a8009027a03b45c380410116169406f8127006636444ea8a9a81db00545c380df024e00cc04a80d501da002409e8ef113ca278c4878005201a481c58c40ed802a2e1c06a8033012a10c406f812710b22eb437880bf1a6a022c4f2890f201a0ecc64280f3198d037e06f801515be03b4abf80f110b25fba078c6e9002a037c56f80ed2afe2d8442c9755203903b606f884d002a03b401994ae81db005406f885915be5f247fb40df802a2b7c004807716ea185407680df124e03c40848c410131042657e8033012a474ca6c8bac81e35f249cf812481db) (q (ReplayFast.packedGroup 6 0xb4600493ee854f0024a16429f8012447214cc00928c10a56004953084f700249e54279801247e2138c0091d0d09ae00483c484d300241e3425d80122c1a12bc009146909560048868847300245e6422f80120f0a116c009167908a60048bd2843b0024430421380122192108c00917b108160048b6a8407002431141f980122e420fbc0090c4907ce0048b7e83e3002459141e380122ba20e1c009178906c60048bba835f00245f041a1801204f443241898c7218f40d9925c82ff02248648e390b9d05b60a18c9882c700247ae8bd882872d2c6ff8b18827f169491c413d824a215c37584f282772fbc09ccb350e4e2cda094c84f2e1d0496004972c8247012c30c918e81db002498d83c11679037e3ee9718817f00244354041806e112c02080bf011e037c1be982705f6094c1f283ed0df6064c00d40df817e024c01b844b00821b4417d82ff053e4784999837f01be04642f486b108fe03b426e8c2f176103b600480bf0082024c22586d101be0bfc99986b1175d037e00480bf0082024c22586d105fe4ccc14f82fb051200dc8a688570da61b5c36a94070f523bd406f8bd9172203b4af78b2311ce20949a386f313ae1734b2c8e3123062dfc6ac8ae881db0024020808b172216948f083ad18b6298409c88f322f9037e0048037017e0104049844b0da20bfc999914d10ae501c36a86d30d260bec8f0837f01e6037c1d68c5b14c20fbc07640df801202fc01b80410126112c36882ff2666453442b94070daa1b4c34982fb23c20dfc07980df28660f9c0dd83ef0b9a03b63218ead1e922e4a06fc009017e00dc020809308961b4417f9333229a215c66840bf8082112c05f80df03f603b2078c00917b22f3497c8bba81bf624c078817e817f00dc225804106fa02fc12682453126037c8d686fb0b06006a06fc85708960ddc1d5837d049a0dfc01b80df0fba5c644eb811f9102042640c807681bf2ef406f8bc6817f112c1be8037008202fc3d4811f03ee04241f681c7100a4cca08fc009006e02fc3d48857215e1db4225837706fe0df4020808b106a624c12b8ea302aa1f6c1f29333101e5f1c1f7869326e61b1436483ad06a245f402692c719623e4c71286430c7625ac47e8e3113b620948f340bf88960df40fc82570de61c7486b933325ca15ac05f971d1021045e2c5850281af002466840378896047c1be81171d0a422c17d81250012047c225837d022e3a1484582fb1d460a9c1628123007e0a241bb837f01ae09341d58711017e239c3da80370956545409e412388961bb47a380130fc24ccc2b58810822f112c08f837d022e07dc17d83e13125045e37480090082112c09183ed235a04240c9801b017a04a416b87af0a9e54ec1f7811f06ee0dfc06b85d12f8e0eac08b41298246112c1f6819307de047c1bb837f06fa035c09492db049a0eac13691ad085202fc38880130aee15d424385f5027613ec09ec009281e20644e08ccf20e646a209dc041106a3e4c09c88191382333c4138c071d2e4a1209cc009027504a6004812308960fb40c983ef023e0ddc1bf837d01ae010409481390dd246b4084801b240602f499986c90da61b542e68117822e336a09dcbcd17a6460c4ef8b7e8273112c020809101260424092412988960fb41be804102720424094809320f6095a09cd1ad04d630ca094c00908960df490192af2665048e22583ed0326047c1be80d700821eac091812902720494362801d1cd207c40848711012217d42f784ef09bd04e606b811f0246064c3d5885708960ddc1be8093304e0c0c17a813b10221c442a381390b2613b42f8413b869e405209cc5471e0a164a094c85708960df437781250606453499941258dd2095a091c00903261eac42b83ef08960ddc1be804125b609341d583b104da1c4421484870246049427d862304d104960208835243a3e4c7bc882682471b142f793330bea13bc3f08cc0823f112c020811f0c6a0f9208fc6ef0896010407882ff2666047c42b8122823f0024020844b0dde03c417f82fb30d60f9c1f791e106fe4ccc3498297051203cc06b883510d61b4c36a86b1023e4d3437481bb0fbe338c7c98819138226fc667889f104e177c3e1411f823e1bb4b2c4117903227046678827022e301a08fc00906fe023c079804101164a341e386e921921f7c40c89c1137e333c44f88271e3a1f0a08bc7471e2103c6c4982a700de48b2076d3c1021100de0208819138200dc9428d67163d00de4cc8ccf0082022ca4e8657006e1dc49fd40d78896010407680f12666035c084829f0d6a2ec206bc44b022e0df406b912f3125035e004844b022e0df45ec80d725b6094c9f640d78896045c078933301da004c35a856b023e0f940c980bf0dd21eac06b411f81e24ccc35a80ed002615ac22581171d461ba406b4117889601042e1800901e603c4999869301da2f64225804101261b4417d829723c20dfc08b96032a6a48b40ca90c317264a347a4813f1f662e0208bc0410896024c36882fb23c20dfc14b80f301e24ccc08f842906a2045c091c6ed0232453208fc0f10082112c04986d105f647841bf8297266606740798bb1022f00243498bd90daa1ac46718b931e922e02078c0ed089603c408b811f31260bfc1f6411f808248b403781931cba422a08bc00917b2112c1be92030fc21facb9b40f181da) (ReplayFast.packedGroup 6 0x55e3f386e903ce1f9c3ef82050eda070c0ab87f30775055e11c81c303ce1db403b822d0fce05f442e82110ef61df43ef820504ae1fd447783f7085a1fdc81e82250dda3e14377946503c6013c07684e90152055c1188281063601d44b0817b03f23c84635919682af10b4727890d1222246c4c883d507a61d541468719097e12ec0ab47f78fd2070a3fac1c3040a1fce3bb87e98e6e0972274c42d03ca08ec147808907a60d6448e837f121e393a0f3c23900ee1f9c0be885d042207c418f83c703ce0bc642b88c083cf08b4191877d0dfa095c21b855b19fe379454f81e7121e1ba40e189b11846060c10788d10c8905f63f3822d00ee08e43b6869104520844428867b11820c8489a89e5121e1fa42e484ad2d0a1f9c3b68691042201dc33d823910a223041148321226a2794481822d121e1fa42e484ad13d6221c4f1891b0ee61dd437e81f1078e470481f80c3106607c412b83ef260e11a423382f1069a0c4c0be84e88fd319ec2fb860f03f2078c6d187f111de24840f847e78fca01da3efc0770fbe1f961b6885d0d4d1f7e03b82f90d2248ac10847d99066077c2e847c387e223ba1dfc3bf1ead15369d384a50bfa4e9c8c9854d0c4e52440ca821f01a91ee61ab835b044a09aa3d9c83504a91ebe37786d90acf188c22c86150c1a1bb4295978100ea159c3d4c31b04e91e7e1f783f130a607c23ccc6ef0db250ec7af85d92c2611642688e16828b0b9c0a247678a5e1d9c7b8479187de101c41982108f032a9c8564777844a20fc38846d78c2a1b5a3b7c1710115143628684170ed30d5c1aa980f007d1ade44186b68ecf0a2498383e48ecb0c8c477804104591d863ba877311211d4e37490e68e3b1d74386c50b0c491b7649687528db31bb40b846d78c1a01d201fc3eb287600fa368c08f007e02721dcc417231a33b4c07835706b60eac8de409992421bd430a860d0de601d40b88583013203649a385d90771182654b883a8bb318242ec801282af21d40ab46cd8de61a6408c83b88d971894a68808a8d8f3db44ad95790c451b0e0f8822d078e361a360c6131a191afe37a86f302e2624c8a686228d7b105c85846bb8be2046423f84fe8d7307c41bf830b072a042c12e46b5925e1ad428a86388d6b24bc498905d06620572356c6531062601a355c6f90aed1aa67448f4f16091a9e11c82290ede06c234cc6f50de60eb4b2c8cc701d51a4611c877104511a3e5c9821108be2e0233bcb190cee215c590468d8fba43b233bc6770d0a2c6a343c74516211a16374866c8cef1ce40f846758d6218d461998e5002519ce7808b1c8ce3211431f42f991361a4417c86868cdf24bca528931065e21140c4466da8321182335c81903e119a619b839f09d6001457546678b3e42ec8a9438997d608b41c4825c81d71ba407546518dea0de41ba92eb03921ba4379934700265ec41ab844729de19443d094168ca30eac37886e929de4adc03a87b1083e04d2327c5ff273249f40094301a3be0c0471f464d83b617ec373464ba7323dda324c9d12395026e34b809a8313204c0c446478b3e4422270c4e11f8d190ea3381b08c8326942c0463d8dda203231ac6af1ec1189e313868c8c67189c366462b8c4e1a3a00cc6270031006e313801a8a53189c294452d8c4e14b20bbc62702ed022e327808a8c4b192404546238c96022a310d4f3011505c60b8808a82cf059c04545238a46022a30dc66f0115185e339808a8c2b19dc045416982d2022a0b7c16f01151846338808a8a3f147c045460d8cea022a304c6bd0115181e356808a8c0b1aa404546018d4e022a2fdc66d011517a6335808a8bbf19a404545dd8cce022a292c5250115176635c808a8a37146c04545278a4e022a290c5210115170e3fd81ae8137169404d45c18c0e39521c3c387149900a60148d1e850b184c142459ba5ae166a1c9c393036116aea0288c081eb182c07a43d9922a0f622ccc59f0c5515c6012857081431ba405040fb938a13fa001c00301f5143620b850c8b2f0eb463f4027804e350a2c9c0291a150aa630c82a88b0701cca3f400b8052002a2bbd399287d15ce2fc92b88adf1ba451645698f8245aa2acc3b713e5155e2ac82568aa337b411445498d0641aa2a1cf3f11810fce1f9822c8a6311540f94503a6a201da27ed51b00ed13d6b7081c289db5d1c10844ebade223ba270d5291181137698c823889b33bf4460449997d207ca230cbed03e101e6025861900f21182249d15f02151186126804b08c1114e025845288fb19340454461998e114c5178e7c88b31944045437b848a0dea229c24d1a7e0a0c4838e6c87f33ddc9cc824907f1113e3998b108217461c374848302151136592839904210c162ba92030ff20c141be444b8bea15a465184de87f3044c1d8837887d308a40e183e38e62097206ad6ff01a90f7e11d8a76801300247e143dd801212621e3c00924e90f160048f2887870024a8043c180121f7a1dfc0090b310eee00484ea8773002491843b580122fea1c8c00907210ece00491b8875f002495a438f8012438a1c5c00918790e0e00492c28703002427e40b3801202ca1b9c0090c850dbe00493d086db0024a664361801249221aec0092e550d0e004978686430024ac8431f801257ba187c0092c2d0c2e004942085fb00245f142f18012517a176c0092715)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0c6b7833306623c8443684c31a1e0984131846687c323040fc821104ae0f8417c81f30b3a1b6c47783af08621ad4330944909863c84199833110d91b6e0fc8fb7063e3b5c37786ed09fd0f860fc8211040a130435a88ef0dde1bb410281f907c213fa35ace2113ca278c6e680051a1e07c4118977b0dde599227fc1710c450db60be86e906d90a5e03b885d052d13a62cf84311086278c49785990d6912462cf8257125e1ad482e88ef02aa0faa14bc07706da1ba4369812506da230414b80930122055c03b81c300121b6c36f84ff0922177427486ef0aed124603b823902ae0a5c09281c311821b6c36f84ff040a08443bd877d0aaa024c12b81f30a2238c446e8dcd0dba167c476879103f21f9c248864b03c51f9e0f68e911a1d1e4634b95ba8dbb095c11c82970aaa049446082110efa1dec0e181f30a2238c43298009075e0db40ab80770bbe0f7c3c882111182095c0f8831f071e468421c843b114e22747fd8f2089ff08e40e1812511820024108877b0efa0db403b82970b121554329815704ae1db417c81f3075e144471886dd0bbe0f7c3c881f1063e0e3c8d0842b08764b4427f8439114e458c6ac81e289ff155404982570eda09740ff971d114e2274408859d1e4215d40688d3b09fd1e46329822708261e64149947b03f2121c061859d0b791b7632983af03e6155404983070b3e23b436e8fb7063a20442ba850709fe01342548781875a507236ec211118249440f8831f1a920ca4193838f2342276434e8439133a05141da85150eb914464eb89e50f01139e2cf8e311b9a23b424885b703da139c68744e9840a07e41f0c5a514661a5cab0429780ee1b4c03b829705e10c5e7628abe860f01cc037862a852f0f84288877302fa08440fc81f30ca6055c03b82390dba177c1ef82971a92209c66e81f107de23bc113836128f60d546ee9098852f055c11c82110dba0c1c34f86a1106a275c718829709d20eba14bc25706c242640b7801305b60a5c44e8df71e4245f47fd81f0860f084441a924311de0d8484c816f00260a5c18b8df707de0e3c3da800904a60c1a36ec59d04ae1a5c92188ef06c21e440f886dd07de102c79088bf0fca27944f188dd125e4f0c31d8931016e057c0d291550026078c17d83ad2a920d5a3f2c9b91c5d1b7634b8e730dba209a3c8c697080e352473986dd8dba27423b9c17d06d9144603b851110ba0db2288c15700ee516c36d85ee87c3055c03b85dd0cf60db41f085f70903516c2f743e185f20f840fc820510ae230434b883913ca23746c184ba87c31ba400482f087bf177c2fd807483cf141c2ba918e82b705bc1f340f78b461684312850b0eba42540f580f682af01dc3f2822d02b607c419183c70902005c19082391182055c0f9807704ae1db437e83df042217a442e879104523d4489a87750ee63b244f289031efe3dd40f343df83e20c8c12b877d0ef60c7c54f855b19fe240c7bf848b01a22ff20adc481002e0c8411c88c102b6055c0f9822d00ee095c3b687df06da08441f086530bbe17ec8be8075044e1ba41ad835503860024061837f23421f9c20588131e420f7c76443e18eda01dc0ad84810fbe0db400b8211064208e4460815703e6095c1f0859d03f218043748623038642b44f18ccf1ade3c8453b84a383ca1b621f0c76d00ee056c24087df04221a441b683e10a22030c1ad8a95044e1fcc01f43e184721db403b815b09021f7c108877d0d220db400b832111820f240ab81f3045a095c1f7917d0b1e0f8425186e90dde154c3fa81c30012147ca2491a102e20cb433083ed0c463c8468287fd91c20b6c14844a38a82128c3fb808a87c345f42c7801711820a241f087f50a82022a3fac2390dd2154c0e180090a16596c85645118eda01dc0ad84810fbe08441b68017064208e4460815703e608b412b85110cc219143fa82890dd2070c0049449215a00d44f1847113321fdc3ae850b01151fde37781708feb005c19088c1045a095c1f586ef02e211c401a9449097514463b6807702b612043ef82110d220db43f3851107d61bbc3f9c16902e201d428f858f0946154a288c76d00ee056c24087df06da0a243748481002e084419082391182055c0f9822d04ae14423f3c76d00ee056c24087df04221a4400b836d064208e4460815703e608b412b82c5044e0b6437482890a23070c0049449215a4684196832f13ca278c2058e3113323c842de875d128a21b428885168fbf17a4490448182b6055c0f9822d00ee08e43b6859f090208443ef86a7045221444608321226a279471887e703e2248432986810cfe089c61a947a8fcf44d42cf965e8fbf12040be8210858b0b1418b93448cdf124410244bb8dd2070a240c48111821f7425d84e98dd2002225dc48102ae07cc32b859f02b60f2411c88c10efa08b412b8321234220ec20589e31e4222fc3374481824a1a42216c48120010a36349862282b324744f2815883cf122c5fe417d90ba01da0adc07702fa1f920acc3d507a6056c0ac8755051a2244421869b113905f611688ef0776055c0f9807702fa1ba442e885704220fdc11c81c3085a230400490ad1a82199c4f289e30ca60d0c48d860107aa0554311417d845a23bc21683bb02ae07cc03b82390eda1a44114821110a2230489a89e513c6246c1ee83430bd218044198f870c45) (ReplayFast.packedGroup 6 0x2304251cbd707d31cb45e443b384aa005c34286c50c4e4b6c0398ecf01da580c91e8ff5052f5cdc1084291873617e437788ad0dda540c2f79465017a030c2558f4d0eda000427d8711253a11d40fe825514561a14b0186c525b648f464f4157a732137c2ca91730025000603b80010d4e1a44108815703e61ba40e18229245609820ddc4c310d9055e3b6807702ae00043538691042208e41148775037607e4148829710a223040e187b704ae0fa41b088ef09460ecc41943e98eda01dc00086a70d22084411c822903760a5c42888c103861edc1f485e910660ecc477930704c206f6254858b0aa6142c28f84bb05121d74377899d09fe279c0de44bb8fee0fb21d9c1c30f6e07e42ce8e2113c63cb439781f1076608121f4c76d00ee00043538691042208e41148775037607e42ce8291052e214446081c30f6e1a5c51989e513c6237449795bb040a0fa441984bb11de3cb40f883b38766003225dd3070952162c2a986ed0a590fa612b86530cfe13a482e88ef02aa414214bc0010dd21a9a148c0010d4e1ba400083e911823d4411c81bb052e08a43538691042201dc0e1868b097616140fc859d0522194c2f486d30d2e28cc4f289e311ba24bc31c850b297615e2148c8ef0b3a1dd412b876d1066248498381f1095262dc285851b0d2e28cc79b89e3064e0ca449789990c7218fc3ae86590ec222fc470815f00fa0a4225dc1c300020fa44608f5103760a5c0fc859d04521a4410886a70eda12ec71089e31e5a07c4b4283b389520eca25dc23900020fa44608f51037607e411487750d22084403b82570947194c2f4869709d10fa60008691013e0842178c5e90c4906ee00086a702ae01dc0dd86af05e2584a1f0c0cf1da50db63a4820485e308a426d84d103860986397820483770004353815700ee06ec13082f10dd20292178c4d50bfe516c900837d002609241f4426182ae00043538261052f000406686a68377000403b81570d22084411c86a70376033400086a702ae098603b85ff28b617c20ddc85106c223bc21588c1045212dc06684d5099a070c8568731100227944f5825d1b9a221c377879f1a1e046423382312e89033611482050e5e12ea000c15700ee1db414b836d0ee600040dd81e503e6215c06641e59eee0be42fb90b524023ecc2f6928909be162437340cd86da2304004876d00ee055c14b877310ba000411c82110efa06ec7bb81e30ef6070c06682f11b9a079413084bf1a1d098612b84a3133a0d7c1f08e2113d6221c13084bf896e584a251c9d913ce2a9c41d43e18c4a142c12b83e10eba23a447282e503d6226463e8081047e102c1d0878483cb08e40ab829706da070c3b9876d00ee217410880010efa06ec7bb81e31182002406682f11b9a095c0f289e313d6333c4cc88871ade3c8447084a31a1e09841f044a3896e12fc2f685ff04090f8684a871c84c30fdc21886b504c2097217dc07f0ac21574687875d212a07ac1fb8431047e09861d0826108cd079611c883b107210ac2b08d0f04620792178c77b0efa095c4cd89d713ca14446b78e21107201fc2ae8f2111de1d7447082910946188a066c8c11eee078c108877b0efa095c06682f113ca419c28842f18b3e3ddc0f182571c62373447682f1240217b43f3801309a219ba178c65704ae17fc2738204819b0844460877b0efa095c16d82f10d3a1a6c288889d1c623c84066914e85e3084432b83af088e167c4608e7713c64f0c17d81e5a8b60df20ddc85d0422070c11c86930d624e6430088c1001239dc4f181bb03e6167c32b83af088e4f0c17982ff11b106ee35782f90bee42d42e48fb31982009e37794e0800301dc0ab836d0ee6079400081f305e207e40e182f9040a1304349885d042208e40048e7713ca237439b825d28e21bbc35a86ed11de360c2f1860502e203cc1b081bb0181000609288c103f201dc0ab836d0ee6217410881e50d2608e437e81c304ae002473b89e513c6237466795bb1ade191401386d50001009e4b487fb0e9d00060fc81c31cee279446e95bb040a164436d901111de096c73b89e511ba56ec10289e3199e35bc481859d1e6e1dec3be86fd06be095c07d850709520134093800109861e040f8831f072a0c9c2b88329004e0d32000ce7713c6333c6b78f21115e279446e95bb0b3a3cdc2f28001016a10ec08141e586da08e403b8157052e1dcc42e81c306be215c460800907c2097413181e503e5098e17c823483cb09740e181e5046b1cdc10241e58422230412e86db11de07e43bd877d0dfa070c12b84e50b2208d425b84c3098a03ec2888487093e38c413190ad13c6333c6b7864503ca21d437780a883cb16740f284ff0cae16da131c8ef118208443bd877d04ae10e421d8aa7113a27447908c8104c628cc0f284fe846b095c0e182110efa1dec0fc88c10f22167468782350fe6144436e83428fe7230412b82110efa1dec3c88d0f046a167434f8f370dbb1b740004791932237344f38d390a211b76460843b08721674108877d04ae098c7908fa31139098e460843b042219842058d6f1ce60e3c4ec869f133a18940a2963c80031dec3be90ad13ca278c4f58e311b9a333c4438d0f1ade098413182351e4244b423388a3104202bc00085bc8db707e40e1825707ee10c471089e513c627ac6e68ccf110e1cdc10282f903e6)) (q (ReplayFast.packedGroup 6 0x1284b2c80c1033205241378940861f014403883a315f9023625385ca80e31b7442e8071011a269406b407180a20e94028885d15ce05dc038807301ea1d1456b4191874a2b9c39c8ae082ef014436e837f001a42c41ab835501d201d4110966c82a703a43d140518dba06441bf815301e6014474090b105a605dc71a837882ef014407386dd21623a041698e4d1cc607e420f800d0d7a049c0c8815301e60d7c19b825b2d9a085c1d485d1122e128445780a90182040c0d28177002e0c3a028c6dd06fe078c1d0825d2eee0144006807501d20d5a028c37f0dba078c1d0825d2eee393423f83570ebe173420b88ef00a2005c4288359040511fe038837f0dba078c1d0825d2eee39340c8815301e611fc2d686b701ea20cc03885450f46152c12a83770906211a35bc6dd03c60e8412e819102a603cc69381c30aff06c4242c729040911fe36e81e307420974bbb8e4d0322054c079837f08fe12142e28c4313ed11fe20b81df06fe1b740f183a104ba06440a997771b5201c40798377120e11fc0278286890b1b740f183a104ba5ddc726837f0b9206440a980f306f2091404484850aa61b8403b447f81ea01da028c3a104ba1b740c888c1086201440fc874f08fd014646082050dba06440a980f30742097469381c300a20c3a0c8c6b703c60e84a38825c82a71b740a9819104ba0e840f18e8101ce42c430982d3001a39346df419186fe1b740a9809f11825ddc72696cd0ebe03a407a80750a9207e42bf80890322147c82682548ebf0d5c2e884a70019054e0a9871d909e0e2a2bfc2451345054e36e837f0e3a07e43a7847f04ba15bc0a983a10226078a23fc6110dba0dfc9d4804f08fe105c006875f0ba215fc81384a1023218941bc82490bb11d7e0ef86cb0e92147c044447f86fe0d5c2d6883301d211fc3d185c90bee09523a7c6dd06fe0d6407480e703c6013c1d0825d2eee39343a7841713fe2a241aa96e30b5a424c368801a8e9f1b741ac80e703c60e8412e80e906fe1d3c1aa9769042e01d43af89f68e9f1b741ac80e703c60e8412e837f001a077c3a785c90ebf17dc03b4749848a1d248d9474f8b8a12844fb8a69048a1d261bc827d03920bdc22d435986fe0d641ab82d3082e003420f8e4d1cc617342e881e309420e8412e857f14d20464403817701811c7646086dd06fe0c3c0c8c5d51e823214215843111de105c35e83e7231a0d5c1aa802f032246f40108d272dc60022187c8c10baa06c41bf86110e3a03a407381e307420974187885d04521d2447786cb0862142cb6882392dc61484006474981d2184420b96a70fbe16b403a854509424df4312430f81ce1844101830f204e1b2c04596a712da248238ec6110b9a174481386250daa01da36ec0ed1bd229940768de900ed1b6e53280768d6b1ca40e146a79dde30045ee468b97ae23043a28b6e837306e46b9468587de4c1c23384690a5e15060ea8ac0886b10d47f5808b0c4615049be44358b9a174436a85410c4910ce21984348cff3f4c5d3466f812243e2323c7ad0c8d19a663693a30fda3e52323c0751c9a17340ce883282571d4400082570eae04ac3ac401583e6167c3a8800104ae23ac476924f133a25ac2208759002a196452f43d5ad6e0f545a3463f8c225b8c74e81910c5f409c2e845e5840a1d0c0d845e38cae2fdc32345ada62a02222cac6f90dee2b122c4c91b1ea6196c2d6862f112a21d414783da8af3195c68d45718dee1be40b8452d800a4992292c6eb00c513ae76e81ae89d31a4c312413f827e07e2273c10d23ca17ba26dc10101fe0ed2262c04b23b112fe02585850c323af47878e98897701d40b48622877b14941c2c6050c490a5e2908624852305a404540bd8e621cb412e40958bba389a031c06320ea48ac3748291012a233c05e8a2b03e208761cb81e2817b018c83a86ef23de1bb49748cd710660fbc255871103fa233c061922b017a323c58c40bd80c648ac03b4063870a018c14b8e270439018e3748291070a0a5c25f83bd2032030c37786ed017a018c26d929d09f60b2c16b876d07d613141c286e917aa2f0c59084bb286d13163748291070a0a5c25f84c52dbd136e1c28297043913163748291070a0a5c25f872d09b512fe32982390452084446081f900ee3a3c34b85dc80c70dfc37786ed077a4064a8180bd0dd20a440508653070a025493b8379049209bc7de876d00c63a8c1f584c5138212fa262cccf0cd2208c59244bf88c2354c25f8ae2877b0e1414b860b04390e162558fc928ca1744965953a852f005c3748291052e0e141de84db098a16944da44db8dd22f045e1881913822ea46678e711c4d13161de83850cee24d4953804109763f9a1dec6e9052219dc04a8297002e08e40e1822903c607e42d283bd008208b419180fd126223b44ae875f1e390ef6374829103f216940e184bb21760bb21c2c6e9052219dc04a8297002e13142d284db03c60e141de804109d65e7417644db8cee0e7ca7f8ae515ce01043b884eb2f3a472a262c1f9073e2b6a25fc39f226d0256374804b01290ef6255822d077a0d2ca7f44bb864a454447743b3967e01045ab42918bf21bbc45686ed2a0617bc349839b28ca12ac7a68653052252dc41c89e3199e527414b4291873617e437788ad0dda540c2f780bd09560d2ca328f4d01862d4414883b3196e) (q (ReplayFast.packedGroup 6 0x286019860b004205f41488063009a0282148d727137e32042d6940482fb19ec2e4903f02af3fac101403390ba19ec01080330642230414891990bee05f47f5847f02ae1bac0f881e3045a315c21a4157804207c41f783f102ae23ba23fc5c9018600840f8822903c608b412b83c708fe20cc1f7819d18ae1b0c8d3882b1a06347425889270d0a3962148c02103e208b411481e303f21fc448789e5226a0a4411c403380660a46375838a806700cc010838b052246642fb8543033a410c9dd45438cf620cc010867b071600cc14885f71f664664027822f19ae4ba455e86a911c63c2221ac5f72c964bd431a86932071055e33d85f70b9212b47d99051031e1ba4a1d8156852300841e38819137e32042d6868a806700cc3758021078e05f440c89bf181a320433d829103be054c77286930c460f563128feb0c5d0a460198021078e05f440c89bf181a320433d96e30522054c77286930c4618fc3124291852205a48138287a6fa188a019c021078e05f440c89c1123626fc33d828707de077c7c8822b02aa0f547c88c81181a054c29b913500650e4e10185d0850f0e2c010804f045e19ec41984350f4e08ac7f5896d0ba21b54252870f0c4a14ac0498f4b050e1aa2115c62304064df20efc67b086a4c1a0bec67b233218040bccfeb0c4500ce58f8ae516722f4407e95a92da90086010800d0d06077c0bc808d0e3a00ca0bcc021072600cc42781df0456014606b8f9f035d00ce2a181790042003411584170066014440c89bf190215240be454382f20084006822b094e1a0c20b803300a2174436585210a3e022437a85cb10311506a958bb289e70b8c453441d97ae10c45a94383852a10c41c143d988ce074c23443cd95b643ec57641d383a615021d4c543177d054e576815316810e4e0108417001a00cc02881790456152435b422b82f200840ef859a83331b1c2e6417980420ea442e841c82a72d646d18b948043054c3cb802101ce0f6401986f125dd054e0198153122a00840bc86f11c9a5da4977417982a62454726854700421be437b808882a7054c42880211d3a13cc019415380425b8c07488330f1e0e4c0a9402180660084427819910a219fa010c1530066014401080e72162184c0bc8797236a06648de822b0c22393410d85cf093a0f343af96ff18e64bba3afc4d9192e0c3a1e6c42b231a3e42115c0212d9a054a010c153004205e40cc822b0c2239341e685f90b9e12741ad85470436046463185ef018213440e38632879b08ac308865302a600840bc803300a22ecc40c8771138226fc4978c81061e1bec5c388370b4a18ec63783cd16951ade35b88188df728cc5c346dd8e4e2efa115c15300420e4c0cc8833134e1b741ad8357075608aa36ec5cd0ba21274277835b06ae09ac10b826d0e461bea1c9c17904a9080e0458f6d0c4505e633d860b0b9900860198153033203a4101854900ea0084bb482c325dd00860a986dd0332080c3af8255006600845d982c32a96279444083930e4e36345714021a33a03a42a480750bf205e4010906d011213342b9858700263aac2f645cb937e32042e5470985365cc404e8018840700cc02886dd0ebe18445d98203006606643af87091c9a5da40bc80890de64bba3b8c9c1137e24bc6408b870b4a0c3c34b842b159a18ea3afc0e90dba1d3e12a87a310651c2601997270dba26fc60691f70dba1d3c0bc80890de61c223a7c9bf181a03a403891f68e1326fc6408b3317562ecc6be8ba880e301c449046dd82a648ac42e82c3035d1b1e36586c70b911af637a81ae8d6f26fc60691f6832f065c5d345cb97663314a97417d82fa2eca2a3c35b0436151a0a9c1530cf624542cdc3cf0065151e1ad82210785054e0a9884f083b06641c5426f8a8e166a101cc9702fb54ac18741539066054c384817c82a720cc13790b1083a080c0a982548a47148c5c68b8f13f62d1a291c69721f63bc4a5f803116a50e1629183848b5b152c250426f84de1076419885d083a0e2a29bc53716a5152e34b92f489432e345978b8f090710dc89a441d9dbe0f62187d0fb170d09be1878199106609543d180e9040600cc137985a8407080c2e6430f861e4eac20e85f70b9220cc23fca3708f63ea220ed19901d24c3a1e7cba70e7e2d821b6d341177d0c3e0198199106609540be87a109621bccc2d417d8ba2172407485f700e10236073808c806700cc33d8076806701dc019817d061e107420f80f5006601dc0be830f03be0e2a187c229061e06c41c5860b14aa1cf412e82172a4d0d664fb8074861f08a4c29922b06da0972019c0771bd200cc03b867b061e182c52a83590753107420f80f486b35b8c074835b06ae085c135430f83c600cc03b88510642230433d8199045a0c3c07496e3082e00341ac81f901fa321429086ca86b317dc37c89f6861f2144460867b233207e407e8c85207e174436a90270c49027e37b91f506b500ce019809f118100ce11c8199036208b421b817d045244d4b6889e5121e23741878de90cf6142c11681e306b207e4450881300661a4c34b862486b308a40d88725038628241c5430f82fa1eca137c0e70ba21bcc51b41df87b2105c0ef83ce833324544674177874a2b820a4c3a515ad01c63d1825480a301440a480711dd105260bb868300e21b741bf8e8101ce42c418782170ba2) (ReplayFast.packedGroup 6 0x1f42187c5e910650bc64cc83dd1dd60b1e28582a2854f19649d642a38c020bc214cc48905210a5666b882f02d20f9a146c6e9071508564df8c811aaa28c45908c0d13822cec7f18323070e529407f921b1db503361c5821501990a1e55081e2842b0e2c374917083f70a9c3ef40e58ada11f2037d6c1301e424a013cbb7177e2ee42418b348043009c010807680d72d3c39a8af280430394010884f0dd2009c27e402181ca009c010806f0f3601ac14684ab1f7a1f6483a93f480d707ec072806f0f360854010802714560a1c14684ab11363ef437686ef052a20644e089bf1a3a320460683691c9a41d44188b87058e09a480a83eb085601aca9a90fb06f261a214ac8ad0a920e6c51d86ce85230c9c351428d842a009c281428783f60394037879b0042009c515861110660fbc98384ad0ba2030c64781fd1f09085637480e483f700840138b1882af5b245a940e5804e01dc01380e5109e19fa072c0271766009c03b8021004e0a1c072815703f628ac6e28b4a83f71a4c636985a82af00840138a2b01ca20644df8c81042a00840138a2b1032270407289bf1902246c30880270042055c2a0883c82af1a4c58c8b4b0c4610c4b5840e5804e2ecc013807702ae03940108027050e2e9c14681fb13ca243c3938ba90dea31cc37980f302325ffa0fdc6930a924c1c2fc8027107a62ac21583e51d5607ec31984d10ad61aea146c027174e0a1c0ab8c6d30a9055e0728021004e28ac14384e5103227044df8c8102ae0c3a003c00708ee2a1a0abcc810df60bbc41b889f125e28845c38b191056169474d907f153a298c49e81570de211945d4415785de0f245d58cc514fa1bd426386f30152145454340e5850e009c0108611052a039414685f91e9a055c2e6428d804e0a1c0108a2b051a20644df8c810521039630986c10b9a4c1c072874e852b184412a878f052a20ca148c611004e20f441c842b052233147b3878f0e3e0a560cc930685231bc435f428d8c220084349862302d21d3c20c9307094e24ca137c6f504dd0a1e0138077004e0f3a137c3710de6111c224811926b617d210ac541061d077e64b830f0df620dcc5541998a4215c40454179848e1c8a0a0c2030b9101be12a802790a22174013403384920a02013c03300de17dc0138113028248ac9dd402780de466433d85f70b9200cc9009289028248ac7d9826f0dce1abc37484df004d050603780330bee19ec2e4838b093a050435e8118828331cc0d740938762114a037c67b0066024c3058021207e172424e806f028223bc14c88c103e207e419283f1086205e407280db00960ec407a82150e9105e60f880c303c63fac1cb834711fe320487d828d10790506049860b207e00cc915802100de50140a08cb3035d0506010814102f205f637881ae82f3148c4f2888118d209ea0a0d03f00423fac33d817d0c461bc4349904913ca220480f406f8cf6182c2e4849d094e40fc915930700de066407280db0522191c14387090b0a181431286e7085a0504283406f8b92129c0378feb0521024e01082951182077c06688ef086200840f8832503f219ec049860f1b8e172481391950d95024e01088ef086207c419281f9232a00840bc809302f9077e0fc82291182081433d838b0dd2070c1728e1f03bd0a561c586eb05460e2c01086e9052a0f541c1964a85470e2c33d82a305cb183c2af42a380660e2c374867b0042077c17287951d3a1064983841b095a4acc15185d085cb0b941eac9e5110231a491142e5852a52dc5198b5d0e8a2e3a0efc67b03be3a74419822b054f05a466b428790662acc6fb41798cf600841438e59233617449be8178850f19ec15390270c7e0a1a153c6cb26861892151c67b0dc61b8436a883308364c1c7f585c520863b34c5b851d002611240e740938cf6008436a83d5045500ce428885d054600cc33d80931f5e13aa049c093054600cc307867b1b8e172424e82a68127008404981f1045a0c8c0fc822911820c8415180330c1e0f1c33d82391ea244d476489e5121e30b407f8fbb047244d44f1921b1332095c0d8873d189a0b940f587252505024e151809324565012165c739177d024e15180330c1e19ec91580930332183c33d80211b8e1b042e480e500ea1274b7182d301b6392c0d7919101ad0666360882d2611024e019860f00420f1c33d80930332325c291409380420a8c019860f078e19ec6e386c10b9203949838647093a20cc16580db10324d1438489bf0126320437a895b09d222d2151c85d054510d68ca8b1487f71804814862487533e649ee42a78df2036a151c0330c1e19ec2af838a8143325c2d6403390ba00cc3058021078e19ec050822d064223040f1822903e20ea40fc91991fd60a8c03788ef07e2315c7728f650d2631b40e142a39f5e152414882a32fea0a9a1d4c1f10646078c305867b114224344878d1d13ca44d411c903f018601bc3e18346814300cc30580210cf602848cc8faf01863fac21a806f1f220fec4f2847f07510fee487827b07e606bc1fd96d488ff3b943498c6d035d10d60108faf0a920f1ca02827b052248f47c882a70546295c4f242a3a5ea5204b254291a60e191c84d88328143028437580212e4e26fc60680a10066182c33d82910a6e1ce4ae442918b9a01be7f5806f033a10648ee85a880df5b8c151806f0b51)))) (q (q (ReplayFast.packedGroup 6 0x278c4f38f37125e26644d683270b323bac3ac87c70a2a085207fc101061e278c66b899902d239843ac40e383da0f8a01dc007003a005437491db06fe105c0f6835706aa59b4071803f043e1b4401d801b03f5001e00e8015000e03fc37581d2852b3cb40f841d3918223bc218802103e607e42ce822904ae000411c8f51226a27944f189eb1332221c37481c30eb21cc4796834304ba07c41e5855930a6119c23481e3001a3e8c29781d281ff005437583c90042001c0f981f90b3a08a44608257003a005406684e5000208e47a886e9038603fc34b8a330e623cdc4f189e704ba24bc4cc89ad03da166477587590f8e07c428a81ef042b0ca44368879129223a40dec57d18aa200a07fc239004208a437481c3000207e40f986fd103e04044f289e313d638c41a18999110e3bac398825d03da07c42ce825709ca3e8c6298ce11b2616ec0f18533018603441a0861922c62aec0e8831108dd001e003821481430b744e0883d1c42347448d8a72800f00543758015000e028440c89bf19021ba4b25872d2989028620e8819137e3204374964a800f005406680a101fe06f427283c9000e1ba498841ed882e614a0dec0cd002a20644df8c8102031ba42f495af2c961a4c2158295061e4c1c2c584a90aa6147c37784fe81ff00545c78819137e320407f86970dd256ba07fcbcb002a03342f486e9296e592c2158295061e06f498340a180421ba424c401d802a00741e380ed0ab20e2200ec01500420284460822903e607e4190822d003a23bc1dd80ff03da08e207fc59d04ae44d41f089e513c627ac0f8890f1efe52944438dab1b46040407f81e310da156446384d704b9007600a86eb079208b4190802103e608a44608257002a207c00082391ea244d44f289e313d623744978999110e0f840f8801d0d2e166483281e30ab20974189818508ce1044159875887c344d42ce965e814302840f6c6eb0029001e2cf88190d2e1cb44e089bf08be24bc6408c9b1aaa20f49ba80068143005401080a11f220f8451e8bd71f262e545a08b5910320cac4e089bf13961cb490d94a5181a221c6d58e4f1b4603fc43a88711196235c0f6874704810f8664b87ff2dc90286050821597ae0c341f440a1802a008418682150142007210ad4b706de1cb410a436fab3e32aa10acb8f27e22f0c40c8fa3042900762f4841703f61f7c1f3943b003a424a186c6e9002900763d28d05031e0074295847c86170e5c1ca81e307f20972163c08507f23c6a15cc6010bd90a2e0eb8f8e850f11b415c846883db0c34b9081852df1045eb7c846c812f07cc0fc859d050d00e61cb830b072a078c049825c804f07b411f400790fa001c01c401582fa03340108027022e025c11c88c104523d440d888ef002a07c421896d105160b1a00ac021019a009c08b8097118223bc21881b11ea208a411c96d10e7a142c12e81af17fe0dbc1518693077600521b7d35d05fe4fe4b774097812e501217fc4d522964e645ff40978bfe0bfcad68b4d1c4227944408d8d15c2025c0d742ff8bfe06bc06b87390de613545ff86f506de2d4c2f8869302323ad459d4117804e033401082ff0b56045c0f98f5103f207c4aec88ee822f09ec0d78399022e1ce4ad68b4d07bb325c7104117822e2e3a17fc5ab035e009c06684e500421c4c17f8257047208a40f98f51036207e4477859d08623884b68873d13ca097446e88ed07760cc41998d271e46390217fc027019a0bfc06b87392b5a2d3471089e5110220646c6838d15c2024c1f942ff804e033420e80d705fe0dbe1bf8551074a01e457342ff96a62e3c0108b7d25da206419589bf1676320409a8d27107a148c20f92290d2617a43114027819a009c0d780d7006313542ff8bff0dea1acc9cc86f30be2452ca9a811905fe447c1f640278062008401380cc867f224455d86970fc9009e0d780270472230411481f31ea206c40fc81f10e7a097401489e5067d00a62ce8e31120623b4191822d0126078c067839719c21c0c014433f84ba1674460822904ae139489a937519ea22342158321113a39b4a228093067e222c1bf80f303c6123c02483e0867f1c4c272913526ea33d42158a63288a24f414880f3098e0a92013c027280906d624783290522164c53181b521e1009e97e81170e722edc5bb95ad16360e6440c89bf1392320464d8d15111a009c89a937514c610ac44780d709ca096c0498ae1288a01240678fee822f28c45be8bb906de2c8412d839909c620649768b3b1382272c1948093191634744438ae719c2033c247802922ce0a4419f880b11ea49b2018c1af082e008408b89210fbe194c34082ad07ba08e4460822903e63d440d881f900621a5c4f1892f13321664626828909210f7606b84170042088427b91610a622f9c0619122822f105c066802107ba23041148f510362045c2158321231a4d741dc91bd1e65045e0fc81f30b3a08e412b8713082e139489a873d2da227944f1825d11ba23b44cc8117189a13dc0f181ef045a03f48a38f230bc10f76a0280cd01ae399c20b802109ee045cb93806f137e4584640803f042e12842a583d58de605c208bc3b72852012c1aa93b1007e0b5406c87ef099e126c08b42bd99023034681937510560af48e0439b871a393a1c1c29125d90dc6766801286d3181c00943478d4204047a440b98172) (ReplayFast.packedGroup 6 0x10ac07980b5096e0ddc25a9187024e0ee41344047966662ac1c6811f13c900360038ba730aa00340038697170e2e9c0108bab0d2602646fc8b33028e26fc6408e21008d051e6c68741028e2b7a04ccba70d2e2e1c34e869b0f6a1f2c43e8a63127e04bc04c8b32828f523c57e412f974e1d041e78afd049a4e9204cc71316ea28841c688190b3e27044e48931006a123c28a88a50e7e1322038cd7d1669011e1378b4a803b0934328400d800e2e9cc2a800d000e00845ba8bab05e2011c5158b19103227044df8d1d123632040388b4b0a8200747104071937e3204515869300e220ec21b826f166501c62ea86930f921f2c45381ad036e2dd44df89c9181a3454bff814715be30dc09740478baa2e9c5ba8bab0d260cdc0388b4b01322ccc0238e2113ca0f3c4408edd1b1a2b7a023c32b071a1f243e58837114e06cc0db80471e72168c486890f1306246c4948e6b07b60f443a083f50eaa0a3c2c98aab0e0d026637a86cc80e31bd404c84170f4605a4849400d800e2eac5d39855000e2e1c0108b7500e2003451596b525d9003600380710a822d2c5d382f1001a20ec4f288810e8220641868afd079e0dfc36d882f29dd00360038b870d421a7c0108b750f962a5c0408a6311b60614084800d1382272c645888721e106161d286db0d322b7a006c96f000e2e1c0108b7514420bc43fd881f02124bb44e583330662221c43a8241091e0034372852f0cc901c60038b870d421a7c0109809174e2dd4510881f030a01c45158b1902124bb44e089bf064e322c68e8999190220ec21584390ece225c531889d12e60a4429c848f01a219943724071800e0084c048ba716ea105c18689c1137e322c4988c81107610ac21b83e7166605a41dc8071075a1ab20c2c007170e1a8434f802130122dd451087cb152e20dc0408a63118e236c0c28a2b1632042497689c113960c9c6458d1d110e14e487880cf068207320c2c007082e06144948881061b1d0440c8afd026a1b6a0c2c41711e2001c01082f10ff6090402d874115fa0c5409a86db0309090647888c70e262e1c5ba874115fa04d459986db02124bb414389bf065a075c606824101fa2b22178c00704a90ace2ab8a04842b33a450c41d5864220ea003c85d000d074e4c18c8b12625aa4383418997162b8c098d6250c9504b69808b88821f2e24bc98a32820f167c32c981c820b42b45c540ff86fe021478d8cc7021e124a071c7c9020903367c889c1137e3204a4996e50b3e47b4b35404982de181c311401d87e229ca00ac38d16561cfc59a40078042033400a800701c62304114801d0dd61ba40e185ff09ca04c40f880ff11de012405e40ff88620c9407f404984b608e400087bf06be07cc12b85d5079203dc08081e303a610ec21c812d064e0ca402489e313323bac3e385150769012621c843b0f7e419c0a8889714c6222c4a488c511660124083412d872e167c4768815133624243ac8eeb1eea374c1588e1a820f033c1cb83290522041c28a8eeb1336267c4cc88b911fa26ac096846303aa200c0c486550af9074e1cb823900021efc12b80ff226a5a4c193832913d6144c287888707b2101420188448263405c05e401d81c608a44608007002a0084190822d061a070c00e81f106461bac07fc001047244d417889e2803b005437580e3061a070c19082291182033400385ff002a00840008239226a278c17887310776007412e40e381fe074c0718015019a008480b86eb0dd2085409883e8854718047bb413182621cb410a4131a98a13d4098421597ae2df420e821516410a565bc8b1d18762b8a0fdc04b0d11074e00a86eb01c63e4400a86fd00421ba40fd825b03a6128c1e3923d296e20ec4f289e31206246c24c8461042a1cb459b8b4f1d9235c41f88ee0842b52dc41d89e316a60b742cf8f2c83f73e4493994b710762794487977f22024d520e9c0150dd2038c7c8855901da128c098d4b71955038e00a86eb01c603fe00a86e921a9038e00a8007019a17fc07180f70dd2139401081ed0202021425194b701fe1cb45bc8bc114522c74571859f1aa6033c4e389bf1a9626b464086590caa22dc9ba8e2f0ec2224434d89490622408a07fcbcb17862c8464b80fe82034b54223864a81ff2df42cf825b06be175473b8a911c5e20ac8338693112e222c7bb88b300922b9c40c80cf138227244988d150652041c09840f78c021202071c0cd000e17fc00a830d01c60f1c00e838881c70c34071803b01c60c348b280f681c70c3425180f7061a52dc07180cd000e005401084990e5a17fc59b8b1d2b3e0c8c41d89e5121e22046168d5301e62b8c025922501fe167c47640ff8c020a8c21685f281ef0c34a5b80e30792001c0108a3117962df4ad08b3b164220ec19189e513c627ac764890311da266444382b70b3e17a430080f681c7033400385ff002a1ba400e90d480774a645e4401d882e00842ac82250f72603c67683eb2876063c68289e12dda004c14081c90be613c437790930e21001e00a80cd003a001c01d86eb0042038c46081f303f23d44477859d1c42278c14a901704ba0e8431e81e281c71ba48ed90170c7a59b201dc0150dd60f24003801d002a033427280210076095c460822903e607e400082391ea2167437481c301c607c41cb839503c6097430c804b244a4c1c07f93370d2e)) (q (ReplayFast.packedGroup 6 0x2f1a03cc6730023215c003824103e607c40d88211002201e43018edd05e208b4191810d0de24794000831285e30814a4781ac83a70974085c743040901e6378824103e607e42ce88c103e206c4008800105e20f1c03c82050166074c4f1810b035901e61bf8079072a0972178c007048208e400081f303f2167446081f10362084412b801105e202cc0e989e30bca09741a4810b87620934249810b15724dda178c00703f21674460821104ae0bc41868349958e08b2178c1f904ba2304178895d13c6001c104859d042235ec0ff8c0113ae27444af8903210a2a743838349091e0ed2178c0071aa20842120c85705e22c4c1cc86f104810f6e60f8b2c87a320644df889f190235ec49c42f18de20bc21e5c6030c02139a1c3c74115dd0c4e2bc83b885e30044178839906260e1c1e542b390320acc72289c08797001c5de8edd06810ee630085ee86270c4c17883878fba01b2189c00705e200445c98007177a058c1a0800709c62cfc186c3b100f1058e003816285e32c9c00883131382333c1868b15026e0bc2189cb1b10321d0439f837f15de2c4403c83c685e3001c5928b1f163628144e089bf199e320444f8c9b1af600b46cb401190ae1bc400841ad8e860972008c0070022078c0f98001035a08b40f882111182095c137c0cf19fd07a637a8170835b00440f181f303e20bc41cb87c103e2033c00382110bc60e04300826e8023001c0d683c70772004450a8b8317022cb40f488188483001c18940118de200420f4c881183d004600383b9035a0f1c0088a25177a2edc5df8ae1166a1f7440c90eb1d5a27044df840d081e333c68e89991902303416492e318560e1c44c8891152e23a40f4875880230ee40d682f1078e09043ee82b310323ab44e0840d081e333c0b98e0f0cbe18044488bff00220dca120c007167e2bac19182410b3e18045ff8340877306b41e382f1162620644e08ccf0de20c360038b250fba0c347078b11061f18045ff41ad85e21f0418781ad07472ddc39f8b5a835b1bc400387c1035a2ef457087dd073e0de6a0a8eac835b0d3c0d683738e7e2b5a0d6c7dd073e354c75689c1139210342078ccf1a2a06b41649455002222421a7c00706831cfc5b6430f85e21f0458d873f16210c3639f8b1a85e3001c18782f1042207c40f981e3118207e4554822c85e30c3c3788007061a0bc450a8b8315b22e045b88c7b16590bc61e383410fba0f1c75682b31032103420789c1199e05cc32f889105e22e246de8b3485e3004456d84e315a5004640c89c11a3a322c067801114ee0bc42dd4341800e2cfc5de8aeb29320c8c120430f800e0c3c10881b103e207cc0f181f906821bc40004341819e0e5c2038c0114ba275c19383291c62240c6ac8ce122ce0cfe3308592861f1bc40038085061a0c3c0da83139702101c1b9430f81763bf20dac08510322704667830f000e021440c89c1199e0c444e48d1528aa272c44389bf113e320468e8c8b17262f3c57594992e8653dc64d8931019e41fc8b38495036a0cfc21c90f08623001c5de830f8fba3002186c007010a20644e48d1528aa26fc64089c1199e2c9458d8b1f164e2c4c5688b15026e00b43c183059936365a178c241056b4edc19383290b2509060678c9283db182c28441cd873e415a0d6cbb70e7e2d9a0c2cb4d0e7e2d0a0b3c6250c46385ca5441379626167458a412f8b3e3aa2083cdc11b5d04163998b5a816b04dc4e0400d84d61da2003c007001a01da04cc7310385008659991ed1695001e0108007109e214437484fc8043001c427867f001b2144003c00d0dd6001c03b800730b61bc4006c00d000e01da006c0071766001c0068105004220646c68a2b0c7a2b7a010c007004200344df8c810dd2552a010c0b5025e02640828021001a001c5d58cc51752041c4f2888110321cd451581ed15f9041e0038a210b3e42b44159067152210ac5318a6702ce28ac58c88191382322c4cc8931020e1d9c14888930a2a1d5c15a875c82cf001c0f69132820b001c0c28baa8043001c5d580b5030a003400381050dd200845158819137e32040d695410d264fd4178800d0f36159c37481ad0dde1bb4a2d96130896059c310830510220c6c72580750c1a20ca0d6c6ef0dda516c0b881ad09fe1764223938c835b20c43cc402185e200343748007004218f4a2d81ad039a1a4c2ec954113ca220440c837f2cda07de1248378839b516c31e86ef0f3617d42f781f7202e13bc3a98711069e089c36b8832835b105c3cc4105801a0bc400386e9020a28ac40c89bf1902551440c89bf19023e6c3498ba90f5e44ca082c185001a1ba408280072a8a2794440881907462ea43998b61202e2bf2082c09905e200343cd802103da248432986150c1a1e0403a850d2cda089c40c91610bd627044df80c30856322c6408dad020906160038bb3000e04bc0a3cb3317520e3464b8d7c825f1ba4006411f9856229a006c007001a01da084cd1d1916374c0678d68801b003405ac00717650266003802116e90036006800730b5011e5bb801d8e4e2de2006c00d05e2001c5d38047013220e44f2888100390266003800d008e2eac3da87c90f9604bc0038ba700420bc4c048b87013200763a0810915fa0dfc515801d079d02661af800700422dd44e089bf1262320444f8ef11aaa20f47bd900f1696) (q (ReplayFast.packedGroup 6 0x1ed42158fc1049a461c1be84b70a0106d6305859125761bd40da82fe83db31cc2fc90d883732ef40f683788053227c64085a5005206e487d41ed800e293c5de41a78066069c036816283cf0ab41059167253a030c97f8706831320ac0c441a7949e058a0c4ca972cfe38ba0bcc59103d900ce58d8739031200cc5868b271636004459081a71f321cfc58881e71632001c59285af0bba164430592bb1032270443f8007140a2c944e089bf1b72333c640802d21da27b441d8a6b161e1a4c3da852f09fe18940bc86f90859069e003818900662c345938b1b140a2c940088f990e7e2c440f381f513ca278c4f5890f199e24bc4cc8887005a014c87688e911ee1bc44118007164a1974502865b112a224458c825b163e08f43da8a970f960bfc34e8287162a10d40d385a5065e0cb4338423d8eb21d5c84a8515006a43820facb0d164e0ea4a4089ec83cf001c5278b24836b31cc938915e83130e1c58d403396361ce45938b1b16421d0439f8aef162200cc0038b250de21f7458f824d25d6281400885af10323ab44e083ef0812555c667899902e637dc75c82890a661d6a019c007164a1bc401980df13ae220433540338f822c542d2869710324af44df842b113e36eca224029990200a454b8a328053227c64085a521f628cc6bd84bd05de02e2008c01100660bf40198077000e00cc0d88211002208a43bf81f303e2062400b86571046275c718890301ae0e2c0da81e31dba00a20e6c0d118dd06260088033045209c41c580d703e607c40d8818913ae27440e6830f005300a40fc41cd800e240c71888c10e2608a4108859f210a06d40f18093045a0c8415e41b58cae167c0678aa50e0616f20c4c007180608420bec0cf1c8900ce0088455002200cc58d839910322704667817d062100ce00881af002200cc00b867723fa053600384ec806700440198399029a035c1c5873914622f5c203818901262cec5038c1e83131ce457380cf1d5a1c04647414d800e0044276403384f60046019801100ed00ce0088a2b00222e9c008803330a904260038bb08067004440c89c1199e2c6401980e5949e3002019c00700222ec200ec00704222fd43834011803a06c400881c3090a215c01940d1800e0c943b24033802200740e181f303e206c401983c701a203942ce859f03f217fc3008f55043903961e3837f03e607c40038c6f13a20844395825d01ca413c37f8c0081cb030c06781e30c32012c7638131029e12dc0fc80f3054903460038591038607cc1088813064a0c9c194833b067a0ce4477872b04ba03443c48951090e0e5c0f1861902620aa4b9440d1800e070c395825d11821644108825701a200043c386ff061616ec0fc894f1c623e8c1cb8c8113ae2a9c0f188bb1a9220f430c8ec72e5215c4329869301c9034602e89d7105219842c9895080bb257c7188707067e16e2019c007003a06c40f981f1042200cc02e8789081a082c1a2890511fe240c6148c6f13ae1c1c2d8882880bb00cc00e80110362001c0e1872b04ba23040f981f10422095c02e80d1063e042467f911900f208b2084c0070b3e17544608211019e16cc0f18d490262275c4e8822d0642243c6408445047a390a068c00703e2084463789d111fe0c7c41287010689017600382111182070c12b81f9068616747d18c6f129e015c5574033800e007400881c3036207cc395825d0b2207c410880330f121034105908113ae257c4818707069a121c06781e30c3239ea019c007003a07c4191822d06520c9c4098011038606c40f9872b04ba084412b80330b260c7c02e813103c6033c2dd89591c6224244eb834d0e02209202ec00704ae08440d881f30066204c46081c303f23e8c0a64033864e204c02e8d450cc203440198108829b001c19483271026097446081b103e6084412b8593029a16ec71889d7155e197c6a4414d800e07e4191822d102623042c881f30422095c06180cf03c618640258ec72e520ec40a78509096e132c07984b30bc214bc46e8aae8233103c33080d1223100ce2078661006616e2084cd2f154501e632986570c0240b4022403392b238c448489d7069a1c14414401d80662ddc008801c8067215c00894e7000e04242ff801100f200cc9778591177a2ed45128119024e0e640258ec71032142426689c11a4a12cc66780051c8a2d340cc83108233001c5de8ae1029a033c4e08c8b229e0e9c0224109800e004403c8033177e4bbc2c884e5177a2ed45128109024e18641cc804b1d8e5ca440c85090ada3c3c26589c11a4a333c0028e45062211f42b88b4c821305344e089bf113e001c5de8005169a2b845c48c8b19c20e7c2ce80cf1a96195c329939712620c9c194800b08e23e2c34984ff0df206d2022c6010bfe164437396770c4500ce00894e700f200440198399008a09043938741179228a44e185d5024e2c040c48c1f166d011603c8033073218642c88011008a4bbc0258ec72e5214240f38f0f099612cc69288190a9e1b9c4e58811080e074444384f8808b001c008810c806701e40088109006609043938ae3179228a41378b36806717fc12092ef0e4e2b8c0678d53138227246458d15229e0ae41dc9201099a13440798119002607340fa8319008a00ca084c2410e4e2b8c5c5839f103216744e08c8b199e0424670908105690906003810d8e4e) (ReplayFast.packedGroup 6 0xc7c10588ef034e103c09081f904ba08243a182050c16036c34b86f1000230044eb89d112be240c640892d0e0e36dc91b800e834f095c10888c1045a0c8419186f1153e00044768c01212239e466785d703f217dc31b41218066095c10881b103e21fec18f820b11de0fa400886f1081e0484000823903f2300434b89d11cf2320421588390fca1ed44c981a6816300cc0e188c103e206c41088257016208b419183210ab6379438b8701282620ea058c3e9002200cc0d881c30e520814305872b118207c41088271063e02c40008239001203c46008c4913ae27444ee895f1206320444381e724fe20e4856855d028a0c9c92940b184220c7c0f888c104ba182c13888ef0386095c058840303f2169434b8349081a078c1c78c011cf2275c21c843b1206237484292d314fe3a6a138c7fb0422095c1fe820a824300440908270881f17dc31a920106c24dbc009434991de23041088653253a209c1a48793053a275c4e887b50f9a1f3c3b588ed190224b42858329150e20f21c7c591081e1124246838f0ba6127437c816b0181103e2c8876d0fae1be4408831b07ad10362c8804b2e520a14787975c880b1bdc29444038bba0dc60248571077a0dc2058c5f7240202c49cc86f928710b8e2fb85dd0c020ae47bb8625008a385a105c325000a10c449389e3107a44b441d8de524fe38041718209041626ea1fac1b30c710fa60198076834f1c4c3fd825b049a461c37a874d0de629d41be894109ca069a1f0ca971d7e2272183c005121a14b438b91ea800f001c18343c1800e15321d9c0070c4d0ebe003862a8753001c34743a7800e11320d0c00703410106003804081e3001c0784037800e00da02cc00700b10e7e0038474871f001c6884387800e0f021bcc0071f810d3600383ae8693001c1c74345800e13821a0c00729310cfe0038ece867b001c98e433b800e50c219cc007280d0bb600382ec85a3001c1684319800e5302189c007282d0c4600390ae85fb001c51c4055800e0152178c007179d084e003821285df001c59f4211800e084216ec007164902fe00380be8597001c57542bd800e2e0215bc00717a90ad60038bc6854b001c5ee42a1800e2db2143c007172509ee00384228373001c2144199800e109a0c5c0070f6105ee0038bbc8283001c584410f800e2d5a086c789141d00ce01981af000e04345de810f027a1f741bc410f800e00cc0868bb516362ef40088bbf02f605040c59793176e1f7418889d913a226746408757021e39dc28585dd09d1062e0c58c9883271774312418b800e1d44086814117122ef45df87fb00662ed458d8a25002216bc40c805b999e3524600853d000a24bc68e89bf13962204640889f110e345c69c8d551522299c44e894712c6259c463878b00b63e3c15f866303ae312c28c4141800e04345de9415177e00cc5da8b1b144a17540a09793176e1f7418889d913a227744ce8c81110e1d5c5488e7724fe157453188a70a2a18c41488c6e828332640038751002204340bd87fb00662ed458d8bbd144a333c68e80051a9230045a6853d2a3e050459a86431bd6062c15f8e5a82f72e9c086c10d006661520abc61b03310436019810d0e4e215c5ef410d806606bc393810c81631f5c058410d821a00cc5e48c9900662c742038a29002216bc66780051b3a42046008d49169e2f043c3865302ae29ac0248571033205ec0c5862300ea33fc302909919422cda0abc033163a101c6678d9d178200145a78c011a3a1fec00881571716539c38081411bd62cda0abcccf080e367440c80b9137d043600380330219050600385f7240248143eb80131d9a111c15083e502ea1bdc7678193077214a46e840df912221144708e3680671bc406f80330cee3264667831081bf1ce406f40e5800e039206fc14102ae2eb406f803282af05040198677002e00440dc838b149e07d45c785a50de2001c0ab804128b22cea0abcb5302ae19220fac6b118d906e642b803281bf358c09e80de8283001c019812917a903964e089bf12625b2419183b2806700cc16580331dce1bc464b8007002200cc07287390ff656b45db94070bba22dc34986250a1620644e089990ead03960198ee700661fec1c580330022039437887390c161fec5db95ad19062e2463684d50de61bd434994e103ea3a3a072c007279e00ca036c6971c0500ce003821300662efc9a0800701ca00cc5eb8bdd0de204843ee8d00806700cc00381b8806701b4378800717aa00cc20394071d5901b60a0806d006509c62ee804922be09bc2fb83fa824304840084141800e050410941a7a522624a0a0c007006603940d3825b00be00441a081218de2182c2c892bb0bba1bd40b8814080bf001c51c8b5729820c941f882dd1c423bc468181212d7249fc23482e31c0223c418a805b00be0adc7e582ae84df461c37a86f3208e1dba06dc59125761bc42ee826f01b501b6527806c84df07a410140db8c16164495d81790ba6013437a80da83eb194c2e640e58066039440c89c1199e1bc418840e5800e069c019801101ca2f5c37880bb16820c8c5d986a713ae23b42d2873f172a06d45b740e5903207d401989c1199e039205cc89f1902169434b8a33153a35ec4dc80b883eb069c0088819000e2f544df81f517261cfc5b681b5176107d6003889f1902169434b8a3321f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4da02cc10f168a195c02c4133801e084c17c80270266045615281151706555c3334133801e084c2ff82f9004e04cc19281372aae00144f186eb0cce5b2cb314137864a0be42c882b506320af41f8859f22865ae4234830903a21b9c3498f3705e21e343eb88d88267003c17c810f169e28345a2859f158e1cd4594813115e5009e00786e9004d040e349910281ef0b3c16240a785760a9202fc431162a0b745028b13272e206475689c1137e272c6dc8c8b199e221c02f80871cb5017e44f8c8105ba0ffc58a8a05162604dc9cb8c9b21de35ec49c8a6f1ed5009e007816700be0f24013821103e223040e181f3014e07e437582390002002460089d713b227441a1899d19020c9c3ac8d551a7220ec0a2828908560ab41f283ed02d206e2053c02704220c7c46081f10426003c2ea86010dd608e40008009180202044ec892713c6267493f883b10721d5c21c81aa8103333c4cc88230eae194c386402782ce003c37e802717922e0c1528a3d164e101c0408b951f2620646b38ead1382198468e86eb17a21df4322893109c622c4468832706520a44261845f221606dc0818aa50e6a083a040c21319320a945938ccf1a92020403cc07904e1020668e8b2716820d141918a58804f017c0b38213004e281458982dd163a020458a8137103227044df89cb1916333c640889f110e43bc6bd8a9112720ab420483df1d5a1df40438b1f06e23e62040c027163a059c589800f0dd649ec58f88190baa0b7450289c1138e26fc6678999132232046b78a91107620e46be843b114e1cd42ae85610eae1d74687864503d6449a013c167001e100c053802714520ad45e08b791716101c9cb88191d5a27044df88810efa333c64d8aa71a2d009e07b82fd057a0a1c1a082f110323e8c4e389bf09c64bb44c88c81064e0ca45488d5514fe020439a8d0f11b6009a07bc6fd0ff603dc40c84071382271c4df89cb1102322c6678d1d133226446408887042a35146008d49152249fc60f853d02661f148178e770c8a3c84288889910f61cd463e88e111ee233417d81d705c104ce5c68e5b057e326c7da81271bf503de3fd8a1516e22dec40c8407138226fc4e58ccf1902221c6008d49205e34e45488d550a7a020453588f7030e1cd417040a78806059c109860101ee28a415a8bc116f2101c0998b65103227044408d671d5a322c60f86610c8a2cdc7bb8ae3052a0a64053413390320ad451489c11102333c60f8d4900f22cda07bc40302660cec178834b0426180400785910bfe03dc6a9873505960504816864d00960de41779225064601d41058ec881ef17fc4df8c811afa03dc17741338426100c02f83c902ce003c37e87fb03ce206430085d51382271c4df89c91102066c6678d1d133226446408d151eee3514a2a8d6718022a4468b86530cbe189428582bf0f8a40bc73b8f210eba29ec09942bf95ca396c15f8aa4833727046678d451396221c4df8c81138e26444cc8d1d110248242038c01152249fc4a68e43114e066c41b855d0ac240bc79081330eb9079eb658b7b080e041430085910bfe079c21b80f71659079e0f391a082471644091405f80be0a9446082bb964e088e4e68b588417088c18d823125e1017e0b3805f03e2070c0f980a111dd06ae2ae88a68233194c0f240a1842200144f1892707fa0c9412b8119158610c4710927f08d2340c3e78dfa80bf017c0b387fb023e0b7415e810f063220641f880a0823f555c08f8a0516262c745878b15026e10c440c8db91d5a26fc4e58c81110e4b3404383d0823f2734aab93e9169e28345a38b45272e206402c8fa31d5a27044df89cb1102198455782bf0576347464088871f6a2a940d58a911bf5017e3fd805f023e0b8c3fd805f023e07fe4e6975e80bf0b7402f825b05a1047e10985ff0b221804aab811f163a2c3c218840324f62c7c92881e79362194c881411faaae084c30085d50806047c0f3806b000a0c1c49389e317822c04a6281ff0415079e4e0800500d5047e2019557042617540b3800f03ce103c00289e32a82104408f42dfacee1b9a08fc00513c624341928f9105be2cdc6818443023d10462ff86010262011415c85ef0bbe17ec216922908b1103e2ff86011aa61bb43778f1f15a90c1e183873515e23ddc6a98ace88071bac00742df800a278c49392cd041749fc72141e7842627044408ccf1a3a079c002955b18ee01e460f8b2883cb18043128e170a4e5f3a0b3c213001e0be40f2821103e223040e18205063e059c37581f90472000400484c1104a275c4e889dd1206373464088871a1e1cdc93f883b1a720b7c245843722550796109800f05f251bc109800f04160792171c44f163908ae39a873315e9016e02d89c082cf0be4171816684171bac2ee86ef0dda05c411541e58426003c17c81e5103227044df89cb199e246c64088870416281416e8b0f162a555caad88251aaa10c4683853d1b720abe15784668417082c1c7c2b506971ccc15041e58426177400782f90c0207940b3c6ef02cd0d2639a8aee82cf17742fb86012606059a138c73316dd082e4e080052ebd082679089e91121079e15e80051689069e64586571ab239120cdcb1f2b52345a090c6ef0335036e2fe834a816340647dd80c30ca64462007c00f10ae0fa2007c0b10ff600cc46083e903e206c410882570022) (ReplayFast.packedGroup 6 0x347464088871d423524600894d10562a440a8865b118e0a2c448407b800e009c109800f0dfa139417c812f00f62c9c16e8b1d16262c5432b8697272e4af4372845f087210ec08f407b85f201ec90682a480f70be4097807b05fa0ad414382bd0d2e4af47d183a9087210ec261838314c501ee17c80d523fa0be437e87fb16e2285440c8c830f8a016a02cc5910c32048c763804b076215d491294d300ea076c25f4007804e084c007807b000e2f245938271054a164417c8b830cae167c7f2873515da029c5854007800e0b8c047802701c6023c0038059004e084c1a5822b01b6040a047c00705c6084c03d85f72402003c003808f14520ad4acf8b37153e0c8c487836701e64eea047c21300f617dc00386b301220d2c0078d670ca63ecc2e686ef014a540c2f94007804e084c00782f9000e038c58e40078426003c17c859100f6009c00382dd05a20af42cf85ff014e480416582ef016a354a003c213001e0be42c8807b00b2009c3fd81010262001c11b8269011d04c6589859f0cae28142ff86fd014e48045688b0d1b1a4edc4e089bf1916333c64085b7104e208c6be81158a76102472d41018426003c17c807b00b2009c080800704d20454047c11b08920dda003c5ff05f21644359808f03b21b9c003839f013a1bac8f841018bfe0be42c880a72402040432b859f1fca27f45638ad28203101c56c8a15165a156c21b87172141029e2ff86b303b2044402586e7000e4894b4d814a80f701ec5e48271054a2c9c0138213001e0be4906407b814e0b8c053807b020204865b2874b1601040603d80a7045501ee05380270426003c0808a29056a038c03d959f1032220454f4101814e016401382130696036c0808103903227044e48d1528aa017c0824101801e17dc03d873314222cac21b840704b2156c3298717234101ee2fb945b00f5036e00781270202036c159810481b7180c067c0db094a0482053c0a7163a0d240138213001e0be40538b130b3e2c7416e8a050dd65e5c58f80cf15a24edc6c689c1137e333c6408e0f1522054479040cf804e084c00782f91626167c16e8657140a16440988ec7098a2c347cc84b7090e35f4a2491a1125621cc4f2832f065a10243228875108a11e2053c2130bfe003c17c859100b2009c05380e3019e09a4026850709a21334009810305a2084c00782f9022b045432b859f1fca1cd45674115942a1872081c5051fd9038e15a80d5a3fa2de2067c6eb04b60be427286fd01aa0af416582f11b1a167c06789c1138e26fc7f28c6f191626446408655064e0ca419185bb1522419c415800b225611cc68740d58dd6096c2ff80d50cae167c7f28ae513fa101c3f187c5158e275c4e891a11206373464084390876038a06ac59105f217fc06a881881c7419c73b8a630d2631f42f684b72d46343a06aca15138226fc4e58ccf1902221c7508d4918022a440a886530cb61db4790889116f63e3c99881d127321b9a053c2130bfe003c17c8059004e029c0718a29056a2de458086570b3e1f8c6d289d1166e24b408981bf0026111c2f8837d1eaa1334181824f05ea1a4c46c863b0f56055406a40e3801e084c01380a705a2003c1098027014e17fc17c80c90b3e1cd450087e3158e27445788c811eaa1a4c375857a81931cd457b40a7824e0be42c885d502623b1c26880130206029c5e08a29056a2de4acf8b370cae101c54f832319fe468c8d0890f019206a407140a7814e0af41bc82ef05e2167cb2f90ac814f20644e08881199e1f8c05341038f1a4cc2053ca1507b502865148b79034e2e2a02fcc8b02fa453a02cc02704261fec02f80590422095c0f888c1038623bc192800507fa243449389e3014238842188de503e61f3c23390fb1b1605440fc88f10bee0c54900835c80b3029c08a82b50696045416e805907e20c9415a805f004e084c00782f9057a30ec08182cb0d6617fc0ec81110e6a05047bb804b08ae052c6da81ce822b016401382132aae045458e844f0862003c2c882f91626195c8a9925113ba1ed493d88870f1a30442334115939a0166013821300b25d7a081c28708624af202fc0270426003c02f821104ae07c446081c311de0c9400283fd124e278c13d80a108623bc44158e2103e643ec6728de526da119c6c5800903f2030c0fe818306123804448878d12c20b6432d82892089017e081838f00be194c6b1955a8207009c0818115028a0a9208ac0270426003c17c8103025e139402f86530dfa04545938b1d161e2c545898697272e4af4372845f087e110408fcfa309861f5208ac1370206084c00782f9023d040e109800f05f2009c08a82130bfe003c17c805f004e040c16e82b5021e0af4192859f06320fc48a1846908ce30ec0e8830905961cd40a08ec700961344266922500260ebc0cf81fb0486086497841038426003c17c805f0ca6009c0818b1d1626167caad89d70e6a22044768aef1b1a48f40988ad08207273402cc00f05f2016202fc05f05c6017c1c781ff00bf084c00786fd0ff60be40818167164e0b74587955700bd059e0818213001e0be40138137023e05161438319257904de11182a482672d1cb358c828207084c00782f90b22009c2ff8133164e0b745878b132aae195c21892430206468a099c00f042617fc17c8027026604dc14f82a4826f003c17c8059139a)) (q (ReplayFast.packedGroup 6 0x2e2c1b78bef272e0d1c3e487cb01b60ffc7ad40c5823e009c2ea80c5194d047e0138f91023e048637580e0823f0254653411b800a2bcc6c6826715a902566408c0d2dca42b438b966b07362ce2013c2130022038404a8a29169e53145bc83f702362e2c40c93971a0e27044df89cb01b6246c6408887004e0aba08dc3f714520a8c3758ae31782363475689bf1396036c64088871e4220ec93f8a96812b1ccc08d975f2c12025208dc7350426004407086eb02362bccad983dc8237001437582250b2e614cbbd833d0e220fbcc078d650ca6080a06ac89726163ed204aceed07b900460708213012a51bc00282130bba551c0708095002220644df8c0d190203fca3886eb1f223b44b7290ad2f3259ac59c80d515c904467e680048207085450a4101800a519445640ff84560482008c5f70c0200442ee8fb30b9a17b433784de81c3038404940e5800a17740c985270a4247d494f40e181c200e2071c33310d903860708bb50e5a2064a638a25169a27044df89cb01b6333c640888728fa43b485680870a7a396a070c72714522d3ca6283f71032341c75689bf1396036c0868c81110e2a0c23340db886236e206ac819181e5532068c0050c162952065ceb9104903165a78b37087a0cac6408c0d085e110c6818445114d02ae2ff82b907721334a6d40118bee177400885cc81270ad4393817a810b00141108217253a0d6201cc6dd179100ce2b284f28023180490093f70c45003e19b8005800a003c01981f1002200e41464011801e1ba401981f1010a08b419180c51182005c0028229042206c460189d70022427c0fc40118066024c4778005045206c439e825d07d2004404280c51182003c65b81f50bee1ac431a8675267217b40888721045e45a2049c0330422021411681f1000a08a40d88c0313ae1cf412e877f00220c8c06288c1002e003c9c8838b0cd23f3c09f4085801e1ba40198005045207c410881b11806274400780c51182005c04281f90b4a1bc40e64085806603144608e3d001d00ce007800501562c8401983c71e360214049868680cf019c41d40c5800a20d402a40ab873200ce00786e90065023e00b8054801f02ac00b866d001e023c108831f045a0c8c062866703e50316062808f81960ad4002808e8197035400280b1001e0f1c01980050196034470587470a4a2c02068c72d019702ac3368407001e0f1c019800516760c8c8b884ab2cd2359a007c00f000a1bac0d740c58386001411480378e5e081405e8525035d003e0558017001e00dc0fc85a50cda0014068804121760bb2041c65b0cba22440ae9520806f003c108831f015619b400b8083002207cc3f189d7120600dc3588f7703c6351c37580d08107003c055866d01060e541cb825d077e078a041c00f038600141148211063e02ac3368017006e038435888ef1eae078c041869104720e1c17683810f6e0a3c4ec80c50196267409540838d6232dc08d80830d550356055866d002e035400280ab002e19b439691fd16f9003e002800f01630ad4047c72d056d00de00280be801f02ac33683990066003c01b872d015619b41cc8033001e023a055c00500a9029e30083df052e12ea050c6930101023e00289cd16a501ee220912880bf208c02cc65716e900de4e68b4e805301241de8012804f1a84220883c801f1bac0204005800a0f1c0078713074e009c0f886b9072a0e5c3da87d30fb6457c12e827903c6000446093770892495c4774027800a0f1c07f800f801e215c0028a2b00ed003e002802703e20874007802703f2070c46081f10422084c00283c706be0e5418f825d006e016410284c1005207cc2ce8fa30dd608e40008c0113ae274446e8dcd068632049238d0f064e0bac85640298dd600a42ee82e4806f009c0f88005072a097400781c304260f1c00881b1006e1212013c005010a009c0078b1d042600141e38f1b00be0164227405f804e19ca01bc60f02460a1433e840c804f0e64002400f800a0f1c109800f061607c2007c213000a0b1c1e34007848a4442002c00710ae01dc0038857004e001ca0c813d002e003c02f8819138201ec002803716660c8c055407b802e0a1c2d280e480bf042403d80072832005c04788191382272468a945500be2dd2047c07b000e005c007808f009a029c2fc88ad09563ebc0cf85090b1a0eca047c07b001e001c09e808f045e5064050804f1032270468e8b330dde247c82940a1801e001ca0c813d002e17e44568faf16a2101c7f587ab076602c427d833f0141029e1158ba880f7042403d80072832005c0538b330646101c067c66716e902d63d58eaf00e9029e007889b0bfa033a050c9231c9101ee03d80a1014b0ad439a81408143001c09e808f808205b203dc007027a01040e088191382050c1a58ba8800b27040028b4a80b706241044007800e009e374800e800f009c0078007042207c4460831f0dd600a60e18257042208e40008009180227644e8899d19021d643e38757105639dc85682e70a2a18a45318291132d008e1b18838800f009c00786fd0ff6001c03d838f05c600a440c8d671382195c0508023170500a6a3787fb080e016c5148b8b16ca20646b38ead137e197405c80291e41016e2d786fd0ff6008e40c89bf139222040478c811a2a008c548876300b61ccc5ae408f880e27044df89cb199e) (q (ReplayFast.packedGroup 6 0xdfc09b966d1e8a0c049fc8e570226335403d41379e160012097c00500220dfc0978beb01da27cc008838d027104ce5328010825f04bc008966d06fe46dc9774131800a039c8588e8105a64cfa097c005042600441bf812f0262047c3938733029216440bb98530dd60894bbd8313073a515c0ce807506ee092418d827527f21fe2098c005042600441bf859729ce27cc002412f800a084c00889a528e204ae08f872702ed047e1d28ae2821f00143058a55255a091410b80f5063609fa03cc0050bee4804956808506aa066418d827f048a09242bb40218c0a0da2008c0110dd200840a68021021e004408f812b05de0cac0bd834f1fce00143ed80170b3e169415e828722da1c2c03c412b82f60d3c0028f9f02c5047e02a80110dd200840bd834f00420a9418c810f0022047c09582bd0b3e042495e82870ad22ffc3498f268257047c01082a50632043c0088109007a0bbc195811d232a0a1a08ec005058606d476e811d0785047e010810f0022047c095830f068220644df812f2e920bba097c0a302c504ae0108108823f008400880e10211038e4488a6f0c11008600886e90041036e2ce83d08043047c3ee802123920612067c0050dea17dc379817e8107197432d889101c6020a066c017042501ee0028e3f23be094469180d92915008600886e900f6033400b80db00f6035c00280cf0022033403d864100425c9c30589c1199e0594ba740db90322704667974f0cae1152067c00500f60144066c07b00a900860088669004101ee03d885700220334378881913821ba466787dd2f49033606d807b0022033c3b6811f0242206475689c11ca6333c41186e90199048600285910c3215641db804b270214242a7818a819f036c03d80110dd2047c3ee811b10323ab44e08e53199e52e4066c0cd0cae0aaa066c01101b620644df8c0d019e01ec18780cd02a5046e00285910c320edc0258ec727620b34267811b01b2446a08fc6f10021036e00280cf00f6004437480db0de2047c1888121009a09ac0bc84a714b6062a090c005011a0b5416b91b4811b001494e808d00e9047e002801100f6033c06d86f10dd21f747c8807900bf1644374810710221ed48af81d90242047c329805e823f001430580d10dce086c349811f2369048600281d90c164a7404686e700ea1a4c0e381a3023f0fbc73c84d8820f001407397af253a02c206dc005002201ec2c886e9019e3e444d281b501b6038464b83cd020e1ed4058929d0636204416192ca820f1f747c896e5136e2d645ca832b0b4a4164083411ba2be4cbc00940e1800a182c0e540db800a164430592bb0dea0344044929d2f5e4b2c2d340cf80221ba4008807b007a20644e08ccf0f821bc43ee8ead1ca6431c066c8191382322c08189bf199e43b46408b45168e2d346aa802d0609032632b861e80bf21cc26c403d800a028c2c8805f009a05e401e80b1253a171cbd792cb0e362042058c6f501a1028e002824d0756194202fc0050dd20c3402f407b842604f400886e90fba5e3a03cc26b0add009e013881880bf039c1d690968023017c0588011002e017c03d807917d2195c6b186eb2aa101ae5a98b7d00d62b9a03fc0c916f101ee02f917100be01e42929165000a01e402f8ed9178501e60d7805f80f2017c084406b8cae028c6c6405f8022215c281801100d6033402f8017020201ec03f8ba8819b0044010c017103200844e0407b820220644e08c8b199e30243b6807a80d7001402f806b01fe0894a389853067a1bb418984af1f9901ae035805f00220254062d13317510256002822528e25decc2983ab073a0c4c0ce837700ea114418d87e10b0e09d2035c01110ae017c008801700d620644e08021010f18f4002406b800a004400b83c100d62ea42ac807f8e6a2bcc57883f70656033a03dc005002e3f34243898516e901e642b801080d726cc0024021970e1694010405f802204f43ee805f0e4e47245a7405fa3922d32013c9c1199e017a008c011021e038415286eb06760f72008c055002203840138bc916b20fdc0358b410656199c5c18bb305f209c2035c3f700d601fc5c1406b800a51c494c40278022038403c8f91004e2d3c59b832b07ee28a43758bc11032359475683ff1102196c0ac402780f23e4400880e1004e01ac1fb86eb012a2744492915321da337450a8b2d16f6524c043865d0656278c2c4944880d703840088079004e2ca4035825b0dd65d7c066811a804f0044070807b0dd6009a03dc01101c20484baf8101026501e600880e100f22d3c5d483f700f62de403fc6571ac901ee002947105f203fa03cc011024201e4013c027103101e600280e1002201e45a2806b0cae614c1f78d6480f3001407094710e6a08ac17c8afc804f10c44e089bf1396036c6678c81110e43b466e9067215a01ec96680870a7a3062008c055000a03840088213004e2f2451e8b59170601e45a08f910e6a2c2c3758bd100fe1ccc6c68b6f04ce2bb203fc32b07ee27044df8db9199e246c4988c0d21da0f4c2d08f171e4207ac55f407987ee2e0c51e8bc906be1bac5e880791f262e5440c92ed1382271c4df8ead0662333c4c8889f08023c8446a8977062e130c22f910b036e1a9403f85630e321cd411f407985462bb46c689c1199e01e466e40278022009c08f8b4f16f22cdc0908bc1018a) (ReplayFast.packedGroup 6 0x2e6640818901722e3204fc17104960e140094015800e005404f417582de179c37a84cf02e1016642b805881431f745da8bbf176e4f9c0508e7682af01141fd409f82ae15c40bb83eb237a027a0b3c1fb03ea466a038cbb500e22efa0a4c3ef02cd01c60388bb682874a74087408f814a1be40ba86f7041a0ddc0f88a16802b001c00681490326055c2b8817700ea0f9c074861703c100360068015029a1ba410a4015842a1ba410c821b002a023c00685310286484a10dc2150dd2085400686f10671086604a8214802b005400681cf01ae226c354421797121a5cadf4215801a06bc05390d4811f003404740d98c36185c0bf810300e9005600680be80231be406c400d8022215c00a86e9002a029c0624005801a0012028c0510009083e3bb8004813f027c002420d8b2a0012105d853000907fe3dc800483fb4eac00241fb93ee00120faca55000907c68fa800483d73d8c00241e7858600120edca95000907667db800483af3e7c00241cf934a00120e6c293000904d609a80048397519400241c7a16200120e0c597000906e6a38800481bb037400240898112001206cc0d9000906de1398004835738fc00241a9a55a00120d3cc1d0009068ebbd8004833f5ebc002419da59600120cdc583000906666fe800483275a64002418bad4e00120c3d5c300090616a9380048307551c002417fa8f600120becd27000905e69ae800482ef45f4002416da2fe0012007c00f114505ae007833481d303a400240e781ce00120b3c355000905961a8800482c3003c106415d86b600120acc3570009034e00780d282a7104c002413b882a0012083c3530009040e113800481ef087c00240db8442001206ac2250009032610b8004814b0eac002406b876e001200ac01110ae04240038011027a010400b87dd002a1b6c0134015802204f43ee80070082065c00285810f2e0fbc035401180221ba400a8011014e029200ac0150022029c37480fe815b32045c58b791782167454e8160814f15640024015800a00442ac86e90076001400886e9002a021c44d85590dfa1fec5f5812700fe02b440c800f0cae167c00383c9138226fc4408c8b199e24bc640853f1c1e454c6b7882b0582029a056c4372b3e1cd457840a79a06365c72d83650a7614d42de9113015a09da00ac00500221564374803b000a001c0088213002a021c2c886190ab22fac44d8127103227044df89cb014e322c6678c81110e08546b780c9107620f43da86930c9a1eac37686ef102205c407b831d05ee0bcc1f6402987be00a2064c439087610dc5978c9b01aa036a053c9cb110e26fc640800717d60044596843713da20ec34987b50c9a1eac408830901ee119c1f78bf0802b18042e040118022058c0088015144d017e00285dd2a8d00560088015014e017c5f592ef0192293c874405f80224bbc00280e70022084c2c88619000e041c95d8103253a19e4965947b0de2204410d87dd22be1b7c369805f02d6498c21581ce8207001407386190b9902360028e8121620b4c20a808c802b084c00880a709b22fac40c89c1199e001c00a92ef1dba040c378817282072fac40c89c11916040c4df8c81199e001c32980290fba3ab430f815319022fac3a08af116062be4016813a82a72cd45c48bb7081204ee1a3830481d7320459c8b2f193635546cb402980520012053c011012a4bba014c5710051005600280e70c265b342e786170c36127403a947b043605c42c14011802205ec1a78015002203ac0bd4015821200460538213027600144d2812700220e8c00a859f0cae20646a589c1004a391209dc213014e00142c8861900961424243811b0b2e269402386571faa322c4e0813a814f029c0bd8109069e03ae08d8240814f084c07580a706da001400381490fba269400a94e70796206475689c1137e102c2048c8b199e320444f810302e60e8c32f889102a21cfcadf8bb7166a2e24350859d097a0f820a8cc8116562d745b38e6519360f820a5c58f0dcd052600296990ae20f7c014c08b005214847c140a7800a03ac0038213134a0edc025811b0c321644b6e8ec72702142403a847b07be1094053814502463bcc09784ff277e085c0a7835501860fbc00287dd009618642c88509090e046c4d28047025a16742dd8d2f104905163008624814f00141db804b27025b7403a811b014e15c4097812281d7001410985970021025634c800480f701248af826e80d700547564011800a1a64a734007800a00441bf807b002e03acb3680ed02920514bbd98530dd2067408f8199059e001c0a580950e5a01aa04ac0052ef6614c0ce91810626089419e8fcd012a12ba0a5d463000905260758011074a0b2a0a2c01101d605dc0a2873f02910516002801101d601ec076966d1f3e1c9c08f40eb800a004407581450c7a2faa0a2c00501d600441bf89f2826738cc4eb40eb800a0044099837f01d64bba099c011028a050c0a2807b10ae04ca0a2c14b1afe051442b807a829700140a2807b1f3e215c0d74145828a539c7068004828b001403d8f9f30b501ee03d805482870e341f9412f8bbe181428d847c80f704bc374801100f604bc1098beb01da005408dc0052dba046c673812082734184002407b800a04bc008807b02261a64b364113800a028c9ae8d2727f20724a7a8699251d01ee002812f0022)))) (q (q (ReplayFast.packedGroup 6 0x20ec5db8025171100ee003800503e201ea00cc09d0fba003400280a301da30bc756865307de0062012cd55152d006600280a3000e1bd41ea8018802b0054012801b005600e61d28c2e805700341b98ae0804b0054002800d014603b400d8c2e802b00543fd80050e26003432e865b004a0f3c067801b0fba00ac07697271d5a26fc4e484091a2a515444880b906d900ae00a8025000a00341e780cf00361f7405d817d02f204d4079842b07de321475683a515b50096329800503da028c058800d01da077c5d9401b8de2001200ac005001a001c00a81b701da30bc0068007000a00540db80ed0fba16bc329801b009e5c9c75689c907de06342048d15003251540b78169042629ac2978075063607ac123809e803700140708212803350ec1f38d050c4500160128005056a1cb409482b6800b001c0128017001a006c86a813d0082006403f80050cae2904b9340198036435407f80390031006e01280170032003400380d50056006c24c859f0cae00ec37589d70082454c07683ef007d006e8b880190036018a015c025002e00ac32b859f0032001c006813d008203b401d8d4b13ae030c056403f9c5a0572015c007004a04f40208019041e003406a8093165a023c5f7815d1382603c66783e7265a1f842c3802b10461db437788110636580a015c059002d009600c800d000e009416582b5054a1cb439a8733056e050415086eb03b20cec1bc8066804b0064023802521aa126401586570dd600ec4eb89e522a6208c1f794510416087a01dc00d1c6222048a797270186068a015c047004a006486a80d5093245c400680070056006c01d86530bbe17ec0bb817f00de082c06181112e4e121c442403b800e0354006803b02ee02840bf403b800e12a437781110dda05c42a2808a80570954012c04700321bf400687fb00e259b403f803f0b3e195c375803b1032352c6b289c1137e00942058c8b199e3204015403f80e2011c006966d01120274003807f003220644e08c8b199e209c1f786ed00da003400380c3301e16fc01f84870399027610d80068113001c07f80190ca603140148089013a05740ed86d9007d0276006804d000e05dc047922501ee1bb436a84fe81130034003980f041a041c0474071808e0064006808900e2024c2cf8657013a03b4b938d4b1382030c66780ada37607fa04ec089008e01c404986570b3e0064377800d009e1bac00381a3014a28bc061980f0332624c6a589e308564a5c08f90ad09b9024e0828b7880e3022400c80d5001a001c0ec808f01da0574061809d2246006400381d900e2003407680890dd6011c049409d8032001c0ec8071001a03b404486eb008e195c049cb832d96320c5b886ef0032035404781cd093e1644003815d0dd60374a8187ab016a06fc18d906d0ff209d2044c01901aa011c0068007011201c404986ef013a177c0bb817f1446073204ec0d5001a001c04e815d0143603c106409d800e1bac0bb879d02221bb40b8820281270064023808900e2001c37580d5001a1644047815d039a603ca1d83e70406063c1ef87f90f51023e0038153027602d2044c00d000e01ce0d186ed301e0452038c0190dd6051a036c1db02ba05c40819602808f006400d804722e2018c86a40478032001c10780ff00730be4062401b8dd600660d780930032011c039801b002e04f432b8c2e803701cc0498019008e170ca7381af001a00e440c89c1137e27246678c81113e3454a2a821300361f740b98e0f1d5a194c022812d0b3a326c6bd806d0e4e2edc2048d9680db024c0398819137e320401c8019008e084c0d789c1199e170c00d81730ca6539c00687dd1c1e0114096859d113e35ec4e48d1528aa02b200dc00d1032272468a94551382333c64580070ea200a432b8e451faa454c70782190a761bfc1608e5a803306bc00c885730b5006603994e7035e0034003808f0fba0064096801b0312164430597271d5a27044df83ef199e320444f817300e2194c3938ae317922cdc904806d0d260b7c106401ba9ce06bc00392ef014a062c04787dd00e600640a18ead07de056407480750a5e20644e08ccf02e606340c280c9011226fc640812d007e1b4400d81650072028434986c91aaa26e43938555005a3d6a039c00d0255006604794e725de06bc00385f9027206242c881a90ae603d4042807302fe0224003829b02a60034b98809d20f200641dc4189831226fc640985500e1062600697268273001c052818b0271023ea7392ef035e001c0c98015011e06240ca929d03931be40684195801a5c9c5d489bf0e4e320410b8bbe831306bc97794e7000e064c05281398286084a047c0070326023c37c85f9000e0f5c0c4817700ea0654536943b07ce127422e81c9027106262fc84a70b1a173c2b98088822b082c09d87ab0dd60872015c02b022a2dea015c18904123c8401542218f6a08c46c4421fac96567c39695a0822b195c8a98e0f022a3f520b2c61b0a3e1892060c6ef0dda516c0b880c101ba1eac10e875302ca1e6210ec1d9022234f410141479766051c5d5420f81aa083c7c287ab01d205fa10dc0290425036606c85d08433167c15340298052054c2b896bb00510856215817906f10836a1d80210c4506de05281e1036e186c0bb41fb8a2e1d5a0f8c6010de61bd427f41e18dea079c37981710725) (ReplayFast.packedGroup 6 0x8e40008009002a39dc79b865d0cb627944f1895f199e266435a802d00a61d643ab806111a607bc28a8937092e1cac0b08706807300140d88039005500fe0738183253a19e40a9819d053a061c0e38040807300140c9802f253a1ca40e48204803b00140e181b1005600140e188c1002200fc013804504720004004802f03f207cc2ce804703c61e0c7d1801d0072299a00ec005000e07cc2ce8fa3000208e44a3801d009605cc4eb89d91c6226740fd8d928097001c006865f0cc2224a00ec007000a000411c81b1005a10244ec89d101e2267464082b10eae39dca05801c8073001c16d8439004200e2023c0050386009c01f8045002206c446080090e520814017859100d607040918ec70096186415481210642075404886050aea11ec692881113d631c427f8309110e0744064814908d5011601481a0807f00140e181b100560014003800d0b5e009c0e181b1118200bc01485dd04720004004803f06420754439969313c614cc667802d019500fe00280a5021e1212008c005038606c40158005000e0034023802f0022009c0e181b1118200fc022822d0642016411c8001001242b4439969313ca278c32e862d11da333ca52832f005a211202cc19300b101162fb81a9010a0294900818b242a05b40ee929d2732052a01fc005000e00340f181b1118207cc2cf8657007e016c11680ed0642018c34e869b00ce01143e7887310761e243c389e515962252022c007001a195c033859f14c6299c08680451c1d019e210800680c7001c32b859f13da47344f289e30f1238c44768ccf228e0cb46b785931fa9016e2ff80a52402485432740598bee4a742e486f902cd011e0038005005e175401381c3036223043008029007608e4000800908560c8421d8439010226344f18e77114e1584687872b046209740528374802300140e181b1002200aa022cacb13ad01063b5818f08090046003800d000a00bc0938027038623040e783f903e60c8401d803f0022391411c89e3215900fe002857e802301ac0e786031d8e012c0d384cd0022053a01dc005000e070c3008029047200040048039a15a00c604089e2805f001403b4027800a070c0d8802700571cac12e4027800a23bc460802b03e600c40f1802f045a009cc1e81f8804f001401888ef0032070c0d8802b0072009c24280050b220164022402f800a001c0e181b1005600c401c81f3004e23bc00c803b03f200fc34980470166013c93780a5077a18943118527005e01045178012808f00142c8804700b3194c1ef834d0f260c6c6cc4047814a0ef431286230a4e00bc02081f70025010605281c506f6188201fc007000a00340fc81c311823bc4922924313ca1e243c3866111ba0d0c448900f06660cc40dd403b800a0294018802b038606c401c802711de006446085d50156013c01d803f0ca60f7c1a680db06361f343e7827d0dee229c1248a69034a116a01fc0ab03c900ee0028007004e070c0d8802b007223bc00c80ab118204649214039800e00140f988c111de0fdc33386570b3e454c1998331069a490c4eb87cd0f9e1a747189159076900c60028007001a00ac0f98027118223bc21883f7038606c401881f90b3a00e41dd83c507220d0c4e886a10d3e24744f290ed1ade0f4cb72810d05d2299a01cc005036207042424031800a001c01581f3004e23bc1fb81c303620fe430183bb0cce180424285911d8e012c284847b084a3494312402b801a001c002802711de00643a888c108620fdc0d8802b006207e42d28697232a43ec922924307220cc44f289e30f12194c05288dd1236043c04184b9040900c6002802b11de006401381cf0ea2070c0d885f70352339c01880ed090a00140068007077608b446088ef08620fdc2c880f5055a0c6c40887b5069a5b9476489e30476246c7a980828063029403c402b800a23bc00c8027039e23040e185dd0392001401581f90b5e06c410280310d260392018c007001a10c41fb8ef1248a03e4921402b8bba17dc0ab4027800a23bc0d08019800a001c46080010012495a00ac005000e230411c8009249900360028256800f0844002c005002a001c374814c800f005409480050dd20054152800d05960e94002800702c605ec10a873f0542006401392bd00620a1a013c019002a00140b1817b0e7e0a8405182ef042a0a9400682cb01c20c3c14383411b1a03f44df8c81181a227c41d82211591006e3da89008033042400ac0050dd20054006801b0fba006430f966d1d5a30bc0cb83ef0ca6195c00286f5000a001c1ea820c80330054006966d0036289c0028027003202c2013c015032d00663298c2e802b00143748019002e005401585310cae006c0138c2e805700541c5801900a2001400686f10fba5c9c4e08ccf1046194c058867e804f00340c8401980aa005600286e9001a001c00a801710ae04f43ee804101da009c1e78007000a0054006813d008203b43ee86f503ce30bc756865307de07d42e8815902ba13bc1368c78802b001400a8019003600ec05183a30056195c01c403b8fba00340769727185e3ab44e089bf0cae19742048ccf190228545c1805b16f500660068005002a001c04e87dd00320e8c01583a51b1a30bc75689c90ca60f3c32f8661081234540f89455112200ec1b6802b1b1a26fc64089c1199e03ac0a884370e7e)) (q (ReplayFast.packedGroup 6 0x1644007848701f6134c1b084cf000220941f781e907cd000e00280cd003e008400a8591001e121c07d84b7036200440f9848f0046000411c81f90b3a005c0f188c1087200cc4eb89d913a22374476899d153a176c2f08837000607bc3ac400f800a001c0068011002e230400f802103f2078c0f9859d0f06033400a825d0742008c015800104720d7c0d88039001e00b44eb89dd1c62221c878805712a62242016c007001a00b46b782c91121003e00281f3152e20ec4f2895f1c6223b438385bb015e08040074039800a008c00080cd003e008400a825d03c6005c460801103e607e42ce8783036210e401989d713a2257c7188a9d0e0e364c5338207009500ce0028007001a10ac00880171182002400f802103f2078c0f9859d0f06033400a825d0742008c01588ef000208e40d8802d104a0b2455383ef0aaa0f9c0ad817504a6004a015c005000e0034000823903e616740d8868d0862495c4eb89d913a227743e48e310ef2320444390f100ae038a00ac0170012028c1268015014a013c14183df00f500860028009019a06c41878205035a0014003801f004203b400b8321045a0334004830f009e17540f188c1004608e4000802b11de07c432983df02e621cc06d831b13ae27443e58281121e32047218231008500ae0028007002e23049c88a0b248a495c0d98032804300140668009061e08140d881ad026e002200fc005002e00440048127003e07e401580b300421bc40028007064208b40f9859d118206c411c80010072197c330803b005a275c4e88e3111da32042dd832f004a22a4069403b800a003411681f30b3a225444888ab004a27944f18e31228e034c2dd402b800e001400881f3003e07e42ce8017024e033446081b10012046c5278021045a0c840118239004e00ac01cc005000e003411c81f30b3a06c40b98873239a275c3e587c90d4203ba015c005000e0e24116825d0b22002400881f303f2167400b86530cbe198401585b50092121c24780fb09a6133c00982db007200ec4f289e3199e451ca52802d00b900ee002800d000e0c8411688c11a0635540128a63112200d485d802c807301a437a80a880570014003800d064208b40fc81f30cbe1984015870704be081c132804b1122232401289e513d6243c443811706d5009600288c1004a0752015c005000e0c840fc88c113022624640888703aa340c6aa89530f96012c5334027800a001c47783bb21761a32011c6f10011008604a8008803f03341e58008803b1ba4004401180121ba40028125000a00440f188c1003e008411683210046001401082130362002408e801d03a5008e9b481f88043001400481b100420814460801f004607e40d6817d295605e2011c0210012033c1094021800a001c00f8213118200440d8800901464dac2c8860b0de201340fc850904721a5c0588653253a171c926819f033a366200fc01f00121bc437a81e103ce1bcc30d861702e2066c03a401f800a001c00688c10022078c0d885af11de084c010825d07ee10c41d08023045a0eec00f81f91b4624344878ccf12362794876802d19ba39ac87d8787030229aa00fc005000e08b421883f7001217dc08e8cb9199e246c876868d19ba0f4c3b687d30ca60a2400f4023800a06c4010825d0012084c01e810a80430014003821311de00440f18009002a08b400e81f91b46243466786f10d19007600481b5019d00560048137022500460178857000a001c00681b11182004412e821300be00541e4801d045a0c841c4802103f22ac44f289e3121e333c4cc8233005a014c4748023047200040b991950cba196c19788951122037c11e807d152d008e00a821300be00243e9803e80430014008825d0362002476e810a803b0014046810a802b0014109860f00be004446088ef0862005411683bb071200748ca81f8803b001c21881fd00ca32e200ac131042500460e782128013002442b802e8013001400388c10022005401081f3001207e434b86eb005500260028007002a00840f98657004e0f24460801d0472000400480231c1e21cc2bc869d0d36275c4ec842b064210dc21c8e31133a06ac44b875903c607bc0b580c7229d00ae00080090045008600280270022070c107825d04c601da00ac005002223040e1801503f2009c01581f30b3a011411c8001001200c401082050fd2029c0394031800a001c00681f307922304116832103aa21cca2489e30cbe19841968ccf133220943ac83ef08120a2444887fd26890086002800700220054013802b008a08e400088c1001200bc0ec8087007200ec215844710760084018403b82ee0f9c0b4980f030e01d201cc5910bbe12a437686ef01f63bcc27f402b800a009c00881c3041e097411a84ab0396036200ac00500222304013821b002a0304190803b00ed00560028011004e070c107801504b9009e00288ef003200763758010802b1cdc0808204802300140e181b10056001c0068005007206c400881f91182007434b81f30cae00540d081c3184208142c880270792010476b8a3300460fbc204840b13ca278c3b6878710f623741a1892f2662231482e8155016e0f9c0af81a5012e070422e4041800a001c0d8801103f2230400e803903e6195c0e1809b0e2a3a6a01cc005000e003400881f91182007434b85a5004e070c0d885af0072) (q (ReplayFast.packedGroup 5 0x140588076802700041c580110012135400f86f50fd61fb436280130bea1bcc938400b801e000c00d8001002200640038005002e003400581b10f6a1eec3de801d03e6167c32b817313ae274471888dd125a1cec1028051045a007c0fc813f065a0cbc010848f09b600d400a83b48043001c0028017130a07ca00fc0090002035c17f80be802b1a5469b8014803b000400780170022001400487b501ae0e2c37a81d70e1607e42d2802700ee079c30580d1035219e4042817e802f005c008401b801e001411c4019801e001c00080050d21003e378800880171c4c004c0050006070c1308001000a001c001800d003a07cc00486fd001e08b40e184e5003e1a4411c801b04ba029c0f180ed0032005c2cf86570af2208c197832d13ae27644ee8e31133a221c3e38eeb0a2a143c438800b086616f48198c1707b100660008003000e00140e182390f6e1a4400e81f3001e2304190801903aa21ccb4988ef13ca194c32b850b00ee051401888130685007e3758008803b00140018001006e070a00dc0050132000a00ac0070cae167c1fa932a801f001400181c3001e0982008c00100a9003e0018005000e003c00b801503e6195c008882313ae38c400481c30e62097480181a2802b000c0028009038606e405e400f800e00140018009038623043df802f001e004492b88ef07c6001400381f3014a03540d1820b014e1bbc0b680c3301e0fbc37592151ebe35dc09740118002001400380090dd61a42007c001000600140e180090a4a0f8a004c001035d000e00080050451000600e802f10ae0014003800d002a08b4000801103e62304190800303f22ac464289e301fa3912001c007000a0054460802f045a00440f980010cae002400191cd10461a4c4eb8bff1c62003a00ac007000a00440008003002a02cc0f986570266208a00ac00300020054003800503f20024051801103e6195c41189d71c6223746c98487005e164442b80fb2976230200ac00500121f0403b400f81663f52000c005001a00840fc801f03c6000411680fd01da005c19088c1002200240f9859d0f0603340d88003001e23bc0148239232e0cbc1968015005a009454b886d13ca5a4c23b905a802b0014190822d1182275c4e8890f11ba32041b585e100360752007c00713a65532001c007149e0022000c0050042007c066801504ba17940028007001a008c11c801f03c60334010801504ba0e8400b88c1002207cc0fc859d0f0606c40078495000600044eb89d113ba38c4640888721e220ec4a98a1a800300140038011002e2304004801f004207e40f181f30b3a1e0c066801504ba0e84011802b11de) (ReplayFast.packedGroup 2 0x486e900020e2c0008011001e001c002801b001a000c00c8017001606c42728051045a004c0f986570af205cc195832d13ae276471889ad133a0084626918b091e1254289803511ca252c0de40138002005c002800f00120044009805101ae07e42d28077004e005494e867901b6079c0bf40158012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476676 : (runProg 6 (evenMask 217) (s2476676,get4 s2476676 0) p2476676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h113 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476676 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u52 Z2872 52),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z849,Z3905,Z849,Z849⟩,Z1491,Z2255⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3333,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1000 u116 116),Z3974,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1679 65),Z2371⟩,⟨⟨Z493,Z3564,Z493,Z493⟩,⟨(R u71 Z1153 71),Z4042,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1847,(R u52 Z2554 52)⟩,⟨⟨(R u6 Z642 6),Z3775,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u32 Z1376 32),Z4121,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2038,Z2766⟩⟩,⟨⟨⟨Z35,Z3178,Z35,Z35⟩,⟨Z882,(R Z3923 u48 48),Z882,Z882⟩,(R Z1528 u96 96),Z2271⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3385,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3992,Z1045,Z1045⟩,Z1724,Z2401⟩,⟨⟨Z524,Z3602,Z524,Z524⟩,⟨(R Z1214 u96 96),Z4059,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1886,Z2639⟩,⟨⟨(R u70 Z679 70),Z3811,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u32 Z1392 32),Z4137,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u57 Z2072 57),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z3940,Z921,Z921⟩,Z1550,Z2304⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3443,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z4008,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1754,Z2424⟩,⟨⟨Z564,Z3656,Z564,Z564⟩,⟨Z1275,Z4076,Z1275,Z1275⟩,(R u70 Z1938 70),(R u52 Z2662 52)⟩,⟨⟨(R u71 Z721 71),Z3859,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1423 u96 96),Z4153,(R Z1423 u96 96),(R Z1423 u96 96)⟩,Z2154,Z2814⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 Z3311 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u52 Z958 52),Z3958,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u32 Z1590 32),Z2348⟩,⟨⟨Z457,Z3517,Z457,Z457⟩,⟨(R u7 Z1118 7),Z4025,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1796,(R u128 Z2478 128)⟩,⟨⟨(R Z602 u5 5),Z3721,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1325,(R Z4105 u48 48),Z1325,Z1325⟩,(R u7 Z1976 7),(R u113 Z2733 113)⟩,⟨⟨(R Z790 u96 96),Z3881,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1462,(R (R Z2194 u44 44) u59 59),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z2894 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3909,Z860,Z860⟩,(R u32 Z1496 32),Z2259⟩,⟨⟨(R u71 Z308 71),Z3341,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3978,Z1004,Z1004⟩,Z1695,Z2377⟩,⟨⟨Z501,Z3570,Z501,Z501⟩,⟨Z1163,Z4046,Z1163,Z1163⟩,(R Z1851 u116 116),(R u113 Z2573 113)⟩,⟨⟨(R u6 Z650 6),Z3783,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1380 32),Z4125,(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2045,Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3183 u58 58) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3927,Z892,Z892⟩,(R Z1533 u96 96),Z2278⟩,⟨⟨Z368,Z3412,Z368,Z368⟩,⟨(R Z1055 u69 69),Z3996,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1731,Z2410⟩,⟨⟨Z528,Z3616,Z528,Z528⟩,⟨(R u57 Z1226 57),Z4063,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1900 u69 69),(R u52 Z2650 52)⟩,⟨⟨(R u7 Z691 7),Z3825,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1399,(R Z4141 u48 48),Z1399,Z1399⟩,(R u57 Z2080 57),Z2800⟩⟩,⟨⟨⟨Z164,(R u128 Z3247 128),Z164,Z164⟩,⟨Z929,Z3944,Z929,Z929⟩,Z1572,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z431,Z3470,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4012,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1771,Z2430⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,⟨(R Z1293 u58 58),Z4081,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1946 70),(R u52 Z2666 52)⟩,⟨⟨(R u71 Z729 71),Z3863,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1428,Z4157,Z1428,Z1428⟩,(R (R Z2164 u105 105) u122 122),Z2820⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u128 (R Z3315 u96 96) 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z972,Z3962,Z972,Z972⟩,(R (R u32 Z1610 32) u64 64),Z2357⟩,⟨⟨Z466,Z3524,Z466,Z466⟩,⟨(R u7 Z1126 7),Z4029,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1803,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨Z616,Z3735,Z616,Z616⟩,⟨(R Z1346 u59 59),Z4109,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1991 71),(R u113 Z2745 113)⟩,⟨⟨(R u1 Z798 1),Z3885,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),Z2203,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2908 u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z870,Z3915,Z870,Z870⟩,Z1506,Z2263⟩,⟨⟨(R u71 Z312 71),Z3372,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3982,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1704,Z2381⟩,⟨⟨Z507,Z3577,Z507,Z507⟩,⟨(R u32 Z1178 32),Z4051,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1864,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1384,Z4129,Z1384,Z1384⟩,Z2054,Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3200 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3931,Z898,Z898⟩,(R u32 Z1538 32),Z2287⟩,⟨⟨(R u1 Z377 1),Z3425,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),(R Z4000 u48 48),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1742,Z2414⟩,⟨⟨(R Z551 u44 44),Z3629,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1234 57),Z4068,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1912 6),(R u52 Z2654 52)⟩,⟨⟨(R u7 Z700 7),Z3833,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1409,(R Z4145 u48 48),Z1409,Z1409⟩,Z2122,Z2804⟩⟩,⟨⟨⟨Z190,(R u128 Z3293 128),Z190,Z190⟩,⟨Z939,Z3948,Z939,Z939⟩,Z1578,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z440,Z3491,Z440,Z440⟩,⟨(R u70 Z1099 70),Z4016,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1777,Z2434⟩,⟨⟨Z578,Z3708,Z578,Z578⟩,⟨Z1307,Z4085,Z1307,Z1307⟩,(R u70 Z1951 70),Z2700⟩,⟨⟨Z739,Z3873,Z739,Z739⟩,⟨Z1449,Z4161,Z1449,Z1449⟩,(R (R Z2168 u105 105) u122 122),Z2829⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3319,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z3966,Z982,Z982⟩,Z1640,Z2361⟩,⟨⟨Z473,Z3545,Z473,Z473⟩,⟨Z1132,Z4033,Z1132,Z1132⟩,Z1829,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨Z625,Z3743,Z625,Z625⟩,⟨Z1356,Z4113,Z1356,Z1356⟩,(R u71 Z2000 71),Z2755⟩,⟨⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1482 32),(R (R Z2220 u105 105) u123 123),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3919,Z875,Z875⟩,Z1516,Z2267⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3378,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z3986,Z1034,Z1034⟩,Z1716,Z2395⟩,⟨⟨Z516,Z3589,Z516,Z516⟩,⟨Z1196,(R Z4055 u48 48),Z1196,Z1196⟩,(R Z1875 u5 5),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3803,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u32 Z1388 32),Z4133,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2062,Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3935,Z907,Z907⟩,(R u32 Z1543 32),(R Z2297 u61 61)⟩,⟨⟨(R u1 Z386 1),Z3434,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z4004,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1748,Z2419⟩,⟨⟨Z557,Z3642,Z557,Z557⟩,⟨Z1270,Z4072,Z1270,Z1270⟩,(R u6 Z1923 6),(R u52 Z2658 52)⟩,⟨⟨(R u7 Z706 7),Z3840,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1416,Z4149,Z1416,Z1416⟩,(R (R Z2140 u44 44) u58 58),Z2808⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u128 Z3301 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z950,Z3952,Z950,Z950⟩,(R Z1583 u96 96),Z2336⟩,⟨⟨Z450,Z3501,Z450,Z450⟩,⟨Z1105,Z4021,Z1105,Z1105⟩,Z1786,(R u128 Z2471 128)⟩,⟨⟨Z590,Z3715,Z590,Z590⟩,⟨(R (R Z1319 u89 89) u122 122),Z4089,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1968 7),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z772,Z3877,Z772,Z772⟩,⟨(R Z1453 u61 61),Z4165,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2185,Z2836⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3325,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z991,Z3970,Z991,Z991⟩,(R Z1661 u49 49),Z2366⟩,⟨⟨Z480,Z3553,Z480,Z480⟩,⟨(R u71 Z1146 71),Z4038,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1836,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R Z631 u69 69),Z3754,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4117,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2005,Z2760⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3901,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1486,Z2251,Z2858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2883 u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z854,Z3906,Z854,Z854⟩,(R u32 Z1492 32),Z2256⟩,⟨⟨(R u71 Z301 71),Z3335,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1001 u116 116),Z3975,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u113 (R u65 Z1682 65) 113),Z2372⟩,⟨⟨Z495,Z3566,Z495,Z495⟩,⟨(R u71 Z1155 71),Z4043,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1848 u116 116),(R u52 Z2557 52)⟩,⟨⟨(R u6 Z644 6),Z3776,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1377,Z4122,Z1377,Z1377⟩,Z2040,Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,(R Z3924 u48 48),Z884,Z884⟩,(R Z1529 u96 96),Z2274⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3386,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3993,Z1048,Z1048⟩,Z1725,(R Z2404 u48 48)⟩,⟨⟨Z525,Z3613,Z525,Z525⟩,⟨(R u57 Z1220 57),Z4060,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1889,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z682,Z3816,Z682,Z682⟩,⟨(R u32 Z1393 32),Z4138,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u57 Z2074 57),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3941,Z925,Z925⟩,Z1552,Z2306⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,⟨Z1079,Z4009,Z1079,Z1079⟩,Z1760,Z2425⟩,⟨⟨Z567,Z3660,Z567,Z567⟩,⟨Z1277,Z4078,Z1277,Z1277⟩,(R u70 Z1940 70),(R u52 Z2663 52)⟩,⟨⟨(R u71 Z723 71),Z3860,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1424 u96 96),Z4154,(R Z1424 u96 96),(R Z1424 u96 96)⟩,Z2156,Z2815⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 (R Z3312 u96 96) 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u52 Z960 52),Z3959,(R u52 Z960 52),(R u52 Z960 52)⟩,(R u32 Z1595 32),(R Z2351 u48 48)⟩,⟨⟨Z459,Z3519,Z459,Z459⟩,⟨(R u7 Z1120 7),Z4026,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1798,(R u128 Z2480 128)⟩,⟨⟨Z610,Z3722,Z610,Z610⟩,⟨Z1339,Z4106,Z1339,Z1339⟩,(R u7 Z1977 7),Z2736⟩,⟨⟨(R Z791 u96 96),Z3882,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1468,(R (R Z2195 u44 44) u59 59),Z2841⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3910,Z863,Z863⟩,(R u32 Z1497 32),Z2260⟩,⟨⟨(R u71 Z309 71),Z3351,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z3979,Z1013,Z1013⟩,Z1698,Z2378⟩,⟨⟨Z503,Z3572,Z503,Z503⟩,⟨(R u32 Z1168 32),Z4047,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1852,(R u113 Z2574 113)⟩,⟨⟨(R u6 Z651 6),Z3784,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u32 Z1381 32),Z4126,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2048,Z2776⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3928,Z894,Z894⟩,Z1534,Z2280⟩,⟨⟨(R u1 Z370 1),Z3415,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z3997,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1733,Z2411⟩,⟨⟨Z530,Z3619,Z530,Z530⟩,⟨(R u57 Z1229 57),Z4065,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1901 u69 69),(R u52 Z2651 52)⟩,⟨⟨(R u7 Z694 7),Z3827,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1403,(R Z4142 u48 48),Z1403,Z1403⟩,(R u57 Z2081 57),Z2801⟩⟩,⟨⟨⟨Z187,(R (R Z3263 u123 123) u125 125),Z187,Z187⟩,⟨Z931,Z3945,Z931,Z931⟩,Z1573,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z433,Z3471,Z433,Z433⟩,⟨(R u70 Z1093 70),Z4013,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1773,Z2431⟩,⟨⟨Z575,Z3691,Z575,Z575⟩,⟨(R Z1294 u58 58),(R Z4082 u48 48),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1947 70),(R u52 Z2667 52)⟩,⟨⟨(R u71 Z730 71),Z3864,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1433,Z4158,Z1433,Z1433⟩,(R Z2165 u105 105),Z2821⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 (R Z3316 u96 96) 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z978,(R Z3963 u48 48),Z978,Z978⟩,(R (R u32 Z1611 32) u64 64),Z2358⟩,⟨⟨Z468,Z3531,Z468,Z468⟩,⟨(R u7 Z1127 7),Z4030,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1821 u44 44),(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z618,Z3737,Z618,Z618⟩,⟨(R Z1347 u59 59),Z4110,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z804 1),Z3886,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1479 u89 89) u125 125),Z2214,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2928 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,Z3916,Z871,Z871⟩,Z1512,Z2264⟩,⟨⟨(R u71 Z313 71),Z3373,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z3983,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,Z2382⟩,⟨⟨Z510,Z3578,Z510,Z510⟩,⟨(R u32 Z1181 32),Z4052,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1866,Z2594⟩,⟨⟨(R u70 Z667 70),Z3793,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1385,Z4130,Z1385,Z1385⟩,Z2059,Z2783⟩⟩,⟨⟨⟨Z88,(R (R Z3209 u122 122) u125 125),Z88,Z88⟩,⟨Z900,Z3932,Z900,Z900⟩,(R u32 Z1539 32),Z2289⟩,⟨⟨(R u1 Z379 1),Z3427,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1065 6),Z4001,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1744,Z2415⟩,⟨⟨(R Z552 u44 44),Z3632,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1235 57),(R Z4069 u48 48),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1914 6),(R u52 Z2655 52)⟩,⟨⟨(R u7 Z701 7),Z3835,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1410,(R Z4146 u48 48),Z1410,Z1410⟩,Z2124,Z2805⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 Z3295 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z942,Z3949,Z942,Z942⟩,Z1579,Z2329⟩,⟨⟨Z442,Z3495,Z442,Z442⟩,⟨(R u70 Z1100 70),Z4017,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1778,(R u128 Z2464 128)⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,⟨Z1312,Z4086,Z1312,Z1312⟩,Z1952,Z2703⟩,⟨⟨(R u32 Z745 32),Z3874,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R Z1450 u61 61),Z4162,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2169 u122 122),Z2833⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3320,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z985,Z3967,Z985,Z985⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨Z474,Z3546,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4034,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1830,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R Z627 u69 69),Z3746,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1365,Z4114,Z1365,Z1365⟩,(R u71 Z2002 71),Z2756⟩,⟨⟨(R u65 Z824 65),Z3898,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1483 32),(R Z2221 u123 123),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z3097 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3920,Z876,Z876⟩,Z1517,Z2268⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3380,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3987,Z1035,Z1035⟩,Z1720,Z2396⟩,⟨⟨Z519,Z3591,Z519,Z519⟩,⟨Z1202,Z4056,Z1202,Z1202⟩,Z1880,(R u113 Z2632 113)⟩,⟨⟨(R u70 Z674 70),Z3805,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1389,Z4134,Z1389,Z1389⟩,Z2063,Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z3936,Z913,Z913⟩,(R u32 Z1544 32),(R Z2299 u61 61)⟩,⟨⟨(R u65 Z396 65),Z3437,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z4005,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1749,Z2420⟩,⟨⟨Z561,Z3644,Z561,Z561⟩,⟨Z1271,Z4073,Z1271,Z1271⟩,(R u6 Z1924 6),(R u52 Z2659 52)⟩,⟨⟨(R u71 Z714 71),Z3841,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1417,Z4150,Z1417,Z1417⟩,(R (R Z2141 u44 44) u58 58),Z2809⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3302 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3955,Z951,Z951⟩,(R Z1584 u96 96),Z2337⟩,⟨⟨Z451,Z3505,Z451,Z451⟩,⟨Z1110,Z4022,Z1110,Z1110⟩,Z1789,(R u128 Z2473 128)⟩,⟨⟨Z596,Z3716,Z596,Z596⟩,⟨(R (R Z1320 u89 89) u122 122),Z4102,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1971 7),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z778,Z3878,Z778,Z778⟩,⟨(R Z1454 u61 61),Z4166,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2191 u44 44) u59 59),Z2837⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3327,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z994,Z3971,Z994,Z994⟩,(R u65 Z1670 65),Z2367⟩,⟨⟨Z481,Z3555,Z481,Z481⟩,⟨(R u71 Z1148 71),Z4039,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1838,(R u113 Z2537 113)⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,⟨(R Z1373 u123 123),Z4118,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2011,Z2761⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3902,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1487,Z2252,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z2887 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3907,Z856,Z856⟩,(R u32 Z1493 32),Z2257⟩,⟨⟨(R u71 Z302 71),Z3337,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1002 u116 116),Z3976,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u113 (R u65 Z1685 65) 113),Z2374⟩,⟨⟨Z496,Z3568,Z496,Z496⟩,⟨(R u71 Z1156 71),Z4044,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1849 u116 116),Z2560⟩,⟨⟨(R u6 Z647 6),Z3778,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1378,Z4123,Z1378,Z1378⟩,Z2042,Z2768⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3925,Z886,Z886⟩,(R Z1530 u96 96),Z2275⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3388,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3994,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1727,(R Z2406 u48 48)⟩,⟨⟨Z526,Z3614,Z526,Z526⟩,⟨(R u57 Z1223 57),Z4061,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1892,(R u52 Z2648 52)⟩,⟨⟨Z686,Z3817,Z686,Z686⟩,⟨(R u32 Z1394 32),Z4139,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u57 Z2076 57),Z2796⟩⟩,⟨⟨⟨Z141,(R u128 Z3245 128),Z141,Z141⟩,⟨Z926,Z3942,Z926,Z926⟩,Z1553,Z2311⟩,⟨⟨Z424,Z3446,Z424,Z424⟩,⟨(R u70 Z1086 70),Z4010,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,Z2427⟩,⟨⟨Z568,Z3661,Z568,Z568⟩,⟨(R Z1291 u58 58),Z4079,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1941 70),(R u52 Z2664 52)⟩,⟨⟨(R u71 Z726 71),Z3861,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1426 u96 96),Z4155,(R Z1426 u96 96),(R Z1426 u96 96)⟩,Z2158,Z2817⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 (R Z3313 u96 96) 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u52 Z964 52),Z3960,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u32 Z1601 32),(R Z2353 u48 48)⟩,⟨⟨Z460,Z3521,Z460,Z460⟩,⟨(R u7 Z1122 7),Z4027,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1799,(R u128 Z2481 128)⟩,⟨⟨Z612,Z3724,Z612,Z612⟩,⟨(R Z1344 u59 59),Z4107,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1978 7),(R u113 Z2738 113)⟩,⟨⟨Z792,Z3883,Z792,Z792⟩,(R (R Z1476 u89 89) u125 125),(R Z2196 u59 59),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z2899 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z3911,Z866,Z866⟩,Z1499,Z2261⟩,⟨⟨(R u71 Z310 71),Z3352,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z3980,Z1019,Z1019⟩,Z1699,Z2379⟩,⟨⟨Z504,Z3574,Z504,Z504⟩,⟨(R u32 Z1172 32),Z4048,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1857,(R u113 Z2577 113)⟩,⟨⟨(R u6 Z653 6),Z3786,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u32 Z1382 32),Z4127,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2049,Z2780⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z3198 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3929,Z895,Z895⟩,(R u32 Z1535 32),Z2281⟩,⟨⟨(R u1 Z373 1),Z3417,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z3998,Z1057,Z1057⟩,Z1736,Z2412⟩,⟨⟨Z548,Z3620,Z548,Z548⟩,⟨(R u57 Z1231 57),Z4066,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1904 u69 69),(R u52 Z2652 52)⟩,⟨⟨(R u7 Z695 7),Z3829,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1404,(R Z4143 u48 48),Z1404,Z1404⟩,(R u57 Z2083 57),Z2802⟩⟩,⟨⟨⟨Z188,(R u128 Z3291 128),Z188,Z188⟩,⟨Z933,Z3946,Z933,Z933⟩,Z1575,(R Z2326 u125 125)⟩,⟨⟨Z434,Z3472,Z434,Z434⟩,⟨(R u70 Z1095 70),Z4014,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1774,Z2432⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,⟨(R Z1295 u58 58),Z4083,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1949 70),(R u52 Z2672 52)⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1440,Z4159,Z1440,Z1440⟩,(R (R Z2166 u105 105) u122 122),Z2823⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3317,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z979,(R Z3964 u48 48),Z979,Z979⟩,(R (R u32 Z1612 32) u64 64),Z2359⟩,⟨⟨Z469,Z3534,Z469,Z469⟩,⟨(R u7 Z1129 7),Z4031,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1826,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z619,Z3739,Z619,Z619⟩,⟨Z1353,Z4111,Z1353,Z1353⟩,(R u71 Z1997 71),Z2753⟩,⟨⟨(R u1 Z806 1),Z3895,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3917,Z872,Z872⟩,Z1513,Z2265⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3375,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1030 u5 5),Z3984,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1710,Z2393⟩,⟨⟨Z512,Z3579,Z512,Z512⟩,⟨Z1186,Z4053,Z1186,Z1186⟩,Z1869,(R u52 Z2600 52)⟩,⟨⟨(R u70 Z668 70),Z3795,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u32 Z1386 32),Z4131,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2060,Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3211,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3933,Z902,Z902⟩,(R u32 Z1540 32),Z2291⟩,⟨⟨(R u1 Z382 1),Z3432,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1067 6),Z4002,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1745,Z2416⟩,⟨⟨(R Z553 u44 44),Z3633,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1237,Z4070,Z1237,Z1237⟩,(R u6 Z1915 6),(R u52 Z2656 52)⟩,⟨⟨(R u7 Z703 7),Z3837,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1411,Z4147,Z1411,Z1411⟩,Z2135,Z2806⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 Z3296 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z945,Z3950,Z945,Z945⟩,(R Z1581 u96 96),Z2334⟩,⟨⟨Z443,Z3498,Z443,Z443⟩,⟨(R u70 Z1102 70),Z4018,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1780,(R u128 Z2467 128)⟩,⟨⟨Z580,Z3712,Z580,Z580⟩,⟨(R (R Z1317 u89 89) u122 122),Z4087,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1958,Z2704⟩,⟨⟨(R u32 Z751 32),Z3875,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R Z1451 u61 61),Z4163,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2170,Z2834⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3321,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z988,Z3968,Z988,Z988⟩,(R u1 Z1647 1),Z2363⟩,⟨⟨Z477,Z3547,Z477,Z477⟩,⟨(R u71 Z1142 71),Z4036,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1832,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4115 u48 48),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2003 71),Z2757⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3899,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R u32 Z1484 32),(R (R Z2222 u105 105) u123 123),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3921,Z878,Z878⟩,Z1525,Z2269⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3382,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,Z3988,Z1039,Z1039⟩,Z1721,Z2398⟩,⟨⟨Z521,Z3593,Z521,Z521⟩,⟨(R Z1210 u96 96),Z4057,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1881,(R u113 Z2633 113)⟩,⟨⟨(R u70 Z676 70),Z3806,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1390,Z4135,Z1390,Z1390⟩,(R u57 Z2067 57),Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z916,Z3937,Z916,Z916⟩,Z1547,(R Z2301 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3439,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z4006,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,Z2421⟩,⟨⟨Z562,Z3645,Z562,Z562⟩,⟨Z1272,Z4074,Z1272,Z1272⟩,(R u6 Z1925 6),(R u52 Z2660 52)⟩,⟨⟨(R u71 Z717 71),Z3854,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1421,Z4151,Z1421,Z1421⟩,(R Z2142 u58 58),Z2810⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z3304 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z3956,Z952,Z952⟩,(R Z1585 u96 96),Z2339⟩,⟨⟨Z453,Z3508,Z453,Z453⟩,⟨(R u7 Z1113 7),Z4023,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1794,(R u128 Z2475 128)⟩,⟨⟨Z599,Z3718,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4103,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1973 7),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R Z786 u96 96),Z3879,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨Z1456,Z4167,Z1456,Z1456⟩,(R Z2192 u44 44),Z2838⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3328,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3972,Z998,Z998⟩,(R u65 Z1673 65),Z2368⟩,⟨⟨Z484,Z3559,Z484,Z484⟩,⟨(R u71 Z1150 71),(R Z4040 u48 48),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1840,Z2541⟩,⟨⟨(R u6 Z635 6),Z3757,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4119,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z2033 u48 48),Z2762⟩,⟨⟨Z845,Z3903,Z845,Z845⟩,Z1488,Z2253,(R u52 Z2860 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z2893 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z3908,Z858,Z858⟩,(R u32 Z1494 32),Z2258⟩,⟨⟨(R u71 Z303 71),Z3339,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1003 u116 116),Z3977,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1693,Z2376⟩,⟨⟨Z500,Z3569,Z500,Z500⟩,⟨Z1158,Z4045,Z1158,Z1158⟩,(R Z1850 u116 116),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u6 Z648 6),Z3780,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1379,(R Z4124 u48 48),Z1379,Z1379⟩,Z2043,Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3926,Z889,Z889⟩,(R Z1531 u96 96),Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3390,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3995,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1730,Z2409⟩,⟨⟨Z527,Z3615,Z527,Z527⟩,⟨(R u57 Z1225 57),Z4062,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1895,(R u52 Z2649 52)⟩,⟨⟨(R u7 Z688 7),Z3823,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1395,(R Z4140 u48 48),Z1395,Z1395⟩,(R u57 Z2078 57),Z2797⟩⟩,⟨⟨⟨Z161,(R u128 Z3246 128),Z161,Z161⟩,⟨Z928,Z3943,Z928,Z928⟩,Z1571,Z2317⟩,⟨⟨Z425,Z3469,Z425,Z425⟩,⟨(R u70 Z1089 70),Z4011,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1769,Z2429⟩,⟨⟨Z569,Z3663,Z569,Z569⟩,⟨(R Z1292 u58 58),Z4080,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1944 70),(R u52 Z2665 52)⟩,⟨⟨(R u71 Z727 71),Z3862,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1427 u96 96),Z4156,(R Z1427 u96 96),(R Z1427 u96 96)⟩,Z2161,Z2818⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 (R Z3314 u96 96) 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u52 Z970 52),Z3961,(R u52 Z970 52),(R u52 Z970 52)⟩,(R (R u32 Z1609 32) u64 64),Z2356⟩,⟨⟨Z463,Z3522,Z463,Z463⟩,⟨(R u7 Z1124 7),Z4028,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u52 Z1802 52),Z2483⟩,⟨⟨Z613,Z3733,Z613,Z613⟩,⟨(R Z1345 u59 59),Z4108,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1988 71),(R u113 Z2739 113)⟩,⟨⟨(R u1 Z795 1),Z3884,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1477 u89 89) u125 125),Z2201,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z2900 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3912,Z868,Z868⟩,Z1500,Z2262⟩,⟨⟨(R u71 Z311 71),Z3353,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z3981,Z1022,Z1022⟩,Z1701,Z2380⟩,⟨⟨Z506,Z3575,Z506,Z506⟩,⟨(R u32 Z1174 32),Z4049,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1860,Z2586⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1383,Z4128,Z1383,Z1383⟩,Z2051,Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3199 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3930,Z896,Z896⟩,(R u32 Z1537 32),Z2283⟩,⟨⟨(R u1 Z376 1),Z3422,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),(R Z3999 u48 48),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1741,Z2413⟩,⟨⟨(R Z550 u44 44),Z3625,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1232 57),Z4067,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1905,(R u52 Z2653 52)⟩,⟨⟨(R u7 Z697 7),Z3830,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1405,(R Z4144 u48 48),Z1405,Z1405⟩,Z2117,Z2803⟩⟩,⟨⟨⟨Z189,(R u128 Z3292 128),Z189,Z189⟩,⟨Z935,Z3947,Z935,Z935⟩,Z1576,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z437,Z3488,Z437,Z437⟩,⟨(R u70 Z1097 70),Z4015,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1775,Z2433⟩,⟨⟨Z577,Z3707,Z577,Z577⟩,⟨Z1306,Z4084,Z1306,Z1306⟩,(R u70 Z1950 70),(R u52 Z2673 52)⟩,⟨⟨Z735,Z3868,Z735,Z735⟩,⟨Z1442,Z4160,Z1442,Z1442⟩,(R (R Z2167 u105 105) u122 122),Z2824⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3318,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z3965,Z980,Z980⟩,(R (R u32 Z1613 32) u64 64),Z2360⟩,⟨⟨Z472,Z3540,Z472,Z472⟩,⟨(R u7 Z1130 7),Z4032,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1827,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨Z622,Z3742,Z622,Z622⟩,⟨Z1354,Z4112,Z1354,Z1354⟩,(R u71 Z1999 71),Z2754⟩,⟨⟨(R u1 Z809 1),Z3896,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1481,(R (R Z2219 u105 105) u123 123),Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3918,Z873,Z873⟩,Z1514,Z2266⟩,⟨⟨Z315,Z3376,Z315,Z315⟩,⟨Z1032,Z3985,Z1032,Z1032⟩,Z1715,Z2394⟩,⟨⟨Z513,Z3581,Z513,Z513⟩,⟨Z1193,Z4054,Z1193,Z1193⟩,(R Z1874 u5 5),(R u52 Z2601 52)⟩,⟨⟨(R u70 Z670 70),Z3801,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u32 Z1387 32),(R Z4132 u48 48),(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2061,Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3231,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z3934,Z903,Z903⟩,(R u32 Z1541 32),Z2294⟩,⟨⟨(R u1 Z385 1),Z3433,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),Z4003,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,Z2418⟩,⟨⟨Z556,Z3641,Z556,Z556⟩,⟨Z1269,Z4071,Z1269,Z1269⟩,(R u6 Z1920 6),(R u52 Z2657 52)⟩,⟨⟨(R u7 Z704 7),Z3839,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1415,Z4148,Z1415,Z1415⟩,(R (R Z2138 u44 44) u58 58),Z2807⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 Z3298 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z3951,Z947,Z947⟩,(R Z1582 u96 96),Z2335⟩,⟨⟨Z448,Z3500,Z448,Z448⟩,⟨(R u70 Z1103 70),Z4020,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1783,(R u128 Z2469 128)⟩,⟨⟨Z583,Z3713,Z583,Z583⟩,⟨(R (R Z1318 u89 89) u122 122),Z4088,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1967 7),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R Z761 u48 48),Z3876,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨(R Z1452 u61 61),Z4164,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2183,Z2835⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3322,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z989,Z3969,Z989,Z989⟩,(R u1 Z1653 1),Z2365⟩,⟨⟨Z478,Z3550,Z478,Z478⟩,⟨(R u71 Z1144 71),Z4037,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1834,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R Z630 u69 69),Z3750,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4116,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2004 71),Z2758⟩,⟨⟨(R u65 Z830 65),Z3900,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1485 32),Z2250,Z2857⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3158,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3922,Z880,Z880⟩,Z1526,Z2270⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3384,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z3991,Z1041,Z1041⟩,Z1722,Z2399⟩,⟨⟨Z522,Z3596,Z522,Z522⟩,⟨(R Z1213 u96 96),Z4058,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1883,(R u113 Z2636 113)⟩,⟨⟨(R u70 Z677 70),Z3808,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1391,Z4136,Z1391,Z1391⟩,(R u57 Z2070 57),Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3235 u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,Z3938,Z919,Z919⟩,Z1549,(R Z2302 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3441,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z4007,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1752,Z2422⟩,⟨⟨Z563,Z3651,Z563,Z563⟩,⟨Z1274,Z4075,Z1274,Z1274⟩,(R u70 Z1935 70),(R u52 Z2661 52)⟩,⟨⟨(R u71 Z720 71),Z3858,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1422 u96 96),Z4152,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R (R Z2143 u44 44) u58 58),Z2811⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z3307 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u52 Z955 52),Z3957,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u32 Z1589 32),Z2346⟩,⟨⟨Z454,Z3509,Z454,Z454⟩,⟨(R u7 Z1116 7),(R Z4024 u48 48),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1795,(R u128 Z2477 128)⟩,⟨⟨(R Z601 u5 5),Z3719,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4104,Z1322,Z1322⟩,(R u7 Z1974 7),(R u113 Z2732 113)⟩,⟨⟨(R Z789 u96 96),Z3880,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1457,(R (R Z2193 u44 44) u59 59),Z2839⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3331,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z999 u116 116),Z3973,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u113 (R u65 Z1676 65) 113),Z2369⟩,⟨⟨Z490,Z3563,Z490,Z490⟩,⟨(R u71 Z1152 71),Z4041,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1846 u116 116),(R u52 Z2553 52)⟩,⟨⟨(R u6 Z638 6),Z3763,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,Z4120,Z1375,Z1375⟩,(R Z2035 u48 48),Z2764⟩,⟨⟨Z847,Z3904,Z847,Z847⟩,Z1490,Z2254,Z2863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476676 ok2476676)
