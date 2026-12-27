import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2473542 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131407411994799) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 1786001) (lf 56627600613411) (lf 56627600613411)) (lf 9298010295745849426076) (lf 1761367)) (node (node (lf 1695879) (lf 68726725247036) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 117659958689846) (lf 129204227498147) (lf 129204227498147)) (lf 5570601027) (lf 9298154428528259072156)) (node (node (lf 963857191810515078) (lf 3309867) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106114751783081) (lf 2031834) (lf 106114751783081) (lf 106114751783081)) (lf 43985364631620) (lf 59930162520101)) (node (node (lf 14966579351) (lf 15704342533) (lf 14966579351) (lf 14966579351)) (lf 35737953542169) (lf 5302214727) (lf 495454789460115498))) (node (node (node (lf 172037) (lf 132507192107217) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 12080021528) (lf 127005338427555) (lf 127005338427555)) (lf 4228309023) (lf 122060220711062)) (node (node (lf 1812111379) (lf 141303956250817) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 126456320278586) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 122610245099679)) (node (node (lf 1270031589472165906) (lf 3244363) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 3959873587) (lf 138553901154406) (lf 3959873587) (lf 3959873587)) (lf 119310502109321) (lf 1892455)) (node (node (lf 123708011454621) (lf 12080701492) (lf 123708011454621) (lf 123708011454621)) (lf 1116994424628740264) (lf 62127843434569) (lf 68727060930661))) (node (node (node (lf 40134926082057) (lf 9445818464107210014896) (lf 40134926082057) (lf 40134926082057)) (node (lf 252227970163589156) (lf 100066832859176) (lf 252227970163589156) (lf 252227970163589156)) (lf 292768064666533936) (lf 14967087323)) (node (node (lf 29139004497941) (lf 3211529) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 116561655005256) (lf 3288719399) (lf 3288719399)) (lf 8412634141899923931268) (lf 123710025212065)) (node (node (lf 6241394717) (lf 3219847) (lf 6241394717) (lf 6241394717)) (lf 103916265447573) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 11208532131) (lf 15033491552) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 132505178579145) (lf 139104396091621))) (node (node (node (lf 1417373) (lf 136904768684216) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 105565196386356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171361) (lf 12839492372788570325020)) (node (node (lf 30238247673875) (lf 3211543) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 131955623329876) (lf 16040583343) (lf 16040583343)) (lf 127007083520195) (lf 9445746397716005191840)) (node (node (lf 2214846491) (lf 12885426181) (lf 2214846491) (lf 2214846491)) (lf 105015777091735) (lf 7315628109) (lf 136904835899561)) (node (node (lf 99517145063587) (lf 11275477032) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187741) (lf 51132995624981) (lf 62129856897103)))) (node (node (node (node (lf 1204357) (lf 1080995317645164718) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 15302008932) (lf 30239724199971) (lf 30239724199971)) (lf 4362592315) (lf 51682885648406)) (node (node (lf 927837191354318982) (lf 16980484285) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 126456051843126) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644359235) (lf 6510338135)) (node (node (lf 13745439023113) (lf 3162419) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833321) (lf 128657893703776) (lf 132503030833321) (lf 132503030833321)) (lf 43985364615176) (lf 55531914428452)) (node (node (lf 35736342749209) (lf 2031621) (lf 35736342749209) (lf 35736342749209)) (lf 11511056563710483300376) (lf 14027448519) (lf 15906726091))) (node (node (node (lf 1220741) (lf 141303419363537) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 13422362648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372719) (lf 123709622509769)) (node (node (lf 3422740499) (lf 1157563659344281792) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 138550948364346) (lf 11611234469) (lf 11611234469)) (lf 97926681079912863791333380) (lf 1008928926440472734)) (node (node (lf 102814874558611) (lf 3342673) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840787) (lf 16644964464) (lf 3959840787) (lf 3959840787)) (lf 7969930299079227113608) (lf 495452590436827174)) (node (node (lf 1008911880453062800) (lf 12483354682) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 33539064487979) (lf 62128917192781) (lf 68727060930605))) (node (node (node (lf 900799099506311300) (lf 9445818463007429755056) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 252227970163572744) (lf 116559507521576) (lf 252227970163572744) (lf 252227970163572744)) (lf 292766964886405152) (lf 14967070875)) (node (node (lf 83417800140907063963435012) (lf 3244301) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 125357748158536) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 141302345490641)) (node (node (lf 10805813403) (lf 1089553) (lf 10805813403) (lf 10805813403)) (lf 103366442524820) (lf 981897982156300482) (lf 128108608659657)) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 8855378520966094717072) (lf 139104396091565))) (node (node (node (lf 253969) (lf 2072795) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 14631206964) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115288670369) (lf 123709890977949)) (node (node (lf 47832447000599) (lf 3244315) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416622121) (lf 123159664394326) (lf 35737416622121) (lf 35737416622121)) (lf 118211393151171) (lf 6913040483)) (node (node (lf 6375596059) (lf 14227767301) (lf 6375596059) (lf 6375596059)) (lf 104465954168982) (lf 15906480331) (lf 132506789159081)) (node (node (lf 125906229436579) (lf 12215001142) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021045) (lf 46734747664404) (lf 7449960551)))) (node (node (node (node (lf 1335431) (lf 62129789829200) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 15704662122) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4362592303) (lf 122610110881991)) (node (node (lf 401425) (lf 1153060608667254972) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 138550679928886) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 6376054863)) (node (node (lf 18143619751945) (lf 3350935) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855234388183685070992) (lf 126459138850916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 110514274869385) (lf 130307766132901)) (node (node (lf 53330676293661) (lf 1187847) (lf 53330676293661) (lf 53330676293661)) (lf 106115288719529) (lf 14966972619) (lf 68727060930667))) (node (node (node (lf 73735) (lf 132507057856721) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 15033171992) (lf 26940786663461) (lf 26940786663461)) (lf 864796144299327662) (lf 136904298930389)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 14631305280) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 53332690051105)) (node (node (lf 837756402579759250) (lf 3318163) (lf 837756402579759250) (lf 837756402579759250)) (lf 29140480991253) (lf 8560262142083443753096) (lf 131407277777095)) (node (node (lf 3422855203) (lf 13422878792) (lf 3422855203) (lf 3422855203)) (lf 270248416591036442) (lf 101553901350691461298487312) (lf 110016824868412175078228012))) (node (node (node (lf 630829) (lf 6577340466) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 125355600674856) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744829) (lf 53332555767885)) (node (node (lf 99516339626131) (lf 3162383) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 16644636744) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 141302345474265)) (node (node (lf 10805813397) (lf 11274616837) (lf 10805813397) (lf 10805813397)) (lf 1499191) (lf 5167996997) (lf 132506789404841)) (node (node (lf 29140078370853) (lf 16107233392) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311917) (lf 5839167571) (lf 9298240007368016167084))) (node (node (node (lf 647199) (lf 1794235) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 128654940913716) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545776) (lf 123709890928845)) (node (node (lf 47832447049751) (lf 3178789) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695672361) (lf 131955757547606) (lf 62125695672361) (lf 62125695672361)) (lf 7896134315035445444742) (lf 7181492323)) (node (node (lf 10805829787) (lf 1785861) (lf 10805829787) (lf 10805829787)) (lf 1515577) (lf 14832738501) (lf 8855486620552901755048)) (node (node (lf 125906229502117) (lf 12886089792) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472877) (lf 121510599237781) (lf 7449927759)))) (node (node (node (node (lf 1597603) (lf 62129789599792) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 2031761) (lf 100617059377319) (lf 100617059377319)) (lf 4228341815) (lf 122060287959238)) (node (node (lf 1450129) (lf 141304224686305) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 117660227125306) (lf 3288703013) (lf 3288703013)) (lf 55530236715075) (lf 123710025195679)) (node (node (lf 252219172996694024) (lf 3162439) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 3691421747) (lf 138553766936676) (lf 3691421747) (lf 3691421747)) (lf 119310502125705) (lf 129757943210148)) (node (node (lf 87046201075363972919820304) (lf 1105944) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 136902151184565) (lf 16040845519) (lf 59930565189709))) (node (node (node (lf 1122439) (lf 141303419314385) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 16107044888) (lf 26940786663433) (lf 26940786663433)) (lf 1581121) (lf 1117012018962530504)) (node (node (lf 1220629) (lf 3260675) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 128655746220096) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 436900847076114464)) (node (node (lf 4093878299) (lf 3342701) (lf 4093878299) (lf 4093878299)) (lf 252230719546621972) (lf 113813212455107) (lf 130857454854342)) (node (node (lf 6644097059) (lf 14362402902) (lf 6644097059) (lf 6644097059)) (lf 35738222026805) (lf 123709085573321) (lf 132507057873069))) (node (node (node (lf 1679505) (lf 136904835801273) (lf 1679505) (lf 1679505)) (node (lf 101716705222821) (lf 16644374568) (lf 101716705222821) (lf 101716705222821)) (lf 106115691323553) (lf 68725987057693)) (node (node (lf 810733704834072708) (lf 3293455) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226795) (lf 123159530176596) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 141302345441489)) (node (node (lf 14832345237) (lf 12214255621) (lf 14832345237) (lf 14832345237)) (lf 252231819058266134) (lf 6241787981) (lf 136905372803301)) (node (node (lf 88253503491431971867082756) (lf 16912539772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95507501207548606221221916) (lf 5839151123) (lf 1957999))) (node (node (node (lf 1433745) (lf 8389492828) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 102266795671606) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602263833815416992) (lf 139103322218653)) (node (node (lf 118208171532435) (lf 3309863) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494582086001678942224) (lf 15302606948) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8486466157489704943750) (lf 7181459491)) (node (node (lf 10671579287) (lf 15301640197) (lf 10671579287) (lf 10671579287)) (lf 35737953558569) (lf 1695823) (lf 59930565173291)) (node (node (lf 8412526040113556504708) (lf 14228267092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7084401006900703232156) (lf 120960776315028) (lf 132507192090799))))) (node (node (node (node (node (lf 548883) (lf 1080995317913796814) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 15033171985) (lf 30239724216359) (lf 30239724216359)) (lf 9298023808193998979228) (lf 52232641470487)) (node (node (lf 1433759) (lf 17249050861) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 14631223350) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 9298167940976408625308)) (node (node (lf 963870385950048390) (lf 3178801) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 132503030849705) (lf 16913219708) (lf 132503030849705) (lf 132503030849705)) (lf 360328107062231048) (lf 59930162274341)) (node (node (lf 14966841503) (lf 15704563818) (lf 14966841503) (lf 14966841503)) (lf 31339638497305) (lf 7449862223) (lf 16040960235))) (node (node (node (lf 303109) (lf 132507192107185) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 12214255640) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405495) (lf 123709622509781)) (node (node (lf 3422724115) (lf 141303956119745) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 128655343566906) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 1008928926708973774)) (node (node (lf 87421711769747) (lf 3342667) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691405347) (lf 131957099724906) (lf 3691405347) (lf 3691405347)) (lf 128107668971721) (lf 56631493189671)) (node (node (lf 864779649745649808) (lf 12214255623) (lf 864779649745649808) (lf 864779649745649808)) (lf 1116998273120780456) (lf 62128917192783) (lf 62129722662989))) (node (node (node (lf 79791760533807327459983364) (lf 8892402629997261095088) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 216195324652584968) (lf 102265856147496) (lf 216195324652584968) (lf 216195324652584968)) (lf 292768064666533920) (lf 14832853195)) (node (node (lf 46731190542357) (lf 3326217) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 117661166649416) (lf 4228259887) (lf 4228259887)) (lf 8412670170696942895236) (lf 123710025179345)) (node (node (lf 4093878293) (lf 1105925) (lf 4093878293) (lf 4093878293)) (lf 101716973625493) (lf 129206509461699) (lf 130857387475110)) (node (node (lf 11476967587) (lf 15301640199) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 132506252353741) (lf 132507057823949))) (node (node (node (lf 1679517) (lf 1153058409375531192) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 109963242962996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728441) (lf 123709890978005)) (node (node (lf 47830433718291) (lf 3277079) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 16644735060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 9445746397716005126304)) (node (node (lf 2214846487) (lf 12885991488) (lf 2214846487) (lf 2214846487)) (lf 101717107859607) (lf 14027432139) (lf 128108474212521)) (node (node (lf 125905424130211) (lf 12080021521) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472891) (lf 46734814781461) (lf 62129856897071)))) (node (node (node (node (lf 1335429) (lf 1076488969238724782) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 15435874321) (lf 56628003266595) (lf 56628003266595)) (lf 35738356211759) (lf 47834259308566)) (node (node (lf 1187857) (lf 141304224653533) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 128655075131446) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570650179) (lf 53332690001951)) (node (node (lf 18143619768329) (lf 3211577) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 131956428636256) (lf 132504104607917) (lf 132504104607917)) (lf 114912455614661) (lf 486444291670442020)) (node (node (lf 53328528793625) (lf 2031749) (lf 53328528793625) (lf 53328528793625)) (lf 106115288719541) (lf 14966989007) (lf 1071986469458493610))) (node (node (node (lf 1351813) (lf 141303419363505) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 14227767320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691372703) (lf 136904298930391)) (node (node (lf 5570224147) (lf 1157563659344150720) (lf 5570224147) (lf 5570224147)) (node (lf 12684992683) (lf 109964048269376) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 1004422578034032798)) (node (node (lf 120407060603027) (lf 3277139) (lf 120407060603027) (lf 120407060603027)) (node (lf 92484965266054652776169490) (lf 138554572243056) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 8560226109437932765320) (lf 56631426072614)) (node (node (lf 1335331) (lf 12885426183) (lf 1335331) (lf 1335331)) (lf 279256166205636650) (lf 62128917192777) (lf 68726792429645))) (node (node (node (lf 237585) (lf 811091) (lf 237585) (lf 237585)) (node (lf 97318121824421) (lf 117659019165736) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421881) (lf 14698504347)) (node (node (lf 83418980732527781374738436) (lf 3260685) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 126457259802696) (lf 4228243495) (lf 4228243495)) (lf 43435608825923) (lf 123710025113761)) (node (node (lf 10537361557) (lf 1187973) (lf 10537361557) (lf 10537361557)) (lf 101167217803412) (lf 1053955576194228418) (lf 128108608659625)) (node (node (lf 29139809902627) (lf 15704342535) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977645) (lf 8855446076609906966672) (lf 139104127590605))) (node (node (node (lf 385041) (lf 2072763) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 123157382692916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197695649) (lf 121510733455565)) (node (node (lf 30238650327059) (lf 3277083) (lf 30238650327059) (lf 30238650327059)) (node (lf 62125695688745) (lf 125358687682646) (lf 62125695688745) (lf 62125695688745)) (lf 127007486173379) (lf 7181475939)) (node (node (lf 6375596055) (lf 14228168788) (lf 6375596055) (lf 6375596055)) (lf 101167352037526) (lf 14027432133) (lf 136904835670185)) (node (node (lf 99517413531813) (lf 12482723857) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138605) (lf 414377900465750036) (lf 61030076833839)))) (node (node (node (node (lf 1597575) (lf 62129789829168) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 16107044881) (lf 96218610196643) (lf 96218610196643)) (lf 4362592287) (lf 122610110881943)) (node (node (lf 663569) (lf 141304224751857) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 105565599039546) (lf 3020251173) (lf 3020251173)) (lf 111063963566275) (lf 6376054815)) (node (node (lf 144128933447761928) (lf 3178821) (lf 144128933447761928) (lf 144128933447761928)) (node (lf 8855301943827497320592) (lf 128658162139236) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311039013063) (lf 128108474179749)) (node (node (lf 53330676293657) (lf 1105937) (lf 53330676293657) (lf 53330676293657)) (lf 136902151184567) (lf 16040714443) (lf 62129722712141))) (node (node (node (lf 188423) (lf 132507057856689) (lf 188423) (lf 188423)) (node (lf 31338833174565) (lf 15301640216) (lf 31338833174565) (lf 31338833174565)) (lf 864796144299327646) (lf 136903762026697)) (node (node (lf 10403094675) (lf 3195139) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 123158187999296) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 53332555735073)) (node (node (lf 981871590655615122) (lf 3162467) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661720085) (lf 1663051) (lf 131407277777063)) (node (node (lf 6644080675) (lf 14227767303) (lf 6644080675) (lf 6644080675)) (lf 279255615845777434) (lf 114912858317001) (lf 110016824881924623227781164))) (node (node (node (lf 9887797121271134814212) (lf 141303956185305) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222823) (lf 126455112319016) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389105) (lf 68725987057749)) (node (node (lf 117108525670547) (lf 3211535) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 138551887888456) (lf 12819243183) (lf 12819243183)) (lf 56630151028807) (lf 123709890961569)) (node (node (lf 12684894365) (lf 11275378728) (lf 12684894365) (lf 12684894365)) (lf 31339772698647) (lf 6241755211) (lf 136904835915977)) (node (node (lf 55528357437477) (lf 2031623) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311901) (lf 5704933443) (lf 9298240007368015970476))) (node (node (node (lf 647215) (lf 138554170359994) (lf 647215) (lf 647215)) (node (lf 32438747488291) (lf 131953475846196) (lf 32438747488291) (lf 32438747488291)) (lf 9445602264933595545760) (lf 139103322218709)) (node (node (lf 84022336846697872777953286) (lf 3195173) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446957) (lf 16644751446) (lf 62126769446957) (lf 62126769446957)) (lf 8486430125394151096454) (lf 6913024067)) (node (node (lf 10805829783) (lf 1785989) (lf 10805829783) (lf 10805829783)) (lf 35737953558581) (lf 15906480325) (lf 9150666052579047833768)) (node (node (lf 6641602578041397330052) (lf 13422362641) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472861) (lf 119311307415701) (lf 7449927727)))) (node (node (node (node (lf 873787397950718084) (lf 62129655382064) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 16912449553) (lf 127005338443943) (lf 127005338443943)) (lf 4228341807) (lf 122060287959190)) (node (node (lf 1712273) (lf 141304224686273) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 14631256122) (lf 4094042157) (lf 4094042157)) (lf 46734412128323) (lf 123710025162959)) (node (node (lf 252219172996677640) (lf 3227975) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 3959857203) (lf 128658296356966) (lf 3959857203) (lf 3959857203)) (lf 119311039013061) (lf 127558718357668)) (node (node (lf 106113677910173) (lf 11274616839) (lf 106113677910173) (lf 106113677910173)) (lf 136901614280873) (lf 8781650092566125297862) (lf 59930565189677))) (node (node (node (lf 1237127) (lf 141303419314353) (lf 1237127) (lf 1237127)) (node (lf 31339370061861) (lf 2031640) (lf 31339370061861) (lf 31339370061861)) (lf 35738356260913) (lf 1117015867454570696)) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 131954281152576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 53332622835744)) (node (node (lf 6241361947) (lf 3285391) (lf 6241361947) (lf 6241361947)) (lf 270245118056103956) (lf 120410416455883) (lf 130857454854310)) (node (node (lf 3422904355) (lf 1785863) (lf 3422904355) (lf 3422904355)) (lf 35738222026797) (lf 132505178595529) (lf 139104127639781))) (node (node (node (lf 1286277) (lf 140754200363224) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 138549740404776) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744817) (lf 68725718556749)) (node (node (lf 954848892909928580) (lf 3195157) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040452267) (lf 125358553464916) (lf 16040452267) (lf 16040452267)) (lf 98530627489893313900199942) (lf 123709622460577)) (node (node (lf 14832607389) (lf 12214902838) (lf 14832607389) (lf 14832607389)) (lf 279253966913847318) (lf 7315529805) (lf 132506789388489)) (node (node (lf 88255274378863047984037892) (lf 196625) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95509714816837451367415836) (lf 12470386349580669698066) (lf 62129856929895))) (node (node (node (lf 1695889) (lf 8389492796) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 105565330604086) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1597507) (lf 139103053717709)) (node (node (lf 118209782145171) (lf 3162411) (lf 118209782145171) (lf 118209782145171)) (node (lf 91882494649641645491191824) (lf 15436824678) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1646665) (lf 106993846205060452603936802)) (node (node (lf 12819095707) (lf 15301910628) (lf 12819095707) (lf 12819095707)) (lf 35737953558553) (lf 5436465227) (lf 59930564976683)) (node (node (lf 8412526040113757855876) (lf 14362001425) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401697964) (lf 118761551593620) (lf 132507192058063))))) (node (node (node (node (node (lf 548899) (lf 1080995317913796782) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 15033573472) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 47834326425623)) (node (node (lf 1695903) (lf 17249050845) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 123157516910646) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 1826911)) (node (node (lf 963870386419851398) (lf 3211569) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 132504104607919) (lf 125359358771296) (lf 132504104607919) (lf 132504104607919)) (lf 40136872591368) (lf 59380406698052)) (node (node (lf 8191210140627843104918) (lf 16107044869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35737953443865) (lf 4058707078566841499718) (lf 131407546245323))) (node (node (node (lf 565253) (lf 141303419363561) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 12482723864) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405487) (lf 119311441764553)) (node (node (lf 5570207763) (lf 141303419248833) (lf 5570207763) (lf 5570207763)) (node (lf 3984766962290204688420) (lf 131953878499386) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 55531042086981) (lf 1008928926708973726)) (node (node (lf 102815008792731) (lf 3178833) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405331) (lf 16644915306) (lf 3691405331) (lf 3691405331)) (lf 119311039013001) (lf 60480052543558)) (node (node (lf 1008894837821505680) (lf 12214919222) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1116998273120764072) (lf 53331750395977) (lf 62129722662957))) (node (node (node (lf 79791760605864921497911300) (lf 9445818464107209818288) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 252224121671548936) (lf 105564391079976) (lf 252224121671548936) (lf 252224121671548936)) (lf 292768064666468384) (lf 14832853147)) (node (node (lf 46732801155093) (lf 3178765) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 14631370824) (lf 7449485359) (lf 7449485359)) (lf 8412670172895966150788) (lf 141302345490649)) (node (node (lf 6241361941) (lf 1089543) (lf 6241361941) (lf 6241361941)) (lf 103915996881045) (lf 129207314800843) (lf 132506789404901)) (node (node (lf 11476983971) (lf 15301927012) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 132506252353737) (lf 132507057823917))) (node (node (node (lf 1679533) (lf 1153058409375531192) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 116560312827956) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557105825) (lf 123709890977997)) (node (node (lf 30238650343447) (lf 3162395) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 138552693194836) (lf 1450033) (lf 1450033)) (lf 127007486189767) (lf 9445746397715736690848)) (node (node (lf 2080595991) (lf 13422362629) (lf 2080595991) (lf 2080595991)) (lf 105015642742935) (lf 13758980293) (lf 136905372803273)) (node (node (lf 99517413499043) (lf 12080783412) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665325) (lf 50583239802948) (lf 7584211023)))) (node (node (node (node (lf 1597573) (lf 1974385) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 15436226662) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211743) (lf 51682885550102)) (node (node (lf 139273) (lf 141304224653501) (lf 139273) (lf 139273)) (node (lf 1053944578930204834) (lf 131953610063926) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13356277955) (lf 6510338127)) (node (node (lf 31338296188951) (lf 3309881) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607913) (lf 16644833376) (lf 132504104607913) (lf 132504104607913)) (lf 119310502125765) (lf 59380406452260)) (node (node (lf 35736342732825) (lf 16912449541) (lf 35736342732825) (lf 35736342732825)) (lf 101717107974313) (lf 16040730831) (lf 1941613))) (node (node (node (lf 1613957) (lf 132507191877809) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 14362001432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309487) (lf 136903762043081)) (node (node (lf 5570256915) (lf 1157563658807279808) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 116561118134336) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 1843297)) (node (node (lf 102815008776339) (lf 3277149) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 16913465468) (lf 1482805) (lf 1482805)) (lf 8560262138234951729288) (lf 60480052314150)) (node (node (lf 2617548835) (lf 12886007872) (lf 2617548835) (lf 2617548835)) (lf 279256166205636634) (lf 101553310987325458780586000) (lf 68726792429613))) (node (node (node (lf 368657) (lf 811059) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 14631108648) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421873) (lf 999920078253801626)) (node (node (lf 83418980840616371454885892) (lf 3293453) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468967) (lf 128656283091016) (lf 7449468967) (lf 7449468967)) (lf 47833655337027) (lf 141302345490593)) (node (node (lf 12684861595) (lf 196613) (lf 12684861595) (lf 12684861595)) (lf 103366241058964) (lf 1053962173398221003) (lf 136905372803303)) (node (node (lf 55528088969251) (lf 15704580202) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977629) (lf 8855446076609906933904) (lf 139104127590573))) (node (node (node (lf 647185) (lf 1925339) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (lf 141300197630113) (lf 139103053766869)) (node (node (lf 47830836371475) (lf 3211553) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446959) (lf 126458199326806) (lf 62126769446959) (lf 62126769446959)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 6375858207) (lf 14362001413) (lf 6375858207) (lf 6375858207)) (lf 855785096552431766) (lf 14832771277) (lf 9150666052579048063176)) (node (node (lf 125905692598437) (lf 12483436602) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138589) (lf 50583239688212) (lf 7449960527)))) (node (node (node (node (lf 1335443) (lf 508967238280806448) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 16107315312) (lf 100616656707747) (lf 100616656707747)) (lf 34638576148527) (lf 119311441649815)) (node (node (lf 1187977) (lf 141304224751841) (lf 1187977) (lf 1187977)) (node (lf 4094009387) (lf 109963645616186) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 123710025195735)) (node (node (lf 252219172996694036) (lf 3227973) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 8855301943827497287824) (lf 131956697071716) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 114912455614601) (lf 130307497435301)) (node (node (lf 87045020344130017658339344) (lf 1187975) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136901614297257) (lf 14966972615) (lf 62129722712109))) (node (node (node (lf 319495) (lf 141303419347153) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 15435874328) (lf 22542605918217) (lf 22542605918217)) (lf 864796144299262110) (lf 136904298930377)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 125357211287616) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 53332622934096)) (node (node (lf 1286173) (lf 3228003) (lf 1286173) (lf 1286173)) (lf 270246767524986916) (lf 58829174300739) (lf 128108608413863)) (node (node (lf 2886000675) (lf 14228185172) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 123709085573325) (lf 132507057873125))) (node (node (node (lf 1286289) (lf 141303956185273) (lf 1286289) (lf 1286289)) (node (lf 101716168335497) (lf 128654135607336) (lf 101716168335497) (lf 101716168335497)) (lf 106115691389089) (lf 53332555767837)) (node (node (lf 117110136283283) (lf 3244303) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 117661971955796) (lf 16040468655) (lf 16040468655)) (lf 56630687899719) (lf 141302345474257)) (node (node (lf 14832378013) (lf 12080021509) (lf 14832378013) (lf 14832378013)) (lf 279253966913945638) (lf 7315497035) (lf 136904835915945)) (node (node (lf 55528894308389) (lf 2031751) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 5704933395) (lf 9298226494919463764140))) (node (node (node (lf 9961593105864873607174) (lf 2072701) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 16644472884) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595480224) (lf 123709890928797)) (node (node (lf 84023517546408279781031942) (lf 3227941) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446953) (lf 138552827412566) (lf 62126769446953) (lf 62126769446953)) (lf 8486466154191170060422) (lf 6913024035)) (node (node (lf 12819112095) (lf 15033171973) (lf 12819112095) (lf 12819112095)) (lf 31339772813353) (lf 15906611405) (lf 9150666052578913616040)) (node (node (lf 8412490009117514285188) (lf 13422960712) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971885) (lf 121510330671253) (lf 132507192090855)))) (node (node (node (node (lf 1089541) (lf 132507192107241) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 16912621692) (lf 127005875314855) (lf 127005875314855)) (lf 4228341791) (lf 118761685827734)) (node (node (lf 1204243) (lf 141304224555201) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 123157785346106) (lf 7315267629) (lf 7315267629)) (lf 55531042021443) (lf 123710025162911)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 131956831289446) (lf 3557187619) (lf 3557187619)) (lf 128107132035269) (lf 129757741613220)) (node (node (lf 123705863954589) (lf 11275395112) (lf 123705863954589) (lf 123705863954589)) (lf 136902151184553) (lf 1712209) (lf 68726792478797))) (node (node (node (lf 1368199) (lf 132506789224625) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 16912449560) (lf 26940786647049) (lf 26940786647049)) (lf 35738221944865) (lf 1117015867454554312)) (node (node (lf 46730922074131) (lf 3293443) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 16644571200) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 53332488618016)) (node (node (lf 2214830101) (lf 3252619) (lf 2214830101) (lf 2214830101)) (lf 270246767524872212) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 6644129827) (lf 1785991) (lf 6644129827) (lf 6644129827)) (lf 35738222026781) (lf 132506252353743) (lf 130307900350669))) (node (node (node (lf 1417349) (lf 140754200363192) (lf 1417349) (lf 1417349)) (node (lf 128105521160357) (lf 100067638165556) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744801) (lf 68725718556701)) (node (node (lf 954862087519248516) (lf 3227925) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (lf 98531217785703672605851654) (lf 9445746397716005191888)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279253416822489110) (lf 6241755205) (lf 132506789388457)) (node (node (lf 88255274414894044026257412) (lf 1187864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557187765) (lf 1744981) (lf 7584211051))) (node (node (node (lf 1302663) (lf 8389361724) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 109963377180726) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 139103053717661)) (node (node (lf 118209782210711) (lf 3195179) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524526761) (lf 15705260138) (lf 97318524526761) (lf 97318524526761)) (lf 44535120453701) (lf 1876069)) (node (node (lf 14966579355) (lf 15435874309) (lf 14966579355) (lf 14966579355)) (lf 31339772715033) (lf 5436465223) (lf 495455339820105802)) (node (node (lf 1368103) (lf 14362484822) (lf 1368103) (lf 1368103)) (lf 9298023808194401697948) (lf 120960574849172) (lf 132507192058031))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1080995317913600174) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 15301640209) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244535) (lf 51682885648454)) (node (node (lf 1695919) (lf 17249050813) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 125356540198966) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570617411) (lf 53332690001999)) (node (node (lf 18143619768341) (lf 3309873) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766697) (lf 126458870415456) (lf 106114751766697) (lf 106114751766697)) (lf 43985364631560) (lf 59380406698020)) (node (node (lf 1318945) (lf 16107217008) (lf 1318945) (lf 1318945)) (lf 11511056563710617518104) (lf 14027448523) (lf 131407546245291))) (node (node (node (lf 1122437) (lf 132507192074449) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 12885426200) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691405471) (lf 136903762043093)) (node (node (lf 1812127763) (lf 1157563659344281824) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 16644522042) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 1008928926708908190)) (node (node (lf 120407194837147) (lf 3211601) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840803) (lf 138554169589866) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769540) (lf 60480052543526)) (node (node (lf 1008911880453079184) (lf 12482723847) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1531963) (lf 62127843418185) (lf 68727060930637))) (node (node (node (lf 756683911430455428) (lf 9445818464106941382832) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 252227970163589128) (lf 109962437656616) (lf 252227970163589128) (lf 252227970163589128)) (lf 292768064398032928) (lf 14967070923)) (node (node (lf 46732801187861) (lf 3195149) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 123158724870216) (lf 3154468903) (lf 3154468903)) (lf 8412670172896167501956) (lf 123710025179297)) (node (node (lf 6241624093) (lf 1187845) (lf 6241624093) (lf 6241624093)) (lf 103366442524836) (lf 129207314768067) (lf 136904835916005)) (node (node (lf 93469629776035) (lf 15435874311) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860077) (lf 8265082710607389065360) (lf 139104396091597))) (node (node (node (lf 918828892453732484) (lf 2072811) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 117659824472116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728433) (lf 139103322218715)) (node (node (lf 47830836387863) (lf 3195163) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688749) (lf 14631485526) (lf 62125695688749) (lf 62125695688749)) (lf 127008023060679) (lf 9445746396616225063072)) (node (node (lf 4228112411) (lf 13422862408) (lf 4228112411) (lf 4228112411)) (lf 104465954168998) (lf 14832738507) (lf 136905372803241)) (node (node (lf 125905692565667) (lf 12214255633) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665309) (lf 50583239802900) (lf 7584210991)))) (node (node (node (node (lf 1204359) (lf 62129722499121) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 15704342545) (lf 56628540203047) (lf 56628540203047)) (lf 4362592311) (lf 423386199232135190)) (node (node (lf 270353) (lf 141304224522429) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 16644489270) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624713411) (lf 6510338079)) (node (node (lf 31337759301641) (lf 3277117) (lf 31337759301641) (lf 31337759301641)) (node (lf 7084346957107568115856) (lf 138553498501216) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595147973) (lf 130307766132933)) (node (node (lf 53328528777241) (lf 16912523388) (lf 53328528777241) (lf 53328528777241)) (lf 136901614297269) (lf 13893198023) (lf 62129722712165))) (node (node (node (lf 1105927) (lf 141303419347177) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 1785880) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 123709622493385)) (node (node (lf 3025491222364862709779) (lf 3162371) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879686309) (lf 117660629778496) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 53332690051153)) (node (node (lf 120407194820755) (lf 3342685) (lf 120407194820755) (lf 120407194820755)) (lf 33538661834789) (lf 8560262142083443769480) (lf 495452590436827174)) (node (node (lf 2885984291) (lf 13422362631) (lf 2885984291) (lf 2885984291)) (lf 279256166205571098) (lf 101553901283135817486237712) (lf 110016382146554406048989228))) (node (node (node (lf 630801) (lf 679987) (lf 630801) (lf 630801)) (node (lf 92919941079177) (lf 123156577386536) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421857) (lf 1810525)) (node (node (lf 83418980840616371656237060) (lf 3326221) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879702699) (lf 131954818023496) (lf 11879702699) (lf 11879702699)) (lf 56629748359235) (lf 123709890961617)) (node (node (lf 14832345243) (lf 1089560) (lf 14832345243) (lf 14832345243)) (lf 846777897163456660) (lf 1679437) (lf 132506789404873)) (node (node (lf 55528894275619) (lf 16107044871) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311925) (lf 8855446076609772716176) (lf 9298240007368016167116))) (node (node (node (lf 385055) (lf 1925307) (lf 385055) (lf 385055)) (node (lf 32438747504683) (lf 126455917625396) (lf 32438747504683) (lf 32438747504683)) (lf 7121298999747529801888) (lf 121510733455517)) (node (node (lf 47832446984211) (lf 3277089) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416605737) (lf 128657222615126) (lf 35737416605737) (lf 35737416605737)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 3468267126628559306774) (lf 14362386518) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 104465886920854) (lf 15906513101) (lf 9150666052579048063144)) (node (node (lf 125906229469349) (lf 12885426193) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472885) (lf 121510599237829) (lf 7449960495)))) (node (node (node (node (lf 1597587) (lf 508967238280806448) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 2031633) (lf 127004935774371) (lf 127004935774371)) (lf 34638576148511) (lf 122609976533143)) (node (node (lf 1319057) (lf 141304224751809) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 116560715481146) (lf 7315234859) (lf 7315234859)) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 252215324504653832) (lf 3342661) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 8855301943827363070096) (lf 16644866148) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107668906183) (lf 129757943210180)) (node (node (lf 87046200935750735069642768) (lf 196615) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288703145) (lf 16040714439) (lf 68726792478821))) (node (node (node (lf 581639) (lf 132507057660081) (lf 581639) (lf 581639)) (node (lf 31339370061863) (lf 15704342552) (lf 31339370061863) (lf 31339370061863)) (lf 860289795624386718) (lf 1008925627905638600)) (node (node (lf 84672462880915) (lf 3227907) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906218149) (lf 126456722931776) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 53332622934048)) (node (node (lf 2214830107) (lf 3309933) (lf 2214830107) (lf 2214830107)) (lf 270246767524986900) (lf 1486230763086635074) (lf 131407143297191)) (node (node (lf 3422871587) (lf 14362001415) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 132505178595533) (lf 132507057873101))) (node (node (node (lf 1417361) (lf 141303956054201) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 131952670539816) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744825) (lf 68725987057741)) (node (node (lf 117110136348821) (lf 3260687) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 14631469140) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 123709890896033)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 279253966913945622) (lf 5436448837) (lf 128108608430249)) (node (node (lf 55528894341157) (lf 16912449543) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 5839151171) (lf 9298240007367613317292))) (node (node (node (lf 1302673) (lf 68726792364093) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 138550545711156) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933327044768) (lf 139103322218701)) (node (node (lf 100615985488019) (lf 3309861) (lf 100615985488019) (lf 100615985488019)) (node (lf 91880723694654925561987088) (lf 15034171488) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8486466157489772093574) (lf 7181459523)) (node (node (lf 14966595743) (lf 15033475168) (lf 14966595743) (lf 14966595743)) (lf 31339772813337) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 8412526037914533249156) (lf 14227767313) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971869) (lf 120960776315076) (lf 132507192090831)))) (node (node (node (node (lf 73733) (lf 141303419363565) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 11274616856) (lf 100617059360931) (lf 100617059360931)) (lf 4228309039) (lf 999917878962077846)) (node (node (lf 1543675923) (lf 141303956250849) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 125356808634426) (lf 4094009381) (lf 4094009381)) (lf 46734412161093) (lf 122610245099727)) (node (node (lf 32437673615379) (lf 3162443) (lf 32437673615379) (lf 32437673615379)) (node (lf 3557187603) (lf 16644882534) (lf 3557187603) (lf 3557187603)) (lf 128107668906181) (lf 1062977070777794724)) (node (node (lf 123708011454623) (lf 12080021511) (lf 123708011454623) (lf 123708011454623)) (lf 864792845495992488) (lf 53331750412361) (lf 68726792478765))) (node (node (node (lf 1630343) (lf 9445818464107210014928) (lf 1630343) (lf 1630343)) (node (lf 2066251531580122365960) (lf 98967321215016) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 2398355985748246003744) (lf 122610379350219)) (node (node (lf 46732801122323) (lf 3326211) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 138551351017536) (lf 3288719403) (lf 3288719403)) (lf 7822338331541218279556) (lf 141302345490653)) (node (node (lf 4093911069) (lf 3187075) (lf 4093911069) (lf 4093911069)) (lf 103916265447589) (lf 129207314784459) (lf 127558852591782)) (node (node (lf 3615787041520735256611) (lf 15033171975) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311931) (lf 123709085556937) (lf 130307900350637))) (node (node (node (lf 1679493) (lf 140754200232120) (lf 1679493) (lf 1679493)) (node (lf 101716705222793) (lf 102266661453876) (lf 101716705222793) (lf 101716705222793)) (lf 106115557171377) (lf 12839366271999003951132)) (node (node (lf 1237015) (lf 3277077) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 128657088397396) (lf 16040452263) (lf 16040452263)) (lf 118210990497987) (lf 8302034753247350751392)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 105015777091751) (lf 7315497029) (lf 136904835899593)) (node (node (lf 95119098552483) (lf 11274616849) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187757) (lf 51132995625029) (lf 7584211047))) (node (node (node (lf 1433735) (lf 68726725247036) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 116560447045686) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 8265136760400524181660)) (node (node (lf 819742003734659206) (lf 3260715) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751783085) (lf 16107913328) (lf 106114751783085) (lf 106114751783085)) (lf 44535120437257) (lf 59930162520133)) (node (node (lf 12819095703) (lf 15436128358) (lf 12819095703) (lf 12819095703)) (lf 35737953542185) (lf 6376005711) (lf 495455339820105770)) (node (node (lf 30239321546787) (lf 1785873) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808194401632412) (lf 990910679573102740) (lf 131407411994831))))))
set_option maxRecDepth 524288 in
private def p2473542 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x25a2407c37110c2203c4aa838317822542407c37110c2250c012801f17f62e0416e8c0512a20e144b088a3114211444ba8985068e07041148753176510f606f823f01d225645ca843d173e25844078955072630d44ae8bd386362e72407c23f01d2256406f8b95087a2e7c4b08393101d2e7e6088193187225d221ec95918222e7c61389550046007c42f839512a209240118021087a0cf25cfcb9b12c12e564ac8b9512ea228c44a8961131a30244aa8b81071e07f46034b9592b22e5442b8c110326258444b8c35131a25745cf895517a22e040fe8c0e972b2564608819312c2225c1c9898d186a25745cf8955172a21825cfc02316f12e561c98023003e2f445c0845103fa0d1c1288bf2847f25b406f823f173e2e545dec37110bd2e7e5cf862b12ea189c4b4862d12ca00940108bbd130a224c60a4baf84960d1a5cfcb9f12c20dc4012801f0c3a21842648c1b0ea61dac4a8837d070625645f08954973f251c4a1837b07020e144ac895512a22fec5c082190c3a186c2ca8183011108fe4b6823f172b18ac4ba862712d200940108bd2847f08fc5d78961184625545cd895906322e5221dc48d09e508fe4b680df004a008421d823f0c56189c42b897512d22e7c4b08897182b2fb44c64b9f880a103c1b48958847f25b406f8025004208fc4b088a3112e25d44c68c1d114226144518975004a007c30e84c9173e25942d58502973f2dbc30e85950992139c60a897c847f10ec20280df081e25645fd836906de25541ca81fd047e254221dc96d01be00940108c4712c2228c44b88a112ea26344c2843b0c4e307221dc43b12ca16ac012801f0c3a1324281443b804a008460e8b6f170a1654273897d0fbe2e7c21d8958988f25b4010801f175e18ac622897497672ecc4b24baf92da037c6238bae98930e3c4304c478042007c622c193023530963e18066975f2ebc4ba4c178f6a210a60ac7df173e256460a872c973f0e4c5cf886103fa309221dcb850992305460b423f8046008400f823f08760cf2621c4bb0e2d30f63e18848983f1f1c60f4c3b987a30ec4b04c418fbe30fe3748724980b07f46024c3b86e2203c4aa838312a230ec42e480f804a008c00f8b8117f6309c0fe842910ba30ec4a88243187e25f43a987470e9a25944bc89850a12203c3864c3f9286009400f801d0e4208a400a81c1068e0d2c1f680db170f18cc5c34c3b804a007c5f88c3a987b0dc4012801f07020e144aa89511702087442e8c3b92fa1dac5c34c398c6230044b44c378dd21f7c3934c3588460da2619c21d0e7530c617a8248985f139c39c4c2d843a2f0a615c2dd011130a63a6885a984f0e3c42f4c258046007c3b58bf298470e6442f4c218d2a186a5cac02300422e5442f4c1f8f92019a60acb8509ce25f41038951182a0e744304c1d97da25a260dc50512c930663b2885a8e5f1fa43974c1786aa21343974c1583fa2dec60a48e5927e239260ac97d0ed6081c4a84c138ed62ec2608c021003e046a473c94111cd303e1c9842312ba228422889850046007c5bc895517020d1c5f98023043a07bc4be89790f422dd2606c31b0671302e1f7838b08e530260118021079e0cf2603c023003e30044b4863110c22fcc602c21d0ec21dac4be897912ca1354601c6e90e553006012802117f92ffe25e806697fb17442f44bfb871e0da25fcc3bf10f92fde25885f697eb1f340334bf3848a25425f8c75517df0e7442e4bed8ca617b25f5c1c305112fa63158be79146216a5f2c62710c12f8e1ca8bdc97c30e4c4a1801d17022f4416e8229002a07041a3834b07da114406d8bdf8c4e217a5eec21d06d52f6e3138bd98e8e21825ebc39910b92f56316885a97a717b4329897110d226325e8c38b06d12f3e3508620979b0c3423c4bcb872a0daa5e4c39d061a09a25e3c62b16f92f161f8806697870e341b54bc18ec21d545dfc97912fa2ee63748bb8977b009400f8bb29777225c42f4bb9804a008c3844bb78a0a2ed6264861c976716ac2844bb1873621825d7c61b0d2a25c25d6c7c10e312eae1cb83dd175307bc1a34ba789921cfa5d2c6e90e112e8e44b8ba1872621725cfc94712860e4c1b6842b085202225cec02300420ce25cdc39310bd2e662738b84972f12ec2984b9587320ce44aa4b938e8e216a5c8c8b111ca04825c7c63310b5160e26c86070b061c925c6c3991717228442e4b8989ce1cfa48dc93d12352e1e4b284d50a092e16312861c97070fbc23c4b81871e0daa5bfc74d16fb227c42d4b7b89ce1d4c39f48ff91d624ec47f4b7986360f1419a4b7789461c225bac6e90e0d2dce25e85f3069a0fb45b8c3eb00cd2dbe313861a96db0c6419b8443020e0d5a5b5c91f127e244a5b4c71b0e3215cc3e2806696cf1c6c38c8573097d2d7e2cb8b5e96cb1bac3c7877e96c7085c3aa873e96c31bac3cb877c96bf0b840444b5d8fb62c1a5adc0f101de2d5a5acca31018a29aa5abc20d041e2ce659c800696ab02e42f34b53893a1c125a8c0e906ad2d3e1038354969b234c5a5c053116b22d44634b498fb61c9a5a3c8af000d2d160038053115e24fc462492591a224fc4924b438f422d061e7887a967f139c30c4b3d89462b1a59dc54109252ce603a88b31282234a59bc8d300e92cd610e873e966707841a54b3183de1c6a597c0d700ce27744f4837b13e1) (ReplayFast.packedGroup 6 0x285450689e11abb1f7c6adc2070e59356643c87a1142a1d9c3a689e1141a35563748cae9a73189c42d837113d2037c6aa8a091a721d9450a8d578f4221e26aac7590e8e1d8450a8a0d13c21f7c10383591aa721343934d5180ee265405880fe9a8f01ec03b8d469a93352450c4d4f909235363c688789a9331fc03d80770c4e352442f8d478d7e351a6a5c42313d9352669f8a1d0c9e0e4c1c789f118f227926a3c6410d4d35164378a109a87216c6a0c861072622b269fcc7f00f601dc33686730d4d34f63ed8d3b8de21c9269cc077132a01644a580ff002e02c426085fa976b037c5da4d3786320cd2699c0b91a6534d606a834c9a6712542fd4d3183aa2dd263fc05900aa31fc320867e9a5f1e343824d2d81360254695c4e70ea618b42974d298c5a2182693c0c5067134963af876b14122784691c6e91a43081c3934d1f8b561ad263fcc7f1a2934760ea83349a3701544a580fb01b5346610389e09a2f174463e4d1580f601dc32086aa9a270edc43e4d1183aa2e92687c7470eb2283450a82071a1b0bd41234d0b83261ada684c0e90c11341e29789f49a0b0bd44094d0389461792680c0df17f627a267fc7970e0d33f62e885e499f7026404a8cf9872a2f12458ca1107d21bac67b8a1511621c1a67bc6eb19431e3c38348b19422026c04c807b00f21e344588853194133d61c989e891631e5c4588893143933ce1cd885c99e317442f34cef8e9a33945064ced84461d0a675c2230e7d33a60c98b8699cf1bac3834ce589aa338e3f48724887f174432985e6847b0e1408d823d087d33860c98041070a046a66fc32106ad3376118881299b70edc66cc38f068d335e2d5881a99ab101420c847507c627b2669c38b08f1334632785fc999f12843824ccd893213342824ccb8bae2d1a45dc5590cc3014c46588bb125a1982664c0e9198f101c1ab4cc5997a2872661ca051983194c43c4cbf9132224265ec869140132ce32784950bf932be103872a98f7174c2ea8b4487d3286450886eb07d231ea645c74d1126217263dc7050f1a1e5c3c78a1d19662852462c0b9069522c604d80990f1a1e3c63d48af8f2e21ea1f4cc8b13c207544f281cd03a6072450886eb1322251c0458055129632bc4fe83e913ea18cc31a89f9140a2774252849d0ba232ec2f3865500a6231445888af000e027406d834b071e27a41928850997726444a3808b017a030c5a24cb583260462659c09b013201ec03c889310923286422874d10150fa664589e1094627e44ee80410c62281424c84a1195e27f438181d513ca07340e981c914221bac65a8ca113d232cc65b8347143a0fa44f68cb986422142659c3991966064c4f84cb7887a21ea650c077132a0e3c1a5834701aa0edc0808bfb194201e403b83e907de10d265ac9dd0c6228144fe81c91322251c04585d9000e280445788b1118a014c0c78cb3068e0edc43d8869143932ce1b8838f13d232c607481189917072404c80951916283450c875504ca09ac0fe821d06e20e741cd89e913e2279418c8cac995f18b431389f5094627e2656c40f06a932ae3758ca98f1e1c12653c18d01820452459c941116532962d58ca38fba20425a6cb4d00e9328643d8a1c993f13243054c9d81d2182a646c29f05321122645ca110dd6323450a878f0fb607243828a19092a1c8464589f5094627e43188a05193716ac4084c8b8136026404a807b00f22654316876b04ca09ac29583951915326618c8356991b07246468c9910ae28622aac7810efe155429b4c998132025413588531431325e1cd826a991b1c8404d809900f601e4646878d1016211264ac0c1066d323e0628bfc991b072450886eb0e0a125464689f5094627e46478a1899271fa43934c918772110a647c09b01320254313876713fa211c13284d50fb207f43944c8d8136026404a8769108e099429587d903fa13243944c8b845a006427c4c8983fa1c9a643c8c500a532162e88c83818a179a5a3c8b1168d320620283b708e931fe34a8a0098fb13543034c7b9092285263cc3cf10f931de062833698eb128c3824c73818a07541c18338923f24fc48f43fd891e159426243fb87fa01841fd4c3d8b8630f2638c391178b087413443f387e62f12637c56f0ad61c5a636c7fd04421cea635c39106cd30e62778c3898d3049c3264c678ae212fa632c4ed18c61ce431087fd0ff603f40444c63803213b439c873f0ffa089a630cb050c562baa62fcc5f158e18ac5614c5f8c5a18d45744c5d8ae2131262dc7fd108d316604b809b13fa281431586e498af0e0c62ac0410235314e4348b0098a3164c2c38846989f0fbc1a44c4d89ca1ce2625c69b0db9311e42482d5107d30ee34d84e30c3d30e63fd8738983b1e3438b4c1b93021e5c4bc4c15899207f43a04c0f83fa1cea604c4bb0bf5301e3ef8bb2980b07f41b54bf38d12181a5f6c10d12992efe3a68759177d0436086898897c307bc5e6c75d0e312f063788bb389aa1c925cfc3971799203e012802117d910f61db8346847f0f741a3410d81be08fc0748959087a04344078c3a972b0f141d6480f86e2008c010880f12aa0e044b08897186a26344ae831b078a0cea5c3c5ab0d75203e4078b81170e25844518897114225d44c689850d121aec35b85ab0ca625943198968970f0e144a8821d12fa009400f8c01170e)) (q (ReplayFast.packedGroup 6 0x38cc3f6807511a625044638e310f3e1e740294e3989721c7a71bc5c30dc538d63db87b900cd234646880749bd713546f54e338cb20f5c43e4e3190f621e41eb83d50cae014a717c0c107ae0cda716c145066d23360298931119938ae42587049c531e4443d4e278db62122712c8410ade211a711c2e504d538860bb84769c3f0c64074837706b138760d08474916722cc0034e1b85ee22d602988b51209386602984a71192245649e89149c2f0b0c16083549c2b213c6844e138ed62172708c78f15bd383e26487389c1b193c35b4e0b81d228aa704c015016a0ed443782889c0f083437a87269c0b15a43e94e038ed618b44314925924a01d2700c4df0c3937fe3c88ade9bfb0b940fe82689bf705c40a481a49bd737ac3924df98ece21726fbc76110b937d63d088129be71dac6944df18ed6218a6f7c76b10c137b634d86189bd7212c3054de9914a17144234c2589721c5a3e8c7c518491f3e3e780650fa1246649f89189bcf08741b34de5864210641d64de384460dba6f0c4e50e7d10ce0bf818316dd10c621980830861377e42687249bbb293c5858a9d1bb70bd420484409bb3045c08a8193149e01045634dd789e216242cb88429bab10bc5af4dd38cfa19ec0334dd18cee19e40334dcf8d0e1aec2be860688c7118c22883669b9b018c03283f89b97060c21a4dc98b561f6c6e3c791102137161a5834702ae036a6e1caa3077e2ae25b3cb671b8300b438d4dbf8ade171a6dec3211b77101c1aa4db98ece33ca6dbc1e30e3130ae01e8c2a9b6b00a401685fa9b6718b460c4db1937a02226d7c7590e3d36b618d831914f136ae31385f89b531ba43758b1a91a324fc4684d99891e152a6a7cb010c662b126a6c029005a17f2683c31b066906ee5008869037533be3d28706852b041c67841bb852a285450081bb0cc6281462c864f19de27746838759141221b44584d07943a1a246a788a11a1627c2677c295142a193c5008c591a0e06ec3318a0519de1d6450e809b01321a246a68849114236644f84da783262772677c6011b4a27d4506809b013201e402b807b00b22824374886d14221f544058cef108536963b28cf49aeb1e5c43c42959402341c50682951ae9366e0fe872a9afb0bd440d4d759a0e283462c8d7513ea13546be8a009aeb31646838a0d143a06ec6ba8b9714121ba43d08d9b1a92368e24a87049b37341c61f8a0c9a93026c04a84c909aa35226bacd07141a06ec31989f518b2280426a8d9a8377287462c8d07141a280463f809b012e015402c864f13f21a0c6ba86e50c6a27744fa84d5037628546cdc2951afb366c39242958fb635ea0ddca0d0ba2340c504809b01321d6442488470f1a1ed43ec8a110de217942f3887f0efe214424f849703760a5465d4d75913e2854500864f1af9341e500886d1a0d305e04d80990fea305a5cbc633172d341e5008a111a0e1d1c3a68753141228544fa86eb0f1e35d43368c7513f135d63c78d911439341e6ba8c590c9e216c683889f114228144f886891b33342c4ee4d07942235d46838a1d142a1e446c8c64f10f1341e62c8a010136025432786670cda28144fc885b0ba2224c50a86890c0e347c2648d069aeb35d462c864f1b221b4450289dd1b3222844f886891a15364665e8d911b33016402b8cbd0fa601e402a807b100e1ce46d186830bde36626d1cc590c02265403d863509e212346ccc7171ac1364650e864f1b2621e26bac7471ac322c45044c59940221a462c8a1913fa015402c86270c561a0a62cca1d1402193c62c89e510e234e44f64d59914230a262cca011aea198c5028a1918fe27f430d8c590c9e35844ee85fb13d2364430c89e9143a35646cc8da19142308a6ccc9e913e2064c1bd887113da0efc2214d59943a132450a8d5906e20e641cd89f113c2064c17a84469ab321841a58d590e2628226bacc7f1432287404d809700aa016432786830dca227c4518a1513e2357c5fc8a1110de27b262cc9fd1432280463f864f1aea1ab4331862b18b2186c4518d1b13e2287402b805518f227941c7834910e20ffa6baca1d13fa28645008c7f00aa016432786830c4e18646ba8d989b3f1d644304d999b3228726cec871086936664f8887117f227b26bac6270726217c4508a1510c236645068a151aea366e3788d7a9b331d1c6ab8a089b2f189459f4d9590e228026c9c09b01321e3442288490fea1d1450887971411364620c8d8c9b1f1bc43f48d209b1b21c44f64d8b81aa0d226c4c1ef04c1361e18d83b91a39361600b84ed01fe18826c1c6e90f4231d26c0c04113c135fe25185ec9afb357c6bdc86d142133d604d8095132a01ec2978531095a13e266ac099012e101466a8cf508ed335604c809719a935e604d80990f1a1e5c42187f5142135de10b873a9aeb132450687df0e4935ce3a3873a972f1d7c04d8095172d35c626a85ab0a0135be3ac88489adb07bc3a5871a9ad7135461f4b838132025c1cc8b829ad31d6c4244d67909a0d526b2c35716b60d5246ac8d500e9358e3a287169ac301dc4ca80d501fd357e3c888789a9314a44fa4d47896a1c5c39884929a7f1e3438c4d39878a21f268ac663140131fe68a8c7f1a8e34e45ef8a189a73351c6a48d3f143a31fc3278d391431353e04d80991a9d34e64f4862710b634e430e84c91ab228243ac87470ec2) (ReplayFast.packedGroup 6 0x29345348b031d5a075418d886715fa1bac42885d70bb222d4541841906ea0d541ab8d07067207fc07483c3019622e446f48b58dd62ac40ea89ff12e20e4c42f8a2f1a9e0e0c0208cf70e0e341c12282490f321e6c1e182c1116a0bea765c74d10b93b2642f8393144d3b1e06f83689d8b23744644ec38b56141a760c75310b53afe049808f0d7536c65008db08aaf181c2ab86b49d7b12a4489c007122d155e244857d0bce179405f84fd0aae244a75dc31b10a13ac67588a9a9d7322dc4744eb194d22b5c7588af8922712a44898919168e1bd426e4eb7917e23ba48ec0370b021374003891c9d632bdc5268ae71d620e0c5174eb58dd63ace4338afc9d6317440ea89ff137625c418d88510672341c37686ef018e02fc1e08b47190e3abe32884a50bc93ab61dc89b89d572bdc754c68915cd3a9e19083549d4b17ec246861c9d47162c2ca852e9d43101c1df84409d3f16a42d18b4c9d3b146c28f88429d37035c1f683489d3303a43064e9795161e5c5434e9582ee0692749c7d100ce3a4625e871c9d1f0b6c16f81c69d1b08843a14e8b8e9e1ce2744c5950b22124a743c03f00761872742ca39146a37245144e838b16173235cc1930d71324e3788c929d03102420c8a7a9cff1f6c3be4e7d9b5239ee3cb87049cf31bac3824e659cca2c8c3cb8b149b8300ac6e04e778b5639d602085069ce7020c35446a5805600a41a546a38d4a02143514e71810201f43544e6f83020402736c4b70a5139ae256852896bb2d745844e699cce29041bd8a1e9ccf0e141bc8a229ccb1e443d08b129cc728bc0748a829cbb397454d4e618bf605642fb4e5f81f60da272ec87b078a29a24e4c0151391394669c88790f4229b24ecc0630261275601f803d0e8527463028358934b070c4d249cd83aa2de24e4c0d5138b0d2c1a482b503e9270626085f6937b18cc3a9886093730c6c1bf8d1c936b101c1bc84408a8f151c24949b18c6626b63af88609353064c1c28448934b0aa40f949a18642101c1bc8b4e933b074c5ba401b930e006a4ccc96f134926564b589a09327258c4ce498f92b626624c1c98f1329252e4bb89929287262c4a149419306250249fc967127d24f64ab893c9277253c49d493592fe24d2499c97b126524c64a989309257257c495491192e62442484c94b121123f64a488fc8073009c01c402f928a00ba47dc01d11f502261678e50808f009c0234049804e0122021c08d008501160468044808700c4021404580620112009c013011100460088088801f003c044401b93a2006a4d2c9b9003526864da801a933b26b400d4999934a006a4cac9d90035264e4e0801a9287275400d4941939a006a49fc9b1003524f64d0801a9277266400d49359392006a499c9c5003524c64ce801a925726a400d4911937a006a484c995003523f64c9801a80ff01fc00d407d80fa006a01fc03f003500f601e801a807300e400d402f805e006a47dc94300350206040801a807700ec00d40539222014a003c911000d230e48888c280eb24c403a48bd926222f2465c93b119522fe49d88be917324ec45c48cf927a233a45bc93d116d23d649e88f491bb24f446e48f3928223f246dc94111e523664a088da8df724fc37d432b927e0caa46bc93f11f51bee49986fa919f24d437d45db9256176a195c909065501d646c80749197235c03a4053919e014a464c8c900a522fe4658052800f22fc00348bd917a001a45cc8b9000d22de45b800696e700b45b94b6d86ee2db2687c3791a1d31960098c6498c7004c6314b5b80662d6a5abc03516ad375e01f8dd69b0b004c6c24b2f80522cba6d2c6331b49329e1c08ca69cb71f6c5e0472f8de21cba6eac03f1ba937863a48de09cb31d845f742fb81220bea17cc09105f1065604781948333023c0cc4197811e065a065c0210195033601080cc85ef024417b41dd804607720ecc02303b1076e01181da81eb00cc07a40f3806603ca108c0350421136e01b84da89bb00dc26e44a9804a12a2253c025094d16b604985ac8087007c02140cf8042033a2d8c0930b6116be04985ae808b007c02240c98042032272bc75f1a5139561cc823e9ca302647284b83912e2e0a6dfc09b1b7d305e3a28c16887700fc21d4c67805a319a67dc75519f531760168c5c8b9b026c2e644f9807e13e2278c03f09e113d601f84f489ef00fc27b44f3807e13ca261c02d0985173e04d85ce8b8f026c2e345cb8136172a2e4c09b0b91036601480d881b700a406d431181320c42187c099061d0c5604c8314862f026418b41a3812e068a0d3c097034d011e01c80468353025c0d44049807201220d2c09703492d7e01f8b5e81ff00ec07f410180760402082c03b0209040e01d8102844f00f411344bf805a12fa06ec02901b90c4e04c831283f700ac0fd422b807a08aa116c03d045908a601e8228898b00b426244c1805a1302263c02d098d07e601581f883eb00ac0fa41f7805607da0f9c02b03e537ee04b8dfa9b3315946cc43fd805a0ff2729c76110c11d061ad835703fa213c64f87409ca30a9c1894e4f83260e04221440380ca100a726c6390db9392e2cc858b108d3926420858d1091391e39f81fd06a939166848a2a9c87138c30c4e4186ee2d4271fc48d0e7d38f6127852a974f07f45d34e3b89721c6a718c1ed0e31234e0a48472918f))) (q (q (ReplayFast.packedGroup 6 0x3e4e74f86b49f231bac5384f8f94e61f7c5374f8d94e21f745394f8b8dd22dda24dcc87093622ca7bbc6891ea904460d5811110d22c3a606cb0b0fba2c22088c1111eee296c51e8c0d157e3e0e2048f74981b2cb406283830636303419b4f7f9e6e320c7bec5d30baa22ca606c0c507060edc1e18c0d03aa2c647bf8f7d15223e0c57a8f898d123e1e2e88d089f07075458c8f810392263450d89d710b618b45698f830bd2125438d4f859db213b45b34f839d6a194424f85ec9f031d1c77b8b209efb0e4c5d0875f0eb21d1c5698b2b164216ac3ef8c571efa20627bfc40508322a441c98ba108e61d7c0c38c5715a530361c180c518193df60c382e508f13dee0e282869ef322dc0b288e902413dde43481aa9eeb0ee47274f739ee2088c310869f1e913dc611184ef1e913dbe046809104913db625185e51ed7212c5bb4f6986720314513449b8ba6126c2f24f6789461c327b2c62d1d8123fe09088ff04f53d8e58a87dd16253d8655c87dd15753d7e3758aee9ebb0e4c5114f5b902620441758e9e9eb3174c7abc6f710a13d562e886089ea703a450f4f518ba221427a7c31b0786031c19b4111835604447a6c86916593d2e0bb84749e93004c007803c9e371c6c38b81c11e353d1e05081209e8b1efc38e4f43808214227a0c7450e313cfe4368b269dff1e8c2d48810917707543864111835621a45728a5b11760444342868915ea189c5b7885f01be0c6c09b8abf07263ba4548411194b622ec0888eff16313cf659587df16413bfe572831b1e7a2bd409b8abf1dfe212c79f8ba1152210641ab80e914793cfe3ac875f0e8e2cac5698c07164104de18d8409026d3cf6313879910be1d643af874716562b4c59085ab1df21f7c548881907260bd455f411194b6044445dc3831479044652d8ead157e075418d8d0706720edc1e183c11176061c0888405083211cc1c98a908223296c0888a3c9177263450d86b711761aea088c31b030e0444083835715220e4c23c82e5049106ae0d58a689e771d7c3ac8a631a3e29ca0d5c1ab15ed3ce63fa8738916b1d1c3ac85df960e1f7c58541ab835622d42ef8a4c9e6f19543288b4a9e270c6c7894f338672178e42585e30e11177e2ef8b029d6b072c0e88c7a8bbf2c0418d85df0d1e1a3456b8eb515f23cdc7998eb29e6f27fc4dd89710636216c42e862d06e228bc56280c506720cdc62b81cb03a20f0c3588c830bda3cd424f8c869e6727fc4dd89710e8e1d7c57d8ac50de2338c6498851099e175479145df95ae3ad457c8eb313fe26ec4b8831b0bbe18b45178ac50706031419c83370392072c0e883c31e66321c79a8ee30bd22bec24a87470e353cd62e985d5168d3cce32885a48bbf0c6c42d87470eb21d7c57d8aff158a28bc77185ab1a3e01042ef85089d6b0c6c75a81d510a23ccc3168b7715893cce42f83710e12178c19c4f318eb228e2797c85b1d9228cc51187471df228d2796cab50e8e2ada795c0c5143d06ae53481ab1e533acc58141ab8356293269dc78f194906ae69d88b503562c0a3ccc62710b506fe50589c7169906ae57c81d519ee3ab4375831b10a21c2424081bf067202940d541bf86e20e0c5ef8a3a835707543758709004a1c1c3cd87990f1a1ddc18d83a71e4a341c31383b70786262c50c89d3142e2af45948891119219f46e988b7061606ac13b81bf03ee07fc15d8a8f051e020c21481a508e93c9e0ea8f24996b010465a4f258e1234cc19c4f23840a080459c4f2187720cda69dcd3b160116962d286b49e3f072438c4f1d8e361c5c78dc2b703e53c663ee8afe9e2f31bc2e34f1585ea1102789c3c103a20cd2108c249048e06b41084d3b916a34ec5814edd85ea26a269dc62710b61d1c3ac8edd0d0a18642648aff15f61f7c4338d3b15f93b76313885b0ebe1d1c3ac885f1dba28fc5358a7314de298c3ef85ab10320bd45308867072629c46c78a5c9e1f3b245114edd8636189c42d875f0e8e1d6442f8edd0c9e3c3c788c6b515fe16ac5624f0f86e20e9c5278b071df22a141c98ab307723772786caab072629f2785cb230b562b32784c91f190d3c063a387591dce16ac58e4edd8c4e217c1b8885b1b5617dc05c870f066e0edc44848b5916a3b7478045578ba2155c4284f0196022b9c7558f0114d20c6c56b85d110ba0dc451780c51e0f17a419c8f05892a072438d4f03844e00640e08b669e031d7c3a38ad7158a345c57d4edd916a2c0476e8b029dff3bd477f8a911a1228f277fcba11dfb2afc2048efb8772393c51e4ef988320dd477bc2071d4d3bd63a3875f16423bce63e8ad29dbb29a476e8af69de31d6438c4eef8ebe216a776c2f506fe1102773c7470ebe2b2a76eceab15ce0c6c2ee8a4d1dba2ac4204837f026f0ee419b83ad1c9e110c09b80a102c2048406588dd11d13b764338afd1dce212c76e8afb0e8e21741b8839315063bae7318ee988320d5a76ec7e91dd21c9450084c909aa2b146a78edc9dd31d7c39284d515893b9e771860915f61d1c42e83931cc53b961b983369dc71bc44284ee18b2e13c276fcd0915193b7625d80470a593b6e4338b229db31d1c39c4ed78f821c5a76ac4b509253b4e2c485c6916b22d457c4ed18b563ac61758818916b0e9c75888b516013b3e20e841b169922d645a8ae69d9b2bc41c98ecb15d922d62ee89711376) (ReplayFast.packedGroup 6 0x1caa7fac405083211cc7f9c39314b93fc65fc8a610c4e1e6442f83710726297420c8ea7040e29bc61487471ca229ca7f5cfeb14413fbe32786850d121ac4533862716de36ac42f80df01720dc408a8a209fdb1eb44ce4feb8d0a1a24533862716de217c06f83711e7629841c98a5d1dd30c847744f3b88123fa2768c0f514e906ae5348a6b0ca628fc0d58a7514420df452e887d10f23b441db83c707923cea7f4c3bf1edb064c22141ab94d628fc53a8feb0ca6278c4cf895510fa21e41db83c7079228840d586b70d6a156c6438f3b14ba0c841ab8ea7020e07fc79a85e69e7725544f186530d6a156c5a589270d6e061c5fc8a61133e0e4c239842908563f9c2bc8f3b14da39447b685ae9fcf27940078013002224f20d5ca6b147e29d4510865310fa0f241e38feb13c6267c4aa868f0d1a3b4452e832106ae3a9c07081ff040606aa768ca6b0d12299c346868f0ca62fe4530887910fa0f241e389e3133e25541c98fe916962cdc7f38fed1cae2e8453187591da229ca7f6c9e3133e25545368e511eda29cc531862d10c53cee79d8ba09fd71024530841914ba0e4c20d841d080a194c4f1899f12aa21f443c83b7078e0f2423981871fd22d2c59b868d0d6d3fa63d587a714da3f245394fe78fde3f8a7f2cea714b93db67b684a30f56073463d85e49fc721b45384fe1820e1ada7efc65315ad05960b280a702413f7659b8fd18b3e1344283416d82da1a1c59b4f9b82ce3e9a07acf9b022203d47e88a4e9fb7280c4ba8fd986360f1469c887b0ac23c4c7eac8e102760eb27e8cf9f140625d45188dcf86360f1469c887b0ac23c4c71788e18cbe22fc49640f59f360c6c08883c501ea373c52489df12a23f441b88fd51a7238cc43d83ad0756195c14b88bf11d6296450f838106ee29145208ba110be189c3198a4b148e3eac090816502c2183435d84d50b5623827ebc01112613f561b8868914962f7c52c4fd192a2277c18d83c51c66341c19b8d39075a0eac14981af0142195c46488cd117e23d448088eb03b604844578fcd80de09ea6e7c31b078a373c7e6837107063f441d683ab06360f1469c8e3310f6195c14b8a3b132e217c798cfc51d7e253446488bf11ba23ac7984fd38022250a7e8c68914763f1442f4fcd9b9e38cc7e38fcb9c660c6c1e28d3910f6195c7898ec5173a341c19b83ad0756072c0508ebf169623244668fca9d8b34e435886890d0a3b147e6808d13f62dbc4ed8fcf81be04627e6ce33021d3f2e7d3892711ba24047e54fc786360f1469c887b0cae3c4c50b8fc7173a341c19b83ad07562d2c64388bf039602847d3892711ae237c7e5c06f00e205940b080cb04f61e4435d8119008216ba7e3cd390d62043c762cc111299373e5718dcf1d893cc67d580cb02420cec0b281cb0c1a182424388b69d8b3b1453f8e3313ee25a418d83c506ae34e41d681650cae3e9a762c9f712d20c6c1e28a2b1c6604dc55689cd1a720eb41c98adb0cae3e9c42e816502c204643af80411581043e347831b078a34e432b8fa70759042676280ca81eb3e6c088841d0832106c20480f5149229045228a5907262e8442f86270c66287c5258a47021238cc4cd89df021e3cc459b45a58cae1692087c68909a2167c283810f0c1904264cd89df06360f140848b371c5e3cc64a889df078a34e443d86571e622d2a084c68909a2167c19b850702121832798c7a90f5a295c3ac8a5091c3295c3a68a5281e723844768b37032a03ca3bdc86d14a903d67cd811101ea3f1c7e5841907060dc45118409132e3b2442e86331f8a28a4344894d13b6102420d841d078a34e4719887b0cae3cc45a5877a9e631eb43d48f3114653f2e07a8dcf870628aa079c6bb1b9e15f42ec80f30c193f263ac8ba09f8f04447cd8f9701e93f0e18588489d9b1fa458f48e383a20cea3bdc8ed166e0654394c59f0d751ace2cf8b3681eb03d42654585817236aa07ac409083203d44f789f713ce0e4c42f862713f608d63448ebe81eb102420c84051f8603d40198031006a26ac4d181190726061c23b82e5048d03d61e2831b066e02ec71780b9139a3c4c6838b9d0812106c20c841d1a7221ec32b8fa71f5e0ec45ce8e2f0cae321c468868d11ae22fc471864f03963f0413d8851118e1e443bd85d7090e03d42c286b30b3e046411a87291f8e36ac7668a809f8f29fc5568adb15aa2b041c98e569f8b189c5164fc3878a341c0e5831b066e3c4c5ce841b083a34e4719887b0cae3e9c64388bf11ae237c06580a510a20ec47e0c77904f53efe010801f021a045a7dec86d15153b367668aae9f7721b456f4fb990da28da7dbc4bb0e3d132e69c8e330c9e195c2654fb58bf22b8a265ca1706362e7478983c5066e02e45a589cd0836107457189d3162e2cdc2fe849509762b442cf8a3b017601047d784cb0a053ece28489f29f6312ec2fb4faf9a0e3c4c7d6c1cb16893eae2ec80a70c113ea625a85f69f4f0c6c7898337117e02847d2c8eb0241176e4368b24800b000400285da82d305a41d64fa186360f147a78f131a720eb432d8fa111ca321a7d1c86d16113e8618d8f4f066e02fc0904f9b8222126c5278f9b1f3f0e0c5184f9d8d2218227cdc31b078a31dc51848638eca218a7ccc6910c0d3e5e1c18a3a8937194c69c41ab91a2126c59b4111835604447cac86914ed)) (q (ReplayFast.packedGroup 6 0x3e6e4668fa712023f32798c38318ed3b1632981128d5f2de47cd904081e723bc43a84cb01ea03cc45685dd0d5e405451346b18fe2134c39246af8bba0e0c7e58409156210244d589ef12c20e0c1e2831b0d5e0cdc4e68d3901722ad432789b11b562aac3588aae9237175c30346b19a72195c020841b083a40ac7ee46af881227c44b183c50636215c42a833716f2273405c81c9156a17e43378b68821f21b455c40f3899623bc07a88a101e61abc57f8a2f13fe26ec4b8868d070638cc48d810e8d5f22843588f3114721abc1ba8ec48d5f3d743578d3891c7000405088e304f51abe3448fc5132e276c346868f078a0c6c32786570cb21abc2fc80b920360cdc19d823b1031406e1e287e70fbe2cdc430887b0f521e8480d8b4a9e631a247e289971e6234e27ffc86d15dd3fde17887a910253fbe010802306753cc632c89db0d1a40fc7fb46b187063b143588d389823024440c46b188320e0c344868d0d0a193c32b86b118223cc47f789a3204a26da7f7d02b1fed3cc64f3902513f5136e30c8b6f1b5602c481040f3899623bc07984db145d246e1d38d391c66397432b87a912e227fc76744db878a0c6c1c18e33066e2e7469c80b90176193c32b8dab137627fc5738faf0bae3ffc42840f3899603d4450843911de3fbc51c9043132e0f1443d87a10f521e4469c86570c9e38cc2ee831b01e63f2c1d683ab1e6217e405c833b004608cc11d81cb20761f7c396872710321bcc04985a30b56232448d88b71f56136a81dc64f0bf202e419d81cb0046218481d903d103140ee3f3827b1202233474fc86d141d03ce1e2887b0f5234e432786571c660c6c20e841b01e63f144a685f91d3e02e419b833b047620643f287df207503ce20d8419083a03ca74fc0931d3d03ce75f80f3129a2d2a821c5dd06e23d7420c8fcaa0830ec40e5827aa07f193c32b85f9129a02e44718b4aa07b3c04519503b9f8a21841e28d391c6621ec32b87a90f4225340df8747146540c64368b1aa03725e43a3897c9fdf132c07a88a10bba23bc1e2831b070638cc5bc8b9d066e3c4c69c8fcb10f6072c05c80bb0c9e195c20e841b1b563afc7d38c870762235c7e0827b10a21e444e78af10bae3eba477c8ef1dfb3fbc52d48ef899603d4477903115ca3bf44508b2b203628f281cc5d10c0d406e4c68a1b13ae0c6c1c180c503560ce40e481d520362c6424a871d0e361e343af874715a62c842d587df102140de3a98c2ea06b3d24819c0f706d140c644b8893205f21a457f9029156140b62d58818a03f18b459f48ef91de407c581502b870606ac7898b4aa0531024776c3b91dd9407e51780f50996225c7c18ab0a023062c5a650058a621c5c296856f1da316242e548ef8996177407a8ed110d2405455f88a1147a2cac50d89d70bba0c6c1c181ab1e2640444778a9106ae0d5406f80e901ca081c57a8b2116de2e643428ad32052347a477cb2b131a286c2ee839311de189c3198af515a61a242d590051a3d23be1c18861203e193c4778ad3008216ac68f85070d0a1a24811c4c90c322bd2477c9bd13622c844778b18a03f0e0c2fc85f70172125419c81d516321d7c80c8ad2a0232cac3ee8f3ea00b40444084ed1a00a0e0c76848e386360f04471500581ea132c204841910d22afc450901f165640143428689204628f2802d005147940a6789831b173a0f0c8088f5aa00b286c4eb8f1306362e7420d841d0bba06ac74f90051eb6404435a50059436275c20d841d1d3e1f943ef8ff716422d2c4de900515a5409e3198fb0a04b189c5b7861901f64082811c8a1112e407c5958a9115ea189c5b7861910c203ec26490210cde03642fd850f1cee2b4a810c6271b5617dc7fa80d9091a1934031886d0b1e152a80fc393112e2a427e3c7b50e2d132e52c8ff11f2e2c34265849b15c5132e5868a591c6617742658fc6a03b05941d6501b8bda17a43288eb4a03316ac7a14bad8e8a2eb280bcb250dd62c5a75bc6b70d6a058c0ca85a91d6d40561bf8136a02716ac68f81410d7540462b08660a01f10645a8500d8b4e1e4c408500b80821412804c17d016d23be0ea86e91e49232e0ca88cb11dd401e35d85590d6d40167a1855d0d69400e1128742a00321a47594fff8912181a7fec21f06cd3fd60a580b301b13fc66298b2c9fdf21a45264feb90d228ba1e1c31b07853b464348a3c9c5b21a457b4c958e9230ba1e1c3c31c5923ce59b88f304f514d643489d683570c6c1e18c948227024c04786bc822321a457240f581ea04440d58a6513c6267c4aa8a6b147e3b447f586570cb23fbc0898a5d064210647e88b4b190e239446b8a2106fa0d5c75380e501c205940ff8203075a0ecc5a38b3710ee09ec37b87ed0a6a1df27e8c3c710f60a5c1d5416f8fe2381a089ca6513c6267c4aa8a211fe2217442f86270c66299c53180411fa23fd45a588c911ba3fdc7fe8b3701ce062c0b781131f5603327fecffd14e616ac758c7e71d613ff63ac874d14da29bc26a87f3187d3fde20e841b166d3fd61e3887b0f5a1ea4536875914e53fc61b883931e7629827f5c9e312aa21f443c8bf9076e0f1c1e48a611fd628847f88a670d6e1ad40c3818b0ab62d2c7fa8ff714ba3fee1908ff986fa2d427fbc9e3133e2e841c9885f0c66298c68f859f14e62cdc3ac874d14da29bc37484d5040a) (ReplayFast.packedGroup 6 0x18d4318900107063faa800d00106362e7467b8c1120f628cc56d84831591180e7c0862b06363fac1c1902106a22e743019076a0433e0431590771f0218d445190011db61f745d0874710d22b145e08afa9f030c6c7c0902119ee41f2810c86721113e064518b9b1f020dd476d4f8191462e4c3428b9b06362e743018f8108320d5c75380df040e186c5764f8191462e6c76d46038d261a4483890011db610641ab8ea70066180c077820303fe235481088509db721a454141999fe2010c0cc8edb1deb2cac8148abe9db73b6c814896113de26ac77a86310c5618d45138aad155e2aac241c0410ba203141c1831b10a217a408b833903563c4c24f848301c63eb277acedb112a217c1b8906320a53b6e44a831b157610241dc837f1d5a2c546838337088208c476d863120fd3b6e42d8747163a324c76d41999fe2010c83481991dea2c647c086310c5618d451e8ae515ea3bac569502b894617a27c0cef516320754451831b17362a4420c83751df22c84760833906ae02e406f8a3d018a03a45728af51b5617ec752867109813bd645182710c6218ac51e8ae515ea174477a8d0917422a42138cb9b152210641ba8f8110b5066618d90870332219c81586310c5642343ee827119ee2fd44bc8ac9138628cc56d900d070606ac4648aeb1eb217447aa885101c61be445b508d962628dc6398adea057219c451831b173640ac8448cf715d628cc543838308320d5c06f908b98422be2844c8a317362c4c5458a3703aa0dd419c80b9018a41d456f502b973610e418d902b19ee2a1c20c837506ae03a47974cf783aa33da815cb9b06362a2c20c83751e1b0d5c0748a369dd703142518bfc833321a44518eeb03323c3431590769e1b2e6c57d8ef9150506667758867210e228c21c831b0d5a3c345cd863120021f740cc8ee30de2338c2e884d5158106665fa8acb12fa28d456e900d07060662786d08b0fba3c3477c8afa9e1b29f45e08a889dd71d1c5f490770636228c3a3885d06e2216c3188ba1210e10e435690010fba3c348068bf51dd60c6c5ce8a2314fe066606281ab20563d5462b88ed01ce0662786c3711e1a403c5145087914618d47609087173642240ea88671b521c1c3c7908b96363be4545508996223be45435087914618d477750858d3a1a6c7a44c11806200d44e181d504892fd60498c108f971f2c5fa5083894632aa83dcf6f03aa281a63fcc7f20f54206014802d12d619cc2ff4c7f812e026c63f86e6a0ff28e40628ae0a0fb21a457c507b812e026c372507990d225ca83bc86915cd41d633985f8a0e721a44dd507190d227fa837c86915ad41863179060a0db16b4152c053125109c61e081d105e209c43ca82a4a0d712943d188baa0d32cac833c86915fd418e2049062a0cb0dfc55e506387723c52830c6731f61417e7568af8a0a721a4558504190da2c0a59fc62f0cc63ec207ac629167d010e07a80f32082414c82f804289b7189c26d505f914229845358a3f1fe6288282ec4d50e4a212c303505b8e9a21827f9c3851e75010e829904110ea03cc4f1899f12aa29ac51f80f5115a29cc02186850d1e1a343448a671fe6298c2d58eb120b3234482bcf9320aa321c32b87a710f1415632c9035879221f27f9c62d0c3213242738a6f0fbe31043968a6d040e3fcc72b404381ea410443a88ad01e629cc8298a6b147e010c2d5903510221e447f2503594e61f747f2cfe514e140462d58d1f0b4a1aec32c90109fcb21b45344f93878e22f63d4887a8087278c4cf895514c63e4c81a8ff720ae2974190905514de41241038cdd0e5a1c9c7f28ea706ba29b4244837d1cae299c07880ef09b222f445988f711822cdc0ee804305d6090a82ac32120aa0dc47f28357144207f40748b7b14cd415e7c99035072641545378cdd14da26c45328a210ca61adc14a8e5714cd0a5614a8f5499bb30dc3d08cdd16e941563a989bd14ca194c43c8e510f1a395c38b8a67092a33f281ac7d90fbe29bc3a990370e761ce453381fd09923f944de903914c93f961b883931fc93e4e4f1899f12aa101420e8419083629741c990351fee3e4c32c86531eb629943d089b114d93e4e43e83c91f2540d64f289570fb21f7c53787530e761ce4111822509c2139481a803c9fc333c47f08f54a0a703cc53a5051878e21ea827c75b188541363a38718a0970e140c98446a08303cc8208a76a0931bd41008726a08f17dc822c48f0aca1302821c4091ed941064348a68a07f1d24621503d8ebe12ec38d503b89aa1402812c4d50c19408637b88b6a03721a47554fdb899a246a7ddc191028a1ada7d3c0b90bf9132e31285f6826f19b42fc40f381ea132c07989751406293c09b8b0f1f76228455984091fb62b641bf83c506363d3c69c83ad0886196c0b08fa69fb70dfc2048fda9f8306f47e04fcd9f9a21ea7edc5dd1fb540561e28fdd86363cc2357c8cd12020f1418d86ae9f9b1e447d14fbb899603d4079813716162c3c1e2887b1bbb1e44477cb0910da2bda09bca4f074e225c4498ab307720dfc6ee40f391de03cc09b849b149104de07988ef099603d43bd8a57114229142ee81370702287a3bdca4d078a21ec3c8877a81e723bc26580f501e63eec450849b14560f1418d8f31070604dc5564fbb878a34e443d86531fbe2b843c88fba9f971c6438e875f097d)))) (q (q (q (ReplayFast.packedGroup 6 0x42363839089909a0cd2843c177034541fe2a884a6a0f707bc3df87bd068e0d2c0ab806692972814008800f129540ae1ea87ad10f53376377831d10a124161c7836685ef1f7c37487a116ea1c145dc8c3719ba21e443d8bf510260a7c0d6855d0582051c5a588cd120a23dc17b8b4103b13fc631386189fdf05e407f42cb86ae0b2c1ac44cd8bae13343054fd9843a0e5413340bb81760c7c19b4fc9879e0e0419e8335018202ec426831d0e0e1c243d587ad09322d127d9c8a11f912ffe2fc85fb02b62ffa5b8ce9b16e12d263788b489f5f1c443898576899712dc2654fa18022004c01d4cd582b6100220eca3b19aa405420e4f9b897e1c7a66ac41d0086335451d4f818fea1cea66ac383035634e41e286ad10f63c4c50b89890ac22382625c5bd18952ef6436877b9b321932241c61d0b2a10ea20ec19900863fc420e889f08322a442048abf0df62b944c68a1b13ae28f45cd862b0c6a120a37dc6311735107618d841d0df60edc4348f31145d1bee20e8f8108122f4c1db889f21021bec7408ec910b60e0c3ac8ab503aa341a37dc89f18fe0fcc2e186e708c2217a20ec4090832107437d862b0c6a1dec4b189f1144e2abc55580c50ba22ef48158ab4977b227c3e0875911221b3c6e88849055e1c623bdc6350c56227c2028cd50ef62ef44bd894f12de3e5e7758966977b227c7cb8bbd11213e5e44f8869183e0684239839315051dee3ac877a8df7102420c88690df5107620e8f818c6241ba20ec89f18fe420420e90750ce6224460f885b02a23cbe41886e6940312f46b149738cce28044b94f0f812602347d94bd38ce619dc3338a0112d60fcc556497392e637425dec6d308ea0c2c6e848f3892a3e9a471c5c30dcd1dee44c87c1112237046e8830b08ea1b5c42446af861611d227ed071143509ce185884483330664001877b14ad08ce0d7829304f506f62688606836706cc0ed416990da2932001c1990636010c3568f97000606f411981690c6218ac31a8273129a0e0c5ce427386360f1427e86af0706265c5158a2d145223cc34982728d5f0c6c1e284fd11c60f1418d8f31145a1a4c7d0416982d20dfc1ba86ae82d33c3c5de8bd3078a0c6c0b48fa0977b2f4c5de8f0f939a281c7678a0b1726228c83189ee9df3072469f4ecf8fbe2fd25dec6ad1fb108ce0de8003078a0c6c35682330c6218ac27e8bbd070628ac4cb894d11e641fa5dec31b078a13f45ce88e311e62ef26e7c0c5022d2ef61e2831b1e62265c83f48f38d223cc451648e386360f1427e8dcf14551abe1c186ae8df72ac44678a828d5f289c4518f0e883b2ab44678a7e878702c406c41bd939e261450981bd078618c451c8ae1070610721e1ca13130a273c1e19089083b0f1469c887b0cb6197478988cd126e10744e687ae883b0c6c7ac8337017e3eba1e1c3c3070628e21e1c6ad142626147ec41bd878a0c6c84686310379000e1e2831b000618c43158635083a13f43578fef1a7221ec7c983ab075a1e9c3c8813b117e23ac1e183831456421c51646af86360f1427e86af0706265c4a68a2b145a41ec51446af86360f1427e8b9d212113f64ed8f3113ed10761e2831b037b28e47988ae080070f1418d86ad211e40a41198fef1a7221ec7c983ab075a1e9c3d087910276107445f88cd1696321c1e188eb1202249c1ba90930d5e238c0de827b1e6a01bc3f382c710a2048400180bf0df61cb47c085ad09fa17a20dec1cb037a0cec2f0885091c701c403988e302411abe814813b083a1ab4470441d80d201ac03689ef0d5e281c4518ef9172606fa1e1c31b078a2de40e5813b1fde3e6a119d08f205210641e2887b0f421abc84a90930f221e9c7c98d390786106c20e88f30cba3b3c45f88cd11d624043f2902906363cbc824827b0762048405f833b046608ec396857d103123ce81486af212a424c18d86ad11c2051409d8f2f0fbe0cec82483b1177a23ca797c38306e2425c7974bbd847608cc1b890290fca20642be872d177a425e43088a31e590f0e20c902907861abe4f788cf13cd0f0e1e2887b0f221e9c69c8f932052106484a841b07861aba84ac959119e2582849c9ab119e268a848c3c51a7221ec7c9879107861e9c20d86aea11f0f1418d86ad139e2614509908d1a7221ec7e883ad211e42261bf83752111423e09d8561119a24dc46483c5063627345bc83370f5e072c05088b71eb22382846c419081242265468abb119f228c5cd42738ba20f1418d8d3910f63e4c32e865b0f421e4445f88c9169623ac59b885107560eb4139812102ca000c30584d5119d421e0b28f54a0f7174430384d120fd3e5e0cc83c506362ca483d8d3910f63e4c1d583ad0f4e1e447cb813b06360f147f78b790396285c7cd507b9f2e106c1e2831b173a3c4c69c887b142e0f0c3d3907aa0ff34e47c98ecf8cba196c767507b8f221aba83bcb25205f21b45804efd810a04020ccc1991df93bd61c08c7684e3174452441999fe2010c0cc8271205e3bd2301c5870b9109c63018270a0d336ac2fd867120cf143c810c48d09813e067588b3684e32c0c4518f8104e22c645cd8a9106ea075418d83390172400457280c51479400633185f89f03263450d89d70c6218ac31a8a3d15ca120e57a848315a5180e18d86ad20ce3e04318862b0c0640046308a2d18e62b52800c6031f02) (ReplayFast.packedGroup 6 0x254c4c99127804e43cc49a801b00160024006910d00520bdc4bd5123805225ec006800b0012225c17b8982a1af194c67e50c78016002400683710d4a24f486389630702253a863d0c700160024006837113161a9449e802912f605b4211895f21ae260c1e288af128221b448850d78016002400683710d4a24f444b885d2246435a863c00b001200341b886a5127a431c86bc9310706253a863c16d13160dc4014897b001a002c0048de7224624d486b801b218e0bdc4c19125912e217286bc37121ae258c006800b00121a9442e893d113e224c4bb910b1305448e014897b001a00240058027126a1ba43b3876b0036259c6c184a30057260c382878f10ce2502013c16d004e00ac7ecc7551fb1446e16983129b8308a4041810080bf0b74114402d820218ac0d2402980160024006898b005224f4016802b223637043b08931000624ac02f871ca237446c4c5512185be08a2014c16d005200ac1c7834a80bf017402f886f10d61f4a88fc22906dd44760cf86dea22f0e341a550dd836e06b419a416d801a002c004816d128541e619285d510a116c62be85b08aff1af42bf85ae9edb027c5a2495b894631d442585e882db41e44b1895b081e0034004800b02da255c014802b12760d341db90dd223a445c4cc862b1eda25da88bd11720f2258c4ad840f001a0024005816d12ae00a4015834b12760e6c49890dd10b244744a48945005a007407486890d221a4c4bb863512ce010438d897b06b60d5c0ff8203064a235466688b6a22f41e44b1895b081e0034004800b02da255c014802b12760d341db90dd223a110c0c989770c5618c44b78f8712d54376004800b001a4374488800d0012002c4ad8321222d437686e895b20f2103c4b150dda1ba44760b6895706e21a9288dc02d00561d6438d5119912630a286ec95b06ae037c0b6895720f2258c014800d00160024015834d076e110c49d80e90326266486e897682db05b44a7511790e224aa6aec4d51ab944563ef872ca2270bd4816511187960cd4887c299088144368578982a217194c63c50aba156260a86ecc2121b944261e784409f5b07447d6510786e6101c64851058eaa21820b6c009001600340b68942a1ff198c2fe416d92b60c6483c896306e60034005800921fe260c87d816d132943ee1e78c7682db256c83c8963220a103420580090016003487f8983079e43ec4bb83731b6a4404319896f02da259a343c6870e5105b607483191292251400e80bb066a0d6426681ad116605b459b84d11d31441683c89630012002c00690ff13060f3c87d89770326256c1b98442a1ff0024006800b220a43ec4bb907912c63dd487f5105a0f2258c4ad800d0016002420390fea203189c6da50fb92b60c6483c896306e643ec84080c5066e41e48808962a1f7256c18c907912c60dcc006800b0012260c1e790fb0c62441a87dc009001600344c1910512de00a4884864f190a43ec4ca5109a0f2258c1e7895b06320dcc01680290bfe441e63b896aa20b18ac6da896b018a256c18c907912c60dcc8808336a207217c42d8761073d4406006800b00120f3c1dc898321ff21ac49550fd818a430a87dd001122143e6006800b00121d943a990b2a1ef18ac30d50f5840e387a640c18705ca3202431c8a110c543ce3b390d696cb1f745b250f1844e1d0a3f6c7ed11a141e683c800d001600244388910917b0f5445e44218842437e0728356a1b7437c4bb50af922200b401490da921f22fc48750798016002400690af20f2260a873c00d001600247cbc62b0c6a25bc7cb893aa10300340058009132a18c484050af92be256c87990af21ce255a85ac65b10f142be006800b0012250c8788419064200340058009215e18ac4b78b51127542be45190f1065a0c84006800b001242d41ce8931000643c41908be7078a42ba85ac3c510ca42bc196800d0016002485a801aa1e7257c006800b001225dc873893d21be34e2878c377129d439e006800b0012439c4a142c7858e2342877c34b08960d32876c47f0a6d43ae07886089a9b193c6a643d9917e243c1ec50e7805200ac87350e9805200ac1f7834ca1cf0e641a550e5888e04fc2204141a1ca110c0a0813d19e143960a3814319e1438e34881bca1c30864214836ca1bf003400580090c9e194c6a68994a1bb0024005800d1221436e33685fca1b321e442886ff0bc9435e013802b21ab0c3413550d38c5643464518c22a19f3cd447881d8a19b1ce4865c73f0ffa089a85dc1d51292251400e906b21762dda864c6ed0dde2d1a863c05d004e00ac862c26704d60b4418950c383aa0ce2688c00d001600243a68767126a344449850c185ea090285fc00d00160024451889f12c62d0c00d50bda12624c2859d0b3003542ee37686ef168942e637188530dbd42be3ac90af12f542d685a8198a16f0bd44da50b58ec21d544bd90b385ee24d2858c7a1003542be006800b00121d9c68e8930a15b129424e8b44a15721a448848818f5a0f4444050a98c4617e2673c1d719cd429e3df87bd00cd1f5603180610fa9429626a872aa147135464e50a18eca14c284fc4d709b22ce284ec3f507ee019a84dc5c50a5d426624684f8a12f1a1c74c4279858e06d413c509583de1c62849c3cf06fe0754846509187a60634224508f8ab22382836c87b10f20f4c1e8855920d9)) (q (ReplayFast.packedGroup 6 0x42268448708a26b171431786dca2671d44898c21b0e75333e3d58ccea25f228489684730336019a896c8a122570c2c238512993d200440078013131d449e6cb8b99030203fa891c663215136ee55f8aa91b762a42886c5c5114a1b9a880c02500461c3287cc94d13b62332879c73b0e721384111803ea1d341e419188b6a1cf014c49c87aea1b705fc07f50c793ba0044009800f1275430e18c837306a916a62d4865112cd06460c886550d6d42fe0bf8100a177055c06c50b3a15e0d541ab820701d228d2857caed1dee2a62853c51f18cd427604c809504ca21641304b7185e62d3248dc47d123500260048b70a10b002484e507b801242127d0c0091f411f2e00487ca9eff00248534f73801241ea5ffc00917fd3dc60048f709e9300247a44e9380123dca743c0091d2501fe004807e9ce30024738407d801201f201dc009007502060048080807b002401e4e3580123a1a01fc009007d275600489d49ba700246e947d180121f426e8c0091ba137160048e34983f00246e24b698012307a1f9c00907e523060048b6880cf002403343cb818a064c18e83cb02363dfc46080449c33214443c8e330902195c3298e189b6b15cc2604d898aca15226c1c2b1062535360a681309a230aa4143496f801225ba4cec3ef08aa05441a4498782a211d24bfc155034925ee1cb8d8892df1f643ef89d5126925ae1a4834d073607d24b3c6890d69258e2e2874f0a5507365ba899d0399074e0e981cd839a2d124abc3910846379a18ec1cf063a0ce24a7c39106d9251607481148df71d944a4455f8c6a3b020b6c0c52185009e31a8862803b03f41b4400d8ece2192005c8a30df500264a7800d00160024013816d003a255a014c7ad07a221ea00ec009001a002c00e8995128a00a4886405d82f20402014c0270abe25fc196843900ba00340058009128600a44bd800d00160024857405d805225ec0b6800d001600243c687a10f2e261c4a087f500ba257e3a88c3280bb1fd40b6805d001a0e94880874d1e721cec112830f1086375c2898db4928b00340058009004e25140b6401d804e05b4006800b001200744a2c95f13250076062802912f6431c1e580c5005225ec863894503aa00724a9c895129318d442d401d805225ec4a4801d06720cf442783cd0bd212944b7494592a60034005800902da2514013455f804e05b4006800b0012157c4a2c39512850f2e1e581d70679157e006800b0012250c4a2800d00160024498896b12c6009c863816d071e24f42af893a928b00a44bd800d00160024498896b12c6009c0b6899522520e3c49e8db503aa18cc4b3910d001a0024005816d004e24ec1c7893d005225ec4a48945003a3f222afc0c50abd262e26a84a3201525de2e290a08abf00a44bd81d51a622e9419e833905460f342af495792ae0e3c4a1455f805225ec4a4801d0abe25be24e90bf190d25ae006800b0012009c0b6895f8726250a352c0fd06dd00ae1eb80c10679009e4af8d4d001a002c004802b128600a44bd800d0016002401390f3216500b617b801a8057257c014897b00563534863816d00ba00340058009126225bc00d87a105ee25fc4c586a521f226f449e896b139a24ac2118c3506ce0894188802d114633044bb496f801a002c004893b12be00ac6a6800d001600244c586a510c624f431986350c5a25ac4bb896f0ca632124afcd4d001a002c004898312be44944a1495f9a9a002c004800d21d224f4015816d13161d943b588971262217c3168003217624ac86d8c3480b70b4423b402b801a002c004894300b6259c6a690c702da003400580090d4a24f46c1802b132a44046da88531a2242ec86d8c3501e6257a86dc16d00ba002c004810106ca020c0b9822908ee1d3418850bb82da00241b3836b08560402688c00d00160024893402b8016002400686a5127a00ac498802912f6128c006800b0012344486188bb0036031c05f87a5217500ae014897b0946002c004800d004e43cc49a802b0035360e4b3800d0012002c49d86a5127a05b445186fb12d60314014897b0946344400d90c312a6009c49a802b8dd2360c01550c383aa430c4268b7680b735344c58b8b0012002c0068d4d224a260c0b686a5127a00a44bd91231262431c00d89cd125630d4211805d21ce25fc1b38225062200b445190db1aad00b602d800910ca11dc0b9802ca24700340058009004e43cc49a801b21cf448c42e46ed89321bb438450bf928a007418f831d168d301606f8c04a17b07f413350ab8b7a20fa7cbc19302293536006800b0012250c014897b1a9a25ac006800b00121a9449e90ab12ee42f44c188951f2e217a85ed0ab12ee002c004800d0d4a24f44b190bf113e42f400d50bf9a9a25ac85589770016002400686a5127a00a44bd90e710bd42f60148b4312f542be01390bca103194c84050ab8012002c00690ab0016002400686a5127a35344b5910b12c5420687d884f190535364b1800d00160024894910112de24ec6a6908112ee064c34490af1126260c86d86b6a103002c004800d0d4a24f42ee802912f6420485f8982a15f0034005800912c644a46a686ad215e22b26a6c00d0012002c49d885f0c6244044b789770d12064c6a686b6a2530034004800b1285431e006800b0012431c4ca894306e2003400580090d4a24f449d83830702) (ReplayFast.packedGroup 6 0x3547f381f910de219c68c8401072611e26cdca0d1b4a27f44fa84d500ee040484e8099012e01e403b839908ee11e41ee84371b362e0284ecda500ee04044fe810b13ba01ec35481bb00f2015c02a80591fce03642fe84c10032123c0fc8d19072630d4098864d1b613466506807913d208b470f909d1a3145e618c8e40a2ef33d437e8d1513e20f8c4fc8d250376015402c89c10bf2458e61180d89383005c4e04da58376015402c8dab0c4e44f461184c11aa3005c06c4d259a2a27c444b88a122c533d61f189f9037634544f8863322ee28346d28a1505ee1f7c50e8897173627a467a87991b5644f46a8850f170933d650686331a4a33d26d2c8a11b6636928bbc3e313f218cc68a89f10216281404d80951a5a26f43a989fd072614bc34489e913ba0fa62648e9887c7042c50283e9141a0f8c50e8d79198138ae71585e487c70fa45068d1513e201e403b807b112e2e0c5f88fe713c20f8c3a6917710b90f8e1f48a0d1a2a27c444b8bf113c201ec03c807717063f9c04c809722ee11e41f1819913d945de0ea8371072627a44ee90fd8632349a1f4cd1513e201e403b807b236e28745c18fe707d20dc41c9839d21f90fa68bb8a1500f201dc68a89f1236e287444b86e90132025c23b847907c610dc5cd886707d145de03d807900ee34544f891b7143a2e0c7f388972366026404b917908ee11e48bb83b707c610dc8ad89e11a3a46e61c189dca2f30e4c4f49179234946de68a89f10216281403c807700f60bdc3298a15114246d41b8839907260e747f390fd93d227844ee831921f946d604c80971a2611e28d9c6e91a2a27c404d80990fb21f7c50a88a1108a211c3c6876518ea27d2479c11b11e614128d8c10122a546be43388aca35b1a2481c51aba142426429751a9853a0a8c22451a78ac2156c35e47298d1a1ca26cacd9513d946963748726a1030e048404d798f4228543a68d78a33f1e5c37588af0e0e46761db81c9068d45ee0e081f49dcb042c0214d8d8f4a321a68accbd00f201dc03d8a1d1a2a1e5c6bdd1891421345650e807900ee01ec6d88d8d10f534063ee8d0499f70ba44684c7f8132025413581c104d12ede24884f2965f194c5fc46ab821628144fe86890ba234244ee410b9a0227e404b8d150136042c4fa862f0dbe31fc50c807b00ee32f450e8b971412227c50a82f7141a34b435580950ea614c424a87a11cf235ea085ca19197a28748cf8d9513da0efc68a8d0113f218c42048ee513fa44f46d5849519f627a41908b2f13ba0d5c22180df02162eda597c9e9087201e403b805700f6016459783731fcd33ee6ca89ed233e31fc204889f142a32f450e83bf19f53b966ca89ed233e31fc204889f142a32f450e83bf1dca33ee67d89e105ea11048ce89dc99f731fc44f8a151a0227e43188cfb072a2834729917a9dcb36544f6919f012e345404d8d0113f218c436f8cbd143a01ec03b86010d56400405c83bf00f227a419091a51dca3f9a8d2c9e90872015c02c8b2f230e27728ced19d06f627a28bdd17b1411468e1e78319066d467e63f89f1114628628c9c015026131fe68089f918fe18c450c4d159a0234544fc517f87a6364e32e887c9ac3196c24f85e496e30bb45b84d4b8e8e2172680d17f0c0201ec03b809b012e467c6a586e30d561a146808a15197a287463f85d113ba342430389e90992286431a89f518fa28346c9874d10f63ce46c68d611f6627c26a5c1bb1431340650c880d197a28748bf919f18fe17444ee809b0132025c0dd86350dc627d43428c7d141a34044f88d4b0732217423c8747076e28243d0887a9a9717446a58d0913d1352e03d807900ee3f9c04c809719f60e4c0cc8d4b08ed34062e8860100f601dc35580791a023f9c8c98b409a0310e4342860113ba01e403b91a3086a34246808608a34701ec03b88710d5546861bd8319230d467e50c889f142a228c4f88cbd143a01dc03c807b1b62363465e8a1d232621ea6c6c3bf1b19467604c809506e20e141c089e113ca33ec50682f7141207bc3b0826aa337031419e519981ce1a4c30451978722379a8cac1e9069930c60208385186145fe04d809700f201dc03d89fd18b22864315917ea2df45bc2f24c1d892a30728c9c7911af546464f6918f90e236c28c6c3bf10f5462e1e88440a31321b46d85187881e2d4259ac74b166945fe8bf86dea30b0d2c0588c1e8317062c35b5183853a110212bc36f04ae0da28c0c201116d45fe34a8db0854b0a942d74ca18f421c121f4ca1107d232828bec6531abd45ee44a82f7143945e604c809503fa081c4f0839d0ece09a28bbc3190636352c4f4517589e21ce28b9c4950e2d45c60fe873ea2df12548b6cc1d10f145ae4338a1ca2d3194c50e916790d236c28b2c52f213214c28b1ca1d05ee28525f5c423071601848b0814b02a20ed4237886f059e2fac1a3516187160d228afc3bf14f145761868840a2b71d9c8acc39510b9455e3c7877c93a3213c4e8515594f2363c551515386d6017c1b4515182b2319c8a7c01701b5451e1a5834702ae451a8a6c34722970f941f38066a2930d2c1a387190e36055c2b991478572019a8a2c7551761450e43c887d0f4e0f2464351418736011a89fc2e1086e0214403513d8c4e17da89dc57502b6019a89cc64d10e205c40a48130a26f22442fe87150699))) (q (q (ReplayFast.packedGroup 6 0x154504805713ea042c5028b97071e27e472b89fd13ba064c02c449780aa28240858a050376194c3c6917319f9039600a81e9183d01660858a0500f201dc03d805922d21ada02cc10b0d12281202bc0551412042c502805713e2285424b8a190eb21c640e4805913d203944f28909071e27844ee8cc3832632f61c28041182f0464602824481cb015c4f88cc300ae27c465e8a1d079e286450a849700aa28243ac8719039201e403b807b1a0e464202cca19142a125c02a8a090eb21c640e48cbd143a015c4f8807900ee01ec02c8fe7079e251a02ccd3713f2305c02b89f1143224244f08379142a125c04c809b00aa28243ac88430fb2039424a85e500b2212c6908a0c9a6f015c4f88a19121227841bc810b140a27740c980411b35305e02b89f1143224244f08379081e042c5028cbd143a06ec43b8da70885251e1b98d3680b332f450e810b140a015c4f88c7910fa0edc1e989dd03260162045c0b90bd901660458947197a28740dd80551412285460b8a110f3e1e7445f88df1432279448489e1092e1d6438c81e901ca13ec03c80590082046c08c80b9013e0d24066838f0bba089c71f84be9a8b221c4564a1580f201dc03d8d491429015e02b8a1900f201dc03d8d6f1142225c6a28a149adf042c5028a191ade28542d580551412039424a85091cb236044ee4d6f80aa282404d80991add352665e8d45943a35140dd40e580aa2824072871700af125c02b80591a9232f43e94d9f80820e141244d9583821cfa072ca1901ca27f402a8a090e8e28343ac8a150ec2278426a810b140a16ac3ef88190a0e08e43964d4980aa28243c687bb1a91346e06f8d0f8d121832072c0551412039450a8759143132ee4268cac98b3005406c449780aa28243c687c11a9103963008c59143244f402a8a090e8e1d844f080e5092e32ec1be89dc99770dc44fc89e100aa28240858a0500f227a44ee83851af627c40f48b830452454c50e8d1b0ca60d2423191b4892f286402a8a090ec21d1c3008c59227a03940858a0513f228344f085ab1a1e27a44ee838f00823d0c24f84971af607240f48249048a454c178820101be32ec08b4d7b983e461400a91529a1f01545048747141a1d844f0820713ba0104687824513e207245c1871d143a1e340dd40e593f228344f0807900ee01ec7f391b91af603944ee4d7b93c201ec03c80771fce46e40858a0513d227740628c570082064c08b89f101be0e4c61a80f313d935260dd8a1c9a8b1e446bd4d198eb22e32661c38113b906ee0dd89f90216330a64bc0c506ee0cda646c3bf216d274606f860c837701ec03c8077037628644848fe711e63652484c05514121d8404c809503de325a479c3c510f51bbe0f78397068d11f66d580b116dd072e20790c2837728644f080551412042c50289dd0396189c4fe81bb141a1d1c23e84c90e7e07f447984b50dde27a41be868913a23422377c05514121d1c39c87d90e7e07f40858a05172e27d44ee80410bba33ac484809d213a1a2450a8fb313e2064c1c28b4102361adc1228c8d0ddd23ce02a8a0913c2072c0dd8a0d0e8e11f426487390fb21cfc5cb89f50216281403c871b0382089c4798c9b142911f64f081cb0376283402a8a090c4e27f40858a05172e27d44ee804108fa28543448505092a23cc74c89e891e7015450487470e2e277403c807700f63ecc4f888f3103e21741c78d1891e70e1402a8a090e8e1c6c0e48b9713ea010439d81fd048911f64f080551412042c5028b9713ea39dc4ee41bb8c4e27f40858a0500aa28245cb89f513ba010426a81bb1d8628520ddc05514122e5c4fa862713fa135404d80990eb206ec4f888a11f66211c4f487d91ab506ee02a8a09172e27d44ee81bb021628141c2819309aa010447941cb80aa28244f081cb17b2283423e8d9f142911f60858a0500aa28245cb89f513ba01040dd85ab1e86141c24a8d49227a27f20e5c9e113ba01545048b9713ea01e403b807b06e235143ac8747142a28348bb89f107320e4c7f389e901cb081c18c810b140a16ac0208247048a0d647a1850705d6072c23e84d301c945de0858a051b4b16ac6be4d458216281402a8a09172e27d44f08da5142a16ac6a28d7d13e135161cc810b1b4a285402189ed213a1f746a2509d8216281402a8a09172e326c4fa4da580aa282404d809900f201ec6d289f111422e4c42488470f6a202a6d2c10b140a0dc44f0805514122e5c4fa89dd0082064c5a089e5071e27a46cdc1bb0236046405c80e91b5627f26bcc6e918e9243e0e181f487b7243c1ed4d1996823f9a68ac21506cd33d62038cde93831e8469842c38886112416182f8932300540e08c1e91630c641ac46ef8216281404589470cae196445f88df019903964c8808b128e03940708b3887c71bbc0d68706812f0edc1a44055943233d41f189f9037634544f886fd00aa016445889c10bf2458c06c8cf513ea34544f888a1142a042c50285ab012e225c50e8d7903760f8c4fc88b1073221844ee875513c234644fe913d1a4b12547a14d1993ba225c50e88a1142a042c50289910116251c3448c9b0fca1f9c43d8cd705364042458c07900ee01ec8c488b0812f33d41f189f9037634544f886fd0132025c03c807700ae015403d8059141a1ba46928da513fa45dc45889dd1b36005400b84c10bfa) (ReplayFast.packedGroup 6 0x484e1c69146a10f1b9c84386dca223085401e4f6d879e0dcc18c835506ae31e45a09111066e43740a285611ed94846155828aa41f08941b3520d8f1e326a905c753224948260f1871aa0970bd4825520783c20d1a770c73b1dc21cfa902c78d1935480e31892019146217a1d4c85107521dfa142c285002147fe0438e8f0e861cec3a484f0a3fb088c10a8772a3f720e437043e187c20f7c03351f98e9201ea8fbc3a3068d47d62118366a3070a8c8c1510f853e443a897c379064607fc656405580aa44ba89dc0552275450602a9140a28f01548a3514d80aa45328a4c0552291002602a8008a10b0154842507b80aa41ea3e5c0550f953dfe02a8f7e9ee701547b94bff80aa2ffa7b8c0551ee13a4e02a8e929d0f0154743401180aa0042007c055001d004e02a80129ba701546e947d180aa1f426eac0551ba9371602a8dc498cb01546324b6980aa2da21f9c05507e52dce02a8b7291830154460404780aa011a024c05500912d7e02a8b5e80cf015403343d985460f628f9c74f0ff6139439e51f18f6a1e2a8f7c0550cde19ac0334cff8dd633fa8f6c2b503f147ae15b834c9fa701540098fd2a3d316542cc8ceca3cf1e5c6bc51e580aa374c3e951e380aa07bc84a871b0ae6451a8f0c40f1575477e5428207160d477637086e50ada17228edc89f1b65452e02a914aa3b30ad48ebc15b07fd475602a8753008e14aa7ebc05500263f5a626c05506d61cfc626873aa3a7186c8e8c0b101fd473e2078419157e395455451cd89a6167c28351cb85be089a8e4c5f90bfa18bc26051c780aa19c433a8066a38b00545c0838f016227128e1c0550022003c009892a850f0b6414351c180aa12ec7d887170e3639842ba82b700cd461e1ce910514de0034539885f1ca6225c8c351bf8d1231f2006c39d114200328dec58f092215228ddc7550e752e263ab8b88a37303ec1b751b783c63a3a8dac017020136060bc8d80a36705440d151ab8e8a1cea8cdc7490e7546460a886dea3131fa4538518794da0bdc53b4f2383063c8a8bbc8a522b906e650e835506ae214404f81b9168d45ce3b48848a2d70c2c23c516983061b8a6e8c055108220fc18585c31ba20fcc448515781f201f2899c78d0b3a20fa152c6530d12345c2e88cfd19e2181c43c887d12ce12940a184d90f5a0a9287dd1ab04bf015412f8046a1d31064190835ca1c3010c52f50c385ee29ca365c0550d9606846e28844a13f0864635509da31a297a83fc21704cd41d607c812f016d3fbe31586189f83089439d4fa18ca635d27cbc59500ed3e1614d88169ef713547a4c7e9187d3c8e34b8fe69dcb1fa46914e7b8dd639ea761c0550eca171431a88630dba0e7402390a10a5e123462e4eb794be0c8452e4eb586e6331a4e0caa5153e290c4e08aa09cfb2a7c0ea8a429b4f01843414d9b954a1e8454f4d81816a04c26b7ca6114ba288452f8d4986f6101c7f44d3780aa003c7d04d2d9fbe2bda688c5870ac6172a673c21906cd338e06283811f2d331602a80110026003c4c14c7f9b922c4a626c17f16bd30ae16f8058976f03f430d405980aa016220ec32d0839000e117800281e70cb40794b9786f6461a506c747141920163bb8e7c8f371e6c67348039006021c4024b839d7e3ada50ec84d21d11076117841c83a7008c0e94a19806e427a0ccc32d033128560118eb4942300d479148cb811e232a506cc951f0906fe4be81be94131bac8ab4a05870243ea500c7c314012476242891c93fb1bc467149f98ffa44ca4fac39121c127c6311907493db11fc83f49e9852e3f024eec2d71ef5264e2c78bb69213070c6884497816a3fba0ddc0550022003c0098934812b0154008800f0026264a03dcc4d00f1017605a805c80f3015400780130022275203bc055185501660088f4880af2b947bb8af480ab0154504805713ea34dc66281bb0f1a24244fc805514121c640e489dd012a01ec03c807700b23f9c085c3cf0702466a04ac07b00f201dc02c8fe700ae27d402a8a0913e228643af809513ba0ddc4f48ba10216225c50e410b9432025402a8a0900ae27d41b8810a812b01ec03c807700b23f9c02a8a0900ae27d450c8b9713f21d7c4f88497072627a44ee8319012a28740dd878d0e3227960e48d26812b025443589ed00b23b9224bc0551412015c4fa8a190ebe27c424b91251439125e02a8a0900ae27d4085ce5713fa1d7c24b409580aa282402b89f514322e5c4fc875f13e2042c502839d1cae27f42e880951742225c50e89e18ca645ba04ac0551412015c4fa8a19172e27e44f8839d1cae27f42e8807b00f201dc02c8fe70216281404a8bf1112e28744ee8653190502660e484950e3d025602a8a0900ae27d43b18099012a01e41348c7f0459242602b89f500aa310c50446ab897617f202cc0551412015c4fa805913e228645c1875f0732287472b849713f9026e20c8ea680b328646a4805713ea01545048b9700b228544fc89e9141a026c31686aa813701644f4890913c2081c02a8a0900ae27d45cb89f90136025429784c90e561bc44f2916b1421285602c805713ea34b44fe8a1513b9352602b89f500aa282469bc75f1431125e0dd878d00ae27d402a8a090e2e125c25d89f8942b0154504805713ea2e5c4fc89e902163e2450249e582162814329807900ee01ec5fc919080b3)) (q (ReplayFast.packedGroup 6 0x2112996c2e11d1a10a46d4886903924b2c3b2932b8e122a7c5898b19156a2c54992c791231947f600c84c3097e1c4c2b2876f8ede47a60c1817b0c991dbe008807705b2071a2a2c8710a8a47f428f850f097612dc0428087086e10d4042801510d217e492e91e926261dbc34f8697264a4c5c3b293288edf17e498988690c324c943b7876500164ca698c932780864c8e54f8aa105ee2a923b7d3230edd4c9600a8215072204041b553238ed24c5c4529134a6274bfc06b81e500cd47a667691e90b26193292ec14b026147f60428871010e10dc21a854526261c4c25e92ff262a497434f869710da47f498ec7590ec24c8a8fed1fd0eba4c5a92ec86d010a021c21b9315086a005492e931d23fa1d84005932380864c8654a8a9915422a8c72d8aa4a63f4ba453951fd809247f298ec087010a10d43ae8759262e16f445286e32272116498dc59310894c660218aa8a4bb02140438437262a10d4024931909b647f63b991fd0722071c92e8260a6331d743ac93190c9a163c30c8623262d4c667fa9123262f010c5535315810e021400a886d0446071c8f4828b00c204c4326858f0b2633b2989c08510e2021c21b84350a8a006400a84950982018c2b2856b0262193443688690d3e1a5c2cc91e9259e4b2424a84530ece2284422885f089a17cc988c349261f010c52f8e7d25b92e5618d8b94a61b39944798a4311762a7a974ca6f25c3299c5388e5b14c515164388087010a0064970871325d214ec2a285870b223f2c25f851f0eb610d4434917d08bb1b7422e86dea617294c5508ab71dda29ba984d1b306994c1e58f8a59157a2c94596930585ea1f6c92153038de21c9a980cb0715422adc5378f7514694bde5528abb14e62c2c7ba8a38a5e32b842e88af0a5d72b7c3788adca3bf477c52752e9a5c21c4c4388087010a006421b843525e24bac3ac8fcb07264bdc342869f0d2e21a43af876125d20d1c02192f9952a2a6455092fb18f94bae43892e1010a021c21b92eb25f21a5c436886922f94bfe90e92fd87160d1a97dca990ba22a5a977c019097e47f497752f9a5e24bde0428019002a21b432688030262018c25f850f0a3a166a97ac019002a19340988063097e4bce28f850f0c314bc63898087003221b43a48223097e4bbe0e3806505154bae43892e10e2600643ad8745097e0194043886d0516071c0fe92eaa5db2c9c6498b20a5d721b458f8c9316494ba60728416a5c321c4043808500321254261851f086e10d497092e78eca1d4c4368869173636a445192e5a5563994971c70510f24a8e9518adaa5c321c4043808507fa005400c84c500c604c421b849525c247a432652e190da4b7e43492cea5bb36a438492d6a5b74b5c96ccda925a54b5e5898aeb16222b2496ac4d513f94b4e384880514e2075452a52d1964a2c5c73d8b2c88a7115c2298844a59f2c9458b880516594b2e6d492ca9d9b3b3459252cd96261fa458852cb8e122c5a964d2c9256d481e1cd9206a56f2b4c95b8b2aa59336a4962ce65258a1c145898aeb1622396c56452c787360d1a962cb1d16462c5457892af1e914b0e57a8689161d4a969528aeaa5832c1c3448aeca57f2bc43448b0aa57b1cb456692bb89aa2bba95cca53209628d295bcaf5164e396c59052b5a55e181a959cb1d19262c8a958ce85146d4abe58e84d5159d4ab65898c9316214aae5958b2719522c626d4cda916261bc4588517d965a2ca45928ae322fa2c32954caf30d122c32953c2f7160d4a963448b04a547194c58252a196562c9c6558b18a53f29f45468a8b15123724542529d968221e4556865315654a6e28d92998ad612fa14dc29b11c14a5e8d986de805b00b449952958b921b7c2a59138882f018c0328400882b105420b8b36a52707bc1cb834e8fd708143f5872691c7229447152918ad615c4373528f861a1d44134528d99fa2b9a945c4ab0a56158c249507f83c241fa944c62f24f94a1e07c8620a50b1d2c941c1e316cd30764088c1d0a014a063a5873aa457139c915527f85ba089a93ec749238149ee51e8b2b1cee2c3a93cc3650e8549de1e28e289c871894721527580920982939c5fb1cc20362938c6c50d7e17da937c4ed007d49b61e78442a4d730ac39f52698e961cfa92cc4ef085610a492c526787222f72932c21d07221d446269196a4c70b4c4225253844633ac3a1859924c6378c0c08d3724a63a3c0f48774a4c716640c182e10021498688782ef0491497e07d8620a4bb0c1c145525b885601dc1c584291a6e0daa92cc011248d495e1b292530e85495640087ff1a6d494e3fd87fd1a6d4946423883f05660c3a927c8f5119149363e88842a4970e346f352498f223412923c4ed09de003c01f524582a6068a4ccc013001e00444cc52438f22204a920c2251ee2188291fc15901b516c628285b10a1148f61348267055e0c4a91dc38d19cd48e691c8159238e036a91cd23301b648de03384bd0bed48ce0318151246548d61ff806302a6056c919c5c90dbd48c660f80db00c207d2917c73b044a01ea916c2af062148ae3ab873ca453162427852278c7617e2912c30f1bad488e1a58349138a3ebc90e522183e2451c38e521f85a20c423f6c7ef0fd948761f683eb00cd3db620786f31ed9359642886f31ac9486e4508db2a4330e5402352178ed618cc90ac39510c1) (q (ReplayFast.packedGroup 6 0x17e43a1848d007e035498b5257a6620ff412e81fb092a495c9ad851f0be64e3c35485990b16114c96887670e9a2284422844d26214e3e214869f0c4e4e360078fd2a6b74d6c967938b91422e6a9c4c69f0026003c71a535b8e9a4b4292bc25d24ae1d943b3874d1142411402f8b9b0c9a17cc9b9525784ba495c9ad85f90a3e18ea9add25d0c9a36642479045010203549ad52578852125492b92cea703186c30c8d3726ef03ec274803ea4af491c92b8620a6630ff412e81fb092a10d4218808705c20b749b3937727021a549c293310c621d0c6d4935d0bf22e0406a8100a663021c9c2849525421d0c6d4876d2662147c25685f901aa01fa9c2c50f26e94e0604388ad0d524e049c2876d0ee2189c9c3c39510bd4e1628784ad170a4e0e07d807ea70322b424a93710c4e309c3aa92a126964cc402186eb15454dfe92e85f8a6ef0ff412e843526ce0b4c17080870862101424a93470d2a4dec9bb87650ece1d3444f8c2725b64df65548b19157e29dc7568a5aa6ef0ff412e843505c20b4c9b38405010e4d1c34a82dd26ed4dee36186c510894dde0438495259e4dbe3a7937aa68f125487886a9268221144558dab0eca1d9c3a680b90876187406f823d157e296c51e8dd9870a376211ed34b100a370c9a3880514aa2ae45848a37032608f212ec08504b94d9e1fe808701060b8416e82d31b32193492e85f90a3e4dbc9bb93670c62188c3b6937ba6ea1d0a9b3cd990c9a49742fc851f092a4d9c6d5885310b237ec23c814d0262005c26084f1082e1d0c1a581c925b94d9e28f8775165a39949b39379954e23cc53a5367872e4d9c1a45377a4ba10c49b99370a6eb123427853739b5621649875371892a4b429b7c3fd010649742fc851f05a60b741708087092a4dc493a8631265e15ac9b784c0a4eb147c24a90f1108a114c429845106924c5c3a892cb039249d29b8c3fd010649742fc851f05a60b741708087092a4d04318862326e24dbe246936ea6e3021c278936f8e864b3a9b6cb270fd22c829a0d0f1108a214c455530d9cb62baa911cb2319fe2c52878c51d0ad6171a1fec87107f907de0fb82baa1031d548784ca98026003c4a089331956006a4ecc20716910ff6434908126ae4d041fe81fb195205ec32493590a3e27642cd92230eca1d4c40152238c9218640bd8435086e497491188030e664c34987d32b06d54c369b4917c93b3004c00789d90989488e21a84370e9e1da402f92e70b36209436e935b0716488a973cd371016114c1b54ca9a1020ff40fd84950c9a060c21b843519524c3428f92e6a61b42041fe864d030610d421b81fb19520e4c9ab84950986131c00980650d3e1a5c2cc930f25424b943aa81f5261a4d841db834721c14c3e1c988a10ece1d3442281f5089a0d1c9874ca9830610d421b9357092a4db4009800f00ee34dc92d84c3128224cc1b5851f0dd64da49ad8ca8a6db1a5c5718b17164a2cb47d08b0ca6d7226c4224ca9962e2c946548b28a6d3115c9b4525d816649729b2c32126ab1744771532b816a0402840c2d305ba0b84041934110d21d0c9aa9081265610a49b2536988aa1b9a9b2c49526ca4cf43b5839d25ca228c34a885f0d8e11e495b9367876e4d82972cda925c94d961fe84950c9a4d643b5933ca6c736a495592bf05ee4b02995c43126820b7417087431b5221a424a92ab26624d8499583b7039233629b0ce6510f5330e04180871986184c3545081a6aa21a417082d326ae07ec3b28767108a131c450889f10aa01949a681f5068e010c54b8a9315522a7452f908114494d7e17b8b28a6bb4cc4950535590d24d0416e82e10e864d529adc769262d4d6626184c7002e27629abc51d0ad6131a9aac495259d4d4e16982e1243a11442b58844a6a344e436f534fa30a0daa9a6c06300ca0ffa9a0c50f091a130a0fdc87103f54cc6732870510f62ad41e78a6c8a8b079415d41fb8a8a097400882d900ee07ec38981c6a5bf29ec5459305148147f658e8a57151a28e487a8af0977b1844278425d830605ec5de41fb90da0b6416e8495268207ec0e381c904ba1dac3b288691b521c2458c92cd162a294499b8e65102610a48c3c2f51569330e21483610edf22b442f425d85ba0b640e39341092a4cc20fdd3410a8a366404191fd0032005424a84c109e6018c032856b026219343b792df03920b4c170808325ba07244348da9002a1a543138dab0c3a07ec3b381e104ba217c45691870e122a7c58a8b1324ee2c620fdc1c910d21dc40fd88450686228407f8cc3268e4d2e54f8ab5160a4d265288ff31465330e5698a5b157e2c3c6618a3ca68f36a4384534185c24d042878e8ca68315146cc82e10106006400a84950982018c3b78131039219344348e8d09e21a549a0874d268a4ce6732933916314d163868b1526872c4c5828ca515914d0643481c9162e2c9467f8b2ca3fb21c48fe533f8506071a99ecda9266e4cee3828e6526732c9c3c78b2aa66f29445888b131b1e2a1a99acb1d19562c6a999cadf14fe2b6c5708add14921f7469151fd8a8a47f4389876f10da3662996d21d02ba02e42f48ae2a3fb15148fe850f0a3e006424a84c507fa47a4031876f00ca21b4996532b9b5210a4995532d80220b8400a932d08624ccc3b581fb0732308c22880db06914cce0088e8d26630724965532f914a) (ReplayFast.packedGroup 6 0x10ec97353318ee6143c973530f9b3219343ad843b25ce4ec28aacaa122aa290a973c4970c413c8e6618429273e0ff438981fb25ce1d643a387610ebe4f2c9879331269e3c8c98e534f872635ea998c4290d2a1a7c662925b26614c3e3a3876104521d6440183930ebe1934987864d277e4ddc31591531b02185403185cf0b354b9e6618429273e0ff4389934f279a4f4497393d5279e45f4791c6971e4606648e153d58e964ed29e9c80700f14b9e1fe871319864d3c0fd93d108521d6c3ae874504524e7c21493170d2e004c94c92e6a7a3496c1c583470d2e16642c5844d08a221148be53cd88521a7c9c6534f998610a49cf83fd0e264ef49a793c7279a117622e93cf8ec64ec222ec77322fa147c28e845ca79b1d6c3ae9317114a39342b585bd002612fa9e3c7450e964f1c985534f87fa1c4c9cf8cc303f64ef4214934f27864f229e5c565091e12fa9e4d3c716594dde30d93770c314f1e5538b25165249dc53a53c581f600ec31e848d0c314f0e1fe8713273e330c0fd93bd08521d6c3ae93bf262e16f445286e308b2068422a932f22a6164c9e0cd810c994efe69b843b0c414ef697f838b0aca0d2c9dcd25d0c994d3e9cf87130e8a1d2c923862106ca0d849a793b5954e066453a50af950242bc525537b96162c1c5848a8513b2293a9a0d21d0699330e4349341273e10d404381fb05a60b6416e82e108620ff43898cc3096a12ec25e807f26e617e45de8649016e0d8430987430d5201249bd82610c621dca9b9c0d501a60fec15d806699874d04342939f086a0b7421883fd0e26101424a93730eb21d1c3b0875f19864ee4974930b9552066453b52e9a76a4eec2e892b50c0e4ba498584d503322a529ddca990332299a9dccb81071e037c1a5834701720edc9d98ae515ea2b4c68b8b20a7674ecc9dacadf152e2ab49928ae0a76717a47aa887b25e24e0e3c88aee99870b74218869519862e049ad5373a73e10d416e82e1010e4dcc9c193850e864e4a9c1d373268207ec9cf843508620ff49d9851f0a1e12bc9c1861ca7671a549cf8435010e0b4c16e871327664ed29dbcad1161a2c7c6e48b28a76b01241309316a7671a542188361074a18f43a5843b0c394dce9a081fb273e10d416982dd05c2021c1fe871326e64e7c21a82e105ba021c9c287430d5210c43248713269e0d849d8851f0a3a1d6c25788a900fe421c9d6c0d1016d4dfe26a900aa6e710c434a90f1115621149a78431080a0e349d65341a73e10d40438d9903f60b4c16c82dd05c210c41fe8713080a1934434925d26fe17e425a84bb097a4dcc03f80b50256019c15d83fb17864d049c2874327632c945688af325aa2c7a7dfcfbf12994d06891934127594ebe551879115494eb655e8b0d14b22ca48258a3aa7574bec54c8a79152a2a848518a24a7532b7c56a8ac115ba396c57053a7a5f62a649d2cd0914494e8e5578aab156e396c55d539f810a36648f4537f88620ff438981fb086a021c17082dd1b32193492e937f002e02d4095836b273e4e143a193a30ebe3f2c5c0931d10b221542b586dca7471c4c9c9834d269a068c25f851f0a3a1d6c36f917ca7430c6c1dc83aca73f1c4c310861b0a1e216425f84f3269a1d2c1a683a4a6ff10d40438d990c9a497416982dd05c21c4c03f91390262123425784b3029a1d0c1a6937f27261d6498e85c921714e4e5718aa7164a2bcc58f8a75271f0c6c9aa537f8e8610c430c862106c2012413090a50eb24d9e315935ba6324cc692b819915462a545508aa524cf372454e525794e629bc5318a6b1b9229c2852cb2d15c62a9c51d8a75202a29621fec87107f939c610390a48eeb22ac422876c87fb21a41fe825d03f64cc492b8775086e44fc04382dd26ce39c434a938526e218c4451874310be0e749b4851d0ee139c612e8775086e021c35493711b564e4c21b80870d52189c6d5849526b6189c99c875519524dfc9a24ca98bf2474406a926f0c391dd612e849508521dd47388697195139c63ba825d092a499c738851f0be64b441c9938f27371d54964538fa6724d140e4834b26fd39c63ba825d24ce125496883930bf22e6c228938f259212b43b593991ce14e3e99c87530eaa4d140e4834726ff010c995ce7d14bd4b165898b05194a2c52933c429271e4e223bac42904ba4b14005936f26fe147c3ba90450c9a4cac933876ca6ff09749888d990b0e11729b7c62327014b16214825d092a4dbc6d4937f259e0e4c9cd851f258a4ada9cec70525ad4e6e98885f91b32123c82280810ed64e660589152a6ff4e0428f86270ed94dbe214825d26e21d4c822864d262249749b980590e6a1ccc2cd856b0b9d4c469bf864ca4af4cc412e8405092a495c4529311086e021c17082dd05a64d9c422937b0d2a14749b793710ece434496d9394a31346245375397962e2c945688af31ef62c7a9caca9114ee2bd49c8d17914794c4692b933104ba07ec24a842926221a5c009800f198a24cc73d8940a6230ff49989257001610a4452825d092a44d482292cf114a4c44371913908b2003c3fd932ea623209c2de8078a4eb0e2c4e25257a6620ff412e81fb24ae10dc04382e105ba0b4c9b390f1108a228498885f324e94c4612e8437010e1aa416e82e1262217e49c893938a1e12b45c280b100fd4e46043935b8876474430e53118ea2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bbc3448b08a7d71a7c69b4f5f9ebe2baa9f4cb251652357c59653e782fe34da9f2cb2514b22c7c59489d9151d4ebe545879115194da63ed8d0483ef21b40fb50f5808629e45218a5f15422a6487a8a24a14f17bc85353678086470a0fdcaa71a7229d20fbc1fb0c8207da3b6c66900cd0d869e293af10f10b6657285d115e907de0fb871303f6193c24a82d9002e0064247848d095e12d4434876d06c21d1c3b0936926ce4e1c67e93baa6cf4d9c30c536988ae4da421893e3871e35ea86dc87d256d0d86434871327c64f543b993b10c420d8486d53c59a723f4e5398d5f14e10d8640186190c4205fc9e2836106ca1b3c024859b04c20b4c7e953e38c9e115c3ba937f81b60d323b6c2d903f6005c43481f7096a12bc24687130ae21d743a287590eda4ec486d8620a6d3036c877476d8c8a19a4033864f26fe1b4c36786d127621db4310817f06c210d418584790eeb0edc43e8b2c8c8b1a0c98b845782b24da216cc1f70e2607ec2b8864f08ae198c25d85f50bde19b43ba86450e8e0b64218843721de13cc30c931c85b31c4c16c93e18ec2010c5518aa91abe2a9216cd3c305b1191633685f509761c4c2b886450ee64f842188643279110de0428436a7c3445c9e446458cc617d4389874b0c8a10c487793168c8b1d2c2fa8713276a47bc1a58645069a0d7c1b080b705564f7e0e389428eeb07ec22b85f503ee198c389875d0e8a1d6498b877521de10c23bac663262e15c49e186630cda12ec2f7877526ff18649d8477589e602142c48774a5272a640748a248c874874949445783ee1c4c0fd857118ce429c7e5850f0a3a1d243b1875b10d215c4321843126fe0564341861908ae11749ebd21d068d115e22a84570dc94dfe218861921de1172321c5710c860564341937f25fe03729bfc8a90dca05d48d94643900645f4334937f085210ac3215387952e066453246438c8643bc2cd91c303323f9a9bfc8a90dca05d40d1536982b60d320fbc86d03ed4d7e0bf817b016e01f2965c3c5077e2982931ca9f23632fe455a513f954e296458f8ef7151d07de0fd864103ed43c690e834e8eeb10d4455876d85c2498a0fbc1fb26d219b42f785f50cc615c4327876d03ee1d943b5877505b20e64225d21d06910b6621888ad184d07de3b682d903f615c483393690bde186433691ef0bea198c32784c10032112c87892cb051e1d540fb913f210107de5cd927508b611440fb50f1886a10c4456808510be201c1af83950e861dc2225c28f0ece1d3402f90f10616228442f8c23089607da878c435086205fc5c0877580862a8c54f8d7515511db60fd9369092a19b496842d983f615c483393690bde186433691ef0cc6193c24a808701060b8416e82d905a643c49af8017003212b43a1876d0eea46c4965d33910f24ada8d8c8a104e51dd621887750ee222b49c347758ece211442a91b08edb1db43ba92cb04e607249bf535f83f64da4331857120ce17bc30c91ef0cda101424a84c126be1d943b5875327ae10c49f08c2327bd4f8621882d305b21014228845705764f7c0f289c900fd4f7e9939394a7af36a416982d9085222b461383fb264e0aec58c81c90e114d7e16e82e127ae4d7c9e34437810e10da9eecaa915222afc59093db9342296a9ebc7431b514f1e58b8b2d19422ca29b4c86926d14e7e44b8b9aa6d70c2c9b55335a66a2c429b4c49503f615c4263864f26d21d943a993539b524d4a9b4c64f165a330c9afc74f259d4d4e9558cc3a67221e20fdc86d03f524d68a5834c88a72c5c596935f163d07ee43881fa87fb263c4a0801b1262276449a41fb90d2330c9cf83fd0e2607ec22984b5097612f49a987590e8e4f1c21b808700fe36642e484f31a6a4f5c9ec86a90c62228c9b4885ea7b336ac31380b10c394f5e3a393111fe24f36318931ca78f1d1c21493c300164c74313938927014d4e1fe8453097a12d4661939f0e2607ec9a993c7086e01fc69a93c8a78f1c4c25e93c327914d4e1fe8453097a12ec25a8cc3273e1c4c0fd875d0e8a4d4c21b808700fe13cc9e68d35262e1a549e34d35a43a34d29e6d39f086e021c6cc864d016a18849d8535387fa1d1422984bb19864e7c9a993cd27614f0e1c58009068d4dfe22882baa6a70ff43a2845309764f0c9d84f23959a295458d8aef26fe28da229ccc307fa1c4c79184530eb21d1c3b0875f26a64f5c9ad869508b94f5e24a8399068e0edc87780b927a21a549d4d3a9256e17a443d9383a5e217449c153d1a6f64d949dfcb2715222c846c78a5aa6cb21f43298adf1c522b829a9d39f086e021c21d8d990c9a497487792e708bb4d4c22e8a66a6a736b40cc897b95464bec7718aa088bb297c52e8a7114ca4d9453744539e46330c1fe845d08a64d4c9ea897b262e1d8c9dbcb25276e2cb29a9c75d0e8a4c5c4bdc6952725114e0fd83fd19863c8c22e939f086e021c16e82e10e264efc229897b0a3e147425c9353243a1aa49b4834692f70b4c16e8773009225ea9a9c7130a3e143c2578e350c3a02c48774453a73e3c8c21b808705c2330c1fe87130eb64d4c1a3845321e24f3e34a93b0a78f2c945688b1f14b22a3c57986f11ce14efe3a287490e8612345de84f10c2e3084998cb2d164a2b445948b0d261f1e44652445da73e10dc0438d990e26193492e90ef278e4c3c22e93310ec6) (ReplayFast.packedGroup 6 0x13ca325d3310c071a5431193111b32163c30c4149837222a438993cb097e180c0a4874b276e1a54326925d28964f220a4d3310ee612fc032806327961a54326925d1b02052431080150e6a1cc4923828d05c64ed41a5845f0699180e2b58063279647fc913874b276d06e645481b90c9622a499888a90ee612f4a0d8713154e2c945968b2903321f743c88a75102234d4301859d12861a5c0088d99270a2dcc74793508c0712f469a8b73243a4c4430192950b0e1b7c2358346837322a432588a9097e153c38984951312274c50b8aa7164a2cb45718b2927d22a3c57993b50642106432e85d11c523e4c1db8c8711923d642f480b903720dc41a7525381720d32301c6dd0c064c42913caa714b22cb45948abd191a2a3a454c7490ec64f92147c28b10da509c0fb828f1152489c3b982512791489e38981f7244e03ec01d93151b324f4c74789d50c2e185498892f4a44f507c749836ea3ff1a54a07864c91531c4c3a48763097251e49838b28851f21b4a139309051e192e3a593b0851f21b4a1381f70e260a2c9849253097a51f41474559954a0664539429b8f2238a46af87dd102620440a385590535173e551819914e10a3ea1381f70e2621b4145930924a612f43b988a90b9e0a3c325931528a6489a325cd990d524f4c326822523fe02d605a803a851f378ca0f831527a60a3c040836f26e61cd439980b70c9619242cd48a9a84e07dc389886d05164c2492984bd0ee64ef44548697262a0204a2980b50c9a50d42c7874306c60d2c9da48a99152494c3b993d30b920894a3b85f3285e0d9c1a68371076e2a9c52c8b291bb62af29ded42703ee1c4c436828b2612494c25e8773092a378ca0f831527a60a3c34b808106de4dcc39a8733016e192c2cd859d15a229647a18a3aa4a71dcca449487276a0e2c5e893bd06961aa42ca925328a5521e25f856b00c64f2c3b994871b02193434b93d3044a0d9c1c593b4a90f507ca4393d30d2e0da431c846b0dbd522625f88a9269a45f425f856b00c64f2c3b994871b02193434b938527a608943a182db038e514c1a6942ea90f507c9e986971c994c26145886d284e1c4c28f851d09761d8c25c9479261152060218a9ca61322a48be86e7276a4c240a990868517509c145874510da1d6c0428d9925de5202a42caa9153a194c54b54838c721b7a88ecaa108122ada145c86d010a3664977942703ee0a2c25d911d0e965206279947b979e4ec2977c18125dd447643681f7284e0a2ca3d84bb0e264474998547f950a1a24540511d810a12ec25e85c9223a2dcc9da547da7864ed2a3dc86d283551762078a92a8372a9c5928b2d16524c9455e428b810a3664145874b0ec612fc2b5941b22fa02142798699223a19340bc945ca5df05e4326428b810a3664041871325de12fc032856b0516506c8be87730d324474326812f02f201f40e3873528bb188431c541b915245f40b8c69902e21932977d2ef0a3e14743a4945d223a45f2977c0830e26506c3b192ef00fa03dc12b541b81061c4ca0d947b097e4bbc031807d025e03dc05b8bd101b951ee38984b928f34bfc9da541b810a3664041871328364bbc03e812f0c9a1a648be541b9152506c8be417182e21b8aa3bc5f923661b9a95dc38d068d447634c911c8a032c6c5668f0b25761402a3acaed28e7342451a547195de342451b429d90320a7440842c99456292476e8aac84f70ec41d682c904f551be54c94591a7151b61e78a929f4b22fc7d2546794fa2a1454085ab28cd234e0a688d2a8d72a645408aaf080e42baa34ca7d18fa2a22a33ca7d20762a220a4c13100c6052425f94658a3e147436f546395ba2b5463e8ac0a49f493c54b546196122d24583498782ae261aa2fcebf140551765538a59163e2af4a2dc9a1151d5166574865315a9493e1e28a6483b3493c0ec5451a8a229faa2bc70d1026461e8c38a509d1b0c8454749d580f23a344ea545581de28629d3d3a714f1514e058803aa8a3101c556544f90da4dc2a26c653160d512e1cb834a805b003c66281bb002200b2a24c213038d511e57a8ae514ee323c51e544583be071aa21caa51a7229caa20c12f00f950fe3d088f2a87b07ac1a3543b8d2a1862a07c8a9281e1b8a888ca8705ee2a32635c25718d602c4888543985ee2aea128c257071a0d9c1288215007a02c488b52a7960a4a9c585543783ca071aa1ac5931b314d464ea8e8d26a21a6434b8010a84f21b4a1354339526103c53c541b8d32506a886c19f2219151606b80d5243a019c2a2807ca86318740588e34a85f0e941b3542da4ba0d3275bcdad1d6d50ae1038a8ea8530da41b3803b043e34daa13c86926e1509620c8a7ea84734dc1b4542195a62c845d98af4a83f08941b7541d95521064548541b8a3e147436e5419a626035401d5417953e2a8c99586eb0e11505632686df02e24c42a09c6231841504654f84091569503e0b881a2a81b36a43828e972806201443b8de51545502e5548409157d502655184091571501e0ea8a76a80b198c62e5403a4c621f46ba8dc2a8032afc9ffcefb14ed4ff66b78a6a83ef21c40fb53fba7f64fde9fb87df0fba2c6a9fdc819163a4fe65678af117822c8a9fbcb1d0fd22c8a9fac39906914fce34b859aa7d73fc49f5861ca7e31d643b284c0a78f2c5c59286eb278d4fbe3c88c9aa7db)) (q (ReplayFast.packedGroup 6 0x43449a8807f0fb23a3c0e4870d28ae2c52287c149098618c42c89405092a143c3b2876727e2227c82280630ad61b9c9e6886d10be36a4843839908d24cbc3ec92db2841143e0a484c30c6240042c89405092a143c82284c10ee215aca0a86970d3200b477e90f111460e7442f4efd8c620354868807f269a481a287c149098616443b5850f1dfa002c4e04efd8b224d74287c4c3029218c48688149098618c480080d501ae1644a02876b0a3a143c0fb8495210e21544369339100636a477e93f3282a1a64a148705266d130e2c8814909861d943b58753214e4ca485381490b22130c3a9876b0eca147ca0988cf13833adc9f093211381504e85381490b22130c3a9876526bb1254878c86d1b524d72853c1490b22130c3a9876b0eca147c26281f7214e125403290f1266621b499c8da925c64efa999c399255724148bd8d7aa1e322b4613886d277e4ccc9558cc2a14f05242c884c30ea61dac3b2851f03ee125426290a710da4cf2853c065071e24148689063a2f64d341a3459190d21642796c501163a294c55b90b7151114069bd850113fa324c79692af15e13cb6a3393bd040e1354525459182921d7c3b087470eb21c4c79684bd0b22429c2fa906321e14f8675b8b2114b629dc548941d040e0dd41aa5321833229bc51f8a2114ba4ba6103837d08320d52878c6630eb2193c43693e0a0c7418c1cc90f0a0c7198c32788ad184e217c1b8886d0c0619047f8861b27ba132406f93f720c6356e5218aa11ab629e2831cee9253d180e45492b68b233cb40a4875f0e8e07dc2c8860310da418c2fc941f26424ba49d4cff5275219329e6c69528294c8683185f901721d7c3b087470eb24c744518ff5284e1a1499093f7277e4eeca0983c52799509e32686dd0b0e3662a0fc75f0e8e002c1c9931d06d2397c97480fd1fea193434f9428a8273adc9dd93cd03320cdc521837514f14f36531905d14dd180e2c88f2d02921d843a3875910da418c30193bf27ae06645378a3f14c2268452e5297810a4972831c75f0e8e189c9e6460382921d643a387611e5a164443681f7252e180c456885f06e2504c5548b2b14b62afc8318a76a827010c9ebca4315422a94549930515454ba64c986471fe1180ea0980fd0c054a5e3ac874710061d7c98e84f50bf212f43af87591fea3bf4a07864d27e61a648d986e710aa0da405894289dfb366432380850b0e4a5a2c8cf2d097a052438985911d0b0e649eb45919e5a05243af87470eb21c4c0fb8efd0b2221b4974875f0e8e17e406b8e8528374f7c9d4c6a10d3e4744279861c9d0b1d643af84bd281e1d1c3b093a91d09503e2e480850b164c429d4c4bd0bf2035c03380d50e8e1d643af87610e26421c42a92b726420d1c15593f707fa071c0fe92b3269e324c3c88a531a0a2ada9a7cab915162c6c7e5c9a114a916460fb81490e261d643a3875f1e5a3bf43b0899310da366404285910b0e3fc47e592e98be621641a54fcb8bf2035c0d186df1d0b22b495b885f06e251ac9bd9155253e47fc740832116a23a1277ecbfb071e0d2c2f980d510da309c4568efd25de180c0804efd90da191c4c98d990c323bf2796c1490ebe1d843a387590e2607dc7e58c672796018c032856b10da3cb420b92e927524d6c9a787470ec21d6422e53a98ec21d641c9836706d2487c6c0846f08e219344518e94a5d31d7c3b087470eb24ba422e935b269f18ac34a93dea5d31d643af87610e8e4d3c42c836706d207f46c0864d0d0a184c974534f8eb21d7c3b08747269e4f7c34a935aa69f1d643a3875f0ec24c749a7836706d207f46c0864d0d0a4ba698592e90b9e324c88e534f90aa421a796c56b0ebe319c3b087470eb21c4c37e84951e5a0e641a3834b076e4d3c9d490d327a14ea605c93a8a7bf4f0430d4f2d80c64d341a3837110aa0e3c42c9087277e4dec8aa929f23fe3a1479d8f2d1b1e29124e0c9c114bd4ef656689d9148d4ede55b840715114aae6d49315276e194c95553b7961e2c145278ab316ba0bd46fa53738c862b72998d45915e94c5659586531615190ea268b20829321a40a490a70ae2509c38986430e8a1d243a58c670bea47bc3318aa7262a4d04021531595a22ca458685ab165a193c98a81fb069a0d2c1559331244d4c56586896715e5190e0a485710c9e509c38986430eb61d7463385f50cc64c5455353318c82186c07d836327bd4c565968043268244fe5fc8abc8c8705242b8864f284e44fc63385f50ee62cb4553864f17f22af4321930990da4f2289fcb2d154e1c4c3b193b517f22af490e92ff151e106489f8371068d4c1e43e92cb14be31e454952f596422bd45958b0f1ae22b4a94ad2cb28da297a454c87d10f2370c3c88aa517f22aea0a4c86902910a2e0748ee88293509c0a4828b0e8a1d74436828f964a296458f8d8f151d0a2ea1381490e8a1d743ad828b10da1c4c0fb828f1152180c98b942710da0a2c14781f70e2605243ad87450eba22a430184bd25fe2a9c52c8b2d161a2af47f98a3aa3ff2a8c5938b09157229547f98a36915312fc45486950d3e13cc98b80631af60e2c31e934d0c3a03ec9bf48a9897e018c9e592f50c9a3604310836f09e6021c114464b952a1024555428fa84e05243ad8745037321b49d84149851621b4a1381f7051e22a40dc864b029134d630d8b738b2a) (ReplayFast.packedGroup 6 0x4d846e1919f12f2281c14d8b14a2c718c48b186e6a64f1a1424a9409282e4faca27942d0a024b963aa92e48a031254a1692a100321404a328753045224149935465892a4a8499c941b071e39caa27c69f0d42004aa16c0190ec21d1c11484af0a02241498e53eba812123400c8017092a12d425693eb2736505c3b890811cde2fec9d4541ba672010c2e78559152a329454e53eb8d42189c9f554178b32201aa06c3492751502634b869900254f3e5728a5b163231cc51e53a3a7462ae2971ca850ca629fa773d41b161114062468019210212549df8501267236a49714501a6f612542578501163a3b9c56e86431a3d4e766d4939ca68f4ce496d8b19268e2c5296dd2db1cf229c29a3cb1314da513455a52db9cf222ec52a50a5959a29545388adf02da28da11ec8690479209690e8399225a07d41a3423da89621b443890a503721d943b387590032005c0fb8495279e08f4263806300ca4d340fa937f0086505a11ec1f72896005c00c81b910da429443893cf0e9a1d9c3b28759092a08f43138e6f1dfa2fec96d423d837207dca2580170032123c43690a510e24f3c3a687670eb212542fc80b91dfa5024613890517f6209441d822925de021c9a3823d2815502698c823da81208f296dd2db26594f3e3a687670eca1d6445093cf098e4f5442c806503ea307c03184171d2a11ca9eacb9b18464efc0218aa3152a2a8454f91e7152d4f3e9e7862710b217cc73789c506d243d29e7c85f17364f1e1cc939390da010c8aa50a590d2512c43681f7037221c4852532d964e2b4c59092d515e942963a68695113e1a643b387650eb2006400b8495265a1b1c8b184c700c6068c8688b9b2149458e00b85f902a2458c0d1532d8e9a1a5444f87670eca1d6424a932d26ae131c373806510b207d47378c1f06d242969df8eb721494cb644f86ad092a177431885f90dce20f499687650e9a1d6496b8da90ece2efc382870905424e4c61393bf281a2014a0187ab0276283c4705393a5ae4b6ca03532d930e458a969d49115bd42966d492d315b63d4457541b9a89606e4852886910da1254968932d10d221b425a917ca6e34874913834d024e036a996c017091e44e4a32886d265a125443493c6a65b123c43688710c9a005c89c848d0e2612d4259932d26e2021497785c9179e520a9b8c713244e4f52996c8690c9a4cb4977947aa65b489c9e452cf8f2e4632913cd4d2859429643490a5289d47ee8fd86dea14b07dca2580170032123c24681b910da21c438984b50e8a1d74434864d244e18849778d4d24ba0d3485252278c9a489c04192ef04525262913cd4d24ba0d349c941b990d221c4a2581f710da4f3c0dc93708c9321b496741b990da12d48be84b3096a12bc3898649091e005c24a86970d2a1a6400981b90e964cb49138225285737ec1b7532da76a4d0406d8151265a2b8c2e88af2a8135044a058e7b28114f3ea25887110da513c38984af096a12cc3a2875d279e50ac5538b2d15c62af45978b0ca8572a9c5928b1f14b2010c64992ff285552661b7828ea92f29940ea8a48a92b0b4415d5493951e103c55e549195aa2b047bd8adca91f075452c548d96362b3457793f71765522e5458aef1f0e28daa44ca8b081e2ae28c0d1811191521e3ee8812a8fb16542cc8742a8f309fc0e35477959a46fc5845407a80e296aa33c7dd165547868f08a8c9c9b22947265457956e103c5445315a62a2b82a26c3cf1c51512e4388250a85f2ad43cb8ab8a83f216460f541b8ca62b7aa09c011043e143a9a2caed14962bbc7728a80a67f1a64326450fa67e0042128c8690b22052428782510e9a1d549a293d8a6a34ce49a853d990da4ea602185cf0ab22a7c5218cf714bd4d163a9874d0eaa12549a244c390da130a9a2c86d2672130c1cc8e73233b2b4c5958b27194a2c3a739d361233a4d126fdd2ef0201130e99c84c30a8b2cac52d8abf1a022c9a261d339269639e48ff42518a1e0524261859103ee125412887650ece4fc482280630ae2151420b8e7310a621649c28dfb08e54e164368efd00860d9c5508aa303fa324a739c5f91ce64f7c34f84f327b20362739c86d1ce64b7696d93be9ce703647fa8015016219341b7822918d7021c73945458eca4fc43b384950a8a22841cc885f0be6189c1a581c910da4b722a2c065092a4d342a285f310b20d222a2c86d0a8a309c77e454590da21541a3917b120a3bf2128c50f0292130c2c881f7092a151482284c10ae209448788c6b0c4e21b49644c6b8ee217e44368c6b27524b22128d0450982018c2b88771092a0e6c9c282510be6214ca25825b08ee37ee74a8dfb0c9909463b885f910da0944a0d92c8a70b4d3445683490be6217a2a2c50f0b2205243b59329270a130c25b81490ed616441cc921d139215142fa91ef069e0794a02c07f010201f40164545a70a130c25b921d02920e6428f850f03ee17e406b8067068e0aa4157846f0a8a06929c2c1490ed6143c2c8938526514f865908b191656296c54893d38fbe348a9e6c2f7153d4e1628781490ed6147c4568c270b2212544368efda77e47fc40293368a1f05242618591092a5014318850f0ea61d343aa9045098215aca0a93cd0d2e4e1477e935d8e9a21b499c875526a3173ca0b8e79214f06645364efd8c62400443694150d2e1a649e9933901aa))) (q (q (ReplayFast.packedGroup 6 0xedc1e3879d11920dac1a48b4b190e22dc06f80b9166e3cd4194811f015d498643492dd10da21c4553875d0eb60a3c87f8a59031a0e2c91088a526ba4ec4322838b0d2a03943719153034203ec03389430a7a44e20c6cad1163e21b459286f110e22a9c4348b2d142e274c4c48abd077e10243f581f709a628ec020838524c2110c0c4818d166e2d2c3ce887aa1ff29645968a7500860f1418d90fea6bb22941c585c3107a16f490e925b08e14d5e92d8368a44301949105353a4264d3495d535195421fa4551533d81aa17f299ac65d0cb6321a999c1ef1ee61c72388c7110f7a451a993c6f30e49145e31085170c3532a606b8ca8a1ff28ec1c18f31066e2b8c05c90fea5e70f1418d83aaa5cb06345a652dd8e1e0522968d0db15a543f626a8c7d0e5617448b150db9582194c563508195a6135457a4da7885e10b40084ca9a3de17f23bacb1f15a22ca45968b251cb63724579869516191db610980588c932c9c69e8b2a8c8b19943b645918c7617da261c0651b4d11761ba90fc853709cc03341f7963e27f459241b9892a06e42b8814903ee1d1c3a9874d0eaa43c426085f50cda198c00c886d10e20a6ca0d834f8732271214dc871098507de43481490372125443692d10c9e1d149f4414990d205240dc857103ee0a6c840849510da193c9a9429b892a07dc324423d957a0f3c53a41f790d219143b081b90ae2052484088710b2212bc2468019002e1c4c11e81f7069e21b43ba8683053632a422e921d26fd11763b0845c9953228c1c98b9b06ce1b4c02d82288eeb19a422b8ca88537193c033868305364dfc1db90da85370fec22e829b06de0d9c42a8859020202140b991dc85370a6c114434f9fde1864341885902b2056c1a7886d1951191643481b90c9e21b49f4886d029221c42c884af0e2608f40dc81f70eba4ec42b88017091a186496e864f0c8a1dd497246458ae21912972c6690da61b44357c6af00cd4b76596864f260e344c22b937ea5a7292c5768aef1502081c981513fa27e2a9a964cad90b562b02913c6d708e9458e524820714fd43d65388c7915713bf6981872d09aa2b32128c5bd27e505260a481b90cda08f42b884951dfa458c8338ff110da21c412884ad25913bf60a481b90cc619b42fa85ef047a15c432784950eb21d9c9f8906700323fc4436887121ea489c4e2838f1df943d64508b9b1b4243d2933ca5328ae42ca913d307263105260dc85ef047a15c40a4916320ce18628fdc797156905268b1886d10e205242569396a2c712d4a2550f18e8e1d4c26350818eb21d942634f2d94ae2c74546820725653a1652b8b2b162a2a945398a3903aa39ce1c18b7897fb2a5454b8d1715412f3e23a885508dd209654a8a47159629f44d08aaa8a8b2c3c28eca9d17f22aca280c2db05ae1d0a14dc2d7292908f632081b983ee1254a2580170032123c24681b910da21a411e864d10e20a6c2a2851d104a2f3c3b5875325e6200c9948bfd11a6020c2804bcf892a4d64042808325de201c9728bce97fb4d8c9524bcf8ee2506c5fd9080904b12342478017092a1c4c25787470ec212cc6548803244e4dc4041812725de4dfc5e78bfb076e4adc2808f2d257e4b04551926715291476438864d227242e47f7851d0ad617249ab8085010e1c4c3a38761244e08a4a15845c8a8b0a6c247801910e2005c89c848d092a12d42568ff1096215149cd882491a704c492e8d4d00c225aa412c771104a021404192ef100e42045fd93d8904b193492e8d4d26222164a0645458c62503c36f429b891e0064438864d002e44e424684950eb21d943b3874d05364d6426393570106049c977806504522f3c0fa836f02e215149a6937f25b915163ac87650ece1d34450854507320d2c05c93bf266e4b4c4028bfd15dd151620b847310b24f5228fd3cf14ed05c644f817085371d343b38759091e0064438864d002e44e424a84b10536147c2a2808325de08a41b78efc8a8b1d343b387590c9a04c492e8d4d262201844b588592709147e3b38759114220947fa85f910b2234c23984770562019a14dc63123f508f6438823d289621b40dc8019002e07dc24a829b0a8a3a14739851f0ed61d4c99e9329184e22b41c9933300c2036c4e24e73892a131c972806500c607d4739934d26fe4ea2739d09f26724d441cc8e72a13f4ce48ce4e858e2612bc3a38761096632a474293e3277e4dec8aa93d11b860efc55d8ab71b922aaa654c7470ec24d6a2a2c29b0032005c24a86950a8a32a428f876b0ea636a484f933d266a4fdc9a38c891209427e868935099534ce424a84c719521d549ce4ca980ca1dc40fa806319524d349bf935c99534d44a0f90d08a8b0a6c9938017092a1c4c25784b3010e17243b086950d0a1d1c95b8545274632a484f838f17f60d2c1a380df01720edc9d9509fa83e455474083bf213e215460f509f8dce061c734844299534adc98f819927ad151634a86851d0a1d1c3b093bb263e4e1c0cc85d1152a31f4550429ba64e020c043848d0032005c24a84b5095a0a6c35486270c3a151484f8ca91159427e42f839501fd32a6041909f01fd151631380830ee21514112920f120a0e4c9a3454599524d4214dd327010e12b425885c9096a177404184950d5a1a548b18855114615143aa932d053643c22a2c6ad267217749a385450537) (ReplayFast.packedGroup 6 0x9444a08a5316222c6c56e8aed15962c843cb90d3094622ec537494184a2001c3568759128253941c98b9b06ce18ac63081fd29f24692a72c251000e1d6489687670eca317c8698fef099253945938a5b1b1e2a42a72d4e528964b64a7e54e59b524b3439252d989464b62a25cadf15b6292453287971a61317ea7c92d2928309440038759225a1ab44a08b9b0c56317c6308af515de509c56a4941800e44b43b387590eca10dc4a0862b1fde3084279817f285b005c07f4251800e1d64896876504a2539aa13c4a3100944b633186310bf243442fb8ff5284d094630080070ece1d643b2912d1282539400387590ece1d94128942d148e25944f98acd15822a545648a290f2e512aa16c75929ed09462de8601000e1d943ec942d0cca14ec85c913904a2005c27a512da9ce44b4a7d54e5964e2b4c9b68bc0a25b0e4ca728acd15822a542e88ee306360da41b38a63230a45ec1f5912ca9cb0e4c6d48bb309aa53cc2e88ec79d8e182aa12d425152d25066d4894115862bd45778ad529ca2baa4a0cda9128253eca734941885210ac6628011001e004c4ca893f126653944a054fb9b5253ec5d994fd948e2b346c78a7ca9f753d43f484d514aa32bc54554f98fd22bbaa7bcda9176550b60038437001616f43ac87670eca53cc2e892cd29ea128c681864f0dc606842278067285a4b62a7ac7e9159953ce3f48adea9e32aa452d8abf13422a42a73cda91636539c59054ef97662092a76caad29d729fc4d08a48a9d30abc15a847480130024a1e54e796222b7456594e58f2e31d2a71cb5b18055386074837d06b14e161939384a9bf101c7ba54dd9ea22bcaa6dc1f10e3953666828a609ed32ab47b48a60a9af2a7454b8a5f1526338c51254d58b26152aa69cb1d15762a344d08a569f972ae47e58a8a9e1b3c3457754d19612064c51b48ff841a433a15fc2b5029a019a0b0c44108860afc0b088fe9e13157478454cf8b2e164c2498080a99b51bc53354cb9abe2c6aa64d31525a24cc49b98e5b29614cce1cb93329cff1bc473f54c7a4c6531643c887d1b361e841df8abaa163003c00890b11265112e1cb844aa9872c7458893731aad53069788cb9151952fe8c68abaa8b7516c58f54bd952e458c7538a7ea977194c43e54b994164fa44f954b78022004c49954afa95e2b22a5ac4d7116d52ce2fe89c5069607948f754b19dce2c9aa53cabf161e2a4457a94a7147952a6a548aeea95f2c4456d8d1715d552b6a01948525463b9c3cb918d155a3e8455954ab94a22ad44d08a86a9532ae45848a371516529e0c98944a94b068437154a3a59621ea654c06119514ec656992d12761528635b851ca93f2bd4998949d955e2fe454c4b8397063d520cbc163032d245e2e88eba9187230c48b4e19856a0ac4130432f90f60cbc70c549b90da3992a4cd43d00cd525630c84df0722397c68a9404a92321c4554548390da4d82a3dc15102a60d22a32ca25144e2fe451e545795c20bdc572544f95e20bdc57a4f4b83063d2aa25c5d10dd2214473c85832332324c194849d14211b2e18287f90d9550b61c5806506924bfc06d80b103ca454aa15c5d114fd507e3e483f11121252e009894a884b0f8421284749e673ccc428541b93ee50362518f0ea7e72a7418d8a6aa7e32b0c3448ac687532bbc4b689fb07514fae4b289f3159a0ea63f483a913f94fa6049808d13f6135428350358cba40d29f2c30d072e229490e84709b27170c6c953d987ca50f29eaca71078a2a8a828c7ad20a12e7e4528b9ea7a32a849e7cbf9156d4ece452819f173d4ec654a8bf91555001e434800683ef0e148214007800e2c5c596886d03ed4ea63278d7483ef2c7c59287e9142e26241d481f6a7471fc426c8724a7370e2c1b35397885e10b49c65385865228629b8c08f0122111a9b1c043153d3f5e0078fd6a6bb15f43924d938f6e06e46c9526181be0452909c38b09c6137c92d8e5f2851462e346868f166e2d2c32c83d310f943fe10287f323493c262b087049b271edc29f86650aed34be01b80350e550bbe177918a92870f5c6c9490f8cae1eac43c4149892a34bc0a447758552243a252c4a50f561c121e3c86916410ea66ba8cff100a22bc5b0855d053e051c2c08f0921d90a3e2e286290db906363319134823f075467f400790d221c443692dd163e2cb45928aa70fd2047c5948791000e1d8c52c93e5033229d49248abd071648840c691ef147617f405c9487192608dc11c81fd022e037c1b5418d965a2c9458f87e91652492455e879115c63304147818d16190a3e5928b290f222c7c3f486f115e6174412bc3a91c5106361c586290d2a308430c80e501f6137c01f400790d22cb44368b25023e2ca43c8887125ba1dcc9e4877503de1c74003838d2576445c9a9921324420fb489d85690c9a360492e842b04ad001e5688b1f164a1fa437889d313124ec454788110b42169c0fb93031c0e1dfc3be84c9099e07f413685330a6e18840e38493124600ec04e8006823f21c4553886910da4b743ae875b14b20a3c87f818d0716488408f8e9b23de4cf40338e8703d2454c4a18d810a7a3b5432686171bf5047e96e886d10d221c4553875d0eb60a3c87f8a59031a0e2c5688b1f164a1fa43788b2d142e274c4c48ae324c22c3432990490fd607dc981887d1982415426784d303fa)) (q (ReplayFast.packedGroup 6 0x436c6af4b5d84a2001c28b875f0ec221b41c7900d27ee4fe4072915301f600ec9f181f125ba548c3c8887b10f20edc327834901b6052c3268993291a37245ae552395462954a588b09146e2fe4785804115725234a7ec4c90a0d52361c786190926214c2a0853d24b6019c90e947b08e54fe65528b23130a273c5098ae114ae4c54a828b0aa01b21b400385170ebe094495b886d000e145c3b0875f25ba094480694fd27ee4fe496984d51cb62b7c54585d1193a28da9fccaa516461bc4a6052b5a56a523437887912a4637245df500da7ee4fe48068ac1152a2b0c56685d12a571bc4a94c79104ad40369fc93f7071e54a4a958a9912da26dc56a8a4b15de1bc412b85d50ba627f48248e7f201a22dc26989210a6d54ae26a952701be396c56f85d10c15549e1c79526aa531e343c8871d15be2bbc0f4938309aa544ea899152a7f34fdc9fc552781ca454aa64d2b529925232a92cb8103fa2d22a64d4c91abd5236a468aef109651da95acaf125e24afc95a5523a1b621e2a8dcad915aa4bd6344905c8a2f094400392f50a2e2cac58c87df2a361dac4368c3f09923fbc84f551b8a2e2c641288b2b25ea1f7c00387710c5a1864630c4c9187d145e97a80070c0209449e6951b162a145c3b58ac910da4ce4589918d1b922ad45828c6121a1145e12880070ee221b4316851726724cdc30c918d01fa484c55a5521a8a62712a8dc251000e546c3b5886d26720bdca2b8d79159d546e128886d2a36547e17b951d9646295c6c78a8caa37094443694fb000d545e15782b106994bd697a951715ea2c641288b2b000e1f7c6b58ad30ed618d452d886d26722c9c8688d01157d545e97a8251000e21b499c93cd2a2e463455a88a32a361dac96b551b8ee24cdc31a8c26aa2f09449e6886d1b52545ca8155198c6a4342a8bc00704a253ea1a9cd650c160d4c39642c78fbe2a7c50389c312f22ad4a0883bf231a2fe46ef87a90f4e1974643872d058e0eaaa8acaf125e24abc51c8c9d1519544e06f860aaa2329246828aacaa070bdca6052f584a2001ca818b1915ca4bd43b5951114b54bd656984a325e954463748b0f16561f7c02b8c371a42543e06f81fd17022a425aeca4f15662d74682550b95e22b8421f8b0aa96f003ca5b48c583922312a81c25110da540a9e6d3cd1549540ea149500a9f70e3ca7d5501962a2c4c9518d5ea9f70bdc8cf8b22a853513ca2b82f7130a284c1528b0a84a321b4128518186fa42ca789c4d500820e0c69882451e2606ac283855b230126e65258aaf1372299aa13ca4914ca3ab455654219316289c4d08a22a59f0e0c68e50fd83aa2dda739ca4914ca525c7398a2aa04754041a34fed838200f2681caab21b62fe2250c765101a12844b289f3158e2b041528ac289431d9c37484a1177f293c5748e71150912866818bbf199e09c425093311ce24b8a250d05520a21282138c2711495128637484a10d1e1adc87e81631502081c87444a18dd234bc87f84a109aa134c4fd8b4c9a0721441908a7f25c6340a7e5d25b285112866978caf0e4a279c3f88b4c84a3001c3ac8251114212845508b1116362c849678ab68943001c12888530eb236a43b284a1164e2b4c9b689fd1766408a250c251105e06e4003889f1142214c3ac94fb0bee193ca014251800e1d643b3825109422a845888b1b1642010c3cb918d1e474b6455b44a1a84e001c3ac8da90eca1284593936d28423fc426489fc8943001c3b287590ece0944a1395031b523f2c9f5950b15462c243588aef0d12135452a8a0f1396260451b8f2309423fb482a8c870c1a43fc07388d0aa17001c3b282510eb21d9ca1395031b523f2c9f587970fd2542ca87918d17662abaa87c7e9000e1d943ac876704a2509ca818da91f9653dca85550da78619ac3268dfb026205ec5fd550b97662a627e5c6271fe213244fe8aa30086309c6d08fcaaa072a7c99b8043184e189c96b542784a2001c3ac942716222c1c58d8add1f422c82a13c0070eb209446d487670eca509ca7294fb15a62c649df9319071e540aa7dc0070eb252b2a13c251000e1d646d487670eca509ca7d8aa8aa13345c57a54fb94b653ec5489507a9fe28f2a7dcb1915a62b941c995030085509e003875904a21d9ca7d942712f2270c5038b13153e294458292a3259a4cdc02183932a0b330443e83b7069202e43ce8cc10f3e415464385e720923cd2a13c0070eb21d9c128876529f6509c5668fa1158d509e00387590ece0944a7d8da9284e2a8c52a8043073228dca7f8a8b2a0735eca80c1c916ed53fe20c837d1ded53ee54b8adf15b653de02192d98732467a6c3c9411b0e2b3456490db1ae9361e6c38aeb254a345a6c3c4a31b0e2bbc584912d8d12345a6c3c7972739250656a8ac129e653da128c00704a2198c31886dd0bee20c40dc4251800e1d643b294e7000e1d6412887670eca2504a7d862b1fde309c264885f06e253948968aa91632296c55f8d8714ed44b6a7f92d9225953fe4fe8b12a9f753ec57a8ad3163213549b68c3ea9f753ec5668aab152a4b3c56454fba5ae539425194271e4553ae557918d153153965728aad152e2b7c9678ada9283001c3ac87670eca25047f784c91e9144b65668aab259e2a527a4d3371e923f2e7e58aa298bf2ab4a758a96928353ec62f4251800e1d9c3ac8765225a) (ReplayFast.packedGroup 6 0x551c45084f90c5a46c43278bf92a992d564278b550691553655591e7021d397e1a4815901b6005c92f80fb1cbe13cc5c082dd010a10d28d8d5471142438643694e489f32034aa388a109f2193caa88009236221841c7839500864384aaf8a98a36355448d8954c89f3193caa8800910ae553431b864f2aa2556427c8683260e556a341ca7717f2298227cc4c323ae0d241a3815901b61a0c00a8017016215c42b681f517022fec12782dd0a5610d404284f8aacf21b4a56555daaba5006021839528015546aa88a969df73becaaed30715513bee9838abf28163beaaadcaf5190a28f2aa3c64f0012551c9e7864f101a2174aad8db32aba559654b8aa9153e2a548f3956190da2a8aaaec5452aba55841cd94019d024c1ca005563957e3dd453b5561aac2541e548950714b555865fc8a7b148a53fc51354bda8a252f2aaec38f072a3c8aaadd3cf2ac2556caae5561871e0e54aa1555f990a2892aaec95d13d62a6454b8aa9153e0a9454e555b8a8a55669e791b1aaa246c4548955795ea555696195539f0e28f28d8d1b117f22abc4b089ef05495546572954f97f22ab2aa6c95d13d6553454c4ee5960a293c5848ee515094f3e55093cf16415536554954b854a2a7aaa4cae5149228ac7f98aaca25b29f48968a80aa8f193caa28399073a550c6d98f22aa8b002442e4d1d878a3472aa1d53900864bec52f954199062892a9fcaf51d6e2c64a9ec6e91ea154e60218a96977f2c1456386e9177d547654f8a4314be33dc551400990d20022a88c0fb22a553ee1dc8b6ca82b478497b5363956a2a7c5368b051f0628ca8c0c04315413c8e9b1804321c22a5c5218a95144a128c639884f0bc93c063c78d0080133c8c003800923024b749e18b071e0209445908b1d10da2c6c9fb8dc69e4709440048b21163a2a8458887a11e4623cc537540fa81e5052791c00916422c440038f23073621b48cf8b1a9e4700245908b1104a22c743d0800714a621b458d93f71a0a3c8a8c0c00916422a84128918114de21b458d927716394606128800916422a8458e800710da2c6c9fb87912a2254743b08a531a0a2adc8698a3529f62a241908419230153ee3b090d3073203948a994fb01620d241db8e28aa3b001c0048b2110da2c6c588951d2a5b0e6c8cf551d800e00241288b1d164221b458d93f72a221e443b88a531a0a546455b551196421e4456e8cc1160d4b861ba8383144537fe6ff95108013002497080072a3a1d84128952d1fde21b426485591a7a173aa96c009000e54743b0875f04a254b29ebd3d70ab24fdc2e781990f225366a6c8a3eaa5b21b49ad52e1800e54743af92dd00124b849e1886d26394b86003951d0ec2002412892e126154eee75b932114bd4b861288009000e54743af876110da54b4970938727761744a9c81992a773b8c551552daa5a29caa9cc31b152a54de3ef84d51bbd54b65528ae114ae405451c551d800e54b4a8e8b6f0c4e0024128886d0f9e06e42fd80b124e554d643687ceaa6306e42fb552d800e0944a8e95311fde21b42648da92a5a48e4392552da7ee30faa8ec0072a5a1dac128886d2a3954cea868c3ea61b4fdca998b13162a4c345645533a89e0bdc9578c3eaa630944003952d0ed654be4369515aa2a4c5484f82f72545510e98a94428d271ba448b4353a79a0bdc56d8ac9150e2bac91c85d1083213545438a07138625e48718352858f135463e90e30d260b1aa96c2510012548e2ac930b279a547e17b90a6aa2b4ce443c909eaa1b1f7c59554ef85ee545291cc7df162948d65548b0f227328f455f8a770c07502c7ba451796562c645698af507fb1f7c6b54131a9de4b4a004c0070a2e002496e93c319521d843af923504a221b4301933d0bee2164429922100ce0ff4326913902620ffc04283470b9a3eba1fec5690e3a07a429e83fca27344e43268131010605ec18884768c0748d400380090ec2094428b92dd10da1d7c32791ef24420e6430192391fe10026003950d07361dac28b825110da1f3c0dc93c32a3a189c89e885f0cd647bc00488acaa3b36a496b92b727ee4fac5d9944eaa1b094491a886d266e547c9f052358a2e001c1c7923525ba1d84654922123de019c89e933d2a1a0ffc1a381e922a600ec29e8dfaaa1b0e3c91091ef267a44f4654806729f607a438e85692a1953ee1c79153291a040291ac0070a2e09441c7886d0f9e06e49e192350c66485c2fb85fb184e272433588ad2626454ca46810124263fc2a46c08308564dde1148904a46b21b43e781b927861dc491a9377256d4f0e33186310bed48d691a93778c4e44f4613866b23de22b40f593c2a46b53ec96b500d89aa2d762e88c9c8a2f001c28b876110da2d749df886d16ba2c9c378825116561f7c00385170ec2296c3af900d25ba0e3c9f18a3d01ca07c48a980fb130648d458787250992523455f940b20952d76806886d000e145c3b0875f04a22d740b5c16b21a63fbc91cc4c92a3a34f49a78aa282d75474a9193f72a3a05ac6e4937a82d7547455189cb14aa52c45848a8b17f221f478584190642081c1e4835d1d4e1cb440c8d1f0d7a05ac1be84d305d6232a5aec007201a145c3b0875f04a20e3c9f180e503e2454c07d8b5d246b0e3c869862b26ee48d491c834896bb094443693f7000e145c3b0838f0ebe4fe45ae9523959a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee657a8b191642227c3dc8b8b15a51ee644f86350f722192163c1ab00120b1c5f4897726463b0c55a8fd5a9364632761c977254e0b1c0d5862b0c36037c4bb8009217a0bdc55d8a8d06a628e24e0c3211d690d4e1bd8ee8858f25dc0d58009058e228c4e08b11153e3b0c5d08b15153e2a1c19083529d872c54451863510ca0e641ce951e93833b0c0d58977058e270443694e69383228c004863510ca0e4c4e04ec383560b1c4518009174225dca7781ab058e228c4bb80090c6a21944e0c399073a2702163c97703563b0c7ea8b11162a2bac2e892d10c6a0b1c56452d18ba22c4454f8ab5077e25dc58a8a0712f20024a08918d17f21e9c3d4865d117e2334475890125a242f454352d18642379442883ab02ca27a410790e89fab25dc9918977254e3f544bb886d26194b3e1c7885c9fab25dc7ea92a7963a2adc90cc7a1231944e61df90fa99930c841bd8cc89fab06ac31a897700123f5485ed0bd10c144ce17b92f0a17b0e541c795229fab1ba44bb95029d8725dc68ec4f915b925de0d58009113e3f541b892a712ee0e4c7618399073a2fa475b8d1d153e29b451983c518ed347675b90bd1a3a297c5218a2523da2a5268ed53d14ce347452550bd94de294c51a91ed159525de0d5889f001225dc315885a937305cc0d1497783563f54953889f001242f41c7839512ee2a7c52f8a43144a47b44a48a9492ef3f5485e9219072a0e3c0d592a713722c445768a6f14a628d48f68c8f1596125431a897693733f5485e838f259606ac95389b9156a28cc53690fb86363bd24dcc1ab113e002442d8fd5217a0e3c965839513723f5485e8395035618d41c792a706e2227c00491331442298c4c58a3ea17b06ac7ea90bd25f629e454c8aa1001228948518a950c6a1ee285ecfd506e242f455b8a8915da101c1908b51146942f67ea90bd156a2a1c203832106e22bac5a88a32a17b06ac7ea92a7217a43ec5408321155e0efc5168ef529fe299c1cd8a4aa1f74a9c00492cf0f73227c2e286e50dba055432281a3010a020c87d8849108e1ee440550bd83563f54953889f001218d485e92d1155e2a041df832122723bd41cd8a66a5a318d4967d53d1d6e0c841cd8a7d28422902953cadd254e0e641ce886d28954a9e54b92a7113e002442d52a795b618ac77d838f072a509a8f6c38302d946c69678a4a9c4f0c34134826b038247b40fc8479056e389a89cca8129fe292a899d2cb063631dc85eca29171628b281dcfc9180640760e490bc9fab06ac0048f229e93174465c4f3386e60ddc5134f23913e217277dcaad1456514453f8ad506420dec5a84ee59fa23f5263dcabf155228f41dc831b06e231da45cca05144909be45c8aa0835709bc0d585af075e16bc4c98c7b15522afca0593ff1aab0e3c1cd93e098f716bc4c993cd18f6548c1ca941505ee4d8a63dc371071e0e6c47f94bc835709bc4c981ab115a55124c9d2a7161d16be1cc839d265106ae0d5826f29862c820d5c26f0b5e4ca46aa8aa9131a275c50d8ae516322caca868a770dd20c6c51e80c513262a441bb88511e660c740d581d71dfe31ea4c9cae504de2aa472f899310da427a72fc91715e935562d7826f09f2194c9e68e512885264e316861b0c32525407e84e309be10a401645af84de264c2d78aa915ca2c6457a8b2b0dd217444288057186e0c84a87499384de0024430862d2a5d16be13784f90b5e194c5758a33254a3f822d7d44f05ee261450982a489f3515c56d426f89f209bc1d785af161e2b6454e8ab3077e264c53593f31dea28c24c9c38f073621b477245af84de13e42d78aa9157e502c9ff838f073655622d7c26f09f216bc1b8838f0736235447f8a9f14f2290c691886d26a123fe3298bf91d0229ec77b8a4491ab52f454b426f84de2c3c27c956691732b7455b869394de0c6c5028a3484df09bc27c869322722aa2349c26f09f216be870851f8ca64c1a261caa915ca2c6457a869314ed09be27c826f075f2c849b993d084df13e4261800904de2184316886d1b520afc32689930c4246140e482f9a9ca52b458c8b7715a50afe059834906964d3415f426f89f20be4554898d13ae286c5728b1915ea4b0c55f940b0dd217444288eaf00ae181c19083270652064406f84d709b22a445fd8b81117222dc16e88eb119210d40b283bb02be0ebc13788d485f313e428f865321c101ce4b489f700a624a44668907190e239455693310d12102447f84fb2a9228ac11781930d7611142d7807305f123fe99892d128c61354427901d0c19147e27c886d280513e600488a109f223fc1b8839d0726460428f8b0f160a2a7453589cd149d147e75b8d5510b654e4316851f0ca63c8a6aad5392a7e194caa14b8b8dd2128c6b5903b0e0a1f6489948ff80122e2a27cc009171902ce059814b01b5130eaa388a10c9e13e4261854489f3193c9e744c389f2551c450864f0012130c30c8861099223fc54f955d07360e3c5218d5514f123fe00484c310c2551c450864f280213e400484c310c2551c450839b071e1864264886d1e91130e27c862d2aca551c450864f09863bec34144c3aa8e228432784c324c62c62261d5471142130c8eb84f910ae18b472f91b1065a193c374954d131a275c55f8ad3147a2a44251832106f61794aac822f0e0a2ddc65682a111fd556643693beaa9b) (ReplayFast.packedGroup 6 0x1024221405f8012017c3498d552a07228c5eb54ed952e2b7456a8a2b14fe458c07490e89aab00240d5869300be0e64a738d55161e2bd4961805701be540c5488ba129da2feaa81d55315c935566aa95032a1f4cc4578886d1abe2bbaa81c00903563554a77c2570ba221b49fb94ef13c22c2454e952b160d53be5859315257e3f8451c54eda2a61144722c1ef25751dfe7228ad484af2b7457087df15aa2b644d989f712d22a5c82b886d15be4bac3c8877f04ee095c665c5d91995539e0f4914897073e4c3298689101e41545c154e58ba2539454e8a79144a1a2468454e58ba2539454492c128e95396a72832114462a1497194c2a9cb1744428916f13c24b8c518841901d2182c391835ca8c71f7ca8d4d558012017c5c686938d262aa45908ae515ea29dc18d8d548d27017c00486931742228ca66805f00121a4c5d088a328c629945358a210ca6530e3448fe0a8c7017c00486931742228ca31949b952e521497d9540a8c7017c00481ab0d262e844518fb30dfa518c436949aa96b116c134549b863652d4a4d54bda6e634e2a5ac3c51a7238a4773549b961626144e79315257e155aa31c3c515b225ee43693648d27017c0d5869312f64eae5548af514ee2a4451e938386ee0a2a992c207116125ee75b886d12f62b5454c8a8114ce28b4720c3c5192d25ee75b897b1d6e4c945378a89146a10647205325a54e174475b93251dc629c2992c8a3078a4c945118f311cb22902992c5d1083239049ff46939d6e1a4c5908ae515ea35562e88ee31e7d1a4e0d586fd0d2621b46aa49e18ba227826aaceb712f635549c1897d138e2b749b99325160d4e0e9c18a6515c249dc56f53838ba23b8ca5893c48d273adc0d586fd10da1a4c4be89c715ba4dcc5838aed264b29bc3448556a54f299453f942522f228aa349ceb70d264c926aad3311a72299a349c1ab00be09e602188a11cb1017e004805f04f22aa45728af5157e17443498d55201a2a441c788610c6a21b495b500d999228f26aacaf51642227c6aa92cf15a62a448518a3c9ef30ee477a8a3c8d2709e453b8ae5157e2aa41dc90fb147909e602f81ab00121a4c8068279071e4b3c43082bf0c6a1b4432693cb10da4884702871684f306ac02f8693201a3de45508a9715324bec53c886d04f1359e6b38d2084f32a4c55287df22fe269c4f5895d11522a8c32d87911c523b8c378877f07a20c9419188cd190e24045a3827909ae1cba7bccf79156e2ab45578a7b0ba20c84771810e9ef300240d5805f0d2640344368f792706499ea00918d0f1a4ebc1909095254d4036004889f1aaa4b3c43693ab02634b3c0988ab7155a2abc53d8a27201a2aaa098d2cf292a39a4a3594630ba204c4544832124cd52560f7839b229104c6953934f109a1fa4098546395ba36e4a76469383560024a318693144a2a5c5498a5f07020f3c9c7c0c5191e3c1419e4d3d879e0cda349c00900be1a4ca31938f292a2adc55d8a6103320e5443086351556135469e810ea92b4e3c43692cb1ef2509ca4a9383a7064632a4ac31b28023b8c77a8a368d2721b43494f6d944625344cb89db1eda2142349ceb70d2625ea992d2fb2a751a4e75b8693156e2ab4557935515711a4e9c7869315e24c94577542794e64c94538540196364c9458e4f7995c24c9456f4693a8021a4c7bc538f80be06ac004889f1aaa509c8ad885d06e221b4a31938f04dd518e56a8a99155e299c89c8a2ca71f518c5498aad14c24e3c55c5463a8c62a5496a8aa2a8c74b2ca3185d12596525487d8a6314e2462426a86f11bbe2142a4aca2106364ffaa31cac114ca28ac52484d5008214147828d06a84f002475b9457284e2a8456e8ab714de4b2c77a8a34a8af3adc56a8a99155e299c9658ef51459510e799837b1441509e75b889f10ba0dc4436940115262ab45138a61259631daa00ceb72802297ca10ca7923422892a00d2cb1ef2500452e8ef5144550062e88cc927ff3b8c51b4f7994ca29fc51580e91381355644f894880bf35545728af52586017c053d5531521017e6aa8b0f00ae037c05381ab00120e3c5fd8b8101ca478c02f40a79aaa2b9457a85d116422afc58789d7131a2aa40d586fd14ee0c6c961940b0aae214432a80570de61bd49d080a71ef135566aa83aea6a318dc430407395b22b545568ac1077e102434491bf109e554482a85a51fa201ca994c64d27961c5a953c8510de24d3a85ec1e916cd35560d580091aaa42f4953948526474bec8b752a7801206ac6aa90bd254e0e3c072886d23c64b44584915312ea26fc5018ae915661bc406f85d1231a2fe4428879f0f3a19741938329119252d430552d18ca62cbc968530d8ca64b4655785d122dd4a9e00481ab1aaa42f49538ae9150a174465c86f11f454a9e4368653293e21f45fc85d11b8629ec3788cb8a17b2b6454b82c72a923b0e1c791e29aab145c5c5ca9712ef521454c955f14bd145e26185170a3e1ee69f992cb15663bd4535451794622cbc51344c395b22ab45328f8314550b1ea288a7f155a28ac1bd8ad9155a3fa451541ab83560b1c2618fef099218ac58c8b2100122df4a9944c3858e2c645728b210356002457a87b91146130c5698b8b0a2d130e451863510ca0e6426147b9858e2b9457a85d116422c643748aa9035600243dc85171d7618d453b8d5510c1)) (q (ReplayFast.packedGroup 6 0x28b2772c6fd078a0c6c1968917133228b477280491c4e46c2772c635188e00343c68d31149539cea0f8ae515aa228c73984f9270e1d845d092a69ce72b547398adb1f664a9a739c6fd1dca1bf40248e730ece389e1ce8e2700193b9618287650c6a37a400687f92895355618d86ad0986245c4fd896d136e2abc57a8bf908120ee432d865d10a217542e985e11fa20eac19d88c9035e22da623c89f0eca17146234913956a3bd451944c386362ab44fb896915ca0ee45fc8409231a15847724111a712044443484c3154252f459044c38de221a4ab0946f1096130c37486f12936355437a86f3109a1a144894ef390963bca489cfa3065a126c4c689d7147a31f42ab8651288e3ddc25480e3122535566aa8ad8a9370cb4a578765293552be342832d295e1d64a4dc0431c4322841ce830d1c961aa40c18e2089871bc4ab086f110d20cb4261886d164e126c58444c389862a5a6dfc8471b7e2102088c111292b2b745768917154104469c4832d02225254a66886915e95256a4a8685293654144348bfd8ba22aa4a4293cd17fa1d7c8b75505922e526ea4a8a9715b221a46aacd5515c95256434949b065a21a4a4a891728df51bc57a54cb94623e1c542549591422b54953915b0085507e0078013283d51d63ed920c927f003c0098011127d510e1b994278702288aa0fc01113294f8e3ed8ade8a2f18dc42f41118a2e04444348aa88223044428b88691cbd4f5e1dc831b1dea3ab450f41118a2e04425c5c56f0b95145e43a832d0a2e2e2a9e7c87526622fe45574517865a145a9e3c5d710a14e2602f8b1f0bb64e2204cc0c5191e026419d538980be2b8c553831b29b902fe64388c9168e23d405f833706760dfc0ed45db8de2176a063c0c70caa179a79bceaf118e2d2c79b80c70bcd231e3d281d716e90cbe011832e8fdf1fbc46352df8e8e4b7a8a1cf9322854dae3ee9248a63b0054a8852f78d424e22880c6ad01e52fae1f38bea87970e041e541cda20207327adcbf51eb541b6049906ca5bf1d7c98e4e27914a389a95dc38b25753e6626c8f989f970e2c7e550cf8046433a016c013005948ce0ac923280070cb400150b1802642c2365c6cd0d954a1600c92848fd71bc43f54dd1914a3742749c2251d2549de3e4936aa3cb15d48f24f71844a3dc2876c4392885226e44d941e8cdb19b42fb4c4f8716313a5dec595177915462a890eca2a317d48a84d89891e362289dc2b922751f8e5a58c87166e1f8c5a34449811e02442244f4f8f761c623f1c7e304161c9a76fc0a104f5017e434805e8c97192c5638aab14c63dd45144eb5958e2aac5318f831451251e1dc8946997b32f45524e39960e2c7458d920d159522364468e392109382e9788af114724afc76f4d5ba8ea2a2265ecabb08124bda46ac8491c92171a0d5ca5d150a3dd4511416b9c162b5202fc00900be05ac7f7862b17d2132442d88610c36227c1b880df03560e3c1cd886d27ee356c7748a91151a4b7c54441ab80be00240b5862b10c2216c44f8be903560e5443693d7261506ae02f816b0c56186c06f800910b6227c4308be910da0dc40d58aa9157e29dca058a3d29f62a420d5ceb703562a4c52f8aa5289a2a8a0d5c7b9284e463475a93ae82d705ac0d58393073a4f1a3dccee914f506ae0b587b907360e3c43693bf001206ac3dc816b071e21b4a82839b06e20ebc46a952f1565235646a865324ed31ee5728c7b14ed1ee60b58371246a1ee454b8ad9155a28ac965904282d7017c0d5800910c2395c42e80491e9e539c65e88a110da05ac5908b2b164e4f3c95d952527c6544430a803b03e254e4702c7171c0a124a9e7d3cf277d05ae004885d197a2284436816b26e64fe6a658b1c82d706ac02f8e570012217465e88a110da3d3ca73804927f205ac5858b0925764f8ca8881f11abe38a432783b7069202cc06d864d00c64f2c3e98716a7f3017c0d5800910ba32f44508f4f29ce395c02493f702d64aec9f191532a2207c401d93f9292a194c43c878d0e2e54e69e584b3243a019c1a4814b02b21932a4acac11b922b7a95dc1ef25764f6e233826a82d721744508e57009205ac9e7d4e703de09ac133830104594ca65608ae127de2b7a65ecf4f00be06ac0048e5726522aa45878abf147a2b4c0c993cf23c64f8c65e8a5aa79f2c84a4a93db15214ca600481ab00be395c7a793cf153a2acc5fc918d0c9e1e3415f9328aa5f2c1ca4a952b950a268452753cf801206ac02f8e571e9e21b49e78a93144a2a540c9950523c64f8c65e8a42aa0b52548aa53cf801206ac02f8e5700923d3c7118653279e00240d5805f1cae01247a7886d1c46478c8ff86530fd22fe44b089ef135654145225277a92a4d3c37887e917f229ec6908a44997b072465e4e23952e2b645568a2b077e10240c98443070a292422281ef1c453d3e02f81ab0012217472b80490d26228443693f724ee2c845728b0f14ee2cac51e8ad326322c9c2d58f4f260607f4134951b88b60d9a7a7cb21164e1bc4554831b1436275c4c68a9106ee20443c987951eb241e47a78e07168949de02f81ab0012217434988a11cae21b4a8d92572a3e2a7458592771611547e3298360aa370024349885d11422a5c56c8a651aab0f144bd46938d2648d43dcc51f153a1ee4518469395ca2a5c56c8aad14ca28ac96581930702) (ReplayFast.packedGroup 6 0x438212bca6f0c0a017c34c86971fce0af45338a6f0d0a29942e889e312aa2884428860723324e1202bc05715c62bcc58f8b0d000e095c3748b1710d22784596425780ae2bcc553811114ea095c586886915c617445968cb90ca62a3c1c58e228c871d8c8f1425780ae2a9c55e8ae3161a2cbc7a640a783de539c039c26b04ce0b441164057822201cc02b884b109a21a40538b0715ba2bb43218b2121b2435c6608b11092a1e3438b875910da4fe2053c0730222015c43486f11e7e04440398057014e1bc442589171ffe095c7d1894110da51da4a0c75f13c1029e088807300ae029c7d9891790da36a2053c11100e6015c05386e91096017c3428d190eff4264575468390da4baa302c6f11fc5015e02b8add15da2a842e88869164212843028b1d10da2c6c9fb95288c0b21a45908add11423ecc5d08b110eca2b2c2518805206112866f88aa080af017c34280a710d2128402b8a9917fa2a5a02bc869094218143418b0f2a1a015c06f8c8917011a0e434950f10d21a0c98688690ebe53ba341c25710d2264c43693391981181643484a100be1a143028af515ca2c3c4c68a1b2a1a2a442e88f9900ae4c8c3034605894221a4a8784a110d2181412b94e50ebe1d8443692b48c0b50a427c8f49150d128643484a11a322a6454b8a9d155227ac4ae880d2a951286450886900be1a1430284a11f662e843b2886d1b0e542456944a180be1a0c35485990b16181445088691a321dfc5748af515d6128441f878d19811dfe68c86050ba22e343b38765177e32e489646838c0a2284434839900be060c0c0817717f611cc1db868315ea4cc443e46838ba21a0c65c8a908d071744a5d8cb91509181645088690c0a3ecc5d0876510da2502302c05f0d0a29fc3bf805f284a29fc1908ad50d062b6c3ac886d1c422b7c8b1872f0c0a0d72341cae5284a29fc1908ad5094238848b1835d0c0a1caa053c43900be1a1452f8a6714d6029c539886914ca29dc5c186531fc1029e02187671c4101ce0398869075d01ce48b86f12ac2245c0888d650d0621a402f86e910961a14456807325a24d4c9c480a715662afc8df89e10ebe340a9c4d2cf0ebe4c3643694c9256d029e3788fa3165e029a6b2c6e900be31ac6e5868310d201cc9a9875925a235941c7890529ce478c11452d1a79e2bd26b2c6e926a61d646b28ab3261a2afa6b2c6e926a61d64378884d10964e2484a952b1d021d64968898d1436275c5488a5b1f320de46b253898f1a1ed48c68b26a6a72c6455a8b2f16091a0e53288690d05245e02f8111122e2c1c56e8aed154229bc2e88c6b1b963ddc06f8bfb1be332e4544491780be044448b8a5f1be22a6454b8a9d18d6372c8998bfa9be32a6454b8a9d13d6257497d805f0d0a29e46f88aa50fbe3ddc30384d92647135c5ad87269be32a6454b8a9d13d625744068869155252141528a9f0eb24c8a48bc1111be2245a953c229002a39ba8e1c869115944ce06f8f769c270e6c7095099946634245434e2390a2344c5aa4df180be21a46358dcb0d0a1a0c6f88bfb01be388c739c057161d388e5fd80df1eaa4f3a2edc5d10bb537c63428df1014e2bd26f8d3cf0ba232e453d8dafa5c62fe2341ca6b14ee194c341491782222994434807395ca01cc4568ae109f2518c560875f259e0b1a039c91715b61d644068ae515b2282c1c7886100e6552471181ef0a424d4c6d74a0b858e2b9248bc6fd21c1176e06f8608822302fc5538ae315e6174458f85db1d7502fe9c48111122e02fc55086f12ac102fe34b86990d0a02fc4348a0b16420f146f88b1d1c5240c26f8c1bb15da2b744518685060a28d47c38a8907263ecc2148da90d9611da505c869065a1ba43788e73141637c47bc88a31cb206627bcc6e910962bac63e8ac89be3250c7d9886d2915282e45186351dca25f60cc84c3873a37c205fc869109a1a5c34c86ad098602fc4be8a0b03762adc59082bd223a2fe48c6865b0cba3f449798f6d919a24044f440bf8d0a1ab426186f1017e21b45778ec79a2e2b324a1caeb0d9b345c56440bf8dd21a1435684c3065a0fec426884b0d2e1a6431a8ec703321dac7b686cd0d7e1b2405f89431ef22afa4a1c32d078a528c3c687170e3212e484c84af039207b40f1852f0676019c01c80b90256057205fc6f50de61ba4426832d1632504455a8a07138625e458a8e51078a250c7e8865b017d3db63b58635065a21941b8839522663db4a2b8af49edb029c1e2938f1eda289a899cb19078a244a763c6f1065a3b1c899878d0f6a2c9c8c68ab8a26718d444f876510ca171462388490e320044157825903e53b1e3748b19156a44e45194917a92a4e2408886970d321a1448b8a99238644cc54b91c325f62a6419692a7152a13547a88eb7072610a476352a7a5f618d44678dad10a144ce54b8869226646c668b8a94a2672a4c55483cf0c6a44cc9e6875f135a28941b8938ea2672a4c5548c471aab1e345a0491790d20c6c9c481110d2e1a641968d551ce6245c7a88af49dcb1d948d84917865a1a6434b8d551ce63b94953913303321d8448b8aeaa54f228c0cc839d10ca1b1c31a8049122e2664180847700ee09a2899c31b22662142772c3c5065a3554739831b1dca3d4418d8a2d15d63ecc64b8a80a36318d42e2800d008e4592772c3c506363b943b389172362))) (q (q (ReplayFast.packedGroup 6 0x3ffe3cb8a709df303f469b4e019c6a03fc7004eef90fa21eca588797254527065878a3d157e2a440c9837b13813ae618182689c432a1c53e8e971af12706207844291e343d47d08ab510f231e487a879714d920965148a3723ce28ca3dcc0c5023509be1e78b6c835720ac1344191832209bc41288710f7223c43ef81ab29560bdc43493e0904b0644137805710e21ee4412862d0ebe270263dc52f0a5a15ac2e5482590e2064441288f09383470c42d48f1960e2adc88e92b8904b21c41378191104a21a443693bf26f645546e4934e8f73534c55241ab94862a7c6918a78832309bc438805718f618b43b58c131d6e50541e0819126c606ac1b88860832321c4137805718f618b4609805f0d0a395c8818371032222b20d5ceb703563bbc62084c90c3a037c71085a386ae3ba4a2e41919d6e06441e0ca9d15b22acc5188a6b07723bd20c8c6fd282a08bc43381ab03223bba0d5d425155a28ac5328f75152d06467df8eb7032206ac54989ab14f62ae453087b91ed23a041aa8f59192e03841068b47078223c40ed41ab8942517c7df8eb70326401c35d85a313823a047c181ab088e267c2108b709383064c35d85a3200e1284a2f8fbf1d6e269c52f8aa314f2535c6938f590de2103c21080e1221e1f8a0c8cfbf1d6e28945138a21132e288c51b8e810772379475389c103223d647718165015a083475c4c7b90d221c4137804921b222b43b08fd51bee0dc463d930727fa52145bc8ef925393f563b0839b014d192e3258a949ddf3f5455b4e03960a2c2c5639083161109be438805710d222b47018fff0c5a309c98c826f1dde548a7ffce0310d221c402f805721c2184c43689e12a4e3ffa870ce0310d222b44388c2710da3ffa701c869115a015c7ca8e0321b321b44f0506ba0d62e027ffcfff290232f49fb804321332a548898a4297872f0c835c07717f5408e02c923c9fff010c5494fe3872a37ba7ead11d146a3cb65378f75154137c679693bf0ca637c27cac3951bed38e65938a77165633dc52d4e03872a380a4f0c9e12a2a4fdc71c4f79956e324c55c4f6d96122c8c5668ce9146d3cfe34f86a100224bda673c42d19cd3cde58e8a531dcb1e3c6824edd86e60de451f4c9986e6326275eca8715161e3c5464e7783da1c7a712c0411b9d388652e8a7b150a338c5114df19a3e4ef45654d9385aa09a26c3c05906d535963b5885a9a2f00ec01e836a80af21c402b4d0388ee11c40a981a499131ba48114c7fa2c6324a603ca87254a3e1c5194bfd96222ad4528936916252efea858b2a93c32c545888b05163231fc5644941885e03dc5fd49178f863092461c06300c21f4a391c06103e22302366c71d03721c62365c3cf1db90bb620582ed088d03b66428c8f01c603b2254c4d7264d011602288c309511b1e26a8e768d071d647e340ed8ca23af2063c6890ba2181c26b84d9118e41ac79b80c71eee43fc82488c9166e03b445b44a18caa063c35b43a98c6a1d7c43242bd80be1a6434b805b10d21a141d4802d057a2b745768a890ba251ca15ec2bd10d2128427cd44f15d5128630784f90ba212847bc8cb889431744451863509861282307d1111521128665c86e90dea281c4bc8a512472081c307872d01e251521d4c05f0d321a5c02d839911460ea456e8aed037617443658da909410ea602f86990d2e016c1d4868280b70e6445188cf24b60d9c363805b28450ea602f869710d20e6445186990d9a2bd4575899907521b2e18287f90d9611e490e8d931c491b3602f869704ae1a1439186e90d991c8e2e88cb91a2e29f2341c2570732228ca0f83050d06233c92d86c708ed1a0e56d8ac115aa1a1453f84d50dd225a44fb8cb90d62175c6018b5b0c190f1e09888a300be1a145378a6714ca0f1c3418d1714c618d426188cf27751a0e0988a6514ce29bc7d9886d1d6e4d5453843c780be29bc09886970d0a29b41e38a7305ee3e521e3ca6514ce29bc7728d1714c504c602f868502622a645508a5f25f62a5c1e38d17152a1a0c1c788b28d071a1454c93a514f10f1e02f8a970d2e1a144348aa115322aa49e691b104af1d9448b413184ae0f1c4348683156e2c84098886d28011a0e02f868512821bc40988723071e22cc3418bbf1a2e3ffa391c9410262017c42686970d323a0477d872313f625b45578af513322fe48c683bf22fe3f4415e865b1eda0eaa391c6850de2212c68b886d13c1183e425860f0e4643a24f0cacd15722c9c3af92669283017c342813112820e3c45989e1177e345c5578af515e20efc7148ffe977f2b3c5698aab077e38a45c1c86d1599278656a8ae1180e2b024a0c1311df625045578af5150246344d0878d14961d8484a494190da174465c8a7b15224ebc8c649278ec22ec2098c05f0d2e227c3ac891710da04c248bc89f0c6a1714432914122c922ce31a89ac8c0b0e6c2d6c76123c50f1e2d68ab7078e2c448c68797206116b612b88690b5a2abc57a8aeb231a1e5c7ff45ad922e18142e8805f0d0a1ab44a088511a2e0ca419389e1131a275c55f8b1915a62caca8695330c6a136426b8c131166296c49382f51a0a20643d185ac93c33f544a1d43915692506302805f0d2e1a64342889f12820e3c967915b0eca21b46bd81c912864cb45bb93ea9283174465c8a7b22522a448c68d170f1a311c53e460590d2) (ReplayFast.packedGroup 6 0x1d8c90454d3964e2cac73f8b20a82b505455a54cd8e92191aa64c1e90e392dae0c9837b128927b64f68b6b0aa152f659386eb163152d62708492a95f011c29554ab94e229cc7148a76988b2a145118c4514f5528658e8a6f154250fc5884f4583e23d12a4dc71911c207240a2833aa92b332c42853c78de64f1aa45c84f075937ae78b884296af07f460144cd89aa03a464e84cd1bd6212c42785d90fc21cac5a8840d16ad236e46d8b36a903079c38c5477961e558c5545473878e366438b88c313e951be38781b8a8d322bc5514a0996562c9c5048b189b7b2a146de8ab2a8c70f5c4705457964a2c5c3cb8b2ca8ab06e443487cea89f086c39e544b89221ce2a0fcb2b283e2aeaa23c21d247940ce819807ca8730dfc50f542b8dd239c26c9d0231856364aa14cae9284f2a1454e9423999228c2a10c6331825507e51c8a8d1616352455253d987364f62a0aca33150e2a7c6648aea9acb18cc6b254118ebe2e3aa00c7cf03714fe673884d5109632729f5c4b51e3944c64009130a79f13c463f53bd96ce3c740f98065097d4eee10e8395189a379a9d2c89510b540368068af4a5a30ea427285b925a14e4e52f942115254e3e5498aa514862a8c9248aa8a7130f1c2488c7ea70b1d5410e839523761cfc5af8de6a1e3016c87881b8a46348c44e24e219c422ab29bdc85d0d8a21829b9c78d0e2e4ce29b4caa51d4e2a329adcabf15a62c3c6748a3ca6ab0e6c64b5187a30e11029a9c4eb0e714d3e4508ba0a65b31b400844c78ae2131a994c78d1e814c9e55f840f15214c8e54089e10c0d4c362ca85990e7143c62b990f0a5f30b54168873aa5ef1b0c364885a85b70b5c16d873a9c7338e458c50f5a1ea2b8296ec4ef1fdd4b4631a852f04aa2182198c70b0662214295cc6cf10b544b667f912ca56b2b3c3ee8acc8807018c20152a38dd61f743be529d894639e203bcc7f00ee2d7c39d526b85c2201a933c7dd1411495e01e803f0e7d48e627291d4967713ac59d51fb873a086c1808262a3cf225c5f851b1964e52c443c5181928628c28b1d0ed1959301e6038adaa25b3d9c566511194da0c64543510f8e7e1ce416f8806a2071d5410d873e93ab49ac4ea50f58fba2b7a64bc8610a3209a263fc73f18561ce215ec75509e22d8c15e43c78b26163c39c43a98e76165c39f42bd89e200f439f4257a1da509a098d4f5159502fe69b8c9680bf0e54673405b80ae016c34a887100bd016e02b805b10e202fc02f8131078e1a5c451839910d2095c1d482bd18fd20964128a3ca14b0bdc6918a569f972c845958a5b152227645934ec796322cac55f8a5b1e022c9a720c53d0aed389e17a8a409c432abc53d8f87144d016e02b805b10e202fc02f8131078e1a1468c82bd25f137e68528b129be31d9c0248e269b0f3a5ca44840f23f5356e8638fd7296e24fca0f91ed1fcd347615b81f8884b006478e405b80ae21c405f805f02621a5c34c83c700b6109415e886918ff2a7c5508aa505ee2aa2212c057017e0f1c02f868500923f54a76886d27ee4b4c2e88c7f28d234246ad8d8f143d0bfe17f84249a230d24033815182a211e264bc395179601dc1b44c7f95be3b1c58d4bfd809209aa4fac6470e2e15a403349e1a8562a0227cc4f915d9250e18c8c96904b28d451c82f714651db64a18ab68c8f1c6c15b87168b5f183c5444529a6722ff458a405780ae21c402f86a10d3e064443686470c5a486c3b688691a3a00b44c993390f9e16bc6f98861037237e498e8429008e3ff4a0284df0a523444249476d8322015c323921b10e2017c34f90f48c8f21b443881910c8e21a41d7876d13c2433c63f882526e652c432991df1925209699b88251aea2c6a412d3371c4220949f591e7154653fc52a49e18322191c02b88a110e2017c350869f07262e6c68186131b0d1db60c88647075e21c47d98d192725191e436864710d22782323c87110da015c02f86a10d3e1a140c888690c8e37c41ce876100923f5472089f50392099c3b680729c834fdc56c932915c927d675b89c124ae4a7ca8f8a9d1c8228c2323c19110d221b402b887100be1a8434f839313ea4c749ad8fcb20d6184c30b88610c8e4b7424949f58726394c72c87610c2601244fa942300b252d287ac62d1cae1d7c1c98399073a15648c08043008e1f7c5218a7918f6081c264872ca19f2c84a838aa8a18729bc53b90c314d93e2e062833a9c0f0ddc1aa4d03860a10a46814df999824efa6f8d37b277e4a7c6f88c7f95ba31fc56f4c5f9302272c5078b4c978725e44e18a07169924f62ba87d2927726544988933131e24ec86c893c938329dc548831914ee2a4451e88ff86ee349a1d7c39d114237e217cc303043209a20c8c87100be1a1443482f903220eba349c20714890ebe1d78c5f29e21a4c5498ab314f6289c522837d11fd1a4ea7889c10ca61a4ca3249c1aa562a72349c1932941064617c81910d2621a4196805710e208bc3b38bb1073618b402480a710da36a4a5693b115ca2c845548abf13ae4db454889c1178632e41dd8e07219d2f0e5908f8b16310be60c8869310d2015c438805f0d421a7c1c78bc310da43d46d48d7b039241ac30988610eca0be287ac38f0eb2539c430861322a52f0e3b38bb10c262f0a349c87110d21a4a478c65311e14386424883f05aa0c3a86cc31918e5)) (q (ReplayFast.packedGroup 6 0x2d4401488af028e157423f8325168950a642d889f10c20e645598c4906e250a2a36ca3115d203a4559840f0e8150a65428a3115d203a4207873b03fa0d6a804c871285139ee3fa8e7b161137ae7a08c3903d20d0c92b900918fe003c27387fd25f237aa804c0f92012186a906c73b10864be411351118ece2ec271fca6311e62a52481c483087602148e8488f840e134c3f0872c911723cc27fd46d10f511f6313847d017217e41e8c64f260d045631381150bf217ec2b884c1002e123475280ff0302186208ac627022a1a147f88b6f016249cc06c848d00c6130208ac1370c4e21841b8839d017211f408a81d790e22ac208ac1370c4e21841b8839d0f3202e408a88ad101a012411781d7079e2c3c51e8a9103260c642078339088e0724172826503fa32b20ebc449066e0cf418c911103ae268c53e8a23150a064c72782c308261044481872911a104564cf895513c629b45318a7714c228845358a5d0326103c22183d107a6046c08a86bb0d6e401c27f80e110ee321c864870488fb48d475b93fd066e0f3c1e28a92826f5674442888b111e56743138861072a2254906813700920dc45d888972b2644f46d588691c7e39dc24684ef0982018c03280d908fa1a9c041831304ca07f44358eb72b4a32b41aa8419152539de30e86190302565271fc24d1c6238fc2604e3180c6019406c801503f1222e447959d0c4e39dc25e84b5111636ac71881ed03c6019c0698e349c63220c38c488b9ba6222c718520d8c4e223c43083952b3a483473b84bb090622146d59597ab2e474273bc88f2b3a44f46e9888b1ced48364478627176221841ca959b2b3a225444b95932b522e1426488671b5221ac9fb95ab0e4a4832ad5caa5153e310455055a5ab4a2a12ad4c0df111e189c5d88861072a0dc4ace8895112e21acad3ceb72b42168cad2ca5d1446568e53d8f8314f1566e313959aab4329ac55995991509567e8f08abb14e632645465599881e3262796c64f22793456558840f1505223eace888f110a44f2447c7552b3a21543b58761090656647968d151ba6223ca1e4d158c4e567444b876b10aa1d5424180fb01fa567c30c88951b56035c68a9085293134562b984b1037221ac68b86a71a2a021c6e5559f891a10ec01f80871a2a21ac21a4f2d8ed61d5424187612b3203ec7968ff120ce018c33d80d91b553cb631387610ed621a43aa84832b3203f4ace8855112a225cac986a7010e3cb444285f89e5b03ec02480d900c601842608313003221ac0fc826103fa219c95693f71ef2469451a911d1e5a2c1a241c627090556763138d650f32217c3b0875507360e54acdcb732b32120e2418b6eab33189caca9597810a060421d8ff0ab2b474407f85f9002e19ec26055938ece224c3cc4b738bf649cc058801716de2dcc30e4137a24e2e646cb80b101f204dc3538ea30b3209549154d8d8ece21823d1c7a31b19069e0b981a6ab2318c49d2558f83e2019a5bac8930c162354448885d055e096422f830e91970064267c1c11dc10f8e38b885311210f3610e8b8885cf133c2698b38832b228460c41638b56404c35d8163119606544768b4b0f4a0b9c40d423196ea204c1f182990462076218fc85119ba0cf418f8b47079a321aac6c75510b9562e3aa93ba918b23142f455898a1a12fc27885f3215101e63268c69025601e41109256ab0f2a6453c8a5f1c3e2892ac2c3c70a954b96220844305d24b92ac1c1810d5156061348267060e07e2abfcc33166a10ac5af557d89c212bc2954c2580ce1f2c612557b96062bec57c957985ee2bfaabbcb29163e2d2459255758ba22b9aab9c21b060209a2125c24b0e7d16ce27285b30a5555c66968b02aadf078410a8266a517138494554639bce0874626479b8f361bac6ba88af1e12518aab6c7490e2d55ae06b838f18920d2c1a4871302b617fa875c3991d35182e50c8717010e0b54305883e94331c5c72488490c17146c78b4323909e0c94191860b21d62862ab4c05b1535559621c832d260d558e53c88f314b9557e44c9134aabb001ca37913d00b5556e34f8611221d55663a591e2aa47548c571555394f6289c19095329bff37fc570554d86f628eaaa5c1f10e3155263a59094aa8f1e743cf88c8a16b1e9c85a5545a0da35f2607cc0f06a9550e9658a5eaa831bac55a553f9172297aa9ec013279d54ee3aa8cf2aa3f2ab4a8f8ab29bff37fc5725539844633ac42a8366aa672d44557542395d22a14a118ab2a8a31f1442153b78e8a1ce299ad4511f3948369db9300a2873e4c99a91429f3b2b645568a651eea28aa116c1c104592876569920d163122064648c87116e3e7407782ca819305042e88eaf1102127445f88c911be28741ab8b5101de0322154c2a905110bce179879510254a0610e9280aa5f1e5417888129f3b23445a380ef1f395446a888aa2aa2b545455c552b842e0ea2a93cb6b1455548e56884a3162d2cf656c8b3d1609547e6608abeaa2b2aac8418ab4aa232a548418a9eaa1f29ec8898a7caa1723040f68066a1d71a2c875550987762d2aa83c74718fd44c63aa91309b5f36bc548550588e211dc1f0921d0572054c2004a0b94162a5aa7aca1f1a122902a78cdbd1539513e3ab944ea5934b2457054ef9c062b62a76cad919e22ba2a72c7a114ed535e52d87a114ad47ae89d91eaa413) (q (ReplayFast.packedGroup 6 0xdc442d863119e64b3c5e38079171a005439c873f0ff630ac0fe817108ae31a443890f71d033a04a1950f7a39e351c87b524d953e51a455451cf9a8e432a879c6990c9a1b4c0c250cb9d2e2a426a3cea725260d6a634c0790e9a227c42d8631171a33cc42e801508ae18d43e18b5d95f22c0c3cb8afc9283398c573493595a6128c58c47c395f219e656b8afd253a2b1222bc457069a0fd484285c321c1115e1a0819d81b6056444841718e9a227c42e837110b618c431a92cf178e01e45c6878d104205c4435886916d219e40ce86e30d0a115c53f8ad5145655d4684445788ae18445438a8b253a29f222bca9f152a4a7455141718f1a00543ea937f076e21ec51e8a91239e567457a40798e9a01e400c81e91e8205c49db881f10b6115c31a863116cd115e0b893b70e9a01e4a73838f003207a47a0881f16ba216c3e087b50f865614460878d06e2115c38d8605171a4d7c4a08935017202cca538c690d0a19347544c699c42330453f952715a924d61a68935076e282c6608c6896bb1e646d98b66928317cc1a68935076e25020b8c4c916ba227c0b84b5d8e9a01e40f4871b0c0a31b400c8b8d10b614345b38799245213c4506c7fb24a105c603c81e91e821f0c3e0874d29ce0e3c1b888c108ae2e3442b881f235607f40b88a0d01ae36aa0b8c45702e2035c2fc494190f631a20b8c71b092a05c4a368a8482e305c443889352ae23aac05c85ed26463884a9391f082e325047408ea714f62a4479d8a2280f31d3403c801702e2227cad48b5d1892351c76c90f309da18da6a3c171113e01e440f8d4696bb01e486584ed00f2432c24681710e9a1c5c3c68893099256a444f8b8d249a21c4ac9959516b9564e0b8874d00f2432c2468717103e46ac44f959315092d765488b5d15e956566608a0aa1971d349db9595219555d6aba8ad6ab5712bc2708d6d219556a60b880790e9a1c8c50084b500ce1c5c73080d710ae54f62fe913b069105c603c874d171a4b3c679885b10ba318c86584c9091a1c6c38b83430fa205c431885fd1952193c75591f1275b398c30651f1945a2ba46858aae82e301e43a68cf3259e432c42e848d0e361c5c3e887c10f1a0cfc1a1868309d61244270885b18c618dc8f8873b0ffa2084a9e819d275a19a40b853ad90e62c0c0928d9102b947c603c874d19e64b3c8658c6310ba123438b87c10f1a13241b88b8d03fa47c4943c871249b2b9c5418ad7145e55d464e4b5d947a2d7457251f19dae43de53d8a91231a29e276bc6111c13289454c92fb193918467408ea680f31d3430280790c224b3c42d90cb21ee18cc31a850d1dae382287bd22909e2316c11383a89c131d3492b86050c224b3c86584c910ba0dc442d80790e462e3431b891700ce034428684e50a261c6c19f8c5b001e048c87b80df02fe05cc704815d0c9e56ac77489411539316e97c8c5aa197432c9db4c9f955a064c5154c69947a296c55f81f71551250654c91ad152d184644f889300f21d3492b86050e462e34308808501062504031812321ee037c0bf818101ee089c39d873f0fea207ca6a84f105121c5c62194290a1a282c4398c9f20b631a41b8864f2b563ba47bb8a98928318440418085112601e43a692570c0a1c8c3e880670e2e12e42b284f11e721cfc11389412b5221ca308c0790e9a495c3028723171a475c8f886110fa2019c38b84b926ea375c043830ea3e31cec1d487fd001d475e9db87fb2a0d18463a6925701a2018c44980790c0a1cdc308838f044e041404382db016e04a4095854923e221ca308c73701a2018c44986050e9a1c8c5c68bd90692452c0a691d7016e184403d810505ba483a308c4f1177a021c1e3864d061e21cc3da8dd680f31d3492b8c390c22493463f800f00ee30ac27392f905b64a1c3e087d10f6a1f0c0689585178e36fc03c88570c2a0d240a680b680f31d345e380d118563dc40fe8b8d20b60dc49d680df092e185ca14887300f2193ca2e95aaab5f3ba454955ad881e0d6aa2ec35b21d25172ad5ca7b15222fe453c542987ce0ed29d6c0b70c3604ac35352879086210444f8f16a49b1d3461c86050e462e3404180f9061e4a1c6f590f7192a3c5c92646118e9a495c5c6873b0e7e1ff492380f9170237ac87b87d10e2e184424a9428a1ef048c9d64deb8d3a43da308c74d0e2e139c61c86050e462e3478b90e1112618446f5905a8c2303e431388570c2212fc03181a9030a04b415f542981f210c4219818302f621ac438861b016e18acab880b90bda2b5a943c0f90e6e089ca1492869a8f1fd43a68717286a1ff43fd9095091a004c39f82271892351c63280fd2853060c5fd535fa76e1fec3a6873f18563ce45748c9f28522a141c792cf0446322c40f8717286a351c24a8b0f071e2ba468b80f717f64d7c56c8cfd0c9e47a4696535f8be64d7a6a3cd47095e18daad4c0f7025e2fec05b91e901a215c40335429a76e1d34aca8a4f171a2acc39f81fd28515676074835aab2b36e440f9094ab2707f4574874d171a2acc2468d6d149e50a61bc840f06b603a45184c9f90b6227c6248a8510c228c457480e907322acc207837116a20d6c4278b4583fa327c39f447f90b6227c88c8b0f18922a144308a3115d20e64559840f1762293c50189bf12ea0dc458294290fb21fd473d8b090f2e1bac43c877d225e) (ReplayFast.packedGroup 6 0x196432b8e15015e416c8a08c290e9a2e340b886b300f217e405c886d10e211fc264941516d61a24444892522be3a64513492596d6222449283bf14492dae577879729d524964448b6b22bd11fe39c88290a5d02be192905b06e21d345c685dd065a02bc2fc85f708fe0354492925688ff416c1b886b302e201e43a68b8d003231b477081fd10e250542fb8db5098201942b5830f10861fd44388e811a8e11fc8af88ae815f2a0c57380af1561385632780c9019e1d345c686b300f2318c6d5913d01aa035c24a8e35224e31b46da9045098230e4032856b265a0c3c42187f50f922be45ae8e7915f91f2643886a127bd11fe8ff834190e22bf2192c74d171a05c43598079160a2c3c23f8c631b5644f406a84951c6a449c6368db5098201942b5830f1cf6210a067c74d171a05c432780c90d66189c31983410f922fcc06786271ac1033e31380cf144e29ec5228aaf15620df407488712b5d033e73480cf1482288c5418ff310e229e2067c6570cb218cc31385dd065a02bc5258fc5158601040c99253023502be20786891f7e3afc6d78a1f132e28a489782ef1fb6232464388dd116e332c067832501de3eac0574daf9c2a2e5a5f9ca3d14b62c3c55f8a9115ea2b4c0c9837b008232c23e4c0c90c4e18cc3a68b8d02e2193c35980790f92006486681f5099213ac03282b70b8e48343fa8d611b5e28f455f8a9115ea0dec5f9840f109e2d426d7c6271ac2167c3138d6110e250548ff8797115e53ac8af86890c1a3a6494983bf144d1f26770917b03820abc15b8dd721990d0606486330c4e01e43a6834110ae1f241a282b5138a45ec67dc0191dc11f263a68b8d02e2193c06486b30c4e0d0442b8079069602e43e483b719f63586559900915ed33ee313859f10e221b4a0a888990f61e5c8ff459f950628bc558837b0b3d1f2651e8abf15220deca534341819218cc0b880790e9a2e3442e834111121f246da8cd18032249624690cc8f931f24032951711a9222666880c88f9343842b588d525f20c3a359c0790e9a2e346459119112618cc33c83f50682222484290e10ad617f233cc89311221f245b487c701ae17f44b580190981167e6a78ae7145e2ac45268e631969032632780790e9a2e342cf80c908ae21a46459119112621ac4338af906e218b433c8891076e28bc5589043153519e63c686788b3f05c471684568407032422b91190c5a322c1b8807910d621a43a68171171a2ac457b8a2f15ae3a044dd897115062be44ff8a9b149a2b1419084a30bca3a9c89784211e863df410186b288af115c2cf8b030e9a2e345588a2f1cd205c4ab88a8315ae103c407c1930b63203c8bf88790d6e1af408984470ab646a4346868f190e26ec67d8a4c8b3f115c3a68b8d02e201e4064887110da52b450d898d13ae28f452d8abf15222b9455494bd06f644bc19088510c2210847be81fd04062dec59b8ad3126a167c7a1451d90da3bba22bc74d171a05c403c80c9101a293c56c8b05161e147443884570cb62a1454e832114622acc1bd8a03137e53c421081fd04062dec5638b3d0082141428485b10afa249228ec17115ed115e28e82719aea21bc58440c982e2115c5188457145a1d345c6827110e221ac22b8ab1150605c4ab880792aea0cb4207899713b625345158a33147a39a467e80c90bcd115e138887110d605c4ab8874d171a3aac22b8d0b1561115e0b8827110e22bda138c17100f21d345c6827108ae21a46458371181f28bc7408c0f153531a61908b50981f3aac5978a81064232e47af87f5181d2cbe6848a8288af1d345c6807902e209c45058c6908ae28945138b2f147931a63a68b8d02e22836a118a9c88af527c34493a71c4234246d742719d0209c4aba886908ae278657485d115b1115e16c92fb13c2213c22b8aad15aa2b6c1df83790bb246345fc83ab0f2e1eb432c912f02c20eb222bc5d1293d05c603c874d171a227c679885b10ba18d43188171002e2834634886910ce115c3c687c298d31d345e3889f259e33cc0b88019219a132442e837110b618c45c68c690fea1cec0fe886d10de3b5c5414c6980f21d3444f885b0c6218d49678c690e9a227c42d8631171a4b3c6798171003243346b08871178e01e42188a0d09d6124400b810310ba0dc483c87fd002643cc08e812721ee0edc9bf5079a19a132439d81fd1dad35863a68bc7113e4b3c03c885d06e22e348e78079113e1d345e392cf19e6216c31a863102e2006486684c908f631a4aba925115ae2be456284a320f23584946865d137627fc5268b5d03a61c2a928ca3d1522327457a4a0d82e21d3444f92cf19e6006486684eb09922f1c00b810310ba0dc442d86310c6a01e45c6833f068607d4a8b82b7108221243fe87f525ee1b3c36d801311224a1c50651cfa39e2a1c3758a8aa39f3d7c42691cf1c123c345cb86eb1465473ea44840f2a813826a998a26941b10c47408185023a2834a5e91cf22be49447044a0d9d0228348e7932322bf29ec8af8a90a64738249288f4915e949461df9552a39f43dc6344a0d955a2b9453f8a97077e43da0b8c74d113e216c31a8cf3178e2e3450681711b2a1d3444f92cf19e62e345e3885b0c6a4334506c4f12452021c50641718e9a227c67992cf02e2433287bcde5249931a653f8a87151629f4865929c82e31d3479c889f10ba))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c3a73dc371147a02e45488a5b1d26035473d4e9394b60dc451e80b91d2605c45c68b0f157e38b40c9912718aa2b4a749ca9114b60dc451e8e7b873e22843cc885b15ea18cc0748ad31cdf010408b422d845a09aa716c6ad0193032457a468182b61a0270ac56b0ae21b8a6fec617030231fa6ecc0c30bcd36ee1cc890517a2088c3594d61812e00f41c782029a770e6c3aa88611be6025c3158627158a2bfc57b8d3b15fa219c6a6cb032ae2355a670c4e71a5640dc2c6910e989b3b64603d1cb0e7d2fce59a84ed043a1d2c1d492812372495c6f191b71df12d868b280851d461b7437281550345258633989f121762242492c3951ca5130e45186350985239e2d581930d7922263ef92f48f9351bc9e145458c6240021ecc871150509d63e48a7a815f01e401e80af10e221bc43a8b5d10f102be4b0874d171a02ba04bc74d171a322c1ec8097160602be55889251535025e444886d0e9a2e3401e8c8b015e01e41ec817120b6025c2a2862d2aa21a3c3468b6116322b4c49a8b2717e62aa4a0589d7143635fc2f288e7109e2cdc13a83aa97e70edc0458348977b0ef4a8448e791ce28f4554940b13ae263405e80c3024217944278f7d04ee0eca5b0c3d912c321b43a68b8d007a01e4a014925807a2fe2444cc8b02e2025c3a68b8d007a0f642a2868902e2322c04b92c30e9a2e3401e949d07b3322c01e807910e221bc5ae88791605025e057874d007a05c45c6809715b22ab46858a2a827f534455c40978e9a2e340b8803d027e47c43a68b8d00f205c401e905b191602bc1ec862d111217b405c809710f922264448871158a128c57c4889a4c6128c9d8447f955209c64388b02827f322c3a6803d02e22e341ec813f15662fe454e817100f22c1401e8270827f1d345c6803d015e04fc5138fe1155904fe3a68b8d00f205c401e8c8b015e04fc23f87c99a16288a23fc74d171a01e40b8803d1916416c05783d90c0218dc35b819314562fe451286ff08fe492c10e8bdd00be10bc8f98d368dff088c354cc4d06cd11fe4e280b9087d0f6651e8b0f1a162afa09fc60106a2301c09f8a3d08fe2afa09fc3510c0204fc7108daf10f228ac86b85d10dfe388a09fc6011462278468440af8e9a416c645803d02e201e45c686270d5202bc5598a85160a28c45878ae9081e03a41bd88790f2e2c243fa8740815f1d3482d8627191600f40b88b8d015e3aac9618689155e2fe44388a98815f1aa482d86270e9a322c01e8171171a47c405780c9911228f2057c74d171a05c401e905b10ba189c35489bd009202bc03c832d28be1adc35a887d10f204fc2ad83d9019229ea1eccbf9032628945198d7510de5342064c96101920e9c1ec46a98f9202be0b880af15ee1d345c680af156205c401e905b0c4e02bc2cfceab0d6e064c51742ab8b3e2bda067d427156502be82d874d191600f40b88079171a02bc06787fb0ffa1fd415580190d52004a444cabf08fe2a42354c9c90c4e26f44e280b90be221c45b5941519c235d48ff42ab937a189c4e492571dc2088c4658bf31a260d1a067c9c90c4e26f4067873b0e723fb45de84f1068e02141a588711a9a17c432640cf8c4e006439c873b091a13ac06786a9139252cc2f8887111a61932067c9c90c4e020c1138b6b0be252ca057d05b0c4e26f43a680af28960f1c8ba40af80f21d346458171171a1fd43ec89bd208a14cca5980b910e22d8201ec17100f21d345c6864f015e31241c78c8b019e26f431388891392249404282ab10e221b45b58533007a1f645b08d991f4d00f639d87390446124401e4b61a3fe33845b0934a99c328f452d8b0f157e33845694b6b9bf647a45fd42ab815e0e3c03c80cf11122724492874d137a322c0b88b8d16d631342178223007a271406b88731e721fd46e284910f161dd44ee82ab068d2dae1c7890517f6088c06f89c5017228bc5588dd914992496057838f00f2033c44489c90e9a3124313810120d60dac3fd822326a600f2444c0af0f931d349dd40cf82e202bc1c78c8b2ae221c43a68c4900f22e34a3187c9019e184c3508e9306d51f263a681710c9e02bc1c78c8b2ae221c45c682bf28c601e4326886d078e1f241b582232462005cac2806520c51f261c780790e9a1acc996822302fe2412359c9c5016248c2067c38f18d6372c4828bfb0446548400b8e6e815f05c403c874d171a02bc1cd8bb11916033c313957110e2559c0b880af0736322c3a68bb1019e189c0eb957110e252141908b8d1d0218b40248a3d161e2afc1bd8193157e36ec6fe844683af4b8c54840cf815e0e6c64580790e9a2e340678a7b15222a0c4388a79231a21b486540cf8e9a2e340b88d61019e1acc3e481ab03ad1f264388a2e8d6721c4573447fa58636ba067c74d171a05c4057839b1916358406793311416194caaa40cf8e9a36e41cd8c8b00f22e34a1080490192033c5198a3d144a463451787971f71033e0678325953206ae3448dae819f0dec6648f3b15e903265138aaf15261a2407490e91d3207f426481ab0e7902be32780c90d6601e43a68b8d019e416c1b88325015e28f452d8abf152211fc6318dab227a035406b8e35224e31b48228c39198a1f24581447f8326103c57a80e9088e046411c835a815f1d345c681711c2a02bc7558a8315ce28bc6d78ab0815f193c06480cf064a) (ReplayFast.packedGroup 6 0x1edc421856310de1e2c4ee8f80933308743a88f80845b1d9c8ad8049045a09a24cac7fd0ff6003a4c7c6e30dc2171431c498389ca3a2a3bfd5751d561dfc6d6832d10a238849d386e92b4a01648768911181d25be5168a4b15862b548f68aea854f0a9c188494b871e1dfa49fc62f1f61105619088111026168470b841521be2cda49dc4f308760c7600b9272839f1f045f041438382089a084c1cf00020c7419a8143021124ce9408bf3043a2cd45af817f06d524c61ca876128c524ae01980351162268a488c74d0eaa066247ec05b150523ee6868ba70a09209e53d915f1d0211023b4c3990cdb228c43246618ebe26c425d9411228214c436a90268c3f29541ca8a8a863f18ac9d241bb9562417c5264163912a209c95c4149a7c62b82076c399177502fe2b985f6812b0e3c1a44059946a2bb456e8a891f122c1a01fc62709ce1d4c6cb80399d4631ea017ca8b21062a1a016ce1115b5003e007938c803718bc84d4013854e0992008c30d0ed237a2007c0110026003c4c1802d012a34dc0178fe720d644a42078011001e004c30f801b007e21d401c8fd706f2016405f8c4d03761f7c060c2071acd02fe02c8d37005e3f9c835912910ea00e47eb893b1332004400780130c3e006c3a3875f0376357449f405990ea00e47eb802d012a004400780130c3e006c858896f1a0900e60178fe7005a187c0098011001e00e41cd90230ec21d54a02402f9b62003c00880130c3e00bc4388199125500be05f9129218e00b404a840f127645e44cc402d805e00b44a588a310b624ec4cc802f005a252c4518011001e004c30f801b007e43444b79201073a0e4c7eb9129218e016449f93f90376541c6ad8911278602a6436945480b3004c008800f1d821d7c0dd8d23126500be016894b0022004c007803f0c6218d402c8859005e541c3aa92311ab501660098011001e495c017c02d129618c47ab402d82c624fc008800f0026187c00d802f03761f7c00780110026058c49f802f005a06ea017c75324ad00b60b1893f0d5a1c84017893b1332187c0088013001e00fc01c884b0ba22654488863318f61d7c499802d029219b2017c93b133212a4390868902c624fc008800f0026187c00d88fd11f600bc69b80591f321824076872716b6263c5c08fe70cc224cc77f8cdd118e3aec428892b01522f2c1b7836b168e3f5c2118371190e075404a831f0182431a330c6ad0c3e0044009800f007e00e43af8c7b0c663d5a076c93f0d5a24ec4cc861f0022004c007803f007223ec0178d3700b21ba437a94b70ebe31ec31990c7132a3424076898f17023f9a0b1c93b1332004400780130c3e006c0b188890375058e008800f0026058c498875524ad058e49d89990d120044009800f02c600fca83861f003625bc008800f0026187c00d89330b5623f447d829d1dfe204480986b5216219820b1c011001e004c30f801b007e541c49985ab1276266447e88fb005e1744251868912de438c7578f431eee444c0b1493b8022003c009803f1c6a33144ea8ed71a2e541c3aa923112753b5e0088013001e38d482149d593aa004400780131c6a21648214d178022004c0078e351ead33160088013001e345c4ea90c70022004c0078e35132a34dc02c8b811fce0314315894b0c5a24fc1c98395012a3f5c62bc19318ad27560098ed68c3f004c008800f13aa38d430f49d58022004c007803f0072275449f8ef91296406404a8cc5225226640d590c68c3f275449f80110026003c01f80391df234dc02c8b7b0c5a016c353861e93ab431c0088013001e00fc80494b723ae06ec4ea8e3513323314894906327f23f5a804ccc52252003c008801313aa38d44cc90c720c63f5ca1590090375418e3b389d52032025466291290356252c44f863110ca0e6c8d08fe6a08736c40088013001e00fc02c873f00b5406602c80130022003c01c8bc91fae331489490191fce0e6404b90430eca1d6449f893320c6266471a9230a0c750ac0dd5043a0322e347f34bc98ece2f2280cd18f203140de3198194a033331489480110026003c495841913aa38d44cc9179218d331666288a117420ebc3a68f571a6e01641c98c351702002c9b34cc59a6e01645c08fe70022004c007803f11fa00e447d802f012a431c4ea9019113e3be4318915b127e216c7eb87591266075481b886b1f92331281bcd3700b210d41b75019a18e02544a58193001e00440098d3700b22e047f383812032260a71ac6271c6940661b7840524d9402601f80590e9a1cfa4eac0110026003c01f8f570e9a275277cc6351df13df61b991a29307459c4c14f5780b636c277cc76521353b5e00780111c6939ee2eb8f568c7f17dc31f84929c5b3df442f46b98736025a22bc6b91606016c4389235228a1ae45818871246a016c5878a3d15ca38b452d8457165622b47b28b9315a624d480c46b995223b5c77c90090e9a416c35c8e7b0bf1402652d8abf147a103c587904b16553b5e76b876f873644443b74fe18eb21a0c8e084829f7321bc5934f7d90c21d9c4564ef9a0824efa777c5fb1d2715c46d546b9961e38b43138861147a193c55f8e931df2011c1cf8c630bf601e42b884c11b2e34ac342859d0d713a4e3a683af07363bbc1d78e931ebf18c40644ef98e9a39ec1cd83af1ddf2f1c76bc27124693a4e6148e2d113e)) (q (ReplayFast.packedGroup 6 0x1f0438c82af0e2e224c31889731122073c42e825908be07cc87080192535058e3e0875911262124420816301060b8416f88690e2e1c640e4886b039e217442d837114322f1c31886cf2536224400b83b702020dbc75b833514d1058e3e088930eb23924420884910ce1c5c0e7885b1016146c50c86310d9e058a305ca190c161c6289fc62d0ea6139c80f85991bf944a694890669a07020c68149178eb6245a605c369181605cc27451279086119c41f511994aa1e5c52850f792e60fc61f8916a9b8337048a950bf920a42fc5c04cbf8ce632fa603cc070e7143ce1be8b4e913b227444850df8d12299a322d53b009218dc4518c94892f125ca3986450c9932561cd81ef2a9209ac1598c94a18b218442e862b115932560f790c4807300e430c4c7b8c5a1d7c69584e7192a163463d50bd803242f286ac8e7152906761a2819c9b9b12cc0334c8b8ec233ca631c39924152dd61f78b69106605441a447f980b62c0a125c7591e8255b4614855f0a36143450c883f0e7e092c15787f903e5058e63188930eb2217442d87c10e2e1c6443588911b9a2dd425f8163091a09349344c6391261d6442e885b0f821c5c5d08c8b17de3f9c50c8c6308be319c448460b8c164336157830e9a6b48fc00b80b11a6a50c20e7c1cf0f823464449875910b61c8c8428a190c160c3a842c89912e6438444885c32109431e068807c8f9b1f34aa550b18a164a62645c74d0f821c644498ba1171a0ebc6e88bc70abe1ff40a1842482c71d343e087190e2e224c2af8bc702e2322c1cf842504464ef40f9848d056a0abc9db889102c6212284dc0b3069141e644b8e58a0c7123462645cbaafa13842e5858d1db13bc63da8ef0a0bf1d840538e530e361484024431188e611e41698310a0b31d7c612504392121e2a3bdc77b0bed408e2ca8181001d40663a89013871a518a804c63116f93fb631991c0819b218442f87651159027e08c811b013e0332212c3a90e7e3b849ba84248ff3006400a8fed0e661c623fbc7f70ff2003a7f3c63717253f5e3ab839510ba21847ccc63511591f863f0935d10213dce5a08ab09eaf13bc9868ff0886b0214043843486274be41894e9190e23aaa3d2c0970ed630b4925821d230a05fc0f5843522360b849aa873c8463231c3d282309b3f1d543b0863100b61d9c43393f7158a2bec6a6cd6b15f135165678ad315920bdc5654d1195fe353457c4cbb9be6012247fca69190628ba46dc6311b6217e47d480d381a601f245ac05b15f5223e18c88fe8f131a3c82c45478e2e1e341c794e703de150c8a98c49259e040403e862b0c4e185402d8493110614cc3c48af700b62bec2a38cc125d653cc3be8ade8a8f4db459386f10ef9150e1c79153010605fc9bb4247845e1d1c12388590c4e28c4020854315660e146188d0d039235ec8ef454394621d1c117880d08c62a148ef837d048a072472a809b1539118e42c862701ca1d1c02d8853263a35eca46915300fa07c43898615092613a42318905243e11da274d47b0349118e211925b0852150c29c922d10e6421468842478e8e08bc45a8cbb0732308c1238a850a8e07f41b5836708c6496c1a3834903d21c4ca2984e91d1218622a3c74707324c7458388b528c21cb438884c9111e07a4389948d00fa124c2a386190a861a9a447cd7b1d224bfa123cb0720920cb437e8a03137e081c4478d21109a091c17582f1146201041be82450842236c0ee4247960e091c1be8a30848f081c1238041146132ee45a8747160e08bc4068ab305ea351454291df06f232ec6904d459566309c1c78a311b3e07246a283469dff2294a524ed790da46f43c54ea3889e49126c9d23d0106364a0efc4bb2411004e0ef80132889149e27084ad0a4d3a3e89f8b2c850b003c110828510020b8a71ac2211d1e1cea70bc4ed1c23186434d8dfc84ff019413f914b076937f630e8dfd0c3136c68e392369b5b003c34e861b02e61b7a6b3c5f923d647926aec7190e2e07c425e80669ab7035c33a85f89a773a3ca0b88070b2e186269bc7dd146d345e9868c7e974f21b43aa8bd7114601fc5d387bd0eaa1e0c39c84c915ae2be457b8d3b235a2b9a5d3cd17174e0e5c1a38f73056e1f5a68bcba700fe1e341f68f7f10da1d545eb845124960edc4518d171a762be268bd5751d56337643d8cc5947a2bd46848a908497096c1254c53a4de1ce4a67910e981f1cec1d48806974f21a45808b5f8eaa2f2a03fc397010215cc2b4856f0aea4cf403f83ef068e078403e94b509260124275926f16be55cc0078ba70b222f2e44b8bd6974f22740cf916908e52d7e3aa8c528f0f1f74594407f810215cc2ba933d1ada0e5c03f821703c2071c4ea87cf0f0e46ec81749d58ea20c34131407f80fe02042b98d6d0ad20e5c03e94b513aa0d140248b5b16be1d4486a4b5b872e1d549ed8bd680ff02042b98d6d072e0d241a380d503c201f45ad87510eaa2d7a03ec07d00fd2d6e1cb834703c20d2406a80810ae635b42ba8569296a124c2fb8049099213ac9379573001e2d6c3e78ba70c624eec4368eab275a2b9a5d3c0810ae635b41cb8569296a15d42fb834901aa0d1c0f0849324de0124ab984eb001e2d6c5afd02f0f9d2d6e1cb8097276618ea040c3971d364874a4c407f810201fc00749d5872e0d24225913b0ae617f23dbc7f500ca) (ReplayFast.packedGroup 6 0x16405b8ed922062cd489f804910ce3254a0b81f716ce072443481ce83ef3614042910e816f016409b8761063e139c2768b67039207bc05b84ef1ae601246c98371072a067475b8f6903ee21a475b8d2714d107de5118a21128e28920ced335152d02de27381370ec213b45b381ef03924a1403e821d04360934923958d224a394c07c886910d6221c44288831d02414c1f184bf00c6037454d80b7033a04749d08a64839f2b5c0ceca2f14d2223c54141638e9a227c3158171073e21920a8cabf155a147c559405982c601643a68151033a21ac4338da9039e2a8475d8a6e839f21a41f88893039e2e6c41886270c623aac02c874d10d6219c0b18da9033a05443b281f714c63aec54a41f7855613d40fb8c7d15d513d663e8a98855731f453341f78dd23aea0cec3f1039e0e4c4498b9b10d201643b3816310660fbc5ba889119b219fc155917b238a06720e7c3f1039e21a444981f70d9e309c3138ad683ef21ac4348a9b039e21a456b84f510d201643b3816303ee2be45268ab11d5a29a20fbc89307e2054443480590e9a1d9c0b1838f184e27243188867217e3aac0fe8dc1038233641db81f718fa2cba0fbca53146a2adc0fb8b069067224c02c876502c6252a418c1cf20dd20761b492a706cd19fe36990f68cf719dc1f944f590d201643b28ac4839f21a402c8765158a13d40e7886910d601643a68afb0ece128c2ee816d071e19e66bd81c9174913d643480590ece058c57c8a4d14d247b4517415182a20fc602c88690e9a1d9c435816c82a301643a6886902a21d94562816315f21d9c1f88a69071e35ec0e48f6b15ad0fc643480590eca2b140b18af90ece293442581d516ee21a40a88ad685570194030867f113506766278b75033a307a0a8c0590eca058c44982ab12c22e6c0a88c4f07de19e20a8c86912c20aac4498b9b0c4e219c1c9886b00b21d943a6876702c620745768aef29f20544215836703fa4c0a0a8c96105560e4c005889300b21d343b384f50cf60fcc1f8889b0bfa2244033883302a10fc66e9897f07e119ee3e3867b112217f485d8015273120762eb85d915f22b14526897114d228bc4dd89ff15362bec0ea8f1289eb0aac4b0800b11260e4c681800f10d22e6c31386a3109601643b2874d02c617bc822881d11220fcc258856b09ea166c3ec8ae7158a2ecc57d481d90621f1c40e90670b35258644982ab00b21d943a68c730c4e309c5b9848301f603f46fc867313e225848d98f2e9bf30aac63986271126058c02c8767184e21ac42f8371109e212c0218a5f153e39f47924c7391260aac435886900b21d343b381630d9e0e3c61389c910ce18c485f81fd1b823de40e08cd9076e29345178a9b03ee2bda597caed19262bba367c86b10d201643b3816315f229345348a9b1d5a2ac228dc0e714210aae44980590eca1d340b1876710d60aac434851b0d9e219c313885f06e22cbc2648c73151227f45454c7395f63a044278b4f13fa2952597c6190c3a39dc0c091d10bf51b3e5578a8114962bb44d08a98855721a402c87650e9a1d9c0b188930556146c3678a6712970e6461183ef069219e62f886788d9f01643b2874d02c6189c6d0959a8a37212c5628a4d150639c457d42ab90ce21a402c87650e9a058c196959b150621a402c87650e9a1d9c1558a4b15da363c57742ab958a293451793f915f5073e0b1907c80b3224c434886b10ba216c1b880590c4e18c40e78bef22b636e41558e632b4d0aae7408a9915d228b45338f75155d073e434889310b60164313863110ba073c1c783990555073e449885b00b218c4435886922d50166449885d10d621a402c838f1b7235840b6ca4d145e2a6c54194ff15f50166449885b02da18ac02c885d10d621a40b186cf0a360e4c0e7451b95f2252c5628a4d14d228bc28d8c72929729945568a491d5a2a5a367cbef22b628bc7408a6915ee2ac47ba8a9a82db1b3c434889310ba0dc4435816d17de456c75b8e8114d228647f5894b15aa2a640628f2092972a0c8078a9a82db1b3c02c889310ba0dc443381631bf205b45108a2b1466287c51486eb21f905b60b1805910d21b3c4b7889310ba0dc4435816d12960e4c75b8ac5201e2cbc543496f92de299a597ca5d148247b453f494b82c621ac449885d06e20164367816d12962b245318ac127ae2aaa4a5c16310d22be43679167112621741b886cf02c60164435816d22ca252c7568a64929721a436791ed14d105b652f8a97153e290c0b68a948d9f21a4aba80591126216c31b885d10ce21ac0b1838f02e236e476d8da919722a6454f8a43152a50ac55040599126216c42e886710d621a40b1862d0df655d475586cf071e36e46b0894b00b22cbc5128a2306424ffa597d575165e4d12367c8930df621ac434816322d61bec42d862d17de456c367516b80862a6a8b4c0850106202a8b3ca1f1492292c7758a3ea2cb289c53091ed15593e46558840915353d7605b807c9433554c549477f9f2229b2367c77f14d1146e18d8a9723da289201dc0f70075073e75b81cf04972b5c5348af9145e436452641cf94ba2a1c5208f5d18e629fa0b1c7591126216c28d81630eb21f0438c82af0e2e1254449886910ce21ac0e7885d04b207cc30580190726117c448864f0bde319c316824b2aea179454b8a7f25d632e228dc1630eb2))) (q (q (ReplayFast.packedGroup 6 0x36c02480f9072a08747ec8bc519f6067615781f881f33adc0e780f914be1dfc5338f4914b903e67408eb7033a03e40e7caad15aa28ac5cb8a7e81f33adc07c8257140a28dc5148a33145a34f437587970946174419840f994f63ccc50c40db90d20094016805b10e20374058c63516fd00b6012805b10e221a406d802d01f23f5c99c80b1033903e601680db10d24ce4012887101f2075c1808361039e0af21b0d4a3152d0c0655a918d153d0af6512918d144d073e71f84a3039d075e84e8a60839f323c4798a9881f34ce458c94bd15ca24d4382402d81b600b400b801510d24ce4012805b0eaa21c40e7862b0d2a03d461092dd009203e4007821b25f209940fc806500c2152c9ef864f10f22c6457289351c55073e434887101bb52b491a40db805a016c3aa839d01b60a540eb81cf01ba09ac8fd8049001e1a8480f40dd873a0054012805b0eaa07e403080dd1be60124ab99075001d0a564518bf083af0e74012805b0eaa21c4434946303ad073e016802500b61d5434f84ef203e4b7492f81ce81b70e7418080db114611b422d802d004a016c3aa887110d2562c0eb91051be6556c0e7910f001e18540978184839f21a484f805b10e213bc1e392e70c9a193c1b0419da97a287455440db97e2016a016c87100b60a5401691bb03fa009475b886901b628f4548941d1c0e29da06dc87101b6016c0e7819d052a1d544349339004a02c44518bee805b016c06d81cf033a0a5443880251d6e21a499c8755005a440c10d92f909c20124134826506e20e740e48e811ed24e549b08b412a8500b602d8755005a21c4a048807010a2cec96884c726b2193214ac05b0eaa4e1461980850106201a0e7c0190eaa49bc4a391030e7e08740e7419d90d2036c02d80250eaa21c414a84e10c6e427c4f8819d14110a5639f821d03af28240ce94bd15ca2aa472f8a76833b4ce49278977078a330453540db80b621a499c80250eaa21c403e952b042e2d8c39d880705aa49ac04180db033a139c0808de31412075c1ce8c9683af3adca8f8a0b246a4b2ca9f419d90d2016c3aa952b042e1cec40382d50fb200944388049213e09a49dd839d033a0fc465e93630c963b9a06dc05b00fa085c3aa80db0c562e24610804901fe0e5413440db80b61d5403e952b10e20af408084c31bc63a049ca80b1a9464e4c54c402580b61d5435c91450736009405880db261a556c88786370a32138483f807c81b7009406d886900b61ae43aa8cf3016222b41cd887103ae193491f82950032518c1a4844b076e15c46298a0881b7016c35c8755113600b403180db0529075e01280b303ae0a564a5807c83af02cc01280b100b61d541cd86b910e221a400c94630692234c1db8085141249bc88740b18736016c8a2875519e61ae443888690d8a18d436888a3009241fc03e802d057e1932016c53d113500961cd805b228a1d5467986b910e221a400b80250d8a18d436888a30c560afc32683c709e2443a012c05b12fe0054597896b016230b435c887110d200b40128aa5153e2aa4a428d56805b21a454881d7151635d4543402580b625fc00a8b2f12d602c461682950392027443486b907361c8401684fb1be6382c01294bd0a49009699c950110f24cc477386eb0fba2d9495195290e1609dc4f085d1004a2474515909713d900b6434909f267253bc43c8cc1005a4c52597c86900b61ae43aa8cf3115a4ce41cd8871076e11449258a091be621ec84f4a09a67228249d39361297a2876548852585b232e214ac97f00b645143aa8cf310d21ae499c839b10e24b1c1a583b70172055c1ff806711462d6c02485251be6148414a8a0990f64b0a14acbbf0f9e282429985770c9e53b49b086b715ca28f414a8af494134d8450487dd164d25fe1cd805b228a1d5467986b910d201940f592c7243a0ac4456826b0c6a0122325d0830c95258623c847102ea25fa016c02d12c100be546802f14f927c61ca910493935304552496195c24b2487a881092970e6c599489b9136512cac2494789da1ce244dc593100e5354041938887f3055c15a834507f1224e3158ae69067372457e48318e42298451f8f8f081e03023edc76125051db654b8a25152a290c8f68a9e8d9f02140cf869d23b919fe3b68abe8a3f147c51394391441147e28f83830702291228fca61070a28fa26fc1991449117655f8a3d152229dc58794df15510fc64548b2b164e287458742f3945e2b5c5348a8308ba2932155c3f105e6219c15542f38032005c6f9862d09be0e5430c861d03023802155c137016e016c56b8059026e1d8418f9079016e016c1f88afb08f62bf41558a2f158a2bfc4b889bb13fe2ac457b85ab11ce194432a87db0de230741798b4909a6321c48f8f35036a1552155c761026e016405b805b0c0a2bf457d82ab14d228bc0628aff158a17a43ed85ab092a1c5c3c6881087e304dc05b805b15f604dc02c80b700b62bfc1f8886703fa04dc05b805b16922bf21f8c137016e016c83c8761063e147c1f88af68a3f01641ca8df3009209a491e82d31ffa46e403e43f1826e02dc02d8a8320f202dc1f8886b026e016c5588a69145e064c8838a9a89eb43b47998a6087e33f541cd8cba87c7016c56b42ab826e1d8418f80b700b62bda0fbc217171102de43580b6839f505c40380851b0902de83c8761026e) (ReplayFast.packedGroup 6 0x3c9a115c1c10455234e32785f69137531458a488b90e22a92414c3cf0669161663c8f7d0c9e16123f0c01909da31323cdc75309ce391a325c07707524c34325477ba4b210ac39f8d170c970d9492045cd87da11ba2dcc18300ed14963a9802c8a2321b406d450b83923f6227fc13706c111b602d886128de1f244d8846d10e22dcc96f44f590e20022236c05b10c251bc2fb91ef10d2217c2368759115a0fac0f88346898f036c3b8446d80b61f2422d889f0ee1119e31980cc827f1c8402d813f0c4e18cc07b94f8827f21a4390805b0fb2036c116846707360e5422b872123120dc43f4813f291249b455c44679b1a036a22dc0250c62036c225c76716f904c606d876701b20094434936d0fd204c458386310a8a227c00680b922b6219455b8a8907363df48c4413181b21fa43ec80db004a1ab41168131156d08b63b3839d001a22841868633045a021c6df413181b21fa4434936d259a1e5c5a0952d14dd03de06c813110d24b349b68da90fd21fc43f980f72312112c51b40f781b204c426a87e901b61d9c6d4839b009228dc1d78ab903562a2c17c872b03fa42fc5c0890501ee3672225c4d50d1238cc8158ccf0c1a039c62f432f8f2e36a45d989f314c64e74815832f19fd0c4e58d8acd17662bba17ec6272221036e06c802510d21f3c17e876b037221a49e189932672036c18984f91b2244f2189d3391b524fdc6a28bb319362c7217ec869004a4ce406c82fd07360e7486183132786125495083f190e2222a189c86901b20bf41ca839b21860e740128361115a2e3c1f842fd90d2009406c831313260d8427c82fd01b621843198d4508962c544448b1088974fdc6b588712941036e4348993267236a406d43f190d213e44c992b70d1235149b083d50b5e0c64412837701d22e7449582cb1d323afc95783d189a2404217ec86901b2009418982fd240e0fc443292cf0c660f421f8c2fd240e21a4012831306c21f3c06c88ad176250841e88cd903d60d2404091ef0be6035403e853d1c8237ec5b58e83186a4ee21e8c0490f9e01cc0f591ef07a24cf42fe8ca900fa019c29e8e411d06173443892970c990f462f9834886270094318886085fb21a401282fd2786125418992a086c3189c3cc833190c20c761ce88ac85fb0bf4189c869076e4ce443d42fd90d203644c993391b52009406dcb1910d217745958b2126da2c9c65587e129a620442d589ec81b30094434875501b618cc318804901b21ae4679839b20fe4ce43e788ad2ae60bf413581c903d647bc18983450bfa12548ce831d0e1a4b12189cd8b03d601f41a48301a3de035c2f980671676173472042fd88ce2ebc6074257978a116c92540d9804a036c31980490c4e1d5406c839d01ba08743aa802501b6189c319804901b20e7406e81fd075e095c13581c910d24ce4318863306260c04319831d05fa488a18ecac919fe2b3217ec63105fa1f7467f8c9b16090bf63138631161228dc5778a8b05fa0672189d339163252f43834257804a036c31387550c66012406c839d01ba07f443483af26720b9412b8b27290e2caa12bc869267218c4319830104ae0bf4184ca3106ee2a1217ec63305fa0ddc51b8a29194a28e2180ca731f1a298c64d8a6a84af18c42ee8257161225d4501879b1609095e3138869267218cc12b82fd951629f46528a8c84af0c641aa88b1083221c494940dd99f6560206cc02501b618cc02486310c4e1d5443480dd19f603e412b885701b20bf406c804904ca0c24064830123de075c770873f091a17f443880b9260e5054a548877115d0c0643894a309fe297a17ec259057b34740fc806511a9036667d8049057a09940fc806101923b8439f8017091a03642fe864f19850af618982fd181d095e3aa958d039e22b207cc755072a03e206ec0db004a07f410e80dd03af13d45118a5d070229ea0e7c26904ce33ec18481f881bb21a406e8a91219629740d4cb4114f50376313863101ba04bc18c9163144e2abc0cec0e9116104be2078a6081bb0d5418c8a611442299c0d58a6a81b7036c012875510b644141ca839d06e2451443480dd08ae22b43fd812f033a06a439f81cf1dc106a60fe88711d023adc1aa90cb2ac504be06d875510b621a4882839d01ba22b4414812f04aa1cdc297412f8eaa009406d885b10d244141ce80dd115a20ac1ca845706e2451439f887107a217dc2fc8511017221c413281c91d6e0ce49fe40dd81b600943aa885b220a0e541ce837110d245142a293c30cc6227c05c8ff5286a193499c8871261a505c34c86951a2e3a0475b821b05aa4dd4288826503920ce40eb939481b700948828395073a0dc443491450eaa216c06e80db04ae003c016873b0e7207f410b825309c201f409781a90cc61a643bd41a990b621a422b88ad0352142c421878d10e23a046a39562835301f409785f70bf63984a2981a910e21904218818484af139439e82550a5e16e42dd88ac81bb00940ce80db01b906768828395228a1d5408a86950cc6136a06ec0250eaa44141ca839d10d2451406e84570e72067404284f1039f4dd418e419d801e4c341e3887107a24c4206ec5452786198c7fa90450c9a50249868699279d036e10d91ba805b44fc6174025805a0ebc438805b004a036c016875510d22f1c06e40f99fb206745e240db804a016c3aa887110d2)) (q (ReplayFast.packedGroup 6 0x72461842bb85020aec0e382d1062928765508323067a18c441a8aa5143a1f7c44a84cd271d287619e83230c62380442d48358eb22df219ecda3064620d419e838f143a1d646028c48943b20d46d1838f06462a845528a9b10da2874313846c9c5712d4715433d9526133419e8aa5154220d454e87df21310cf652f8835152a2a742668a4300b22aa494a8e470c4e289419e8a989c8f0164554929514be13345218a9306fe20d454a8a9d144a01040c9833d15322dcc7e78482867b2a4c0c9837f12ba27ac4d386890d6e196432b86870886104c19e4e2b81f6120a41ac4cd064618cca0884bb0ebe011c298852d0b1237b441a8c429bdb2e2c6214da3899a0c8c5508da3154a37b47158e5f1c8e18cc4d884bb0ebe45048024e479526290c53c8379040e391a72fcda3154a13345218e2b152629e41bc8ded1542081c19186310cc2391e54a8a2500823432715cded064638ac3188e010ed138ae1918ded073226c46d18aa515422a7471586271bf138ae1918ded073237fa6f6c32316ee37b454e8aa1099a290c6d18aa5144a2a546fc85ab0c4e34945b94ded954213345218a7914be37b45498a250646228ca088a9527f22a643cc8e018f922a6a6e5c4c90e5d368e2668a4314f2368c4508a9306f23a0455082070646351c31391551fc2037c1ad4da386461d6455084cd148629e43cc8a99144a4fe4a088a94899b13341cd8a5f1b962a6409b8aa9073a4a546d18a25152629e47408b6c9b97368c266839b1d6e28941ce8a93172e29e2266cda314f20c8c3b08e0117ca2a6426688a1113e2a4c6e58a9c899b0c8c3b08be5153238044d88a951542368c53c895d13d62a947158a9d11462a4c2668a249c570c8c4d88601154a37e45504e019bee0c8a6d1c323124a0e5490b8c058c622a743138a990d122a8454a84d51c82146e3068c050e5d0cf61c08b4124da46a42088b4c86470cf453c8da315323804ab48323153a18c444f851b0ece00344328a93144a0e6c8d08a5e8a3738041918a9d113e55a4318833d14f2368c5508a43040e38ac3b2851b10ca3a041b88d469c572a8454f833d14f2368c54c86e91ce22a5228dc89f0eca21941b88a79040e1da494988b114bd0c8e19e8da3153e3804ab4851b152a38ac5218aa114f243fc1038a9912ba27ac512929306fa0c8c1ac4e2b8c6629e454c800d1526372e0d58a248a37368c54c8689067a29e45508a9f0dd225744f584d50d6218347ed94e2867b368c54c8a9f1c022a84ab486e912ba27ac19e800b075e40dc54e8a43144a2a54344804109aa1ac466680ab8c0e183460180ab0a350cf66d18a991c0201645548aa12ad22a7c374895d13d6269c549833d0c6218cc54e8a25152a012434484d50d62181c3068fdb180602ac06f80e703fa28445c08a4314be1d9c1ca903a867b380402c8e47113e38ac54d822f1c0255a46d18e47113e0164554833d071e31241288d3398d6372c40e433d95262a7c1178a5f26564a541bf90891a660cf2723c05915262aa454f8c2722b6297c52190930f2e39065518e3f90da2a6a6d1cda3153538ae5218e07872a38b223ec62700b244441d7876703ae2f1c23e4da3aad22a7c700805915522a84374886d15461e5c9d48da32279380655093cd1b810c961928a249bff2a6c6fdc86d08d937e63568a1c9bdb0dfc18c840f169d372627786189b832aa46dfc869153536760b991d08d9318b460980471eca34ac3a984e700721b247f74d93844600ea6c8cd9b10f1062e347818a9b1b1d2cabf91969b173dfc6ae4d858c46308434a866325de4c426b0c6252381349e2b987d29a3b12bca5a4d1780fe4252661c4e70c52384265ec18124a932ee01d8c9782463d72639c39128c51b062e485891bd90bfe33891c70d7e1b0417f4c53961e16ac59547e39a5e1f8a118c38525c9014602882308f4b485c3d24463a1a6118a266c37b0999313e43a94ac854b0bdc1524c3b803256aa294c8750a51080e35c820287834fcc1e044c7898e001a3edc0190fb52e9e35c8ba6826719ccaaf40d58d72358203ec0d500f904a6094807c8247048c03e412d825a01f207dc0fb00f9027604e807c802f005c0994015802a04ca07fc01501fd040600a810082070054081414995ba05246ff4c2f93822b92068c0d110da1eec3c6886f1cba2c0a616caff15f62b144448ae6983f29a40cc8a9a983b21b40688a6910da1ed45d7c199175d2fbe5268bbf969e2bea5d7c86f153504be0978a5c971f2c3c55f819314792e2664d8d0515552dde3af8fec96d719d446d4b659cd2289c522837d14f51c460f481c68a8f1b7c42b86e281a321bc7bf80d121d603444368f7f0f761ed42a3838f2ad61c4431888ad10b9151e3c68b65073607bc82f40d18f7621b47bf87bd0f6a1e343028b6b0e22451c42e871516ee4874451834901a2151c867957110f12dde3028b6b10ba22b44598b7583922bfc5268a2f156230c45624b6b87322d9657d8aff149a2ac43ef8d0492ef11e44bb847296c723cc6608a6496b72a7453588f3161d2d261d48d92965f1f7c9618b2e96674b0c590950d165f2bd45698ef31765287654a8a9d11122a62505c2eb102504ae095807c9413539c8638348940b078ca2444df89be28824f6c629187525fe35692be92ef0b4c916496b80fe55224a5c86d15fd247618c86e906ea) (ReplayFast.packedGroup 6 0x217c3138a99012e2a545528a9d0b56042c4b34887864626f454a8097154a221454e85ab0216221c52191450c4e2572443c885144a107c19189bd152a025c5528a9d0b56042c443889706ba1d1c50ecbe512bb259c54c4887953a2a4c740904a86bb042c1ae48858646025c085863117b2217c44a835c883f0c8c1c78097154a107c24a88850be6309c5ec8a9f12ba33644438aa919421bac720495d883e22142f98c49143a0adc4ae4a1d883e22142f98c4901ae019c2b9895d83722a6a442c323071e26f40248a25083e025c1a4834b056a2214318895d0eaa54ec9258bc504ae446a4aeca95154a2a742d584951e86290a442c38f06960d2415a89bd228a2f640fa801904123a4c260441f86460e3c4de8a95012e2a94085841f0c62189c54e855d95321a2468f44db871e0d9c5c0817f236908261c782230411107e191838f012e042c6138bd90bee22141aecd9115510a069e191c710e6079414081c684130d9c5c081a782fe0402085c1a702162a5c318820906ba0c8c6248747153e2dfc552864f0bee1254602435d8646042c54b81a70c6208244f88a43083e0d72268cf7106dd107e191810b152e069c318820913e22dfc55288951726219ca8e435d82162a5c0d3820900160c8c3188b7f154a08bc54d886d15461f749c74209834e042c54b8a79041222544518aa915260d7452f8f7d0172151454d435d834e082444a832302162a5c3188b7f06ba356c20f87471b1651cc6c28872883f0c8c0858a97034e0d7432783d1227a41146c28a9a87a318c45bf86c886bb0c8c0858a97034e18c48a28a430412228c5498b7f154a0d743308a9f1e0239021aeca79034e08244518a930646042c54b8631228a290c1bc8a95144a4a4c0208a9b06ba4002104ca790646042c54b81a70c622dfc327855f10b6217c54a875506e2290c1048a2504ba4a4c02085f906bb02e408b425d8c62434489e8d5b210e15ac360420982162a5c0d3863106462e4c52f885b0eaa4cac6e0832302162a5c0d3863110b61d54521885f06e22e4c54f8b7f0d5a25744f58d9b211a0f540a388e10aba22ea0d3c10b152e0c8c1048aa5007a069c1ae862704b90d760d38a7904122a9402c8aa902162a5c191803d14be1d34327885b0bf2228405c8f7d1525097654c8a7914be016455483230e9a18cc51291a115260ebc12e8aa3143a3e0212ec32304ba2874212425d9486297c08f8a9e834f08245528a9b064600f43a6810b152e193c0d3862709b61a8479f89951f81069e0858a9704122a94191874d269e2a4c54e803d14be193c9dd8a43034e17f42fb80b90c66289462b8a94834f0c8c1048aa50e9a042c54b934f0c9e00f402c8a9b277621b41fd835d204e109411183d1096a17cc12e812b02ba069c7ae425d896a12f4813874d27764d3c3e888c100ce182c15788571bae475c12e903287a30c8c0858a9704122a943a6934f1526193c54e9027007a4eec54a8a5f148617e405c8c5714490d7655492952499082654e835d0412195c6e04325953a0c8c3aa84ff06490d7632c8dc0866718cc76042099b8208241998a9306ba290c406810b152e193c1918633137a409c2fb8399153e366c24a88bb14bd0d7654a8a9d15364c3cab0420986662a4c0858a9706460e743aa8bf1137a012454d820918e20874a8d420986461d541ce89bd224a2aa454a880d09fe2a645128a9d12ba27ac4d38a79252608243ee9560841316ac3448fdb0c1a1824268884f0bb20f444649011116e107c104835c87a31ea47c2887a859729e49498a99153a1a24512895d13d6269c52f8eb706ee0b2c30688bd07a128760fe95868667042c54b8333152a26a621c880d0c660c8c3a9885b1b7e22b2266c1c103e50cce0858a97153a16ac4068323144a064c199875509fe2a641edc6890d750cce2d5895d13d6290c6be838500820bd40c9811b186226a48d4833310ee0f6a085c5dd02161ab46df9484821717741918a9d021613343a98635189245143b48a7916ca3a0454d88b915324bec9498b451a8d133654e84cd11460c8c08583991a9605c45528a9b10da5442266ca9506462a740858171154a2a4c266862b228a290c6d18a1d153d368e191810b153a2a540b88aa5094630166558e40899b0c8c54e810b02e2177426691450eaa19142888a9a899b2a545498323153a042c0b88aa51486133450ec747144a142e1c2804111f63c1461844cd95262a7c521810b1532177497d84a306462a7451284cd02e22a944f589a70bd205140208c31199a3d0c2d381d2899b02f42f4410b8bba0c8c52f810b0e8e1d543a9876c8217297c54e832302162a64315831f1c2e2a6c34a8c2125ba037c5f48a93099a29e47408c98899b0c8c07d80fd04464cb49dd873b0fb249549c7410b899a042c54988a31742297c51280c514f203a452f8377152a0c8c5f88e6f1485042e2668dc1144a10e4024939314be0c8c50e850b0215133619184cd15262a86451855e899b0c8c31a93a515522a6c45c8a99099a28947f18a1d94be323c085849503921c6c99548b989ce50ea266ca5f1d6e22e2191c3232ad10cf60e4888e86470c8c5508da3067a002c1c98fb3153a26c45528df90c4e37fa19ec323143a034419e875f18850cf6191833d0c6220d45528a93099a290c50e80d1152a30143668a9a980b07246188a24862b)))) (q (q (q (ReplayFast.packedGroup 6 0x32d454a401b803639945a48d9b18e22a7200dce651692366c54e801b113e0d6428a83952b19145654c84fb10ea2a546508d010ed9006e7328a97003613163fd898280372a5c00d8bdd15361454732874f098a138463f8b491b36311c54f8aa30086042c217836907262a54a1788f103262a6435d86330b3a149a623c0471df12d2643a9456825b04b41da44c5952e21d42629457153e39946cd8a9d1b7e2d2408544c58a2a011c732878d10ea171462e9457188e18d444f8359001e42840bb9291098931767328515008e21d4a2b85c50c6a227c1ac8c5c803721d428a8e650f1a006c270804728ae366c54e8c71188e18d42e2889f06b2408c62ed0a118ba1b72638c875153e36fc158cd010215006e5ee88750a2a39943a7878d19d631c40b9817f030200ec023873f06c6380400d8b5d28ae26f46be401b8e9e3be42e2801b12c622942558473131e212451282b107c23352700c8751cca380477c94569c0321d47328b5d28ae119c6be4c719cca26547454bdd9cca1d3c2738ceb17ba03f46384bdd90ea139c30e862d28ad145673288750f1a14541ca94568a2b08748f9874f1bce2f740bf800f132a0b4c17c944f0a2a210a6ffc6a10d3e003a6fcc8411c92202a6dfcdbf22013726588879716353706313921508f936fe73283af152a3e0ca174d9b871e025a681ce651b361d346814d9b90ea366c1284da3a1a60e6454d80271ce22a5a6cdc8751cca18c400691190016432c5888d8f162536463388daa9afb016c06a8871004a3506021810a980b22944ca90ab1809340e73288a5168a2a54681855f152d340e54c8e6502e22a7443a84fb1be232841658d0190e22d72650d015223131c64ca894701f5315e452869b0d3a30164ca800f060a21025a4c87110ea2d724eac1e113a92a7e54f8b04954b1e7c3cb8bc29547180434492a5153f1e5c5844a9b95de1e5c5754a9995be1e5c56d4a97959a1e5c5644a5f885210ac0074a438bba094602d8b5c80ab2a6488c8a95070a50bc54b90cb15322a5488c8383153a515c1b893390f1a07d4128806507d6015454d42519532446454a945726720e0c54b90cb11422e841b88ecb153a1e340fa89052716297c521917b1a060f741288d7a953b3ffc53641f5885210ac007842311423b2c0fa938a95332a5c865837126721e3452d8a3d07060e1453b8abf28ae025c4508c271532496c215842303eb2a6c0fa8cd921de4bfc6bd844d0b6e17c42f9931b0aed07d60fa917b17020404313805b10e52a6e450809700ca0fac18592ff19a60794274915300161aca54cca3d14b60e1455f933928ae22841c18a7706e22a641f5912a95332a5c8658a5b147a515c1c18a7717f6241499c8385157e22849678c2706e2025c52f8a4322f6340c1ee918504a3189c40e825116b92a5e54b8a5b06fa28f254bd11906fa2a5252fc00b2555290e52f9119152a0df474b8a4328ad2a5651b87971465297e52d8a3d06fa515c8658a43920a45ec66c4a25914a4874239847103420c2c03341c587ba2fac1c58423186a0d9c00a83b505ae0714154823e802b28940bc8014944b02d40bc8016943b188c6e449a98ae21302499c8950abd22163a98d411d8119b61ca893282170b2c552810b1b7e2aa454d886d1abe2a8a2aec3930cd90cf63168f6509ce228c01c8047064b0e7488243239cae31ec1ce804685970b2c1928a9285970cf4191874d05962a5c5c688a1001a297c4328b9326560e4c512888f14f10cf6165833d0c5a4bec0858a25152e0c8c3a6832515262e346418a5e883f22847f3433d944a2a541928a9305962a5c191874d171a297c062810b0bda35fc24a8a9f1f661c6c19e8a78864b0164554810b064610e405793068597042c20f8a5f05962a4c19280590ab90d663188b7e864b0b2c5498323064a1d1c1ac8a9d2b2222121accaa506b2011c191832505962a4c512810b0d5a2f9c86a435986460c943a382cb152628944d480590556564454c8a9d035629e490b821d25020e540248b48864b0b2c20f83251552297c549810b2ac90c9619183590eaa0b2c5498a25026e2a64ac88a9d035629e41ca835900b20c8c3aa82cb1526563444a832528c629e21acc41f2656290c1ac89a985962a4c442c41f14be042c2aed56515510d6651282cb15260c8c02c8aa518622a543a98633274a26a2165cdbf02160c8c1ac8747110a2a945a28a9d05960e744de8be50aba2a52165c885154a0c8c1ac8747168a2a74085804717ce2a5416585ab072628725f3c7470c6612ec296853109ca37b25a2c63117cd0b2e442835915522a545528a9d0b562894521804106461d1c20f82cb110f189c7ab94fd1bf9221619183590e8e107c52f88a11f6640dc1d78ecb0f3229e4212837125260d760fe88b086b3107c52f8aa906462a7c1ae8aa50e9a22841d7885d269e1e64521837114f23adc949835903fa3e0408f8aa286bb20341ae47bf839240f220fcdbf0646107c0b88aa5110a0e64549839b14862aa4443874712ba1e345a287bf1a022a8a5a2c8850732107c19181711552221c3a3895d12ce1c6c25e8e3f0fa5259e318834303e21c548e385fe92bb1c646ae81f103d22daa443c10b298d107e44283991526450420f8a790646221c5528059015e2aa2443ca25153a042c191880d03562a6401f90d4910b22144438323137a) (ReplayFast.packedGroup 6 0x5489e90a909820d0c03e856b04ff38d46d640158c56385c5d8886106e2312444a8d5b21a2193c33186bf0ce2471c5b784c101be00542fd807d23a610cc13f8e81050207f41a9850f050a0d6c713450f91362caa1a9d4c7157d0a161ad915f0881085644a862b1ab6012442a828524e217ec9e185f716de471c00a83530a2a08543b88a1d09da1cd4007850f00fa10b41404215a87a386410c821526dd0d4e9e1862b1ab62dbc00a80df238e225486891d30866143c3b8882527b2042c2d783530cfd143e8e3889509da1cd403e827f05010a1644a862b21a21254833848d00ca19c42b585732152045403e89b90d361a7430b84f320d61d5439a8317050a21bc287933903921c34845428588620a1443949b98c56356c8688b6f137242e260cd3f7149a2ac417a924315f92ede4378afc976b0bdc57d4b6182164c2c0cc8862906329845378a5d1dba20c254fc067238e1b742b585f6953b0b849f34a9b833e003a2e4cc6f0b912a669708a2106fa297254bc425152e021c0418221279e541c2468f1c952f3c0c2124a95aa7642f4603495b945e031456b4863a18629b453987a113c6267c4aa94a31ca2256c53a804311463b045108a63152a218c5324a958c9e0e9c89e90451b0a39724e8c86d1f19256e53687a113a229d2431cc752286218c4ad49d18c4e18ac5b18a6a919f18ac46748f18ab2042c98590a70f4206644aa899f13c6299c02194a3119e002c31a8a651442298c469c5d10946450c38285e910c702f4864472b8eaa30ca24cc19914c10cbe5368bb118924cda0e7cd9b072a08740e742cd839a4d3c9c59037075e1d343138da925ae0b345298a55148e339452542cd839a4d3c3a68da905960b3458d87071a6221ec0e48cdb14e10b360e6934f0e9a4e2c313800b206e0e4c166919f023e29ba166c393059a3dec8cf811f14cd0b363f48ac71586467c19741cd85962a1c54582cd039a0d643188a89001a011c3f4849914fa318477c4499839a18c40068a410e562a0462e84988e570d647bd8a88845b12549e18a82839b22840e6874d17e22f5c24c8a40839b2a2445086eb039a29043b3800d045a1e6431987d915022ecc53e41cd95121cac0e68a7c8e5718cc43183990933047c52e42cd950e2a2c37582cb059a1cac1cf8a4111e202bc54481cd14fa18cc3828879092a234a0e6ca850dd6268c4f38a430e0a333c43c8a8128fe126432c81cd0bb231f2478c04706b21bac478876514fa2744521c70510f2125479649d195124b5454048f186b22a2444f879915021fa44fe8bc109923be453e472b859a29ec165839b06272d0452e42cd950e2a2c37582cb0e561d9c16688610c4e18cc1898a808f2f227c3188864859b0b2c54382cd0e5729045458a7b2126467c52e431394fa2a246728a8a859b036454142cb952a0b3454b8e6510ea515c3b2872b153218cc3cb889f16ba0c4c43a94571cca1cac54c8797113e2a7c0fa942f16ba432c4388d4905950c4e90b83128f2f21d4a2b8e65059a2a5c3198c1884bf1d942e286351092219412f8b608e5721d4a2b801b1485145634e8bb6859b21d402a9456827f1cac166872480ab21d402a8b5c81ef189c1c78b7280ab1e3473280f71536006c02d813f00a90c4e624825180860ac209fcbc7022b06e49e14055822a03dc54d801b00b6189c27d81f5285e21d454f8e072232015409f8515090504fe43a81f501ee2a6c00d805b0c4e0454703805522322a7ca1785fb01722a540c98c54822b006c02d80f7153613ec732813f08b6045209fc1f510ea361c865898301ee2a6c00d805b0c4e36a488c8055040e32bc5da835a822b1d9c17e811481ef07d4a178983003636a443a84d501ee432c5ae8caf2232116c54f81ab152903de43a8b5d04a22a7c34480f7153a0e3c4c184d5003636a460d8a950a36283c5898bb30d6204fc88c80ab00823332128c0f7153a006c7328875113e309c318825081ef23c44c1860109f6006c6d48875188e1e5c4e88a9f062603dc5ae49d191e221d422d8b5c91e3260c88c88f1006a2a544e892d51625311e4c1801b1b524b345d949d183ea50bc60d879703aa283c7e448f18036260c26a8da90e5507d64c1887528ae23c462381f5153a31c454b8ca10c4e18c454d8a9f09aa36fc0858cb521960e4c21189d106d132d64c18c71152e21d4a2b8c471942189c54d8049152a07d454e8e6527f2387c88c81fd1791328663881f510ea515c6238e651142006c3c68ca115361e645b981b916b9328643a94571cca22845cd90cb001a44646388a9713064fe454a4c7190ea515c62390371cc907d6623887528ae39941cc81f5152e18cc43141f5952a260c732887528ae311c62e8a9b09aa23c40fa8e99219531763138da083eb21d4a2b8399188e23c473288a113061e348ad8c2703ea0da431380df204a2a6a623c87528ae006c1284bdd898637c2478c87528ae006c12888751cca515c4c1801b1b522f7454f8d03001618c4865800d223224744784bdd90ea515c73288a100361e343448b5d153636cc3cc862703722d266d08b729547229418685c522e5260e00d8dc891e3368c54e42b190e2042a00dc87528ae0ac443a801b219610644788a9f152a21d4a2b8e6502e22a743a6801b219645e45e38a9a91e321d473294571b7e02bc54e476d8d361a74007451581be)) (q (ReplayFast.packedGroup 6 0x2c8c4dc87e50fce4fdc3a38b270eaa25dc5668a0f1302272c3e781b926721ab478588790c9e3b9c89e8aef0bee1a2442c88531a6e3db47b0887b076e1aec808818705220c424e8c63121a126e657f87dd15f925de3a993f692871bac383811f039233647c649038c620454430489b871e467a3f0c7470fc120be3ec93f709da3b6240dc3c512852016085887d11520edc9fa93c48d9f016c33685cd882a173424f46bd8e8e1c5a2e6c62710e2042c31588750c5a21f443c83b70f1a21b445493c52672173404a846322a21c5a24fcaff0c4e2b5c20a8d5f15fa18b451786cf149a2bfc56285ab1e861b3c20a862b0c5a28bc57f8ac50b561af40c788e7156221d43138d11137629340898495093e2014534886f19060e0c50a8b790215201620a846322d91b3e3158b0b1bba19f620a88788b9b0e4c2e6808501fa4d5a2e6c39300ae13a42e68a5f241e003a2e6c39310e2021c34f84ef0c42461491685cd24f2164c32680b31b020fb404a45cd872621c46dd85cd0e8e51cc9e044158c4e18b43158875105e4c5440d8ee70f221f7420a867d1a5a21c40858805149e341455983930c9e010c313862b00ae21d431694ef10f61d1ca3983b72ab60d24059864c882b201469688710216436c97186cf0ca6197432d8a31140625d44df8a4f06fa10547c98b4a903718ac313881a905f189c3158d2d00ae00f412888059a5a21c408580572b164b8c20c8805105e0ebc1e086531f3920be43a8d2d100a4c5440d8d2d10e2042c43a8ee70f222d8c5ad481b90da34b2402c6050e5f21b401246cf9a5a21c4085805700860354367467d8c56189c69680572b1619f432986270c5634b402b862d1b361b3e57092c910da3b9c87a8dc68cfb0944696461787de25dc1a3441186fe0ba42089108820f042c18d832d157628e41b881991a7a0e54546959f020e441a294c6270e8e1d7c5b942c5869607c45ff83488533204440d8299058a386a000c0cb00023b7a287c4bb0ebe18cc298852d0b1237b2280c4d51d310d4e55786850d122acc438886915760d4c9678c49071e18c431a86d1155a0afc326886d28e654521a9c871152629ec1a98aad0ba2289c64e843381d20fd6264917121d10d4e53d8689156621c45498631228a289c5b2828a85ff3c7438d87170382207c6b9427d9ba60fd46e981f1069a374c0f8867d0f9617d438e4163aa1e2902097ca7514ba298476e827d05fe299c0978a6913a2058c12842ff9442297453080e914d221c467a810a84fb09f402d8a6884fb28fc52e8a6f073e298476e827d05fe18cc53688610eca4f4c53942ff94ba28fc5308edd073e09f45378a2114c64fe4533862716e6218442f8771105e06e4534427d94de081c51089b114c601049fc8a6717ca1d646868a72825f28fc52e812f14e20bfc264827d14de081c397427d825e0bfc5388a2114c228fc13e84e714e6298c7808a6d065f1d1c285412f873e28840978a61147e0cbc13e8a73209629ac3158bd910be29b4a6c889529c90cbe52e8a611dba04bc51f8a6f14ba081c1aa886f1d6d0bfe51f8a5d14e20bfc6c78a6e85ff29c41cf8a61147e09f45398f0114da395c3a38c4d0fc22f946ca8b6684fb0e7c5108a5d14c23b74097805902c6416c53b8a6b0c4e064c53280430ca6042c43885b084c3012407f808508761d1c5ec839f042e004a12ec1ed04c90226315801504c2022435f86710cea2dbc7f883c3204217ea044c01504c2225445180490c5644f485480b91fea097424684c100c60194718840318b2514c2418deb248e09f43aa89f12262086c0eb933904ca446c04483b502163adca518a771e422afa13ed13d04ba123485480150982018c62c945304c218ac610889516c244f424a827c84bb005485480b9227a12541308895114618ac7f7861d050a1a6c34e8157001e474412e88611bfa0e54861882505fe2c64595930b19563ee217fc67f065e14a443782fe865f20145a18b2310de156212ec0b910aa09743aa8ce72186209417fc10b063619fc1dc8381066d09767fa877120061404400926b076a38e499c825d0215098631582611fde187434e82ff043247446c842ff84c23fbc34e869b001e18ac3cc885f002a233c1ca8771050219d433982850bf612548018801268d0a166a88c5928610a06315913d215246cc37392910d810986315885f0f3200541408261119e0e5428a8771236613bc39a91dd001e185c1b7842d02160a14894913c850b19cc9be908b1d0a1e8412e42818c5641a2130c62b10be1e6400a8261092a12348a89067120636d403192910ad61d5408a908708c222445b0827d90de4ce496d8af884c318ac42f8799002a2dcc9e185f71cc21d54277873109da19c48e3867318b20e7c2a494530d9e2dbc00782ff021621cc13e878b0f1a4c2c12ec8f310c5005631580150f32217c12e8c27073619c48e386730ee2086483384ed0e6a17ec03e834328f20a0210cc62b1fde187434e8215a3a250b426085fa802b18ac6ad8049002a3fbc30e869b0d3a1afc938800f215247441c78c49042a1dc4112920f153a1d0a10ac21924760b4c13081eb03c2019c25880fa802b225431590d1042a31245d88015050a193c1a9886f0c5622545d890d1065a4ce41978da914863b1a1a9c10b27ba2fe433f4285a27a240c85440158c5608544308e1709de) (ReplayFast.packedGroup 6 0x4b4c57f95751d562ac468294f4845721ac3af87cd10ce07a4146905907ee431c9fa8095062e254c218822b2aea3aac5738a831a1228ba115c0470ebe18b401c8c7b09c608ac40182e3001e283e8ab8c96939326443594101873210ac4e491b5020127261cc836b22a626440e0863319b211446114101820254824dcc759133b1f446ae49818e9a3e0217dc2c10f561eb446488cd120e0bec1e780bb21ba22da4bbc86d1d55259e78d8424928734e4085493d8f7a3dfc90e88f9a18e4fd2462c193070a0462417c39911591fbe3138d59169108563138ff10c3a060410a47dd90de042a3d4c8a300851dee20481991e2a28fa375c89f0df51b2e31a88348d8b193c81345cf80b630622e6c8a31cb110fea0889b1115a0e741ffc0470a1d0f5607380e31671069644b839907de11c423c8175133a06921e8c72b178a0b54a2343018726228c42e42dd8726475491c84e114be483c1b383691b26003a148c63324f908461c28041032616ac08d8f4311ce04c605c8cb2820f513457e407580ea02d44628b2a816b041c87a8075016a3e340988a8d0d9628e440d810a826301d405a8b2327ee1f643658559250204c457f40b580ea4fdc3ec80b5042235cc0fe82911ec21b2c51c8a8d06f647849b442918fb24fdc14882111ae602d4083950307323034a7391e3044e020c97c82dd09d211bc1db9364842301d405a8211020e3d8c365827f96461bac4e442119ec6041c87a807527ee1b2495a84a316461bac43a933a816b4fdc1488c49016a562c2e640b585224fdc3ec873900ea041c57880b510ea4ce45918f630dd60a4462490f5099246b4585863518ea4ad205ac291071e041c43a93f70fb23b648a481f1042202d424687171186453c04a86cb07fd02d61488875071e08448628c49259e22b431a86d10d8a4fdc3ec8ed929ce51cc278827f016a2fea13fc6cb086902d605a864d137108469fb87d905223f041c794e718924b3c08390f500ea540c606821104fe4fd42288bd101f600ec03d863684ff02e4a298bd10ef610fc5784211a7ee1f6476c882f09c218da083c87500ea4fdc14887d9020e3d845a2821115e24afc13f839907a22a3410490eb06023b648a48d5d03e2132438a893d0c1a17f406f807d09d64d5a180c07504fe4fdc1088291020e3d845a2839907a22a3410489bd00922f5c12b8a5710c221d459187cf26723d8c93a894300fa25dc1f5830110e50f4603a8a3915e24afc9fb82910fb2383c74c427f80ea0a449fb8a391646041c7b08b4504222bc495f8f8d04fe2a341e887d907aa132430680df15fe30d42ac928102610f5603a8b2327ee0a443ec873d1db208747b1811f14ad09fe3ec837704fd0f4651c87d906e20e4c546827f81d222c460a860c84230a440838f61168a303403a8b231472284c4c289cf17ca0dc41c98399151a3e3418c84210fdd041e43a807527ee0a443ec8439020e3e34108886110b622b41ea8af1128e0f446ad80891db225746d884ef12ce359c32385c90bea09fc03e43d580ea041c7c68291042231245468a3901d226e44388291042201d40838f8d18922a34430837106833ba40854211820e3e3421c887500ea28e414886270c622bc460688ad03564b3c5464107887221d403a8291042218c457f88ad10e2041c42e4211887201d414888610d96041a03ac7dd27ee0a441ea8b090682173c03a8a55228a18d4315864501b626e203ac29127ee1f741ea8b090b9e540c7b0834121ea34dc50789cb0fca1f9c39083850f520d4462486350c564ad457780410ba2466417a807511f208423d4c2910fba0f5458485cf2a063d8454588c5164e3234365810a8b9f0d0487a87dd07aa2c2469b88c5164e3e3457e887102164f5487d8f610b9e4ce447945cf914639642e746cb90e226e21a0c2910fba0f54584863110c20dc45a28f61118a2c9c365838f0736522452a82f508820d046e146cb85221f741ea8b090c6221845a28f611a6e3e343ee88c5164e0f3c9fb82910fb22d049b0878d207e35cc38c92b5049a07246188a5487ab1f744628b270f523e3469b86ad0fca1f9c36594b1031621f44c083d707aa1e9c62f498191e62a4a365c7a91f1a34dc3ee88c5164e1b2c52a8047070626047b189cd15270d0408549818fba295435693f70fb23b645f384c9256a3c2c73a46cb8f523e3469b86cb1ec21ab43ee88c5164e283c4c089cb0fca1f9c9fb8291073a13fc4de8aef256a1a2445e90108f5334dc3658f610fba4fdc14887d915261ea452a8afd01b635b476c81ef091a345c5b34a9385221b2c7b0839910c21ab43ee88c50c5a18cc57790f52962530a3d4cd37256a010454942f185e21ea466b4a938fba3c2c95a829127ee1f6450ace0f0a0d1b2e35687dd118a0a4421c88ad142a29543658f8d259e522482546cb8fba285452a88c50d962c9a50ac8c50d5a10e445687dd164e4fdc148822f2a763e3488590f50f32217457781ab0c3d231643489b8911723143844291852221a457e829110d23c6242ccc0b0c2e10ac274429185221f744dc8859111525de08f8cff14e6072472a485985221f749fb87550e8e3d8ca339339074e15648c692d915750a469fb874713723d8c99c87cf12ee1d545918b2705222c2408a90f5146e21c40858acd094629545078981139601044698aef0d2a3fbc26485048523))) (q (q (ReplayFast.packedGroup 6 0x341c1c080cb0bc2048403789e910a106ce0d781b303b51a065708ef5147106ce63c813b065a0e9c1178559289a08cc037812080072d0463c856108122e5409d831b1fa211141e292f30942008446488dd119a23dc64380a10172193c2ee8dab01960e045bc81af0006076c0d987a1139e525457844a1866e0cec1bf8381004606bc51c88cd16861282222c68113de024404783c508121112340c68113ee285c3b488a10e822de40e4877b13be075450387591f661e644f389fb0516276a3bdc00d0ece0e74186863317f91da650983c51c523a7c4ff474191421da4079915b0e811da6005874193ce0ddc4ed46d590da27fa340c9ff142e1a0406289da8d030f1418d833713b6177402d83831036277cac589e683671c040d94617897618bc2fd461190da03622f4c5f50bde0b122e7c745000d165e3a880068b1b224489b80d70f95128647b81da86a70ad40ab806684570d4c11595710202048c58194c710de4ce4a808d7523610d4e080822b115a048c02d88710ea63d942c68353283d09fe436807484570404091822b0ea6163436484a1162a2bfc438886d04fd1286250807510da12843f2812302021ab427d8ab116062be43d08a4d12e25512289cd15150625043a044a18456048c36481010ea61634218835315622be43d08d0514990d4e2188b6510e2042c740835324320efc8c34431957e28f45488af516063324158422b80b62bfc091805b04550b7617b8b028203546409181010ea6016c0e2957a84572be45da8b02838b0e6444b81a507de185c1a384e9010648b2080c12317960e6469481c500b62094aba822b020224144e48bfa84573aac27c8d090b5d07161cc8d29038a048c5e5822b0ffe0d3c70582dd254a4b0c755947f0f4221c443c810b26621a242cb42dd90da0b721a7ca5f1b750b76ab8957505ba02e49fa83b710fa331216ed5712aea179c56b422b873234a45e587390e7613244c8834f10da02e4aba8eab2ae2181c2f38ad4838b048c5e5822b038a4b0a115d33900ea07144c689d714b62cac5728b2715ea0b645878a3d23321284a978f5a838b4ce41cc950110f2467ca5841238ebe08ac083812308620e6472b94e70a2655d416e850d2ae23aac2e78543038a454c8da80df28a618244028af48b9f3aacab895751606382c6af94711515143631a876885bb041c21883991cae144caba875f29ce08ac0918aa117b20b74ab88eab189a132428693730c0e21e457a45138ebe10c4083839929ce395c115812300b621c45508bd902160b7462684c90a1a4dcc2898a912aae2b92289c5130b9e46b45248a2b284a3fec53f45cf950a165e5278a310adf0c8420c8ff88a27516443c42dd8ebe0e648a481f10b2e55b416e856f0fa510c608384310456048c083851316062a84ab885ce8a2708ac581822b020e144c45195710246173e57e8d5f15fd144e09181070ebe2e841718a69150655d418c88b51dc62bf2218c05b10e210c40854123820e048c3af839929ce144c60e87190e2e07c425c84af243a23e403345138ebe0e64a738bd90a263134270850d127a55b2289c75f073245240f8950317b2165cab682dd0a262e2c3ff8ed88b2f1d7c1cc94e7097212bc90e8067218e0252091c1070b2e048a2e5c86f1a81165e08387dd0863010c3d4855e824721bc0858123058f3adc99041238ebe1ea45d041078246147c11582c7086221c45818a6915fe041c558443182164c2c2188558858f21b4091886f02160a1e0cc8a688247011c115875f0b1a2d94091828700b621c4163810b1d020c5c1a98597201a2a422cbc3bf1c52110417a8a5486a7016c1a98e20862f28e455d8a8d19922bc2143c1230ebe08ac2c68047050e0b1c7e585cf15fd0b1e3af8ce0850f08ac581822b0ebe163457f804702460a1c356807509f60b1c5268ae712e22bf4348879115620bd48368816858f048c115875f0b1a388457e8a4d00ea4922143c75f115a55c458182e32aea3aac18b8e0b1abe2c22091c75f045616340238287024631ec43687dd01920b1cab8957522dd048e3af822b0b1a0a1c5b2886f02461d7c0f4871910da042c3c18d7303fa1842091c75f04561634437810b008e18d42e58287116625244368c4d09c2139c27285e90d020d342cb81f100ce048c00788011ae607f45b286118c222a0a340c343218e3dfc38c4597808e172c5b2834d03e2019c7ae80df020a05cc0ae864f0daa14c424a85971dd22fe453d45e9aaea0edc19f86810e361c64858878d1efe054c2a3868519b9172e2df84b90a61165e9468ae48b1b4b3c7cc8c48850f21bc5b2822b183a1d7c38c871703e207a42e584b900b6011c085828727ba3a043bd858d0f163b5c2c385e88b1b165c2c685e997f214bc31a8d2c8b97016c6c4886f0216172c143878b05be0b842f442878216016c4ee82870bd324145b293dd1d021dec2f48afe8ef7291453d8ef7156d17a61df8a4d05ea26d441345cb9012410a218c49925961dea115c86b04550fde3f5952f16990c5e8f886b70d6a181c2ce84c90a5612542f28c9e85c71d7c5ea422b8456042c021828d8ebe254a115c8690ebe21ac08587cd20b20fdc1158cd90e361c6424a834d068e02e41cc888310b618b4aba85e91df508ae3af87cd20b2018c11584af0e2e1e343af886700ea011c4418bcb12924b3c42d85cb0c5a) (ReplayFast.packedGroup 6 0x2964186875d0bfa17e425a84bd097601246c682f904d637e40f681e3114a019c580863b025603ec7ae451f91e6000481782ca8a3b146c0008b288a370e9c1968875000220349848b00846708cc97944f188e2105ca82449993a6262459c449180022c02184c75d22b906ee3ae830d072209aa087d30d0b7104261d583b102ce3d1a001c39d1ca50006000800311460424087863110be0e740cc4003821e0424000863100062aec47987a10f1a2ad40dd83711ca606620ddc32d16f2072438c87610931043e08480010006043c0dd81b3156906ee00081090006043c44f8631078a0c6c0dd8a45139a0e0c1ba8ec914f506ee44f8631065a456c0eb833701724004558410f8002042431883c50636002c006810f066e02e48008a4d139a2be40d9c6311069043e1968a9914820ddc50f40018212000c1e2810f00022acc45081b3160a06ec6838f9f149e456c18441bb839207543bd8a4e8367043c00180011566228408487591f661e645428a3127062ba2000c10f11e61e3400087591e3e043c00083c510fa193c479878d0212000c18d8d07067602e40d9875906e22f944d8832d0bfa12f40dd851f03ae2abc55589310d122adc129c4d50a3506ee3ac88a111aa0c3407941b3821e00041e2831b0676008437e887d11e61584719880d000611148738fd1083205a44368ab91f662a2a0b4cab11f662a0a000c3c510fa193c47985610f1a38cc087880d0212000c222831b05961ddc0008ab515f225e445090e705423f4419d841901722a1c2fe81b91741000647982cb0eee0f1443e85611c66043c0848003088a40ac0a889711562233445f88a11202237c00081c903aa1dec52640018bba0f1418d8d07067600041bb83831506456c526415191e621b4165413f86ee3ba2087c3c5021e1bf4a1f894b26c1043e1e28003027e2aec0878ab0827f0f1443e88f30ac21e3408485dd088a0c6c09f8975160a2c2c45e80f30ec2526a09fc13f10ea04240a8843f01e61d841b08c2d10da04241e28875087e05a4079876111e61e349d787190392341c1bb92b082d3042443a843f074e0cb41c9816915fe2c742ac876106c24afc57892af10da146c5914169878a0424714816920622bea0b4c875087e03cc3b08361185a21b4566888915dd05461e28168827f0f1409f815102d3520c57c4151878a0e9c479878d065a1d1c38c81c91a0e054451c855927760ddc546415182120f1443a88f30f1a1d1c38c81c91a0e0dc45ed831b0676008421f887d0cb215842ee84451c5222f482b88bf11ae237c000838306ee05449d793bb14a905463a386bd096a3b840a8816190da2a0a0a8c21d02d104fe479878d078a2c143a38719039228c4683838306ee293cac58a8482130f14084813f02a205840d9849b03763f3458541bb960a3ecc8c08a848367042437e8151078a21d428e416182a204fc08483c510ea2b640b086fd0a3905861e288f30f1a016c56d87470e32072468383711a9622844bd4151827e042402d832d114605440b08adb15422fc43a38ba117d22a5a0b0c151027e0cb437e943f15c22f7451581b3070629220a8c13f0212016c0b0943f02a2228c18d83c510ba1d343aa8a391e62295a0b0c13f1146042402d81511a960cb40b0874d0eaa429a0b0c8a31a960f1418d8865146618d440d8f8b1e62012454381c91fb229420a8c3c506360dc41ce839316f20cdc0d981c9018a28cc3a3871b154206ea09fc109000621d419683a702a22ab402d83c5063604fc55d810f9c52043a09fc89f1d960dc463b8a268213000c558813f02c204220ddcb670032418a0d9c3c506360cdc5bc832d139a3caca4b416191462b5c1e2831b145e256c7988337149a0dc4ac6410980060f1418d810915ae2be4558813f114628bc40d8f3115063e54526413f90ea55c469c410995f6000c1e2831b05ee1ba4428957515622b5c57f8109149a003420a8d38821307542f1833a80072d042048c790f1a4bcc136800303661bf4165868104a60f8c5a081b30dfa0b2c43681b30872042437e81ba8213000c1d38767027e4024084413f8ece3702084c003063631e45a0878d08124bcc13681b30dfa0b2c1298b95027615847e88439088a0cb41d38eab15ce042490b93011d6a1354374813f0c1a1ac45dc89bb145e039c5a641099682102497981b30dfa0b2c34083c5115e31e45ca813b0ac20c6c7e88439088a0cb41d394432b4a3efc6d78fab02120582129c43910ea0e9c3a687f51f023ce43c5886d09223b5c1e380650f6e158c168883f061e227c4cc82532ae211f44de84f08d030f1418d8ef50cbf21b451741b38006203463c8409172a04ec5a085610f1a0c6c7e88445078a06cc5ce8b79066e23340e489370f5e1ddc1658f410cbe17742f0805b1dc62bea32fcb41063610247e88c790ac211145ca813b03662e744668b7925e623dc0d781db045e014c49784a198f210245ca813b1682158407986ad0cbd06ce21c832d0a3e31e45a0800303660e041b9880d08122e5409d856125e60c6c7e88445144643e44cb8a2b146625344928937190e3f143d782770ef252520d9c38106e610e41e2831b093606cc51189131462227c7ca41b388720cb428f400398f210245ca813b16821584979831b1fa211141e284a10042028446688c9190e23dc48088dd11ca000c3408b430366)) (q (ReplayFast.packedGroup 6 0xb544fb823513f60aac6f98bc3281a27ca16ac9ef140606744ef8a170eaa13fc4de89db13f601240d583d113cd024616a872a811f06744ef8a170122023c1b8839d072a27bc4f3840f088d0e1e3e083f3197d0d961c6864286771d7461e419d833a285a119c3ef25f9067627e8233142601a4035804d00da012c027819d1d9e06fa119c23313de067419d89e306ca3c3ca5c84950fde0a5a1b2c06900d60134036804b009e06740df876524364d3c4ed92e113f6279c0749324867708cc4f7833b011e024c3b2850d2436280c1ed89fa867701a4035804d00da012c027819d037e08cc4f789f327d2317414b423384660e144ed429780b627fa119c29713c60674117844926e20edc1df840513d608cc00bccd9012a24145fd81c10452150ca2982d7076a21c40a58016857b0e3c8a4426391423b2a121c4ad0bed067650b819d03923dbc026806d009e01ac02580690daa317c1318bc30122024c121874d142601d43c78814848706740e48091011a090c0fe837104c608bc04680930e7e0ea4264850713e626f44ed838306fa0e144f189e7069e27ba131c6d5142e0af41318a12857b285c03c89e306ca0af450b833b06cb01e44f1837106fe352c45089ee8677016450d811300f2278c02c8a1b1ab20a864f78293879e112213dd4e903e5067650b84fd0daa09ec4f1804d00da013c035804b00d2317c046808f05260a5c4f7833b033a0d943a688a10f320a821b2c6d50122024c1b2419d93c60e1c50186d5033a1d343a983a713e5067636a89e3009a01b4027806b009601a462f8293052e27bc1c38a0313f63b144fb833b0122024c4ed819d06ca02340478cb1059906764fd89e3070e280c36a829713de3b144fb89db067608bc38d84bb13e610940fe83a7269e06744f343a7809a01b4027806b009601a462f930f14250e1e026806d009e01ac02580690daa317c149833b0122024c15e8365942601d440b433b8706276a15ec08d011e0d64150c9db0f7227da14bc3cf06fe1122149c06d00d601a4027804b0f1a4134552427b942e1b5413d8a1300b202bc50d427b901a098e03a8bf48467103c4f341139406517c0898689082a27ea0e8c7b503a23f1a0f1c7830e7507463fa886d0f1615948de8f38837727cc318941a835f13b43a18619197a18720c6c69115cd059e2bf86b682cb225442e41458e2e1c6425e81e303da2dac033411190da116a084c0d5019722b4a9d40bb873a22841868767179236e413581c1057902b631488b880df12542ff40218002029447983c510fa158401082a10046146c222831b13a62af420492f3172a06bc09d88cd117e321c49b892d015a214479a806f045e1282056c2a10e021de43d7406f804223cc15083c510fa15842228023119a240446488f5117e23ac18d81db115e09ec056812100de059c11940a58a360004594800110ea029447980210f1a072451d8b01161a042424d8e3315c602ec52c830d01962a3c1c8826b00923edc81794568197008401188f3078a21f42b082a1088a22fc4758de502ca04fa05dc32d045e010a052c0210a36000422283c50636032c0888a3b014a063451d81c903aa2c5c7988ae307060cdc05c861715a202ec71781450a9e34fc43f864f21522c045798fb50bfa12d4ac481bb164a152c38c87d125aa2c7c675812b267e4f3a0ddc7b50d99063600083c506363cc41c1833701722a3c5808ae322460a2c579414595c607540e889d30d5a008c7d68b0111c2448c43f8af31cf6439a052c001147604440658875065a0e9c52c80a5151e0ddc0a240a5914a0e440524145800228ec1e2831b066e031405d8e2f0222032c3568021004611145478de508324bcc149814510fe23841e2831b088a000401080cb022228ec71780bb066e03145718a8f1bca106497981af0526051443f864f0172153c0c688e9084204820c6c9d3004623d445b81db08f61bf48e4414594b20c3445281c90f1a4574551804904ca30ac0af81450f561c6458b414580463e92088c02100020442065c0210002032c088cb010213173c2cb948f162d032e2de88a50042072400083c510ea0c6c19683a71476032c57180c51e62206c19b8a59151e0dc4186826b04c62124024821d09e20d9458089ed0221032e0008a3b0b7a229401081c9078a05145478de506ee04740658109162e273452c830d18a221243c6887f0c9e193458041458392051452c81d5162e032c084c5bd114a0424724871f061612f48e38eff00cd0516452830d072209ac7258049031a2c02084c7c50fa2471c77f40cb8d2e2c02052c30d14be11dc278819f1546003c02482f880430c6c1e2833b0042146c22288f310fa15840a2851f0dfa029406588bf21ce23ac42887790211032e18d83c511e6032c7c5879f0cbe28da065c31b078a0cec4798297076202847e8887d028a341c0008ae3083210240dd80cb11b2242c20e838683771474479878d0a3e00043cf8b25209e0c6c7e88409157a1064547841b078a0cec14b83b1014204740b380a50172341c1b884450706012452c81bb0eba26640f1871705f22c7c25a88510dea1bcc24c8f5d0af2158e01d800e814b147c18d83c5067621f4479851d1a0e146c0008445014a1e7c83b40a5814a178437e81450c9e15843c680b900420dc445f90e711be1ddc065837707020e0c5718a8f157a) (q (ReplayFast.packedGroup 6 0x143431a8b451336267c2ae89b3132e4b846e74015937e06744d580bb138e044c4d78015133e0e644de82351365005600a89b7137e1a240ce89ab006e00d481c89b2846b00544db8689006e40e201ac015136e02ec4e38113135e00d419990370c66225c44289971c3e268a0cec19d134608d44df8997006200cc0c9837b023108d60ce89a30176271c08989af006a00c431a8297133e05c46098e69046a273a14bc0350395067605d89c7022626bc3a9819d052e18d49d28c4913e2275c4cf86eb02462d044e787a113850a5e0ce84390176271c08989af006200cc4df8297133e0e3c4cb88c51336042443587a4852f06744d9803319c6265a0cec0bb138e044c4d78753006200cc90b8633133631244cb899f033a23144df419d822626bc05d89c70dd624cc4e789d7168631e436289c28227044c00a89b7006200dc0ce8689137626fc9e184950a09067600a819d136d08d6686899a8227265c27d80150176271c024823506e2044c3a38bd91a9618dc44f88a313560e141c0899b192a267a089c113138508d64d984fb006200dc15089ab046a0a5c4e142359366005405d89c70e8e08d44cf83992a0618dc5ec42a189f601244d980bb138e10e408989c30e8e08d44cf8079192a273c285899a846b00c40198dce822726cc0188037052d005605d89c7006200dc08989c3002a3d944d782a1046a26ac4cb82d513360e1405d89c7002a00d40188627185234344e742d5846a265c05d89c7002a00c4019953b0eaa562c4cf879903ae373c4d942358176271c00a8bf10176271c00a8f65135e044c4e18031006e266c11a8627054108d600a8113132e308c4cf838318210056839811313ae02ec4e38015139e26ec11a8611133508d645089ab0226270c05d89c7015e267c4dd909310da260a00ac80d13ae02ec4e38235135609644d789bb10da044c4e187a1002a26fc65289ca84b31d4c19e4235901a005421c88ac802b044c4e180bb138e00c401b889f112a228c31589cf13ae26ac3d0825913362d0c11a899f0ea600544d782a193660a5e251850484b302ec4e391451682267a11ac113138600d40188b43133e31247338d0c822702ec4e38747022608d43368393133626ac12c8857052e26fc44f88950a2a38444e789d70c963dc439d836f0fb24954682879113950a5e0898235072626ac05d89c7132e19b44cd80310066231212cc113046a0e4c4d5838f133e02ec4e389970e8e00cc5c987990c5626cc67189be846b26ec4d1811306e200d40198235073221c4a2e423582260dc4495899e822700d401989bb10e2269c08990e91345044e05d89c70226267c03c874717ca26ec5ec86cf0a69044e05d89c70e8e2f944dd887117b218ac4df89b310d2275c32989428177044c4db89d301761c8401a80371a5e1bc437489cb1386034439687d90fbe273c3ac8ef1178e210442e885b04b2182c68c82e30f321c5c38c93cb134a1e2a05dc0bb13a506fe1cb8ba90eba07bc1f688c08377189460440bb8176270c01a8037180502ee0df81bb022626dc05d89cf0eb22f1c021810b10e226ea0dfc113136e1c844dd805b0c4e06fcaae885528de47bc7a2846c837f044c4db8627006a00cc5f28c4906e20e644d195ad135506ee0dd8605133d06ee08989b70e4206ec02d89ba83771d843138be5124a0dc449541139376274c0898721006a00dc0dd81bf222a273a0dfd00900b506ee4df8689033b00cc01b860c822700d401b81131806270a089c9d30eb2273c05dc035006e4452049c8ff15ad02460958f5c811f1fa44fe84850ef902365598b0b149e477c686406da1be29aa035caff00b22c02034cab115ce2a0c517837b0a25013e08580012755013638d848d16cd007e025801f00622d32025c04d0096013c034806b00da06744ef8a17011e06fc8388a1b13fe016c0dd8631011a27cc3b58b3f022602ea046c9ff142e023c02d81bb2786125404889fb00d201ac026806d0096013c0df808d0126135428141bb812208d2089cb7d142d02460478a17033a277c0488a1b026e0a5a048c19d13be285c089839b13c60dc404882a08227024450b819d13be044c0dd8293826e189c71641bb811e0a5c50b41138226285c034806b009a01b4025804f011e06fc0ce89df112a227c3158a1b1426394c17b8bc28227285c0478bdf052d024650b806900d60134036804b009e023c0df819d13be41c450d80910c56173400680bb97860bdc5094091a0e2286c0ce89df142e0e740488a13001a22843168e59009202ea048ca1700d201ac026806d0096013c04781bf033a277c17b8a070226394a047c19d13be285c3aa808f143602444f18bb10226285c0ce89df0122278c35c875517620a4c036806b00d2013c025804d0c6a18c432281bb178502460ce89df142e1d5416a89e7072a27c410e958d064a228c31a889f009233e4048923c864b0a4c11ac9fb046a280a16ac29313f627fc43889eb083245e44ed4293942e06744ef8293140618ac4f889e70eaa2ec44f189ff184221c406f8be91d0232644f74293811e286c50b86ad0226285c0ce89df05260c944f74293811e286c0ce89df142e1d5416a89f11762279c4f1837305250b5621c86ad1436285c0ce89df0c4e27dc084910b13c5023e0ce89df142e1d54036806b00d2013c025804d00b2023c0b291251406) (ReplayFast.packedGroup 6 0x1ac52681bd082340a408541bd831a21ac581418d95063e5452681691562063457f81bd093e2e4c6138afb260a2edc60f41bd95063e540c6883302d206f41c78c271a9630b457b863116ea35ea0deca831f2a063457f8169156229a460f944d176d06360b48ab11f2a1d649678a2f14d2118c57b86eb03662f1c5628ad72aea2b9c8cc913902162b9caba8ad714d205a45588a4d12e22d048bf8bb70822192c0de818d093106f6208864b037a1262231c75910b605a455886ad16821e3430542f395fa2bdc57f807527dd05a621c846315fe05a417986fb11790bce2318aff0eb228bc21c8169110a2bec72c8a4d158a0bcc9fc879915cd118e4428afb1cb229344068833158a0bcc5178463073227445ef8af70d8e2b9a231c4631cb220343968833a822048a396ca691cb229345178383110a2bec3968a83040e2b1417993f90c622b9c5b9848301be22c2396c393001622cc1794463901a221472c8af711062c0c2318a8317362e8424f875f1859118e72c880d15ee29345178885117a30b456282f30f3214a42d58d2485e70bcc44e8afa85e72b145808e59149a1c8451782f317ae308c68c872d21a6118c541837d106622fc085483395ee2c0468c8aff10d621bc4198b02917f0c8420c8bee8e5b0e640728a2f0e4255d457384d52146544c54142f3958a2c0472c8a4d087228bc1798ae709aa4fe4541816907262bfc3ef8c1f23ea07f439642f396023964179810b00862fa43ac8c1e85e72c0472c8a4d05e6233c541820719262eda179cb011cb22bdc435957116060bcc7d9849f17350bce5628a4d150629a41ba8207145e256c17993f90082045c0e48ae701be22fc3428621099221bc4fe8afc917f324c68f8afd1de22bfa45ed41105c62b5c45e8a2e913b2c04442ce590e8e352c5eb8ba106e22a0c5178885113a50441718ad7117b2b9c7558f86913b39643a38bd7174228bc5418a69113a1e6457388b9884a22de0fe8e1e913b39643a38bd71742352c1b8888514d22a0c18c8a2f15ae3f9c3f089e516cd22165348a2f0e8e29345508b4517d22b144ad89411cdd220e4358c1e91034c0c95e44cf899e1c620e8c74503a121fe99984bd01011cce4ee878b0e66448242ccc590bf920be1f9889c904f29f45148ac71a922aaa40dd1b500f9205e8d9817502e60da212dcb21160e28d45298ff3156d08ce02c838f0466225c0d2825b10b120563138bdb105e2e4a268d597090510b67ab8217043641ec007915716dd0f0e5308c3114c50a0e007842d1fea0a14069815705060ed2142c285078613442794809871e07c48a648058c362e045fd861d03063e5a401c631113e309a400c0fb22a51fb603e8543236915c62b8906704291f8e6d5913d0172498424147b188da24dc3d8428d826e016414683fe8f9b01f42fc47b9810e020c9e747b7945a2abc6748ac28f5f2d946de43db87b629823d1c3450bf90f6e52e83db14cd1e5e5188ae9150a03a4ad0478989da3b523c3c61b24660f0a3bdc39d1362012472c872b25763f523bbc85b113e115a3b4c7011fa90976159825c8e87085c67d474180c2514415788c08e5707bc8a2839b1ada17cc1a547018eba1bd61c691e28de7563c97f46d5a27617f2367c0d729b6019a2c0cc39132a3f0400742b78eb63eda10fc4bd0aed084e37887df0e4a160473f4007967e0ab415b8007096a0ae41a6807d10da071c03283470be611ac34c8697001e084c10f869503fa0dc49fb86cf215e351c77e8a88800f4f0c00386468d9f0adc15682b900ca2cfc43684b5069a0d1c03e85f30e2207f423586990d2e003c10f8e81073255da235c6630d9e152c2c380850dba1b7c23591b28d9f198ca0746c580ea1b12366c2cb10f11b163c38b248d030dac0fe91a48cbf21e482a864b8f3e1e74210464392460f24029461797221082308caf703562ac22ffcafb158a135474c8a2e8bd310fc09145e390d6042a163c2c70215009e1cc84c3004e08aa2f0d1a114d10fde1fb8a5a8b9f1d9c1cd879687ef2bd456993f91479012e52982f714a1005600a804b07ed16e6025908e87ab005402583d48533012c14c45978096005446942fb802a012c17d40ab809602aa028c04b00a115fe0258bbc8af3012c3d14565802a012c3c4455d809600547d642e7802a012c1734557802a012c8564231802a012c11841d9809607622a7c0150096220229ac04b2285147e02595468a3b0054665451b80961f8a1e5c01500960f2a063c0150096031a289c01500962dc2286c04b002a462a283c01500961fb2152c04b0549074e00a804b03a5141602590568a070054025901089fb005479a44f180962382256c015116d128600a8b46893700540258b368933012c00a88d0890b012c45f446d80962332029c04b00a5112602588c8888b012c5a544218096321a20ec0150aad106e0258a1087b706ac51043d186fa294c52882f714ad0ec65598689155d0ea62808d6b14650e9e1cc8042867b000451f432595ca52f449a870885ab1d3c66141a786d6069c1b342cfa38e42a2153cb81034e2412150ce8d154d0a5e55a8cff157108d65538b1f162e2a3c3748cb8833b0e5c8f14113859e0a9a05dcedb152100de4348a90802b00544e940359e961b92019c1f10bd21c72018c995245d005605d89c7022626bc3a98031006606744d580150986)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c0c4b88a4d1d621592162c1dd016e011455888a315ee07cc1cc82871cae2b1444b95711142347c57f4287816e0114558889711460774ab88b0311420a1c0808d130ddd0a1e05b80451562228c755889703ba55c457b88a11e2107ce08580b7008a2ac444b88a303ba55c45818d3914d1077605b8045156222840ee8761058a21bc08581f3050d0b1605b80451562228c4508897087e2c0c1798ac483e702dc0228ab111462bdc4508897087e07743a38c2d10aa214c16280d7145e1d845628aff021607cc54186f3100a21cc03287bd097a03f438e913d03d2193c2b38d1f0e661a144828429270107ce526837d117d077605b80451562225c45088a3087e2b1457b8aff1606077442b862715ce30b40f9877b29ce4c3c57e8d8b07da035c04a8941189a0b462648d0e83e702dc0228ab111462bdc4508897087e07743138c2d10ae01245178a6903e655cc168810b12ae21bc5418941181e0ddc1ae42d1816e01145588897051b000458141f3816e0114558889711462bdc450843f16062b1457f8c1f261e2eda0eec0b7008a2ac44518897114210fc5628b03000621841cc8c1f10de0bca0dec6470e2e14c40de8c6f0fa506f638b85310a5a1ef4768418d8fb6012403940c1913e017e5bb8106808b02dc21c804500be293451783850182227c57f818d037a2bec3ef82f5160625c48248d051fee490c84887a715fa11b447b8baf016e227c57f86fd14d207741c78c3111662b120decafb0fbe29345418d15040e354c5f7418d80be293405b80c1113e2bfc5178747031a048c2858ac4831b1d1c05b80c1113e017c21c818d0e3240fc5ba418d818218c45ec874700be293405b889f15fe0bd40228b0308721e340c6839f037a356c6c541bd95fe2bf403a9242831b03043188bd9008a2c0c1c7812d968229a2060c05f008a2c0c21c80b7115a1d6406081bd00f229a417f818d096a35543ac829100f23d044d281d110e604b426782231eae16046d386a4825b01e47a089a503e60ad4157828d085e04b2146c75923ae16046eb41bd818228bc02281bd160629a46aa8afb016e2bdc02281bd00be293421c8043021621bc57e86f10fd222b43ac904f0e2e2b140208bb315ce120c129c0df118906f657d8439016e0114456875915ee064c02f8a4d070a06f45418d150c222b9c313805f149a081c1c289a106b6042c06f886f0c3a372c57e41bd949a0e3c62494e722a6353c06f80410231030621c80b7008a22b43ac8a2f15ee064c02f8a4d070a2c0c56b9571221629a406a81bd04a607a4060838f1a52454c5738eab0bb5094e02f8a4d145e0e1457b8439016e0114456819315ae55c4581910b14d206f40e48ac5008203041c78c1681830114581805f149a0e140c98439018106f63ac805f008a2c0c21c82bd018334542d8405f80be1814534407383de1d841cd826704d60b4464a8d8319b201ca02fc1bd15ae03045628761008a2c0c21c80b7145e01244ad838122163df457b8a83113e0e5457f90c515ce34f489c810b00be511ca9b8afa837b03045628761008a2c0c21c8a2f037a0e5449286f517ca18c45348ae715ee3aac1e78e4f080a3e444378afd1bce094c57d41bd818201240228b03031a29a43958fd4831b28bc54191a10b0a2b9a060c045160628bc0608a690702063454183191efa20a43df895a831b0304534804516060e5490b88b315ae442c57b40c1945e1d84022839b284222cc6948af72ae23aac6854045816e0114060818d0ec20e6c0f781bd111a2ea20dec76103de3d3c57e892715ce01640358ac51cb62bec3958644831b02dc21c886b1f22225457b806b02d329348258a2e818310e402280b7112a01ac1558a4d02d22b14060911315ed05a61558059020e09f48134045816e225457b806b087201141558a4d018205a48898ac482d30aac02c828d020d030602c80c0808b016402280c190ce01d2022c04515f62b9c0608747016e225457b8a2f03564eec54140c1816e225457b805900d610e40604045816e22545348af700b201ac21c87df008a030652682f5205a2b141ff8106808b01ac3ef8ae7016e22547558af70dfa08bc0608a83124a28bc1c0819320ba353c56b895b190a323c08d865112360112060c0b7112a2b9c57b81ab145d02de0b48ab1031a0d4420780b715f603040de82ab1916250464c8a68818302dc57d8a2f031a05a45588b0301822bfc3ac885d093e29a41cd8a4d0bc22b9c30893f90dd62b122f0c0c115fe1d6442e816915620634581849f14d20e6c42d8a2f06f6103c3cc862b082a2b5c4078af6893f28bc8d08f7d15ce1e644ad40c182d22ac458180b715f60634517837b081e1f7c0608a4d191609bc53440b7945e06340b48ab10e8e352c05b8ae703562bdc2af8ac5093e2c0c2f080af0736178c57f449f831a28bc0b48ab1016e2b9c1bd886b0516042a05bc747145e05a455882e3158a127c03580b70bc7142c526449f82d22e4c3158af70e8e1e6456b82e3158a28bc5588b032ae2442c53480af08c7239c57f41bd8e422ac45268379117e178a0c6ca831f2a06345818059037a2bec3a392cf110506f60de8ae715063e540c68b0300b220cc56284d513fa3aca0deca831f2a0634581805910662b140358a4d02d22ac451781bd071e352c5ef83151af506f6534818d16062a0c7ca81691562) (ReplayFast.packedGroup 6 0x146034806b016e2bec0d58051274a18d431581651589014657d8af7025a01a403587df15ee007c56b8ac5145e037455880bd0caa02dc57c86e9045e25c41e58a69073621ac6f9810b2aea30dc42883270652222c0288556825b04b457d41ab8ed62b140c7c06900d6007c56b80b705fe2be20b2cae70fbe3532096c069016e2be418f806a81bb01a4035801f15ae02dc57c839d224a219c3b58afd21062b12034c01f017a55c406e8afb052a2c0c05b8af9025a2bfc3d0801f017a55c406e8afb0eaa2b5c32e865b12e22ac40b28a69228a28bc20a863515ce55d456280492332438c2898f67102607243ec8fd900d10596558812d15fe02dc57c8b43160504b606e8afb0eaa007c05e9571160602dc35c8a69145e04b420a863515ce01240e78df115064684558412d81ba2bec35c8a69003e02f4ab8889f0eaa2c0c4f8800d1506127c55840dd803e02f4ab88b0315ae02dc57c82f715fe1d9c44f8cf3145e29a406280dd15ce1054006886515620e540d540dd803e02f4ab88b03016e2be417b8aff113e1d9c6798a690e42180406e8ac50986097c3c68f7281bb007c56b80bd2ae22c0c05b8af905ee2bfc517889f0ece33cc014ceeb14d1007e51780dd02ca2bec00f839b1b7200a200fc16515f6037400f839522b600a65ef8aff058a2b9a00fc0b714d22be406e8d65158a059457d86e9025a02f4327822f12e22a0c0148aff0b560d6c573801f1e1235c424a8fa706ee0c644a28339031e1c0c14c401f832616ac54183770dd2398c4638f090d0e1aec1768ca702321a2c00f402995060ddc05b8af901ba3594562812d017a01643b383af16061e6455886570cb22b9c4a081931932102c20680290d0e007c08c416581ba04b43aa8bf12b161e641ae8ab081bb0374534839b284201240b2820b0d721d549258257178a0b4ca23420b82ca037453480bd0c9e02dc57c8afb0dd2082c88b81c90bfa1254384420b95f60374534942100920e6c105816505e62b9c26a80b715f20ff43b3956f00fa2d5c26d43fd825a03745349421185a0bce05b8af915f604dc17e95791605059606e8a69284202f4327816505e62b9c1add13d09a236aa179c0dd14d20594541812d28420b4630086ad1d5617fa0b2ca8301ba29a41cd820b025a1d545f28ae712820594581886b112e042c6648ab082cb02dc57c86b915fe1d543d08c9b0fb20b4439c40dd816e0cb41798afb2b162a0c3aa816515ce04b41ad8ab1073a26f402488b701b90bce0b28ae705e62bfc162c12d016e2be41fe8ac50416485c1ce82c485e7059457380b715f204b402c88a116062ac48d083cf1506393c1ca840504160d9c26a8b5682cb04b435680bd0c9e04dc3138dab160602e40b28afb05e62bfc4508ab11c0e06ae7be8a8282cb27c48828a83073a3df4558412d816e2be457b863102ca227c44a88a315fe2c0c55887a105ee2bec8a2812c82cb18c405b8d6510be216c1ce839507361d9c5588a8314d2022418c8b9715cd02f605b8af9017a2b5c0b28d65158a06ac57f83ff0eaa2bec2318af701121272231c3ff0eaa2bec05e8ad702ca359456280b715f206ac57f846315620e745ef849c88c702f456b8165145e359456281ab08c512761fe8ae687ff02f456b8165145e1e6442d885d15ce18c41ce839515ee0b161ad8ab0835702f456b8165145e1d9c1d7915b0f32216c5418ae70c6218420b2c16514d206ac02c88a1058a2c0a0d5c0bd15ae2bfc1438b03112a04dc44b8af715ce2ac451780bd15ae02dc57c81ab15060e5410583fd2b162bea179c0b705ee2be2105cac51a9e37ba0b2c0bd15ae02dc57c839b041604dc17e86271606059457f420b85e602f456b820b0b9e228457b859f1561082e179839b017a2b5c05b8af915fe0ffc318889504150ffe57f80bd15ae50845628af70b563aac35a42f3817a2b5ca108ac507362f7cac68db915ce2bec05b8af907fa2bfa05ec0bd145d082e581816585ee441457d40bd85e629a41cd820b160602f457b889502ca384c42f8d9f112502f61798a6904162c0c435806b073602f48828b5f1562239c562862d0f4a0d76573835b83562a0a05ec2f314d2082c581806b073602dc57c8afb017a2b9c6f98ac5063f51d475940bd817a1ab43008eaa817b2bec1058b0300d602dc57c82f314d20e6c05e8ae71be60bfc56240bd8dd225c42e88cfd19e23d547578583093a02e405e80c301ce0d2c28d81c919dd082e1798a69016e2be41058afb0d7207ca105c2f314d2082c5628c130c5a1774aba839b016e2be43748e2284170bcc53480b715f225c418f8aff075e36e435c8ab1113e2bec57b8d790f5a1ba425281930946062c39485ed0bca02f406185d30842128424c87f30416469218fc0b71aae2be2183c0c515620e041e785e7109e0cda179c0c5016e2be41798d7f15890bfe8418eb285e71dac1798b0305fe0e7489242ff95620bcc581876b09f602dc57c822f12e23214573831f07962bda179cc8515ce37cc1ce82c590fa0f3c5584287816e2be40f9cd5715fd02de0f980b7008a2ac444b88a303ba55c44508aff160621bc6af8afc83e702dc0228ab103e60a1c162826b8732395c45088970ec207bc02492bb04d6029c1838d6d212a2e9c69342c5816e011455888a315ee0b1434681f307320a1c72b8ac511422bfc2d5810b112e)) (q (ReplayFast.packedGroup 6 0x2bba037c68500de3aac34480ab12fe02dc3c887a115de4a943a3886f001102de4bf86891d560ec43428e9100121d543a98a4b1b4a2b0a055ceab0d0a1d3427a406f9d220ec43428eab00121d343aa92bf149e4dac7d1406b9712326c5234069817201ba02ac4e50b7614ba01cc267055e09a200fc0550216007c52680b715f200e40358b0301562ac40348a6903aa0c6c1bf882880d3005c57b801f00722bfc0558ab100aa042c526817115f601a456b880313422a0a034c03915fe005c57b817115f6007c3758ac500d2015405b8af902da0e3c64440ab807201ac57f8069002e2bdc05b8af901562b5c05e8a69073205c40138afb19122b1205ec055021600e4035828c815701ac58180550216005c57b801f149a02dc57c89d1001629a454183c5017900e6406801715ee031c06e803913a202aa06ec0b715f21e843c78f28818f015400f8c1e815728bc02a810b003e293405b8af915623e441c28f0115fa219c06e4039945e015400f880d183e00e406380aa8073203400f8a4d016e2be4080822b00722ac2063c055003e203460f810b002e2bdc52690d3018e2ac47c88895070a037658183bf1e2902ae0558ae6818f015400f880d183e042c00b8af7149a18ac8698c2715622a0c73382f51a0a3a8403a8867160502ae05b8af915ae2b1402a810b12e2165c58188670f8501a602a810b002e2bdc05b8af912e201a40558b03018e27448698a2f15ae009c5738ac501ba2bfc3d08596825b1f9c50540dd816e2be400b8af700d2031c4e88ad70156009c56290d315ce28bc00f8a4d02e2262c57d40c781562c0c02a810b092229a2055c069003e293405b8af900d60fbc4338a6919ee2bf2034c01f149a02dc57c8ab100d200e40354069803e2934558806915060de402a810b06423e441db801715ee0fec78a8aff02e22efa034c3b700aa007c05b806907f602ac0638905056a45ea034c0551f222ac400f8a4d00d201aa055c055086a2ac41db801715ee007c05b83fb269a0e3c063877507f20ad44e2917b00322e042a48a9d0156227c613862b054d02ae05b8af91606007c5268aff0fae1e843c580aa818f2ac402a8f91002e2bdc00f8a4d018e2bfc034c0691e29031e1c78171100635ea05ec1d506320dd419a405590de21ac00b8af7016e2d7402a8a69017a2ac44e880270f8502f602a8a69016e2bf44358b5d1606005c57b801f149a02f457d817115fe02ae03a8d0480ab21ac05b8afd1606007c526811f15f1005e356801f002e042c0218a2f00aa01ac58180170216007c52680ab1fe62ac2055c0b715f201540358b0315fe02bc57d801f149a1ba40148ad70d5a25c481b8c5d158a2b9c755804109aa1ac4015cccd0155005e02a806b16062bfc0148ad7003e031c81b802b14d202bc62e83dd15ce0b445418423002d00ae0148ad700aa2bfc81b8ac5003e29345178041016e2be40358b0312e207541c180dd0dda0914124802b03fa0bec698898115f5037600f8a4d016e2be403580dd1605031e02a806b160602dc57c801f149a2ac40638a6910de2d7484940c780aa01ac5818aff015e2bec5db80bd803e293405b8af90fd2226c6918a8280ab00a456b86ad016e2be4406805516060bdc57d80c7115a0ccc05e40c7803e20340638c1f018e29a405b8af900aa2c0c00f8a4d10de037608f8afc818f02dc57c805516060bdc57d802915ae0e644de80bd958a16ac00f80b715f2015458187a100522b5c3568a4d12e202f47558c9b1d621f941788503145d02f62d580b715f21e8400f8a4d0c4e28bc02088790c9e17dc049c4950a1101560148ad7016e2be402a889710ce21ac57e810b0f1e024c6118ca51a9d024e356801f00850156435805480d30e1451740559f222ac400f816880733c047594029805200e4433806b00b21ab400f8a4d016e2be457e8f01038a2ac201cc0390053015457386ad1d5600a45418f87145d015658185dd0d5a55c40148a83016e2be400f8a4d00aa2ac463c8a6900d2080c57d8d230fd221f457e83bf0fb901a658185dd0d5a55c41434055960617743569571016e2be40f986ad00522c0c2ee95711506007c05b8af924362b14125820315f605b46bc886f00a900a635685dd005201a451780b715f2007c5268093072602f490d8263158a2bec25191ed0cf229a205ec0b71a21024e35685dd00d22c0c517957115620c1c5fc8a6902160e3c05b8af9233e2eda034c03910d6042c1c7806b0d5a01a45588233224901a6517801f149a0146204904a8073016400f8882805302dc57c8ae700522b14251803900d632ac7594039816e2be425190d7160500a657380b715f225c40148afb00720a94581403995f601ac3ef801f149a02dc57c8971007229a41c791330d0100e63ef80c680531ab42ee9575016e2be400f8a4d145e00e41b88393071e2ac4534809300520754ab880df00d60144202836f03fa4302028c01f2096293201cca2f0ea61ab42ee885d0052037c01c806b174621ac558801f149a3e448254039aaea007c05b9571007222b406a80928073228461a810111e100a67bb8ae6803f0144ac58069031e2b14517802915ee01443aa8059003e2b5c5418f8915ce18b46f984e70c3a00e430c818104aa1a9c2cc922a805301443aa8069003e2b5c05b8af9112a4e942af862b19e628bc562802915cd) (ReplayFast.packedGroup 6 0x6ac07b804504423ecc1d781c484432cbc59541e781ee01143ac8747166506ae3e48b44832303dc57a804515a62b9402d874703221734451950314b621745d08a77147a0dc454880e91c490646022819114ee03dc0d54191808a03dc02d841f10e2042c0cc8637000503de02280f70eb2079c0c8807904423ecc6ac87e10c4e2d9c0e48c2e844303dc0c88079147a29dc3ac8bc7161e08a40f9c227157d064607b8759178e2c3c0c888a10f3208820c8ca3d03ce296c07b8759178e2afc5c781f3070a08a40c88627189229dc438810b28163242114c0f70eb22f1c00b8b0e83cf03dc3ac8bc7161e0ebc0f381f3072a2f94110cae500b600a20f9c7770c4e1fe20f3c0f70eb22f1c1d780790cda09c422e40f781ee079c3fc81f30cda0884438822901561172114c04501ee1fe40f9866d044221c4a0e810b0e8e01245728bf104d60e7451e8a9114ee0ddc4e0901d1d4d088607b81e7161e00a457241f3965601145698a5b03ce2c3c6298a3d008249ec28484c9092a3b6435e87d92409079e07b8b2b008a2b4c3158a3d03ce1d1c70b8be916ce2afc0e481f30a16296a0f9c925124e30ba0f3c0f701ff016c00f40f781ee03fc5a281078f92007a07fcb2b008a2b4c58780ff020e44f43278d1f16061a140b641078e1e06e400b40ff808a2b4c31380f700062f941c9839904e2296c31382c71eae37f4264927a81ef189c595804515a62afc07b8b0f115a216c5c987611e7a444c52d40f781fe1d1c3b080f727ba21bc7e540f781fe1d843a3804501ee041c7158528820f189c6ad838f1b62200425a922081ef2afc51e80ff0ec2296c1c28b2b05ea189c07b8d5b03d236c466c806510120edca05844081ef03dc313851501fe1d8452d8045157e2cac53b8529097a1c4c36081071b56205c36f869b2052504c554410781fe14a4389870f0c4e03dc42f87610f921d1c35f91c71fe2132408383fb057621ca083cb2110de192207bc6270a2a03fc3b08747008a21541c780f705021c4c24191c726160d8ca3c40ff808a2afc3138b2b17ca1e64083801901fe14541ca838f14b629dc0f386bf0d3636ac141810b28163bb20f3cbe5071e189c28a8b6f1fe20d8c0f980f7127612f42c481e7238e019c8c882ce83cf079ca4082ad038d07ce50e873b0f0e495469d81e7059d03fe083804517ca189c0f98b6f1fe203fc04281730b92151c8e38647290209842fa91ea83e71e645f286bf0d361a741ad800f05b608843888a05073d041e022879917ca012431381070d7e1a6c34e8dab1f52236c007807d2862034c27992f9021e0a141cf81ed085a0992083cbe516de041c1ca838f27d603ea083cff109922dbc06f8be506e22afc3138a91264e041c70b945321520b3c64c8a7723d62572083cb211e7a377c1ab40458ebe041c31691c1020e0b8c316819503e622b455f8045015b02b402d41f3820e18b40ca875f178e2ddc581802d8ebe00b40c8410783e61b2c11482d9020e4b0c66241f38452041c54881f315ea1d7c0918a3d01d208cc1018e72846728f45488af5264e02ac8bc8a7684530a440f9410783e60a44114838f14ee0e540f9820b147a2bd457281070dd6321402194912ae108a60f9820b157e28f457a875f137a21744598ae5115a2c3c03c8a77190a55c4113c8710c06042a105c3931f6636344de812283e7089c0f9839313621fe20f9c2270ebe07cc4598635072a030442d41f38416089c51e8af50ebe312453b91c100b62b940f98c84844f10c40ca820b8c661fe20cac75f0406065400185e88407228c4a441f38c9e409cab841cf838208a20e2c3f7152106f602088c482d303fca16952081b3296c53b940707060912063c48f0e2d0296033921d02b20d22036c06f018e05a406c8eab00ae1d1c052806d0732218430281230c6d06ae02b874707324d42052c0a51d55036606c8169818e25dc0378eab00ae21c4057810b04f235f2063c97727da01bc0b48399035622846dc82631a32031c9608d8f059906ae0b4897700de21d43428eab01b210fc0c7c871073205b443094e70ef643ac6ae818f00fa17c42f9864713ea3814326805d24ba0214041935709ee089c607418f87324fd41a5913b0e2a17f20b6c74709e903664bb80d882d3007c03680a580de21c4052810a81b34a9475582b1257e0bdc9608eab01b24fb4a7b806e817b12ec31981bc80df01bc00f40ab83de1d545d88c950e361cac290818c80df01bc43a88ad10e2042c05580af017902ae438810b015602f6000806c815702f402d80ab10e2042c1d8942100923f540b2c86d01bb0b2c8c640bd90e2042c055947f076201bc43a88ad018e010c05789a1258102ae055886d27d902ae05580c7076221c408583bf0d0a02f4004805b25821bc43f48021115e01b4952838f1362539c9f891530a862ecc8da89fd20921fac4b68ae9013a1a3c17340bd815621c4085806f10ea22b46cd80f300d902ae0378875115a0ec4438810b077e21b43b393ed004222bc0368ec3254901be05e801f00de51fc06e80c70156059403680af1b1e4b020b2c0dd065a0942037c06f259e0374080c251003d0376055915b015636e4a3f83b1081e1e5c34490df04de28b2063ca4f0d12292a055c0b7021602ac8c683b0817b25dc9f640b790e2007a055c0ab16161e444bb8b08815725fc3c8868912ee))) (q (q (ReplayFast.packedGroup 6 0x29dc572803d163228f406280e314b6501c1c18339063611fa071c3af01b3003401580d901c61fe407cc259115a3d9207bc72f003d038e00680d9005602b400f40d981b200ac00f887115ea003401e804501c608ac98540e390e25074548800d0c6a304c9c88a7681b300ac00f82d9001a00f49618cc5008b21c4397822b11e1003600f802b007a2c64006872f280e21b4192400d8056016c0068d9b165600f45728935163221b46558b26801b007c51e8a91008a296c1be800d01b218ac57a80e910e20d0206cc03d163200ac5728a91008a296c51e90d914ee007c02d886d01aa427a022c03d00561cbc581400d805603fc5488a3d001a011453b9145003e00f401580d510da3b1a022ca91147a00349938abf003e21c4a7d810a801b01140064069805603fa022c39d005644143fc400d807a2c64006802b15ca296c86c8a7721a2410484f400d80562b9401e8b19001a368452d90d914ed00ae022802b01b218cc81b87650eed011601580f901b200f456980450c4e0d6c03487770ece00f456980450c4e00ac06c80f906b601a422b8671043213245908b1915221ba46578a5a80d3189c45087ef0ae2216a022c02b152200f458c80f916421ba457a80451ce2296a022c02b01b20ebc3b38f5f0eed00ae01e8b1901f22c8406c802b161e227c401915b280e2e9424a93c3003d00ae0158af5008a189c35680d92716381c3b28c4901ee36ca022c02b15ea189c35680d92716381c52d8abf147a2b4c02080450d0a094c5b74045947a03640158af50c4e4e2c55f86ad1c0e296c1c28b8f01f238343f1402b807a2c6407c8b210dd2036451e898d0c021a24034863315a642043588045157e0ebc52d80410055011607c8b21007a2c64034863315a61ba435886012102012406c8a3d131a038c52d8767007207f40224039872a18040d3803904ce07e468d8b80808b03e402240e383261a241c28041200e06f408d8ccd01c6039c7dd841b03a60912034ca3d01b24e2c55f86ad1c0e296c1c280f916422e3c34486010d6e1aec327859d02322b4c8408041023601a48054119808e03e459080d9007a2c643b290a118921254a038ba481f3046407c8a5a823303641d7958b023103e606c80f915221d349a78abf007a366c58c8a771d5a11fa07cc0d90e9a0d4408c8b8d01f229da08cc0d906b21d343bb8627019103e601e8b1903aa28f406c874d114240dc3cc8ad3008228f457a80e906320cb41be83510232092419a8c812729036601e81c501f203643aa83610a4a022206cc0f90c4e071401e804701b200fc04481af08ad00fe01f8d971a561d4c97b41af957e2cac01e8a5b0c4e28f458c8ad3011222b46188c27280d036607c81c504660e4c5f280d924b21cd41b340d9807a071407c823304960e4c5f28627173628f402381e715a6022458c86190c3a0604128953901f6036400786a7044a18fc0d7940081b3296c020947d03fa0362128c42924f2095452f424b8726011c0f380890c4e201407e84e904961864128842924f2496c12ac7ff282d094631380fd04961864875839317ca2e6c9079539001e03ec74484b125fe487403382af179d092e92c8f71120908ce01e80f9038a011c0f3808915a6314c52d8627147a08cc1cc8169099239d20b4c6190c3a06040b4423384e24c2a0f3caa1007d03e601e8b1901f2079c52d8233001627445488a77280e2a6418c83390172151400f423383ce00f48208ec683cf03e43188af5038a28f43aa914513e22d1453b8a91264e45e207ccaf5038a28f401e8b0f03ce296c3aa823317e20e7411080490e8603e454880e9016e2a443aa810b07ea343a07cc39d0eaa095c07c4233915a456406441e7a586071459581e7115a0ccc9ad41e795ea079c114c6c5044f21b400f41e7803e28f40f38a9106fa0a2ca4841e7807a07141c989bd15a6007c5958b0f03ce326a0e2c1c5003d08863198dee838b00f40e28d450c6608841138d650ed60cc2113c22910da00f40e28d45277e1f3c3198c49037221c42fb86410011088601e822110da1f3c48193e1071e38e2110c03d0a21071601e8b1916423cf427d81c5132602248408c3e83cf21b499c41c589f62c8401e86ad0442189c0e285110ee2350a0e2c4fb16421ab4110803d16321ba479e835b0cd6085426487248323144400f40f7816e4c2c44f9318808b4104976403d838a00f40f3819103662cac3a38abf008a03dc56941e7838a1d1c0c88abf008a2b4c0f38b2b01ef28f407b850b2b16296a07bca3d160621c408580f715ea064455f8cc91521079e0c881e7016e502a0f3c1c5007a227c51e817114ee2b943a380f715ea01148bc8c8f152212547ca8966838b41045908b27008a03dc84089fc807b03dc57a804515a64b0c01e8b21038a21bc9b6905c838b011407b803d164242040c880c9147a2bd458781e72816343c06f94770dea0e3ca739152807b007c0c88b8f01ee28f40228ad3161e4b0c438940b0d6e1aeca3b803d18a5064600f804515a606440d58b0f03ce28f40e28b21044e314c11993bb14b621b45958b27194a34949b94233832206ac0f38a3d01ee2bd454880e904661dec53b813f292108ce5488a3d01ee2bd452d837d10e2042ca0e8c68845321c49854227838a2c840c881ab03ce28f407b8af5008a3ecc1d78b8d152222e453b41c58322) (ReplayFast.packedGroup 6 0x2a8c31c41598eb612ec31785c502a214c40f6804682a318bc8e38fb081ef0e2c2e185bd14be289206cd27712e502d60458875002e00947168e0706e20f8c05a80d900da0d6c3278c7881b3009400b83cf07c631e4327835b0bf202e48d18337151229f4540884f18f902d600b83cf0002042c5bb886f059621ea00bc1c501162acc4388016811721d401786310116036407b867f124a02d2060c631124a0304a0840f781b2022c01781b3113e456c55a8a4503aa089c14b40d981162adc017863114f6036452280f70366247455a40f7811603640178875016a19fa06cc08b005e18c443a844b157619fc07b8ab90f220fc40ee408b844e022c1658b40811700bc04580d901ef1d84068814481b300bc318808b124a06cc1e780d914722a348f08b6c81b30f3c017808b045e18c44928e53289a187ca448b6d146d02d60cc810b10e2077204ec1890826110a045c02f03660664085887103ba00ba026c02515ad00be01283e2805312b44904025804a00a42ee802f0732228c0268d4b01fd01360148025005e540c86988a301ee17740268979162a2bac51985d1003e016c43890f110da2fc408580b5162629442b78a87069e082459d809d2a521be437b84a10a69013600f802f10da00941cc808b059644b40e48cb6805f00a402680d90c56007c4388c21021621b40a882cb01be03dc012808b0bba44b40e4918506e20e3c774802e82a30b2c8c68ab481b3007c07b8159009a2c5406c8871021621b4165815082b301340ac8ab5003e01344388165021505663d0801f10e20364085886d02a300941c7918d233e2ae2077caaf1502292c1df83791e29036600f8029009a21c40858e8110da0b2c22d918d16ca2862026c0f7004a022c2ee818d01b206bc3a390bd189a13240778a39151a01349788c9d15e1013607b8029004a022c3a385dd217a313402681f110ea0542077c025011603640d787470bba21d407b818d217a313402681f1005203bc0a8c01f0c561d1c4368c210d2a125a077c08b01b206bc3a380250bba03dc0c690bd189a01340e480ef155e2b0c5168c31149503be06c808b004a06bc3a385dd01ee063485e8c4d009a07245b285d1003e21c4436810b1d02054419088510b46300478685350df21bdc07784a081b300941c780d910ea177407b8029035e1d1c5ec937b0da2007c3a3838f10e221b415f94730c9903662ee80d90e8e03fa06cc029004a022c2ee80f7031a216c42e92cf0c560dc40d780d9009a072400f887110da042c740831702a20c847868791231a38220a8ca7d144629046188a7a81ef00942ee802901c705c407f40ab82b21b9a012c01f01c6009401480ab0bba016c438874d02160c0443682cb2945038e01280ab10ea038c00f8871021623c40a8886281c702ac2ee80f6804b00a401288a30bba038c5f880fe81c7038c0558245033206f2122ca210116298c5398a6d0f42255443a85dd003e21c408588630b2e25ba071c01f01561774014805b10e22dfc085862b10da0b2c75b88f30efe3d445334025844e02ac2ee8029003e016c4388025021604bc1cf819912223c8a055c01f01161774014805b10e221b408580ab015a4a54071833d000225545318a7114c2299c510840917f246342e891990cb61e7c871823081c700a42ee805b0e8e022c05680ab10e2042c31586950c322f1c02685590332137c0e483c3067902b63a38be90602038a055c0290b9a1774438810b00b61d1c055889f178e456c12240ab90e200a42e69295021621b443a80012955022e43a85dd005218d40558835024606547f1808b003e21c4056810b048b00045308a671442332452e40ab80521bac43a85dd005218d404580b7021602ac94a81e7218629cc5308753081221841b88f15003e1cbc51f40ab90ea17740148635011602dc45184c3015608660cc810a8157157c861408b982608aa022c079015500a62ee8045005221c4085805b0ca6022c06a8043075e4c1a045c5dd04320114014886d00b61d1c438810b10ea194c43e83b7078a3f4c43c88a926e60e641a484950115086600f80450ca621b436641bd816e042a016c02d00b601e41ed40f9975235b425c921c808b17740de8219008a1d7c1228a6b14622d6407c8a8506320ddc7be8ab3035e0c8c4f08f0681f301140de82190bba048c43a8f9501f222b2122c045037a1d7c10c85dd10ea08ac64581ef07362ea44568e3b243903e66c681ae808b177407f801f043206f443a80f9043221d42ee81bd15d201b402294ca8467007c292805a843306bc00f85dd10e203540fcc10b000229aa0dec1bd0bba079c535839903f22c2c00f805b043227844368b090f2208cc33e8bd8846707e400f85dd10da53ba10cc01f10da07e470185dd003e016c0de81e714d60e643a38bd90c6e10548b741f9837a079c53583990bba07ce04b80fe83cf007c43881c58002042a0decab3037a29ac518801f10e244e408541bd95662b1c2ee8875037a06bc03c80ab0e8e2c2c52788ad01b228c418a804c837b177407f85dd167a2c1406a8b0b19563e8c00f41af8bba03fa08ccaef15e22a0452589d915d9038e2e68747168a2a5a06cd2cf152901a6006803d90d2007a015cab9157629ec55b89d91489003600680d900d202c451e803d161e0364015806901aa29dc0f9801e807b0364015806901aa)) (q (ReplayFast.packedGroup 6 0x310c05d87d1009e03440f481c30382040c1d091f3262e21c403b932d0d4604941da81530309034602780bb0e9235848e0863309763c7462187d101ae17f489d83490746053c65487b50f8253340898c3b1eba21cc08284272851013e3a48c4301761ed43e887c10976533402780d11e3a035c65485fd10e6053c089942906be10bc4ca91aa82270b6c14440d18e92310c05d87d1238218cc25d871b03d2088c63683a5235647cc0078a5f0336207c41189870daa11d205ec42908e902ee3a491c10c66310c05d87cb097653346e985fd01ae21ac9da40bb8e92470402380c90c664a2425d94cd0e36310c05d81e9017a362c3c188a701ae17f489d8155029e0d247ae873b06c649fc90f84750745032694484bb0e92310cabe94b50b0e2e2a05ec74909761c6c0f494cd1886479446185fd13ea52d403e40bb8e9212eca66871b1886133478e80bb23ca230c42c40bb8e92078c62140779bc21d2403b817523360b8439f84e109ce26c425d871b18861e3494491c10f06146440387c114021f4440f882304d2029c05e85fd06a611e405d40bd82b6258405dcabd01922d0409740a7a9ce01f4a9e404f8e921aa425d94cd0e921c6c621821d04461334023953d01ae01f49458066807b1d2427380fd01f612bc9c48492806f066451f4007951e000e5418037009e2a2400188750c1e07140b081cc800707140278a89000629045118b7714fa029c54084d5000e297401e8a85111247f480584950d064b54545403d800e297402781c5007a2a4404581ab1505001e001804f038a2ddc53e8a23014e2a0454484d5148201040038a8d0eb206cc5c68a8528fe29ec5b281930d6e3114098900a800f013c0e28b7714fa029c5408a89101a222400f8a850c621f244388d5b12ba001c6d840a7807a000c52080a70eb22a34089886f017629ec5b2915f1d023c5205dc1c5009e044c06880bb16ee0d6c1cc80330179044e05d804f1512029c3ac8a8d0fbe00f45488003148207145bb93af1a0a4a7c8698a7a817700f454880a70eb22a3402781c500062ddc1ad864f058e21bc6af8a8a814f0714001862710b62f9405d839f0f52029a05dc1c5009e2ddc05d835b22a2044c8f5954a8227071405ed1ef150502ee5f2862716e617ec1a1871a81270094034404f809e02140018a41012601a40128a7f06b218c454681a9033e43444518aa123ba297454c80ad02fa060c10c8a870f42075484683b71e96044c1da40938176047c4068a85009e000c01280bd14fe058c54387a1035e29f44de8399012506be0af895919361f943f3801f093221c42828a7882c7009453f811f101a02f443a8a850e8e10fc53e930f1516058c8758d8a82c7000c08f8a85101a21d40128a7f087e29f498785cb1515047e0018a8d00b22a4405780938086029a027c1c502c6013c00180471482024c55089bd06660e6444b8a5d0a1e2a4410c8a8710de047c5454093809e2a3453e81bd14ba01a40498a87035e2a14116800314821e8445d41af809e29f40de80690006290454c8a5d01262a1c4e6810b10de06ba049c04f02c629f40de8a8d0006290451180410e8e02b454285ab110e013c5468a7d037a058c0568a850b56288c3a380031482010421280931e3506f60b1804f151a274454281bd15222f2c433874715163af465241bd809e058c4e88a85044e06be546930f1515058e0278163035306a453e8069004a29fc43a8a8d035e1d1c5419535022906be541800300d2009453f8a411446010453d8b652786125447d41a980d2009453f8631151a000c4de839f0cc22a1c00f93c3092a32ac7de4163809e02ec05eca8500062a340238a41144621d40128a7f03521d1c05e8a7d008216ac50a87d902c506a60128a7f10ea2a145468a87035e22b4199404f800601644ca8a91004a29fc02781cd015e0d642e5404f80b22a440128a7f06b21d3400180790522280476c91ab1da61d042668f410f1a0164548802514fe0d6403c804f04f2029e1ec810a809f016452e81a91521000e5118003014e2a140278a8d0d720ebc52e801f10e2568a027c0bb101a029c542804f150e1e840de8a7d0452326a0dec02514fe21d40538221063a3592027c02514fe000c3958a5d037a21d400f8871009d06f60de8a8d00b22a440128a7f07b211f20dec0a700061d5440684ff0389029e001875500d2009453f863106b22d148a28a8d14f629740538b43150d029e001875500d2009453f8b450c62451452e8a7b1aaa0512001c8fd014e2a140348631089621d42d78003124e022c52e40a791fa2a24053839d075e07741108a8d1502222453e40a791fa029ca10863314ba3b6c05a8a90814f288c10486ad28fe29ec0c98a7d014e01645c38a8c814f08245408a8914fa012447e8a91003e2224546876704220e6c05381bc84232a445118a7b14ba0f3c72788711d010826104864f11fa04dc1ad88fd0c4e084454842098d5a23f4104839d075e08845468a7d03ba51fc68f41dd873a23f431381dd17c9082676d8a910d5a23f413a806d0c4e02d41044211a84202d452e42098ede29720eec7670ec20e745dd85ae838b29fc01280ba837b21b40e641af8dfa21d440685af14fa1e8440686ad14f6009453f8875115a288c1088a412a760c4a0c6c7c1175a1d140f8908482e318a4273874f19d6385c07d861c82cb) (ReplayFast.packedGroup 6 0x2dc08580cb020e0164006802515b20454110811100921da409dc02114d5045601b8ae9016e0e540674111806e2c140838059001a009456c806d016e042c55983bf15d2032c583897504422b1c204887b17f21eac3d684f10276522c63e4107820e0e540658037039a264c4568df6820f00dc57480b7019d032e01b8ae9016e042c0e6800d0042033c5358d9b019503be78088ee80a300dc5184045806e02dc0858ab7160e294c58e8051146900fe01b80b70216016400680450eb200fc55b8b07223a03bc0018d49146903be0128add0c4e00dc05b8c49260100fe02c800d01de01143ac80b702162f9401b803f008503be0128037016e03bc085404580b200340128037016e042c02280ef955a2b6402d8fdf17f1011602c800d011602dc085803703520b2c6d48a4326922ad201fc38f048a000a01bc069004a02dc0858037155a00fc0718a6501fe02bc0228ae124322b6a071c1e700d100fe0348025006e02dc085803f0002299201fc03700d2009452480b702162ab41df840914560e1401f8f1515c100fe0718037816e18c401b8359113e090c42f8371007e200c0018e810492030605b810b00060c848598ee91ea651aa01fc069016e4a5443d8037113e18c442d878d03e900de01b8631007e249c060403f806e00fc060c111003d00fe01b8631016e24947408eb703ae007c318892500061d84034887527862cfc25e804910da0d540fe81d5028900de03480b7021604540cc803f0ab200dc9b58fe4807f00fc05b810b022a10240608631042203bc0a78227020e000a113ca39016e31a40854211816e042c3188a1f0422218462483710516000a108c7c9149903be31880ef020f041c62440ef816e042c03483bf216e000a01fc0c1007e18c4113801f0f9203bc6248a4b04222bc2113c0b7021601a42ac833d016e042c0348115000201a49b5822714e1084605b810b000601a46468115803e2914060803f0c6202dc08587c901de2abc0cc8a611892289c2b7800281df18c43e48861278612f43318fa9200202dc34a886d08d5030610880c100d22ad43d0801f278612544368e791571030600f80b7021601a40608211077e102401f80890c6221d443682cb0f9e23cc08a824d189203bc0014211807e02240348875016e09442ac838f003e54d448140c18182053c55d40c18182291455a80690f4218c411488790c9e17dc409849504761c32060c06910ea02dc08580c114a2535c8c640c180d20e1417a8a33045237d201fc06910ea030401f8371137a19fc0a7804b070a20920a7ca39070a295a01fc06910ea030401f89bd0cfe02dc08583bf26c221b40a7403f849e00fa045c86d003d00fe05b810b01160e3c0018e81228203040348a39130a295c58a8abb077e094401f8b1d08860bbc1088189231a531c3f885610461094605b83170215093e05b808b071e3a04001810b00d20944077c24f01dd094605b810b01160e3c0019141018201a443a803f0cfe3234025424f849e32341458a1e849f0a2c513408b818201a405b810b252a156404589bd06e20864126ca3f1bb62982045c06910ea022c86140c18c6201a433080770116030441842498486476c1ac80b7021601a41a8841906b6193c9e880b702160c8443a8bf904925192122c059016e0d441ad864f28ca02dc085841906420914124d0f31489091602c800d016e2fe408542438c62112a11fc62717be1e641cd835b0ec215c45b9422d873a2eea10ac6330245070e0e182a884234294034420981ae26e20fac115003d078e06d801e83bf19bc00f41dd8f1a07d43a38d5c83ab09743e940d381a6283a0e8c627037a17ec260848d04290736434801e817f15d405f41c58aea159c3c541bd8c4e3bba0d7c871003d06a66d482cb14862c120cdc10b154d060e1b5899122a505fe0d681da82fb07a43888347047e48420b9c38b17a211bc07e84e882c71ed43fa91ab03a20b5c43789091e8105863118db082a70d341a481ef0745053e57c8afb15fe219c16e413184861f32097c8a51c6e20ba094c30d067504962e2875b107d047e452811f07e619dc2e187c70dc61194422411f914a047c0928b69106e3872092c5c3114a3744417883d244d047e45280d911223bfc5b44113897252ba087c42b14490416186839708e1040e1c58a5f08de13a40b9935681a32fdc3e640c9893214d205dc7631ac1007e00f8b0080ef03243a48c43009e01dc7bf87bb238218cc3c680ba81931d2462180770f6a12eca5a8785019102ee0ef80d301a21aaa03bc749238218cc03b8871160101de0278749188612eca66807723ca1aac0ef80bb02061d2408784bb009e35b462194cd00ee47943558ff513ea309432688728193013c3a484bb0e361384064824f0e79040e0278749188612eca66807723ca1aac0ef81030177018c46180d310d202eca5a41038e92470425d804f1ada310ca66807723ca1aac7fa86332512358438d878d13ea30942008873114e19345538f4d18d63a548c68c0f157a093423940d18c9e21e459640778e92310c02787d100ee12ec3e08a0103be533408989f901a2040c08284e101a61aac3378872820b013c3a484bb0e36310c9db9269104238f2081c871017652d406981291eba05fc1da40d1932a47e205dc3c70a9901de0ab913b0d55013e3a491c10c664a246b084bb0e36)))) (q (q (q (ReplayFast.packedGroup 6 0x42c0218045007200dc3b584fe808b03fc017802b016e000c0eb8e811d6e1e6a017c0930056005405b810b008a01340178a65155a2b741dc958b0591013e0158037016e4c02026c045007200ac05b8b1d2b161562022c02d072a0114390811101fd011601780ff006e011405b810b2b1603ca022c0370056299c0178a65002a02dc08580431eee037c5f180fe805f00b4ac581cd005d00e605b810b005600dc0218059001a009405b810b005600e401fc02114c900e601f958b016e0164006847d007100fe05b8059001a00ac00a80ff005a00bc01c8627016a35ba01cc02b002a02dc085802107b500be01b802b016e003494a810b002a381c90b862700da079c530895514de28845318a67081246fc26a884f0bb2343c07390551fa20eb42d28616805b00dc080802b811600ac016804d03c500b6016802b009e016417e802f001900b6015802d0092022c02780b7021600fc02280590ece00343b482cb231a00e45574045811600ac022801e809b00ac1cd802d00921d84a738072808b0e6c2d680da807f005401b806f00d63aa2015c04f011600b40e6800d005600fc01b8079011a02dc8ff80450216096c3f4801f00ae22048cf81fd25ae2e0448284db04120af402e8435012a560c8ec934d0a961932022c759233e4b5a015c1cd001a0094045804f002a00dc05b810b029222b4022804d0c4e2f7c613837100063a0419083550056081c6a48a1e809b00dc0e688ad009e02dc046838f003e4b3c6998008808b013c022402d809e02bc026802d071e26c402d80a900b2048a026c0af0ebe013c1cd94211c262ea40f7805b111a02a2016c0af065a005401b805f00b22ddc016804c80bf017c057c08b009e005405b810b015e2adc5888a350182000c1bd80cb14a6033c02c8f3b0019033e58d80751dca2c72065d4211169030602780af0182508407f40c1871e013c588803701820034012846715b90306027808b16362adc02c80751e6d02be00f808b009e00dc05b810b00ae21a4a10800d08ce0b2c1b8838f00063a041908355231a1a4a054c037016e042c0069571004a553a01cc049002a2adc5138aab156a140426a800316ae00e2046c0b71d022d940604079816e013c1b8839b071e00fc74080c080a302dc0858003064209b43ba843d0755013e0e6804f002a00dc006805100f201b405787b715e101e603c8747011a02dc0068037003e531c32780a910da313a054c747015244f203cc08d00f10136026800c80f300340128037016e042c456885b0f321054aa7405180a202bc3644051801a0094027803715aa0ccc05788ac809f007c434804f01aa01443008037021208ac456851680d721a40064051802a1a2430080b702160dc41cd838f00063a041908ee917da05ac07480f10ba240e45138a39143e050465c85a9225e42dc24483bb0a9d013e057804f003e21b401b8015016e042c06d8869267201d400688ad066601aca5f404f803e02dc00a803702161cac03c886d0e8e013c434800d115a4b3ca0f8827261e47fa00ac01501960e3c01b80b700a22832065c03701960402028c0cb00a200dc5358a4f1566033c58580b70821014605b810b002a0e3c0018321006e032c5278ab3019e2c2c0288385020e04540fe8b7b158e0cbc0774115806e032c05b87af0215041e8ef8cac819f005401b8ab30196293c05b810b019e2c1c021838f1342000a067c0b7021600dc02c800d027602be02c808d815e003200ac0cb006e02dc0858107011a2ba400a8b0b00b20034021802500da02bc56c811504b50336036901b001900560658015006e2acc52780b702160bd4582808d15d2102402883851d5a033c2208a6b076e025466c81c9048207f45c084db034e514a00ac037011a2ba405b810b1566102402880cb149e0e144ba86fd019a2c1c0d48b0b0bbe0bd468288190882111c87291830ab60efc0c487b10de24e8c00a41a9806e0334583808d15d2041c02c800d004a01b456c811588ce31f456340cd806e032c05b810b019a045458540cd97b21d1c01b8ab30196293c028880d042a142c563408d806e2acc02880cb149e06a472b8ac7011a2f6c3a38ad9004a003402c850b1615023601b80cb149e01440d48e57158e01045598385016e042c0668b0b205230c453581c9048e0af404641a9816e042c01b8ab3081201440658a4f070a25d458281a9160e43fc0668b0b0bbe0bd46208d051032111c87285790afa062424c40cd806e016401f862d019906a601b80b702162acc20480510196293c1c281a914d60ee422082f5161601643a6800d17ca009456c41a9806e2acc0658097161603be52780ef1609053e3a38ee109b610920a2c9c50fda454a083c037020e2c1c42580511566032c527838512ea02dc085814516160bd420485df0e4a1c9c68288190882111c102857d0ab615fc0c4849a828b00dc02c800d004a2b640838b070196119c563803f15d2135400f89fd1f45041e0658037016e042c0838115812e010a083c0371566032c5278b0b00a20e1405b810b020e1d1c582811510ce00341df8dda822b2c2c58480751dc9041e01b8ab30196293c58582f5020e2c2403a81cd24860032083c037235e2172065c0370196041c088809315b1044601b8292820f0e6c05b80370196041c00681370781041e01b80b702160e6c09d40cb806e) (ReplayFast.packedGroup 6 0x42c51a8a530ade2bb2013c00b002e009400a8001114236e462e89d1004e292c50f8a4f09aa03a468740279096002c00b8025002a000462e80271ce228b2013c84f016e042c9748025803e0164006801500023464005886d0599002e049801500020e640f9800b20de0032005c01f15c2002c56c801710da4c3c56f400b80d20094000801511460e6407f8d4b15b6007c436919f15bd00060e6802b0072000400a800b0eaa562c8f38b45000600b4006400b800202dc085800b06b2010a005c01500160dc49018100801702dc0058219147d002e0e68027016e042c00689cd1a8200e45338015016e042c00580030ade2882013c027016e429c085403980d2009c43a801709f6005400086271ab2022405b810b008600543138d590eaa0d82013c001002e13ec00a80b702161d1c0568027114200e427f8042807300540138897001a00043a3801709f602b405b810b005a000cac587a8805b01b400080b7021600845338a2108663a62013c01500021d1c5d08e59002e13ec3cc842503fa000c6a58371016e026c0854001802a02dc085801f00b600041d780270366010a013c001002a2284013802d10b5009e00a801f0002016c1d780b7021600b40138663008500b600a801f00b600041d780b7021618c40214027803e016c434801709f617e42fb81b91b6a21b43ea8d508003007c436801f0002016c00b84fb002a06ac2638b448003007c0008869001a02dc0fc4001803e21a4006801709f602dc085802700024c7a013c01f00b6005c27d8627004e131ca378b72804f007c00a86ad00b602dc5f284ff07260b1a00bc017004e024c5604027802e005405b810b004e1d7c101802d000600e40918d19008500e605b810b002a1d7c101839d20f2395c0068025145605ac09f801f14ca03e402b402d802a082c07f4027802e009c07f801507261d4c905802d012e404c115402d802a0e4c905802b801a009405b803f0215009e00b8233002a02dc00180ff005600340128adb005a130c0588027270d00b600b802512d22b5405b810b08320c8400a806d15b2008482a8fd1121e299422484210732025c48a8a2b02d62b843068d0921d21e84243884b0a3a129c0d6870a8057005405b810b1266479c6318042802f005400b802b206e18cc016803900d6013c4e880ed087e011c025805f00e624145fd807103fa03f49098ff100de4aca039c06b002a011c3198c2314be114472184e30b164fd45c28e6d1cd65062038c0150c6603b400682f7120a07f404592ac80df21b435380870b16073c73692fe80bf005481b8039163a18cc02780ed001a274421f805e809700540279037007218cc07689d1087e00340258b1d00bf2c443d08a43011636a2025c0b70216000c20c8321002a40dc01c8633009e03b44e8843f104a0034035805f21e6012a02fc0b70216000c20c8321002a40dc01c804f0c6603b44e8843f104a01ac8798a56809f01ac00a9037007218cc0e68015032a430c02f804e80d700541ce822080bf005405b87a90215013e00a80b712fa042a01cc259002900b600a80b7007218cc00a9037005a00540ca84f8805b0054433939f045a0462015c0171586189c00a802d18ba03b40158d45009b007c022c627002a0e646fd40378d0a05b400f402b802e2b0c00a802d07323174015862701da003440a8036805b02dc0858a63002a00b444b804c805b02dc0858a630056005c561801517be0e74079402b802e2b0c00a80b7021601a4869802a802f005405b810b002e00b4563806913a200aa016c015016e00b401ccaa1137a0e741cc8d40805b005481b8633005a0e4c05b83991d6e0e74990810a805b00544d6885f1776228c4c940178c021ab400b802d003e00543198393135a02dc0858221137a2e6c021886100120514635881d034e07042288cd8805b073400b802d2b1600b40068015002e0e4c13186ad0c0202dc085819914c600bc01bcac9233e2e0c00f402f802a0e4c74d82630e8e053c37982bd1aba089425e922d2a7a15a405383451daa13ac081402d801a005400b8351005a351404582cc805b005400b8fb3159e00b43008acb07261ab405b810b0fbe06645318e9b0de6019425e801f23de21b42fe818f159a2204635952503fa05f43f6402d801a005400b8393016e042c1d78d450b5a00ae0108a62802f000c00b802b039a005481b80030d5a00b45bb800d016e042c41280e907a23ba2016c015016e042c1d389bc8057000c00b8a47145203a41be80b70681005e05b810b06421a2400a83af073a08845148acf12ca03a400f8869001a106468790e90c1217642eb850520aa239448c851d041a06d426e83b300e2048200ac0e3005e00ac00b83db0029005e0168017001a00e41558190802f02dc08580170056009401f4017807200dc0228017156e01bc015804514c202dc08580390331005e022802b14c200dc05b810b0e42005c006813700850116022802f007200dc0278721005a04dc456823e809f00bc00180b70216101c027805f0c4e2e4c00f8039006e470a02fc039005600dc02f8a6f00d601be3aa84fe80d700ac01c8a73005e000c76e8a3f00d200bc00180b70216101c01592951e29017e01580b7005e3adc001810b07720dcc19b80b90c4e01140178003037a17ec2608ea501be5662026c021001901160158037016e)) (q (ReplayFast.packedGroup 6 0x12c427884d1c4600b20b9c1cd009605d40c8801700d206ac0158173076e0fac90e83ed036652ec01641b3897a1e8c74341ab863600520b9c1cd009605d40c8801700b20e2c8b0834703d205cc3c68be10716017c0d7819b06520c9c0d586f30352514c03e8109030616dc3fd8745107d06a648b84b3229e05a47d480951402124c30a915282e7064400b838b068e07a48b081cd009605d402c805f0f1a05cc0cd8329064e06a40d5c135218e192c23d84a083530e2c1a3916100d21bcc0d4802d0ca62d520d4c1e900fa35740b488391f5d05ce8b0838b084630d45f594530de612cc8a789170e2e025441d8172834b21ac0cd419981e21ff47e041958caa37620c8c6fd031f0734058418980b201443c7801682eb01643c8805082b31d2c1b8946303ad05460ac81510f8a0ada00fd441003d04ae095801e82db150400f416b8cd6007a093c127003d05a629e801e82cb1a8400f41538d32007a0a7c697003d052634a801e828b19a400f41418cce007a09fc665003d04ee331801e826f1a7c00f41238a76007a090c53f003d006600c84ed180d04662469588822b1d74a85410d821a0f52011c0230ab9044601181d880ab1d3c02a410b8eae31ca084c38b26ad041e3a5957e82071234858410182ea3a8a07fc64d003d0246048801e81f31884078cdff003d03be421883f060a0132000c0011d9903b6000816481cf00040a940e380024aa206dc001054103560008234819f000480b40cd80023a3a065c001131d03060009576816f00049bc40b58002548a058c00128ad02be0009396815b0004a2d40a980025372053c0012925025e000823c812b00042c8409380023932046c00122f90226000845280f300049e44075800207ea039c00123ed01c6000906480df00041d1406d80020e92035c00114b101a60008b0c80bf00044c4405b80022af202cc0011649015e00083a080a30004594404f8002229a026c0011155012e0008b2c808b0004568403f800218ea01cc00115e500de0008638805f000431e402d80022b8a015c00114e9009e0008a3a804b00043b9401b80022c7a00bc001162d00560d7819a801b01f43e689a90bf5002e0008a8f2a9a2af2004c5bf0a55000e2b58e9d0b8d000600f8001001602dc013802b004a00544e88399002e13ec0858869001a00245858a3115d221b4584804b149e15bc001802f233e006a004c86d004a00ac0168af1147200040058027002e13ec00a89d100120e6401b80390e8e00bca738c0707d2000a01bc025002a21a40008b23001a0e648cf8b14805b0054434800d0016005c0008027004a21b4875807503ba326a00dc01510d20034000800b13a2005c27d802700364d0a013c01f004e009458e80150002002c4e88b07002e21a4006930f206100ae01280150002002c1cc801709f62f94015801f008a21b4263402b802a00040058627073203b45f28025002e13ec05b810b17b64514125800303a205a420c80d70e6213b439a807d00a2071c0f28067017e00ac43981c5208e1e2a015c00b0002189c00b84fb002a0e645ed80b7004a451412581d101ae05a4276807d17ca1cd40858003083201440e381e500ce02fc8f7953080130094005801500020e6405b810b0d0a00ac3138be51fe22dbc0768037003e00248a284ed0e6a092c436952100061f3c20c81b9227a47bc028943680570054000800b13a20332013c025002e13ec3908027045e00fc3b880370016009400b84fb004e08bc390803f0ee200040268025002e13ec013822f0e4200fc3b88059002a000400589d1009e003401580410059013e00b802509f6009c1178721007e1dc402c800d00ae222400a800100162744300806d009d01660058001002a225c1f7827d0b19015e39080150002002c4e880250bbe180400b806d20b900fe00b8721004a0054000800b13a20e645e58be5001a01b401f80570bbe417202bc017007e222400b803f002a000400589d1179600341cc8be500da0094027d05d04fe2bfa01fc0150002002c4e88bcb001a0e645f2806d004e005c0158041004a00b6578896d15d21f7c2d58eb1239a3fdc281402b839a009400b872114720054000800b13a228c44448a2d005a007a013c721002a0004005802700563f1407680250016000400a8a1f00722092016c0250016000402288248057009c0128a39002a000400589d1002e22245184027802e0054000800b13a200fc527802514ae16ac4a8802710961c8401587df0d624174393802d10320a7400682c10a05012e00a80010016009401c8510807f000400a800b007200940c84027804e1c8401280150002002c1cc801709f600b401f8be5009601343b8404b802a00041cc800b0e42009c016803f17be00941358190807f00940058001002a292c27c80398ec21dea016c025002a000400589d10732005c27d8867112e06945ef82e515e22ba42d593fa80570054000800b13a20e640158869112e2f7c755402b8d0a009400a8001001627441cc80b7001a01b43138be5001255ec4938a4c804f005c30080150002002c4e880cd18f9009600a80010016274400b88a118ba36e40158027005a009452591bf149d00b601580270016005c00a800118ba274451891bf14590096012802b040e02dc085841906fa3a9a015c025001600540008399012e22846dc8c5d016e) (ReplayFast.packedGroup 6 0x76c47a851e804706ac0c780330046015c03180651b61015e011878d031e015c00380270bf602e4367802b06320ddc38e81c90671008e3c6818f00ae358c0218045000e00cc02c86230072009c04f8cbf00961e7409480f1197e012c42785d70bb204ec2fe80b900461b3c015402386ee38bc19c81c900463d04081409f81860734025809f01e3212c3118039114a280400d8e7101e1030e01386230072030c5008129a146006a078c12900d5015e0c7804300661e3425e83870096015c04f80f0820f03bc0cd40f1800e009c3118039008a03c47a0801b27f2040e083806a81e317bc2f984bd0e2603c41858067034205743898103024e3012078c8a51c9221044248d990d861b6c23a82e1001e05ec07f4057831e00cc021878d01e2015c00d800700b2040c0798107914a1d741868309009237e416f8264820712f4452871302060c3418481151bf20b8470e41038036001c02c80f39b1e01aa02bc4bd096a22943a28f41180a067c0798675238e04546ae830b00ae11e2079cc05033e020c45286e10dce3d2c62b882d061a48a40a1873c81e300cc0c784bd01870e1c025809fa43a00ac1f080758042066a021c0330f1a18bc02180b1031204cc44c8673197e17142fb86e70bf2055c25b8177105e068a021c03302a205d4830804a8067064400b878d00ea027c015803303d2010a026c74519a21c5a019c19100ea027c015878d002e00cc0f880439e8206aa019c1ab0322010c0168075013e00ac079878d002e00cc3a28717092a073408387450e2e30e46cc80f1009a0564273810318ce030c0b2801f01fd05666038c7f01fa0422026c74518721c5c02690e10c16040c6fe410799fa00e2079c0690ca605ca04fc09f002903c600c819918c9027e07980338356064400b807501e2010c016803300b2027c083803901c6005c3c69549005601a402f81cd0096194c20e4107880a2fcc00384190029027e3c68017013e5524015874b005a01a40b9865302ce30e40ac800f000e041c10e80fd129d059e034805f0072038c20e415980d2194c00b878d2a9200ac3cf822f00be21f41eb851f11ea009c1bb888f02fe0d52078c0750322005c3c6954900561d2c021805b01e205644af80070e7607f40e5415985ca016c00b9549005600b43fd8159014e075c22083b90029056602d8069043a05640cd80af06de009c06f8ce282b310247ba802681e3016c3c68191002e010c03a954900561d2c019806901e226540ac8849009a2eb46db87170392059c10e8b35091a00ec1b78027080a37547ba819a82cf005c3c6805b2a9200ac0eb8335077206920acc0172a921d2c38b810302b22cd400380a706aa07f493440f18e96210c38b8103276d027e3a587fd04360c0c39e884302061c5a03ac1af0322005c021809f005a01a403a8069039a012c32980cc80eb073402581750ca606fc03a409f802a07340358001008600b4019806900b2027c02540d3a43a2824379409f8036017c329865f1dc6412427e40438066064400b80590f1a027c0e6804b02ea06bc0cd80d3003600048278167008a1d74078806b008600e46c7800707163a6c0d4c6f3097a05aca6485fd035220020cacd8f000d059e00d804b02ce01ac0218d5d1d360dc40c9838b000d064e20c8b4e82cf06fc07740f19782006a069c19b00962804069808101df008401540d39e82066c06981e90085034e3a280a31402066c06980390086357403e921d1d3645841b880270516001a069c74501461c5c0698581003e03ba069c0770e8a30e478b80a3180e010c06180d31ab903be3a2858101f6020c7ae85f301e2186a061c99501de491a052c20729c1028e25a8716813f05cc02d8191002e1774034805900be1e340ba80a310ee19640138193014a00ac0b38443014e1c04035809f0329029602d806903260e0405284428147009c02c817500b6064400b85dd00d2017c3c6819301460cb40b380c307a6065404f81b597c201aa0cad04f0089027e3cf879d08922374020809e82cf016c00583850e0201aa061c05b00d2064c221805b014b102400a40a3812e21f2019c0590066009c0da806b01460654052832d0bba016c1c280690326017c0db819b10d6030c02587910f3e21f41e9844900a62374494809f0082059a0dbcbf902e50296013803300b606d4035819100d2017c2b081af033610241c281932352412c7f48443077a02920cac1b500860052061c79d10d6012a051c033036a00b4051802b008601a402d910b034a012a051c1ab0322005c0168069109e1e3405187450e2e12540e681b90095028e406802d004e00cc02d81b500d60e140348193109e064402f80a308860a8c8d3844705d2030c0ca80a48187194c2868d0a8147006c196802d0066016c034802700b2017c204819b10d6012c2078409109e194c2f380c30146192c19581b7192506e632985e4836b00cc02d884f0322005c034878d02e605d43ae81b5005a442c329802b03de1c7c24a85e4836b064400b817302ea1e345f08191002e05cc0ba875d006608bc02d802700b21e34015809707022f340f681b500ce12f438b41b58f3a1e7c3c88069004e064c02f813508da241c16141ab82ea05ce0e6804a814b014c49c87b2806700cc0d780da806700cc0d5802a806705cc0e68191002e1e341c581b5006605ac05241b58c9e))) (q (q (ReplayFast.packedGroup 6 0x4bf40829161039e07a440d836c814301643c68033016202640cf809100361bc4020802d0086229489a804508ca028436e932f0c461f6406f40a18f1a00cc0588099033e02444528041005a010c89a85bd0db6030c7d484f30c310266020802d008600cc45281af00461e3437186e1025e16f431180b10186229437185bd14be170c23a8305016501060218033114a008c2ee80990082028437185c30b7a297c23a830b060a019c00780cb01fa049c0c240a181321e3401988a50082224405880230342067c0d7819b012202842148a5f08b211546fc85bd265e164c010802b068e3ebc37940a18bba2294050802b020a03c2050c8a511220082020c0330282026401988a500461e34058804101b21d146028a5f033e031423a40418162026401988a500461e34050804501ce010406288491bf21b5c05e40418082031618580ec80831d740358045004e01042ee88a501de03141c180210336108c23a8187023503be015838b19a60d1c0f491610da634d2073c05900361bc401c80ef01ce229413980ed827e03b2077c8a50b8616f436b8a5f08ea0c2c076c14500cd039e3ec8bb2814302c401988a50f1a17143ad812510920c14405878d028a03b204cc033013219ec02580a107be0fac08340a182b6039a04cc023013217740218033114a1e340c78101014205c42c0842b033e03f45f986e317a2378c63285c304f63e6a050c10100662294011878d01de02841c8830d1546012417c8df881df10a42268df8814304040118099006622943c680a1107e21042de830508be007600e800e81431e3401980230bba0264078806b076e45a407782df0142009c7ee819a81df010c01180330f1a003c0d780ee8203063c1db85dd008600cc011878d0e8a1d740358027035e066c0778a5f1fba03c6452802b071603dc6bd939b015a073a077c8a50b7a3bfc371810108c211941b4932f1b02164c07f40ed914a392418580e7827e019a06cc0330b7a22943c687fb01b220fc3a280b081870264019802d01860fbc90e83ed07d602c433881b2818700b40d7819b006600ac06186730041030e01581af03361e3401980230086030c41780208187297c45285c3082e1b8c08f80c3033e2652061ca5f114a10e408f83f317a6202c2e1812f015a11841b340998bba010c01180330f1a026401583ef01ee4874058813f114a1b8c04984651ad1026600a8039076e010c019878d0636030c058802701323cc43ae806a818717741db88a507e6170c33b86dd01da009c798806a8087063c0e680330096030c3ad874500360524021804500b21bc406fcbb30071031e0a9814f001d030e011878d00662294061804b02a6003c182884901ee00ac03ac1af00e9030e2de8599107d02ce45288910096066c0598a5f0b7a3bfc37980ee8167229405980ff0186003c2a5819f08ea1b8c41e80c6818722942de85931dfe0a6a059c8a50166067c09386ae8167229400785bd1dfe019c6c09193061609cc23887fb0722447a056c30505be2112050c3e10b86108c45291f506de118447186130dc502463a28c04804706bc011406f8b7a053c371404d8b8a35a2021c17500662294165805900be1e343ec80010e8a3014420883f02be0c2c2e1850700ce04d43254023839a012c05881ab01b6066c011800700b2010c02688510dee1be43bc8745083200b402f878d07660eac09c88770e2e192c24a84a1014217aa026c04300b2036c771801a8087073402580b1008600cc0d588a501b6008c016800700b21e342e88039029201bc048801b016602b43ad8125286a0132059c78d0e2e1d7407940ad8292024400d80db0336001c9e5804d0eba029e035809f8326025e1be8026809b006c0a4819b0832229438c8097004e027c09f8c3d01fe119423480b3009a0d24015409f88320454879806a812f229470a8067061653a442082e11bf1024645287451ac60b54602819f1c2a045400c84be80df00cc011802d0ba200e40a4884b039a012c05880430356036c0cd805900be1e3409a81451dfe192c2e284fd00de1d146b18c05279601ce09380fe80df016413b80070832000403780ff023a0eca037c5330f0101360cd811d1729010e021802b03360734010c0210095010e0c7819b0f1a010c0d58f41009a06d2021c0070336016c20380db004600b401986ad00b2017c0f7806b1cd2010c02887950f260bd41aa81ff1eb2168c4da90e5088e15fc21088ed094203840cb404383de01ac0cd8043009b02b402d404380b607bc73481e903e2001c0cd804d0086011448b8067218e33d406f809080af052430d404d8f1a0132021c4fb0f1a00cc0f7874500b639a40cd8023000e009c0218019007203a467a4043831a01bc15f80271ac64f2c02d8e69000e066c20380db18ce0d5c0748039029203fa011c00700661e340c7802300b606ac02b804314021d147a0954901461c8c0f48e6900fa0b3c07380392296009c074819b01b6331a021c0570356008c0c78043008a001c019878d0036025c06d8be100d601cc0f881e9238e009c9fc80390c463ea43e6407397c201cc1f283e71d0d025e02b878d031e008c0d5801b00b6001c5f0806b1cd2081c00380a706a9015e02c818f004606ac0e6804b00b600ac04b81d7000e0c643cf86fd00be1e3420781cb1efa20a40e481ad1e82006c2218b4f027a) (ReplayFast.packedGroup 6 0x12dc989412f809648749f28b9f086e0b8454d40bf809618bc55180bf010101560a488a50c4604ec02a828f189610ec2fb412b82d2124a092d09b01fd047e80c804a82371bbc02540f180961d2c0ce40c58096013c1c581210de605ac06885fd018a01f2039c7450e2e4f2c03940bd80960e2c05e842b08e5006606b874502920064078807301fe04ac3e840bd80961d1438b921d18de12cc89387fb017a2652039c7450e2e0334452809102a6067c0398e1500cd035e0258745033901be0258a01243a1d14066806701ae46544b5806f03be17f42fc84b5025600fc7ae8c390c2a056208cc6b3021f012c1c5836b17a218842158f708217020402540f1914a0064ac285c30ad21b8c0cf8c04819b1c8c025407381da054c03940af8e9e26546028de901e20c141858067001e15cc2d94037914a067c0574035809622940858035071605c401b8917021d00c6025874f07161bfc79c84c50062138405ec03b021102561b2804a804b009408f4071825e046c04a4063809612f40b585fd0bee310ca648523017a01f2030c04b00c601840d083ed00e10026026800880df033403787d1024a012c25e84b50e260462092c04b02761c742fe86cf00fa170c0b48fae819b012c09d81a107da035c0ae85fd232a0332037c99d0095013602588a50716018c0d08145144a01bc52f4009809606fc023808b0eb603dc45287d10de60134092813f09720c1400485770b1e202a097c04b01ee0e2c74d813b0fa21bcc25e94c9013315dc04c85fc812b012c1c58e9b0fa21bcc25e816b209e0252094c04b037e05241c580f7030635ec072880103e203b477f86f31b02049e0b480fe8243012c1c5806107da51ec7228310823f012c1c58e9b29ce1bcc400915302d63ea40b486151da9047643f804a8237012c0df838b1d361f440d4411980fa4d02049c6850125045e025862f026102c602586290a2a484c05840ad914a012c3118d5b0a2a02b452f84290d36312c9c08a9f0ce2079497f40ad809603dc1c586231ab64e6c5128065017e2a7c056876c813b012c0f581e1238e027208ac16b099502ae09f87bd015504360458174820f026c0cd4105808a022c04141038fd21bc47ac855504ee12b201bc745132a48bc7e093b7006e003c275859524521b74372883f02aa1f42080c21b1d7103f645287450b8a131462d800f033e054c371814501da1f447e1407580ea05ca05bc0b702e5012e045804a81eb0734a39408d839a0232044c1cd011103c60e687d4809f073402740ef8f5a21ec14f870680ab188c05840358c5e1d3c2e2805501e2471c15c82b3108e26540cf803481471d4431785c50a4e07dc07780a281e322943a780550b8a3f0c8e340ef9732455c4ca40558e9e18bc8868047132a01546f48305001d02de04582ca8097073400f804b035e02da070c0e103a5039e0cf842b08ed037e1c88049178903668a78800819b12d409540c580ee00fc3c48539003b297c00e40c3871a556205ec1690aed02ce31484e7016102ae2df84b9015502c60a48618814300b401c85d1014102ae09085768147139ca27876d01e902868cc8026813b0344033409982d201f2041c0011ad6006a03dc223034d01e600f8059008a005c94e802c80e3019c1a48037015501b63f9820f234901062d087e5102100a601485508067022c02c402b827624fa011c239022e12a40864021839a00840d7807880431d8c25d8b30803f007c0d5401da41e007200fc0230066008404c801f031e01040a4806d005600b2036c1510c4642a428a8fa90c3246cc27985bd0dbd00ae3c68021031e073402c804b0f3e009c3ce805b00da017c00a83bf081244e40158be100d60e1404e823080db016400f801b006601040a489fd0992134c30c86290089010600f8059006600840c781cd00b6000402580150072006c378805f176601140a8802d015245fc19483270c9612a4250401f8042073405887450142007c39181ed009601ac0158071039206bc5bc819a803f1e3401980230042073405887450142028c042806d0106070c0208d631b32026403d8ceb02a603fc0938dcd003d01ee0428d990e6e02cc217807b076902ce0a980ff024e36040bd836e815f054c06540418e8a028c041808512be0c3c42088430b8a1b6428a8040814726544af8fc1001e16f486688428143073499480b080f705e41b7406d839a02c43c68f41039a02c40118099004200cc3c687451ac601b461c804301fa1a7428a862101460462036cd63056a01ec0428d9900da12cc033814d02a603fa036c2b51ac601ec0508745015e245c1a98067197607a46db806d0dfd02be04288cb097e00ec051d34d080602bc19f836880f71d144ca895f276e3f0403d937509d64892050c74502a228040518f41056a0d4c03382cf11963b843dc8cbb043a0c3c00789950b7a210a04cc099028200ca04cc0210c9e06bc06640438e8a1602020cd6326ea4eda010c041005a00cc09d8041005a010c01980230f1a06bc04c80210852297c22784590b7a32fc99780b10b26087c0594021839a00cc04c819f114a01040168043226a1e3405880910042188c30c86dd1f5216f42794021814200cc04c819f114a06bc0cd8023017a003c182847100420e2c01540bd81421e3401980b10132067c0488041005a22940d7819b0046021c010802b0716)) (q (ReplayFast.packedGroup 6 0x3e40cd8ca30b4e023c3be85371c523e4c321400f8006396c02c400b835e00040b980030112002c015808b00b2006c378802d001e00e42e887df2a52066a008c001021a05ca007c02b0c5202c4003800f00b203cc05780ad0232015a007c0b1000e21bc055819b01b6049420c811b002201aa005c0690016022c000817302ea020a005c0010016001c00d8089004e003c01c80e301d2182442780a500d60474010400f8002022425d801b0176045431281bb00d6051473082071efe0302005c001009e02240908141001600040b98069005a194c045817510f1002e0008003011212e400d87df012a018c08a816b004e01ac3c687bd007217f4409805901720bac1098c93040208dc011400380a200060078029000e000c01680190072174400f88a50002002c3a280cd01da00c403987d10342032c01386851a1100c600f800b01fa0002014c019003e2294000800b0e8a000c01a80df01ee044403087d10122067c05e4019800600040058745003e0b540888075019a03b40458018803f01a40b98003005a022c00f8cc08017002c007c05b0116007c02a80148017000c016800b00721744007808b019e06bc06d88508017002c00082d5008a005c001802d0116016400f929c801f000c00080df00162294026804301ee499403d8037008e039c091803100f1002e0b9800300d2005c0168fa10065000e0b9800b00b6000c00f800d835e46340cd40038002058c001400b8002000c03b806e800706bc0cd800300b6022c06e81728007002c035819b004e003400380db08320df40018b510071000e0068003114a188c0a4813b00ae42a46ce86e0801b002c001800101be010c03d812b00fa03dc000813b001a10a452f80c70ff613ac0b6859a801b000406f804301ea04d402e91b50302049a005c0030336009c005805b001e001c0068cc90071003600080a300920032005c0010ea20c34932807f114a45dc42485c3025d000e0b9819b004e01a4001806b00163fcc02d400b800601a40618173004e01ac003819b01b6005c05b808b00b2033c487817306fa106482a885119fe39e466f848101c1000e0b980690336009c001805b001e002c79d400f823e0002001c0010ea202b401d800f009204049478003007e0202004c0d301be044c04e4001835e066c0008005800a016a000c029007201b401685d10036022c02c801f010601a400080db1dc500060148039005a1744000801b009a002407b8141008a04fc0498c7c80db000409c806b0336006c038800701b6027a014c1af005206bc0368001027201ac00d808b00b2007c041806902520652041c173198200b2036c027000201c40d78001027201ac003837d0036081c083406782e6017c32d865d088900060d7800080ab46340b94001800200a602d819b000b022c0b9801f231900060d7801b033600040038419000a01ac10380971d4d00468798026800b000406d8055005a006c00b86e90152022c00f800100aa001400d80170dd201b40a488a500220a3c09f812e8003017c0cd8055005a001400d80170dd2022c02c801f0002020c01c85d100ce1a440144083802e00b4058929d008901b605a870480ab06bc00280550072009c09d88a5003601b400380db0116000404183a9014a011405f806a810700e400b8685226a020c022406d80aa00e400b8117020900160d7801b0336030c00380db000a01a4016802702e6017c32980170dd201b425288510136062c27e816f0931026e0b9805f002e40d48288420800b030c06d80070336006c053817300be030c06d8007033601a421c8017003608bc0028039278e03542ec890f20a24154210846d09422434106809b21d203a406b400582e6017c11785dd0036005c37486010116007c0028878818705cc00b80df011604c402c409d827a039406c40138c4604cc0b0400d8ea2188c70b8133001a027410b8d7718da004c132876d238e20ac41686dc80eb037c021400590f6051c38380ef1e1201d4242800503622142025c0c300950516367804a801b0034025414382fa012a07bc0f700950506379804a827b45840254139837e012a09aca25009501f603e804a8267356c0254111a17a012a03fc07f009501d603a81108263467c025412ba4ea012a092d21d00950396072804a82334614025411397d6012a085d4e70095042674d804a81f32eac02540f597a2012a06fc38b0095035e03a838881a70f7402540d183e2012a057c1ef009502b61cb804a8133012c045874901ea3474056809914be04249078562815b034c02540998b6a1d242728112810b012c03d8e9b0de612f42fe807d02d23b542758a5f0212483c02e902301fd0206025810b02d60342007c04b007601fc040804b0b8212dc0b58098800702b4025807f061a035c3a88081010a000c007873722ae12c409540ad809601fc18680d70ea20204001873701f1000e0258085128e210c03e800d0ada000c2fe40858ff616dc421403b8096085c4ea4031809600c4057808508560424512803b095613844b14043809602b406f801d010a1fec277869b008633b408c40df8ea20f3418680de82471fdc6e2884480532d4c01440678dd2181c26c84d700532144382877d06520c9c01440378096013445283050616031c0768067019600dc232800f0246049208bc04b027618bc08b85f70bf2) (q (ReplayFast.packedGroup 4 0x21e47c98e290792003c01680671eb2196c29a8449123e004c0358005008a204409692430b4214dc24d877d0df212b407590e9046e3ba2002c173002200140058009000e066c43c800f002601ac016865300d202cc01c856f004d004e0788004801f00040458173000a00cc02f800300221b1471483c91f2621e400585dd00ee011465285b91021002e00a808b02e6017c00880030066000406780170d8a54a443c92670916154c9b090510792014c49185370af62042004c1af002205cc0cd8009000a0044001819b0016003c025806b002600640228041025a000c02f8173005a02840644019800a000404580df00961d2408580990119004e00280df003a04dc277810f0c32039408c803d01f60344017816d01da03fc6c0814b029a04f2007c001011600140018011009601ac362800f1a0a016a007c0010116001406f8109028201940b584bd010a004c00e80c5010e088c0a1400b802205cc0cd80c30013463402d4005802a0014001801b0fbe022c02c86f1003201ac0048d21000d0026045800b008a006c004800f0071002600081730006017c044800b0032006c045805902ea084c37887df004a0024016819b2a52175481a8535216a3e4c427891f0206112200cc001000605cc02f801b00160114045805902ea084c37887df0112) (ReplayFast.packedGroup 1 0x5cc0088001001a016a000c1af0002022c0b98003002200cc02f800b0012001c362819b01b6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473542 : (runProg 6 (evenMask 217) (s2473542,get4 s2473542 0) p2473542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h44 h45 h52 h58 h59 h63 h64 h76 h122 h125 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2473542 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2845,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,(R Z3998 u45 45),Z902,Z902⟩,Z1532,Z2170⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z4067,Z1037,Z1037⟩,(R u1 Z1649 1),Z2380⟩,⟨⟨(R Z522 u76 76),Z3524,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1194,(R (R Z4137 u45 45) u60 60),Z1194,Z1194⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2548⟩,⟨⟨(R u71 Z730 71),Z3929,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1387,(R u7 Z1971 7),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2888,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,(R Z4016 u76 76),Z937,Z937⟩,(R u63 Z1553 63),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z373 1),Z3308,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z4084,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,Z2421⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3665,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u57 Z1229 57),Z4156,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1840,Z2594⟩,⟨⟨Z781,Z3948,Z781,Z781⟩,(R Z1425 u76 76),Z2017,Z2764⟩⟩,⟨⟨⟨Z161,Z2907,Z161,Z161⟩,⟨(R (R Z973 u52 52) u148 148),Z4033,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R (R Z1609 u64 64) u160 160),(R u125 Z2305 125)⟩,⟨⟨Z433,Z3352,Z433,Z433⟩,⟨(R u7 Z1116 7),Z4102,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1742,Z2465⟩,⟨⟨(R u6 Z648 6),Z3868,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1307,Z1889,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3964,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,Z2049,Z2790⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3102 u122 122) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4050,Z998,Z998⟩,Z1625,(R Z2354 u45 45)⟩,⟨⟨Z477,Z3424,Z477,Z477⟩,⟨(R u71 Z1156 71),Z4119,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1775,Z2484⟩,⟨⟨(R u7 Z688 7),Z3913,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1354,(R u6 Z1925 6),Z2688⟩,⟨⟨Z873,Z3982,Z873,Z873⟩,Z1510,Z2124,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2857 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z4002,Z909,Z909⟩,(R u63 Z1538 63),(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u125 Z3193 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z4071,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1656 1),(R u63 Z2388 63)⟩,⟨⟨Z529,Z3553,Z529,Z529⟩,⟨Z1202,Z4142,Z1202,Z1202⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z745,(R Z3933 u60 60),Z745,Z745⟩,(R Z1401 u60 60),(R u71 Z1991 71),(R u125 Z2734 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2893,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,(R Z4020 u76 76),Z947,Z947⟩,Z1565,Z2254⟩,⟨⟨(R u1 Z382 1),(R Z3312 u127 127),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),Z4088,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1716,(R Z2433 u127 127)⟩,⟨⟨Z612,Z3696,Z612,Z612⟩,⟨(R u57 Z1235 57),(R Z4162 u60 60),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1847,(R (R Z2617 u52 52) u179 179)⟩,⟨⟨(R Z791 u76 76),Z3952,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1433,Z2025,Z2768⟩⟩,⟨⟨⟨(R Z189 u76 76),Z2911,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z977 u52 52) u148 148),Z4037,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R (R Z1613 u64 64) u160 160),(R u125 Z2318 125)⟩,⟨⟨Z442,Z3375,Z442,Z442⟩,⟨(R u7 Z1124 7),Z4106,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,Z2469⟩,⟨⟨(R u70 Z661 70),Z3901,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1318 u89 89) u122 122),(R Z1900 u69 69),Z2676⟩,⟨⟨Z845,Z3968,Z845,Z845⟩,Z1491,Z2060,Z2794⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u125 (R u121 Z3137 121) 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,(R Z4054 u45 45),Z1002,Z1002⟩,Z1630,Z2359⟩,⟨⟨Z484,Z3445,Z484,Z484⟩,⟨Z1168,Z4124,Z1168,Z1168⟩,Z1783,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z701 7),Z3917,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1941 70),Z2692⟩,⟨⟨Z880,Z3986,Z880,Z880⟩,Z1514,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z4006,Z924,Z924⟩,(R u63 Z1543 63),Z2201⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3210 u122 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4075,Z1057,Z1057⟩,(R u65 Z1679 65),(R u63 Z2399 63)⟩,⟨⟨Z538,Z3613,Z538,Z538⟩,⟨Z1212,Z4147,Z1212,Z1212⟩,Z1829,Z2580⟩,⟨⟨Z755,Z3940,Z755,Z755⟩,Z1406,(R u71 Z1999 71),Z2755⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2897,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,(R Z4024 u76 76),Z952,Z952⟩,(R Z1582 u127 127),Z2261⟩,⟨⟨(R u65 Z396 65),Z3318,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),(R Z4093 u45 45),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,Z2439⟩,⟨⟨(R Z627 u69 69),Z3756,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1277,Z1851,Z2626⟩,⟨⟨(R u1 Z800 1),Z3956,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1453 u61 61) u157 157),Z2035,Z2778⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z4041,Z981,Z981⟩,Z1617,Z2340⟩,⟨⟨Z453,Z3382,Z453,Z453⟩,⟨(R u71 Z1142 71),(R Z4110 u60 60),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,Z2473⟩,⟨⟨(R u70 Z670 70),Z3905,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1322,(R u6 Z1912 6),Z2680⟩,⟨⟨Z856,Z3972,Z856,Z856⟩,Z1496,(R u57 Z2067 57),Z2801⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u125 (R u121 Z3150 121) 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z4058,Z1013,Z1013⟩,Z1635,Z2366⟩,⟨⟨Z493,Z3488,Z493,Z493⟩,⟨Z1176,Z4128,Z1176,Z1176⟩,Z1794,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z714 71),(R Z3921 u45 45),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1375,(R u70 Z1949 70),Z2696⟩,⟨⟨Z889,Z3990,Z889,Z889⟩,Z1522,Z2156,(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,(R Z4010 u60 60),Z929,Z929⟩,(R u63 Z1547 63),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3304,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z4080,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1696,Z2412⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3642,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u57 Z1220 57),Z4151,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1834,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z763,(R Z3944 u76 76),Z763,Z763⟩,Z1414,(R u71 Z2004 71),Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z957,(R Z4028 u76 76),Z957,Z957⟩,Z1587,(R Z2273 u76 76)⟩,⟨⟨Z421,Z3323,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4097,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z641 6),Z3817,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1293 u58 58) u154 154),Z1879,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z808 1),Z3960,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1482,Z2042,Z2783⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3098,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z988,(R Z4045 u60 60),Z988,Z988⟩,Z1621,Z2345⟩,⟨⟨(R Z468 u76 76),Z3388,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u71 Z1150 71),Z4115,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,Z2478⟩,⟨⟨(R u70 Z677 70),Z3909,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1920 6),Z2684⟩,⟨⟨Z866,Z3976,Z866,Z866⟩,Z1502,(R u57 Z2080 57),Z2806⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z4063,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1639,Z2371⟩,⟨⟨Z513,Z3505,Z513,Z513⟩,⟨Z1186,(R Z4133 u45 45),Z1186,Z1186⟩,Z1798,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z723 71),Z3925,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1380,Z1958,Z2707⟩,⟨⟨Z896,Z3994,Z896,Z896⟩,Z1528,(R (R Z2166 u105 105) u122 122),Z2836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2853 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,Z3999,Z903,Z903⟩,Z1533,Z2183⟩,⟨⟨(R u71 Z311 71),(R u125 Z3186 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,(R Z4068 u45 45),Z1041,Z1041⟩,(R u1 Z1650 1),Z2381⟩,⟨⟨(R Z524 u76 76),Z3545,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1196,(R Z4138 u45 45),Z1196,Z1196⟩,(R (R Z1821 u44 44) u164 164),Z2560⟩,⟨⟨(R u71 Z732 71),Z3930,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1389,(R u7 Z1978 7),(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2889,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,(R Z4017 u76 76),Z939,Z939⟩,Z1561,Z2250⟩,⟨⟨(R u1 Z376 1),Z3309,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z4085,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,(R Z2429 u127 127)⟩,⟨⟨Z607,Z3670,Z607,Z607⟩,⟨(R u57 Z1231 57),Z4158,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1842,Z2610⟩,⟨⟨(R Z786 u76 76),Z3949,(R Z786 u76 76),(R Z786 u76 76)⟩,(R Z1426 u76 76),Z2019,Z2765⟩⟩,⟨⟨⟨Z163,Z2908,Z163,Z163⟩,⟨(R (R Z974 u52 52) u148 148),Z4034,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R (R Z1610 u64 64) u160 160),(R u125 Z2310 125)⟩,⟨⟨Z434,Z3359,Z434,Z434⟩,⟨(R u7 Z1118 7),Z4103,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1743,Z2466⟩,⟨⟨(R u6 Z650 6),Z3896,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1309,Z1890,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3965,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,Z2051,Z2791⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3103 u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4051,Z999,Z999⟩,Z1626,Z2356⟩,⟨⟨Z478,Z3427,Z478,Z478⟩,⟨Z1158,(R Z4120 u60 60),Z1158,Z1158⟩,Z1777,Z2485⟩,⟨⟨(R u7 Z691 7),Z3914,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1356,(R u70 Z1935 70),Z2689⟩,⟨⟨Z875,Z3983,Z875,Z875⟩,Z1511,Z2126,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2858 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z4003,Z911,Z911⟩,Z1539,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z315,Z3198,Z315,Z315⟩,⟨(R Z1054 u69 69),Z4072,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1658 1),Z2389⟩,⟨⟨Z532,Z3582,Z532,Z532⟩,⟨Z1204,Z4143,Z1204,Z1204⟩,Z1826,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z746,(R Z3934 u60 60),Z746,Z746⟩,Z1402,(R u71 Z1993 71),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2894,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z948,(R Z4021 u76 76),Z948,Z948⟩,Z1566,Z2255⟩,⟨⟨(R u1 Z383 1),(R Z3313 u127 127),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1091 70),Z4090,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,(R Z2434 u127 127)⟩,⟨⟨Z613,Z3703,Z613,Z613⟩,⟨Z1237,Z4163,Z1237,Z1237⟩,Z1848,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z792,Z3953,Z792,Z792⟩,(R (R Z1450 u61 61) u157 157),Z2028,Z2770⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2926 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z978,Z4038,Z978,Z978⟩,Z1614,(R u125 Z2322 125)⟩,⟨⟨Z443,Z3376,Z443,Z443⟩,⟨(R u7 Z1127 7),Z4107,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1747,Z2470⟩,⟨⟨(R u70 Z664 70),Z3902,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1319 u89 89) u122 122),(R Z1901 u69 69),Z2677⟩,⟨⟨Z847,Z3969,Z847,Z847⟩,Z1492,Z2061,Z2796⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 (R u121 Z3138 121) 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4055,Z1003,Z1003⟩,Z1632,Z2360⟩,⟨⟨Z486,Z3446,Z486,Z486⟩,⟨Z1170,Z4125,Z1170,Z1170⟩,Z1784,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z704 7),Z3918,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1944 70),Z2693⟩,⟨⟨Z882,Z3987,Z882,Z882⟩,Z1518,(R (R Z2142 u58 58) u170 170),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z4007,Z925,Z925⟩,(R u63 Z1544 63),Z2203⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3301,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z4077,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2401 63)⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3632,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,⟨Z1213,Z4148,Z1213,Z1213⟩,Z1830,Z2583⟩,⟨⟨Z758,Z3941,Z758,Z758⟩,Z1408,(R u71 Z2000 71),Z2756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2898,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z953,(R Z4025 u76 76),Z953,Z953⟩,(R Z1583 u127 127),Z2263⟩,⟨⟨(R u65 Z399 65),Z3319,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z4094,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,Z2450⟩,⟨⟨(R Z628 u69 69),Z3765,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1286,Z1852,Z2627⟩,⟨⟨(R u1 Z802 1),Z3957,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1454 u61 61) u157 157),Z2038,Z2779⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3095,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z982,Z4042,Z982,Z982⟩,Z1618,Z2341⟩,⟨⟨Z454,Z3384,Z454,Z454⟩,⟨(R u71 Z1144 71),Z4111,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1752,Z2474⟩,⟨⟨(R u70 Z673 70),Z3906,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1330,(R u6 Z1914 6),Z2681⟩,⟨⟨Z858,(R Z3973 u60 60),Z858,Z858⟩,Z1497,(R u57 Z2072 57),Z2803⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R u125 Z3155 125) u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1015,Z4059,Z1015,Z1015⟩,Z1636,Z2367⟩,⟨⟨Z495,Z3489,Z495,Z495⟩,⟨Z1178,(R Z4129 u60 60),Z1178,Z1178⟩,Z1795,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z717 71),(R Z3922 u45 45),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1376,(R u70 Z1950 70),Z2698⟩,⟨⟨Z892,Z3991,Z892,Z892⟩,Z1523,Z2158,(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z4011,Z931,Z931⟩,(R u63 Z1549 63),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3305,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),(R Z4081 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1698,Z2413⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3645,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u57 Z1223 57),Z4153,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1836,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z768,Z3945,Z768,Z768⟩,Z1416,Z2005,Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2903,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z962,(R (R Z4029 u60 60) u76 76),Z962,Z962⟩,Z1589,(R Z2274 u76 76)⟩,⟨⟨Z424,Z3324,Z424,Z424⟩,⟨Z1105,Z4098,Z1105,Z1105⟩,Z1733,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z642 6),Z3823,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1294 u58 58) u154 154),Z1880,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z809 1),(R Z3961 u45 45),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1483,Z2043,Z2784⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3099 u122 122) u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,Z4046,Z990,Z990⟩,Z1622,Z2346⟩,⟨⟨(R Z469 u76 76),Z3413,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u71 Z1152 71),Z4116,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1768,Z2479⟩,⟨⟨(R u70 Z679 70),Z3910,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1921 6),Z2685⟩,⟨⟨Z868,(R Z3979 u76 76),Z868,Z868⟩,Z1506,(R Z2086 u45 45),Z2807⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4064,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1640,Z2372⟩,⟨⟨Z516,Z3517,Z516,Z516⟩,⟨Z1187,(R Z4134 u45 45),Z1187,Z1187⟩,Z1799,Z2511⟩,⟨⟨(R u71 Z726 71),Z3926,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1381,(R u7 Z1962 7),Z2710⟩,⟨⟨Z897,Z3995,Z897,Z897⟩,Z1529,(R (R Z2167 u105 105) u122 122),Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2854 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,Z4000,Z905,Z905⟩,Z1534,Z2185⟩,⟨⟨(R u71 Z312 71),(R u125 Z3187 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4069,Z1043,Z1043⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨(R Z525 u76 76),Z3546,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1198,Z4140,Z1198,Z1198⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z735,Z3931,Z735,Z735⟩,Z1392,(R Z1979 u167 167),Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2890,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,(R Z4018 u76 76),Z942,Z942⟩,Z1562,Z2251⟩,⟨⟨(R u1 Z377 1),Z3310,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1079 u150 150),Z4086,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1710,(R Z2431 u127 127)⟩,⟨⟨Z609,Z3689,Z609,Z609⟩,⟨(R u57 Z1232 57),(R Z4159 u60 60),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1843,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z787 u76 76),Z3950,(R Z787 u76 76),(R Z787 u76 76)⟩,(R Z1427 u76 76),Z2022,Z2766⟩⟩,⟨⟨⟨Z164,Z2909,Z164,Z164⟩,⟨(R (R Z975 u52 52) u148 148),Z4035,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R (R Z1611 u64 64) u160 160),(R u125 Z2312 125)⟩,⟨⟨Z437,Z3372,Z437,Z437⟩,⟨(R u7 Z1120 7),(R Z4104 u45 45),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1744,Z2467⟩,⟨⟨(R u6 Z651 6),Z3897,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1312,Z1892,Z2674⟩,⟨⟨(R u65 Z830 65),Z3966,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,Z2054,Z2792⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3104 u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4052,Z1000,Z1000⟩,Z1627,Z2357⟩,⟨⟨Z480,Z3441,Z480,Z480⟩,⟨Z1163,Z4121,Z1163,Z1163⟩,Z1778,Z2486⟩,⟨⟨(R u7 Z697 7),Z3915,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1365,(R u70 Z1938 70),Z2690⟩,⟨⟨Z876,Z3984,Z876,Z876⟩,Z1512,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z4004,Z913,Z913⟩,Z1540,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3199,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1055 u69 69),Z4073,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1670 65),(R u63 Z2390 63)⟩,⟨⟨Z533,Z3586,Z533,Z533⟩,⟨Z1207,(R Z4144 u60 60),Z1207,Z1207⟩,Z1827,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z751,Z3935,Z751,Z751⟩,Z1403,(R u71 Z1994 71),Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2895,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,(R Z4022 u76 76),Z950,Z950⟩,Z1571,Z2257⟩,⟨⟨(R u1 Z386 1),(R Z3314 u127 127),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z4091,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,Z2435⟩,⟨⟨Z618,Z3746,Z618,Z618⟩,⟨Z1269,(R Z4165 u60 60),Z1269,Z1269⟩,Z1849,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z795 1),Z3954,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1451 u61 61) u157 157),Z2033,Z2771⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2927 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,(R Z4039 u45 45),Z979,Z979⟩,Z1615,(R Z2324 u105 105)⟩,⟨⟨Z446,Z3378,Z446,Z446⟩,⟨(R u7 Z1129 7),Z4108,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1748,Z2471⟩,⟨⟨(R u70 Z667 70),(R Z3903 u76 76),(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1320 u89 89) u122 122),(R Z1902 u69 69),Z2678⟩,⟨⟨Z849,Z3970,Z849,Z849⟩,Z1493,Z2062,Z2797⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u125 (R u121 Z3148 121) 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z4056,Z1004,Z1004⟩,Z1633,Z2361⟩,⟨⟨Z487,Z3470,Z487,Z487⟩,⟨Z1172,Z4126,Z1172,Z1172⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z706 7),Z3919,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1373 u123 123),(R u70 Z1946 70),Z2694⟩,⟨⟨Z884,Z3988,Z884,Z884⟩,Z1519,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2882 u52 52) u184 184),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z4008,Z926,Z926⟩,Z1545,Z2205⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3302,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1065 6),Z4078,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,Z2409⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3635,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1214,Z4149,Z1214,Z1214⟩,Z1832,Z2586⟩,⟨⟨Z760,Z3942,Z760,Z760⟩,Z1410,(R u71 Z2002 71),Z2757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2899,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,(R Z4026 u76 76),Z954,Z954⟩,(R Z1584 u127 127),Z2266⟩,⟨⟨(R u65 Z405 65),Z3320,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4095,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z633,Z3769,Z633,Z633⟩,(R (R Z1291 u58 58) u154 154),Z1864,Z2630⟩,⟨⟨(R u1 Z804 1),Z3958,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1475 u89 89),Z2039,Z2780⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3096,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z985,Z4043,Z985,Z985⟩,Z1619,Z2342⟩,⟨⟨Z457,Z3385,Z457,Z457⟩,⟨(R u71 Z1146 71),Z4113,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1754,Z2475⟩,⟨⟨(R u70 Z674 70),Z3907,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1915 6),Z2682⟩,⟨⟨Z860,(R Z3974 u60 60),Z860,Z860⟩,Z1499,(R u57 Z2074 57),Z2804⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3158,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,(R Z4060 u60 60),Z1019,Z1019⟩,Z1637,Z2368⟩,⟨⟨Z500,Z3491,Z500,Z500⟩,⟨Z1181,Z4130,Z1181,Z1181⟩,Z1796,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z720 71),Z3923,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1377,(R u70 Z1951 70),Z2699⟩,⟨⟨Z894,Z3992,Z894,Z894⟩,Z1525,Z2161,Z2833⟩⟩⟩,⟨⟨⟨⟨Z35,Z2886,Z35,Z35⟩,⟨Z933,Z4012,Z933,Z933⟩,(R u63 Z1550 63),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z368,Z3306,Z368,Z368⟩,⟨(R u6 Z1073 6),Z4082,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1701,Z2415⟩,⟨⟨Z580,Z3651,Z580,Z580⟩,⟨(R u57 Z1225 57),Z4154,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1837,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z769,Z3946,Z769,Z769⟩,Z1419,Z2011,Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2904,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z963,(R Z4030 u76 76),Z963,Z963⟩,Z1601,(R Z2275 u76 76)⟩,⟨⟨Z425,Z3325,Z425,Z425⟩,⟨Z1110,(R Z4099 u60 60),Z1110,Z1110⟩,Z1736,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3854,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1295 u58 58) u154 154),Z1883,(R Z2643 u113 113)⟩,⟨⟨(R u1 Z811 1),(R Z3962 u45 45),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1484,Z2045,Z2785⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3100 u122 122) u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z992,Z4048,Z992,Z992⟩,Z1623,Z2348⟩,⟨⟨(R Z473 u76 76),Z3415,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u71 Z1153 71),Z4117,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1769,Z2482⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1923 6),Z2686⟩,⟨⟨Z870,(R Z3980 u76 76),Z870,Z870⟩,Z1508,Z2117,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z4065,Z1034,Z1034⟩,(R u1 Z1644 1),Z2374⟩,⟨⟨Z519,Z3519,Z519,Z519⟩,⟨Z1190,(R Z4135 u45 45),Z1190,Z1190⟩,Z1800,Z2541⟩,⟨⟨(R u71 Z727 71),Z3927,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1383,(R u7 Z1965 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z898,Z3996,Z898,Z898⟩,Z1530,(R (R Z2168 u105 105) u122 122),Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2856 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z4001,Z907,Z907⟩,Z1535,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z313 71),(R u125 Z3188 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4070,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1655 1),Z2387⟩,⟨⟨Z528,Z3550,Z528,Z528⟩,⟨Z1200,Z4141,Z1200,Z1200⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z739,Z3932,Z739,Z739⟩,(R Z1400 u60 60),(R u71 Z1988 71),Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2891,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,(R Z4019 u76 76),Z945,Z945⟩,Z1563,Z2252⟩,⟨⟨(R u1 Z379 1),(R Z3311 u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),(R Z4087 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,(R Z2432 u127 127)⟩,⟨⟨Z610,Z3690,Z610,Z610⟩,⟨(R u57 Z1234 57),Z4160,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1846,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z790 u76 76),Z3951,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1428,Z2023,Z2767⟩⟩,⟨⟨⟨(R Z188 u76 76),Z2910,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z976 u52 52) u148 148),Z4036,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R (R Z1612 u64 64) u160 160),(R u125 Z2316 125)⟩,⟨⟨Z440,Z3373,Z440,Z440⟩,⟨(R u7 Z1122 7),Z4105,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1745,Z2468⟩,⟨⟨(R u6 Z653 6),Z3900,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1317 u89 89) u122 122),Z1895,Z2675⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3967,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1490,Z2059,Z2793⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u125 (R u121 Z3136 121) 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z4053,Z1001,Z1001⟩,Z1628,Z2358⟩,⟨⟨Z481,Z3443,Z481,Z481⟩,⟨Z1167,(R Z4123 u45 45),Z1167,Z1167⟩,Z1780,Z2487⟩,⟨⟨(R u7 Z700 7),Z3916,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1940 70),Z2691⟩,⟨⟨Z878,Z3985,Z878,Z878⟩,Z1513,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z4005,Z916,Z916⟩,(R u63 Z1541 63),(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3200,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),(R Z4074 u60 60),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1673 65),(R u63 Z2392 63)⟩,⟨⟨Z535,Z3602,Z535,Z535⟩,⟨Z1210,Z4145,Z1210,Z1210⟩,Z1828,Z2579⟩,⟨⟨Z752,Z3936,Z752,Z752⟩,Z1405,(R u71 Z1997 71),Z2754⟩⟩,⟨⟨⟨Z88,Z2896,Z88,Z88⟩,⟨Z951,(R (R Z4023 u45 45) u76 76),Z951,Z951⟩,Z1572,Z2260⟩,⟨⟨(R Z391 u137 137),Z3317,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1095 70),Z4092,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,Z2437⟩,⟨⟨Z619,Z3749,Z619,Z619⟩,Z1274,Z1850,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z798 1),Z3955,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1452 u61 61) u157 157),Z2034,Z2776⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2928 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z980,Z4040,Z980,Z980⟩,Z1616,Z2329⟩,⟨⟨Z447,Z3380,Z447,Z447⟩,⟨(R u71 Z1139 71),Z4109,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1749,Z2472⟩,⟨⟨(R u70 Z668 70),(R Z3904 u76 76),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1321 u122 122),Z1905,Z2679⟩,⟨⟨Z854,Z3971,Z854,Z854⟩,Z1494,Z2063,Z2800⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 (R u121 Z3149 121) 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1006,Z4057,Z1006,Z1006⟩,Z1634,Z2362⟩,⟨⟨Z490,Z3472,Z490,Z490⟩,⟨Z1174,Z4127,Z1174,Z1174⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨(R Z709 u143 143),Z3920,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1947 70),Z2695⟩,⟨⟨Z886,Z3989,Z886,Z886⟩,Z1520,Z2154,(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2883 u64 64) u184 184),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,(R Z4009 u60 60),Z928,Z928⟩,Z1546,Z2214⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3303,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z4079,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1695,Z2410⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3641,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1215,(R Z4150 u60 60),Z1215,Z1215⟩,Z1833,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z761,(R Z3943 u76 76),Z761,Z761⟩,Z1412,(R u71 Z2003 71),Z2758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z956,(R Z4027 u76 76),Z956,Z956⟩,(R Z1586 u127 127),(R Z2271 u76 76)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3321,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1102 70),Z4096,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z635 6),Z3816,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1292 u58 58) u154 154),(R (R Z1874 u5 5) u45 45),Z2639⟩,⟨⟨(R u1 Z806 1),Z3959,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,Z2040,Z2782⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3097,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z4044,Z986,Z986⟩,Z1620,Z2343⟩,⟨⟨Z466,Z3386,Z466,Z466⟩,⟨(R u71 Z1148 71),(R Z4114 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,Z2476⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1918 6),Z2683⟩,⟨⟨Z863,Z3975,Z863,Z863⟩,Z1500,(R u57 Z2078 57),Z2805⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3178,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z4061,Z1022,Z1022⟩,Z1638,Z2369⟩,⟨⟨Z512,Z3495,Z512,Z512⟩,⟨Z1184,(R Z4132 u45 45),Z1184,Z1184⟩,Z1797,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z721 71),Z3924,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1378,Z1952,Z2700⟩,⟨⟨Z895,Z3993,Z895,Z895⟩,Z1526,(R (R Z2164 u105 105) u122 122),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2887,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,(R Z4015 u76 76),Z935,Z935⟩,(R u63 Z1552 63),(R Z2221 u123 123)⟩,⟨⟨(R u1 Z370 1),Z3307,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z4083,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1704,Z2419⟩,⟨⟨Z592,Z3661,Z592,Z592⟩,⟨(R u57 Z1226 57),(R Z4155 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1839,(R Z2593 u122 122)⟩,⟨⟨Z775,Z3947,Z775,Z775⟩,(R Z1422 u76 76),Z2016,Z2762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2906,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z972 u148 148),Z4032,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1608 u160 160),Z2304⟩,⟨⟨Z431,Z3327,Z431,Z431⟩,⟨(R u7 Z1113 7),Z4100,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1741,Z2464⟩,⟨⟨(R u6 Z647 6),Z3866,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1306,Z1886,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z814 u145 145),Z3963,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1485,Z2048,Z2786⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3101 u122 122) u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z994,Z4049,Z994,Z994⟩,Z1624,(R Z2351 u45 45)⟩,⟨⟨Z474,Z3417,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4118,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1774,Z2483⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,Z1353,(R u6 Z1924 6),Z2687⟩,⟨⟨Z872,Z3981,Z872,Z872⟩,Z1509,Z2122,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z4066,Z1035,Z1035⟩,(R u1 Z1647 1),Z2377⟩,⟨⟨(R Z521 u76 76),Z3522,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1191,(R Z4136 u45 45),Z1191,Z1191⟩,Z1812,Z2547⟩,⟨⟨(R u71 Z729 71),Z3928,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1386,(R u7 Z1967 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z900,(R Z3997 u45 45),Z900,Z900⟩,Z1531,(R Z2169 u122 122),Z2844⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473542 ok2473542)
