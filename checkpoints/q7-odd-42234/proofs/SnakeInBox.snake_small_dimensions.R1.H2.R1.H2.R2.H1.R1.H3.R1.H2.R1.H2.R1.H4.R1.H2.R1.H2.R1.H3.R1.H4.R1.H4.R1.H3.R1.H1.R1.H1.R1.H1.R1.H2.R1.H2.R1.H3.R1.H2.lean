import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2449439 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16040730801) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 11274616849) (lf 3422855203) (lf 3422855203)) (lf 33539064504349) (lf 51132995510293)) (node (node (lf 385041) (lf 141304359002337) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 136351522422836) (lf 128105521160359) (lf 128105521160359)) (lf 1144019321196232862) (lf 14899962058)) (node (node (lf 7822230220957683957892) (lf 3244331) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 138554169589866) (lf 7449468971) (lf 7449468971)) (lf 7822338331541218279556) (lf 811075)) (node (node (lf 1286173) (lf 11274616837) (lf 1286173) (lf 1286173)) (lf 4228177943) (lf 981897982156300482) (lf 495455339820105802))) (node (node (node (lf 1597603) (lf 1153051262549885104) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 1835025) (lf 29140078338083) (lf 29140078338083)) (lf 106115557187741) (lf 51682885648454)) (node (node (lf 1187857) (lf 9482770506747171569856) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 117660629778496) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171377) (lf 52232909938767)) (node (node (lf 963857191877664902) (lf 3342661) (lf 963857191877664902) (lf 963857191877664902)) (lf 1450033) (lf 118210990497987) (lf 130307766132933)) (node (node (lf 12684861589) (lf 1835013) (lf 12684861589) (lf 12684861589)) (lf 8120639513) (lf 15906480325) (lf 59930565189677))) (node (node (node (lf 1122439) (lf 141303956054201) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 109961363914776) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 123709622509721)) (node (node (lf 5570224147) (lf 3244301) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064430763) (lf 139651399532616) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644342851) (lf 140202833862863)) (node (node (lf 88520954912905) (lf 3195229) (lf 88520954912905) (lf 88520954912905)) (lf 434227) (lf 128106595147913) (lf 495453140192641062)) (node (node (lf 12819112095) (lf 10200743943) (lf 12819112095) (lf 12819112095)) (lf 106115288604825) (lf 13893198023) (lf 16980484325))) (node (node (node (lf 630789) (lf 2089087) (lf 630789) (lf 630789)) (node (lf 92370185240710) (lf 119858042454056) (lf 92370185240710) (lf 92370185240710)) (lf 69823216705583) (lf 9150593986187843240088)) (node (node (lf 83417800140907063963435012) (lf 3227927) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992683) (lf 15034171482) (lf 12684992683) (lf 12684992683)) (lf 55530505183301) (lf 141302345490641)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 270246767524986900) (lf 50033081278531) (lf 15638241481)) (node (node (lf 123705863954589) (lf 14630469639) (lf 123705863954589) (lf 123705863954589)) (lf 279256166205571098) (lf 15101206729) (lf 13503584176538449985582)))) (node (node (node (node (lf 286739) (lf 17248919761) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 12482723857) (lf 6644097059) (lf 6644097059)) (lf 35738221977645) (lf 414377900465750036)) (node (node (lf 647199) (lf 17249067201) (lf 647199) (lf 647199)) (node (lf 101716705222793) (lf 109963645616186) (lf 101716705222793) (lf 101716705222793)) (lf 292768064666468384) (lf 14698496154)) (node (node (lf 47830433718291) (lf 3211569) (lf 47830433718291) (lf 47830433718291)) (node (lf 4058562945784431853606) (lf 139654889193596) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 8412670172896167501956) (lf 1876069)) (node (node (lf 6241361947) (lf 12482723845) (lf 6241361947) (lf 6241361947)) (lf 34088618868758) (lf 7315497035) (lf 495454789460115498))) (node (node (node (lf 172037) (lf 6577340466) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 15704342545) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 423386199232135190)) (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (node (lf 96218878664867) (lf 128655746220096) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728417) (lf 69825364451359)) (node (node (lf 13745439023113) (lf 3162443) (lf 13745439023113) (lf 13745439023113)) (lf 11215908654132681342992) (lf 963880284776317062) (lf 129757943210180)) (node (node (lf 2214846487) (lf 15704342533) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 6376005711) (lf 68726792429613))) (node (node (node (lf 40134926082057) (lf 68726792364093) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 15033630744) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564735) (lf 123709622493385)) (node (node (lf 10134659219) (lf 3162383) (lf 10134659219) (lf 10134659219)) (node (lf 3288703019) (lf 125358553464916) (lf 3288703019) (lf 3288703019)) (lf 5570650179) (lf 122610245099679)) (node (node (lf 119307280490633) (lf 3244383) (lf 119307280490633) (lf 119307280490633)) (lf 483379) (lf 128107668906181) (lf 1908841)) (node (node (lf 14966579355) (lf 12080021511) (lf 14966579355) (lf 14966579355)) (lf 864792845361676440) (lf 16040714439) (lf 16980484269))) (node (node (node (lf 9887797121271134814212) (lf 8523595838) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 136350717116456) (lf 26940786663461) (lf 26940786663461)) (lf 96114251527134608856825886) (lf 52233044189267)) (node (node (lf 99516071190675) (lf 3244315) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 138553095848026) (lf 15906250925) (lf 15906250925)) (lf 97926681079912863791333380) (lf 141302345441441)) (node (node (lf 10404369013426366930962) (lf 3187075) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103916265447589) (lf 12175328513094859710530) (lf 128108474212521)) (node (node (lf 106113677893785) (lf 15301640199) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559963) (lf 5704933443) (lf 17114718415)))) (node (node (node (node (lf 1204357) (lf 17248886961) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 13422362641) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 118761551593620)) (node (node (lf 1695889) (lf 141304224751809) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 15033909306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421857) (lf 51133398294557)) (node (node (lf 5838659603) (lf 3178813) (lf 5838659603) (lf 5838659603)) (lf 16040468655) (lf 47834058006599) (lf 59930430971973)) (node (node (lf 4093878293) (lf 13422362629) (lf 4093878293) (lf 4093878293)) (lf 3825639465) (lf 6241755205) (lf 130857723322570))) (node (node (node (lf 1220741) (lf 17047683286) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 16912449553) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 14967038103)) (node (node (lf 1712273) (lf 3293443) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 116561655005256) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545760) (lf 12913288357382577569822)) (node (node (lf 252215324504653832) (lf 3342667) (lf 252215324504653832) (lf 252215324504653832)) (lf 106114751783081) (lf 40136939708425) (lf 129757741613220)) (node (node (lf 4228112411) (lf 16912449541) (lf 4228112411) (lf 4228112411)) (lf 66524816023577) (lf 7449731147) (lf 16980484331))) (node (node (node (lf 110512261243017) (lf 68726725247036) (lf 110512261243017) (lf 110512261243017)) (node (lf 2751782947) (lf 138548666662936) (lf 2751782947) (lf 2751782947)) (lf 4362592303) (lf 119311307448473)) (node (node (lf 1220629) (lf 3293455) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 139652204838996) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 8265145767599913156766)) (node (node (lf 7969714099905612644488) (lf 3342687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840787) (lf 8560262142083443769540) (lf 8121032777)) (node (node (lf 8191210140627843104918) (lf 12885426183) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116998273120665752) (lf 1513254010252525584) (lf 1957999))) (node (node (node (lf 1286277) (lf 17249067231) (lf 1286277) (lf 1286277)) (node (lf 2066251531580122365960) (lf 105565196386356) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 140200686117039) (lf 51133398278171)) (node (node (lf 117110136283283) (lf 3244321) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 16644833400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907571876035) (lf 1153045214564843680)) (node (node (lf 120407060603027) (lf 1089543) (lf 120407060603027) (lf 120407060603027)) (lf 103366442524836) (lf 129206509478091) (lf 136904835670185)) (node (node (lf 7084274890716363292816) (lf 16643981319) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466222637210) (lf 5839151123) (lf 1144045712696787118)))) (node (node (node (node (lf 1335431) (lf 1153052362330144944) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 14362001425) (lf 1351717) (lf 1351717)) (lf 95509714830349899919622172) (lf 118761551593620)) (node (node (lf 1433759) (lf 17249018081) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 138550948364346) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744825) (lf 68725718556701)) (node (node (lf 118207768879251) (lf 3350935) (lf 118207768879251) (lf 118207768879251)) (lf 12819226791) (lf 5839052867) (lf 486445941139456068)) (node (node (lf 10537361557) (lf 14362001413) (lf 10537361557) (lf 10537361557)) (lf 4362543129) (lf 13758980293) (lf 130857655943338))) (node (node (node (lf 73735) (lf 17249018041) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 92369177608216) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 136903762043093)) (node (node (lf 3422724115) (lf 3211529) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 125357748158536) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 123710025195679)) (node (node (lf 84122774184073) (lf 3342673) (lf 84122774184073) (lf 84122774184073)) (lf 11879686313) (lf 468418346611163144) (lf 6644359207)) (node (node (lf 6375858207) (lf 139271) (lf 6375858207) (lf 6375858207)) (lf 136902151184565) (lf 4058707078566841499718) (lf 130307900350669))) (node (node (node (lf 237585) (lf 17181941948) (lf 237585) (lf 237585)) (node (lf 3154436131) (lf 105564391079976) (lf 3154436131) (lf 3154436131)) (lf 69823350956063) (lf 136904298930329)) (node (node (lf 29139004497941) (lf 3227925) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 128657222615126) (lf 7315234853) (lf 7315234853)) (lf 55530236715075) (lf 9371950412022486253726)) (node (node (lf 7969822190145161560200) (lf 3309933) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 29140480991253) (lf 8560262142083443769480) (lf 66527500738601)) (node (node (lf 35736342732825) (lf 14227767303) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399003) (lf 15101206735) (lf 69826438324303))) (node (node (node (lf 1679517) (lf 17114718399) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750308872) (lf 119858847760436) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 864796144299262110) (lf 423388948615217178)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 136354743648356) (lf 4228259887) (lf 4228259887)) (lf 117111747322053) (lf 7181475939)) (node (node (lf 120409073901723) (lf 1089553) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163456660) (lf 120410416439491) (lf 61030211084331)) (node (node (lf 8265006124671490523280) (lf 17046683655) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1548349) (lf 1744981) (lf 16040960177))))) (node (node (node (node (node (lf 286725) (lf 17248919785) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 11275477032) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 50583239802948)) (node (node (lf 647185) (lf 141304359002305) (lf 647185) (lf 647185)) (node (lf 101716705222821) (lf 138550545711156) (lf 101716705222821) (lf 101716705222821)) (lf 1581121) (lf 122060489179290)) (node (node (lf 7822230220957885309060) (lf 3260715) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 139653681234026) (lf 4228243495) (lf 4228243495)) (lf 8412634141899923931268) (lf 811043)) (node (node (lf 2214830107) (lf 11275378728) (lf 2214830107) (lf 2214830107)) (lf 34088618967078) (lf 1053955576194228418) (lf 495455339820105770))) (node (node (node (lf 873787397950718084) (lf 811091) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 1835153) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472891) (lf 51682885648406)) (node (node (lf 139273) (lf 3162371) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 119859653066816) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171361) (lf 69825364451415)) (node (node (lf 963857191810515078) (lf 3211591) (lf 963857191810515078) (lf 963857191810515078)) (lf 35737416622121) (lf 118211393167559) (lf 130307766132901)) (node (node (lf 846764701413228692) (lf 1835141) (lf 846764701413228692) (lf 846764701413228692)) (lf 35737953542185) (lf 1062963875027697860) (lf 68726792478797))) (node (node (node (lf 1237127) (lf 136904835801273) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 136903762043081)) (node (node (lf 3422773267) (lf 3260685) (lf 3422773267) (lf 3422773267)) (node (lf 1053944578930204834) (lf 117661971955796) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033746499) (lf 140202833862815)) (node (node (lf 101715631349909) (lf 3277149) (lf 101715631349909) (lf 101715631349909)) (lf 3959857203) (lf 119311039013061) (lf 57181181886502)) (node (node (lf 14966595743) (lf 10201653272) (lf 14966595743) (lf 14966595743)) (lf 136902151184553) (lf 14966972619) (lf 15906676941))) (node (node (node (lf 368669) (lf 69826438225983) (lf 368669) (lf 368669)) (node (lf 95668787273862) (lf 15033761832) (lf 95668787273862) (lf 95668787273862)) (lf 69823216705567) (lf 9150562459341049888920)) (node (node (lf 83418980732527781374738436) (lf 3277079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218155) (lf 125358956118106) (lf 15906218155) (lf 15906218155)) (lf 55531042054213) (lf 123710025113761)) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 252230719546621972) (lf 58829979639883) (lf 15638241449)) (node (node (lf 106113677910169) (lf 14630838362) (lf 106113677910169) (lf 106113677910169)) (lf 270248416591036442) (lf 8265082710607389065360) (lf 17114718443)))) (node (node (node (node (lf 548883) (lf 17248919729) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 12483436602) (lf 3422904355) (lf 3422904355)) (lf 35738221977629) (lf 50583239688212)) (node (node (lf 9961593105864873607174) (lf 141304358772929) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 116560715481146) (lf 128105521225897) (lf 128105521225897)) (lf 292768064398032928) (lf 122060489179290)) (node (node (lf 2080579607) (lf 3244337) (lf 2080579607) (lf 2080579607)) (lf 11879702699) (lf 1630279) (lf 59930162520133)) (node (node (lf 2214830101) (lf 12483338298) (lf 2214830101) (lf 2214830101)) (lf 34088216215574) (lf 5436448837) (lf 131407546245323))) (node (node (node (lf 303109) (lf 2089209) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 15704662122) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 14967054551)) (node (node (lf 1187977) (lf 3227907) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 136352327729216) (lf 102816082665643) (lf 102816082665643)) (lf 106115288670369) (lf 69825364418639)) (node (node (lf 18143619768329) (lf 3195211) (lf 18143619768329) (lf 18143619768329)) (lf 97318524526761) (lf 963883583378350214) (lf 129757943210148)) (node (node (lf 4228128799) (lf 15704563818) (lf 4228128799) (lf 4228128799)) (lf 66524279119913) (lf 7449747535) (lf 13429720636300764741676))) (node (node (node (lf 79790579942186610048679940) (lf 8389492828) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 125354526933016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592315) (lf 136904298930389)) (node (node (lf 10403094675) (lf 3211535) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 128657088397396) (lf 3020251173) (lf 3020251173)) (lf 3615931174303144902723) (lf 140202699612367)) (node (node (lf 119309428007061) (lf 3277151) (lf 119309428007061) (lf 119309428007061)) (lf 417827) (lf 119310502109321) (lf 8121032805)) (node (node (lf 12819095703) (lf 12080701492) (lf 12819095703) (lf 12819095703)) (lf 1116998273120764072) (lf 16040845519) (lf 139104127590605))) (node (node (node (lf 1286289) (lf 69826371108926) (lf 1286289) (lf 1286289)) (node (lf 31338833174565) (lf 138549740404776) (lf 31338833174565) (lf 31338833174565)) (lf 106115691405487) (lf 52233044189259)) (node (node (lf 117108257235091) (lf 3277083) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 139652607492186) (lf 12684992677) (lf 12684992677)) (lf 97926681115943859833552900) (lf 1153045214564909264)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 12175328519692063703115) (lf 16712016073)) (node (node (lf 123705863938201) (lf 15301927012) (lf 123705863938201) (lf 123705863938201)) (lf 103916399583387) (lf 5704933395) (lf 17114718383)))) (node (node (node (node (lf 1335429) (lf 15638077617) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 13422960712) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 14497259668)) (node (node (lf 1302663) (lf 17249050849) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 125356808634426) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744829) (lf 68725718605901)) (node (node (lf 5838725143) (lf 3195197) (lf 5838725143) (lf 5838725143)) (lf 11745452199) (lf 5302198343) (lf 59930430971941)) (node (node (lf 6241361941) (lf 13422862408) (lf 6241361941) (lf 6241361941)) (lf 3825639449) (lf 7315497029) (lf 130857723322538))) (node (node (node (lf 1351813) (lf 2039929) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 16912621692) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 999917878962077846)) (node (node (lf 1204243) (lf 3326211) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 117661166649416) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595480224) (lf 123710025195735)) (node (node (lf 252219172996694024) (lf 3178833) (lf 252219172996694024) (lf 252219172996694024)) (lf 11879702697) (lf 468418346611163204) (lf 7449944103)) (node (node (lf 6375596059) (lf 16912523388) (lf 6375596059) (lf 6375596059)) (lf 66524279021593) (lf 6375989319) (lf 15906726093))) (node (node (node (lf 6198790635083801870468) (lf 68726725247036) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2751782947) (lf 139648178307096) (lf 2751782947) (lf 2751782947)) (lf 4362592287) (lf 136903762026649)) (node (node (lf 29138736029715) (lf 3326223) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 119861129461846) (lf 4094042157) (lf 4094042157)) (lf 111063963566275) (lf 9371954918371161194654)) (node (node (lf 7969822190145161576596) (lf 3178861) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482805) (lf 7969930299079227113608) (lf 8121032745)) (node (node (lf 1318945) (lf 12886007872) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 14027448525) (lf 8523735147))) (node (node (node (lf 1417349) (lf 17249067199) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750325284) (lf 109963242962996) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200686117023) (lf 52232909905947)) (node (node (lf 99516339658901) (lf 3277089) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 16913268860) (lf 1433647) (lf 1433647)) (lf 117111747289283) (lf 9445746397715736690848)) (node (node (lf 120409073885339) (lf 1106053) (lf 120409073885339) (lf 120409073885339)) (lf 103366442524820) (lf 120410282221763) (lf 1117020815994978472)) (node (node (lf 8264866511433774596240) (lf 16644104312) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844155546) (lf 6107586627) (lf 16040960233)))) (node (node (node (node (lf 1597575) (lf 1071986469257216176) (lf 1597575) (lf 1597575)) (node (lf 24741763391523) (lf 14362484822) (lf 24741763391523) (lf 24741763391523)) (lf 95509714816837451367415836) (lf 1761367)) (node (node (lf 1695903) (lf 17249018049) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 139650460008506) (lf 1400875) (lf 1400875)) (lf 106115691323553) (lf 12839352759550854397980)) (node (node (lf 118208171548823) (lf 3178821) (lf 118208171548823) (lf 118208171548823)) (lf 16040452263) (lf 5839118407) (lf 486445941139456036)) (node (node (lf 12684861595) (lf 14362386518) (lf 12684861595) (lf 12684861595)) (lf 8120705081) (lf 15906480331) (lf 1941613))) (node (node (node (lf 188423) (lf 16712016089) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 98966247473176) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 119311441764505)) (node (node (lf 5570207763) (lf 3227913) (lf 5570207763) (lf 5570207763)) (node (lf 129205167022243) (lf 128656283091016) (lf 129205167022243) (lf 129205167022243)) (lf 4765294659) (lf 123710025162959)) (node (node (lf 119307280507029) (lf 3227987) (lf 119307280507029) (lf 119307280507029)) (lf 12953460909) (lf 468418346611146760) (lf 7449665575)) (node (node (lf 3468267126628559306774) (lf 1187847) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 101716973658265) (lf 14027448523) (lf 130307900350637))) (node (node (node (lf 368657) (lf 140754468831420) (lf 368657) (lf 368657)) (node (lf 319523) (lf 109962437656616) (lf 319523) (lf 319523)) (lf 4228341807) (lf 136903761928345)) (node (node (lf 46731190542357) (lf 3277077) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 136353804124246) (lf 7315365933) (lf 7315365933)) (lf 46734412128323) (lf 123710025179345)) (node (node (lf 1269787) (lf 3342701) (lf 1269787) (lf 1269787)) (lf 33538930286629) (lf 8560262142083443753096) (lf 57731139051561)) (node (node (lf 10625473221738958618640) (lf 14228185172) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064487979) (lf 123709085556937) (lf 69826438324271))) (node (node (node (lf 1679533) (lf 17114587327) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 15033860148) (lf 97318121824421) (lf 97318121824421)) (lf 1144019871287689390) (lf 414381199000682522)) (node (node (lf 6641530511650192507012) (lf 3309861) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 138553766936676) (lf 7449485359) (lf 7449485359)) (lf 125907840344261) (lf 6778806339)) (node (node (lf 120409073868947) (lf 1187973) (lf 120409073868947) (lf 120409073868947)) (lf 4228276263) (lf 129206509461699) (lf 59930565173323)) (node (node (lf 1335331) (lf 17046757502) (lf 1335331) (lf 1335331)) (lf 35738222026805) (lf 51132995625029) (lf 17248936169))))) (node (node (node (node (node (lf 548869) (lf 15906709713) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 12080021521) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 50583239802900)) (node (node (lf 253959) (lf 141304358969569) (lf 253959) (lf 253959)) (node (lf 97318121808009) (lf 139650057355316) (lf 97318121808009) (lf 97318121808009)) (lf 292768064666533936) (lf 14899962010)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 138555109113976) (lf 7449468967) (lf 7449468967)) (lf 8412670170696942895236) (lf 7181459523)) (node (node (lf 1946378261) (lf 12080021509) (lf 1946378261) (lf 1946378261)) (lf 34088618967062) (lf 1679437) (lf 495455339819909162))) (node (node (node (lf 1089541) (lf 811059) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 15301640209) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 47834259308566)) (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 15033958464) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728441) (lf 52232909938719)) (node (node (lf 1253401) (lf 3227975) (lf 1253401) (lf 1253401)) (lf 35737416605737) (lf 118211393151171) (lf 128108474179749)) (node (node (lf 1302559) (lf 15301640197) (lf 1302559) (lf 1302559)) (lf 35737953542169) (lf 1695823) (lf 68726792478765))) (node (node (node (lf 1368199) (lf 1153058409375531192) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 117657945423896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298010295745849426076) (lf 119311441666201)) (node (node (lf 5570256915) (lf 3293453) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064422562) (lf 119860995244116) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570617411) (lf 122610245099727)) (node (node (lf 119307817394325) (lf 3342685) (lf 119307817394325) (lf 119307817394325)) (lf 3557187619) (lf 128107132035269) (lf 60480119423014)) (node (node (lf 10671579287) (lf 11274616839) (lf 10671579287) (lf 10671579287)) (lf 136902151184537) (lf 16040714443) (lf 15906676909))) (node (node (node (lf 630813) (lf 8523726942) (lf 630813) (lf 630813)) (node (lf 95668720124038) (lf 125355600674856) (lf 95668720124038) (lf 95668720124038)) (lf 8523341871) (lf 9150593986187843141784)) (node (node (lf 83418980840616371454885892) (lf 3162395) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686309) (lf 128657491050586) (lf 11879686309) (lf 11879686309)) (lf 55531042086981) (lf 141302345490593)) (node (node (lf 10404368998033204142098) (lf 3342703) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270245118056103956) (lf 58829979607107) (lf 136904835899593)) (node (node (lf 123705863954585) (lf 1835015) (lf 123705863954585) (lf 123705863954585)) (lf 279255615845777434) (lf 5839167571) (lf 16040943823)))) (node (node (node (node (lf 548899) (lf 15906513073) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 12885426193) (lf 6644129827) (lf 6644129827)) (lf 68723839311925) (lf 119311307415701)) (node (node (lf 1302673) (lf 17249050873) (lf 1302673) (lf 1302673)) (node (lf 128105521160329) (lf 117660227125306) (lf 128105521160329) (lf 128105521160329)) (lf 292766964886405152) (lf 51133398294605)) (node (node (lf 47830836387863) (lf 3260721) (lf 47830836387863) (lf 47830836387863)) (lf 11879702695) (lf 47833655337027) (lf 59930162520101)) (node (node (lf 4093911069) (lf 12885426181) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 6241787981) (lf 130307900137643))) (node (node (node (lf 565253) (lf 2040023) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 16643981329) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021021) (lf 14564384919)) (node (node (lf 1319057) (lf 3260675) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 138551351017536) (lf 129204361732267) (lf 129204361732267)) (lf 7121298999747529801888) (lf 69825364418591)) (node (node (lf 18143619751945) (lf 3244363) (lf 18143619751945) (lf 18143619751945)) (lf 106114751783085) (lf 963883583311200390) (lf 1062977070777794724)) (node (node (lf 6375612447) (lf 16643981317) (lf 6375612447) (lf 6375612447)) (lf 66524279119897) (lf 5302214727) (lf 13429788191944845393964))) (node (node (node (lf 79791760533807327459983364) (lf 8389492796) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113757855876) (lf 128653061865496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356244511) (lf 123709622493337)) (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 4094009387) (lf 136353669906516) (lf 4094009387) (lf 4094009387)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 101715631349897) (lf 3293535) (lf 101715631349897) (lf 101715631349897)) (lf 417811) (lf 128106595131529) (lf 7047258185)) (node (node (lf 14966579351) (lf 12482723847) (lf 14966579351) (lf 14966579351)) (lf 1116998273120764056) (lf 8781650092566125297862) (lf 139104127590573))) (node (node (node (lf 1417361) (lf 69826371108926) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 139649252048936) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405471) (lf 52233044189211)) (node (node (lf 99516339626131) (lf 3178785) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 15302656100) (lf 15906218149) (lf 15906218149)) (lf 112713432342723) (lf 1013431976446263456)) (node (node (lf 120407194837147) (lf 57349) (lf 120407194837147) (lf 120407194837147)) (lf 101716973625493) (lf 113813212455107) (lf 16712016041)) (node (node (lf 123708011454621) (lf 15704342535) (lf 123708011454621) (lf 123708011454621)) (lf 105015911211163) (lf 6107619411) (lf 140203773485263)))) (node (node (node (node (lf 1597573) (lf 17248690353) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 14227767313) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 118761551593620)) (node (node (lf 1433735) (lf 17249050817) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 128655343566906) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389105) (lf 68725718605853)) (node (node (lf 84023517438318590189256710) (lf 3277117) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819226795) (lf 5839069255) (lf 57731139018789)) (node (node (lf 6241624093) (lf 14227767301) (lf 6241624093) (lf 6241624093)) (lf 8120639541) (lf 7315628109) (lf 1071986469458493610))) (node (node (node (lf 1613957) (lf 17249018089) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 17046683665) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 123709622509781)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 119860189937736) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933327044768) (lf 123710025195727)) (node (node (lf 252219172996677640) (lf 3211601) (lf 252219172996677640) (lf 252219172996677640)) (lf 12953460911) (lf 360328107062231048) (lf 7449894983)) (node (node (lf 4228112407) (lf 17046683653) (lf 4228112407) (lf 4228112407)) (lf 106115288703145) (lf 7449731143) (lf 15906726061))) (node (node (node (lf 7379382255801213173892) (lf 17181941996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154452519) (lf 98967321215016) (lf 3154452519) (lf 3154452519)) (lf 8523358271) (lf 136904298930377)) (node (node (lf 46730922074131) (lf 3178773) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315267629) (lf 15034138710) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 9371954918371161129118)) (node (node (lf 7969822186296669536392) (lf 3195245) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661834789) (lf 8560226109437932765320) (lf 7047028777)) (node (node (lf 35736342749213) (lf 13422362631) (lf 35736342749213) (lf 35736342749213)) (lf 34638710399027) (lf 123709085573321) (lf 7449960527))) (node (node (node (lf 1679493) (lf 141304358756543) (lf 1679493) (lf 1679493)) (node (lf 3837174991453258285064) (lf 116560312827956) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200551866543) (lf 423388948615282762)) (node (node (lf 117108525703317) (lf 3178789) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 17047486590) (lf 3288719403) (lf 3288719403)) (lf 125907840311491) (lf 1153045214162190496)) (node (node (lf 102815008776339) (lf 139269) (lf 102815008776339) (lf 102815008776339)) (lf 101167217803412) (lf 129206375243971) (lf 1925227)) (node (node (lf 8265006124671624773776) (lf 16912449543) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103366643761306) (lf 6107586579) (lf 17248936173)))) (node (node (node (node (lf 1335443) (lf 1153052362329948336) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 14630469649) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187765) (lf 47834326425623)) (node (node (lf 1695919) (lf 141303956119745) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 109964048269376) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744817) (lf 12839492372788972978204)) (node (node (lf 711652314142883974) (lf 3195205) (lf 711652314142883974) (lf 711652314142883974)) (lf 16040583343) (lf 98530627489893313900199942) (lf 468429893160960036)) (node (node (lf 10805813397) (lf 14630469637) (lf 10805813397) (lf 10805813397)) (lf 3825541145) (lf 14027432133) (lf 68726792478821))) (node (node (node (lf 319495) (lf 16712016057) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 102264782405656) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 123709622509769)) (node (node (lf 1812127763) (lf 3178765) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 136352864600136) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 140202833862871)) (node (node (lf 88520954929289) (lf 3277139) (lf 88520954929289) (lf 88520954929289)) (lf 12953460905) (lf 128106595147973) (lf 60480119652422)) (node (node (lf 10805829787) (lf 1105937) (lf 10805829787) (lf 10805829787)) (lf 136901614280873) (lf 14966989007) (lf 139104127639757))) (node (node (node (lf 630801) (lf 16980476092) (lf 630801) (lf 630801)) (node (lf 385063) (lf 116559507521576) (lf 385063) (lf 385063)) (lf 4228341791) (lf 9150593986187843240136)) (node (node (lf 46732801155093) (lf 3162391) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 138552827412566) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 141302345490649)) (node (node (lf 50031738724379) (lf 3162479) (lf 50031738724379) (lf 50031738724379)) (lf 33538661720085) (lf 1663051) (lf 66527500509225)) (node (node (lf 10625612834976808796176) (lf 14362001415) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 279256166205636650) (lf 14027432137) (lf 8523735119))) (node (node (node (lf 918828892453732484) (lf 1153061708313116862) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 125356405981236) (lf 128104447402149) (lf 128104447402149)) (lf 1144019871287689374) (lf 423388398255423514)) (node (node (lf 7822122132367603810436) (lf 3162411) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 139653278580836) (lf 3154468903) (lf 3154468903)) (lf 125908377215173) (lf 6778806307)) (node (node (lf 837756402579759250) (lf 10200743941) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228276247) (lf 129207314800843) (lf 59930565173291)) (node (node (lf 2617548835) (lf 10200743953) (lf 2617548835) (lf 2617548835)) (lf 68723839311931) (lf 51132995624981) (lf 16040927441))))) (node (node (node (node (node (lf 286727) (lf 15906709681) (lf 286727) (lf 286727)) (node (lf 3422871587) (lf 12080783412) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 46734747664404)) (node (node (lf 385055) (lf 17249067233) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 105565599039546) (lf 128105521160357) (lf 128105521160357)) (lf 292768064666533920) (lf 122060489179290)) (node (node (lf 1677910035) (lf 3178801) (lf 1677910035) (lf 1677910035)) (node (lf 7449600047) (lf 139654620758136) (lf 7449600047) (lf 7449600047)) (lf 8412670172895966150788) (lf 7181459491)) (node (node (lf 4093878299) (lf 12080685108) (lf 4093878299) (lf 4093878299)) (lf 30789681332246) (lf 5167996997) (lf 486447590205374506))) (node (node (node (lf 73733) (lf 679987) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 15302008932) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 51682885550102)) (node (node (lf 401425) (lf 3195139) (lf 401425) (lf 401425)) (node (lf 10994736881380318609451) (lf 125357211287616) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115557105825) (lf 69825364451407)) (node (node (lf 18143619768341) (lf 3342663) (lf 18143619768341) (lf 18143619768341)) (lf 11215841098488869093392) (lf 927851487757353094) (lf 130307497435301)) (node (node (lf 2214846491) (lf 15301910628) (lf 2214846491) (lf 2214846491)) (lf 66524816023605) (lf 5436465223) (lf 68726792429645))) (node (node (node (lf 1630343) (lf 2072701) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 119856968712216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808193998979228) (lf 136903762043033)) (node (node (lf 3025491222364862709779) (lf 3326221) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1417261) (lf 15034122324) (lf 1417261) (lf 1417261)) (lf 6644359235) (lf 140202699612375)) (node (node (lf 101715094446217) (lf 3162463) (lf 101715094446217) (lf 101715094446217)) (lf 3557187603) (lf 114912455598217) (lf 60479716769830)) (node (node (lf 12819095707) (lf 11275395112) (lf 12819095707) (lf 12819095707)) (lf 136901614182553) (lf 14966972615) (lf 16980484301))) (node (node (node (lf 630829) (lf 8523726910) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 128654135607336) (lf 1384489) (lf 1384489)) (lf 8523341855) (lf 1794139)) (node (node (lf 86321931657363) (lf 3195163) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 136354072559706) (lf 12685025453) (lf 12685025453)) (lf 97926090784102505085681668) (lf 123709622460577)) (node (node (lf 10404369013426501156891) (lf 3252619) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 270246767524872212) (lf 12175256455500821782594) (lf 136904835899561)) (node (node (lf 123708011454623) (lf 1835143) (lf 123708011454623) (lf 123708011454623)) (lf 105016045559979) (lf 6107603027) (lf 16040943791)))) (node (node (node (node (lf 9518817198302440767492) (lf 17248886993) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3615787041520735256611) (lf 12886089792) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311917) (lf 14497259716)) (node (node (lf 1433745) (lf 141304224751841) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 119859250413626) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421881) (lf 68725718605909)) (node (node (lf 5838675991) (lf 3309873) (lf 5838675991) (lf 5838675991)) (lf 12819243183) (lf 4899528771) (lf 55531981545509)) (node (node (lf 6241394717) (lf 12885991488) (lf 6241394717) (lf 6241394717)) (lf 4362543157) (lf 7315529805) (lf 131407411765419))) (node (node (node (lf 1122437) (lf 2089175) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 16644186232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138605) (lf 14967038151)) (node (node (lf 1450129) (lf 3285391) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 139650862661696) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545776) (lf 12913148743045081579550)) (node (node (lf 252219172996694036) (lf 3293515) (lf 252219172996694036) (lf 252219172996694036)) (lf 11879702701) (lf 1646665) (lf 127558718357668)) (node (node (lf 2080595991) (lf 16644087928) (lf 2080595991) (lf 2080595991)) (lf 66524816023593) (lf 6375989323) (lf 15906726117))) (node (node (node (lf 79791760605864921497911300) (lf 8389361724) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (lf 69823350956091) (lf 136903762026697)) (node (node (lf 84672462880915) (lf 3260687) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234859) (lf 138552693194836) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 9371954918371161194702)) (node (node (lf 6789122479188201341064) (lf 3318163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840803) (lf 128107668971721) (lf 7047258153)) (node (node (lf 14966841503) (lf 12483354682) (lf 14966841503) (lf 14966841503)) (lf 1116994424494424216) (lf 1712209) (lf 9298226494919463764140))) (node (node (node (lf 1679505) (lf 69826371108926) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 102266661453876) (lf 26940786647049) (lf 26940786647049)) (lf 140200686117051) (lf 51133398278219)) (node (node (lf 117108525670547) (lf 3211553) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 15705309290) (lf 15906349229) (lf 15906349229)) (lf 117111478853827) (lf 1153045214564909216)) (node (node (lf 102814874558611) (lf 1105925) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 120410416455883) (lf 15638012073)) (node (node (lf 123708011454617) (lf 15704580202) (lf 123708011454617) (lf 123708011454617)) (lf 104466222637226) (lf 5839151171) (lf 140203773485231)))) (node (node (node (node (lf 1204359) (lf 1153052362330144976) (lf 1204359) (lf 1204359)) (node (lf 93469629776035) (lf 14228267092) (lf 93469629776035) (lf 93469629776035)) (lf 95507501207548606221221916) (lf 14295793812)) (node (node (lf 1695879) (lf 141304224555201) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 136351925076026) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389089) (lf 68725718556749)) (node (node (lf 87421443301523) (lf 3277119) (lf 87421443301523) (lf 87421443301523)) (lf 16040452267) (lf 5302181955) (lf 59930162274341)) (node (node (lf 10805813403) (lf 14228168788) (lf 10805813403) (lf 10805813403)) (lf 4362543145) (lf 14027432139) (lf 129758144315562))) (node (node (node (lf 1105927) (lf 17249018073) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 17046839422) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 119311441764553)) (node (node (lf 1812111379) (lf 3178761) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 15034024008) (lf 129204361715875) (lf 129204361715875)) (lf 9445602263833815416992) (lf 140202833862875)) (node (node (lf 88520954929301) (lf 3244369) (lf 88520954929301) (lf 88520954929301)) (lf 106114751766697) (lf 468414498119122952) (lf 7449894951)) (node (node (lf 6375596055) (lf 17046741118) (lf 6375596055) (lf 6375596055)) (lf 106115288703129) (lf 7449862223) (lf 139104127639781))) (node (node (node (lf 7379454313395251101828) (lf 140754468831420) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 335911) (lf 102265856147496) (lf 335911) (lf 335911)) (lf 69823350956079) (lf 123709622395033)) (node (node (lf 46732801122323) (lf 3195157) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 125358687682646) (lf 4094009381) (lf 4094009381)) (lf 46734143692867) (lf 9371954918370892693662)) (node (node (lf 7969822190145161576584) (lf 3244397) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834773) (lf 8560262138234951729288) (lf 66527500738633)) (node (node (lf 35736342749209) (lf 13422878792) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399019) (lf 14027448521) (lf 7449960495))) (node (node (node (lf 1417373) (lf 17114718431) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325256) (lf 117659824472116) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200551866527) (lf 423388948615282714)) (node (node (lf 117110136316053) (lf 3195173) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 128658162139236) (lf 3288719399) (lf 3288719399)) (lf 125908377182403) (lf 827491)) (node (node (lf 120407194820755) (lf 1187845) (lf 120407194820755) (lf 120407194820755)) (lf 103366241058964) (lf 129207314784459) (lf 61030211084363)) (node (node (lf 8265006124671624741008) (lf 16912539772) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 104466155389082) (lf 102157552558725185994768402) (lf 16040960209)))) (node (node (node (node (lf 1597587) (lf 1153052362061512880) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 14630920282) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187757) (lf 52232641372183)) (node (node (lf 927837191354318982) (lf 17248821441) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 116561118134336) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744801) (lf 1826911)) (node (node (lf 963853893275631750) (lf 3227973) (lf 963853893275631750) (lf 963853893275631750)) (lf 8781505959783715651750) (lf 113812943986883) (lf 486445941139210276)) (node (node (lf 12684894365) (lf 14630821978) (lf 12684894365) (lf 12684894365)) (lf 8120639529) (lf 15906513101) (lf 59930565189709))) (node (node (node (lf 581639) (lf 16711884985) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 105563317338136) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 136904298930391)) (node (node (lf 3422740499) (lf 3195149) (lf 3422740499) (lf 3422740499)) (node (lf 1053937981860438178) (lf 138551887888456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570601027) (lf 123710025162911)) (node (node (lf 119307817394327) (lf 3178845) (lf 119307817394327) (lf 119307817394327)) (lf 7084346957107568115856) (lf 128107668906183) (lf 60480119652390)) (node (node (lf 10805829783) (lf 1187975) (lf 10805829783) (lf 10805829783)) (lf 136901614280857) (lf 16040730831) (lf 139104127639725))) (node (node (node (lf 237573) (lf 140754468831420) (lf 237573) (lf 237573)) (node (lf 96218610196643) (lf 117659019165736) (lf 96218610196643) (lf 96218610196643)) (lf 8523341883) (lf 8265118743802991411352)) (node (node (lf 46732801187861) (lf 3211543) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 139652339056726) (lf 11611234469) (lf 11611234469)) (lf 46734412161093) (lf 123710025179297)) (node (node (lf 50031738740763) (lf 3244399) (lf 50031738740763) (lf 50031738740763)) (lf 270246767524986916) (lf 58829979623499) (lf 16712016101)) (node (node (lf 106113677910173) (lf 14362402902) (lf 106113677910173) (lf 106113677910173)) (lf 279256166205636634) (lf 15101206733) (lf 8523735087))) (node (node (node (lf 253969) (lf 17249067261) (lf 253969) (lf 253969)) (node (lf 101716168335497) (lf 128654940913716) (lf 101716168335497) (lf 101716168335497)) (lf 1144019871287591070) (lf 122610245001371)) (node (node (lf 7822230218758660702340) (lf 3195179) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243499) (lf 136355146301546) (lf 4228243499) (lf 4228243499)) (lf 125908377247941) (lf 876643)) (node (node (lf 981871590655615122) (lf 10201636888) (lf 981871590655615122) (lf 981871590655615122)) (lf 3422871575) (lf 129207314768067) (lf 61030076801067)) (node (node (lf 2885984291) (lf 10201735192) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 46734814781461) (lf 16040927409))))))
set_option maxRecDepth 524288 in
private def p2449439 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b4037806d0fa220743e7839b072a283c5b78a06989f28ac37c821909aa313450980af0156313c147824f18b71cfc3a187d30a2a316c51b4c4f94561be410c84d5189a284c2718a170e82136438480b1015e01bc0368c550fa21f4c40e8a370f9e313c3a18c5d8a2a316e4178a1a98af0fec2434c4f8faa316c2248c57076a0f0450389ff0682313c1c24c5b8e761f4c51b87d50fa226ec4bb80a110fa20bc34f8a1b169e189a62bc08f011a112423c8c57140e3166214885898af26ec4bb80a106a60d041e683850c762d3c50d4c558e7a1454629ca1b18a318d45114c4f937625dc050810702162d323a0c0b1015e02ac31c876d1436207c14985150fa2093c3a04c4d816202bc055876f103e0a4c2aa8c4b8fa2093c285874098930e9c1a183fb06bd311e45e8068988b1a7c3784c438bca310606e8604987f1d5c6194c3d868e2cbe4528b2e987711241fc84b2987314543104c37881a213a61ac0dd06c130ce271871890d7113c435492992d224a2220c4cf0b32141a21fc44100ee10fa612c89518492f7e2ef8bde972310dc5c84c318b3e16743944c2d985a30be3e58854985b2eb442a4c2b83da1bba614cb510b01308e576863f15ad1f3642a87cb0f9a308a613c72f134d309642a87c90f8e308e03e843710b130861d48c1f809204d260ec74d0e9e296a60dc5c50b76207a60cc7e90bae207a60bc3c103de055a60ac6570de5304e219837298231a7c4344c0f8d761baa606c69f17f9302e4108c098622205a603c25f0529301627e861897ff093c1c14bf593521e744d24bd788aa219a5d5c9ad17fe2f5c5fa8749175626141c889810ece2fda601c99518032eec4cc4bf5871a017c4be882d108a2fd44cc4bd797fe26b45eb838f131a22744d04bd7935a017c4be8985105a20dc5eb899897ff26b45d58ba513092ff622a886897f700ac01382570eaa09d25d5cbab00be25f45fa8bd797aa2f5a5fac65317ad2f5607b8612922f233c4b0891680bf043c02f4bd184821d8c395491392d6244a457c43b087222ba5cbc5150e79017e02f8bf5135a0eb45d2496d84821d8c138c7af0e5501862d48bd080bf04145fa89ad130a042c4b68061074226640148027105e26d409a81d317ea26b41d0898d0216017c4ba8271172e232445288ed03b92ea61da8bc0973f0ed45cf42718056009c224838108be262420e84b309620c841da8270915f1f1c03e40618742266441789b508aa26640308975005a00a40138b971192233c45288af1266252c4338869026a1f7434f81d30d5e26842e88b71132a18d431986f30a1617845ea494792d2251a4b6c96d17512fe620e837097ef2e144d24ba9931a227c4d04b8f876a0cf4256496d97ea042c08289ad07422664016802913422e3c31a89950c0e2dc44138ba912ea25b422a886710d20e0c2db86af060a234e4a888b5811622d44694b8f804e00a44d683a1026a26840e9899900c225d4016882f136a11545c788690d3e16dc319850b172e232445289330ba214d44c885e10dd92fd60878baa97e7100c1ef4bf1904e181a5f7c4cd0a4d2fb63ee886497d710a442e4be9884621625f3c7c300f92f963988be38f3621325f0c4fd0e512f7e3e18820979f1f1c5e74bdd8dee1cf25edc51517b31bdc3a14bd7977626525d3c02b00522e9a5eac53513212f4e18c809e97a316ac4324bcf8f9201f23a3c7d30e8d2f3627c860e91cb25a44724bcb839e11fa5e4c8690b6e219a5e3c08b02ca232c473c96b11cd2f162198858978718842da886497830cf425a427184e226025dfc4ff0c2e2ef61b78730977700b40148bb497731fa42ec881c976f1bfc39f4bb58bca181a5d9c3fd109d2ec6362857d0d152ebe279860e975b1f3403e4bab905a26625d4c82f13692dc6016802916e12e9e1a18362974b00ac0148ba386820d8a5d0c46f163d2e5e4ba896d10d2219c2db8b96973f0cf425b4b9d876a0dc25cdc3fb07b92e664658b978fbe022a5cac3c317270cf414b4b91886a01f25c7c88710ce26d25c6c02b00520d8a5c5c4fd0c1d2e261da824105212e1637b8b84970f09041b84b85805a00ac38e4b8389fa1cba5c0c5130e792dfe37b871c96fb1edc42b4b7b8f8221525bcc51b0c4216dc39e492592ce24925bbc7d310cd2dd6449885496e717b4350851b0c412dc62f3860696df10cc25b490391d625844814b6d8686100c1af4b6b86820e441b14b6989c61c725b3c6f70e352d962f3882896c71cbc39585a10f8a01f25b0c72f0e5616842804b5f85761e625aec6070e3a034410c837696b71be43ce878096b31e7458d4b578df21e225aac59b05c601f25a9c2570e7d2d462cd8854969f044c0888b4d84b6097458bcb17001d2d2e1f6868a969303443024b4784321cc25a2c3f1039e1a125a1c17b0d092d0623683f0967f043c1c24b3d89c6180a59dc25707052ce6007822b164d2cde23a83f6966b10b43df4b338f261e64177859b00f92cc646588bf80d222a445f4b2f9146003a596c57f0f2d2cae06f8b29801e2c9e03488a312d222f2592c2e307dd1efe3df87bd00f92c8e2be8b218d961a0258fc41d07e12c7622f8866963710344264b1989c62ada58bc08b114e25ac4654b159196022a589c4cf0f212c4607b8614961f03dc1ba4b0d96162c341cf839b04822962586c38d06e22c2e1ca839b14e1) (ReplayFast.packedGroup 6 0x340637b882899ff012413a4cfd8fa2219a67dcbb3141533e62f68c3899ef1d845f04cf589aa180a679c44f10cd33c63b0882099df1be438d4ced87021d12675c385169e0e0a466c8cd011533a60878ce78a2a1892672c7d119a6338e3a88b9699c317b43114c87803e05ec6434cdf84820f4266ec5ed1939336e3cd872a99b3100c4274cd790ee1e4266ac257070d334e3f186ff1455334637b8c62999f03dc0ac4ccd8f36212a665c6ff0e7933261a0835e992f142c64b4cc781a232fa662c0f106ed330e1e8837499830f2c07b83d0997f135430a4cbd84522d9a65dc2290e3932e63e88864996f1e6c38c4cb581ba0d8a659c6f716a532c64168a2e995f08a41af4cad889221a2655c3fb07bd32a62f28c38994f27fc652c5e51939328e64e89fe99430fe44274c9f8bca188a64ec10f0c45326e35b86f0993317943014c978fa21cf264ac75716d1324e26a8606992317943024c8f869232362f2882899171f4c4324c898b061a02643c5830d15321643f8856990721fc42a4c718fa61cf2629c10f114b0d241c248438a2a1d0a420c7d30e7d1c563e8873e8c8728ac37c8715140608a45038643145e1d6442088a510860dac6298a0f086628cc3ce8c7b0e31314e51587151406190c452884318a6120c1e84c5387f208a450386f918e20edc50783f9071a08646298429104e282c225838304d21212421c715140621041148a070432210c4ff88bd81ee0dda421c715140608a4503821906ee210c38a8a03114a2104068810f117931de270871898e717bc5974b278d3e1a0245ec38d0262012450986491445229638a8a030452281c10c83711082210c3218a2f0e2a280c51583f9117a22945198b0f8f3a2142452c2190452281c58789ff0df210a45058b2714461924509837501a2145402487590a6e14e42c588a498d3043c5aec44b070922f61fc8715140608a450388431082190c517875914561be445e842914162c9c5ae87190f362dd45114b5d8452281c10c859106ea034407b88a513fd2c9e2f88c66917b31c451548a5876608a4503821f044e26ec4bb80a10866283c51186491426012426c8135001e076459348418c8628bc421871514061d641148a07043e089c10c8a2b00d625ec50b85e518f2288c4208c7306ea0dc427180d107f2284c302865713fe03f41d980b318ee28cc2198c69141d210651587151406089c10f8229140e190c4218a2f0eb2285c63c86f90bca08644dd897701420244037806b12f631dc5198c5313fe2104641837716ba03f426e801f0166032c00785831146229445e80690d221a2450f484198f2210430284dd18d9320e51582190e2a280c113821f0452281c3218a2f0eb2210c37c8a170bca31e41c68c77146610a4505882906a210cc50783f918a627fc5118c690e3231fe3cd8b7498d3087c11389bb12ee028426e8601001e228c45288bd00d207646344c779446285c63c85e50df226ec4bb80a100d625ec3ce8719187e1374509865713fe31b4302869900d222f445288a3001e02cc07e837707f231ba633c3511051314e0a58c6706ed210e50d8c771436190c5178a2b0df2314c50b884314661e7461f8a130c7a288a421c715140608a43218a1b1086314c50b8a2f140e28ac37c8c7f06d6288c31e8a13187e1e6c640c89310bd31fe3218715140608641148a1b1086281c1bb843307a131f644a885e98f7135430b4c6384ae1d0a421c715140608a450382191456210c519879d18c531de3208a2298a317a42f58b2890871c545018c510452281c10c8a17108631da63cc6f90f3e139438c4c77816202b451188930c7a284c27186070bce1bc43598a1e98d31234137813490831be438c860b0c061e7c63d46438e2a280c1148a07043228ac37c8c69108231e450d864314261d6c63b4c7b8bd231b263ccc73142e193c509875b14561be463bc7190f361e746358a3298e71794303884381a20dd2420ca2b0df221044218c770e321d6c509864f0c86285c50d85e518e531de05880af18eb1e6c4104c7394561be430380d106ee0fe46328a0b085231c65198c6f8f3a2132634cc69142619545114c6d937625dc05080d501b62ca2635c88d10a931a62718a170c96288a633c429141631961a4882898c721341fc837098c3043c0994c5f88aa0e0a453c96b114d2cc6598808a98bb21345194c4d8a161892625c10f0c49232e16b82d1091922a608783868e830d041c24715843228ac37c87150e82312c50382230456313451b87d3137625dc05780ab01421cfc39e824f05261dbc509850f0a26219443383030372022c46588a9114e23fc495800f068e117c41482a30bea31563c487830b12159a626c87f111228cc5ac8a0e989728ac62686f90e1202c405780ab00de01b41da8a0f18b628dc43f8a330f9e1e7462a8719142613543b785550526312c40d4c5b8fa62f5a62ac841145e1be43ce8c3f142e31543e98a37110e288a626c6f9015e02ac1478299049e1dbc62d8a128e8328ac05880af0122023c38a87410f36207441087d10fe21dbc38a86f9189a1cf2627c0d906c1313662e8a128e2b086405780ab0e921d2c3a68715053228bc50983bd0c9e190c32d8a07142e286c4ff8b6f81ba2ed23a0c21914561be438480af01561c6426a8c4d1426138c50b8741145e313c1c6828f049e1cfc1c680b1015e)) (q (ReplayFast.packedGroup 6 0x3564210841f00fa35b4566874b067a17746ad8ac89adb0f0c3a48da29ab335542348749142e265c6ac8acd0e960cf456484b31ada360a6acc3c31b1535566e984690e92285c4cb8d99159a1d2c3fa8ac91ab235541fc841d0842107c53a807d068213ec6e04d5588d23664566874b1592374c3fa874913b6285c4cb87290e56355427d823f00f9374e19e8dd3083e285c4cb842100fa3604234874918e9374e19e8d811ba611a425783c3159a12cc3a4874b10322b243d78acb0dfe37626aac7290e5613c411a8d55004537763a88ab09ab30e341ca8d589bb71a8c5624dd9942e265c3cd8be7032e0fcc14d87829ba70cf46e94dd7832e12c26e9c4691b021f443a48dd30842285c4cb841f18ea01f26e9cd810fa211a43a48a17132e12bc25983c3159a374c5588757159220645f381ed158d374e2348d81095e1f441e08dd29bab1f443a487d30e96206456587af1591374e2598749142e0fc46ae8d6a9b770aac18f4d8d83920fc26bcc5ed158511a66c08dd71baa35e46c68d81142e265c432869f158e11a421084a3083e01f4334c5df0de111a62348ab11b1a35e41c683c114860ed453a833d1baa2b1c433846710ca0d046c089db142e265c25981d303da079c6dd8dd90f36212c50b89971ba619a45654dbb8682276c50a899513b2285c6ed8acb0dfe34f439f873d098a0e042898b4d01a604ba334c69f0dfe34f43c086690aba36ea6edc7e70fca027a6ecc81d1032177c2ec828700fa027c15582f09bab36046ea8dd797d22b3a6eac7d1067a360450b89971baa0fe4210841f109a01f43cd881d0bbe2b1a6eac7d1067a36346c08a17132e12cc56381ed0fa62b2c6e9cdd1103a0fbc2ef82b300f937463d987b500f9361615983ee9af336046c28acd08d2276c50b8997158e0cf425784b507f210742118421083e07bc53a8acf00fa01541a083950bbe21341af8d790f3608643b1881d051e2b243e8824f0e1a1cfa6e5c193109d349e693808a9b0712bc1e08d829b630b8c15f4d8d95a236042348ab11b1a0e341e083b5148629d41a08db1105e2b0c0878d669b1b36046c28acd08d2372c53a8395158e20bc561833d0682276c50b8997095e12d41fc81ef06be290c02a8219021e36341474ccb8a2a332a6e7c7e31b9b1ecc2bb87909b97360420e8d8a89d714e429d84bb09d5372620a884e9b8f0c1c182838281b3036420a83609b8b0d041ca8dc3882a36fc4274dc19aee1cb26dfc19306c136f664e8827070d36ee3408ac4918b01a44a788c49b731a8c2f686209b6f208c38c4db58f361cc26c2ca17132e0f0c4168d990eda20ac568833d095e12d4210841f00fa0cf456183c3108a31d43e888650d3e1a8c5638ac50dce1a042cd88209a171b9c4104c759032167c40f4917838612d2464c341021e0e4c1c344699b0a0f0452183b514ea0d046c08267090614bc1c6846915a2245c087838513b2265450a846508ce23246af886491931aac04588cf119225844b488f3116e013c098813301b2077248bcac31abe099c241852f1b0a0e341e08a43076a29d46c0846915a20cf43b78a1718ea12cc6c189db03ce219434f8d0b122d31d650b899718e936ce0f684b29ae31bdc5644d5f8fa20cf43b78d5d158d11a61a083d3142a26544ec88611b6235c40878387070a0c0c6c48d5f0a3614646d981ab08d136ce099812f009e034c45c88a7914e003a6c1cd83096536c63e8887d105e1a7c561810f070e1cec3134daf81a6031a6d6cb2710c936ae03484e71182247e4b3891e9b530be417b83829b4f0ae41f74da581a20d826bcc4af1af20a6248ec96b1239368e4228655158d36863b8865b1089367e211885a9b3b032c0cc81009b3701440a74d99913a2b1a6cbc21507dd365615f83ee9b27014432d81569b2335942564d8f85be0fba6c6c24f070d362e19e84ae9b13096c381873e9b0f13ec396491793b618f450b83ef0c66142c291873d013e1bfc15c8aca88d3022c48b84689b0b285c4cb8d81067a1dbc2578c7587f2108c210841f159e01f42ee8c751099360e6b583f09b03227c5634d7f8aee1a026bec2bb07dd35ee34f88649af30fe46bbc21906bd35d627887289ae710742584d71905e2b0a6b7c82d158535b62f081ed1ab535ae0de819703e535a60f3817903a1359e28a8d5f9abe1cf26b2c3f91099358e2bd84d29ac317b45624d5f904618926aec89f0bc2207a6adcbe71041356653a8d5784822fe26aac16f07e1354e27d87289aa30fdc1f7819b16652f9e3e28be69a9f0d2422f83de88fb1a1434082ef03362d4403e447b88fa026423d4d4d8a2a189a6a5c10f0c4d35262338d478d5a21a26a2c317057d350e03c807b087935063a587429a7f0dd41b881a101f934f637f88289a772a541fe8aa896c32d8401a872e9a73167c2f14c338dee30ca69bc3491a6b112c1c14d33846a1caa5e9c04517a534c619987eb103d34be01880350c2934b6173843c9a5727cc04f4d29905620bc56d4d2792d22322692c4cf0b05348e01881a1179d22be4d388af14f9348601880350c2d25764b4895c9a3f1f445a94d1d86860d7a68dc79d1095346612b87449a2f08a45b54d158dee1d3c65d4d138dfe1f4c5a94d1186ee281a61dcc3b10cd343e06e860a9a1b11244334d0b823a03341f84d099872284a683c7d3145534161a08d038bda) (ReplayFast.packedGroup 6 0x5845944e6b91b22302734c595188d399e37c8828943f287c00d80170032253272bcad50bca395c53d4e6589d2003c4904e63868620a2730c86915d5394e72981629cbf1e844eb4e5d90aa216421b87be9cb723844664e5989ca180a659c7591965395e1a18d009cab17946804e5391ce2c52728ce51075e0e9c52a4e5194b20eac5384e4f873e0e5452a4e4d87f627ba725caf515c21a8c56a4e4986920e0a723c2ad0f2939162de85c70ab1390e22583fd0909390615d8d509c7f2a545548e3d88960f7a71dc5430a92206a71cc96118de25ba71bc0f908620dca71ace0b15bd38ce1d0839f147138c60e4817e9c5f0ecc02482789c5b2bf43ac8a6c9c57070c0f94e2997ce01f427f87309c4f0c5c18d82169c4b0aec6e887929c4737443c84e21813a170c3cc89e70579387e2e385c309a538760e681209c37171c29648418dfe2102708ce0b1c21385670a8e1996061e7457e4e17839205f270acb031c1a2bf2709c6f70f3a1c62708cbfd150d383e4b789611c1b1be438c4e0b88be21a2668cafd19a229b2704c0990dad1b4e019803106e91b3e369809b0d9d381e04b80930dad38163fd88030f21380e27c85529c03073409140578156015a6ffc397073228e26fec0f50c2537ee0878a469bf30b743c949fb803a27ea6fbc07902f937d637b8df384ae37c641487431bdf18741c34ded8f26360639889e38426278a616c22916d927ee07889f786ea0dcc175824693e715fc2bb85030c1d27be1a183a3195d27ae2bf84d293cf1e44171879893c70b7c12249df8692112c1cb8b3a93b72c4c27f85810f21275e1138b6693a70d046c049cf912e30b24e5c74b1709008e4cd8022938f265c4e749c3931e272a4d9c9b3138d26fe4d189c2937b26bc4df4973936e26f24b7c9ab12dd25ae4c9896a92d3261c4b4496792fe259a4b0c9a712c125564c18954929f262c4a7494d933e253204fc97b013d25064bd8940927b25e449e4041805e010201bc971006d2466012891880af00bc02b4053805e014a02ac02f00a90136051804c8097028c025404f8146013a026c0390099012e01c804a809f00e4027409f92e6027a00dc01b013d006600c809e802f005c04f402393be008a4e7c9db0045272e4e98022938f27dc01149c393ce008a4dfc9f3004526f64fd802292df27bc011496b93ae008a4b4c9cb0045259e4e1802292c327ac0114955938e008a4a7c9cf004525364f18022928326fc011493d937a008a04ac0950045024e0498022808f011c0114045808a008a020c041004500de01b8022923325bc0114097812e008a021c043004501a648c8068801f2464007408b929e022a458c94f116124be4a7892e9277253c4a648c392c2230a459c961116522b64b088ac921b258448648c792ce231a455c967115523e64b388f891c3259c47048d992ce236245dc967117524ae4b5895491ff25ac4a048fd92d624aa47bc96b11fd23764b588f691af25ac46b48d192d223f2467c96911b917de49e85f6918f24ec2fb408b91a2022a461c8cf011501a646380689183230403448b3918601a2007c8b3001d22c6458800e915b22b400748ab9156003a619c74d18652d3e01d8b4e969b00f45a648a38056228a6a0c6f71a8122be3e088ae8e8f1bfc3a34da1878e36826c9c3c71b2532f63a78cbc9bd7225c6154ba5872a2e9208ac03b02290ca60538328864f029c19341dd814a07720edc0a503b5038e01480e281cb00a4072422d805608b2117c02b045d147601f851c89d300b427444e7805a139a026c0270099012e013804a8ba302a42e8404f804e013a070c02901c137a64488d9e9bcf0ee45fc4d57876a355a69cc0b11a712fbe0238bee8a5b011c2964529808e14a2295c0470a55149e02385268a0b00d428240578082015a2f1c0b10bc503ee01880fa81ff00c407f40fd806203f2080c03102010cfe057833e83e302b40f841f7815a07da029c04100a507e605681f880ab010402a41f3815a07ca08ec043023904860218120823f010c08f4263808a098a091c0430245140601a8500820700c4081424d806609320fac0ad03e90986022826084cb01141324507806a141a281c0350a05142601a8508849700cc12542478066091a124c0330491091601982449ad702b46b54d9d80623672692c5991a49110601a84409bc308cc11e82be91471bdc3808703001e08bc451896911e93606412834b045a1c6a6afc07b088d11a6234846f15a237845668d81076a29d41e08a4309320e344ed8a1708d611b404f85a508922b1c2ec8d5f10cd377e44a8be89b0336046ef8ac69bcb01440ab4de38afa1a026f0c46913b6285c235899707860cf444d876d108a2b1c32c865500aa0a5c14c821104c9375637886eb03de198a6afc341067a28544ca89d90fa237546af881f103a2ac43b1879b15921bdc38c886907060e1426c81b7020e2d326efc9db142e11a4235846d013e176419e846f15a211246ef8867142e265c3e887d3103a37445654ddf884207b425b4dd98f62215a6e9c1e9096d37062e585bd103d368e40c85bf1041366602885589b1715f42e64d5587262cfa234cd55156211a43a48a17132e1d443a68acd15920cf41e1889b095e108420f807d17ce30c44104d8388ca219a6b6c1730d09356e2cd86869ab301440ac4d5588d21d2450b89971aaa))) (q (q (ReplayFast.packedGroup 6 0x40ce10c822920753b9e1a08a5320663b9a81dc72f15f940de41f8a53206640dc584503987e20fdc1708446a06f0d0441e838d06c60d8410c840d0e5e2abc57e83c3045229b281ac3f105c20fda819c0d101ba185456842fd85fa0814151503184821caa817c41103b21232816c3852016114c693502b8e3640a6412835e93e7184c7a689f30d11409e0e181f0a04b288c00c8017137d2ce61118b38a047104c810c7a91099407e37e83451051406e01f901aa03b20b4516501b917e403280cc6350c1d405e414838507061c04083901582162d32809c40306c140461db8bf8a01f071408e500d8b6606e458a500b870a0c0c1c3500981a60d1c1b0500780a2155a802c7230e4a168a801c4f91d35400600c801b00853ffe32b864914853ff60f781589ff71a9c5f64ff98efa0f8a764c3ab1d913fde2f788a6981f17646074ff589aa183a7f9c5e71a793fc605480a30a7628427f7c6a710c93b163cd87b11d893fb611483629fd7177c37a4fe9867612ca7f3c5e70ced3f9606480fa9fc70cec40e4fe1912621627efc5ef10513f760ff82cb05493f6e101822e9fb3086466d4fd781ba04c27eac3dd0ef2219a7e9c3ab1daa1aac3518bc710cd3f460f786ee9f9f0e9461a4fcd8bca2972469c8d30d5d3f2e28a8ab09f9322747454fc781a2181a5d6c7cb17593bb6776822914493f1605680b10de13f0e4e789ab0f993f060ce86f49f7f137c29949cf939e1edc01980350e613ef601880350c32265a7ddc0ad01621bd26f5c6ff15ed267e6f58011133e3ed434281e702f93ee601f803b0c49013645b804c9f6f09e413a82f706513ed635986ee939f2df421b89ce9f67079c259494b91862c544a586af0bce22fc7d8c4df1f5f1a343014fad87560e8c5554c058c9230127d5c0dd0c0d3ea63248b8a9f4f14547d2c73d104618827c3cf8714f53e8e203884e9f4313644534f9f85f60c1413b4f9d85b221327cdc27704ea0b441944f998f4a21327cbc70304a61cfa7cac60f1f27133c7c8c5990a053e3e3428f8d9e9a185a7c5c5150a653e2645d88c09f0f3bdc57a4f858e0e20a27c1c5e70c053e0638288289eff17f44608f7d90521c144554f7b8a1a3d8a7bccb4706c53dde06886169eeb02d408a4f738c76184a7b8c6510c293dbe18182f904ed3db62f9870110513d0622e8b149e2718dc3094ef79dee3d04531888d15e6226c7898aa49ed73d3c0ed4f138746100c426879b1c9a2db457682191cf508361068f129ed316643444f678e561cc43b285009ecb0ea461a4f638bde18827b0c5e50c413d7e2e085829ea33d443404f5d89fa1d847adc7af0e513d6617087929eaf278c3cb4f5595fe1be457c4f4194c63d045784f53809214da7a8c1c90d113d3e46188f29e9b066406580fa9e97095c13b4dbf868636fa7a4c8670e6e0e0a5e3c34306c20f7c1ee80d703662f1a7a3c70310513d163db885c9b7f10046df4f438b2a22fa7a0c3ab1e593cfe10e8362989f0d0c2008c4e9e7b0a6c3c94f3b880a213416783dc9e73118c2308b149def3bdc53d4f378f52275a73fc3491cfd3cd607781a29e6719445c54f3184ae3922797ca551c9e3cb61a48e849e57165c2f14f2989be14ea793ca07002e006c00c89689e4b100c1a18cd90cdb0f7c33688689e471a3c66c4f21835e02f40b24f1f8e921cba78ec1b5035604ca78dc6f70e9e1c7278cc69b1166250a78bc01912a93c5600c89bc9cd739ac0714f138efa0a92788c029004e017c0984f0f8aee178a1ffcd1d07fe3c3610e8b289e1313dc3074da59b4a184a2fbc009001a17da77bcaf51dee117c7844f0b91ca311a784c343080621341ee88670f361de414d87d10f262bba3bfc77f05493c1e41689dc97871aac5e14f058b6a1882781c6ab17d93bfe6938eff16293bde77b8a7a9e031be453f4eff988e136c4534efd91fa2c5277dc6fd0df6229a77bcef715e53be63e98aee9def298c77b8aa507460fec7648b7b15d93bde51189a318493bd62f485eb114d3bce4ef8aae9de3179456f4eef88962aba776c0a3014e09e2775c2fb060a09ca771c79b10a9216e771885a9dd317ac06b860489b717a426d86029cb70e146e38e5b02293b9e1b08ee587f22162771c3f91dc30f7c76fc15b0d093b76271871e9207059448182a49db7138c3054ed9905a2b5a76bc2b10f253b561a184011da7037c1b04ed18036005c0224ecf809209da766c7bb0e613b2e024853a9d6308a437b8cbd0fbe3ac2764c2291a393b1e114871e978f0c045e3447d90b211f442a4ec599de2b2a761ce87153d3b062e18d249d7f1f446bd4ebd8e021c0c58b4ebb8fb6219a75cc3ab07ff0d0c1ff4eb786c617fe41185ff0e393ad62f485eb165d3ace2fa88aa9d631c7458a8593117d3abe3d6806912b53ab61148cc69d571d7455c4cc78e3a331c1b14ea98e0a17cc4144ea784aa094c58b4ea59c162bd2751c63b0c1d3a8610c8c489d3f322c5774e9d89fa3a6e31b860e9d331cbc39482ed04893a5e61885e287ff0ffc74ac22506bd3a4e2f28d3c9d2317b469e4e8f9a7a2c0a746c0d10c293a2e3db88549d130d2469e4e87889e21a2742c45f16753a0e1e288449d0323644744e7f88be0e1273ec5cf0fa2205a73dc75f0e5539e63e98ad89cef03d430c4e758e6a1882739c46308c22cc2738c5ed105139be1fc835e9cdb) (ReplayFast.packedGroup 6 0x4c0088033067a268c44f908712d61dbc1498d5d063609926dacdb51095421e01a8033210e269c3b1872ea10f0e541a08979004a1d5c427884b204610543cd87a70f3a311c45f9087103a173c37b8829218a0d8c11187170a6625e44b880250a26143c59780c1070a402c84950c58dee23441a08971004a02ec1ae871d09b22cbc12d820f07060bfc15350b1806a00cc3b1872c9fa7267c0088013002a26cc2118fd3134542ae33b844902b60fc2184c97912e2009475a8d2703fa07fc2328da91b8e0c227e9c0110026005484889b29f93106448ac8b31229267e4d5898b2156267c7e4897f136e00540098011137a26cc86289a303de225c0098011002a42c44b4839508be0d24018802f070a04140a78151078219044aa899b08be25e44b88e0b1dca3f4a862c9a31f7b004400a8013138e19347de4fc9802a004c0089083136e00440098015136626f41d090b112d2117c1a48035006603741c18fc9134e1f04396876320bd3f261b1824f12f225c40178025006607f4115822913060cf414987490ede264c27186f70c0e182c38c8ed51d6a39a24cfc0110026005485589b3133e268a629c45f18a5267e4c58349133e3f2441450c3821e20b40114fc98026004400a86ff12de3f2437b89a6a15f0f147fe499fa15e224400a8013002217942f38023129a18fc359899ea15f00540098011138e192c7de50ab931626ac4d190c3130e42bc85589aea15f26ac8618987136e42bc22f834912f225c44338e0b17920e141c18dc7036e022c482834908be3cec018801500260044019837506ee0ed41fc8955109a0f741288fd50549430e4db90c32189431e69789c6a18b100c22f834912f225c4012884d19b23cec4338e0b179219b46df8595178e3c627fec031005e3ff2861c031005e0e341c9839512fe26bc32c8ffc891f0dd42478376a18316c485bc4bd0acd427e15c809e935700444d5882f133638044d1869f002a004c00886b7129a17b464e8c3912fe427c4b549ab935600c401780150026004401990b712d20d04860887d089211c4239882b105e26f44cd8123215e09941c1838504ae043c4c1897f07820a3c24d814ea183222c4d150bf8226188a85bc03100660dd41bb90b7091e21f24d5c031002a004c0088033105626f44d58987105e266c857837506ee0ed41db841d12aa259c4c590bd84ae043c85dc349070d42e64598915082d42de018803306ea12941bb49ab802a004c00889ab216b20bc01149ab9356268a3c5c6cd0d0101d600a80750f16160a850c6cd210305e434249ab9356420400a8013002220ac4de84730fa2222c3618c272142271c697864d0c92259c6748992a1430e546c481e70c360d040d2897912e20054009802500221bbc8508967023e043c06e81d1201618940ad80c71cdd4286018802f0cae264c28a86250e8a041412b90a1029d309e01a80330e921d2c61350b38a2a264a856c0dd202542ae0188033215942a66508376935742ac3f789ab08e20c5c85450b1806200cc2198376a15f0e341ca86d3130d42b61dc8374a157027c3f689ab002601cc15f88792153420400a8013002234f41a48341129e261c853c41d07dd420601a8031002a004c008882f2102266a852c38d051d428e2f38604a1430f044c1509f806200bc0f7865702a14276245818d0909426e2c5858d1931426684b8487031e062c6485097832a06446485095878238aa849c4671629424644b8858a11f100c426508d845610241af508b85b22cc2844c4651b8e219a843c979004a1f44433886508ca406c3a58bdca10b0ae43c950839a42271a840c5e50c2e271a83fd075109541f62fd8828a0f70e344bc8971002a004c0128011076a0f044b4896720460374623836304463ad441490798e1e181a83bcec7045218041b1507590521c2c301507383de12d2835c02f006641aa838c75904521c6a837c1cb029d41b6361809ea0d70cf414c50699d6a23d647a822ca0cf1bec37e8b2ea0cb095c139506382b205540df81f4a0c31ec43c8505f84ae255282ec3071661416e27284dd165141662e18688a0af070c0fa50558f52103c42950538c6a184a677c22b19dd414612b8701070e0444455504f81ee0dca826c07900ee1f3a824c219208f0fe41bb503b8a2a40de3aa8742a0671dac2ad4e6f8a32146c58b4439887210ec03e4839907239bc26a90372076294c1e3903316f62bf281dd0371cde20b456f8839071a40ec557810f068228dc4db8b5d1536216481ec855085610b42d0807ca07720b456f810f06820e348245037868220b456f883d071a2c2481e8afd208e1e6c395903b14a6043c81b9049878633545365037843240da81dd03d15fa20f4823879b0e5608645848341071a0f1481d8aaea08f2c2473784d5068220b456f883f071a41345299049208e2aba826cb09078a2c6c557504b82e61a22824cb6f15a210346d25047905a2b7c1a0838d078a0f0c5298a6d021e3352822c7af102d40f65848e6f09aa0d0441f838d20660f0c1e38aaf14a6103481e8360a08717842ac5041899a14b281fc5e10de940f606880dd0c262b4281bcaaf081a0d041c6835ea06734545364e6f868220f41c68e6f161240dc1e383c514da2abc819903b881a0d7a773c7d1103139be41e8839071a3b9c536903310b20d047374ee7907220fc1c683c71dcd)) (q (ReplayFast.packedGroup 6 0x20a24d5c31d08fd1ba60088015002642d4039c0730dd226aa59bc2b9166d264e35b8e3091971a3c61b46e980e60c244c78455002a004c0088daf12fe186c32c9077078e25542d4c341071e2cea288c40d090901ce1a08309131e0e3c04f80730a1b114412e8382813f0d041c7845302260e12039c309131e0e3c1a0907b132e00540098011137a36bc4bf80730cae143462b89930bca0d4c4bc8971006200bc04f88b9162a144431086250b52041408885330a72137c26b804b04ce0f2c0a786e911960d7c1fc840d10b226ca465c97912e20094110c2251e19027e184898f071e0d0483d8997002a004c00889bd1b5e25fc0398657119626dc2868c57132617944bc8971004a027c45b88bb1a4e144431086250b52044429984df09ae2304453840904420d7a62bc40b1da5027e00a80130022027c1fc840d218626ca286c7511325027e1b0835f01ae25e44b880250a1a229c10e82210096027a286c979004a135c2868c990a6614dc2c68d210095232e6d7897f00e6195c4c9907b132e17941a08309131e0e3c4bc897108aa0e1484c811318ae3ca44658487090a076c6d48f4e91970c244c7838f0022004c00a845521320d041c2811311963b944d94f298d5614443104c578022004c00a907b132e0c244c7838f08aa42641a083850226232c44989b291970c244c7845506820e3c4bc8971004a10344338b1b186e0d7c5e48dc70d2e422a04fc8bf21363ca2039c353061236bc4bf861b20ee0f2c00a8013002226f4133907b132e179430d8daf12fe0d04184898f071e25e44b88031005e009400888cb00e605440828123213e402c1c38625034a0fe41b0835f01ae07f473740738612263c00a80130022074c03a8073129d01d61c7844b18ad01ce6d7897f03ca074c83d89970bca0c244c7838f00e601c400980111fc20fe4243844908aa26dc440807502fe0fdc859887d062e027c3f682bea16700d4017869f0dc618842858553216501d644086b710aa1a04375887d0b7e01d2861c88110b1232e184898f071e41ec4cb85e51b5e25fc1a0835312f225c40398071006200bc00a8013002226cc223840d06c20d7c06b909f02a2074c243848d119611442298c2711462de469390af920e0c9a84fc61b06820c244c7838f002a004c0088105024607141c281cb08960fc44a750878a2a30e4299869f2107173c375507b9b5e25fc3268d2ea0ef00c4017801102aa056478fc1bf024536be008801500260c244c7838f06823c7c4d98daf21053c7e184898f071e268c78f83f91fc141d64bc897120d721a45e488d29e3f0d0400a8013002230d48414daf881a30d24d7c31707ed26ae41589b6933f108c44888588613004c00880152106004c00880150066267c18489af1bce25a44d589a71b5e259c1c980dd1e3e264c835876712aa01248618130a0d73c7c2fc801500662d8278fc03500661d943974daf861236bc4d749ab861226bc4d5897f1b5f268c32c90ae98fb226c3b588449357004c00880150066267c18489af1bce25a420c898307861db4835441981ba345a184c99f006200cc1848987083a0dda184c99f135626dc00a801300220c244aa841918fa269a690c225117d1f663ec8d2698fb12fc01a8015002600440198257108225bc3d78730897f00d40198f1e88330f4c00a8013002212fc4d9842318fa24440088013002a26cc1148759072a0d04241836306be064420c82db19de25bc4d188971bb131f60088013002a08a41ca834112e200941b18c7d20e21bf437d8b2f01ae420a63ec011002600544d9879b18f912fe1148759072a0d041e9848312f20094811836306be105476388bf188e230448488e5123e3ff46d780dd01a6058c69088230e3a12fc2738e2f1b520ca27fec467070a3f4e0db88689d8f1e9c7638e018b22212a6d7c2290eb236bc7004fbd816e058a700c3950682212c1b189a31c0217fc83a4e019f7a25fa6d7c97f072a08a41a0875906be10541fc8363204625e44b88031005e005400980250022212483890771d8e1be437e86fb138e16444b78b2f117e02d41c2900b08922c541f783f11346169415c81ef0c9a027c0e2815086130c244d14d21868225c40128829203e1bec59781071b5d0c2669089ab136e3f4c843899f1ffa41ec1ca90c504ce0d044198979002a004c0128011132e1a5c3478699129a38044b38663219630d406e86b307f2104c42483630d021a1462388c10aba05e447c822f03fa080c0ff838310521e1c224830912de0fbc2d2909e9c03267c018802f00220f040f78641029e048c7009080a0f70e54862899304ce0d044bc8971006200bc01287572046431c4cb86970d32138c83d88bf219e22e44bf804b03de190429d814f133601840828d4920162c52863d0c513261d5c1ca8341002a004c00886350c9a266c4b3810f070a1bdc28a8d4d10c61cf27fed0c513260e541a08015002600447fe896701b20cf486689a72046431c867c97912e2009434b80dd06c6138c62382231d6a181a866c395068201cc017801300661d8c85887af05261e6c127884d07060fe422483ef06260afa865c46702160e12864c4e10b1a14ca7fec3c11ff943161ca8341005e0054009801100660cf43b7906b05260f041278967070e043c01189a3006a00bc2f0863d0ab5421e7e9899f07a626ac4db802f002a) (ReplayFast.packedGroup 6 0x41ee086862320bf06b40974c278c46309c0974fb5912e3972734c2271a5f087c5944cc38bca181c11489b709ba0d8c1b38825068e425c38d88ab05b623024dbc223068a0d8a4d3c10f025d1d6e06e875a9347195463e499b8eda21124c5c04913163b2a457c7f70de11d6e3ad88ae932f10241158366931f04343528c9e930f1d3c28a84e31ea50bde02482f6930710444bfc695109d25ee354886892f3079c25a49718962204425644bf8bda12fa457c2291fda20945b447158642206a369c4d90df61c722ffc3210909169e2718f8a897f1a8c311406180c21742184c8b700950bde287853684db1164598412b8d4621a2039c5e50c4900d63808703115500ce34085cb0f2100c60d581ad10d100be06e9076804b0d1c41440138606004a00ac20703fa0d7a009c2f7090900464bd8031002a004c008803300e6261c01789a706ee0fe4012898321621e6c457884d136500960398987006200cc01789a706ee0fe401a86d30612263c4bc8971004a12fc2428487064a0c8c12b8383104a0e243a1873f03523ed413685b5031e1654598402f802a004c00880350da601cc4c38309131e00bc01989b7090a0c84095896b20f6266c2ff876f0b4e0a6412783bb213d17fe184898f0da600d400a801300221c544db8487025625ac83d899b20be121466182d512aa17fc19189971a5e39a44bf8657134539a62f280350da60c244c7897912e2009408781d7193a0e2431285b304a2349c7348efea0f71c5431e89a2a0bf00d400a801300221c54369834d070a041c088897f0c8a008a697c0150026004438a86d3006a0c244c79099134618f40114d21869a17ac4144cc3802a0044009812b12d61b4c184898f006a26dc242832104da093c2d3905e8bff348438a8073130e0c2401880330ca2330a2d3c02f00661dbc149412b802a004c0088d21137a1d5c09585ff0b4e13845f2c6f70e3117fe00a8013002234844de89b702561d5c3698309131e00d424282d116cd169e3698309131e00d400a8013002234844de89b7090a04ac13682f70eae121c4bc80250bfe063c45f890917ca0c9c4cb82691db909b600a801300221b4c01a8073130e39244a7884d1a5d04ae00a8013002234844de87570612263c3698035136e121c242807312f225c401282d50256063c2ca88c1188e23e41368389070606a4412834d069622ac26c871d045a09bc191853b0a6e169c693426d92f204ac2ca80250da60c244c78035002a004c0088d21137a26dc24282d5090e063c45f893512121d5c17b8be5064e265c13684e3208f14ec4c5c5370b4e1742095c6d30612263c01a80150026004469089bd136e121416a8757090e01cc4c3803100663ed42ff84e10b1e1e9c29d89b304da42cc4c1837513160eec1a4896702560e122ffc015002600444db8fb50612263c3698035090e12142ff8be5138d3ed600a801300221b4c01a8073130e39244a7884f1a5f42cc4d94be592f200945f288bf121200c40198073130e0dd4690871506120bdc193826707a219344d14be58e2a0c244c781d9134619344bf45ff802a004c0088d21137a1d5c184898f0da600d44db848712f225c401284e30c16180c0c588270bd617a42ff88c1070607f445549b780e6261c0188033208d264e26b8b2880e3138c61f88230c0d00d60398987006200cc82380110026005403989870612263c225894f216626cc22a89b7089201c401a87e31346221c5f2887d13262cda5f2c8871f6a21f201ac0150026004401a803317ca38e2690c71500e6261c0188033107e0dd2613c1d318891c560398987006200cc1bb83f90022004c00a8d210692253c85989b3109e01cc4c3803100660ddc1fc80110026005403989871a420d244a790b3136634bc4cb86970d320c244c78715136e1154369897912e200944268867179221a4243848505f606b416a8b308e2b0044009801500e6261c6908349129e42cc4d9882520f634bc4cb868f1346253435b90c507f220ac4de90b508920dec443887d184e1c5285ac6b7216943160398987006200cc1bb50b58da60c244c7848703a6221c37750b3806200cc854c42906ed427e4b3908b821e0e2283dc073130e00c401990a8a0eb13743014d219a42268a836c67f0f293486184898f1a4211544db8887002a004c0088d210612263c225894f08aa26dc2248073130e00d40188033105e266c1bb861507f210a44cb89b30bca41b443e8d3d0fc625ba836c0150026004435b8daf129934863698d209f6b1b0483646d380e6261c1c686d29b5f1a3c4274d21870a041403989870612263c018802f002a004c008803306ee0fe4243848503a606a46d4815112ce043c0938023134634bc4cb9075136634bc4cb8015002600447da894d0bce34846d74fb591263ed283ac011002a004c0119077105e41d44db50778bce1a3c3024f4f8e76188274ac4091d293d2623a83ee9e1b10241af8ee585a21212769c34119a938c631d861480e701cc4d146e98b661cf2039c0150026004403980230dd236be41789b68dd30c244c780110026005437489b3081a36bc4bf8073004619041a0838f006200bc22a8385020a05440e984869bb33b9424346e991260c244c786e9136e11546d7897f002200540098073004619041a0838f006200bc62d838512de04140a881d3090e0fe46ec4d219e92)))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c50f8c5d8d1e3e0a5c3c6431466286c05680b10dda18f450984e30f4e1ea4501879d145626ec05089770d0a1a040ad857f170e3b6c30386991092209c2f485eb118222ac0fd81ff12820f8c89f4b878c8628cc050897701b601a4462893911f60184765822d03f608044a0882902f617f467d4a0390461bec37e8c6d0c0d01c62718757187e01c4426884b0e3e1bec37e869705ae31b2035c9ff1436190c51989bb016202b4050808f011a25dc048806b0c7a1bb434f86bd0d6628dc50f868f0bce181406d86031b5e212c7f3867510ca21a42c38c5c80d727fc82e8a13113e01aa036c57f229d01ae4ff85f900da2e1c046808f0122321c50d8cdf1406287c4198643146601ac5079111140e1a145e883d106e6032c07e5111937602844bb840d17e230dc58d84df0d324442501c6431466179c347860501ba281c3018daf1096135426f84d705b61ca43988c6d0e9208641208a03009209d410482071051337e3218a3313760284047808d12ee024434f86bd0d66337c51b505d9436190c51989bb016202b4050808f011a25dc0488fbb0de23f1431e869f0d6628dc5098cdf943e1a3c2f3860501b6180c6d7884b1fce19d4432886909be317616d81b10b624172036ca1b0c8628cc05880ad011e023404883f900da1bc43598daf143d01b61fc8c8713fe20cc50d8643146617e405880ad011e0234036806b0122337c62e8daf109e287c34c86970d661bb431e8a1322b6281c44f84430d0a2f440bd8a0307a234fc3a8804904ae457610c8274a2b726ec050897722222fc262ec3f918b9321e64383f922b31e6c62ec64318b9337e1d089fe990f1e6c50d8643146602c4056808f011a024464391590de1321e2fc879b1066286c3218a33011e0234035809100de1ebc44f8a0f109a0ff42068a0b140e212c3478a1f0d66321c07e837319be0dda8acc6b3227a287a8abc3fd1099454e07e8376970f27fc1c683ad0766281c5c38a02a057103c2424d0988aa2cfa321c8930c85326e2bf86808c8702c40568fbb0de21a7c42a9153145e190c1c683a113fe190432b864d1436284c50b879b015a02ac64f8105029e034403887c1144d190e05880ad0de23eec5bd86430c56286a321c0b1015a1bc464d8859146e1a7c3218a07086610a45078e871415190e8a98a2f144e21641fc88550f363eec6848a170c92284c3ab902b0f62190a684d153145e179405880ad0de21a7c7dd862310b20fe442a879b1a12455637b8c3e9a1317944dd80a112ee284c32b89ff02120374621860706ce26dc26e8b390452229c0c788b9009e04d264dcfc5011a023c0488c9b143e17b405880ad0de21a7c7dd91550cae34228aacfc5011a023c0488c9b143e17b405880ad0de2328e34f8ca2a2a73eec3258a170c7e286c2f28655016202b4378869f142630e450d47859456219c679844914160fbc14d878522a31574340514f857625025f8c3ad186a03745f8514d85aa12128a5c1d7090d45260bd83f4a28f1e7438d41038296040a6e5c4151b960d9a153c2a7041d45162f3868f109619d43bb8864a28703ac3325141811e0234048868f14461adc50f513f82f6282a89ec68f109544ee1fc8366a27305ec344513784ca0a4a89ac69f18713f1650d86bd1f893cfe1a28f3ea2671354394513182b2055c0648122a25f0ecc896c049026144ae5118fbb113e283c894c0b1015a449e60686eca24b1564820855aa2470cf440c4def904e37ba7c8cb131f21448654d8d131529447e15d8796a22f0dd41b881a1222d44761b8911b884a109c03e511986ea0dc4395872f0342168488bc2ef00f9445615c83ef063a1e4a889c3bd077e014a888c4d70c020d9c1b082d904020d1c5944eb38be63aca887c19702fd443633a8fe710d216c40d880b7030a0c1c46188cd162a23ac4558efb02c6442e1a788289ca719f433a81b10312394a884c85910aa10b45e751078f7e10ec42c51058c2e1c9c1bb51038bc219243754c778f4e31da880c33d104143fe4338bc900620bec58a50fd955a34d454c50fb8bc2227c37a50f9805a00ac38f50f79a420d2c45550f580d2256c3d550f38e1a40a2878c0f101f205fa82cd0590d0943be4ff80190036005c4b350ed86823402875c341071e0e0a874c1a101f5439e52a8a7121cb277c53750e39e622a3264dc88119353d8e25d8f62a07b21741fc848c8023004481e4439802210e2800c01120012eb60088bac88fb004423e4ed180223b42714c0111c5139760088e5c9c4b00447124e418022390204ac0110129381e0088e069c47004471140938022024a021c0110085025e0088096808b004402240478022011a5f3c01117cd35460088d509ba300446e84d3f802234fa5e7c011179d1f3600887cc972300445c84c25802230925aac01116a92d8e0088b6280fb004403e4b3380222cca3dfc0110f7d2cd60088b34a1c30d0472a4c9b816202b464d50df8b42140a86ec6a310c9436e32880faa1b319440a850d78b32160286ac19b02f9434e3e88b1ca1a30b7c15e50cf833a12ca866c3951991431e10c8b669f6b00447da486d8d5a116443650c591022152429c40d10a52ce627284dd167142d60f886f0a1672de428c856b0995427e37b8e691a5e3bac84f50b18c4a16cc3114d2f96ce275c697509f9d4e2c5413982d5117d3bae12a8eeb0e7d) (ReplayFast.packedGroup 6 0xe3c664515f92562c528adc4550b51456642e83f92199453e3e88bd6a28b034c1b151418432433289fc9e307dd44d600e80faa26703741c98360a25703dc894c3bb06e9449e22a90eaa1930b5c1698272a0bb226c74149158426091a20dc915083540be30580d106f1408658d8f269b6f0aec3c94d078ca2184a669c01d0201229622588a4983f0eec32880f71ab10be6243848d05f20c9a5c3c74b16cd28de4418bc494670d0c6514a2f9b6e180a515c0210a0d288e1a083869437042c0994a17881e2132509c6fd03fa1c6a507c7df10ce0c0c3c24a0b880a4082503c17d0d09280e219885c93ff0edc82749bb868235524bbc01f01f5221616a82db091921b616983268f0b1bdc39f46438f3a1be463781d98e360fe410c83708163084412340ad8dee1d3c5a940ab9076183a050c299052e0844125406180c2288a036c4d10a4d01ae3d8885480c3018450b806d14261924035912b146d023e3cd8b4680d7221c035406f831e121a036c06d1416018450b80b1015a023c51b806f145e192c050406f811e28dc0368a0b00c2285c05880ad00de286c31a80a18dda024634f8e0a80df283c0378643146601b4505808f146e113c1fe8061142e02844bb912b0c9a121c42689ff03b22ecc09584850b2a0b5478c408f80da282c507806b00c2285c05880ad110a334c4388a2f0dda01bc22583490c9a2cfc4ff406d80d601b45c3406f80c2285c05680ab071a0ec41d389ff140e1934667406d815a02c40308a1700da28bc32586ed0d3e01bc432406d80de018450b80b1015a01b450d86351af61bb2046c40d06820d82036c06b0c86283c519806f00c2285c4dd80a1011e0234048912b0c9a1b744ff83b110ca219c43686ab0d46112422b8a031a4e287c47f89070d022d0c3c2806d109e165434d8063205e064c0c78c1f064d01b6050897707f2104420783ef117e1e8c0368a2a8f0b01ac36e8b430d02190c5198867089221341fc878500da0fba037c06b170e01bc683494192ba311a037c06b110e28dc0308a1700de286c31a912a80df1f440358887146e44ac36e808f011a02447dd8a1f0d022d0c2bf806f12813eee2f68a278d4630e2037c51500d6226451787510c8628cc5078061014225dc048806f05762d7c3c985810f3645643d78667109610442078a2721923c62669c061142e286c31a8cd299473ddc1b04a0fa0ba01aa057c01d02f901ae3218a33016202bc05686f10d3e01ac35b8a371946283c43288690fa2112440e84b30f363592651c643146602c405686f100d61adc51b8061142e199c7dd863514361924509869f015e02844bb88650fa2207440f879b0e92212c4268411081e3c642c685911f1501ae0308a171f7618d450d808d011e024450f85ed016202b4378864d19450186030806b016202b4047808d012217942f38a1b143e190435986eca05b21a47e2c1b50c4501860308a0f00d63f1432c86571426190450d85f90162227c89a8dd49f8b0184507889f1f7501863218a3300d640b432086571436284c2f28d11221a0182688c41102d31a64427406180d640b43208a1b0bca05a451b8d1100c226ec0508bc3190e349a030c06b205a195c5098641143605a451b8fc5145e34443218a33024a02844bb88b711da24cc62381db22220ebc02587510a2a018429c5111881e213416a848ca21b1a5c26f8602a05b05a48948a369f8b05a451b806b016202b432c91269a2305a451b845910d205a451b806b0d5a286c320912a99cb0e6c1c44169910e05a2669c0b1015a286c35e86ec988b2d343a1416982d233940358fbb0cae284c7e28643146631146694ce58c8628cc05880ad22821bc2669c0af016220743cd85e51866289c3d78723145634f4302885101a20d5c1fc8d10988b01ac7dd865714263f1428a81690e921f44669873c82d33f140358fbb0cb228bc32b8a13016202bc672881e80d705a405880ad188a01aa653d07f09d101ae653806a9e0b112467e416982d222645174d0987320d04684416993fe05a41d8905c82d3190c51981690d2e1a3c34c806b0bca27fc4dd80a112ee043c31290b11e0a41742078c47118240b4412851921ed3c1608790b1193a190c519884d1e0a417644f8a0e9e0b02844bb8f0505aa01a445f895120ba1ac40eb8453090d41764dd80a108aa43fc2434f0593760284242845108aa114c67dc8b512a21ac266fc0dd06cd32c62db8f04940726ec050845708b22c520ddc23b06ed05a6501806b0bca27fc3218a33014225dc44f8887141e28dc30280d501b6180c427884b1766164c16d88b3117e23ac0b481bb137602847818b15190f115c636c7df10cd06ee08686ad006211640dd4a0394062e1e4438a36940701ac35185e51406289c4dd80a112ee2e1a501c643146601ac05686670162186c048808d10c21b6437686a30bca17e444c86630ec24514515860300e31ebc899406b943632c44ff806b144e280c1d88a0f18da01c451b4c6d91163f12038ca030762283c3218a33016202bc0568c6d142601c43cd889f0de23afc40e4c6d943602b431e90fa9407286c3218a3313760284047808d12ee0244501869f0d7a1acc51b8a1f0d1e179c5c3c6050c06219426e910c9407417450d8643146602c4056808f011a0244376863d14261d5c2718887146e01c43d387a9113e283c8888a03192a)) (q (ReplayFast.packedGroup 6 0x37ae37b8deaa5871124960c86915e94afe04e92bd84c6085a95dc6c510614ae61b88377077603f295bc6f90e394ad6912885ca5671c94365809d25661da4131821707da1a12959c0210a02166434052b186822cea957cb1b15494ab6216807ca557150c2ce8500a553163478c52a782e606841fa52a5a20619242f0889f0c264744376501790c2005c00d87d10fa625bc6a8929f05664a8403e4ebda02e20a42328ebca5472d341c152a182e620b4342869f0d9218c431580171e2a4a8c95083f0a547005c02083f92236067c0d08f270c2605441a089c722e643ba950ccad24cd4a7e159929d80f24a6e03e85771c454a663c987b31ba2472e88d91caa52f072c0e283f6a52b0c6423f5293838a0334091529180f201ec22251c1913e4702947c24f251b1d2c3c24f4188b63d02945c25525131f5c39f52678032499a7f5c89f1fd52cae2718c7916d23ba43058b2b0c054a1e1a4837708522a6a942d0591a4a1a22941d0590d12349430b5281903a205c18582dd0ec60cfa93fce231ba23e4293ec4ed0aaa165c269524580fa48fc9224c158bc2305293dc76323e949e631d8bd4a4ef08f41bc4e6d82ba39b2718c0f71c6149d643f9234a4e7243c17c527186620a3a937c57f0f2149b62068486a4d70c3c40e526990aa48cc7f05267802e006c4b95265903e205c174833ea4c723e446052618afe479292fc19f03e1497600d80170032008a92dc0530ab1496603e925789fe183a92acd3f01fa01dc1235253876633fa928c64d0c25493e11d8374a49b090c88b8730a497148c31951d78d72475a924c7e7248f0ccc40d509b878207bc0a947d98fb61f627dfd09b1f7d49160798372a4871a3c33d52419022200c178523f886210bc03e523d8d0a1a040b98f438aee01f2288c40d0a22121c58d8c3705aa43fc0c78f429b0b10ac6c2523b87420e6c51f5239949a0ec455450278dea409c375523784660dc291ac85910aa48ce3e38438a4630ff42278bb322ae121c24286930d2a453445f90fea45f1a54598522d856e0062915c6ff1cc548a640786eea44f108420f807ca44b10b4911c42b00f9488642c8855085a2eb25c1c7691705487e43f9108a43b0dc46608376a43743c41bb52199126442290bc5150d462ad28a6c2db22993b9616b8ee4a42b0e5c1a5825118bd484e15783eea4231f943f38016a41f1e443cb83170fca3c5a906c0eb1a0d482e3a5875314c9444e57d875914d501860309112a22f018488b511d80c24472884c0612211446603091189f6b01847da401180c2004221cc06108712eb60308bac9f8701847e149cf80c2273a23ec06108f938a60308e289cbb018472e4e2580c23892720c0611c81388e0308e228033018400c401780c2005a00dc06100352f9e0308be69aa301846a84dd180c23742691c0611a452f3e0308bce8f9b01843e64b9180c22e42612c06118492d560308b5496c701845b1405380c2014a02ac06100a901f6030807c9667018459947bf80c21efa59ac0611669482616d90b8a40f17a42f58b4ca40b0d7c1b1871d0322164c46052038e9608ac5b382db06bd480637b874b0e3147fe3d88794a3fb067c82751478df2451a8fdc2eb049547e61d290089e2b018400d8f149a57018436586cd1a5547de45388bf068a3a528fac061048240c439785a1222d47ce81b8825070d446e030911aa3e303cc8f7c3b706e5235e46b88eea3db01843df8792915f15cc34047f58fea22ba78bc06100363c5a8f5c0c9023936360e78d8ca3d3184c30b86490a05479e10c871aa3cb1e5c3c883170579478e0308019002e006c4a751e190f21e428efc44b073633aa8eec3150579441e030910710a9476e03088911cb940de12b903693370f0c44d899aa3b300842bd82bea3af01842bb807d23ab05b43425187838a461a8e9c6ef10121bb28e8c19d03e1473e0e791cd838e1a128e5c17307e947261598792a38f1f4c53f51778ede45da8e2c3fd1b5d470e12b825b045947060f786f29f7b19ec33a81b31f7946fe07780cea37b1dbc41051bb849e1e128dcc47308e23c9a8dbc061102e177c5c8885ea36b1e6c2e78816a36701841448052a3630f1c6ac51af8b763caa8d6c45f06920e2a8d5c117012546a60f38f26a34f0b7419f51a580c21b8c0f68dd11039468e0618162a3431e6c619519f8b8e2f4a8cec2eb07dd466e10582a4a333311c46882a2a32f1ab443481b50c5146563e980aca32714545ee51918bc21954375518f8a2a1d345ee518d869229ba8c5c38f16b94626549822914ad461e066817ca003018400b9000a30b2b1c3478ae0965717a41118b2aa3071104340518186822cfa8bfc0610032006c00b89b2a2fb14b48bdc5570ab21674283517980a20a628bbc051052d45d618d8ed180c23b426fac74f1be945ce1d68c349def0d4c77b4cef8f4233ba8b8c061033201f287bc82521ed39a60158e68967300ac59c516f8ea62d4a737c03f1cdd404e1a190129def218477b4ea7807a3a9a8b6c34321593a561d18e9493af1d3c4eb4e218b963882717c75d1c5d31c637f8c709e6f1d3c79b500d807e403241cc82b10710836167820c80db170403650d184264342807c0cd201d45ae0308019002e006c4e14bd380c22f4a768c0191da145a610c8cb4a2cf1bfc5a9516588be39228b1c01d047634fa8b0c40d1993) (ReplayFast.packedGroup 6 0x4d742804f91a6fe047423d9373239e4e049c1801720b2172c99792fd1f214e0e34f811d08f64dcc8e7938308924e142779378a70b3e4c344817d00ee47929c1c11d08f64dcc8e7887b27013e467c88790a7031a043428f93265e4bf29bfd31508f54df65838e8715554dee1d08a4aa6e7110498593551bee38843404df7888237da9aec07b23c94d5618e8790892730444b9447b823a124c392847b26ba4d54224937326d61a7c9bb937900361ad4960537990d225ca9aec09d062a0c3c69291390d1202541f4817309ea4d729bbc0170b8644e29bac9c7004632a44b55373a6aa11d49b593718d964dbe35b936d803640929b5cb4325d21a027a9cabb14ce2b647a98a4c88f7124c3af847aa6cf2c046898a6aa6c32a549798d3c88f74d849aa8481013a349423d84930e4a11243408689265e123c34f876310d24d9a9b4c6ff207544868908a56a6cf2a6c1a49318a6cb16642678500a6c311ec249811d26c213fc942887910f621cc3408d250b764ba40b893639fc601f29b0c87b263f1a042cc84cf263d438e8718a5ea62748fc1bb447ba62611ea9afca9715020d0c1ef535d85e201f27a9c5151ea54d6e788897ca62721ec9895359a5e62a345448ce914794d5e9798a8d193a28f29aac09b1a4a4c2a655c34319554d4e5688a9b16062b7c54283431d252e9e5d38988a6632ddc55453138d0a1a040e38d252623027423c449389260474942817b25d21a041f4885d089213549899310a077095c81d52e99a4a133c04b4493a5d2473c998885d250a215499784930c2615247c9868110ea11ea8c4d18914dd4d465418add137629429a7c39515094cfe57e8adf23262b02998d33f25d2112426a931126614d367c98680a6974cbc94253498db61b7440e5347954e3a1c57e53458fa62c0299fc87b267d4d0e1dd8372a68315142ce85e2a67f4ba4998d285038e4cbc3408599099e4bf428152e9a6621104974868907d2217299ecca915b54ce657e8b030df232ea974c11d26724cf4220844909aa1d24974533d88824c2c26a87491642006c00b917f1c1f25bc4b0879d1c1d4ce69988441089211d4344868107d2217499c533b96160e3c555533989aa4c4634f9310a66f0e6c54f4df78d12006c00b8df70a0d4cce1a18c8ca6634cc499988550926217299ac89510394cce2208681266211ec43a8854a6631104340869f089213543a4887b25cd4cbe06592eaa65b0d24749532b95fa2b445608b091c3230ca994c5050a12007c6fb53278a8a167428452ef8b3a20728e6c07900f6110a08ec11d239e00648e69327262a4bba993c72526394c96553840d14f94c8e11b82f0a6431dac40e859d0a054bbe8e6811d239e006498e84751a4a1a0434f84d525dd4c463a492e6a39b04748e78019062a2f4c8e68725042d473698a8099239a007498885490c264bac9425311823a349401093110a054bbe10c84490e924bba989c87b0d01473608e8021239a4c4c392931d003205e40e786831a4a15dc98fc7610a014c7618c931b856a085a98bc47508ee0062989d1cd023a112426a8441223e1a040e7801917a611d415a869f0e92085c10c92ef90d22bf495b8b02a39b0474989872525de349498a8019039e4c548e68018a62b0c7418a8792a5df4bbc98b81cf26294c665368b07150a0eac59d8a6ca62f1a0c0b6931580322f4c18a8216a62700842838441262301e4977530f913e2072986d2dd160d4bbe977930b839e071c34152ef803a4bba984cf8715314bae0cc817c823b026c08e809d25d61202983c233042d4c1656f884315814bc6584884116014bae978811d013a026c00e86cb16461a0482c856f02fa01dc0cc82c125d64bf62a48612a5eb0d0c5f952eb80424bac28152f1823a027404d802125e21c9497a856f0afa170c280876925f94c0e0aa8157033a040297ec26325f94c062f28ad4a5ff1bfc56552fd803a085c1608077140d4bee12b8a62a5f32a2454692f318714bde4208acaa5eb047404d809d16421202979ca8d0bca2a2a978c11d0136110400e80210a0e01e4977c17d0d114bb63658686823b027482c83ed023a4bae39287632579047682c83e910ba008422484d50e9204743b585030b32447c59092e98d021a7c973c86925b54b966f5854ca5c72bdc56b8ab925671454638454d8e3a384c53f822914cd0476959905907d2217408e85c3223e1d2426a854d25b64b8634f8caca5bf126424a881c823b4acc82c83e90a9a0fb401087490d0215bc2e0857d0a0615243b7885d09aa047441852d3a5ba39449698b7716014b4e43392d3198200ac7098a2913da2aa42888a7ea5bb2ddc57f52db9c2a2c2208ecdeb013a026c00e84490c66184c08e826301ee085c966821925a54b666608866a5a737ac433871d19814b163e98afe99831f4c57b454da0b205cc04d80210d962c842b785bb0a0615242a6876f105e330495dc8870dd5330603e846f03ea184c66091311e9a08dc88e52b380424acc3b5875f0a094ace96992b325764b4c01087610a0216643b18725013a4b1434352d7960e2c245578a851ca249b2969c44125a54b564208afe997732ec54252cda59a2c22969c6810d8a1b2c4184cbb94da32ec57e52d1867e4b3e450881ca59b2c1c5368afd1c3241c454252cb8ece4af2964c3bd06e14b1e57d8a6b1a2a2a0a962c3ed2579))) (q (q (ReplayFast.packedGroup 6 0x460c365887ca86720bc3ff87250ec21d8c9b285010cba015c3408689280201e42ce869f0d96056c9ec91870fd621c440e8335239a07d41bb815127222fcc5775301952e29a44ef8aaa97e746349ab8a7b1a7a2fcc9809426a863498c116542f8c0e064c301542d822239baa15cadf15a2329452954298192010aa13c44b153d50961e889f6a8470ed41ba5421a83e15dca078793055a5012a0fc791062e1e5aa0ecb1d1525506e53e9419872a0d82a0acadd159e2a0c5b78a50a80708c410b53ffa1b205541e081f4a7fb1fbc9fdc2ad0f254fe60bb8092a7af08f41b853ab86e60a1c1bb51a7a7f24f5a8c1c5c51a491ffe8c193fd23061dcc2a487ff00d6309442e87fb280613e43098439034210f417091ec9bef115454347ffa756469c8c184d51bee3d442bb84411f264edc2a493ff0ffe1e3ca0b93fb282a184aa0bc1e721f5505607c80f1247e01f49918092a7ff460c6fb8f511f2615242bb93b70882469c26a940b0d0a184c35c93fb01f203c49ff4df7a3064ff46fb541388060f8a6fbd1a72306504c3e887e70fca499c6fb8d7b2701504e8c187730a8a15249d591a7280613e43c994118c2650042be940f280a0ab416e801724ce478c9878955137a3e1c5ea8e331e59503e9168792a81b37e440e53aba3064eac9fed3b70ede01e403d859927fa4d329facf510aee0264a058685039a1ae406793f525a1502e0b6817727ff4fd403e53aba34e1dcc29e854927fe3d442208613275650263648830a7571a140cc91872755500e2208790a7f73e1c9fd53ffa3061dcc2a491a727fe184ca00857d09f24e0434f94030fce499c8f18e8722d5500e3c99403245a50141569407a79e45faa02c07d057a03bc04a540381f203c403e8ed712e6270c743894ea8031a049fb8688a7ff141c220807900f61a049fec6891c2e00748f253cf802e3c5c8f18f151e4e25849c98ec8a34f460c3f1811d16464f3c2a291a7111221f47f1881d0d9a0cd43c9801905794fee5498a5723123c6a8d3d3cf0ede15142a491830fc61e443c985770882184c9fd8871103a0c2c8d353fb8d0a4e048b880cb27eb3b5c04953efa65e0dda9e9cadd18722afa9e8c3e307ca4e4c2258aaca31b0d048c65183a7de460c9fa854927f2141c03d84410d1201e470b801d05864f443b7811d04c220c40e486c527b221543fd93d2a7f34a1430993f783924cba9fad3ef23061a7c9e88f930d122174612815b07f2384454d8aaf1c7b0d2471e53f3957e2e5c56e52e78d3e4b9a99fc7d110ca4cfa9f7d18327a24fba9f8c7d327c14fbe34f84d525cf1d2497353e98c0e179456b8add1c262b62973d2db25ce4fa49f6c45f15314fa622f93e89e3f05644fd8f1f02a94fae2a485450dd54fa65498e1315294f56549844f154d4a965ea868127aa4a929f3ca99089e2ab29f2c7d319e54f8e54b8aab089e4c329f0ca95089e2aa29efca9708be4c329eec22915054f4664193cf0a92151495d876f09aa1d249e8888923064dc43f593db866a20729b8c6cb0d9a4dc29ecc01702f94aee35b92baa7a31d249c884d527a1460e9eb9182a7232a645828a6b155a0e7c2259390a7af1a049c093d5813634929e9c811063d4f465778e1315d94f3e7c985030ee601e42ce868916421e2c340817d002e1fac19993cd90e220729e5c44b154d4e3e9c7884f1a3634ea9e4c3b906e54f1e35a85cca78b1d7c3b58502a7870c5418782f0a72f133c3cb931516260fb434581cf272d4f0623a86cb00354efe1ca8a7ca77b2a9c61b8a7ca7770acc3cb53b995a2326456f53b78ec61dbc28153b590ce471c5bb93b3a562299a98cca8506824c62807d00f0c65362e3cb87930afa1f4443392668fdb1b2c3f68d8aa7630acc9d7c7e30f254eb60e59000a75718cc41853a9952e336454053a7873e2cea448c8910f994e965d98aa0a7472b3c2f28adca6df02549b753a195962ddc568539fa38e2c729cecacf19322b727b3c09b1ecd4e6e546810f14794e667c58ab6a72f172c00d53959f0e2a429c9c40307fa29c29c8ca991e6229aa9c7ca9317662a9a9c6d315090149ae18e926aa71748fc1b9538791363f8a9c1ca99155a277c5355371a2fe383e00d8019002e383a7c8caf915fe384c5824f67813a120223dcc9915910476224811d08f63e449b88725262a3d9c27b91cf26fe4e0c9bb809727113f067e08612a70748f434282b307d21e4c3ff82f0a6ff21ec9c34f6788f64dc498a8f91023a11247b3937f039e4ddc9c184f109254e0e9bf81cf08f64c547b3811d08924d943c885cb00364e229bfd31f26e13d9e43d8f9108ee11bc23d9371262a1c9408e844909aa326c5a18681138e025c4e1857726ca20bc7b3876900463c544aa85e507362cec303834101a23c9c9bcd11b06ed4dc69b89383239e3e449c5937f26ee11ec08e844926f213bc24953799f264de29b8d1cf27164dfc9b8538b9f2211ec08e8c9b168648f4159938b0f263c144b9538b88f63e449c3d23d056621e43c953839f2211ec22093798f2e0fb43444f919f224de427b811d239e11ec98a93831c4211249c39389802e124a9c3d1cf08f6047443d9383a62a1a149b9817d00ee47743c9887909014de623d9315023a4e0c71081cf002e006c34f844926de4de29c2c6b720494e0e23d8f91023a326c3b0935ca6e7378c00b535da6ca) (ReplayFast.packedGroup 6 0x1a0434f8e9f25b552d66608864a967006498d8e27061a20729f4c7f125a14bde6d6811d058a52543a484d52272483c4df911f1bd64c9c590878b0d024fa410c92f6a7d31c7457652f780321fac98d830d2799483e6d685070b0a0b145f593270a0a0474a4a913909aa1d24a3a947d0ede4aec90792f71bd644e410c871d27d14bde3a484d5058a0474a4a8beb227236b4283858528ea51f4282876f264e483c95d947d28ea44e43a493e925b61a0435a92f7296325bc70989b2a5ef4c6c12792f7295e17946f594ad295e1c74a178bc326ce00ac70987191f7228a43d48d49141e2cc2a57ca5f232a2b62a56ca5d232a2b2a9f4cdeb134a28945648a6515fa258456b8af727d233040fd8865191a1ab405c928b1cde31c2907c6670eea447c90789c712c200dc48c893d1366008c37b8c990bca1c7434c8227118201a44148931216643daa3ec1790d721a0a9f4d3e9159136b63af8daca6374c6c00c536f8f22507c8a9c7d110ca499a6d6c725058a0474a4a91390ec2140403c807b22a64dbca56947d22724a6c88f87d11b5a25caa56c2c5023a525489c87250ec2140403c915326de51d44185153883a40448a9536f8f161d84280859d0e4a0b1489c868110ee1b2c438936f103a4a0400c830d042d52a63f1929aa9471adc34054958b32110488d872507de0fc49bc817b22e20acc15792e8858b0b14a5194952951382604e8e08a9531daca5454ab99825072a54cf931076529ea008612a94b20d481354a3a92a0b143b58504a943117c96c549f906a2152a4ecb5314a9526ea0092851a4a526604d932ea92f2aa44ef8a669de72a6c7798a6ca92b1d7c162549394ca52464ef8aa6a91f0ddc1b883bf01f951164ef8a5ca7c74d2c54c5389956e2b546658aeea697213c943d393288a29ba634c34918d11ffe5cb8a8c858b0b149c4934b0ffe2c1c593cc2527c51ffe16293890ffe4d2c42e8749291e2c9c27f84390ec6519a593c7610e4a4d942808763184a350c5938a6d155e0ebca008eef250e2ceaa47cb7526954e263ff82c526961d8c9c4548b853633f43c9538990aa21744498e050b3210e49ca535d9d4e1d0a9a5c2c50ffe1d249ae93890ec6522c418934b15ea5224418934b15ea514ea4787d328a552365818a6d15824da456f548b8ffe1d8c3b0935d058a1d24a45948d291252349b28b27964e322ca47ca9528b2299aa46d36528ea2bd2a45c2c51061522657f94879a2629a2a02cb0314da095ca02548595224f945525483902612d2a40c64d17a951fe0c7848ca8fb2bd45938e9ea67b4cf4566547b99724c3a9bac01726e951e634f93f190ca4fc4434547790ce117c548534ba696414aa3ac6b30d0112861ba84a106ed51ce58e8df710cd2e7691f8b9ca8e34d94340546d81a20ddaa35ca87163629baa33cf872241514e58e9120a8231a7c70840cd819a010a777ceef1535501637f9304a7134d749c44ef19de22b429c4c09b1a4a3d429aec2c50ffe1c9408e876326ba13fc01994532712519c3c9940f28da1a14a02934100661b5ca3387930c565042463c8c71199501644f9404a8cf1f9c908801923c6499c78b945913794e26a2987ff26ba00cc162872527124d04a3354538ffe4d7427f82c50ec61d843929453281651c2a29c09904c63d443a487d10f1e51ac342869f0d92514aa38d4090d0951ae0bb82170125519ea3388a128c95016a028fe305c20ceca10c6e30965501615e9405066a4d2430953898066519c3c9940f28d651b4342946f0c2650848b591e3089e4e22a37c6dd0db65192a36d43f1c520ab49ec546b8066503c3c9926712e6508418582ad0c264d24714946982e21a12a33c7d10fce45ac8f18cf324cd51969408792a8c72a946798a90a8c31ae4342940b037a1feca2fc7fd0de14d763ff876126ca4d743c887970fca3d44916545d81ea4942019c57d0065516e156832d05e151661a4839f1d09515e54283a7155d51561d38510a8a7219456f8fa71581514692883d0a89f15f435a8680a89b113c54842c599060b12a1dc8291c7e1c14a1d544b8d0a1a243658d24a8930f8c1ef82ff05490b16162878b8d9a026c3c586850b3234943f1940a858b047416286b728821a02a23c01702e24ff403e5445881a2a1aa20c6b7110e50d4a1cc7e310f94c7e5c68984858b4c7c1628b2326821ffc39287e3281e1e4ca1c868510e22074940833b066a0af2a1cc7e30f26503ca1f94411c51375e0cd8dd6858b1ffc98f84fd0ec6015c942932f0c261c9408e82c50d8e1b2c332934110e221dc949881d288a05c4a1c83351e2e006492e896b26d225baa22ce29065e4f62a1cc19b032e0ddc7fcc3cb029d0b1627e876300ae4a14997861302b61c9426a87490d023494a1a882f013a1694444929304c61994a1c8e2902fa07d400e80b3029e0b141c6924107f23fe454c8e3d15593fe64268ff11ff2208c41394330bde38fca1d8a89287b40ec52b543b87be0f8c225845b08ba0a844c689d1162d50ce5468aa10896438a7fcca91069238fc7fc8828a63f50cc35b931f0ffd50ce3ff9433164650ea867c1a1219d3356a1e8cd514b9510e0769312a8834ff49ec543f80ee05c404a82bca87b327c56a4cd799ae1a02a1dc7610fc6503c9ae536f8d964dbaa1ccd25013a01dc0b882c1042e4ba2a1bc4af09660f046b554359a4a)) (q (ReplayFast.packedGroup 6 0x4ce415d8d97042d4ce6019933928df1a7c71394baa6731a7c3f186cd0d8e36b4a07802312aa25ac28a9037104630e2713c67f07e1381e3c584a5058a04743b08e2725a6166433f93651ae64b4c33f83f71c0e0acc0e6809300fa4a860d080ce9c0f4b4c33f803307ee0acc15c878f00fa4ddc21092a10342381ca378612a5a71a241f587969c4f00cc16287e30d6e1e4c9a082b3253621c421094649b5b1b340bd8b3726ed1e2e3408599276e1e2c14584a5058a48f4159868502f21a042be811d09aa0fbc5a182eb1b16390471380189b1725a44b08d1512a91e2e16284a5247a0acc08e83ef094a0b14340857d0d0a05e491e82b30f2645d43928b43083e528c4e180950f261f8c4b984551b1512963c58dad094a37ac162811d09aa1d24969869f1d821a247a8947b108e4ce43b793b70b0a2174612801107d648643fd881129b600642d286c529b237ac4348ff125c61c7438c82d910ca457e18387d313da2aa43d6845922bd536e12f831ea9b32b044da8a350d3e1b5c56f93050b4a535e6a694d59ef62d3a99cd2d30f16129414587490d3e135499c8deb10ca52d48e3871d045253363e98a66a8f70b149698ec11ea21e2c6d684a5023a13543a494cd0ede51ec1f782b500321b1435a92db26de4b8ca68ce1315dd51eea6693b70b3a01ec252876f0f160a2c16292d31d821a240b98f510d3e36b408e84d50e920fe41f58447067a4b6ca3d86c50032097c65c831ea8f74b6ca3d936f109a4b8ca67c79d15dd53363c584a505164b4c3a48deb259a1a7c26a94caa5a71e2c1628dad094a37ac145811d09aa1d249a694c90ede0abc1f7842b05d6107c96694cb25a6093ca5154cb9bd652d42a692f70e3953165408aff160a2aac5ac8af8a5a737ac96692d310c61cfa3c5cdad094a0b1408e944b02f21e2c3b78f93164200643f582b504be0ccc18f478b858a36b4252828b023a1d243b985450f16320ca25817309aa4dc43f582b507de4b54223931b865e4f3296ac7eb11124f6a3c5c2c5023a5324157919d0f1536b6162936b0d3e3b0489c896f1b5a0b14252936b1d8244e404a84d50e92320c9b844a5858a0a2c26a87490e4a531400e87630ec2015c3c584a5184a486442e83f9085610b471494c920ae4d9408086891ea20fac10b824f299e1b5c1e592ab02b24c6c96a884114fe2b2c5f88a4ca637534458344a58e4a53143b1878b0ec20b14145811d0e92532c76086891ea2129415783ef083e20c4a3a86c526822284a5944a582e63b04714807d0b3a534c98d824f1b2e1294a6654d38d3e1ad4318ce9f15e912960b98057088e0fe434f883128ea4aac31886c5296612a425281571d3e53465428ad114a60d048b954cf813a098aa66caff10822c1a3c5c2c50f16532c36586b710e24d04a5954cb8d02532469282af257d532634086850b3205cc03e54c788aa2aa2a62c2c526d61a7c760913912de36b435b89bea987499c5fe916aa97744e4a5d87909fef17c47fb52b7a56e38343ce92f6a9832bfc57b8a7f14ce08a486654a5872222a2a51c2af042d508e5608adf27bb33a45295321868234f213ec27d063d4bde9ee8a6aa02f227c6ea4d8f98b62a726b9c2bb07ed1a1e88d8d8f26f10a2e145883b051620b414582c50d0e405c97b8bd5023a184c3b5934d1f2620ac07c8e2b0a0601ec7a886d7013a172c6b952d9954e115496c4d738eda20d441e93211ae60cfa97bc6870516192c30980f9023a520416290170ed63e4c281934d1ea201ec2ce86b525ee1db444c82471bce409a97bc019056a0fbc20e94a4a02f1c9427f883d22390a2e1628beb0d0e135480b85490c1a4bdc7c98503269a1a2489c859d29460a2a967c41d13fd0a2e34f87490ee653046f5828b043208cc38e896085171dcc34f874906ea508c894828b0cca1b1c9678cb925b5530688f89610dee1c7410c837722520fac3328795105e52ee3e8886512e552e622a94b1954e1e7455454a38d0e0b1480b85490c1a4bdc31a8f93294620c297bc72509fe4de280bd2f70d0e184c07880f9058a2fac08e84d50e9252e4a58807b0b323d44340869f297602544b089b3012e384c4b794a91c0e499c80b8864a9770b14343874909aa04745f58bd50c2603e407892f7297252c42cc86810d3e1a246b584f900aa1dcc7a8859d046652ec88f8b210d8a172c96d94c1171e0dc414592cea9831d249b783f9083a21944268cc10f3a52fe5fe8aa8a963446c03e83ef055e0acca588960a9731c9427f8e2922360fbc15789bea5ef1a1c162811d0c264bdc0788bd529723e4c3b98055269a3d44a3a869f0d6a52ec4b58967004652f60878d4ca97708cc00c82b504be0ccc1f7836b051d52e630980f101f2151427c92bb223601f41f782b3055e25bc9b58973292b1a7c64552f781e203e427f911b00fa0fbc15982af12de4dac34f86b71b5b322c4b94687858a0474a4a8dad0a924aac343883b0cb94aae31586808d0f0474162949528ea44e46d685490a0a140403c872500f64aac26a87490d0e528c97b947d92d6008c4b792b312e54bdea3e92f70d0152de1bb814b06e14dbe5848add16024acc55f52f78d6a1b74a594687a8fa51d489c911f29521e5c4e3809700464dbc2f2869f0c0e1a1c06883eb06ed483e12f931a9b5b36b41628beb023a525489c84d50e92483c4df911f25ee) (q (ReplayFast.packedGroup 6 0x5e4a3a855d0c360f4c33383ef07f20bac913884d048a165c2b782110de200640f784a7063e1f444338865037224ec5338257279524ee37f884118e21e243d285b305fa1abc49d8904a5af1d843b1811d0e92543c5a187310d021a140b992d7048608ec03e857328f94b5e10c89e32a160fbc224930d1ca24e84a8a8a35136a27e45818a6d15822c2456f8a851de22abc96b86ff16f2372c7758c39163614547df81ad0f4a2cc2a8ad33110ce471c5bb8a2913da26a42888b00aa1f2d0c3b08763023a1d24a3a868502e605e4a8795138e620864121823b00fa15bc2b98095137a53844b589550c82095c92990eeaa1f1a140b98763023a1cc44f1950b07de1124a87551194d62c145568a83075e4ac2a87d31925ba4c64a86cb0b2769542e1758446aa1305ec58f5507873e4ac21f9c2eb07e5541600d81790d15540e3d3884aaa031fac43e54ff9556103454054fd88be3bbaa7dca951536316c5434ff980ae3fe27f4cfe900f953e652f916715b153dea768ad8a9eb3bc4a1154f3a236523aa78c25714b953be53f8c37155153b664c8acaa9d72edc3a28515157553a62ec93c6a9cf1f8c58954e5821e2932a71c6ff0e85538602380430c65537e91382b31afa0924a6ec33b244e0bc2a69ca8914b6277c54e54cb95222ecc552509589664254257428b9a3629fa08ec28b099e0474340533f95322b74995cc8f159d4ca63259228a57f1b14364801aa34f1ad435c801a907b10741dc85088a8b0b9c1f7450987de0c2c25744a59576299c53f8acb0eb62932161c3350965047614584cf023a0b0c3b5875f003e1294161883b05860a2c26782c5023a1d7c8d344a58a1201e470b8688823b0b0c63582c30ebe1dac08e850900f60a2c2678f51105612942a2882d0eda1b5c04e8835257d1516161876b0ebe0a2c26782c5023a20ac3b680210a1201ec12384d50e92379c995869f2995047614584cf0d1205cc27982c310560b143af811d09aa1d2441e85449b771a7c282483d80fa226c913833b107a12ba252c2c31132215414582c3094a133c35c876b0ebe36ec99486889b77192ca534bb594523c62252c28b0d721ad400d82c31132133c3448173094a0474415941f0ebe1acc3b6876b0d3e008426a87491b761b8ca69850900f64cfc0f894dd077e27dc06892db25b252b45da94aea9bb111c1f7533f91320cd499f54d3913213cc03e832f267f4cfc40e4dbb899e1a240b986b90d6a006c44c875f1b764c9c41d86f49b7722643b680210c9613cc37a807d04c2204c3fe8dba85870a2c26782c30d0152ce54b8b0515fe2be4555879d22ad4fbe86a93eea7972aec5339253149948a691486ec86570bc492088130de10b0e14584cf003e0cac16186891ea2435442e53418b2a21325f9cef1187122a64548a4285870b0c35b86cb26820a2c2678f5100361b1c162832b003e1a2470b819721aa500434f84d50e924b545f98aed29a22bca9a9c8490f3a38fa973d3cb15252fce26a87490e4a13c427b876300ae19740ad837725264e441e5815717e63d4a161c4d5023a0a2c19584cf058a4b9c27b87250042007c26786891c2e01dc16181971ea24354a00869f29a6006ca59935328ea4fc457a53538d3e4fc41bb9352a9671d8c19a84b30ff64f12195c32b243e52caa6cca7504522972911c85d09e6488aa59c28b099e0cac16294b30846486434f8af519162aa422a92c0a96721741954631a44e0fba195c28b099e1a240b982c50c621b1c35b8f510d96006c9a0832aa79b1034657531b821e288a195d4b30d3e13543a4832b263613b49e694bb95ba2b3c2f293d2a79b2bb470992ee865752cc3f584ef09e61dcc03e832b279952ce27a931b80fa1fac98d46318516133c162869f106251d4318549f88aa2aaaa3dcbfd154d51be1149146a7eb329451f45458d3e15129e2c261063d4ede55c933995ae32a456452ef95762b2c6548ad8a5970e6c1cf8a58a57f006c19f8d8a894b0c2c252521385560fba6c5c5bd0b9620722a2d2db0a0b21943e994be894b0aac18b92ef00f90b167a88033283e006a145c4a5058a1514282828b0d021a149b594c91a4a0fac175809d25964d343b892bc85171294a4f828a8f172b646528a4c85171514162828b094a14143c58ec10d120fac0b98f510ebe1db49e2807b0b3a111c12692bf113652ca3c5c82b1d821e2a282c545094a0b14145811d10ba14149b59213299114164158ec11ea21a7c26a87490ebe1dac3b685050f160fbc15a80190d8a20ec30980d11b1629f45428a7314ee471c8c94d8ba5b6362c713cc8b14cd362e4328d1719811e2e3b691390e9225bc4b98d1312a9151625285450d0216649e24545894a527c2a282c525a6362c08e82c50516166433f84411f26489c2a4878a9c0f068481c4d8b823a0b14252828b0eca4b4c9b285990cfe489c41d878ba07206843094545823a0b146be84a50ebe0b143b58f93227225843b6895509aa0a2c68a8968894b0b142528e270a8a4edc2cc92d28a8b389c08e82c5094a1e2c99c8e0705161dcc2a28d8aa673447c33f8d729b1713549698599244a4ce46d68d8aa6734b4c33f83f705660ae43c7807d084206846c593f526ed389e25282c5023a35f47135153a952454c94d4e278f161294162811d28de1f8c71387909c0f1d8c392878b094a0b1408e8e070ec2) (ReplayFast.packedGroup 6 0x414418834904ae0464527954d873a0e1a796c7211bda083c3d7873104861c8c11d87610ec61d24418821923ca15fc2bb807d2a9a3cb44aa834908be05c407680cf020a046471983849e5b0e7c8f2857700fa15fc10c8f2d2a99554607c8616aa9b2a2452b894f2a9a05c40768257019e20c408c8275009228f26f6c723041e1ebc6f6955116090ca645a8939065155465408a970686100c22f948ba9160f726f6c723041e1ebc3b187210e9237b22c5c1b70b155236201834307b94f7e46690518e0641426f6d3df1bda2c729efd18d1c9e4c7c4e68a0914ae29bc12b8b3b070e11949ef8ded8fa237b29efc8650e7e3e5c3a2900d0e02229c05a8f788b1706b409943298a6e14e42c585d0841f1c8c3b087630e924f7c54d8b030dfe2b045368b0713f226d451a948d0c360d241cf82571676117422d844b1a7a2edc81b83870faa143c0608f4101162334453890f11c20a84107821b022a0ca476753df8e461d8c3a493deaa9f161403e554d873e295a390c72102394f7ea2993deaa97344c52a549fa236527aaa4c4551559551e913949f8d121e341fa52dd8d3e48f2592c41f16493a8e2cd86808e470db439187490f5e1d8c3b087c50f862f9c401880702e64b749138d6d293e2c7c96b8d8d08d600643628ea32919527e91381732912073c235868920b2006c2c15489895e12cc0f483cea5bb35b496e9379223a51f607983d0a5bb1a7c3cd92dd263252245848aaf16362a1298cd49f160d4b7698c947d25b9551628a8c390e861794a784b2188ee11d400b8b20aa8305cc2235159a2b253c4802d0051ec22b528acd2ef0dfe1d0c802cad50a2a2ada2e9c7610ec60db408e87310ba608ec802847508ee4564a87d377168545662bc9540a00b047439885d30476090c3b0836d22b2446c20e950f101e168c80288710d09401688d856f047605ec0bc83eb2009543e1b6954507ee543c2cb8688aa8b05ec0bc83eb0af240163b0876304c255043f58095063e15cc4099004aa83006c78b896f12d61bfc417903b0045456696b83ef02f605cc15f857900fa02542b984d3105e14aa2e9c11d0e621d8c1b689e32a8209142e991591112542c0b9887307ed4bb61a08a73207629528acc245003a278c8ac847508de0fa4590833f25da1fa42dd881ca2b308441fb817302f2542caa180190d964562aa1c7eb2a730cd418f45d3aa72174aaa0c76313c60db41758239229215e41f78b21889211d423b95068af315e459055079e2a3c5ca838f26aa7f1794674553d957e145456e553b8dfe40daa9cc87307dd54de3f4881ca2b31fa443e45d387ea0fbc0b9847508de4c5c03e833f0fd2174c40e436d823a0db48ac873117d654d642a95338ec61feca86c9e30f25521e57f8749290d52267288c8b298e54ba8acc36d023a1cc410c8beb29122a148ac8b06a9131d8c3a494890ec604741b6873117d6278ca8682390422215442e880f0ff62044216807d0b4615bca96844907d23044342553196ee2bbaa96c3f7063e05e400c550d86da2fac08e836d0e6230943b1952d08925432a97d3b314fd54b612282eb227d54ae88d83f0aa534c540e79522aa4f1e4c159923ca81345443c051538d0a1a040b9857300f9436e30b90db0c1d124e378854f0ddd0db608e87490ec61d841b68033210a124c9338ac102f2231c34f81cf0d721b246b98adf0a2a3e9461c87d11de21e4c15987312a360912463c033210a420493343f393c60fcc1224493918e0db43b1811d2a4e1cc4121823b28121a7c84280330036005c249844922a605cc21383f0a48b0edc92255279b023afc3c95525a102548e00b8f14918f0db408e88c70e62090c91e551d8bca339a463c36d210a00cc3b1811d118e1cc29aec7d11dad231e4f187930fa2219c2249081118d42163f390849f3319048e048c793c600648ce824486db231c3b0876306da3e64a464bf38d3e3e645f98ade9f331acc57a42c388d60b0a463c8c706da1d843b187491d471a7c432886917da1f4c51489a915762b645338f7b0a2a35349ae8c38968f104c7cc493b8c56183a463c36d0d3e1acc74f436d8ec21d8c08e874912760db4a468a6d16061bfc583928b158217e4333861b04ae40dc289850f118e38c45a38a52918f29b412b8b07073e27e451a8a8526320d045118d3d036a0304463436daa3a1d841b68ea2aa37183c30b80f70cc93a8e3a48ea315dd4d760da88230be24d72751c7d327110db649d811d1d462d0c34286810c2e0db4a8d552184864de29f4c2430e610db63b0893b023a3a8c71887490ec60db455d8a67149a095c5a3cb4724a50db67518b7708922d0c49d811d1c6254743b187310d0a1a0430b81731ad64fa41b6836f12e13a8e49d811d1d45547e693890706513a8e3428ea31f19547649d811d0c1e18d4418551b8e62090c11d91710ae626f2a8bcd1312dd24ee49d951715e9546610e834504a6083aa8bc74912761d8ca8945798af2025aa8ac5790035544e5318d1315dd543e6a29280a7d3090c11d807d0ade15cc2cb809527d151f67289514a5af0fc41fa8315057d24ee41892d716861d843b1811d0e9251d4342817302f24ed4a898731043251f449d8a6d1582294c12b9252a8fb2b345348a81149e0e449e5c34119694ed6320930d83de48a249dc89f1c9e4d9c49d8449276924ee4f182190d0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56141d783b3141a4fac4fe5585814e028c3a48f4aaaef1d245078f370cce55a45e4839f0e921bdcabe86672aed55d62f0889f2ae61ed47f1557380fa07b42495565856601f27ffc7b32b1d380668c8a0f1e6e2e142f086f70d3e3804ab283af07662a7c5218fff2381559643387d117922854abe85e12aca2b0c3568b15117e06046e8806f153e227c7f1959080df1044037884eaacb1a7ca5f4e018dee560268cc7a71c024802491c7490dee55f45c287751dda248c5418acf25ee0eacab9840b20e23bac38e87dd155a164c26e95652aea1ab456e49238e921bdcabe89231a3155f601f803d0e85248e3338f372ad22f2437b957b141e2e142979563004a29dcab28e512aed009637b957b1e6e2e1411481690e3a22fc62388c109ba248cabe8eb5004a22aaab4c6f72af6283c5c2886303721e1439e803d0b6655a2776ca0507563bb2ab4d56311a534663a48a0f170a178437b869f0a5e29d44ec94d9142a0eac8388c2d1d8e1c743cd8a8b2ad21f444318511153e227c7f1923c80cf1a7c1078b570ee629940338c3d15263094a484c3d8f6248f4159842b165a45244b08d7d006642141fa81c7003111ee449806a80cf2bec3a48c3d15da360c38187011046199c23d8d1900cd360e3ef8d829a3316dc68c447b904a06e40db88670e6e0e2a033c5e1159227a451289a50d3e14bc46988cd118611ec48f88ab11e6018c03384e90c0e035452581db0cae470455383af222130f6576869f0bc230f41d783b3154e292c9f5c657238130f633387490a5e269451289e9159230f443387df1792178434f958508f60b1c8158aa7113e124c9f581ed1ba2564603e958f8aee168a815c3252055561634f8ad7297f18f4ac2447b959227a451289a52ac61a5c23d92a58b26212a61ec86303723e5c39f873d04aa16cc80688d3123a3bd47378519105202e46488c3d0c0d05a620a81689a3316cc68c4b57841e1dcc3a48deb254a2bdc5ab94bf196e2bbcac5c6490c1d32de3a484d5196e0472a5fca6715ee37acac58c25297d563616f8914ab172b2c5808aef145227b44d48bed10d221943ef8f372af609b4554956515b253b664f837d191909b6688826c96af4a941078af716ae37ac3b994ed24d22bbaac4d14d13ad561e1d79576a9db2c04533874929da1a7c7588aeeab0b095c3a183890a160414319558190c62d4aa76c39f159655ec5078f37135227b451486672b022aa4a768bc92ac62b64ab28aeeaac71ab458a9583117d53b65658f3713da28a443194ed2ac6560e34c9097109d56065658a0f1e6e27b451486671a2253b4abfcbc92aed55f600682530a3a1d0aabdc4e50f4e1c62abbc2570e860e2430f81b711a553b656589a913da28a4431873d2ac6406c272869729d949a64499268a16f16bc85b52a58e921f4c952957710ca55ec6128c5b14b155ee500898114d655e68a38e131a3631bc6388a0f16ee0b5c2c88195203555de3e98cb2a54b083c532913b8e92344a758c649254a183a6cfc89f182b07bc60a4c3d8d2e13a25abc20f1bd61d24758884716ae28a44f689a915ee29fc533907104520eac3cd811d0e3a44ec2c98acb09ba102c5548895187a3ae46cf8a94987b0eac3d6895312b2231406f8f3f187a0d8a205c22907561c7426e90710b263bacab987dd2aea116420555758756349c4a987ad00c6480c1a3909e881745343d6895312b2349c46280310816121aab9c22907561c7426e8eeb1f2e1cf439f886510ce16cc0dc900d1d4e3bd4012513b8c2e2174068913aaae306f40cb81f0aadf178431e86ea96af3ac46128b56aadb31c42d9884119de31e45bb81b90606406c58a80df136e3bd4aa5c34110512d5e107874910822ddc3e9886518e239446f5866725b2552c5ab845514b12d5e67783030b663bb422f907104522d5aab0c2fd0f113ac61078eb115f629ac9a28cb29d63083c3a495611d6155ae49084e6aad3219439e8867201a12ec48e84e6aacf33bc2a68d1b18de16440ca8f18aacb227c2f0863d0d661baaab1c8650e7a219c9d9c5b30372234a758ca6714fe0eac57b8deb20e21ea44d489ed145253049d9841516a6119c3ee8eb0aac337ac3e988650d3e5574aafcb5314c92d5e806871d0f3e23dc47e84bb05fa159c5ab555da2a22d6aaadc6850bc219248819229100606f40cb811d03e2154c0a08610aab31484023524d80f64932a9ac5df00f91f362b980948e470ebc1d88a3886db1f4c54a420f8e46083c1b687cd112e2bd2a7dc0f10c2d0db6391820f0f820db43b18ef2a3170d24655918b035e02f45a65467963a53ea7a2c6b90d092c9e2ae87808e47083c39087c106da519c3918731048608ec8f28f450aee10e2391c723041e1f041b68b268e47083c3e0836d0ec61c8aa33c20f2ab21f041b687630e421d24a3387c12a6a1cc2aacc7c116e9555e359863d0c6555563288b10aaa71c0439e54538806423c3cd948a99db14546768d669bdb45c430b408fa11e023c5b64d77872a29d2391c74928a5083e39187210ec6083c3d78ded153629b46bb8731048608ec8f285770afe01f44b9817101da033c0828b0706923cb612b839f070d35de5848a9b0ec61ebc3908a850686100c3988b0714da2a141d58d769bdb083c3d787630e461c846f68731048608ec8f285770afe01f47968a69152e26f40b880ed019e) (ReplayFast.packedGroup 6 0x446c5a18c9b0d0226f42be82bb210a0fd40bc8f14804b083c3b98b57004a4c2420594df0f361ec46e88afb25fa29f458d908f154e551c54954df841e102c01294df15d94c8e7058a929ddb0ac4991440b841e1dcc5ab80252612102c3d8806b023a2174abf86171126068403e842b2729102e107877316ae0094984840b2b0a200c4028dd12b46083c3b992fd1f0e1e6c3a486f72b4a551c77655a594de41c452b554782e6551a97ed55101f24bf2ad1c6491f8156860ce86129eef3ddc1b3559f90d21124acf5597aaa201f2ac2c749041e1dcc5ab80252612102ca6f95851f0e4c2477688690892565aacfd3092b0d565e5489587a44e566aac2c7491dda21a422495992b03382c5484eed94c61bdcac08e5110ca1f743ef8b851dda55f4552886908b22c545798d191e6e22fc2088a7b109e08a40c98366ab0321a4224959d154a3a1c54854df823a083cac587728817083c3b98b57004a102c984c7b30aee177427c85a288172d5c012869f08161ed434291710dee32dc30b440b841e1dcc5ab80250d3e019c2058a6286f70dec414440b823a1bdc107877316ae009434f80670e924c242059581272a219c3e895848817489c20587d129da219a984c20f0ee62d5c012869f00ce2a9408e820f0ee62d5c012869f00ce1d24a6f8455075e1bdcabe8b8510ce1f44aad95851f0e4c242888a6eab0b1a7c975555b814a029c24552eb8d0a326ca7d861728164baaa76c4492b35537e22a820f0ee62d5c012869f00ce219c3e8840b8d3e326c5a1923d1dae26fa033c6490d0a440c914944f1936200c3fd889f032e06f408e955b03e2503c30880eb008d0096033820f16ae1dcc01287b1023a3d3c2058869184a112473a93d4881711ec2058a62a55b005c78b440b88f61ec408e87491e9e102cacb8e87151621a42248e748817561c37b8b852afa28842054f4f8f6240f2205c86908921bdc3d888470eea3a1c2058f4f207b15dc2ee85a29e9f55fc5378e75ab363614956402580ce083c5ab8773004a2b2457d8aed14ca1784ab98f4f154e1784ab9886510d21f44aba86b315ae179473a94ec9e9f27a45128775075e3a1c4328a930fba1f7c68888690892116458a8d27125623b4acd83f9223621344278a7d0d2e1eac112888506ce03740ed402580ce083c5ab8773004a29ac5318a5d0dee3d3c52c85e12ae621943e8957510d21acca768a5e9e9f297450089c5130221943ee87df2132248c43440259e9e28847a78025158d37365f68e7310d1009681e8f4f0dee019c1078b570ee621943e887dd10d253b455294df1b9a21a4224852f0e92009456e86c50d9245fcac293091b4f489c6d354df80ce21943e88b571b9a1d2410787730a5e019c7a7903d154a1bdc43287dd10d253b42248b57004a56145419309197a1e6ca6f923cab0b1124acc93ec804b21a422486f72afa2e1468c8f37004a29ecacc94bf95224b467398fa38d323e8a81ecf4f00ce083c5ab87730e92288456384831142219481e87d100f61ecc2bb85dd21274b4440e906d86161e527a7c39f16ae083c3b985e12ae61bdc033852f0e922e14abe95932b0a1acc35c86b51e9e41b44328bed10d252fc3e88acf153e346479b889f26c6060445f9092a6c737449b15599a47e566458f55898fce0cd423591a5096552fe37b957d10ca2fb443487d1089253b4550925d113e0cd48d284b315ba009491f8a769e9f028c0538a15143209dc2f28f4f10c941b674395930dee55f45c2903d159e2b0c5458d191e6e3c0c43288690fa2112422c8b15117e06046e8807d056641b481a503d89061bdcabe8b850eea21a4a5f8f37207956161078b570ee61784ab980672b0a5624acf8a9f197255d2acfc6f70bc255cc43288690fa255d4556959f29da2a82acfc86908922fb43a486f72afa1784ab9852f0c3600947088a712b3b446cacdc3f12b330fbc0b99564ab131d2474395930dee55f45c285e12ae656245678a8b1a323cdc4328bed10d21f442248459162a22fc0c08dd100fa3b5c81a82b302f62cb44e3558989061d2437b957d170a1784ab987752b323cdc81e9588ab331d242f09573297f120cac986f72afa2e143ba8bed10d2248c81ed4bf08162a0a491cd1904d9019e5ab8067124611ec81e8a62a13b219c3ef8b151a4e22fc4838327213940f61cf847b207a2b1aacbcc25153d55fe21c885ca07b1ec4abf80a5014e309481e8a0caaff11ec3d8957f2b0f3094552557f8e921bdcabe8b85108e1dd42058a7b2b0e2f24abf5587889e2fac548557f8e92564c37b957d0cce561aab9c7b3023a3ffa491c067041e2d5c3b9892314d6298c52e957f0bc2280437b869f0e92199c65b8fff073655caabfc5e1140227144c086f70d3e1d243338cb71ffe4facab9ca59113e55d4ab987d1058e55a443353eb941e346468890992ad2231445f8bc9121e2c5419381ad091542663d48a169247248c033839f15e628845638f370e92564c37b957d0cce55a4abf4e018822213a491c20f0ee6178403386f70d3e2d5c3a48cb712463ffc9f58e012b26565455694bf075e4262acac7491a3e55d2ac9c2550fbe1e12a5fc44927ce446c1f78d7d07e20acc123917106ed426637b957d170a1a7cac494bf15ba1aac5678add2b221ab484c8b30ab232b3c272939d2aef165438c4e018e9255dc70053eb8bc2)) (q (ReplayFast.packedGroup 6 0x99c3a4820b00462a447a1840aa377408c623440b8cce2b1c51091bb0686408cab4945280470a9408e869f0b5201f4a3481810d3e1d24333935d23aa1a7c3a489c712d225ac011840b09c6100c9da8bf112cd4d763338a8b14de26244e68a09129e408c68c8a0f24c2311cab481a51792349a105c177050e1a7c012820b26ba3d0e342868102e23d0a9aec7490ede0d4c1528267237547568ea926180664d7400c51bb956e26845638a2113ca26fc37b8d1909c607ec61f8b690f5208b483488fb0d5750bc46242a580424982105c353023a1a7c3b782670e9216a403e8c9b237651a434f8c9b023a16a403e876f0e92082c01182a50ff61ff437586f103d6198a152c03304661dbca0781e12452198c07991288047271c01b896b127a246401184e30dee346450786ab0e3a480416c95628417060464d877528ea513c34291d702b6066c0cb921126e6113c8ab83fd213233cc3d383e107be1f44180820b054a503c482893d123223129b9c9c322d64d763f3940ea423227c5cf51bb83021a7c5448a8b1312282427186f71a321c7490082d9118a23ec11681fb28d2253a0bbc2870d3e083c012817715f62bb45498a25134a0b1c3ba8a2f159246ec53e8cd9211e05a434b90f4a37728bc5498c9b27b62a9c96e8cf326ba2582158c57f09a6325c7114177841e1a7c1438177145e0474012876f0e921a148dd82b10196185a158c68519360ce403b807b02fa56b4a0581c7037a08c4158945b0ff610fc25a8281042d46ee340833900f64bac11e951b0fa21e3c30b8e3105e20dac02a91bb051d42965488cd914f528be03d86851936518499791e882ef0a1c34f8a2f193601dc85295ad0d0a05dc90893fb26e5429676b87d128ed28be143869f004a28bc16387750ede099c3a489b113ea2afc5678a990dee3254aa390a512ae2a0c2ca834304461eb44148eb512a5429654c8c9b27b62ab496e8cf326ba26ca517c287004a28bc03b869f2b561a14a278177214a4f62ad5c69f19360ce403b87490cce56ac44f95ad1dae00cc3fe87e70de2079c00c55ad8126281aad5c267087e102ca2dc23105620bc2517c69f145e4f6e11e833900ee01ec1da889f247e568cad4945b06f24dcc07e4a2f847a1a7c64d83390e92199c96e8a2f05624f6a96ec685289e05dc00b90a5a4224fea517c2670082270c4e38037127a246402290a527d5255e4d889f5157e2b3c54186f709c6325430182230bd617a44558eb5145e255c45b860b0f5a037496e55a9878207bc25b55a7936227d45188abf159e2a6437b84e3192a3264301882720d207f40ff878510c616dc3ef83e50366234aad1c89f03ce2e7aacfc0cb06ed0a1e34f82872b2b1ed491e558595f6551e55f9155159d521e0cf86f0850f1a7c10794ed050e2d0c34286812a8e25827a7c577223d0a1e10780251e9e0a1ca43554782f215f49f254878d3e48f415994870d3e53b45a189be850f17e434f94ed0ede1d243338685289e2d0c91e817302f20b1c03393e5006e24644b4896b127a26cc143952913850a1e0338339056604742d4889f083e537414384b703de03ec8f455298dee2c6c1d38c370f4e3c6403788630372115c39e8b970b66234aa01c44907ed3d3e3a480250d3e3d3ca01923ca9db15fc01990852a09472e8e5807ca807326c5a182b3137e4f6e76b94030fa246ea7a7c11d0d3e00943b787491e9e48f437b85a90d3e099c33382b306722cb49ed8b430816521e1188ed7042e1f4494753e5a10a00629edd2271ffe11a296ec04b0b1e14ea7ffc2f1229208641188c9512d53d3e033923c8b53177c7ff4067884a0ce4033440b92d200dc48c893d1366270c4e383a727d5019e159823d05e1009620580670f62200c01291090b51102e0129487004a102c10780670fe61e6c3b987b31e9e3eb67058a969e9f2c14578869f152e55d48ab8aaa88170094a43802500ce1e6c534820f15f21dcc3da8dd10f663d3c97e840a9e9f083c57c8a6925ba05cc3a4949f2a8e2a047d68b048b532a5c2d48c25155516a69f28afe80cf083c012806715fe1f4c57c80ad14d1019e0338c25004a019c1078773023a3d3cabf8a8114d22aac98c85a880cf009403394869e2b322c57f440b997a2a02033c025041e1dcc20593db00ce3c54a948a9729da3e1aa94cf15041e1dcc01293db00ce567a78ac20f004a102c5348f1515f149be720926f1379019e34f806715e14f6e01293db15e12ec60bd8b4317620fdc36482b9002d4f6e205820f0ee600949ed952929db21a4a76845f152d53b62f09573244e53b44345529841e00945348af915022c143a48fad95563eb479b8acd160a1bdc51689f1135a55ec5f6919aa7b74f6c57854dfa23e35f42bb9226a7b71a7c5348af90bc255cc78a889f2aea1f943f3952303ce124a78aca8104522c14a7f8f14a3371444849c45704d93c566648aaa88170094107811d0ee6102cac58af096af3d8c273440b804a083c57c8a690ee61bdc2058af10bc2227c5ab86b90d6a548c3f393da96af1784ab99594881729a45558b5708163a1c54b440b881632b4ace807b0aee177465c88a12125102e2f095732b3a102c35a952896af047481e8b05159a1a7c2058a9716ae1a6434b83fd089e1dd451689f1135a2f2443387df1e6e231445f8905162a06cc1f0919b07bd2d5e5d98a968817) (ReplayFast.packedGroup 6 0x2a1a817c339205d48e61438023004a47563b78a89156e417c7438869153a11248a8c33d076a227c91f84aea0bf177cab9502f876a10bc44f84ae850f0094033802310ca21a43e88449253a5672011c20f00462be4582828720be2bfa2d4c4e31c250a1e0118b050d3e00941439151150216a454b902f0d0a326c340857700fa05b40b889bd24c21e6c847502f841e1a7c81745a995022c1451689f1135a1a7c91e87b5067253b42d4841f15564c6499d8510a2a30a1c34f80250ede083c8a88681269a15dcacb51518046009434f82871dbe083c817c7b5145e2bc276fc06724790a1e0118b05041e2be4012876f157a1d24566902f050e2a048118a970806138c37b884f0d2e1c745168169135a311c468834308061dd434f82231dbe5122143c0230d3e2bc48a88023205e2bc434f91d5054a047414351d5804640bc57880250d3e2a5c64d93db15564b744de8ed722ab1f44679502f80461a7c578902f22a3200c84ec80502ee3742817d02f247941ce305860301be3142817d4ed16862bc44de8ed724c21fec3fe81790de2070481a40678f6a019a2d4c2b32292516c4de42878b5201f48ea94691379008e10780250ede1d2433380231bd60a1c5128cc115722bdc57d884118e22ddc18185b3201a143c47b88fd18aa117c17e87a5059a2132143c023041e37ac012876f0e92199c1438a3116022afc9a2835d908231c45bb83030b66403428788f711fa315422f82fd0f420b2c38d4287850e008c107835d00493a8e21293d686bb37ac34f876f0e9232dc1ae8807205e3a8c3e7502f8f36213484e905f205e2e7653f840315290d7665b876f0e92199c5ce915106ba41cc3ce90f918de1f4cabc8b770f060f5c50450738bf21dbc3a48a2913da26a455d8a9514fe282c839833d2a522aa21aed55100fa417c30b80f7152a282c1ae8321067a2aa49f092391a761212457c40510990d76a7d869f0ede1d241ae8233115e25ba8a8c7490ede32dc5ce8667058e0ce484e90730f3a451c637821907f20bc414d878310c62dda839c74915762a5453f915519b20d0c2018d19135227b451485f90e924544a948f19101e2aa46df8189071a0eb41ef8a4d089241ca84ec2c7047a417c1aed1551576099ca4080550c2e183c068863515b214545ec824f051e0e341da835c973b1a7c333905f15762e743428b430d02454c0b9817912de01f42cb856f00320ccc12f909d14fe408c8aa9151935227b451485f90d3e54a4554889f261e1bac3e88635172e2b6284ec2670466185c06880f700aa0a3c1c683b5155242641ae4b9da0be0ce45ce902ea0bf1a7c3e9955ca05f2aec8aa8a7f135227b4514833900ee0b1c2fc869f0cce54a45a18aa9083e227cad480fb149a184431a8ad923263d0e43189ba973b01ec163869f04ce109411e9379223a0bc45ce80d101ee0e3414d835d0f3a45443c3435d945227b44d494c71552293468c8bc9213a06dc82f42878046083c012876f0e92199c1438a2513d2330455c8af7108231c46659372850f083c0118deb004a1dbc3a486671e860a1c1ae89b113ea28c45808abf159e2a64aa3884118e22ddc64a84e318f21e849b7435d9bd6099ca29835d06a6514c6f58267205e451c6378d1b05ae4faa817d4531bd62aec64a8c3f04320b6481742878046083c6f580250ede099c3a48287136227d45188b01157e2b3caa3884118e22ddc64a84e318f21e849d94287a8a60a1c1aec35d28c22aec53f8c3f20464ae2143c28728a5455657789a1144255e2143c35307a6199c143869922aa51863ce90f9187e2844abc5155aaf61a7c5a18a2913522aec64a8c3f05b2230447c822d03f6454c4b742879a36213c55d83f9192a08641434f439bd60b1c7a19155136227d45188b01157e2b3c54c8c9509c631e44208c7116ee4dbe18181fd0b66406c9b78f38a2ab0b1c6f582670cce51848aa835d25721c6c87c908f109a0d6c54a8a8b139a2824ab65461858e199c11e902f86a637ac133902f27d6514e5658a15132a55e29f5d3eb21f230fc508957915754fae34c957b0f3a212451489a915762a5462388c12ad2283c5b488d111f23f74116834f07b940be68d8ca1271e2aec56583b509c640ba9d9c30303fa406c806936f9dea50ba7a1c6671e8627d45188b0126de186c4208c7126e72ddc18193b29e870b1c6f582670cce3d0c1ae91552572213438d90f90e3206541aa8591105217ec9aeca151e314ae63ce87a7109228a44d48abb1596138c34c8bf1117e22e449a804b208d455653f8a75140a55a45bb435d9a36213c55d8acb14fe2da4271835d0c153d0e03b869f084a08f45a192b8850f0d4c68d884b109e28a44f689a915762b2c3d384e30c1603440c8837924120e349f540238d3e083c0118803100a3744143817715d90a1e0118dd1100a200c3cd869f041e00943b782870d0a1a040cc840b9f26185a143c69f02ee2adc8aa8ac682ef1bc40cb86848047008c1438177054a1a7c10786850d0215dc03e816d02e249844b0402382ee047414387750d3e00943b782670e92082c01189b113ea2afc5678a990dee3254aa382d908160d4c6f6c3430446255c4148eb50b2a254c3d6440baa8e2bcc5678abf0dee325416c8a3113621dd433385a92b4e01f42ca81811d5d082e34286810aee37b2011c28702ee0a9434f80250ede))) (q (q (ReplayFast.packedGroup 6 0x2a341a18a769bdb2a441a18a7a84db09b455b919315a904a634f87b102521a14340860f0c2e15dc31d957f1e9904a634f86f72afa186c333812904da219c39e878503720c0c2d98dec84db1a7c34085770afa178c3d8957f0d0a056c64d86f704da1f44431940b152229ec8128cab06664cd45524ded9442234a136c7b129da48f421583390566516c7ff9149138d04a6449847c8047008c0948f150e92083c012876f004604a41368ded25c53b7e2f888289bdb0a1c5f68ded0a2a35345c292bf29aa2f62761c18f05f137b66458ad8850f322c55d426d8252008c012876f041e1d24136820f050e3a7a6e6c7a90e36248e16b884c84db52d4491826c97631e7461f49239bd6199c432886917da1f443e987df089228a44f689a915762b2c3558aef187e29fca3a879b0f52248c554833d22a2165c987426da68a2192094c12904da2bc24b4ce4124de26f46e8857f209509b609480231f5a00943b78129041e09b482f802323aa219443487d10892183c76193188253083c09480230e9200943b7826d15da2ae451289a5050e2b5c28a8d4d17da30e47bd882307032d3c3a14129825209b43ba8023004a1dbc1c08969144221a43a486f7196e546c9f68bed0dee55f45c28bb092d30e04094802304da00947088869089221943e887750e921bdc65b896927da2fb437b957d170a28845d8ca91235229ea4b4d2790c2e03e4a008dd10aee4bac91f8e2b171d0e06094802310d23734136820f004a1dbc14393ed20be21a443287d10eea1d2437b8b852afa4afc5f68cb7056225a48d48a8d0a2a35341c08bd892d3382c53742b18c1e185c07c8dd100fa4bac19c9348850f51d47c99018825304a4143826d004600943a489690dee32dc158886510d21f442248e41136605ec5a18bb1206a0fc4704950f1dbe07348df844692d304a41438dcd04da008c10780250ede099c3a4886510d21f4422491d51bda3b7c43287d110d211245108e41060e17e433386f7170a55f45f68d1912d2408c8e44edf8ede0cf476f860f0cca0f0491384ad028a185a8e4d3b3154925a6224896914ee05ec89c8d4d206a15dc08291bf00f937b64348449176221943e88a211c820c1c3a486f7170a55f45f68d1912d2408c3078ded067a561c76fc7b30aee1a242d1879507d6203ca1b4ded8bf2099c333863b14922a941d68dec92d325a4158c57f20960ac2143c26d004a1dbc1078edf23aa24eca8d41299b9a09b4011820f004a417c143876f23aa417c3a491c9150628c44fa89b110ca21a45f687d10fbe112430786350c9a3b0c56e8a51155a14546a683ad08b2188419480c1119a3dec09489b7115547263b791d50c1e18d4326886510d21f443a48d19170a4afc955902323914afe05480a31432145429c51c98892417c2fc86672b360fe4426884f0f363c640c091c900f94aae53b94bd1475475608e8f9320963742143c067050d373601180250ede2afc6e691d514e62a2450889d513221dd45f691a89b9b00943b7826d0046373455b876f14e62afc37b905f1a3232dc8118a73157e28444ea89910bf2099c3338bed10ca21a43e887df0892183c3268a41075a37b454e8ec3867a227c91384b30dce07b49b14ded881a4dca6e6c76f00ce0a1c3d9857720be0474a8d92ab0c1d0a1eace91cb00fa0fb4aa8949f023909b63ba8023041e00943b787490cce0a1c4d689f1145a2be455e8b05159a2fb41368a810d57138c37b8b692af6408c0b48223188e23044948eb50ad620a41a388ab0a1e132a136cacd04da2a5c4348e8708922aac91c8af084db2c143a4876f157a1bdc5f684e316d255ec38c82d90f3628b44f889ad10ca21a43e887df089209b4937950915550a1e011820f004a1dbc1338749050e1aac99187750dee37344d889f5157e2b3caa38a991506325416c8dec9b9b1dd46e68bed1d86276450a8995151629d48d4c3430806346466c8a0b10d23ce473988f7032606241b2822328913b0e37b8bed09c632540158d19187e3fc4abe88690f524dbc9688a6e9b9b26444ea8a1115122ac45398d19141605a46e6495798ee208c88646ab8ede1aac55c8ac910ca21a43e884491c8232a456b8bb112c215fc4f3879905724afc91e46ab8eea1dbc13387490dee3b0c4d889f514622afc56795471506138c64a822b0446255c2ca87ad12a6256475a86aa9d871bdc3b787491d862e14abe8a21156e2b1c68c86f709c6325461f82d926de29ea761c6f70ede099c3a4866720be34645078bed10ca21a47618b852afa1f448d48a1508d229d454f9023276710341d39373986e116478c92738116063c93951a988922e1468c86f709c6325461f8ff105b21e6c491936f14e20cf4913889f261e0fbc25985d9057246a29b7c1690446311c75a882925bb0d643034ec3956229cc2248a1113aa264481189232b0e2a72143c023004a0a1c761886908924f9c91c8af29d870a1c011820f004a3b0c434844927aa2bb491cd05f22a13b0e14380230e921bdc91c8bed1d862e14abe8a21158e21a468c86f7187e1ea4a5f4ec3a4720a1c01180250ede1d2482f936f00fa06045f6886510d21f7c224915125ba3b0c54552dd8dee138c64a802b1a3230fc7f8957d0f5239cc96e536f858e2fb443288690fbe112481792dd1d0e2a7c4e88a0d131a346496852dd951626244e68a091246) (ReplayFast.packedGroup 6 0x1ae444f85e124ce0cd45958a6d15fa23dc65e8a8496570cd43cd8e190fce4c3a47bc6b50d72499c2358afd0dee1d2420e8eb11b090d3e10787730046082c57e86f7196e2bd45578b092b161ad435c92670d662b7c536869f15fa1bdc3a48ad11de2327c310851911ee417c595911b069d2cae57e957b14da2c1c1d789f9136a28d45428cbb186e180466148f795fa1bdcabd89f9136a28d470c8d11105202fc697434fa0be0ae41fa91cb0cfe05cc47b420b84163094011834f15e924ee3288bd4869f0d3c0118b2b15362c24105820f15fa2c1c44f91030ee62b0449d8a85140e391c5294a078686100c37b89f9136a28d43a483ad105232dc63b92032012313c5b68361188e088c0688b2f0c2217bc31a8ade9277227c881893b247e10c42ef86f103ce281c9a694fa9277568c90881ed15fa1bdc65b94fb140d0d3e0118af500462b445958a9b1612082c1078afd160e1d24333834f0ede2b0427191d523ce4ed456f893b202d479e54d8a850686100c568917314a54756011820f15fa199c1058b0916562a6c1a78b070dee2b4457e876f1582138c3a48c3f25b61e6c82f93db247e01f40f69210869f227c5688afd0dee27e44da8a350e921dcc53684930bc207bc3758a530c7a2b7c77888292af63cdc1a790b32772324426e80db18ce311a859c6f710520d3c1a8957b0d32311c494928f165e384c8594c679d6a319c5974eb18a163342595c0231612082c1078afd0dee1d245958a8523aa386458192cd1d621dbc8f352398fae46628f3cac115fa33bc37b89b5146a199c426841518ee3c6468d51d59686475464d922712e63d3e3d98f4e9d632c2457e8b071c3248e49664b2b80462c24105820f083a2cac8ea8e1923ce3ac457a51e795fa1bdc3a48773076a46fe8f383709657082c20e835307a6008c5848483041e2bf437b89b5146a1d2456891d51c322c0cabd871b1a3631bc16b86992171082e011820f15fa1bdc10591bf25062a6c1fc8b0725562a14a2b83431d920d8453680d1196e480c30b8a850e921dbc5608ad1165611ec57a4b2b95360d0c4fc89b5146a2c0c41485fd16554aae011820b24d22bd2947c4dd0bf620a41a8834f165d4a0e105802324322bd28dfc20b145f2164401885c918f2fac40191088acf0abc11b92408417008c1078afd160e2c2410583f918de2c0c2b391cd237e10fc426879b19361a0408e92eb0c2e53ec3e8878f06de25cc94782168acf2c241fc8c6f1606159c177923c8acf2c241fc8c6f118e2c0a105c02316122abc10785671536455c3cd8e19237e2bd408e8a2f041546fe107802315fa2c245578a9b22ae1ea43d383fd0dee2c1c4fc89b5146a199c5688d11188e230447288f9237e1dcc560826709c63254941936f04594a0e004834f03fe0f741f1844d02c946fe557876f13be29b22b3c02323aa083c01191bf161238644268195155e103c58d8a850ace4a0c57a529d83fe4662941c5f9041e008c57e86f7136a28d43a486671d623c6463b8ac08acf46fc58483d315fa1bdc4da8a350e92199c5688697188e2344494928316062bf437b8a6d2516159a941cad11612386457e8b0724731dbc61f8ac08acf2c2434b8b031c322bf437b92db09ba17ec69e871b04020a8c3c187870faa159a8eacb43193625cc15d8d7d07ea071c0b991c99ba249828dfcb091c32212a8d4c2b307e9457e42a904b900a521c5e75019862a0fc2806c4f92b151fce2b787f30b453ffe19a87e723491fce3f985cc9f5b1f9c3c94fa1867a417c91c92112b462f4c0f6812900f93ade42c8e7580d621545e78d2303364a0a723c64d2619361625986df03de014c65b855298ab178424986eb037a195c0f8493b8b9e3e2a47bcdd10fce391a215d22708d612ca1aeceb710510a1e00e80fc82530ed411e828e804b4424401811d1275008e0118129004a0a1a17ec8d105f90a1e57f8b77184a4c62012c20f0252008c012835d0d3e52d434f8287184a4fc2143c69f1bd6211c3b78749085630948849219100604745f5885d0c2e0fe491280d10b0a0a1c5108c8b170a55f45548a7f074e328c4db8997068e21a44328bed08b2115c8af8b151f42480242dc5df103910ae34f8c8b25de1acc577435d825200943b7820f06ba52ac3a483d315ee2ae46608a251bd6199c4208c7119162ddc18185b30a1e403447b88fd0d0231542ae82fd059e1e021aec12906ba008c21587d3184a519a215c12906ba008c54a868508fa056c401885d07f2353a1aec023004a04a45a1835d0d0a1a0423e817910061fec408885d085648941f583e922a615bc645896f29b600621aec0230e92083c012876f02522d0c6f5866710b61a14340847d243205cc7c988030c1e185c5f580fb0c762adca988863257e464c1ae8ad890b71dbc3a4866710b6486457787d306ba28542718ff090b7486455b41298252008c42d847b2b01216e43288690fa2112473a8d85253904a609480230d3e1ec464d86850d0215dc2be806b0ff6502c9309523137a05c49fd807c8253083c01180250252216a61ec15b1955216e34f8c3d15261ec434085772afe29f442d88632839216e1a1868502b6216c6558895154d09b61fd83a7090904a634f81290f620474342868110ba326c42a86170aee1fec8b8940b08564cba094c7490ede1ec408e812908f61d243b7826c9e2b)) (q (ReplayFast.packedGroup 6 0x1084acd41778162198448a8773023a008c81e807d1eb21adc44385e102ed3d66728882f2866463457686f7191a37d452e49158162198401194a902e624524e1c341195d245666b8033210a1a142bf86cd27091986011866100ee1f8c8f682e119091986011828d0cc21fb63f18ed700f6335c019879327fa4e442bf937326c64f3a330c023051a10fc3f18ed7049201ec92082ad0fc621c4019939119361a14a0593ce85631f8c44385e128190a369d880228163008c058828d1ba220bc07c955125fa184c7c987730d121a040cd86b7276a1992146c0b1023a0a34aa8876f023a008c158807b29510ac63f1807d00ce0ac4a8d86c725d50a3608e80b100461f8c3b993092b1655543f68077051a22249eb923f0cc20cec7f181f30bae153c25b84b30c2a0e34224847101e23c5c79891e28fdb4bf403e428d804602c43f18f590519189e4e189b2851b1e4c16f921c8163008c3138803100e37443da87b3051a10c405883b5173e06741b940b18fc64f5c3f680b1048e24543cc857d00323f2e23895428fdb4c4c0cc90cf10f61a12330c46f2b390a3601193b9051a1f8c313882f0f661ed46e88805100e1e6c330876f1f96561442683f92756008429487ed04660ddc88b940103320a043c69452a7574eac07693db28014ed607993429f97567443d923c8cc31d2401193b9051a189c41787b30f6a3744402879b0ee63f2c9da80210a0e4e4442683f928ce014c3309442a8cf03cc1bb821927d5514e34286cd10f60c7c00c53eb96ce2bb29dac82f048e4fac029866128a615fca00868903364ed2a29c5072887154c591852ca7d703cc9f5857f0d124fee0cd8376a7d703cc4df8171019e1a1408281190d3e2b549c88623193e4bcc8ab8a9e9f971ecc3da8dd1084e472c48a911728fa0dda313c28d00461f8c313888927ae49847e5876f067a20749fd80791646178a9ebc47326c71b3443e4fcb8046189c08e8773207a4d8c7e58077054a1f8c1238793057a510c04a53638c4e04743b9903d247e008c444828d0fc64d8c40985d727ae01f491f87e30f264ff416f93eb01fa4c4a9ebc3b7096e12bc0f1847126d93f2e23795990aee335a313c28d00461f8c9eb945300f201dc152879328ce1dbca3489bf01da50fc4df8685019e1a7c363810515aa327c7e58626a8cf008c3f193d728a601dc1528079051a519ca3489bf01da5092a33d45300ee008c3f1879327ae0a9403c828d28ce51a693086cd28161a12a33c0f300ee0af4a1f80950d0a1a7c36380cf020a2b5464f9461953e5114545545b904e37d2a29c28d0046514c9fdd4a90fc63b5c11e80330f261e449fe82e127f5514e01187e3023a1dcc81e807d1dae0a3401987930f224ff417082df27f715fc4df93ebab3e005c36686849387253c5d989c2a6e721ec9b950b38bca3ee45768a91144242ca9ebc28d00461f8c9eb807900ee05ccace91cb166e11dc3c882bb2a1e4f6e2bf89bea7af008c3f194a905664a629dcc87f220d010e08c8042a76b0f441bc4fa1950e3cc452c428d80461f8c35b888720be21f484e8033262a1e4c9da846f247e55d4868877306e20a347d053b5910e1f8c35b93b390fa478498a87930afe4dce342940b07da11e29b7c0f51a0d4cd60d481daa647500430b530d8dee4c3259acb3510b14c365b38b390e314c169998adaa5a33d3494252cd953e316c565431398b6293210ac313042a0992955caa5251f316c57752838ca2183a938cb4f1655479e3df885ca3ab113c1fd8343291546fea428aeea13715bc2b9852c9e571e6c8df4eb18cae0eec07981eb1ab139d611e807c9c8f279c91e4dab909a3444414840f118208046c2c8f904590d661ac871c9a5f4f5c03e4bf384be49c234ec069128a1a72595c3950e810d3e15d8216841f0e9c22a8510841706740cf8372804b176c3754023869e3094011820f0ede2b041a7820b0d3e2c1c5958a2f07f239d4401811d17e62a14a2b8ca3104e0d0c61c8a9b004a2b7a5f9c34f165628bc73a8803023a185c4498811041e1dbc10580231a5e0dbca7d957f2a3603dc1b594010d8a1b2402a828f0ae6499c12f80449657008c107876f15822fcc105420f8046083c1a78b2b15e934be463834e965729b457e8b2b184a2aba65dcd2310a92cae9348a85112639348848a9a869f008c1a78af4940f20747958794869f008c1a7876f15822c24105869f041e2bf458386b315be32a45688d2f153632ec3b78ac10d662b7c28a869f1872189c413810516562a149a78403140e0d8452980d10c9a426a697c34f0046082c35a86b924ce0ccc3b786b30d3e083c57e86f70e9232ec2358ac115be14544da8a351f4a4c147bd86270fa2093c18f82b91606330e3ea8b4e99770d3c011820b0ede2b043598adf160e2c2434f820f15fa1bdc5578d4d196e30e44138ef116562a14a2b840d19452cae56f9481021e294a1a7c0231612082c1078b070ee629b41a78a9b19762bd457e86f70e921acc35a86b90bc2499c5958cc3196e562a661cadf13f226d451a866715a23bc437b88291e6e55ec90083512166137442884071a5d32ee011834f15362c24107877304162bf437b8749155e0ff4427884d0f5232dc57a86b32b162b7c54d89f9136a28d43338ad11de242ca1a7c023069e2bd247bcdcb1b550d3e1a78023041e1dcc584820b0d6a) (q (ReplayFast.packedGroup 6 0x2ec468d937395062b7453583411be94d8e5808a7f25fb2aa420694c0a3c3008c43f8803023a221c0588deb0e9247841a992fd105e2bbc99c9353a5de2adc56a8af31c2631bc8a38c77005a138c0ca82d7142a230428a88f923861d0a99ccab915922b5c28a85e52a3a4c363a1837f10514bf6011882f2a354786011887f0e92203c585888707a602c46f586810aba20bc97e8aed14f63fde8f09199136227d45188aad157e2b748c985150682027c6e387d50e8620a458a825b1fed46666778e1318de1e745ad9147170a164420a840d0f0e1f5c1118a0d23314bf64438aeea5df346c5678abf09c64e72919c25b0705478668d89b114622ab455f8a8315ba464c28a8341013e1f543a188291d8b17bc2f88b4c97634ef457d480f8046203c5d88ec520931adc23e4ec58046203c5d88eb7016237ac3a490490ede47843639233190639448c69433191a2b24a6c8ec4a31729d452e8e4d153d4126011880f17623adc3a480b11bd620bc8f0869f14424bbc97c923325d64ce456a8f7b1a9a2c2c8c6931f1052323430e8a75153e509c82487430faa462a975cab115664ccc5395233990648cc51752418fa21fac00c8017003649744b5919312c14786407847d176147765cb8ad6a0932b0c8c98ab0a07b026c04e87e908f221f266bd5150b052ec64078023207a2ec462ac6b709261a140cb8c549763008c407903d105e477435b80b11bd61d245d88afb155a2a645678abf15ba17945bc91930fa2335a5d8c023207a1adc3428023016237ac407903d0d6e4774417874923c22ec443e87fd0fd61fa495d86f10cc6065c0f293d89763056c6f58bb10892071c9979241209228945648aa715ae0ff42f28b7906923484a1d5049a28e412463752419a760d241ef4bb195262a545448bb115154786342938f02b6463441492f3051a4e4c1ef935325cd4776011903d0d6e203c34291030d023e4c30b932f038e06f4a2f887ca07b40f45794cd7946227d44d8887d0892335a84ec5f1114d40f60588f58a04b2a9c8ab8a92a043299455389df152533aea678aec901f02c4011887f110e37ac4078f5915322b3c6758c8f15a93d665488aed15de1e74787d1571549203e407802310fe200c08e888701621d2430b860f01ee20bc332876f07a24e447878aef0c86524a787ca930c862a52675c82f0045335e1cd83491fbe33aa519c58b00920c9a407c02310fe221c0588af315222bb4a67828c8cc32ab454c8a8302ef0fec1d38a328163008c3f180b102ee200c40388050f6237443d9866119ae203c237958699af1adc5dcc1ed0de1203e01193d7030220bc3cd8749101e1a7c365881108e2281c5108bb907f221344fa8afb159e2a0c56e8c9f02224c325dcc4af096652240cb82810d121e3418f4811902245fa503c023105e433c30b86130a9219943b981e910eb0f0425a4811a3c6423c793480fa7ae21f42388b2323c646e4847917e8cc305dc6e8866102e6008c3f187b50f621e6c058923d16461a243668dad0afe203c3f6c7ed22fd203e23a8e4101291fb6810916a8cc305dc40180230cc21adc84e46618cc205dc3d8879b01622a4414693910ede5612330c1771ba20604011882f0f621e6c058874904921a7c35b86610ede1fb414693908fdb2a4c37b95a48cc3288415289b113ea2bec5568a99157e2a0c9e98add0dee1c6c90083a70686480c2f785f10446138459442a5a8d60a369c9884c84931a140b6938104f905de124828d00461f8c124888927ae49840bb8c25023a02c46e782c5164609f435b82a50ede153c330917e8a9f4b542a7860e8cc3005c8f18f271e2e2584158c4031d910a9601188890fc61dcc66a833d103909f63308684849305dc01187e304923adc1588023016205dc124827d058a1b3493086b70d96373c3f1811d054a1dbca039261087e0b1404a87ed1eb252a2152c7730bc62074199902484fb008c66b824982ee047405880230fc621fc443880f054a10fc1248773140e1b2c366887524c20b14ac79025012a09f403e80ef0c2d09f64088f0f055a09f2503c2a5101e05dc08e80230fc6326c342958f140d189e00b801b0c4d0926011887f01620a9421f888702ee04743b78bb90d961b349308249058a501c98480951e1e01f47acc17101de18440d1865103ed3c3e1569240977305dc98482a5023a008c3f18c9b0d0a281ea058661a65e185a152c2a5004505de05880230fc605dc3b78661140e222419e881d1b9e33540358bb899ab335436585e299ab1f8c43e91e100663c3a5dcc7e311124f5c35b8bb910fa4634224847123721e4c8f1917f08060a6c1ee4a0780461f8c66a81770ede3d6466b86cb0d9a498416289bf002e0ccc40e8a070bc60ab403c94a899af1f8c43e91e10f264c542bb8cd69eb3008c3f18cd50d6e417c9d94cd78afe4dca66ac023110e21c466a42c58afe0b1266ac7e300661e442bb857f0d0a502ca239261137d245643980228cc3008c3f182b1854a4dfc720887d0d961b3435b90850036005c4df42a58fc6221c9d888731c821e4c15c923d0d961b346d6801b137d05de05880230ee605dc14682b1111252a415287e327ae4984417879323ba0af4a1f887d066a025434f86b7219e033c082918d1c9e3352158c7e311124f5c7f182b10bae335c9fe857f20490a3601187e308de0a343c894a90aee) (ReplayFast.packedGroup 6 0x37ac3338aef14424304579479f91121d243cf896714d515361958c250702008c41780b11bd6199c5778ad50a9a4cac54c454d8e922b543ce91471a3631bc87c8a9105ae100c859854d0f4229722a6c7490ede4d4a1c0c0230656222441780b11bd61d242a6838115ae2bb435b91030d022ae47c9881108de11cc13e48c790fa1f44aaf4811944a269444489408f430e7c12b83491be1153e224887c87031534011832b111220bc3a483810d6e1a1488186811f26153c237817910fa1fa4920454f8046222475b882f0e92203c55f8add0f42332a1c0c32b00460e0423788c70ee615344448eb7016237ac3a48cb7102229ac4b386cb0d9a45fc2a78b570f3610748388a8292cf347c43e4811804611bc1e9888909061d243ce91471c26346c63790f90b2206541fc82d70f3e1b2c3668b5726ee006c00c8f17127a08a485c479faaba1f4443e43818162008c19588891d6e231c3b9852f0a9a17e44178deb0e9232dc4088a9915ba29ac9b9879f2aaa0e04528479f94d628c44d892b715064bdc1d59071068648143cf8829123e17bc273481180460cac4448eb7016237ac65b88c70ee61534417879d18de203c1fc86cb0d9a2d5c8f1925d002e204400d80191e2e55544b38e3321792d5e011888908e20cd450384af096638ac0a18616918f1534011832b11123adc41780b11bd61d24333876f196e37bca8d88c708de43044d88abf15ba250666585150fa21f543a1887d0d3e535a463c0b100460cac4448eb70e9220bc3b78def0a9a37ac46389b115322afc5418add199614541a187d10faa1d0c41485ef12821a7c5a78d4c928326c443e844924e1231e011832b11123adc0588deb196e0cf42a6879d18de0fe440786cb0d9a20442388a072129203eaae87a18fa24f5c13e454d80460cac444882f01621d2457b8ad916ae1adc881868115763e4c8c987d127ae21f4237827c87030ecc1a48df4865702c46f580230e924784417832b0702153462a93388a9b008c1c091e10a9a31543b9454d9282008c407854d118e0cac1a9882f07a602c46f587490cce099c3b792ef1bde3e9c4d88acf0f422afa7d3cc6f0f3a451c70990f91b5537be95f8a109b57164416b819521723c642fd8daa9283008c407838123c21534463832b105e02c46f588610e922bdc51489a915962b6458085e52af62de44a08c55157525062f285152326138c61f8743060a1f84a1787a912810e06011880f0a9a231c0588deb0e922d5c1c08aed14422bcc36686cb0cce430423a93c1262e543c4df438196ae0e043b78023101e02c46f5921f15da4e14579438186561d24011882f016237ac99c87490162008c417832b15de15341a9880f1bd6487c9a9432b8a9a4784407802307021adc342910329021a040bc81730ee607c437888050ffa165c43e911b00fa0fb411e832a8703008c8f08eb70a9a20bc0588deb0e922d5c7d3869f07021dbc5108ff7134a299456b92cb04ae4a2c3a18def1a7a188c6f9c34b069a4a721c0c7491be628844d28ab915ae332c28a8d4d1ef61f541c04fa796ae008c8f08eb70a9a20bc0588deb0e923e9c3b78ff7134a28945328aa715ae0ebc945825716a61d0c3e88def10fa34f4224834b069a0e2494ec1131cdd3fde3a48cb72aaa0f443218af29f4f4d34a8d4df3996e546a5abc0b115dd1fb600c801b12c1153601191e10a9a31544078b5701621fb45774b57a43e008a47bc0172a0d1fb694e8af28a9b1534011882f101e02c46f587490cce1dcc13387ed243e4ce447b8abf153a2d6453948f7a5de23dc4d88a31159e1e86ac28add2b22138c2f287a1285e1a7247bcc771c2631bc8a38b8509c6065416b935c8fdb37ac57b8a7f145226a45658abb15b2325427185e50a2a08aca7b942f187e3efc95c869c8a9b008c6f986b7004637cc34f87490fda1dbc29791e1105e3adc2fc80b10cce15345ab8afa8a9b1d24058802323c23adc3f6876f105e17e42978df30d3e23dc3338aed0a9a346a6f9c7490fda1dbc01191e11d6e203c0588df28fdb008c8f0882f1d6e203c1e980b11bd61d243f686b70d0215747c98fa726c62bec5568a83074e3fda7d3cb0114fe2aa420683a726fd1fb601191e1105e3adc40780b11bd61d249ce869f14422bbc7d38aed14421b3436586670f3a1fb423a90c0a73b478475b80b115de2bcc9b1c80f016237ac9b18aa714fa103458d83a70f3604749bfc34119454d8e3a48d1b1c262e142c88b0b26c54786011887123c14dce3d089d6a183346c7098c6f0f3a451c016859107f2065416b83ef188e0a6c494878321821e1a94ed29d15d92d5e47b937f1ca24dcc2a6cdeb0a9a31bc5c28591032a31bc8a382d70a9a2884ab388c114ee247c5ab48f79ca237ac57b8b0114fe28a44d48aa914ce2b642a68f37163608a47b187a711ed3e9e4d88aad157e2a0c56e93d31f4e145404f8f7b0be21f5462251e18046221c40780b11bd647845778aed0046221c43f8af30ede4e163a48e131a3600b42c892cb26c7346c6378749228e0b5c0ca83f90f3a0f4caae86810aba1e1c14d81ff06020a8c1f7890508922314957d55b14194a763ce9199a55e29ea6f9d3631ca20f4c6f5882f2332299456b8a7d068237ca8ccd37f1ca24dcc340855d1bd61534637879d228e55748cc802d0b2206543c382d70fae281494e537f9ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x2456342864b26522454309535d88be2a2a99ec61b1bd6501499e8b9726a7296c6898abaa67b4c1c3e993398a2a40dc5334e799cf22b7a995cdeb172d4c468e38a84a60f2aec3e98ac0a5df330457e52b995961f4c56852b7905602c294ed445153d37562ef8dd4a4e3177c91f526f87222a02926c47108e6548a5decbbd10b94816441847ca3c30e6c55451df953e3234550515981364c42873c2eb217b066c03e50b3910211f2785cf0b1e41240e242848705ea069c48150958b2255da7fbc6f714f93e9e225916a9f43097c9834f17a3ae1a02723d40f288e0252715c8c710f937d68f1801b0032497400b89c712c237c61a48e549b9f17143404cd5a7262a4262ac34923bd110e59982e10885174e1da938a891f0ed41b940b1804602c43b0848f157a335462a869f0d8e174c99e4c55804602c462a8cd581621d842478abd004633543638adb0a2a1adc36686cb0ec629a443889672a762bfa66ac48f19aa2b3454b80b10ec21d8c534872100461d246e7882f15b617946f8825713be2aac6b6952327ae1f443f194ea9be32a5c3f4887d140e3a2457f4dcf891e008c4438af09b5b21fc75b4d6d8fd611c443e4cd5891e008c058872119aa2bfc37f8761157a1d8c534882f20762b6a66ac7610fc61ebc503873110fa20bca9988872a35123e05887630ec2008c3a4848f19aa1a7c36586cd0d8e1adc2e991590ec21ebc24993e500364dd22e9c0230d6e1b1c40887610ec61c8459b85d317ce183c30b80f50cc933560588cd5091d335e5a1809299ab008c62accd51906008c66a8c550ba533566b68be698ab1f8c47bc7af2a4d123e05880231022008c24786b701621d8436386cd0d961a7c3b187210e92335c47b915912cf1f8c3d78dcf19aa1e4ca0794651fc64b5415e48f78d8e2cdc4b386b70d8e1b343658c552a3623dc30b860f0cca052c0a280f5088b12d4258833b088923de224847111ed315635b86c72a36315259bc6b70d8e1f8c3d78b370f25335e0118871091d3156728934b054a46344248ca321cd2cdea8d8d80891f02c4011848f10231f04641448f81621d840118749091e204443e87fd10fa1fa43f187eb0fa220bc9c48b0d8d0a25a63788941837a065c9ec4915837a4cba408c023105e02c43b188871112204448a89411522112c552494195aa2a441a492cb1281245601180b10ec61c843b0882f110e200c398951b1c9e463410c8889122a185c068836314de112c5384915804602c439088030e6208644448763231a393c30b80d106c63e8453789df14a9204605887210046200c39887fb0f261e4416f82130afe52a4a1f8684891f02c43b1872100461d244178a07091e2a645808a6b166e2b72247c02301621c8448a8a0712d220bc3b0848f102211cc2388b0c966f1bfc3d04b0d9baa1a042ef85d919ad204659b8721140e20bc22487610ec621843a4866729a62d5c6f78685038e11e41798811071a2c34926819b0885204640886ff18aa332cabe95452a3a1f540db8cfa966f1c84503882f08921d8c8c68e4f16ae25064088e9318a9123e01180b1166e250423984710d0a1a049979515091e090c11d89bf02e2005c65bc56f00f9315654594f11c9120464088a67104a2cea5abd0e3073e297a4a0c4490ec625045484b378ec61c84224918d1c9e2a44047838304ae2952454d4f11151281e3f187af050125a60588721118d259e5808a6b157e4da456e4941a5960d2497d8382918f1a1430b81c7265d0a0698a87930493434439840b18046092490f80b1004609241408d2b09262bfc23a8b0515f21bdc51687490cce43023cfcb1b1501124e8428dd102e62cda1f6cd2b0fd611d46d68968850302c41248af900460a04444846f105e124c56d42818162008c1248b0515f21bdc51687490cce0a046948b430926200c3fd926f21822bfa140c0b10046092423a84772a461fa4011847508ee548c3cf802308ea11dca918b430d0a1a042bc817307d20fb42b7807d298a08dc95e94a305020dc2407d4ff10991e7e2be8e468acf10942b342498162092457c802310fe20bc75b86f715b62b342f28c65152d0e063d88c82849302c454b8af90dee008c4178adb04920d246468acc849302c40118381111220bc56d8af90492124c35b80b100460e0457c8b05111220bc56d8249092634ac3cf8aff01622be40118d2b0dee32dc63783f916ad1e7e0118889066a281c6e893fd2951124e37b8492849302c45828af90702008c23984712a46222469582490a9a2bfc9c0880e8a9b37440194497838e09f21c0c0b1152e2c1455583fd15f231bc1c044938e9221f43e88b970e7e2af412b876f14d10e060588aab160a2a5c0118aff0fc6112c1a4832b87fa455c1ee879b1e7902c60118749016237ac1958889105e0e042498ac915ae2bdc2f28aed1a7a1adc99c83490ede2a4c23788c689270e04011832b105e02c46f5854d0d6e3094249846f092e25043b7879e892f222443e87d10e922b644b38b9714ce1dbc55d449380460cac2a68381105e02c46f58811128217843b788890d6e20bc3a4879f09262a6456e87a114d5124e22486b70e92451c637821907f21bac2498657092e38cc8718371231a3234a6c49418d6e222480b87fd0bbe17649eb887d0d0211c466b481195962b646478a948a9b0cac612832b0046153423787490162) (ReplayFast.packedGroup 6 0x25f44e089fd195d51c622a8caea88739e46795393a15a4e4c4c34f578f5e1ca439593651ead4e4e355882b1be24e4c5468999143227745508a7728862b7aa33c3c710894e4e8c686851b3a4a4ca389467150e2a7c51f8a71272644caa38c8990cb221141e3805702a207aca35cbe728e21ca2a33d46728d351141cc8a3aa8cf519c54d8a6f1a1228f2a33c44b287a28ec529897d138227f428850ada15a2bcaa32c3431f9d514e1de91f4a88f1ebc394872b26ca090c11d91e4a887113c65754058f5e1ca43959365047e08d48f253cd848244a28c5d36521cf507c8688796a15b2a44415868502b62a9457a83fd1a9d3a0e52489a113ca28845528a7b288e2bd272bc1a3038207da4c3c82d130e5012657c38f0a21308e44e86591d05261e72b889918460e34873898723220ee41e183c5105a46346578a9314fa42b45254cafa31a32bc5378a57147a1d6c5444caf9caa29dc6578a5e930f20b472b8c23071a261c54992f3150e462c1df83c714de46349e68a56a3172a3451e8ce9151237c632a93b2930f308c4c38aa708960d246f883c713be29926f8c38d15ae2cfc5254987984637c455083fd23160efc1e38986a3172a8422589dd14322664522882b23162b7a6f8cdf121cd4ece44c85e10dd54cf6410881f0f6a1fc28c5d46528760ef453b50e7a1ce0ee41e183c5231a4f046b750e7905a2a2ca1f8ac915160efc1e3918a9847395c44c86ab108a195431f865918464d623adc3a90eb5308e61190e69a170cf414b8299042247ec12584b705da342a611c6ab1cae226442286590caa4cf46118ac8a67b1aac72b8899108a196432a805528c618fc4158c1d29ea4cf4a29944328ca39548c68d7f276551969ba8a5ea8c70cf414b82990422099418d8319103e1b9c25a545380aa290c561935d0692043c1c5824f172653c2a23c44f2875510e52091931489439e72b86ab1132211432c863f0caa50fc8738c239846292ca9f8ab8a1cf395c3558899108a18fc32c90e7287d50f6225943ca1cf226442286592886439c34254438dee226442286590c7e46344159443191e29daa21d443288b0e3c1c98a3ea8874e4c5c68c3514a628fc4e089fd08be1442a1fca9f1486509c561943d86920e6459f4e579056395aa1dc3a50a2150763a68e129caf2a4457a8af31cae2a941fe868502b6353a873c0fd06e60dd48e690e6a36b0bac03e4e578cbe20b45768ac71cae2a428c9c6f709c61d348c98f8b0e321f448da540f8f36205a32fc89b0d560ee441688450d0a1a0432f940d247e15dc2cd8597281d197e32f80fd06e648fc2bb859b0bba503e2b7881710420c443f840fd8196066407e540d86e6051499781c70961501e3a791469693209c5a48372a80b2bec37b933e995f100c65753f38a5a15528afc75514c91aae058882b0d553f8642c8c2f08711aae058876d0d5602c444693f322be3f829f9d3f327294ff65608ef116794fce05886ab27cb223491a53d9913a19647e853cf872230b29dcc31904c94ec65688adf1886294a9ced41d15f94e16325860ea703298c4ef8aa4a5d748fc10584b0a56f138c560529da9422bf23f6c0170fd9420e4158a9a9e3f20ac57e491590562bd2355c0b110561dac3b6875f0e924e04058876d0ebe1dac3558abf15f629ac37b882d20762b723ffc0f7077e194c78f46ab81621aac416891510561db43af90831526299456b8f870ffe4ee4525508381621dac355882d122a2adc37b80b10eda420ca1e8a8ca10702c4355891510561db47c387ff2762298c4f7c51510871bdc81b47ff8ca62f52355c0b1256e20b43af86ab15261d7c5648ad70bca1dac55c85150eda29946258a4b277a5242355c0b10ed61ffc95b882d0eda1aac42189ef131228245468a5715164bcc4e68a89150e29bc2718f370746180c7818697233527be37b876b25d61db48c5939311321d242718987231a4f3c7c586592105261e52f8aa113de29da421c0b10dee1dac416876d0e92261c5468a571512095c421498781621db43ff92b70ed620b4355874929a6261c52f89df1541261e37b88990a2a4a749c28b970fa24e744c38c4b1471261e4c389df147d4e761df8659273a110c0f586ee8d571bdc058876b105a417c3ba87490cce4f644c48a09151a2a2c4e68a891e064f6c3558a6ea7b70ee491f9388a7b302c43b5882d20be1db43a493b30eda46349de93b1279f1bdc3b68c8d27832974a788a75294a290a9dec8990ed61db402b83c503de19640ab86f32262072ca4153b39132015c1dc923f27564ecc5208a5b15664ee6087825723594ece9ce93b194be4dd452253ab83de19640ab9131039612c29cec5150dee4e2481b8a5ca7130dc410c8b68a70b179494e52b781624e1495b876b156e1db437b8a6320762b527e6cfcd14bd4e16058875f15d94ade41680b08fff4adc058875f1bd61dac3a487ff16124d1441693f28fff4adc058875f0eda1dac3a487ff27032b049bbc82d15be4ca628a8cd08fff4ca457780b10ed64ca455b87d328c61f4c3a480b10ebe1db495b932926ee37ac41687ff1f0e0ee43215377a9562bf29bac45f1e630e747985363953e2a2c56892b919e54cf699e9362a6e7138c972536995962b2452e8a750f3a32f29b1ce7929f14ca695b80b10eda1d7c3b58749105a245499e8ab315ba2b6456185a915ad)) (q (ReplayFast.packedGroup 6 0x3274524461d8c3a1d0a92dce1115353f0e5fe8aa49dcf32745254b49905232845a44d9391aa0382448cfc310d62b3454b88910d721ad435b95230046364c98286f70dfe2be457f889f066a1ebc3f388189b2721ac7e188910d6e2a5c34f937c91232bc4435cfc30d3e0d4c6c986b90d6a1adc435889123c61bdc37f8a93152a3b9c3af925a9dcf2a4c54a83532a124f52448c6b70d6a1ae434f8ee711220d4c37b86ff26b24ccc1a993612ac61d7ca02878aaac72b5c6548ab8aa8f0f0c3b888448ecb19543b293b69dcf3b9c447952700d637aa773c69f0d6e0d4c37b86ff1dce4f56aa393d50ebe50149f08868a7ab4f54434554795fa2c0c3af94049dcf1adc35a86b90caa1bfc37b835311321dac42295471dce0a0c3cd87af1602455c55442838caa22643b588450bc2302c410872b00320b9414182449dcf0e3437b8afb1dce2a9aaa3d26715fa2c0ca84c7af181521ae4358a8b151a0d4c8c68c8c9c6b32a4544486b9f86364c35b869f1c6a309443543c987922112435c88f10aa0d0c3d89509191a2b7c5508e7910d5546632a903eaa132a7c56892b910d538d67e18e351b254cce9b0876b29f138d635c86b50d6e1a7c1a9933326b20d0c6468e34a9f319542f0899b26d3014c8925361984607bc1e286592a8a53e29acd531159e2b0c9ac8ac90ebe308c9b053598e124da49ac8c2303de0f1432c94f98eda015c89853598e1201549ac876d1a170f0c685899aa6d30cd43b586551aba266c3f39368a6675424999946795be3a1c55053b790722112605c8990ed617846055395954e3f3c52551db866653e26c9cfc32a320d4c37b86ff1056364c8ed8a93152a1d7c9ca51db9056364c37b8353276e1dac8ed53b78d3e0d4c9db875f23b73e1c48bc89b07860cf46e086d7039e245a6c9cd9315213a0e86887929b2720ac37f86f71b26549ca338dea9b270d4c7c3876d1d06364c576940515dd3a0e1a98e8315e5224644891db1bd554ee40f8d39103154667e195190d3e54ec5468a8b194a28f497c9545878a196c63e55438a2a54caa9dcac726662b52a98c017003654c26c9c65b00a21dc472286d7039a070c6c95533802e006c00c896aaa6300644e355298f5e4c52a8cd5191f85549e4468b7aaa332a4434f882b154a3a1c57a5509953e3a1c56854f98eda2062a76ca230e7218927e1c65f0d5653b4a8494f90dee1bfc57f8af90f5e227c54b8fc3160a100c1a18acd06a6546452780dd1eca0d841b28a69071a086419e872d053220842a38054aa3f0cdc11f9178aa333054a0255098cbe53e4555865f0dfe2bfc37b865f15f22a5ca7686ab0f5e0a048ea8b069b33195c2f08d988747311c4608b2f11f2035c1b08365074608ba140c7af110e1f8c43e88170f220a042f09364aa0f113465554fd8bc2195c95d54f98cbe2b349828a96a9ef037c30254ed8cbe2bc2676c75119d94ffe02893fea097200c82552538eba494a8f8c43123e1490e2f39242985f225c8488c2f17214a8e1c2811302224a8a84fc74f213d2f1e2db8bc69a17227c68547a18ea61e824b3d49112cd4ffe32893fea1ff029c87f540d876e5032976c82525d94b9638492e493a743e44e953bda77a308a8d2c0a72a3d41a601590688a1311ac28446e58dca46928c8c89b232147ce12b91f2a9bb1d2c50742f78eaa0bda7ffc6e51ffd20f6235883ca9b31d3cac954d780f65372343c07b0d0d4a2e37f928aa36f227c8db4129866e04a2a67c7032a31504e1a194129e7f0eac79f4fc3912e3f0aa60c3d329f951a624194689adb22246b6533b8d6e42ca85bc587216d47661a9933aa21f02748ec49cf912e273a86bc1bd221d133e26790d6a2f30f048bc54bf814a029c24654a58f6e1caaa4fcd01154d524e3eb825d176d52463d78032a91702dca2454898f6e462e394918b0e55521e1fd8cc8a90b37ac414548395be2a6c529943d155d51de121872aa8cf223403550ad9042368c2f1465f8cbe223423e465f905a197a6aad11904820a6414a833104c9261e8ba82968cbf261c35590ad1aaa0ee432f889d1846211432a9467247e1a049b2859b0e51519e1b980fd0d094d665458ac315a2290ca78810f235931ce2f88c72a23308ec88c465fa15a3554415865e9aab42b44c386ab26b2308c6aa8a9915ba2a0c5288393021e20ac73f8b08a6c351dc5684d558d56308c8c6925b1aaa2b0c5468a77148a100c899525b98461ebca0280330e5219542f0904128ca496a6aad18d26c21aac611882b113a519ca3b85e5231a355469e8a7e9aab17943558c2308be3554a3ecd3d149951de53a935d1376290aa33d19129e94cfe58086ff267d46c632d91b0a6b342b44c386ab10564d649cac7af0e5250149ca94659136266c19e854310414d668c693610d56261c856882b11364d641e2905d0cb6519419e8f86a8cb1a04342936518361ca474b8be7103e375c18e87f0a6b33e1c44d833d07861a043428c1b1ad6349425b872903362f9a856c6ab215a4d645678add0bca519456e88991be251d455f8ce914a15196856889926b22a0c56786ab28c95016a028f56a8cb2ab454c83fb28ca29449c193938cb2519a9acc987215a4e4c41586ab113237c4a3a93591bff37fc54f8aa1147e54fc54e4dffa8a653d46ff8ee7889e0ff4242915710ce0c843cd8ee6a8eb19641df8844995f) (ReplayFast.packedGroup 6 0x47c0e881e1207126be08b88990ebe51ac35a86b9135e56bca9f8c31181226ac187831517be20643e291ca981357240b980fd17ce1a1c03e85df18122f7aae4c3f107ee446c1858bde98631ae43af889907921b6c61889ab2b830c3c40f55af935e045ca3586b90d6a1a7c3af889928ea3d5cadd8c3113560c3c5ef881917ce05cc34493650b06008474c4c31a43230c40b98b632a1644fa618c3f7056a1a249b28e98935f045ca3586b90d6a1d7c44c939300aa30c4adf833317be57040b995af022e4864a3586b90d6a22643af939300aa30c4adf869f285626bc4d595c923b526be08b921928d61a7c44c875f2726015461886b90d6a56fca15833317be57040b989af2b931e6c4268aad08aa4d424d7c899135e476a2a2c2dd0a89571e37895710d0957165a182b50556570e8a98094a16b446c21385df216954fe92e95332a6254fc877546b8ebe1a140b9946aab830ccc3af8be700fa476c11f9175052556fe8b5925d24ce43bcadecd091e4d56eea98925d195254caadccadd157e2c0453595b78a2a1d5463855b5865a10aaad9cc23078a07bc32c91310ece015a7f0c3c503de3f82ad8c19d096d4eae44e83c5275556be1fc90188463223c11855ad9376294a910c88f244156ae02a8298ab4f568c394859b00f944ce1a09132ab4b00c424355a38e5e0bb4394559f82f23d12a82d50502f22d0c6b98092aa0b026404d9504a6eb478c93392ad26ea43ba081c17b002e033c80c81a1020525ce4b9896b12aa25bcaccc7551a25564e4d489ed14522cc2ac7c9a513d228945984117905a045aa89d38115214df657d86f726f9406680c83f4a9bf208440b8311067d5246a488ab8a9af298c3aa9512a9234c1c0568a5aa8cb2b3c57d8abf09c64b1a9edc79d14fd4e5e675884ca713092c14a537d8e9a2da2969c24f04320a4a964cbe70e514a3e1c28e7f1bed3a961fd8fce98631d9c1de937c966b0e3c1cb8a548e830e3c3a0491794b2344c554424d85d6093241ec2ef088d08c659a8854822f2b544158ac7122e045c1dc88331d4a10741b9889b107a379c6188aed15ea1bdc11892c915de0fd43e980fd231e551455b423198622bb44198ea5022e245c6f3854d04624a3c1238c1d156e01ec9ed52c99bc25632947c3b9083a0dcc6f3954501fa0fd4118958c9c3b1bdc3a69388922f30c408b88331d4a245c2348a75159229741c883411c3a22a6aa288a89c3b1bdc81d8ab0922f30c42f28a7b21da2bb2118c76d122e2d0c64d89bf247a0aec11887b529ad30c608b88331d4a4b246f3841d0476090c3af889b105620f470e92d72af205ec3e18c310e52205c27a80970fe13876121823b292255cc3d7928f137e38749b652c9822e20cc75292d325922b1a969c75f292255cc3d790850e564b4c7ab89e31aa613c4913914926da26fc23694dea5a7226c3af833d28ca3a5c41052c994f62bbc94cc5e526414a3e27a93972b39045e41581171e9f2a949478af499af0d344554915a5b22bf208bc8331d4a24542a6882b022d153615d959125321f9400c817907ea3d3c88d4117922a335c4198ea52b224b242a6817b2a1e4c2c08b92d32b1e2d12969d11d0aee44e2964c8331d4a2454ac883bd00ce1534a878e1d259244743d9857725a538760bd81171c3a0dbc6c6923c9c3b05ec0678e1d1685045e0748117019d15364198ea5122a56442a689beab231f9c15c92988a9b15fc48a88331d4a3d4400d847f0a9a01e4ace55638926006498b9562ab1f05ec88d836b0aee033c70e868aa617563412382eb2291335e4158cd69aa71f0c6a952eb84760d3a66bc8331d4a245466b875f2b0a4bac010823b16c601e4213817323960fc415a847f0136160c98552ebab0a4bacabc558580ee090c5b15579a23601f40b992d6a5d71f0c394859925d5335e4198ea5122a1d7cab987af210a1cac11d95792b3a446c9cb847f1b1a335aabcc57725d713d489c89bea543446c88e8373048603cc03e50e18e6204743954915a1c220cc7529579122a1f443af87d315de1ebca48872b210a1e443c9936d05be05e4975929b210236340e692a0aaf32a945eb8914aaef40d415f55538a32554aabac4d50a6d55ce3af8f5aaadb1144737556982e60fdaab3c4772ac705e46b980990d9a335ca82c57f2a0954264469108a1c329ec56a8ac721c22bb2a33c86910ca11243e88e40a6572b0c56492b915621d34995544786823232975c57f0576024a36fc65f0d721ad41dc889d0d6e1d7c6ff8845288e1b7c36d92eb066a12d418e881ea5d71fc424092eaa8a7197c35b869f1c16514aa16c1132859514e7789452a8c33744987545395fa4d1e37b8c649fc319648984e358cbe024435c869f14ea29dc2f29361193a28ea048c09114de197c54586b50d3e2a3471a8dff8ed60182048c091268e37fc4478fe09bff197c35b86b511321d7ca3a80611bfe514c9c14061913219542f0884500c244929b1c3bd0ece47d29a3c0910cbe1adc34f94670cbe1adc34f93630dee4d1a9b1cc8f27ca197c35c86b52a621adc54f8acf26c6455c44c87e70f36476ca3040918cbe1adc0488a84a80b0ed48fa53d58ed247d29bec24122320a52752cea515e10a5614c8295061a09929acd43d149d4cce91f837104864912752ca911056197c34f8ea4a5d71d7c44d83b9102e1f0c9758be6a60b))) (q (q (ReplayFast.packedGroup 6 0x1a249b29572823f107458f84b103de03f207fc1e1022e486444c80ff089211b4235811f0206015ca3289af23b6169c40289c30fca56543f9878a938718c46048c3126221f4c56c89bb1499047e08b88990ebe56cc02a83e9023e1ad46e7878a823f047ca98478b8bb21ad440f84a589361bc208fd0ef24ba54cc79392ad021e03741c9912c81ff045c90c81e1023e02649b080ff0206542c40284a50fa21f9c3188c31181118c660e915f157112960f0811f01fe045c081809926c24864402950b066a22644e187491b2e18c4604878b095e0e3425287d3186132be14d831e8f173024913859b0d021a7c3c58c31a6a637ac9b991dc98132b7c9948ac08f171f4c3c54b55a31e2bda318c335261e177c31849c3866a226463a881f0c63489c21586e32b8a0fba07fc335022e22643af80ff17be0c5c318480594ea0d044e1411f822e047c0f088050206015c4d785a7195e373c8ed491795ae2ae481d8a64894b129457b4805822e1d7c611805507d23d5c3f886b51b9d16a66d98be6823f045c90c81e101fe040c02b85a9122e26bc2d38b43023e35a48ed87f3209a2d54402863093874f04561480580f620123f9c5d911324e1c08e91530de214a40f687f300f926be9de86b91fc1245e82f95868b53045c07f81032432226461185a7168616a408f8d6923b6176440f881706761f3c402d1530ade464a2d4c5a72a0a476c2ec9595102d169e35a86b923b5040e44c876d1a164e4c02a40ff822e22643af8c2300aa0fa407f85df244e040c89f8e7a8207177c9138be7101a07b40b990cf034503fe40b87c317ce489c0f6817303461bc437a84b11e8a03fc8f586b502050fa644c83c328c6266a0f0c117243222644d78c0903c2169c1f487e7062e0c741f7911b0bbe51ac34f85a90e9242d22d4c89928ea270ca7a43e9822e22644d78c090b4e078490c8917061e0c5461887492b220fa42ef88052236472c9e182191ab637ac96c949116d24caa1f4c117243207842d389af1812226448b8315061e30c4ac8874924d634fc1f4869f0b51356e5688ac115fa53d41df8e1c87d30fa480c86eb0de21964ab843e9a2360fa46ad4d3f96124d1494a4c3198ea206488d91cb229201dc6184917822e3d4c88d85df1a7e1a7c48b87491b2e42d6a5d85a98a0a2b445608afd0b522c0a48bc1171ea6446c2ef889928ea245a7a9c3f107de05cc0bd958d291d245ea7a81171132207c40b830b122e270eadc94912656270c60e915e93874b642718e131ea5169e0f08c09022e48644d785a70fa21f9ca3289c329224b648c794ae8b4f302408b9219135e169c85a844928ca30444e153278572354285ac5a70d3e07846048117243226bc6cb94650a0a270a6cbc2b9122e1e4a644d04d2875245eab48dd08b4f07846048117243226bc44c8d970e923224224831528ca270c85a88050f264cac96c85a7122e1ea43ce87a7166a556c5e489a913da466c53f50b593861124935879b2b2a53a2644cd9703c202742958c09022e26bc5a18d3f1026177c99390b5013a571418f8261004232226cbc1e11812045c90c89af113251944e18d9708920c3c40c879b2b2a169e2d38c1d29d3245c58d931110cd365e08b8d3f0bbe486444c95c50d0a05cc03e832f10320c7c41e8d9704c142d672089eb0129078608b81e1216a34fc2ef85d92b3e11fc00b916b00360064933959d08aa2ddc4b74d3f913251aa618c2ed29e5078608b81e12b3e11fa2d3caa7134a27a4512947114f9078608b9219135e302485a8c310e9207843e88caf28ca270c69f87e529224cac9b992d883c3045c90c89af181242d4618874903c215142d349c3955e2bf45428a6d081a2cd44e145a7822e53a42e785d90fda4974a9985a72a6153a608b90b511322074aca904d107a2d541f7546bab8e19643754b559b622d540108019232714a4a7441e1822e486485a8b43186205e40f081170cb2079491450b58d3e1ad435c95ba986330244d78117113242d48c98b430a8a30c43e88caf28d634faa85cacf15f62afc5418a6b0eb6294294acadd15f6463c55f51dba1de4ab43f695332a621d6c79350b59812045c4d788990cb242d48c9d08108fd42d685a85458a8a0cfa85acb4318621f446578d3f0bb21baa69fd2ad015a1fb2657c09b2a0a1fc2618d26510321764342817902e64ab400d80190fda499c6e8874f2a2d302608b88990eda4e4c02a8c310d3e1ad435c94c3066630241de8845052e1b6c18d881e9813045c90c88990eda4e4c618869f0d6a1ae4a618055135e34fc22489ab23b61e6ca158c09153e2b3c58d8a7498134d446048caf153a464c5534caf994a32bc51d4d3fa432226469f503985da092a69fc3330eda34fc8ed8c75216a40e41fb82b9209930c608b88990eda4e4c02a8c3106664a541de82970532097c11e8b432b854a5661883330132045c44c876d272601544d792192a1626ac94a91db18ea0a4c176923d0f9d542e618811711321db49c9805524320ccc3b68d3f23b631d434290b582e601f441e92129a7f026404e831722ea0fdc1f7829302e6542a618c11711321db49c989af18620ef48408b431a7e08f4119915312c2271c4b590b51c3930c608b88990eda4e4c61895bf28d71764ae3543b907a0fba618d59f022d20e641c8a849813266450c89dd154229dca1d8a4483c3) (ReplayFast.packedGroup 6 0x936417882b016231544c386850d02093414688892526125ca4d8d25286a306c3098495067a126c3328057029d125e4c386851056546c24b8b21911236b4342887d0fd2250413e86170c1e05b47a6814b08890a36126882b016231544c386850d022c84a4d8f93230634942cc809b0b76184c332828d1fb356148a9807d067e05c440d872727dd0a36415824d1642261c3408f931a4a16946d680b10d0a056c1464ec59f4e2a0a146d18d1f223b145398a6f14ee29fc3a893d1051a1de46654ec59616463498f8fd914122a243a88ec49fb30a347ec8b6c9d8b2a345448a95150e027c28a86ff1a7a3b143a14f91955a2a0c54c844b1f4d2c864158dad2a3602c412691930c2e0344330918d271e0a944248b20849b20ac05889870d0a1a040b98179170a0934444846f1ab721f4ad38d5a970b3e4c9b594c917ce0a2e11c872a849b261c340868502e620ac05895a7105636b4a8d89870d02315434281792a2a05cc5a183d3016215746ad824d089238d42b785bb0af201f40fd82c705160ce4439881e922f1d2c3a88ab885172c2c6f58631122e54441458def212a2e14a978c6f0f3a2d6c3c38195247138d600c8e3522d5356e3f491e2849b20ac6d689870d021a140bc951502e62d0c05886670c2e183c7a6814b0292356c2b785bb0af201f415791eb07de093495e4d5b9bd654cc00c87ed22fe1d4495f8d5a9eaf48fc4ff4c55930e35b4417882b016236b44c38681013a349404c86852a3609f43f5809d08ea05ccae283ef107a111c435832f1ead261e4c38dad0d6e1b3436586c7105602c462a9523160a2a5c8fa8aab1f22490427f85e323b61e6c8ab4f91957a2be4a62874d2a3613547c84c55905602c435b86cd0d9631548fa936c98ab20ac05889871b5a1b1c35b8c552326526c94284ff0d6e1b34365936d0d6e1b2c2f191db0f362f9c39393fb054a2bca8edc7eb10e2205a8c9c6170c1e500433280f52b4d31564c38dad10561b1c35b869f23b61354942815b2326315456b8ab915ee2a9c54985150ea20ff47d2915718721de441383e298ab49544d489ed14522b6455d8a9515521d2c28a8fa50a663dec2d58c54a4ab1e7490051db95e6546c6f585f9231a2c2c152882926964c7c510859510922c84068819301761844332812501c6236c45987a90f4a2bda590cb0b1d320d849ed49879b5a1b34365882b0cce261ca91847523b620ac0588b20a483185c307866501ea4b228edcb0515fe476c57c51f58fd6222419a953aa3b72af43a686ff145a43024c3c82b016236b435b86cd0d96199c438887b10ee54ec5908deb130e0cd419e8dff002e00648bf87ed0c6224f46add0c112dd2c8643b88710d6e1b2c74b88170f862f9c0b98cc31ab5261e36586b7105602c443888772a7621ec6d686c70d9a1a7c333898709aa2c8419995330ea24dc24c3c82b016236b436386b70d9a1b2c34f86672a36185c3078665029603d40a4898723252c863188def1bd6245c8ed8b20a3c71fac92091dd8e961fb2661c6cb02e6068434490191bfe160a590cdeb13622b7455f8b0115f614543a88d4d172e3dec6618bd8930f478c2f1807d1642482c19c898723d52c868f185e3144237ac92091eb164247728f5c33905320bb440d51e3944237ac03d886b23964e24590863123bb245c8edd0c115b24ce455d51cb80320ad498b83eea32726c45188add157e2c0457d874b0a2a35347d28d410faa53528afd23f2819454e1dd91f4a293004442c5143a44e0fc289fcafb150641c4535512d8d02027404c8d2504f942d669b8aa49f4f2a646558aac851742d457993251f4e0a2a85ac84f15f62a0c97b90cca0bf450c3074fa79a364bf27abc5e310353d4e57f8af90f3a2c1274ccafb264a506a71cc7570eb2296a71ad17f1e4e103471c4df19be244c26ffc6cb0d9a006a6f8d5a103e931ce623822318e5379e7d391e29b9f03ac30a4d978692043c12b954c9ad33e4c3cc4d5f94962a4ca1e8ad69ab7512c30b40fba19e03ea69fd03b0a2a208c6254d0b96c23a64122807b0a01322692a89f6823f047c54f49c3938629f2618d57707ed307653e8c0995ae26ec52549c39592197c9ca49af85661ed43c9486b80f2357a402c09d01365454340465f868229f22eac82b022d0a2644c876d2725045e4168060812354b41f783f705ce5502030c11710660244030886b0cbe38d435a8dfe80c3045c04880612a8a1daca7c86b523210a0e35a85d50dd503fe44e86552a8e308c9b44061822e024432a88990ed6178414180ff00c21ad49d94283900a1ae40e086f281ff03fc08b80910caa1dac44c8845243217841418df10d6a1ae489289af0ed6368414495bf103e208418b8c88850722646f886b50d720a0c5f381732a32067c1f840ff822e02443b588990bc203fc6f886b9100b26acae0847e81ff045c04886550ed6226442285e101fe37c435a9125100a26be1e4814d2a3120163b58da1051256fc3f3881e8fe71cac394823b048613ecabc46df8dfe1e0a2d3cadf2b5a2a121f4c869285507862ea851f2a2a4f1a08fd3f5154103fe35c95048123045c41980ff10d6197c0488e350d3e1b7ca2992f881ff045c0f080ff1bce10741dc8373023e169c02a80fd07ea56343b683e88b4f308c9d5876d00ad047e44c83b9023e11b420e8de72b6608ec12180fd25ae)) (q (ReplayFast.packedGroup 6 0x24441ecd2b22fe4774707444795022be465e8a6881231fac07d8ec1049a13e427e8dad10560244444833508e202c440f88190a861f3c59294a6812303ec942815b049a13bc04a84fd09aa20ac6d686c70122111c407d4b3231a3e449c78be50e96480470988491c7d111e9428f4d0fd6093436686cb1b5a472c0b9883d088e0cbc330ce3b0c25024607d9285049a13bc04a8ec10ca2529c12686510fd61b3436586c71b5a20ac23a91cb02e60ad441e844720ae024408e832f04be206c1e58547226103ee36686cb26da1b2c1268b850ec22e2c5f0872f1aa6568c328879b17ce185c7a686890b06008412283330cc2222423880fa8cc3185c4158dad1986203c3308cd510993f7e9ff83cb02a53a6632f8e98970b1b1c34f8dad049a20ac30790db0c2e194406890e9033240645c28889066a11c48674b8582ee2a045c28a9682ef05dc3a58d5e9fb30ddc1b9823307a1331617782ed19892f965f28a7c9ee3480453e8a93211e2bea5eecbdd15f53d2610c93789e1f05e49b64b0ba3b22c2c5404ecd872a0e8451d417782ee3a0e54b8aab26b22b6a0bbca21231a2c2c98f8aed15221bdcabe8a7b02ee26dc5508a3f1a96146c4dd8c9d0a3242747a0480f901e2c12723c1410aa5357e6af8aa69c7b08fc1484e2b9c0e09326f2c3c11bc9381e9418f8e9bff48045764d5b88ea484a69cd5c51e91338e1eb8b3e98e7381c1f84c45a236472a604cb010df22bea5f2d2e718112cde0298554930f03ac7b8496b8e56206c18590d08fdf11c43f7887c851b559ca91424d851a093441586851646326c34085770fc602c44f58941130e1ebc723896a96432afc56e8bdb15f527ae64d86810d0a15dc0b68dd12815261e9a6827c92d73a0c39549678fc625064d7923c8b1b090c76645039e1e2a42146c82b051a1adc57843ed8e023f7a146c24d07da20ac36386b70d9a1b2c34f87e3016222248fa953b1bfe005ca99801924ba0cf449e89190ea21454956828d04ae13545ec8b370fd90fb6415824d0d961adc3f180b10b1a34ac4f583ed1b5a2c1436386cd1282546c26a896b058a140c43889668a073e4c28187950b3a31124a0c0b113d62af456d8515152e14ac5408987128127ae55e87550e9a29a457c83330f5e3a5c40d498789aa2af4058896b0a66173c40d830b0f2525ae3cd87af17ca2be24a0c343157a2b6c51689f1135a27ac9208af90dee1d344148b2118ee1e6c6e881810e3608ac639458d849a20ac36386cb0162338c26a858d0d9a1a7c69c898712d6005ca99801924ba37bc4a04987922e1d443a987af2062296a4b5c96b0ea238aa4b5c24d0d3e1b1c366882b0d6e36b467184d50b1a356c69c8e3d153a2a248ab879b24c225ac07886130cca261ca694e2b8d6e1b1c34f8a2119c6135471586b710561b1c34f8a21049a1b346d68ce309aa16346ad8d390fc602c471e8fd90f36498404a80f10c2619944c38ff914be0ebca194ff98d3e14546a68533020a173c067881b0cfe41b27ecd15713120a345464d39849a20ac35b86cb0fc602c42bf82c51bfe1e6469c830b1f1b21c440f4e3d8d9a1b2c363869f0926558ca878dff2a66497449e894192320a322c6cce309aa093435b8dad0d8e1a7c2fc89411ab62adc33387511bde1634715c98d051a2a822c6c751054a37bc4d08ad5152229ec852939918920e9c2c68dbf05b23c626adc9b114622afc1468adc99c7093436586b7105636b436386cd2a36125c6714b21a4c22c82671c52b13d61984152879b24c24db4590cb2101293116185881a9643417c30b498781ee4d0c89491cd0482140a4a0c6b70d9a1b2c24bc49326d90a363a885151a9a3dec61c85331f4a030408988230b563112126c82f130e0934340868510560a344458497157a2bfc56d86ff016235b47ec8ce30fd2460c43c903b161a185c5908a690bbe40bc8b84497849a0a3444589870d021a1441580b11ada125c67187e923062504586827d0bbe20040b6847300fa12cc2178b2099c7222c3408e2b10fa1e2c6924b558c9a3f4224bc88b08de05e40b994411ab50a364c3824d0d0a056c859882b051a2c145558ff9152e0ff471e428d930e0934340855d2166457c3558f8d110e125c2ef85d91a4a5544715807d0fa256146f5828d19c62d6c5aa4ce39572338c56b4f8da2be261c12686810d0a221c24b85d91a4a38ac3f589410dde19347c6515f930e3fe4126512d88a62d327fcc68502f21a0444384970bbe17642c195150f3f11d4a804497910e1a1495d86f10c9a55c2126c82f105609344c3879f11123f6424b86810d0a546ca4d85990c26457c3324497849a20ac540882b049a261c8c9879f1fb22a5c4448d6d01622c143408497230634942dd940f211d3f6641588891ada11bc43e87e92a491e7e41580b10f3e3fe44c3882b0d021a14a8d912d293616647c98d252306184c04d85bb1fb219927fcc82b049a1e7c54b91930162261c34091db2482166469291830b763fe403e8be710360b945b14ff9905609348c9879f152e261c3428b0523b602c4920949b0c2619943408aab02e2065c974929322ae3fe43cd8d32a3b72a045c2cb051ea6423a3cfc24d10562aac8c980b1160a261c340868502e62e14920951b1ea61e7a8c9c98708fb21fc23e4c55867208f414c4b5595b22d5455d428d95ba2afc58089171995) (q (ReplayFast.packedGroup 6 0x49d41cd86ff14ee0d0462b921f151a20442258d351cc62b5c786825b0e9631e462849eba65a2a424c3c27d24ea257a2a3c6ff0a8d257e94c8a7a8a8f151c56a48c7807e00ec03989dc90e303a41e8486b957a138c57c480f958e2c6457643db90560f6a3e7c3fd1dc11f364ca8a15159e2a2c5658a9f07fa0d241cd806f109a1e8c3d283df1e160e1223ecc9b01290f6e1ed882f15a90f6e578809108fa10fc1ed8ac70fd635b4579832b8bca2a445528349089634f41958aee8d9b2a447448aee8d974d1c57643db88fa10fc24980b107b60274342868102e63494ad346c78e962bb21edc49315de124c6f584750cce0f6c579466196c608fc03e456f8c4a152e1bf874288fb10fc23e45478bca3194548443f8d9a1b2c9b686c715aa09f421f849305e61a7c4d08a2115220d2424bc5e510521c0c7b0942d193d111e455895e887f1b1c56a809105e61a7c5638aef0bca2eec64f8f61144237cc69e43db944203ec57643cd881e563a1b5c751156d0cce5658ac918de2b3a197cc9d149d0b9e2f88827073644b4951427fa16a2a4213ec091158d09361908cae83ef137473441f5a00a2b1a0becca915a9024612680910d6e05de4439102812302440bb87e313d605f4591936c82fb05dc04887e31ada124c04c824d261220ac64d8685265e07d449d827d0c2605f40b8819b1fb202520fac1f7105e07d20fbc1770d0a056c0488d6d092636b44158a97160a2aac225886a83eb09340fb81770d0a024464d87e31ada124c27e84d501324cbc98481f50c2605f40b8809517ca49843cd920083ef0244249809904fa05de41580b101221b2c366817726da222412693090fc60cd423882e7103e433c30b85430c2505de36686cb26da024424981771056093405893090fc636b449d887105ce03e4aa886130a86205c698879b07a20dcc6b2939082fb374403e832f1c7505de0bb86cd0d964db20bbc24d105602c404893090fc621c4173936f01221f8c1269309105602c443882e71b5a05f421f817709de13f436686c703ee0f3413f809524c21e6c6af86f7088e34c4199825f0a8e0a5a173cdd100fa0cbc40c41f5a41a4dbc8e4809482ef05f4363869f105602c404881f51eb6185c06881771d0509fe0b88f3483eb4a0c126417d8d9a1b2c24b8090828712cc0a184ae812336b4126882b016202440be81f509fa13e417341f5812205f4444824d03ea55544179551105602c434086851ad609fc463836b247e3fa21b5c5dd0b36426c4108555067a014a13fc24d2aaa22246b6846f083a05e45c7887d0966545402987e910024fca0bec1f5012220ac12680b10d021a1449d836b04fe526c309854b2936349404d824d09f213f4415817d07a20dcc4fd90d482fb349404e809b02fa05c4974823327dd05f603e817d047a0ce400e913684ff20ac0fa824d01221a041b58d250b82175c27c80b126d6532488d823706ee0dc490e860d0ab209fca51436b83ea093449d80910d0a1a0441580b11b5a554474d836b0fd61fa478795a719850dae0fa824d1d36554404886810aba24ec41580b11b5a0dacad383da86d707d4aa880910d0220ac05895a7012207d41e9824d2aa253ec49d86810aba0d4c41580b11b5a37ac1b585d7100a15bc2e080970aaa01f488d81fb046e0abc02982c706720bc4133879b15e22bcc5778aed2aba1e1c3a587d70546451c6c2890086d71a140bc836b08ea4db21b5c68502f2093474d94fb12761a049b68d3906d6446c02985dd213615521b5d5c51a720ccca6d87cd223507d6048882b049a02c46d6836b09fa13e40fa82e78d0222248c18d250bae306440b833b0f9d07d6173882b049a02441b5882f0d0a056c0fa84fd09aa36b440742e7849a0dac0fa949b1a0d07d6126836b09de13f40488dad03ea460c3f587e90d162d0c0bc8e3483eb0244126836b09fa13544158dad01621a043428d250b8205e40b985d7105e4a4c0fa8f4d05ce11243308a8115b6293c8ec91808cc330749a8874b29a10b9ea64936b055e09341f782ef05ce19820fac65103ea15640688051258e531490592e51d3121aea7f935e83eb07d43288fde907b1944803436b9c56024612686cb0d9a024400b87eb107a3b041b584f9250a44e4a53817100fa0cbc6628e3a888f21ac223436b8d961b340488017049a20f427c928502e201f4197836b1d821faca5385430a923e32435c2a5227d20f604894fb012220f436586cd002e09343b087eb003e00741b5861701de50045f385830e5a01ec2ee9247048920f604894fb0d961b3404880170fd6007c415836b107a222419a80b118ea160c991483d8d960244366801706d620ac363824d0122261c6d68cd50c2d0dae00f8dad049a05ec89c847507e2160c2ee859b25aa21aa048c6cd0d9636b4126882b06d6135427e883d06d6024436586cd049a13e42778095188a526c76084fd1b5a20ac942893b1c2e4354a5393ef209a0dcc2a1823325aa0f421b5c6cd0d964db40489551049a0dac5f38cf686d70244aa886cd049a55540f98617170a222419a8471096a0dac2594b858122185c12695550d8e20ac6d68667170a3356a008cc38aba0f6e6af8e8324762bbc5798a910f3a1be463791570f0e2a8451f83db19c52e1623a8deb15e22bb45778af3144203ee3a590c081231b343658dad049a20ac07d84d509fa) (ReplayFast.packedGroup 6 0x22424b3caf3230a213a4afc7691aa904ee09d876f04f522463168265052d18b604e809906620a5c5e984ac8ba748fc93b807c84f701441e08b9304f60f041ba82330c5a0264132427b87820dd413d823306e6174c254826510e30c6c63a486b803e048a316c3c100a246c40a78d590c5a195c4188265012202743688d6c90730eb41a391448fe7451c1118cef0df2346c637909506aa105441488c11d663c622dfc5bf0b961bca3f7c0b903222ca23e7c64f17151e7e07c83bf0ca647f40ac478b958229b4416942315be1ade411903a8a871aac394809d0622150c40b46ab8e52368c41085438a863a5a2a5c5e715d512861de883889270dcc88e80f905da01f223ece4b193911e63478c42851b224c881427d835606a41c241f785461e1a0f0c3bb27a9069e56892b715f903ee4358acc812320ac0fb86b701f6378c14681e103ee1adc07d8479105e024413e8891150235fc92687ef034e548a146c1e108f22e24146447983c207dc4458881051b2aac582827d161a2a5a140c399149d09f60f080fb09260a320f0c0fb03ee1adc6f180fb164607dc35b882f012207843f787e301622e149eb846f050237d20f0c0fb164609f40fb86b703c21aac04887e310fa0a041748f1729522f4c23c8685062a0c3c98a8171103e1e6c23e85e1042e245c10c8b6720490ba63da8df9103109f60fb86b701f6024460c81e10d5620bc4308667159e28c44fa8a9915ba2ab49c885e506920e6c64d82810a5a2beca1e8b5d21fa1bdc3a58a51022609745bc8d9919f64f4a0f0c1f70d6e259a0d3c1f70d6e3c5c0f387ef012248fc25984b1066e0b9416e82e909420edc95e8b2d285203f40e840fb83ee1adc13e8b230fd221f407d86ab0f16456207dcb2303ee1adc13e80fb0fd221f40488acd1a5217942ec809b15fe1e7c23787f3188a069c13192650ee6078469e83411502152c11b930b1379152e03d94a326f2447443889bc834f03ec591827d0fd207dc2ec87f3188a2be45c48f5315fe024456686ff0672207c3a4876f10d61c620c1c1a703063daa13ec82f01f61e7ca9190a1152e0d240488aff159a3a4c56d40fb81f607dc35b8b2304fa1aac2a587e90f1621f22a5c0fb03ee1adc591903d04fb20bc5f180fb16461e7c0fb827d15b225bc54a854b08e6079c3e7838d073e12d419e8a668f9f25bc0fb8a950a964f5c3e883490d6e1f3c53382570ea653ac1c38c1529c91f3e4b781f703ce11cc54a834901222b2c19e8ba910ea2e7453f8c351499152e1a487cf155109f6591879f04fa152c92e8aa10dfe4f5c3e8895f22de297a4afd25d03ee079c239809115860cf45d48875096629dc52283f92265152e07d879f164609f45f180911632152c0fb86b70d560244545953127ae1f4404892ff03ee1adc3d0955d14ba2b244c3895e96332a1c9968a9e84fb2f8c07d8b230f3e09f45468b0d86921f3e22581f70d6e1f3a13ec091108e120c333827d0a9707dc35b854b0bc22c3207dc82f01f62c8c3cf90a1196e25ba3f9c1f70d6e2c6207dcb23196e2c8c0fb86b719aa1e7c850916b08de21f43e88be30122006c00b8019016224f4a98925d0bca1bfc3338d3d01f6330c1a087ed0f363c9c3f987291baa140266ac79f17c62c8c8508cd5196f07dc35b80b10bb21fa440b881f05d21bc43408685032e32da66ac1f701224974a98801b002e006437f85e5127a246401b8c8d19aa43dc28c8625021e0dfc87787430ea253f4a994cd59a223314426884b081e1a5c4604cc58f461e944604cc383ee1adca04496f8036005c00c896e995f29641d98a3e98a3076c2454be3905e2f8a622c7c521c20b9440e4be39832024499f879f164630640fb86b7016242848bf85d90fd2207c40b82e916331a0458c86848f3f20bc048879f17c62b3457f8adb265a2a5a5f1cc450f3e07dc35b8b230d5631443f58d6d10fa34ec1878be298a3199c04881f70d6e2c8c62288470f3e1aac6288d6d0fd621f41878819103e1e6c2f0854b1542455c546454b8bca1bfc69e834915121d4428a854b2a3931466b6827c97c72f8c40c4c458f3e3064048882f267d306699d81f68f3f2c8c0fb86b70f3d2e2682481f69647221c0fb487583c621d22a3c7610bc507de41581f6887f50f452841f7905e07da195ce8101c107de0fb843f1bc60caa1edc16503fe0f8a195c3db0656151c239936c8a8f07dc195843f17090cae0fb8b230a8e2b540488ac715e61f8c1954b85911250e25a5c219290d2c8e1c081f690f3112caad454783ee10fc59188790a8e15f45a587988a8f2c8c23b8546964707dc591843f03ee54142a3c3db26d907de0fb80910a8d2d0e8bc89eb842209924c3c33d076a2e2488c826492bf02444448a751aee423c3d0879b14ba448c5b682190d02460c3964547958e151c57741f783ee11bc1ed843f111221f43f48b848f9b05941f141f795e202444c3866703ee2bbc56a89eb04f915e6120872c84fb2a2ca1387cc83ef2b544c380b104fa07dc2f2843f01222bbc4af8c19168620142bc823b16c21cbc6a984d51f8e4de260cc3db087e2e16840936c83ef2a9433388c70d8e2eec0fb8aee963305cc65b41f787a628845798aed1a221e7468d8c6f228e1be463c8e0d163636ac69081f6930f10fc902898693f70b7c15f498795e22bbc0488987133228644ee8ac31542))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x99c49e89191be202c43b18a1f12c2179c37b8c3f09c620a45b4895f05b2180ca17834b0d1a50c2770c24b24ba227c19e801b0032005c34f862b10ca322c4348e0b0fa225bc224894f0dca12cc7f592269da320bc9334ea38032006c00b8047008218f46b3c5e10ede1562125c24b24ce024450f85ed20023b44445801b0032005c020833d1ace1dbca9985151d463c9c1da828f1dc2312c8774ee1876a07bcad4836f029d3a8e6b3801b0032005c3b189610dee092c9338091143e38fe2f6954a9acf0cf412592670122287c2f68ed11116006400d8017008e010414b8293076a0f04877810f1ace339ca994d678bc2155441087272071342e19e876f1ab9092e68588610032006c00b8ed11ace010419e889f0bc21dbc14b8293267a0ed41254d679a161da400d8019002e3ea44e3833d1be1342ea998d0b2a66145408b95230ea2218400d8019002e01047688023067a0a5c1da83c11e4e43bc6a5810f1376218c6b34df18036006400b80411da20a5c149838d076a0f0410c8f27279643ba5edc15f2a0d2e561c38389069a0d2cab64973821e3b4a08bc0190036005c0238041022e3b84a9949558ed6205208bc1170036006400b804112e620b45ed90ef0ca637c44aa8289172937c6416925d0a2a045c8b5882b24ce40dc12b8397104a317a5edc82d24ba2f6c69f92ac97b71db4415926712e6045c8b5936d1132192c42283bd2b792e561e38df092e73a8c2ea8a1f105a3eec92e46478d1e180a08bc82b1da2006c00c80170082210c95681170ed61d7ca9989611c7e1d2412b8bda822f3b4400d8019002e010442186471e4e0ee4933889b108a20b492e8eef2a662e5419d8ef1022e192c71b86d100fa1a042bb89729de354cc685cfbb143d2e56768801b0032005c0208843105a497444d9267255a1d5428a825717b2344c3a287ed12de1f443d7881890871db45ca4647a4ce210c2ea8a1f1dde191c92e86a32b75191e77795330032006c00b8843138e4ab41a980412002342c4b0875b21de0f1432393029a17006400d875f1a153bbe00c801b002e011c0208ee19d064db2421d2ad0032006c00b8047008220b492e88432a661dac32785570f9e135468a89609087226c28a8d3f21de0f14329884510861d7c3f64e838caa3a0a751c82b24cd3a5e3518bfc9d071dac8214e8181ea07ac0a84e75a1860bbc8624e3f905a497271dcc23113a3d341dc88449c6b006400d801724ba184ca70860f0d3e13fc41792671c16322c4a7896f2986489c43288690fa211244d7917107e138ae03b82b323d9386690c894e9c2f17bc7c04e0f883a0fbc00d80170fa21f4c4b78df9253e566a6fccb1f083a05fc86b807903322e3c2c093792b1a1ebc3c848158ca601446d083c71be2026c04c9125102a45dc4f5c9eb053137de2ce86f0930f2f3c07c90528233191402883bb023604644c380469beb036c3024df387f236ba6f1c827075a0d826ead1251c8a1baa6e7c5c90ab1158e2b187d50f0136b61a0882916560e0c2fa85f3202936ae44e86552a8d36161da8ea29aff28740488a34994f179c6d7884b0c060b6c0c88593188e22cc03488db1242256c6c28ca701c20d5c6bf86d71051329e00580b9194d36162f386030b26138c26b87ab1afe038405c80b710521dec9214d7f8c06164c774865b165d358600580b724863f9c6afc5af0ad1356639093849aab07340ab4d398c96184a69ac29f07b932265528a49287a2a42064c9f701923222191c323091534ae56a85e5158d346e7788091180d26ae1fa83ef038e26aa671c44907de3352603cc0711222b0a66aceef298237da661ce4927360e2265bce191611326e5718ae90f3a2b92622cdfb15a530d683b8607183f2afc2718afa983311545514c07912235825f9caad0d1e2a7a5f1d4c11c912e4e35e86ea971720bc56e4b899096213c2c4818724112d765578a85011a2c225a1d22507e12c8e53d8aa508aa1d0258cc6531b9d2c362878513162d27d68c28af2937b1aec925495f86822d9236bd0670e0a1eaa32dd01f068a3e143d54295839a1b4209dc5750f21011614a86570cb60f0402880450a16257c19e9177049e2bc43638bd915d9011609d86d7008a13b604e84ec827704ec1e080f303d2366a36bc09909db1dbc19e8331878201445a18296808b0f04028804501d2005c2e983310ede0a5c8ba85dd103616842aa40458ede01441e08b0d0782014462a807d0782014419e85dd22ee15542768044852b1dbc09d8de500a20f040aa80e9137a1b5c4fa81e3161a2c648928295047a177403e4b198c661484a7049f5827601441e0815501d21dbc1e08051067a175c14b91790ab2084428f80448daf014436b876f1c891b5e09d8de503c601441e0815501d2305c3688b0d2ab201441e0813b1bca078c5868c17137a1b5c4fa4b0d84662fcc00c49f580a20f0409d815501d2305c4df46d78da20084417882d0daa008c14a927d1ce91b4636880910dad26f61e080f303d235624b3c12900f904ee3b7813a9123179c2f28ad284f70fe44b3413b82760f04028827b0136046c0f18d55183e2244010917c912304ec1e0827b03c6356402881cb052a0dbc5c7427b84f604ec1e0805101ee03a40798137130e50a444885570a42048a4c3c0210466446460380190246148c8bd4891a85213b491f807d066e) (ReplayFast.packedGroup 6 0x1a4c34a87a5105e22fc92e8b150bda1a9485f409f80464ab400d8019002e30948b589df243e253a011c41b035e045ca91894b049645ac875825d1656008c933801b0032005c1a08259045a1fb40488a1f127a246401b809f16e6349c5a787371d524db44d9896f11023a2a0d7c0190036005c0d789c7045a1fb401192670122287c7938241105e44ac92e90ef0bda043c6738b832a650966125916b022e0e6ca91422d849645ac08b95230dee0e6c01192670122287c00c801b002e09648bf824b22d6045ca91822d105e49742f68919109a103c4a5806f127a212c34988c111f2099c26dc8290e96274a116c24b22d6252c08b952304b245fc01192670122287c03780170032006c26d8267127a246401b87a7229a1e744608c47117e24243a586f70b0e2124116834b246508b637b895d11f208b4759871d10520d3459784bb097a1d0c39e867504ba16dc3f04587890a0c9c00982fb0e7d136e49e8919006e0e9c1a08f0d186e103458d806f0d260d7c87988c10983088c75988288837008c6f8926684b3008c933801b0032005c0d789c710fe48d41258859243e320c6a18d2326da1c2400d91e8835f008c93380190036005c0488a1f035e1a3c4d9936d1102179c12c8f27220e431442c896f085210e44a787cb0692399c4b04259822e548c125916b0736008c9338091143e06bc9b686910d1a179c4a582670036006400b893d123200dc1a090eb16563c3446088f904b20d8c30381fd045e2ce427181112a663a8c92e42598046499c0488a1f035e1a4400d8019002e246449e868d1296092c8b581172a460e6c1a08f0d117e23bc595868f13664db444080dd266a37620d7c01b002e00640d7894f0692008c9338091143e092c8b581172a460e6c12c85e7129624f448c80371052180c31386770cea1304724855d0b0e082437b86ff1cda1fb44b782c70f6e47920d7c24b22d6045ca91839b04b2008c9338091143e179c133801b0032005c48c803707a6106c1a0834d06961814068860309b619dc33a8961030a12f427190f7115a2cbc47488db116e058c070804f03ae06bc099441b8036106c79382590046499c0488a1f0bce006400b860501a2180c26d896109c654cc3bd89b308524d0c8778c9d1bcd1dee2f3907e89b73c9c12090a906ee32848bf441b849645ac20d8c3722fd106e423802324ce0f4c125916b022e548c1cd82590122287c2f3894b0036006400b893d123200dc62b8603105219d426087030dee3c342c3841b0745096600c801b002e008c9338091143e179c08b95231296092c8b5893d12320e6c302860304b2253c45283491c9206dc05a882909822d343508df084b3045ca91824b22d60e6c01192670122287c2f386050032006c00b877b1366252c1e984db090e12140c581ad04b23b946648f2724d24db212cc02324ce024450f85e7022e548c301824b22d60e6c4a5801b0032005c49e8919006e3bc412c8c47118223946938fbd1b5212f487b4ef18046499c0488a1f0bce006c00c8017127a246435085af24ba3ef49b688eb1d4622cc26f953289b7006400d80170ef6136c4d94de7a4ba3a8c9b644db87f2008c93390c326d909662f3860309b6161c33d8fbd016e06cc47488e711562c5487b82590705106e30281910c0624f448c80370836311c1a090eb1dd220a410484c1165d1dee01192670122287c2f3824b22d6006c00c8017127a246401b90770c0634445d9884b109e0b6c2c98c47118223944948fbd097a16bc87b85690ef620a24a5c02324ce37c4224802324ce0244125801b0032005c4a589b31de2379c7938d9517d71ec45f54ef1849645ac22884530046499c00d8019002e0d04125916b022e548c1d38091143e17b449e8919006e20a4380870316e62c54453811129d9252e1258de7049645ac224845108a6252a6cac019002e3c9c618817f00ee109c6ca494b849645ac08b95230046499c1cd8091143e17b400c801b002e24f448c803716e6349c4a583f9081e10441f88c4702b63866349867b0b12212a4a5c0170032006c125916b0046499c0488a1f0e6e3c9c49e8919109e213434a86930f36311c3d48bd10fd91cde49e8919186e0d042068b1b0d2a1a4c1af82d9188d008e125916b08aa008a2ffc93f0b2a311c34d82d919bd060e2f686a31ca6188426185688047045ca91824b22d6008c8bf88670fbe2f24434801b0032005c49e8919006e0e6c2ff894f06920ff49188ffd090e0f7c469894b030517fe08b9523049645ac00d8019002e24f448c8037004645fc1cd85111e4e17fc4b780670e6d252e59f810f104e0d341a58e6f0c491cde125916b004645fc08b9523073601bc43387df10d21a7c5e485ff12de4db443080190036005c023893d123200dc8008831247a186c7518633143e54cc31a86a9138e44f46d782db129517fe5bb824b08aa45aa011d36d022e548c125916b10c2006c00c8017127a246401b839b08aa2ddc4b787b124d23c9c1a090eb165638643e887dd0e661cdc39d8023143e36b40958ffd261a17d472d40239126008c42f881907f217fa70cd16b0036006400b8cf31c31092e125936c9ddf1f443ca4ee18e6e20a2768c01b0032005c1a083491e4e2e844a74df1905e4972125c24b24ba3b4400c801b002e092c92e8ee129c218d44e38ea32a66045ca918751067a)) (q (ReplayFast.packedGroup 6 0x2525f0c10f097d025e1da8e37247e34ba04ac097012a005a5e0c07908724ed22cbc5970f212e0e3478ad096fb232c5684a1f8f66177c40b49eba44e11b425949db8eda194c02a89eb052d274e566868f15cd271e3518ae8937f29544d9c2571a81258658a8d19117d25461a48a8c929f03e403e494d8ea629624a5c8870d7a21f24a0c65700a2359a08cc521023124f61118009136e0d7c0c88e6a9233229c77a84bb0c0d220e01d803d1445216e432830710d11fb61e08bc08f971da45f0477b8bce289a39bc3b9113a2112313c82d180d187e7738ad68b0f13bc3074447813a11fa20dc88d18b10f660958a46845b168430741178c1e184c2d09170808f03e4309403788262132011c6970f46212a00dc36306be064416d8fc8803301241944017822e548c01192ad043645ac1d787530082499c00c801b002e011c49e8919006e400412b8455242a0e2462f8825069a2ff421a88670e861a7c30f81b70fbe497458a8633114e143ca99863d26d9086e11680190036005c10d89b31f6a4db2116c1172a46008c95687530082499c689896e843701049338023255a045ca91801b0032005c10d9459129d086e1ec80190036005c11689c7022e548c01192ad0ea60104933893d123200dc10d886710d22f243ef839f04ae4e9c1c4824b104a0d341a590f7261a06dc25d8e6f116a180c4a8868f0d5d086e0209267083621943ef80190036005c11689c7127a246410d8c9f06fa125a10dc1172a4601049338023255a1d4c20d8bed10ca1f7c00d8019002e24f401b8467162a095c1cf8c8b12de1f441e983d9124a238411689c70906246492e84470e8634842c388271dea17a41c3851d022a01249298277043646922c3c1172a46008c95687530082499c00c801b002e271c69082570e8621943ef8bed008e24f448c8037200220a487b850f098654cc72989bf2aae2532223c9c7123200dc41287030e0226bc1c388ab016a41dc4a689bf0d6648f220dc3d90032006c00b822d138e045ca918023255a1d4c0209267127a246401b886303723e5c20d839f04ae2d4c0268435104a1c0445a83871156254405a90770d5d106e020846524cd0f66011804124ce006400d8017008e24f401b90010836219c4348bc907b21f7c34f88cd0d5a4db492e86330c824dd220dc04124ce008c95681172a461d4c00d8019002e24f401b825708ca119c21a88cc87b30104933801b0032005c49e803710ce21a45bb8bc90fa21f7c34f896f119a1aa44a0894c845b045ca918023255a1d4c02092670036006400b893d123200dc1cf8257086a08b4412834106920d341a58b531e4e253c3ef92cf21de0f6445588cd08ce042c1c443d98036005c00c822d0692253c1a08f27022e548c01192ad04ae1d4c0209267104a1d0c5a9850f0a3254cc92e86371c1e4b84a70422d822e548c01192ad0ea601049338257086a0e7c116801b0032005c49e8919006e20a49d38ffd0dee1c0c38084650fda0f64466841b115510d65f687dd0b661d1220dd25d00464ab408b952304ae0e7c1c3810721de18ec71a43d99ffa414478188cc84b320941a2834711563a9c46687df0e7d08b608b952300464ab43a9882304b208b42628c6284b3209c01192ad022e548c0608f2c845b045ca91804124ce008c956822d12de209c00d8019002e24f448c803704b221945f688690fa21f7c224839f1ffa382c466894f11563544707829b299e3c9a12cc1172a46008c956804124ce092e41388230ea62d4c43193a6845b01049338023255a045ca91809f8ea6344a020c091143e01042f68df08083006c00c8017022e548c02089610dee027c8bf882910c2008c9568919006e08b4a038f1b0dee1d4c1cf825716a60d341a58eeb17b216d425d84470fc108b600d8019002e045ca91804112c21bdc0488a1f013e45fc41483411e4e008c9568f370ea624f448c80370432087c11689c706922d4c4a787d104b2092c90e83f9084a446c426833f0f36216c4df42598036005c00c8349129e0d0479380911da2107490d422d8d1e41dcabd860309ba1c5c3f7885080834db402080190036005c1169219136501060488a1f0036005c00c894f045a26cc01192ad0082271c2f389df069245ac41488830dfe30a44b787b716fa10d48f2422d822e548c01192ad0032006c00b8041138e024450f85e7127a246401b868f20ee36bc425860303220b6c2c988bf045a253c1cf82571c920f647a092430b5e19da116c0190036005c02089c70122287c6d7907703221a3c42582db123224f42f386030b2623144ac8c4711ca2304384803707a63ef425e90f71a7a1eaa020c22d0082092e00d8019002e221c4df422d8036005c00c894f022e548c0488a1f00464ab449e8919006e37c40d7c39f04ae392422d845d06922dcc9ef87a0808306bc020404d84ae0e7c3a9873f104a0e1c1c181b50e021d147cb8ced021e04447378b2f009a3dba0d7c0910046006c00c80170f5e1f8c4ed8793135e1e4439885810b2e0914940846f1bf1010601192ad04ae045ca91809f22fe024450f875312de1bfca498bb70e8616d40d7804108de36541a0882f105217b492e404187f2008c08b801b0032005c020900122d61034793921d04864b5c86b90f106e60f4493c90d92a8649720d7c091143e006c00c8017127a246401b884f109a) (ReplayFast.packedGroup 6 0x22644e6864b105a2a6c5cc90d91c212e6644c876b108a0e3412b95450e6e4e6c5118a6e939b1754547882b15362a4c5458a91131228244e68f1702fa44e454c8a870d1e212c68890990f4e22fc7fd8e1128e61aa45cc4f178bce3c5a89cc82d07722a344d1877b15111ce64128739070d3d061118f41203d44de2f091318ede34c2896c6ff12bd35862db82fb1a4d02262f386770cea35840b180890ad144a64158a9b0d4644264168a8ca1fb18d437750f98eae383287bc6991be943be06880cea1d31a5c9528c98a1b734440118c4721261f6443350d98d3e440a86bd27321ab3464a6e8b309a8f11646a3505188ae219a653cca720ed3d06411882706b936b60f386f09a6b0d2445588a7119a3d0469a4cdf8c9a184c78480ea978f0e546d648159daa2f1a36bd54510290b9e2f782e6800b001436b4955904a41423f7c0290fdd158e144895482f70e9466f40f18dfe158a030c09100c1024e078809282df05bc049417582ea024a073c0e7012503ae075809281d303a4049410182f6024a065c0cb012502ce0598092803f007c080417f803e05fa00ec01d02fd048e00e8122a18329ac9298abea17f290c5238daf14a142de530868f14b942d65f98aa2a167074c3764fb18bce3ec2854c63515e542963528113193d42860cf81971acd42760689076a13755245844b7d96fa2aba18fc2b9063d42060b58d72a0db188c61c810f148140060cf819d06ed3f8611d82169b431a8c22a8aa0996353c46584d558d0a05c60b88092999f4464076837299632a2c8008e4896332b747b08ace937b17945e147ff8c7a26f22fdc823109617ec38c479f873e01348f990370226208c41290511962371c46643c5905a0f140f78fe11aaa4f620dfc0f7077e015c3cf81bf105a1ffc27f904f236a0dd20dfcda1077e194c66781bf163238c40914ead86821bdc1c8874f1d59417e0af8b30a0af0e5c2885049820a12fa821c46f096140e63078613250a13e48b850218eda17543258899108a17541e383bd20413be677c8af4a05f1db41e1899b11360cf432789db013a54ea810cd3925a24e12803c17d15e53fa61c98a489e3f29c422a8a849c9b29c41a0888c86330c64131488d9a7a2aa23c5d469288a29c20becc2502fa1e2c3b695270ed6015c446882d0ffe39326b7ca610d4629b2446d3e5111905f60be878b0ed61db4a938ac91562297437b903b1add2236a84918d111a401c6804eb799d228e26f4d03b14ed22363c5876b0eda549c5328ab9149620b469f8ad690af4634a424807a5de557a0bec857100e05f43c5876b111a46341a08de9234229ca446d0071a02215e78f88078f1605f4446880682fb20ac3c5876b02fa1db4a938857243249a47f448578f161dac55b817d9c9a3adc41692691c9605f2403c3b90866201c42b501595c6179c5645007984a542475b878b0ed61db4802882d1542297c4ef8a8ca00b208c2f68ab520762982800d35d15a13c7e726952714fa197c78f95270f161db4532839104ae0e0c22f899f15253936416878b0ed61db4a8494d32a121e2c3b69527204254243c5876d1c9a1e2c3b68eb70a2a1bdc81b8a611a0a2952726ca8d14ee2a847268a5e9fd32ae45398a8914b6393454e4eb7911a3adc2ea4cbb90b232ec3094fdf95ae187c2f68ae29f93026c04c87f098d729e44e1c12b14ed223e5338a5b2566297a3c5c88f18d62f3c44688591a4610dc91a91090f62549c4158cd513863adc309864f0c96194c7e4878a938746346f5882b105a01847ef488f98d62f3c4468859033e348c21b923522121f243d89527105620b466a8fe900c2223c23e95191f91223e635888d105648d4a9387c910b2348c7f4882d00c2270c4478ff99c9607d24e1cc6b0f622234884882b246a549c3e488591a463fa44168061179e10dc1fc8c0713853fa6309864f0c2e20fc329805521be00849c440cf819e024a4e1d18d10523c044e186f9155229347e78aca9fbf301c4144f019e0229f27ecc4730965152e2a58ad09f9320ac4168e4b1df221ba7e3d0e706e93c5e8c68d00861b0c6c1868818925f1aac78b872a854716bc1518905125e022c35490b69f2307bc44f84b69aa71d846a94f8d866a11c425a4f8194ce1e745324f6f89ee1cc27b5c1ef0cae1bd279ac7031052081c3a14f2d873a2cea447c88f27253c9e0e786d0900f10cc5e788072b620dca78bc54305ca0cfa787c33f103503b607680929e171b047854e7b8f5e39ea785c6c3002d3bc63258899276d03960998135016a0392773c7fd0ff61bd40e186ea9da31f943f380169d47475c7a844478136111a745ca79227a29d2735c7930b8a1e5a733c1cf002d337e2068cde9c6b3d341f84da18ca60efc07b815488fb1dc423e8a851c6a2bd223ec771077a20b456f8e671b422114529864f0caa346c2ea847c9ccf223c57a4e35911e19549db41c787ea0fbc0e3847e9c1f2ff45754df9a60a2b526f8c47708ea005a6f3cc071939376632592590c263c24077c0ef012536a66ce8c729327179c83b8603221a036c06a89929b2b3464426884f29ba1ea49174d6785760fd26a1c7df08c2219a4ffc9ff01ee48fc27c86149773227c5dc421b88e611c410d4d2f8e561ca412184ff00f933b687c89a4990721345744c6388da0fba62cc68f15a530a62368016812b0e8452940938126))) (q (q (ReplayFast.packedGroup 6 0x2fd48fa879b0bc244044c98f8104d6347c190833b22062c846d7868f0bce0094620882904ae0d2413b80a32411347e6b6889f23ba2f1e6d680169327227c19e89928253227c6f5879b02523e04905830d0c6217845e38d1f1fc52f1e094830d0c62178490588471bd632dc3748f8101c2468444f88330f36440c590802506ae365443284c9178d3656419879b03721aa44338bc799361f440588816973b1e946458b77203631c21abcdeb2afa2fd48fa919323824a2c57b4025a2062c840c0807d21ee17948da863d00490c36905884704d63e0407091a1106614bc0248773061a0c847a5430d9bd6227c3cd8d1f103104a644f879b067a0d5c0f381ed061a264c31889170251264e2f091bc8253112419e8847196e038444f88331bd62fd43cd852f00aa55f4433886916ee1f446608a2922464c3c05885df0bb2326c03e801717a61aa42358129173a45aa186c35703da079c4238cb701c2227c6f58bf523ea264c2ef85e10bb201f48a8863100aa005c16391b1122e0bccabe86e9178e28a457b830d082a45648e0430d9bd6211c65b86e92afa20cc5fa830d0162326c6ca8dc912f50c3619e879b061a45041494dc9908e32dc5fa84671b292f1e3ce8c8b0fa62ddc6388a25172e06e480d88d3176b1a546e44993867a211c65b889f10661e6c98788210fa202c43b78c9b0c6243748da89930dd50d5e19e889f06ae12cc25a8ba9071a46c437888c781c246841fc834122e6211c65b8bf523ea177c91391fd08be3c9442790cd06c23f5416c819317690d5e2248847196e03848d0889f106637ac5fa879b10d2219c5e487d11982448c3ce80b113da28a464d86a922d62f1c1fc8b9f2361038644f80e116422d540f7889f10661e6c1ab8f0b066a11c43f691ea86af1e6c44f81ef0d3e0384590864d1066211c65b835710ca1f4437a864d113e177c2f085d90ee6015c40c833b066a01f400b81cd1d010d5e4238cb7113e07bc34f8cad0fd903861ab869f024a1e6c42388c7193603842f0865722fe32dc264c5e70d1e47d4432886910b63f9c33a81b10b6213248c948c78d3e227c419879b108e024405886b90d6a32dc00b8335197220621abc1ef024a227c419879b108e30540708091196e02c41ab807b0676478c40c842b0fa22c748fe4357824a03840488847196e245c5fa86f10dde177c320807d236a231c97181810bca26f481691c081c318c44238deb17ea326c6d7868f0bce41dc4148603032202e41ab84e301c22bdc51288d9198947ae96a87eb0bc21dcc40c51dd8bb247aa77ed1dd23612e66aa2865905122e62400c32709151dde0f3889f1002177c4f5467988da05e41f844c980b21a5442781870cf219dc26485b10eee15a44f68efca3fb2a543ce8a92a3eb1e9c3d18af6a3db07940ab4993908e326c67586350c822c848d0868f0bce180c2718992a3d72224a9b51e58d921b1400b51e39032368c3f851db905a46d280acdeb23b6175480a91e30cbe20a28f1d1db0baa405476c91a1105a0ee48da89a319d218c28eec82d077246d44d1903b0c61476e76c864b1336014c7c091a111361e6c41691b51a7e18c43b585e11d0603fc2e48816a2031d24880920a9db320cc4238f531db2475e4158cb69db3211c7a991d70baa326c59091db2a8a18c43bd8ed8a3b72bdca5c8b76a3af211c4158cb719d63c5c96c506f876e48fc079906f0961264e5908af70f4a28944d289e9108e326c80a868f132647361a58f84a327464c57b87a92b25464e3d2879d2b1d09ae1358f8123260e7c7a951c98cae43ea8e0c79d0f5228a486a502d8d5a40b28dacad90f3a2b5a8c9d1c104d646d48c99545105a015c31881bf1642175464d868f2392472e32c83c4a3931754603860309c62bb28e0c26b1f020e448d84b2195961e74564463195761e7455c426b94d609ac1c88a8284d729ac8da9193073e3d4caa281bf0c622b3c4168abf164209ac9be51b5a36a29ac1cb8aaca36b3e048da8397154d46d67c0879d072e2aa28d8d3db14f9464e8c98f81073a4686526879d1495464e535839d14a1461644f923f096212bc0f6833b00f94606785887c838b46040e2801ca30303340e2817e9fb3079c7ec517fa38245f696a8f0aa2df2a645438b1b17aa29ba374cbed0fba1ba286bd4dd21ad45ae7fd8d948a77138c3ab88230e3a30fc114822b04463ad445b8c470b2a163c305853b01ba012a8afc03103b945661ca83411ff945163ee8b80a2731aa422c8868a2530d54426510983de227c3f650eb836a21a2841c72b048608ec6ec49cd967620945a943c7939a0f1c2ea8a8f2252420c415954524b5420e41683c70baa2a3c8949356939b27341e385d5151e20b4546882b1536335409549cd952227348418c230cb21d9c5cc5083951220b45468515078e2a2c2ea8a8f0bce312c51e43c79056420c53789cd078e295c41687cf151a2a240df8515147a4e6c1ce91f2a10727343af83c714ae095c841882d151a417451e8d3f0f9e2a2282ec65320b9420e5438cd521d50f1e8849139077a29bc1e383c3147a2a1c6849082a27344e444c8a90a27327343b388450c962a424e6c82b13993c5e325899b2a8a2e6602b83c4939b20b45468a9b139a2a44325889917321db44cd8289108a2a1c51e83bd1a1229ba5ccca5717322a4c4168a8d0dee40ec5444b999522) (ReplayFast.packedGroup 6 0x3bfc09383229b93095c1c48d95905e3c7a68fc82f14ed33e635e8a7a99d73c7c0954cb794aa095c51d8a71166a20ac4168f1f211629da5fac86117333c7c4334b498d2a2302590c07d0dd616743074b11863a4eb23f7ca731bd2295238ac1e7002d18e653b8f151d4918c61c8839d147516c652380dd158915ae12b8d368ac73fd438c430d9132192c422426b96360386423826b1ea616c40708cb70ad6468476c879d145227b41868631004a52c45fa84550c7246c482b8f81105a158a31cc5b10ad64684186893b0c6116c601294b1108e038465b826b1ea6175464d8455105a04ac8da456b908e09ac7a9856b113233aa2b5c84704d63d4c1868631024a1e6c4168ceb0ed6178432a8821108a13268d98dd481c3211c070826b861a0094a588deb17ea47d44238357196e024464d84c90ad63e04135920b2afa1c5431c8b210d1e179c6d78bb30c06181441482db188e01a4472895d12423ef425e87ef09d208047cb879d1dd616c43f046398c72211c2648357196e024464d830d0c6247d467585e1110e19243758b931e1646d41798b73232628ce2f686a5021a188a31cc4c90e2a37ac2b5920b108e55f41ab8cb70122326c186863117ea46844648b210ca218e2464c68f194d1c568fa807f0102020c8c94639908e0094a58856b04d60d5c65b830d0c621e6c67585e1110e2f548d8840d0dd61bd478581d30fd61234190881c8ad733ac18686310ede211c1ab8cb70122326c01294b10f3617844438d31102e3c2c3f49103002e2c8434785e7186e46c430280d1109e4e3c1fc847707de37841bb44c9908e0d5c65b8091193600944c194b086af0094a588833061a18c46f5884709921d24058876f0dd2326c7c0913913060d5a264c30d0c6233ac2f08025296237ac3cd884709923e04135920b0ad61ba41ab84590062219c24587d10e2915ae264920b108e09ac186863119d6178401294b11bd61e6c2088d11109e2c8434a818f0c92326c246832110361f44432873d0d3e142c34091830aa113262b580252962321c6f58bf523ea18e43a58af7144a33043d28b77191633cc22c84c9188e464c80d88d10b5e55843a344c9861a18c401294b10c721d2c57b8c8b19d6178434f8847082234444278b210d2a19243768c9b0d0a1324ab8463984ce37ac3748639004a52c46438bf523ea556c037914d117e464c48488018062200231cc025297115ae012839b29611326a408025236228944f494b117ea51c2186c8c9108e32dc264852f061a3d4c48b8025296237ac5fa957d0ad601fc22c803110ce51545bb92ef236233ac31c91a129024784590848709c6212430146399192211c65b830d1ea60094a58856b08b2219c97787a916ee0ec403786388ad70094a588847061a3d4c4648cb7190e14bc48b8deb228a55f42b5861b23ea464c02c8411109e1a5446985048ad723244238cb7099214bc1868f53122e0094a588deb17ea47d48da85151f7220a478192bf1e6a1d6c9718c711a8e339c6dc8b15017e23f4453856b09b2132a464c4c90a5e211c1868f53122e37ac41791b5118f14549868ce68eb71d0c182873c899313243ad48bb88b256923adc52f108e0c347a98917004a52c46f58bf5236a14542f685ef0be2326c04892bf2afa2e5c3a18cb7060a4bbc8a28d470f523a9c86a88cd0652104445d884f00960ec486b44c9908e132401294b1108e0c347a9852f122e0e6c4138deb23ea52e48a28c5b1ffa4224037914d2b2518e62978847061a3d4c48b8deb004a52c41d891452afa2fd48fa8a2915ee22fc86a94dd121211640eb88691466122a264c82f196d0c3618691da823b04749c2430d8a5e0094423830d1936024465b94b9108e024465b85d510d233ac34f934d27090c3628a8deb061a40dc7c0430d99d617b428a828918964682012c75b0c62211c0128f53061a231c31c91b50ca601548d084c9236234fc4648f81049e210a463c847004a3d4c8ed8847004a3d4c4cd8f810eb618c46f5903a8eb713248d88847004a3d4c18695450c9e20b48d0899b236a3e04135897289930c3442380251ea60ee426486310c9e31f2264c847004a3d4c186882d236a04a43cd8c39099217b48d08c9b20ba194c08e8b108993211c0128f53105a46d428a81291a950c3642380251ea60c341dc8b210baa326c2f3868f1bd62d22186c847004a3d4c8eb886119d646c442380251ea6132418685c79b56040a264c847004a2e647a9430d9f02211c0128f53202a2c8444d879b2342014c3ad86310ed6178460586552322205c72287f08253211c0128f53025232dc18685d519361a8c8ed430d908e00947a98deb19d64054325899b1f023ab477e4129908e0094070c82b1ea50096675879b004a04a42f0917d0f36227c09485e1108e264c0708053004a1a7c4198cb710ca1f4498788171fc60cd40588c9b09922c8432486f5282e07b400b807d0b8e380a094c631061a0cf4012869f0c62211c0948cb710d2112443287d1061a227c3cd930f0bbe1b8c8a884b3096a46c41c688c682531a7c42380910d7a326c67c91b4804b227c6f5879b108e04a40488d6d1936009431889171a3e477400b821b03ce3f6443e83f90fa236bc5cb8b2121fa46d268fc025122e211c07091a10c620c8419e8f8104d601247a54025908e04a40488c9b01c2468444f84831bd6)) (q (ReplayFast.packedGroup 6 0xa7c0ae905e89833a4456d42038b86133c398408f81222b8404886270806213c57884c115da211c4fa8395080626844f2884f0d2a17e48478595006a0d0c5b6836105b22314460890511b214dc41487bf0406023c26a84fd156e251459a94490092131c73649459d521df44a245378ce23acc0ff9412898f131c29b44c1812213045704f3d88923bc679e948c928b39b41f144c18c4e00d42018343211e213c811859515e21a544d088c1134227941ca90cd21e61302313c82b0c4d1efe16c92631fb5189e31f862708322bd43b68ef08c7f18fc313840310562bac6d78ad089431db425088448c7f18fc313809108060d0c1e985d5128a184c30780d106c2529c7c9838f0f7e2aba4a2c6271fd118fe31389450c7e02442ea8fe98c962bd2791c4ff215918fe4a2862710562bac57a864b0c7e1964568868f27612516313882b08321d9c9db908f0f361cac10c9161155e227457a46278c4e3c8c325894508060d0c44c91b5237a2a9c3af8845071a3fa28decf230c4e25148da8403068646f49e78a58a37b192c1a982890f1636928dacf230c4e192c201834313363c5c3188fe986c2034469c463186a618c41c98a389e47189c4a28403154a3c8c57691b51a3a0e44531876d20ba3fa28dac219045246f45314f23928a2a94313875f20ba20b45248ad508be26ea66cc08702c9189e2ea89450c4e3c8c5628ae3154633648da8dc9148d46d63af8c2299b3211c4fa8cd89e47189c4a283431e462a7c564875f158e308c4168a43180e0e4c69e8b6d1596086473d462786861bdc3138828928b2c6c4a2870901c21e6c8ea4945986e113c97a8189163616541a18f3b006a100c1c78b8d06c223144ac87ab128a341e2fe8d3c928b2c6c1a1844f1e7630dc2ca803525ea06241c78b8d118a25643d5948d0efa01a44a28489986e113c97a8189163616541a188290ce21a6a01acd07145a324c01a8a0d014e0294201844f091100d601a8a151a0e28b48da8b6d043246f45008229144a1d7c416905d143227f46298c92a37b266c3b683c3067a194c32795aaa36b20ac51a91bd1dee266c32991b4a37b3c5c8dac39313f9341e20183431a0e0344a0c4d0780ba0164040808300b601fc8da958f006a285484786130c2e13546838b6d0e2628843248ff09a0f184c1d689fd1a0e18ec508874b257d46d6847879b072a00d450a8b6d011e086426a84fd0e561d247f84035806a3362649c82b146900d62fc868f143a00d42ea8a2c806b100c1a180350bfa506201ac34308061a3c847879b10662874414803501ae0d9410c870d144a02c4649872c806b0d0c414908f010201fc02c803511d224040b2820d282500d61a18829137225d401a4fdb8e1a3f6a1ffc3a908060d0c1b080d11eca40246168c4f07fe27644f489e5007e14dc60289d48a6f1d7429b51b39f7a18228d8c24f1445468626980cea32710ac00b51918ea629b28c1c10107e945fe20c8a6d07562c1a8bec39f14d945ae0828ed2a283088c38e510584ae0e22880c6450162156a872d24f008505360a690e0a1af3d443688680a0af14742d685b30ce940ce37e910aa02b22cc46088eb115612f47de4fef831a064409a4b9d8f462e726aac2eb034201f20a6c235047e355403e411f9542053408f4fe78caa1cda6d0cda11831176e2ed84fb0ab5376e6ed8ac29f3b434404e84ce9f033e1c1e34f15a94a1edc8738729099e13ec278809d21a2302a20cc41915e91efe3b5889b276d1ade309860f01ea1efc911441994da10645608f151f0206fc529882d0d6d3e0620c8ac114da3c543aa8a851de21d7c9bb4f159e2a2b440be8b09113210642ea8aeb0d1e3e04542882d1f3a2bf43af93b69f3b4ff45684f81905a226420c8ac114da1d5456f86b70a2a294ca3a875f19a13c5620c8ac114da18fc32c86b714a53bfe39884f701253bf607586128d6f2b7c35b8ce915bd1d960f389ea88331dac20c454b8a9620a220cc655028e1cdc6118a8514a629b43b588991de21d94568841915f9302e3c987970b8a16020a6c6a31545051e3b588990bc23bf40a3807b0b42537a0a3cefd028e375432a876b113221142f095190dd605340f281eb1c8a3a0c00b84cd18162f9c2834efd9132178432a876b108a3754819814d0de93b6666a886e828f375432a876b113221142f08ed90c2a051c8194ed991321dac4168dd50caa21142f08ed91d06051c9284ed9a08202742e492649bab178444c876b0caa014c4168dd499d7218453b8ceb14f104360868109162d3a961fa83c69c0724742744de981d2033a6f0c45903ae49b26e4c4032265365607680ce968b2d1480c86850d12170c00b4b4582f22d1267cc09d241d32de2098f9d20512fd622b8eba977b44e469387d91fdd2e567a68c72966b038c004948a91ef23dc5d680f90876441247bcb3511ee2ef259ac61711ef13fcabf432386462a0c52a8a7b14e24864872432394aa32dc540875304ae28ec5388b35140a26144e489df14de0c8c53c8091150a3c7c5fa8435190e471c037902b07121f445fe810b0d3e258447b8a7c864729c412b8a05130a0c8c53b810f0bda18945198b94864729c4191869f19f22ff45424323950237240858107020a29c43a98257140a26144e48d9500de0e0c412834b0e862d4c28585b50c660c8c53a863514f50c8e815868f20ee) (q (ReplayFast.packedGroup 6 0x51222c7c0bb211e0b64201884f0b2a00ac01a83430cd90bd605d802b006a100c1a182f5211e213c2ca82d90b1e19b6158845f075636fc7ea90f48b1f189c2c789c10b7202c452345b98176423c16c8403109e165401580350a6e2d222c7c403068645cc33642f58e9202ec0158627006a100c1a189f1149e02c457382f514d21d8c3b78af9157a08ac1118f6d0dee20a463b8eb31cda240446094490d2a2c3a17ac627017602c4573803508060d0c11483a915f2036480487610d062af434988510b1e162417a85130d4e1f742dc42f58c4e02ec0588343080608a457c8ae7006a0ea406c90090d061a4c42887a3044a00ac4f8821d1eda22ac480944902be229c3b08abd00921d2479c8ea7162e523417a82768d0727c40158f6d0441131e44f85d90d061c1c31389f10b4a026c05d802b006a100c847884f0f36165416c80b115ce1a5473984c715fe43d47688229103a0cf453447078b4a02ec0158627006a100c847884f0b2a0b6405887070bf219b44e08a470a9e1a5487a88c1045214da336c0bb211e0b64201884f0b2a00ac01a8343075a036478c845f0cd91c1e05d908f05b2100c4278595005600d44238343217e0eb48b980d913b22b14739866c8d07176444f80bb04321a0c847879b102e1f942e580e10e0e438405d908f05b2100c4278595005600d44238343217e0eb48b9845f01b23c9478c46838c4e293c3418dc915991a0e3138a4f0bb2227c05d8219006a100c1a18d4f08be0e4c0ad948d03fe0b2c3e6870715f230b4534833d1836207c3f28aff0d0634d23e6ca4f0d3e1ad435d8ae719ba2b6a383c5d9113e15746d1872d067613fc5dc807c8abb2ee45f3446180521a5c7bf436583de08362ec8da3103e37043fa40bb806a100c427908f0b2a0d0c1b28029041a1c240c9846121ea02ec69e4461880634741ca83431e761304313845f160d02ee1a1840306ca213c0c9908f0b2a347401a85fd017611841678f3b07c606c4338816511ca24fc34d4461817617f40c98595005222cc46d855c841b0d0c2018365109e064c0148d1d041a17f405d84610abb0e4c07144618806213c8478595098200d41a188d511b623944599023059e3cec57e83e308c619c40b2420d8686100c1b2884f0326423c2ca80291a3a189c01a8829041a0eb406989f115f2419c8dd420d868620a484780e10eea100c1b2884f0326165401484c1006a11844f48afd21ea0b3c79d83e3016e1c0c38088ad116223ac46d8905041a36bc07144618806213c0c9908f0b2a00a401a83432046407c45988c511d6236c4828b3528921a3c0b48403109e423c1a185fd01ae20a40b281b10ab908362308463041a1f322aed48d25ea336410645378806213c34a908f0b2a00d41a185370ab9196e7ee948c8abb1efc414454f806a100c847884f0d2a1c1c66244c1811e024401a84030686423c427879b0b2a153c2ae87750f4a03842608945171a2db41b08dbf198a01a44ad896f0cb625e44f08daf13b125e61a18707158a17f406b8f7c8cb71e942ca80070cb61c1c2fe8ac492df023c847879b0a9e15743ba80e109820ffc4a2c88706a60e34727833d0ec6477440c87eb002e11cc4bc43ffa11e17e43d2840318de213c2ca803506862e345b683611b7e328c78c80d1198a1354754861311f219343838007007227041ff822e8e0f165401a840306861c1c29b88288983423c3cd854f0aba100c427808f0122189c1a189d30982221c1c68393149e07bc5aa888d9f1a3c2a2a7d08f0122189c2a7888d128a2bfc3d2896e89830d840689053098125be313803508060d0c225948d25ea0a8469a49458a9e423c3cd87e312dd22362a791d70806213c8478595006a0d0c1d38829171a36fc65b90f31a7a43d22a7d1d70806213c84785950f36023c4438091006a0d0c4c689d1154620a4446870715521e4c14d89450a9e0f724a2c3430806023c847879b23ae189c4468035109e16544c689d101222a8c414870715521e4442390b50d82133c8ec8ca28e0f1c1c3d28944911b1f8c44651d78122475c55185ed105e2a828ebc403109e423c2ca80910c4e00d41a191d713a60e9c6248b8d06c236fc16c85fd1e3223044ec8536a3af17e441780910c4e475c201884f211e165401a8343074e31245c68dbf05b23c6446085ed13ba14da8ebcae70bda2b6a8e0cd6d0fd21c543fa51bd95921a3c57151b5a0da417e37b8ad69e7b1fac78587e9236a005a58bc9f1135a2c5a69ac9f1135a2b9c754815f02c239b469a87a301e13bc6443887d237a086a260c4c115cd25be2258ef08abb0244313803508060d0c4b7855d01c22b944f689a915ee47044288b6d0d261a5411588c10a6e52122aec08f110e0244430862708060d0c3f187910aba3cf44178b852302417c34f86c125aa0cd41c684cf0db647ac1b0860f0782346c2d888290cea1bdc8eac68f1591417e3f18887170a46047ff8f8c92df023c443862708060d4c4b782191a3a417c8e0c39515fd25be047888712de11cc23880171e1646f68ee84a58bb21292843c4cd0b9925be0478887210e35b45c2887d0fd225bc8dac72b110e079ca2f5087811e221c35e86c11e161fac96a83350bc21b6c40c87490e62023c04884d5099e1e445728ad9157617b4843505f8fc61e4c4f18fe98ec6448a263c627135a27c401a948d25ea) (ReplayFast.packedGroup 6 0x13547f84403a94a1edc39490e70b3255fa1ffc0a3015214e21edcb09268a2f721d4c84d16ce17ec2038405206650c21d1d3f91e890bfe7cb825317b216d428e42cb876e3e42158ca9b000e2a1214dc3b517f1083610686950d262312106c84f109610443d388c483132f3403e40c588322bd40c48dab08fa2abc584820d081a031456885d51b5e2baa106caf5083206243b88655150a0ef444c8844831303144168d1b15be2bd420c828927ba2b020b2c0bb0e55031657a864b0832226425040bb846a08fc6ec40859e9a2d1201ad45d17cd001e201834306a6189c2608085160e001c536917f1f0e0ac41b08afd01a2031401a8c4f1daa294c56881ef0c9a301402b916b02a1001601588c512b2311c10e8eb501ae20a40028220806b189c2608085160e001c201834322fe0d8405d8a6d043a3ae415889f9005600d4847884f0b2a22cc87a89430a9e1a6c06b8460818b189c2608085160e001c201834322fe0d8405d8a6d043a3ae415889f9005600d4557908f109e16540c988b321ea250c2a783a90d361c141d140078982189c0428b0706a6099c062818902ca515c00341898982021457a4165898202143138b0706a64d3c260808508060d0c1b080d1041a294c06e8ad10c261304042818915fa100c1a18361041a294c06e8ad1017608643138b07053601543b1833d0526093c0b2420d898202140c48afd0ec6100c05d82190c4e2c1c1a1836105362b04068889f067a0314133802b006a07bc1e0910906ca0a442248bd3291a072c0ff82cb02a608bc326864111f62b4468d910d118906262608085080602ec10c862706860d840c480b7067a031401a822b0446083417f8a5307824424148844917fd0bfe1a180350c4e130405d8085018a088c2018361031202dc115820d04322c1c14d8ac1067a00ac09280550526093c51183830216116c1ed429b81a20cf44c9876f0f3645e452980dd15a2301432483fe83631354900418988060d0c1b080d1018a13040428627160e02ec01a83df2826112414d81ff05fe0b2c8848a53201203745688189041a06c44c98c050c921e6c1ffcafd197e48020d8c1ed0892442419e802b04322b0402a82990526128c22e81b115be18d41ed8afd24b22f9c17843db849e27e43ab8b0d17b1083613389f900561d2405887630ede2bac57e83db158106261b0910914a60374568900901a2099c4fc802b03122bac17a8ac1041a1d243b18afd07b7228c7b68c771651083617a833d20a606c456f4189913e0cf4058820d03120bd40d88adf0d6618d48e942f58c9243ea0d8ca53021e086402a91b105250626529889f067a08644c9912300aa0a4c12791750d721bbc0b2c63526362b7a062c4c1010a189c583840306a6213c9a78dbe810b03140b28403010a213c1a98e511dee163c1ff40c58806189c042884f04ce03148ec8dbe818b02148478403109e165405d82d9005600d41a188b30f7e23ac414818908c6113c4e885b9018a00241ed41898806213c05d948d25ea07fc33880c482cb189c042908f0806213c2ca80bb05b200ac01a834313e22aac227948d25ea07fc0c488c51166311c4ac894302ca20a475a848882cb0b64386877d0f550216313808513e20bd405d802b006a100c847884f05b216540b2845f291a07fc0d8822921ea1df41d4c0bb0056423c201884f0b2a0b6401a8c470686153c4148eb51e3106c68478403109e165405d82d9005600d4460862713e20d0c3df8537018a20a20b2c6270806211c1a1835307a606040c48dbf15e20f7c1c6889f03de112422240858806213c04283951b7d02168478403109e165405d82d9005600d41a188b311d6021477b82670f7e20a44f285b9018a00240ff83dd07c6118c0b240c58176423c16c8403109e165401a802b118a241446088f9116623ac1a1822f18de51240628165010e06c432d4085817600ac8478403109e165416c8035116623ac62382f506860d4c44f81ef0b1e1efc00388291c9e1fb4224948d25ea07fc06286711e3205940428eb485eb0bd477b826707522b844f285b88753189c847879b01760864058872b0cce0ea420182f5211e02ec3368aed0e2e131c5f88a48898f131c521466da11e03843ba86670752100c427859501760b640158035068617e41ca83611b7e22cc46288db120a2cd4263d08f0806213c2ca80bb05b200ac01a8343075a036478c43a98c4e2bc417ac0bb0c4e00d4201834305ea19b42638a4f043208a457c8f65159a0ea41b080d1180a2af480480d90d06336c428869320a62b9c56d87072b6e2bfa383c7af21c11a0e5668229044a27c401582211eda3c64829885115b6385c87a44c78c4e19b452783930cda189c527840306860d8406e900901b227c417a84c7017600ac01a8d4f08be52340ff82cb0d06214438388c11e3223e44558671045e1bec414470788060d0c01a86270176131c17a866d149e0364804836101ba2b346a7845f291a07fc165868310a203442c286930e0e23a486581648e0f27c401588f9115608bc25c870923d11a0e534833d13e2227c10c879b2246264c02a829322ea069434187a70e562be2341c02b116623043df88eb115620a42f981648cdb100c427858f072a0ffe6df8007868600d405d802b0806213c84785950f7e20a416c88c5120a0d842fe8f190b7219c400389d907fe))))) (q (q (q (ReplayFast.packedGroup 6 0xaac15c82b52af20dcc080814124f91df620e85210a46005c235901907de0ad4080413d8c8a18cc058813d0ab110ce5018045076e1fd43cd843318260dc40798bad0432482c6f581af8e362bb201dc7ed146e1fb401d80450efa211c02c8039024a02444fa8a91035e2b1c57089a1194d211e4448091076e10745d0846f108e375c0f1817f003a03a41b941af80b200e40d7477d876e1df20d7cae914d62b744d881ae908f1074821404d80b200e402647f5886647c48f347b780b22eec3db47ed906620c23e6cadd19222b3a3e5c46b07de0c2c25647b7a12e482201fc39f007d1e7611b80e88efb222c0f7888d18291c5e0e786d880e71aec35f8016807f0114531803d83de472201dc65113fd004632688811cea430ca40860f1bfa004421e403980e6277441689f100e6277438b803b13820e8401c877d13d200f401f879d0e8e27b23cec7af17a21e744e4477d807a00fc6a0403b807a00fc01d839507360e7c4e489d1138a011409a89e9122e2f6201dc03b007300e44e2403b807e00f46a089e900760e2451184550efa27222eac5e10ec2411201cc7530baa00f401c803f04ee1d1c5ec8745064227b44f487d10f5e206440e876113aa173c29c479d875a00f401c803b007e35044f48747026227b406e87630f5e276467b89d51eb61d44aba477d826a27422eac5d5113e279239dc763048210c45b145d58baa27c44e8807313ba00f401d8ce508aa1c5e41789f88e1b2ccc15d84428bab01cc78344c9908a132440f428391321ebcab988170bb2133c3c840738e1a279414189f1007600fc38b89d50baa01cc4ec4717807a00ec01f87510e86208c67345d5850627c401e803f1f5235044f442838e2e27942ea830d071a0a0ca40888313910a0e2ea830d071a34e40688039007604c44e040ff9132175469c864b0bc25464141819d01fe409a38bc03d007e1d2438b8bd913d11c5e38b875f13e11c5e41980b10e1b27842f68fb88e0f0d2c66b4683897a247447e84e90f3a15a2336c649201a184c37a807d01ea47422a7c171019d14de15d82b302ea05ac2ba807c8a6b02640e3451d912a397226dc76f2245131e4e38adc888b1a5c72c40a9821e0e1c1c4882703723272013c059004e3e2402740a380b2009c01c8b3080b311145008059145a136c50e85d51442192c0518a110ee21472051c4db143a016451685d514424e1426a84c71432028c05485150a69136e51084c714320164516882b146a1a8c26d864b0caa28546548a1089b7153c26d8a310a6e1a3c50a851d80b228b4222851d140114de02c8a2d0a9e11145008537142a14764cd830d141a0ef428e454f80b228b4222876d140114de29b84c714320164516882b146a310c0958a0508aa1cdc506453780b228b42228a0113fa0a24510451d940a136c518840d071e52fa26dc05902fa28b2263c0592039123e07c9378883330ec42643ff8f820df65c88c80814b17646e086ea80ff1dbc2f08d311e16342c3f48bc680bb0cf403f405980b2282402e8a11014a28d46bf8a09105e28642f6837d141a02441a48445140234f44148a290dee28943b494051e2a28142608a3086fb131c43c40a580b22824263845f255e0164504805d1422111450080a51639017629b8a19105e017451a41358ec6501202ec45f0ea2131c58e8e490e760ffa02cc05908920174506846f146a11ac2368017106620c402e8a0d088a280419e8b7714523b4451086bb0bb24c3c053cbb91ba101fe1e0917680b3016403f408390ee470203fc4c7010628644178a35255e01fc2228a0110ce029651087d11a15020e03f84c7088a280405380a509162834510854f13fa01440228657182e28140828b2a810333f43c8407f944228442228a0100ba283403f910913f901fe26384451402028c05280a9026a153c0688a19105e28d43a888670a721cec1c18341140a1074247405d898e556a02dc16f00f9016620c8a351afe20bc50c854f13fa136c51090c5146214742f684451402020c040807f00ba016402d866d2b1e1bdc4148a2106fa1dbc6268d988cdb111450087cb0ed22854394868f19e9196e3478c988b1f2d4491244db8bda111450089b90106020403f805d12ea016402d879b0b1e20941a0834b06fa0d34502862519ce146450888b103c223ec26d958e8b1f34045128083010201fc02e805900b61ebc69e95928a9f131c05180a518c1136e222805b09b510665108455141a131c2228a010106020403f805d00b2016c2a78a310b1e0fe420e884d140a1e6c1a0835f04321064ac787130e2e264c7f84419888a280439587310e921da420c458f88aa283444f858e8b73193492880f524b1163e1f88455141a131c2228a010146029419e9109095e27f41da8133026a28147a6810f01ba28648298a148a9f225c5f445378ea214541ff451d94221d446f744c794420e342228a01072a0e841cd8a0513fa28340f7833d113e44241658449247e177c2508a350947304437844a18bbe227c7c68f0b0de104a644f833d10ce21942248ba9230a12bc0f383f91da2213409484898ec62f7a23ec69f1b3d11162228a2d0ea6029c051839f1e95118606e8c20888b1114506847d140a1184aa2882d13fa0e444b98a1888fb1114506847d08c328443aa846088fb1dac7f38a2088c320b495f4445872e556c22a8c928833) (ReplayFast.packedGroup 6 0x445a0a6c82d00c2438411d80ab0e424a1427b81711a5d02ae055872880670b7441680610f5e438411f82c50066435c2bb807d029a03e411d854f02e20a54342414d905a018416e87af047e00cc86b8577058a43840a6807d105609147c0923d02e63c9c6b9423f85ba1ebc870882b047e090c16f823905d62cb48c18f8085bb20b43be82dd0fca435c3be82dd1da21f4441580c50f1e19fc0bc8d0d07ed19fe16e87d11056031458e83c685bb1df441680610efe0b7486b86810f224c8c33f8e2085bb1df416e929b105a018441580c50efe0f1c22f8f930daa554407a8c111f1d0b763da89e70f2646bc16e881d106a206a3bfc82d00c226bc94d81730d122d140d086d48efb20ac3be8ab715da3be48c7477d82fa20b44158ad915ae2b7473c877d0d3e55723bec82d10562b6464580c4878740bc4cd83c3067a1f9c32789da8dab185c309864f1f2519fe01090de829b053411f8235052a19fc03e80ef019d10ce39484ff09ee0e8c39588990c9620ac4168fc90c4e496430992a7033a10ca313c82b05d60b944d583ef08d6478a1d1cc0b0f263b441d1828b1d4507360e68ed08b7b49fc9c245678ebe155e5f38d2e8a9720ac0e3931d07dd15061449545028d141e3aa8b968953463466a83c71676189c52a449f8b961b62219c5bf0db21bba15ac2b5078b2cec53542b5871a2db467541cd8cb2015c44c882d02fa20ac3e881e5056a0734377432d94e2345c52c41cd9062196402b83c503ca031434f81cf039a07240a88c731db10ad60f288990cb20efca3a81570ffa073437942ab883a318a13dce391d5629920f1d14715f62b3c6048c1f0e39071632b8b3682a7253c8f4414180b200e428a879e815f0d2454b403f8ede154201dc03f007607bc32290fa807f24ec21980af04f600fa066c84f15e500fe1db803f06e102c64448f8c807f033403d8045007e354c123403f8432033401d8433008a0edc11d8213007e47bc317920b0d3e1914417814102a602c42ee8e4682a717742a8414189aa16842cc87971bd64b6c38e92ef10c904e60f1811b02a500fe1db8373042608ec01d882f03f600840668079015e00ec49d861b007e01141db8125028200741fa8139056a142c3f641398c8a186c0928883056a142c319813922f625c43d9938c8283191430d81250236318c2838632819b02bc01d8645076e0aac41784a9019a078c36a8e4502820dca066c4a9007602bc4178645076e03340a980f306e201f417282df046e12b43fa81cf02fe150436a40cd8952127c01d80af055620bc49d8645008a0edc08d86d51c8a16f409c855106f2071403e832d0346446427880cc838b0edc1bc80af00ee0b9416f81c5095a15061fa8f668953127c219803b015e0aac417893b0c8a01141db87ed0c66046c1b98371248a03cc09c821905be0bb412182e5038a155c90584ad07ea1354220848126aa37ac96d871d2955127e01d82ab105e191401f8045076e142c2908523093e07a403e83730f3a0dc224fc61b076e04943fa9119056a127c08d87cb002d127e0a980f309510cb65158246855700ec19681e900fa20bc0f180af0076186c01f8045076e04943b0833b055612bc24f86d5002e1fb423585078a160ad224fc5230fda0dc41768d8a85570cec3b0803f007624ec3a480af03c601141db81251006127c3fd82ab0fda1a7c36a85c306e20b7c3ca8deb0a0e0fbc89045078692382c2a542ab8ff61d8430d850b0a460ad400b856705564f12196c03b0c8a0edc28385210a4615043fa815702b2046c079801700fa0cb411b84ad096e200c9e145078e9202bc01d8645007e01141db8507105e18cc082837306e2491407982df05da0b940e284ad096e0fd422487fb070a1e4c1a491208a0f0edc34f882f01634b0c4b840af906602c41db80af0efe48fc01d86450efa223428387f5100a005c3e588090d3e0cd4256844901224b02404c88d247e0edc1b9932f0d09201636288048a0f00ec3228091015e1dfc91f877d111a24ec30d803f008a0edc092802103f64464283855110f2220c2eb8808911b046c36486329013005c9308335101212da441d20b224204f457a48798cf21f2c2eb80168efb024401d86450c3600fc02283b7024a20cc285852101621fd488c82b50cf21df23bfc0af0efd1fd6074804302a51dfe03d803b0c8a0edc41980b10bba1dfc20e86790f961df48f294c90aa11dfe2ee88330162024401d86450c3600fc02283b7024a1dfc0a987f50aa2142c29090e505691fd603c91871ed11dfe2ee883301620244322861b024a354c15a850b0aa21664a0042b580b200e49058cd1056a0d2458e8e0b08be04f47fe85b70012396a15aca931366295a09ec05900720d2458e8e0b08be39fc8448ffd0b6e396c04580c1017a24144148d4f07ca0b343bf40af9066024401d8045076e07a40f180b1056a04f428585210a46005c19a80af028203a488c920b19a21fd42ee91010b42498440d90d322411fd691f84a980fa08dc1b840af876e4e2c0f1803b106602c415a81e9008a0edc3178d5313ee02bc342413d81620ad40f18645076e04f419a87f50bba15642a881410b42208425483728feb07a449d83b7247e01f41b986450282155cac2844128011fb63228633026e0dca15ac1e30efa0ad409ed1e5002e175c09e42b5883a0edc235901907de)) (q (ReplayFast.packedGroup 6 0x2264019882b105a48fc2178feb164224f40f384a71b161b624acc82b006603148028ce9144e291a4a7c32d0c961db42de87370ed620ac019882d14be35bc52d900518711db63b683bd061916f6019882b018a20b42de863194b2297c74b8a608b7b051c1969481105a16f456b8631149516f60a3882b006603142de89ef153a3a5c55a45bd828e0cb432580471056031441680ad295e1f442de494594e6250e6748a3a8f171e2c5208a4b13de28e23c5c3411a022994318cd3f15710cb641580330c960314416860f09aa250c1968ad7154229dc4cd8d1514bd0cb6416882b018a00cc325861301a2250c31882891e2e0cb45534631905a20ac06280330c96184c06889431e9a18c4538878b129e28fa318c64b0c263d34416882b018a00cc0688943128a17b44cd8631130a28ec52a8955821e0e7412b838707120d2c1a6846708ca194c31246318bda18c24a7c10f129d18c63188341129e043c6808a4a929f0d0441580c506c20e1473f83f908920fc41e349458c9600cc4168aa314f23c5c4cd8631188a3b4c530494382fa24fc5fe84c70d46267441a8a78927f266456e883514ed24f6116807c925f2b7455f8d3f14a1247635192170e0f312c52343a9821e0e741c4403980721c1a02cc0590751083602c820c800b00e402c80048f7f01643df491980b243d2480c03900b2405229dc03900b214ea107c03900b2083a46dc0592551232601c80591191043601c80590219235602c8b9c91a700e402c906a919b00e402c8bbc918b016401c8d609187016401c90d48f3f00e402c879e918300e402c90da854700e402c82a2917f00e448c48b580b224f2110c05900720882459c03900b22c32458c03900b2258212cc05900720962456c059007251520c1c0590072060a455c03900b2416a2ffc0590bfd229e02c8b888fe7016401c87f28037016400d40198072016400c449780b2125a451c05928610b9e02c82e6911b00e402c8cfa91070164662487980b24a8a41fc0391cc920de02c8eae906b016401c9470902b00e4633469d80b21a72404c0592171201601c91a4900700e402c919a8feb00e483447ed80b200e446947d980720164849432980b200e419447cb80b200e4839479d80720164736451180b200e42884795807201643ec478f8072016475e477f80b248223bec059240d1dc602c803923ed1c9e01c80591ca51c8601c8eb28daf00e487f46d58072016473446ab8072016459c467f80b200e484f467980722552329c0591cdd166e02c901a8b0700e477a454f80723ad22a6c0391df5152e02c80391029151601c80591e71150e02c80391ce513be02c8f1887ef00e402c8e5a801f00e400743a3807222b2171c039114d0b7e01c88aa85bb00e459742c58072016458a42c18072016446642af80b200e469342958072016445a423f80720164461408b80720164045423980b222ca11ac059118901a602c8068842f0164460414d80b222fa08ec059188d03fe02c8ea6815701645a7406180b22d32019c82d00c220ac0198d39270a192c0559285293603fc08b82ef05da0b8c1f79385018a408418c94a302024dac8d3869f08d6141207fc82d00c200cc9c280ab250a192c69c882b018a047471d80ff2042051c7c98dbb0d0103fe0cc8f0924b20a2c06540ab806620b4030864b270a02ac3d78d591e1213fc73d81652106278c1d140ab905a018432580ab05121db418680ff077a27ca055c82d00c2192c9c280ab1bfa15040e6927e815720b40309385289e410432580531d0627cc7c980471ea202167688e22806720b403080330c9e02ac4158085179a0314307861309de03e4049807d1ba2153476b90d3078d02ae4168061006602ac0a68a7b0ee21b5c552882b018a20b456a8d091491053641680610066193c30980ab010a1f3c415817d1f0e0f1c3bf8ed102f2473c63940ab905a0184019864f179a20ac055814d1f0e0f1c9138613168a3d343b5905c829b20b403083c3010902ae41680610066193c0554085905a0184019864f010a02ac0198085105a0184327903900f6183c309928509de526c065911b055e08dc2a54085905a018401987cf200e03843b5864f207205f441580850dae55147c3916f029a0a5430741f381c2212a0a6c76b105a0184327882b013a175c22382630a8a40d40a6855109de0404157919d294505362eb851f0b92040440d82ed29450216019876b105a0184327903900ee01ec41580850676226c4cd80531f0e0f1c913867903e656d400b85d71b9e207a042c82d00c200cc3e7900701c2193c42683f9250e021430940ab877231f2019c2dd029a1f140a682dd21c208e41728033105a01840558721250a13dc0658613106e1aaa0a6c03305ba20b4030882b029a43840558721250a13fc27b807d22e205c40b9816d0c2608d441b883f0a8624bc2408dd6829b0b74019814d105a018411f928509fe13dc393811700fa20dc41f865302e205cc10b82959a4a435a10bc82b018a0f1c22f918d013a3d9c1608dd7042e1e2c5ff423f85ba00cc0a6882d00c220ac06286170c1e20dc41d883f0ca61cbc7c78f4d0d3e38243449059002e166c2c181cf038635540108c3109624fc20a6c82d00c2053411f8689250a166cacb423f905a018408b883b107e446411f95510c2e569c06590d71c3e1a0211fc4ff0e4e) (ReplayFast.packedGroup 6 0x2b1a012c025227a4ae2105c1bf07721dac44d882b018a354cac2923f00fa082c25881f5889204aa0e6c2df058106fe4158033105a02ec72580c510ca20ac019882d0176392c77c8ab7297a07d452483c3037d051e05d8a7a823f30e455a410394ee17b453c40bb823e040c6178fb5113a20b401980bb180e267c5e28856820720b401980bb180e051c0818267039a084402b832d0e6e0a24152875505061a3c1e28ad2854b2acc55a847914810a264a28a76850720b401981030422099c02b832d0176073412b8c0705122914520878b0a2a16f43af87450fa20a0a144c82d0066301c62042318d1e3102108c11f2a8a040c1338dd4839b040c1338147023e20b405d8ac314ea08c41a083911151040e0a3811f0176040c5678a7514ba11a40e64103828e047c41680330176301c0818ad314c236ac55a85150b8e1d9c61187068207051c08f80bb006620b40818dab14aa297c53590b71886551451c4103828e20ac41680c5020629dc3bd8a728207051c08f882d04222b7452f81030ece308c0178a448423084455f8a5b0d1e310c1448a40842320ac3bd80c4828f047c41680330176301c0a3821100ae0cb41de906d077a20ac08f81470422015c19682a5006620b45698ab3148a2b7452f868f073a01243aa8257079239e48ae83be87931a3c08f882d006602ec603882b018a19dc437815b0892117c58f83c6877b20ac05d811f028e084402b832d054a00cc4168c07018a131c48e83bc878b33a452343bd80ae0cb41de43bf905a00cc05d8c071cf60efa1dec82d00662b4c08f83b9017620ac1de87d1078a39e213ac27504ee0b4440243c5905a00cc569868f1566212c427879b07f21e4470e93652ae62b5a1dec68f023e02ec41580c5109e219c58e83f908920f1c9e480fd163d0cb68e5811e861b19dc33a8e0b114d084608f899b023e051c41d865900aa0ee444e833d10860a6410893b904ca21c48a842a58176047c0a38033105a301c118936308d22b249a383c6846302ec08f882d0066301c02b91cb0549051e1dc89a2823f20ac06280bb0066047c54f882d1bb62ff208fc11f017600cc41580c5105a0c3422a8cd51542051c22a8c07083608c47264147a16a051c5388c430a8228fa0a3c11f0caa22643b58147077a2112186c11f0caa20ac416830d0fa222643b585e10a821322186c8670189059616e811c823f0594416882b018a047c1968257061a2acc54e8a4108aa0ea2196c82d006620ac31880c4861b20b405d8033180e0594152882b018a0c34569817d15ba1a3c19683bf967a2b5a196c82d006620ac0628aa108aa1d7c43387d1050639e2186cce9147e3a5c52342a594862b0c6748ab0823f05944168033017620ac06282a5023e20ac062845500660f6405d882d0066301c41580c51d2e33a455a42b589c62da438c82d911450a960b2882d006602ec41580c5158629145508ab3054a2b5c9b1893f244218e41e342a595a62b0c60384e302fa191c56e41658512196405d8165077e226442280331056031441682a508aa36845508a9d19522a7a152c82d10560314019817d054a0ad4550812b15450ad6416882b018a00cc15a875f0e92219c3ef87dd061a26645698ac315ae1bdc79b957b22720b14688814c861b20b441580c500660ad43af812b15c627bc55a42e5855e047215aca5f025629820b2c82d006602ec41580c502fa059415282b5061a0b94635430da37a2ec2172c341180e340215ac45515422a9c52c89ef15390a9656e909b02562ba20b2c89902fa015c32c80bb006620ac3af8845071a05945b08b631cf61cac3cd82b519aa0a948c683c4856b07ac0be8659017600cc415882d056a05446d491d3088e1c5a15ac021105a21ac04c8db1252d0a9674581cd8c7e0f1a0b2c65911321d7c422838d105605f405d89e302ca1e6c3e181cd1aaa367467183f5231a0a941e241658ebe226405d872902ca0b94a6f82450bbe008428041cd93c6086432c88990ebe21141c6817d00ae00cc41580c5105a2f9c3e281eb048a05440919297078e463466a82b482cb22643af8bdf13c61964422838d02fa02ec4158729103214040e68021048a0bac3138ce3231a12a41e240bb8c960cb43af80bb006a16e4394828b09ee3bf205dc4330ace0cb43af830d071a1f3c44c864b006620ac4168055079205945f38613017606840ce86f523a6176440686d9052636341278cd5198510ce2b3832d0f9e192c019882d1e2e266c2198a77147629cc8028ce8886720b419685671e2e192c4cd84330eda1d7c186838d25611db652f8a55137628e239bc92f14d510ce325899b1056031422f83c70866159c19687cf105a1cdc53f86ff0fdd1cde325899b1e2e0cb43af830d071a1f3c4168737156629044b98a5a8e6f192c4cd882b018a117c1e384330892226478b832d0ebe0c341c687cf006620b42de8a4514be012412b875504ea09dc10c83211a72433c5b145bda00a145475b8d3f206e1bfc52644338ace0cb43af803305061ebc73d89e30865159e196864b008e159a196c32d0eda2264a4080330c9616f439b83b90e921dac4a78257127a4f241b882192b1a2564520839d04e60c8425784b70892070472490f11d492566196876d0b7a0ee449e83710432253c12b864b0e6e1dac3a49481105a25645228049073a09d249ec64b008e))) (q (q (ReplayFast.packedGroup 6 0xcec44e8059113e17642ef8017247e01f40f3906f094205ac5a049e5866a01cc1138ab5067a2984190802515ce27847cc8a4704ae229a4aac7a70299089e19e8a61066a0cec4f0889f0bc2089c039863d0de607b40f38d1300fa005c57285710a461732113c02515ce227402c89e1007612841e98a470bc20cf4530889f133a2b4c11388170ec22b8ca2d8954844f0094573803b148e2b4c19e8a61067622741a98483133a1e6c425884d032a279403e8dd117ce16145728ae31012089c8a349e58bc207b45dc82f50d3e379a4f0c02515ce278419e875314c127863a4889f004a2b9c40f8c751aba48fc55a82cb0eba015449f8a6093bb22742338869036e219c3e881a500b239fc1c48a8f049e27844ee801708d60ae4a9c49e196ee2b921decc3f0779277644e846710d202740db80591cfe2a3c20e838910ce1f4444f825714c20cf4908863f138f07b46e8427d84fa077244ed26915d11286547802515ce22741a4908880b3271c5708059158a009457383a10941276e5d7850093b30dbc30949d183de19347f58f568e77009457383b1094352045234129894248fa02ccae1138e0e340128ae707360e841cf8aa3148e298401d81ef156a484439d923f15c6177c250875715d6298419e8ae1113e274454789c706a60e344ce81291a16207455a879b12ae0162094c7d1025127460128ae713a2271c57089d9004a2b9c1cd8aa303de107490849d9804a2b9c1cf8a6093ab03dc42683f9268527461d08a4693931bdc37488c2938f0094573839514f10d6e38d835b109924360038a8e914b0cf47c843a3ab0a537a134c1110ca5062e509834b0705049e4d18ad2816b0644404407587f60d0c1e9802515ce0e9c03a844b0316253c62483611a6e22947868485002609a405a81271219062e547800715d2009457383a706860fec1b08c49133a2b84449806b15ca385c69b88a500ea50f40fe811103164cd41d188f2921b0454193890d11c527161008f8493831d2c57149b38d2e26cc61b8a789373164c30149b3804a2b9c34b8483105e2bac4d9884b15c61e6c2c9860317a2209c5308c19274d214e34b8c990b26214a4d9c6972a05268e4178aea8e1f137438780391051267e571809115f9266e0dc8c9e930f2f0c87482e492f32b3c61b8a9e92eb1a7c7038e4a92e7183c30984f901de01f24b8c751199525be39882191eed259e26c87188b1f32142c790608e473fcc56645bd8e4632ba000c00b000216f24b0c84b109e344416d8593123125664ac86930d1e26540a64959933a2b1434b814c929f114c13e8486835712140d5848c8f7f2b1434c8697133a20a43df884c928b0eb406e8cb510720d9c1a282dd0826047249fc5d90bbe227c8a8923f173e07040f68bd312cd24f62398b848a7f374476888171fc614fc03e85710b991f663ec811d029a219c46288ef18a124be62c8ac2923b095c67248a9882251fa453c3b31d9d22765238a8f0742314c22f83492196234a44dc887066a1fe48c04899867627aa43cc341201521d6045890e90e3178496a8f0b2205215e1e08dd290170cf4ad44251a2ca094409e44ad895a202c258484589c643e2421c74b229a3b945b345a9913e1d8c19e85a9224520ee5ca86129067519c282482d8be20182415c40d186e21343e7869505491fbea7891268f9f44e47fd82ae8f1729fc06e8a4c870b02d41c2476d8572500a3b5c0170bb21aec7cc401f803e010a18cc26104c60c6418d8e408ecf00b401486088b7b16f42744185816e06140b14765880e150a0fcc19d03f105d60ba83f08ebf076c11f88f281bf1aa443740d781ae037c0b24737a926194a38bc47310e91c1e7b688788da32c1c5608a5314da095c92945258a4a358a007c825068a0d1c38e800f2ad519e61d58fec8cef099410a8fac8cb308d44874655881a0d9c81480d1197e1c72327c64f15d6009457383af08b221a40db91048c9f2bac7078c870fd9192e462848a8c8f4c9c8c0463fa61e17642ef8765002d18e616e82a48c63027404c86d08c53179c8764627949e34a46748abc8adf209c2b745c7930e3202293c09b0132149c01082648b7b01a44904567839e467a2a0cbcf10b914060498612899346ac06744c781ee4d0a254c0f727990fb627f83ec88f30094582444781f24fa403e443397de1ca20d1c0f50345106e8548adc87db1f0c39643d9844a104c86643c9936a1f4c4d443c584660a6a1e1d11b20310efe2c883b8877b0b5c1dcc19509dd0e4657f839514fd0cb6583928d15f90a963d287a302390a26727926f14d1084611d9010841720941cf804d0cf2371c16040bba61a1892019cbd104822f9c80086f0804b20ac41680330176392c0128fc3018905f674b8aa4828f2ff45504025804a20b405d8ad4804b20ac01981470bda03147818025068220b405d8e4b07da20cc0be8bab0226044442d82c1037f3d1c16f417d804a0d040a385ed02fa340405d882b105a00cc72585ed15da1f3c55b85150c5105f64158033105a02ec7fc80bb0066051c2f6882b105a392caa28df8804b00940a3c03301762b82012c147105600cc41680bb1c9603140be802510c905f605d9006804b02ec019817d037e0ee463e864f13ea328410587d1037e0ee463e864f113620ac1b88025042244f43cd84db050756343c94211837e0ee463e864f0176) (ReplayFast.packedGroup 6 0x23461b8b1b05a7064c2ca82d909dd047e2d88ad305a62ad434f8059023e52f424f8a4685a702ac53c8341004a2b9c02c8aa30736221c78585b115a6167c16985e12262298412b87531a6e288c547932715ca1bfc30e882881570094573805915460e6c785859f05a649a4574824d0d7a2b14012805915ce1b0c78585b115a6167c169869f133a2a3c9938ae50cda2ad43a88d4d0a2a1bfc7bd8ccb0e861f54055466d910e1784806866d2236356a35ecf0b05e616c4569869f133a3d8464f8113092e0d2c134424d8896093235bc73b14f119a635b80ea8c032064370881a849b0d241fe8d371c860f74127824c8b631af45758059181a2a8a2cfc69f089221ec730449f8022301a1dec5e10ec2207a169cebf10ee2baa0e7d219151e01d49348a78818f5594605405980b2009457380c714f2267444f82d30f361fdc0e78ae9093e167c3788bb9077a37445f38ae515c637ac426871b1a3233bc90083b906aa41f22cfc0590d3e167c57587eb1e15167e65c8058839f1fdc3fc889f0f8e2f3c5c881ed09661bc418e81cf0b96005a24fcccd05a50ef6169802515ce07b45f389c085a70ef41698ab50bc2227c7b58c2515d2264c53080590c02167c43882f52206079c24f459f948e031c53c85b10b3d18061698ab50bc2227c02c87d10c7a268c6bd86ea8b3f00945738ac5018e29e41d580590fa226745698c072aa6324461386970d3204241108944877b0b4c55a899302ce2982169c2d307790df644f866906f90ef60128ae715c61d5c02c87d1077a2bac432886703721d5c37b918f29ba1ba43f643bd80b21f8c1de42d3804a2b9c3a882d289130cf424444a79cfe432c083806085a70b4c1dec3bd15c912761a09088877b1bfc02c87d119962edc39e8ad30a26268c4328867061f06e418187ec85a7227c02c87d1018e29e44e787e31da22ba457581e710ca1a7c00382d3151d01660638a79061e127457484a700b20ef457287af000e180454745978bc21d8440b43bd877a0c3c25380590b52298424e8ae9113e031c53c802515ce001c547809f15d621f48c092d50dc60b0a1dec30f113e129c02c8be703da12cc44d8aeb101a52543784059893a2ba4571859700b22ad42cf83bd15c9167e0638a79093a2ba41878ae3000e2a3c253859f0c030fbc6be85378a6e1e422cfc0c714f20c3c24e8ae90b2e016455a84a72046227c4ce879b1ba2213442581ed09660cf453082291d8e3b741dc40598b2e129c24e8ae900b2227c18780c714f217846858a610452001ca378a8f15ca167c30084b3064241923acc05b0f2118062f0889f03da079c6e880171fc601f42b88e228b3f227c19a82c3138e4c3a2cbc02515ce1d5c3ac8ab51a162982253c49d15d2031c53c84a70bbe489c48644a787f2129c3cd849d1905129e1fc849d15d2016444f830f018e29e44ce8817103a1d2419e84a7066a29848c08aeb109e001c54786f1244e213434f80730b0a2b4c2cb8ae30452408c87983671b961c7430084ee8b2f21a43a4899d0ec22ad408f8d4d1ef62fb428a88230be206d407f8742893b12742cb889f061e009457380c714f2217c3cd87b1179e2b940f686f909660cf48388a608b2f227c0128ae7018e29e41fc842317222a3c2ef87c7103a0cf47648a608a6f0fc402dc2b9056614dc00b8571221e016a248c59f0b2d0c3e0128ae7018e29e41ca80c714f21244574830f0bb21304486430f913e0094573830f15d611240638a7910ce21a434f86f106823ff45958dc703de37ec469449193ba0c3c5759091112e112424884a293bb42442ef8b90898311ac614449d985e2b8a187c30f08de11cc2388f0b151e005c24e888b0bb2477440f904b145d12760638a7909822ba2187c49d061e031c53c85d91026203400b91b708da2434574449d893a0c3c78592e115d51b9e90c8ae8893b126c24e86f0818f227c44e8059004a2b9c0638aeb0dce29843a9825713ba278434f86bd1e162b4c3f5833513ca0b2c5238c451b79278643e8b850fa22edc57249dd889211bc7248a8e877b1be41de4911913e17642ef8017247e35b4238833528411b9e44f80c715d601fc55a833d113a00945738751026a2b8c37b83bd0fc61b9c4f285d90436089a1dec02515ce2b8c63b899d15ca03840f98c6f077a451a373c02515ce227444f80c715d601fc55a8751026a2b8c37b83b5067a1f8c98789e51e55059e012875315cd031e44f802515ce031c3e88867163a1124547841d044e29843a9889f018e1f444338449163a2a3c20e822714c2219434f81670943079c169c7770de1089e19e83b5095d059e7688166818f277444f889d00b200945738353090626744f0822713ca0b2c52384a107a6031c2e785e1156a015449f8a6100923b2c29c850b05a61e6c31f82c303a61b9c3718133020a18cc62242d3909621342c8819510120b5c16940c7913a01644f089e5059612841e98a4709064c3c3cd884b109a031c5718d570f5e29840b3cd1315c9031e0ca8353133a2d9c10c82d71012105c84a89111046209437e86fb11ca0b740b3810728da031a169c2d31c5d27961fc923f109a177c3cd930e844f0094573889d00b22674190833d14c2089c55a89e713ca2b4c4f48a4713a2301c08f92170f3d27a60128ae7024a38bc08784a1043244bc20e946c93cf0cf41138057066a)) (q (ReplayFast.packedGroup 6 0x16ec439928080b7009408881b502461b9c3f187af1b6e1e4402d882f018e3d6c39887610ec6015c1f983f106d2109c1b790630a6e1972063c111036a048c17386e70fc61ebc6db879100b60244a738599018e0fc407383f9019e0414066811105ce20bc048800513ea2b547ae85ed19ce2ada0dac6e70fc61ebc6db879100b6024423788891fd22e845c283f30405048e08882e70e7620bc384809110c21dd491d81231a3627d49ad8af3158e2a944b086028247009437387e30f5e04446db879100b60b9c4178cf70b0e1994439860f07e220ec2cc911a8223048c124873b105e1f8c3d787910dce024415e87610ec646bc08890d10e6216649b281b5170a22247f192df089238cc03e8e3721c629244dd8a7a836b1f8c3d7879101221b9c3ac82bc822300943f187af0f22024437382bd0ec246bc091882f0cca027418a830b25aa133c0da8af30222532a15ec7af0579048e3f187af0f221b9c04881230ec20af63958f9d1eb5048e3f187af0f221b9c8d7896b0fc61ebc3c891af049220bc373876300ae1d645c2888925aa24f47f192df103a434415e849b0e62048c0ab93650c1a053a3acc7632a25092641787e30f5e1e4437380910b8618c426782488e77009457846e78f5e4eba370cdeb0f06299c57b907114fd1af63ac87928d6f039c06746b18fc20a544b24647910e191a357c8870de119b676889ae8cd31fac00b464f8c06181406d88aa898f0094263921c8c3b02440024213842627ea17ec2fd0e8d17f62608fb28bc72c4c30745cf8b9a005a249d11b0925157e014802b06cd0f1e1e38a96818b031458341658aca157c0b2459f8cd2184a2c7d115038d0e9e1d3908c8a6f39046a887af0b6214da2c3c7af0f2633dc3c891af2501127e32983471dbd12462c98836870b02e41c24305919e0abc7ba8305071104f65e48349027a00241fb448f9c060b1223ac82320f10d6642e83f919450b9e3f1887f0f62163a169c7390c4906d63f1887f10fa20746c584910bc505de1a382de800b00145704167883a0ddc1b983b5048d04ce3d28922824f1e9445741118c1e27d2055c2e7105101d60eb810b025d01660da899a80830d643034005800a29e444e80591546001453c807508aa0094573839b008217e44ce8d1110ce2ff45e480ab081e044430d8d4921d2127c3ec83052115044602c8aa3004a2b9c02085f90736001453c807508aa3444055840f17922ff4430899d15a6193c4d9811d029a251c48486af010e2002055c487109a1214427914d12b21b5a03ac075156a02ac2e78127004a2b9c020899d0bca1454a8e87510f3e3cd462585330a72044426b804b05c622e2055c075156a2bac443802515ce0104055899d13462b4c4488ce70a2a1d443cf930d14c21bdc0198ae280eb2bac44380410bc2268c56988910a5e0094573805915460e6c02080ab133a1bac378865703a6291c6fd89a7194a035431290b10266146439c8c8d069600e4171894911721ac402782570151001602c8aa300ea2a3c3738059154610341a0802515ce0e6c02085f9186e213434c8697011a33242fe82d9000a1efa020c05915460094573899d158a161c0208a7902ce2ba420690cd068230dc42682d306c1059e0208a79158a161c0b38aeb00b22a8c861888107f201d4547914926fd0106562816724d201045718177156a0094573899d08ea2a3c4d18ad30a2a1e7c530876304820fb42478b6288eb2b142c3926915d20164551899d07fa2ecc225859e80832ba4562858702ce2bac44380ab00b22a8c4ce870900822a3c1fe8bb322ae167c64d8449287101060128ae702ee2ad43ab816715d6221c0558059154626744d18ad30dee463c28a87d11a8202ec43e82e708ee11d42d280408b632efc88d458780b22a8c0128ae7074e1ada1abc63524b10c26157830906510a36096875109d5073e459874282cf01645518167039e2ba20b3c02515ce05dc55a875100b22a8c0128ae7158a05dc55a839b0b0e0a3422a806f133a22b453c88670fa216c40b3884b0f36103c1fc8bc90c3a2b8c1ab87a7023a085c336905306ee2b4c10c8d490da60abc01c8dc68cdb03e403e8e250bbe024c2ba8b130b4518763cd8059004a2674384861d01f201f45e8858514c2344c48c461d86ee0dcc120945082cf0164551840f07f22b140bb8ab5133a0ee446d85850b2201f407c905306ee2b4c7c5802515ce1d5c0b38ae3048229822d8c02515ce0164551845507362674427859f8b624534426428d804a2b9c02c8aa308aa0e6c4ce8a8f051a0d241fe8f3b0b61161e02c8aa30b3e0ff42c38a8e8b3f167c163802515ce01645518455073626742d8c06f268213ba2c3c02515ce0164551886102ee2ad42c38ac48b3f00945738059154621840bb8ab5158a0a34427858787f2103453c858715c61d5c1ab89af056626aa2c3c07717ce090c5e8921c851b01645518bb3151d05de56280ab00b22a8c0128ae7133a0e6c1468ae902ee2bac60c88ad18b6219c53c8ae50fa20164055828d15d217843248aa3023e1bb40e9848707fa2a3c8508e2482ef02ac0bb43bf8b0e25ca1abcae300b22a8c84c802515ce2b8c4ce8ae506ae07cc63783bf1c19127e569899d112234444c3411f8b0e1402055c059154602ac6068aea8157009457380ab14f20164551839b133a047c57486bd22c2) (q (ReplayFast.packedGroup 6 0x1405d84b90e7607c456a85ed15e61a543498aed13421bdc414812314c63cdc01c821682471f8c02d80a70206048c41780bb0e76539c3c8809109a22bb4002874b15aa17b437b88290aea15ec010820d04062b542418c8906821af46f8952b14f5083656a86f7156e14542b742038ede20f20f8caf315da024400288610eea1d2c37b884f0822103c5fb884b041a1e9c4b18217073600e40f840bb804a029c57880bb0122001402d80a7070220bc09187e304062b545b98a7b15e6024400285ed10c21dd434a869315da023c81189a10e961bdc80f8db7042e047405982df12ba02c2101c0bb014e0e040818af3186e29ea05dc05b014e0e04081882f02461f8c101873b017603dc49d912b122e086430b8aed09aa2dfa05dc091000a029c02d8103105e1cec56a85ed15da2684524874b0dee0ec44148b791466043c1a680bb06961464329806108a20e22124c5690cf5080e0128af101220014430877524162fdc1018ad50bda2dcc57986950d262bb453186f7075e3cdc414820d042e258c058824906a202cc6db8a9081631464058955284930b7c33f8f97010e1f82101caf3004a120c42783f9040609246db80932849092624194ca84070a0c26341f18e9620a4286872104b636246a085b50fc106660748d9a811f2a440478a7a82470244002805b014e0e04081879b024620bc0a88a9915ba17b40634151a2ae2a420a2c8291eda2cec2fa82dd11e9048e09180a71ba21ecc3cd83810206016c0488af30906212c8cc89f515da03e437b874b1e921c6a091c0a70e75040e081805b014e02440028aed154a20bc56a85ed0dee048caa58a7a82471f8c4d7846f1c82016c5d081670d7a06646e8410380b6029c0488005105e2b5457681b51521031e9a38afa81631d6c3f040a780b61f8c0488005105e029c058864703e21f8c02d8887014e031c0588647230205140918a9908960e6c081856b0bc244c453541238246051601287e300b6221c05380c70162191c8c08a970896040c89b930082471f8c02d882f0162191c3ba888723020bcc048800510c20e6c1268989151a2a4c2f686f70e96080c2f0913114ae095c5a98f371a8216d43f0820d12c5031e443806a81630094417805b012200140588df1028a1f8c02d8887014e11240588df100d6040c2f080c70e921d2c40f8afb15262a9c190839b1c85031e3f1805b110e029c22480b11be201ac08185e1105e0244002812313122a645468a87152617b41cd86f700de20a41a5834d018e212c82a879b0f4e047440b82dd0ede146452b930d1239031e22480b11be2029c0918887105e2a340358a9900b6040c04880050d1e09845458649018d048e02d8887014e11240588df100d6040c2f0882f0122054456e895102464e9c4978a5f0387440c8988f0a82a3016c44380a7089202c46f8806b020620bc04880050bda05441248261018e1924a1f868f087d031e0128091000a17b42f08449110e1bd437590270386497c34f8f0b033a44c493583d10f363f7c06390c706f109862f088870cae1bd437581eb1e1637449354249812200142f6805b014e4d1c55341518692527c1a48bb31a022bea081c82f0205048e9d28adc82070094048800510c205440a28123122e092410185ed1a362b745469481000e040a124c82520be1bdc4d28b730e0d080e10188c718ca2a22101c95110510546048800502a20e6c0f8ca87154e2a840dac3491a0505460128091000a05160578adb1a062be2091c123027f009491d82811555048e09188270bda2b745468aa107fa213c33883de8247048c4d2861f15262b5c35083490e0d048e37b8829198625441a4837f19ce2a22090c025065e2b6a058c025014e1f8c443882f00b6026c36085d9207a1bac37880b1024207c433191d100f2185c8f48f93210d04863f188870d82029c81e81eb027e05147128dd11c461af42bd80ce8163026c32b812103e255c48e890a1019e15ec28f85cc814f221c058847310f6086c05385d90dd62ee429f4111804a02bc6808af881cf2a4c5258f3114c9031e8c68d011839029e01280c70162086c2ec87e3110e21ec02d8773014e205a066c0250221031e058821b0bb221ec19e80a723b902c602d88871f6a1f8c4178091000a2e1432391810d3e3ffc36086c3066a02c425980c70f321e4471182b70f3610c4867819b231a033426a8f71004a2b6c5408d0515f1033601288610c2e346c06683cf007a14ac26980cf020a039a088cabd159a30cc57c40e79052188c82f40cd910e0f0403f81210a564682063c8870fc646045c28fff01620cd425986c10d3e191c02d882f0122218426780cd1ba21ecc3c68431219e16047e5918d0c2e00841308d1b078201fc06340cd804a0cd4361869f110e218496a8819269217844888773231a183c1e08d1b018f46d4414405b8fc602443d786e70f22016c44380c71fd203345c291810b861b0c96a84cf12223602066c7e300b6031c3d7887b1de1031e02d88870fc61ebc3c886e701224a042ec84cf018e54a400b8477140d031e012805b110e1f8c3d786e7250217643c880910bbe1604417859710c2191c43e806b0d3e1b8c36d86c3057a178c43587631a36015c0638adb160a2b344e98c910c4e03440a840c790c2346c96594d3187250ca02dc111036a1b9c15c87e30f5e1e4402d8477002e) (ReplayFast.packedGroup 6 0x1872228c8b909fe1cec44f88b50f36240448180c5125e47743618451002e1c943f58818925f227c19d833500fa3c2c6154451913e47743618451002e3cf4259887d0dc64b52481c283062a21844858903121b227c4058763067a3fa402a91e306360a4a485c86109fe227c392890b067a3fa433091e3063a36ca485c315120756641bf49018e7622e427f83ff08f223d6913923f11b7225c1e348cf8bda33a245cc73b0f3622e245ac73b0f3622d445ccb7508e522d67d4873a915f39c413048ab99ee1d8c19e8f230e51229e1b9837704820e02451c7631a6522863b191e310320c7418b83ee913b14fc18a489b8e921d8c689837e912f001c0f8489189ee1ca2445c31518b60cba441c873018921fe1b9837101fa20f243dc34104ae07c443bcbd106fd21ce012887187e6219a435c34103e10a1e14381ba90bf3eec141483f96ee031241ec3f52032084a418c099042607123fac6c90d8a005a389c7131b121fd2400ccf3065d1fe622787c796ee0c523c1c62327ee0012238cec11a4a526434243e18ca22f32164cc310c621a1214ec721042d06b66458314828b1e0c52840a38706096c7728144810f016c0f8808714fa1d2c30e8a7f014629cc0d68a8301c2212c3478a7b14ea384c0eac6491fe906b630e847114e2021c3fc887f14fe07c453e874b130a06b4413921f10b229bc1fc80130896277c69b825b07ba1214390829d12160c9a0d6ca7f1a7a06b490f8a6e835b0f4c8c640a38c3a07c40438a7d0e963fdc4178a770bda231a047c44d02be0f841ef8485090e0b24150882706a207540d681650cf9021e2388a7103e2261430e870900b629fc3e38a6f011e2044541851f250e200453a8fa914e61d4442786930d2a455c3d28883029a247c4848935010e28ec31085d109d6004c02488310145004e37f80132511188637f87d51701021e48488ef08e229c4092862105f2076c0438831864e06aa310c1f10ea21bfc30e928b105e29dc2f68515172e1f5431086a5058920062388a83250e36bc30e408f9022023c54147c780b629fc37f881115061f1c3cd87a30f4a20044188a749077473469e834d02ca048a418c05b14fe1bfc30e81f1105e29dc67b85ed14e620363a888c690030f4c30e85e70d1e20bc53b8c8d193218141a6834b2b061d923e3c61d03e22a0c400875114e6212c541868f0f8e29ea400c05b150629fc37f861d10961a3c53d8a75105e29dc7d485ed118e29ca3fcc4710a3d1fde207814c8f8f3ea453a447194f607c423887e30f8e1fdc52a807f0ea229ca3fbc1f108e21f8c3a987c68fc73b3488482888fb346ac00b447183e211c476687c70e9246e444581f10fd2176440f833d0ea62952238c4711e1646e444581ef0bb21bc23e3c88b03e2261430e87c714aa1f648c6846f105e29dc02692ed0fa221f434f8cdd007a28ea3ecc61d00b629fc52a8b3b08921f647488a768fb3016c53f894b0fa2459a3e3cd1f00fe29cc30e85ed0f8e44244a147c78c3a016c19e888b08de46e48c687e90bb239c440f87631e011efe3e8804c872f0e6c1cb837e8f7707ac376479f8c9a1da23ccc6ad21d6353217fc74f05fd078e3ba81e280070d140014123904e048a2b7c8250add1b662f38c348ce319c45ae46cf9d3202ea35ecdb70d79199e33386d8803b199c00e417f8cce05fa2c0c6670b011a2633386ce800b1a2400246858d0a0012080c101000905c60b8800482db05b4002417382e600120bcc179000915ce2b980048d931b2400246b98d72001235ac6b500091ace35980048afb15f400246c58d8a00122bfc57f000915de2bb80048ecb00a448040898d1e02222ffc55f0bfd0bfe00682fe83c71c240f14003800622d224ec395093909a620287648227044c1344365913e0d921d2c3a51bc11e0e86084788ee726fc0f84769912632ea3acd13f08f11c8e5ab82608d07198c66841898c920622330c7630cc10e663ae88a680eb0e6403a40d78052035a2a8c5930d0514d63ae8eca838b318c29a410d838a154202fc05f0219088601582208dcf00b445546db8056228a1c7c02d107d02361c7808c80ff222403f46d1813233e2361c88b1fb11b063b4951e8ba70ed42e946b78c9a3a02350c2d91fb51a2e3dd94768d0314bc48b436b86d61cea33fd3bf017519d66bb820c8ce3515c0624665a22611e2331ce2d018919765d283688c8f272c1b446279c9e0dfa311c6810009187e34580048b7748f4002457b840a240a2b5c0430d6d009601292c48a7f00943914391804a0e4228fc02516150a260128288865b0094196450d804a189a267c0250da102be01280ae898f00947aa40fb804a03ea239c0251ea51146012924c887f0094a8843f3804a4c621e8c025202d0f3e01293a88797009490e4381804a0f421bfc02514d10da601289ac865f00945554315804a2bfa173c02507950af601283ce856f00944504283804a2af2140c0250cc909860128ada849b0094331420d804a2b320f8c025150106c60128a4e8207009441840bb804a2be2053c0250ee502460d8860e80b71dd402d80a70702040c41780bb0e76218468d809113ea001410181f115e5080e0168995193226620f8cac715da2b543a586f7109e326441483fd0822103c26e84e5023a2de447289290ad2048e33a867b0366468a05dc82f0702029c081805b0122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb63928d4e836719d41ca8985010e2a14256851f0fc6227c0f7844906fa2a0c4268daf109e165434c883f0982463453788691a9e0f7479d8867179206cc18082e482b312b4144851f071a1e6c19e82ed02b20e545418a7b1aca3e4219bc7190e3e1bf416b86da82b30cdc28f8289095a0e340ac867f067a0284141879b0dee10de3a68718866f0e3414484ad02b2147c19e80a109aa03ec39d889f03de193419b8feb1cee01f21adc74d06b50bb619e8bcf112a10da050c0510ede02841768298895b3b3428081f0872707c41a088ae82b31ebc0ac8393072a021c988415982b20e4c1ca8087150a0e3428f8ecd0892117c5378be703d21084256415987260e5449a401f8c8a014442b893d02b2005c00f81a10c5924d6043886715090e4e49a82890a3e0e340f883930f822f9c23c81b1128607a419e879b1b21250e26083fe927b046c42bc6451bc90cde19b82ef2b5110de21b8856926f15f431149358512147c19e8763126a07c439d839306ca06c249ac2890a3e0cf4766839506ca29ea334c889067a448c6d18668921b15f435a86229217496407a9052883f107c210925892071fd4211c5770c450df644f8b91086e108c5e785df1ece49ac733837c803f334c00f462780ba1dbc19e831b06610eae1a983ab0c4d0b4e1698828920317b499048e589820fc2154c093008e3f8415492588c3318d430c48b985be24da45ac1010d090e8e5e885e10ec20e8a44dc3ef078d21ee22b87ec90b743741304821a21620523d1c85b119918667dd82608b8b15642e49124891332a414144158a0e0a0a1ffc007078d0c5e44f84888623217c130415d866a0c5c40e415b8e761e6c0ad815d0c3a031430c88b9004a0ffc20a889f11061e8c2f0859710420c4400b86b50b8a188a3d1cd5706fe095c18a82830eaa2eda20ac61d018a226c18a427780920e7413b43ff83e2057430e80c50c321cec0ad88b9004a0c541ff820d0f46112420a887b226606c2441c1790d721a1243dc89f03de20fc44180170d7221ec37885df244d220e01e828303de227c19a842b1fd62f7c32087491996098241fc5d90d6a1bc220ac15d0c3a03143d1846708ca11240f886190e76056c45c8c2f08f2227c18a83690f360fe420a82a5055e169441f81ef0586005c43dc17907e120fe44f883f002e13440f38877857a12c241fc61d066a12bc45082bc8f47057430e80c5004a1e8a41dc1f1113e0a241c98763067a06c46d184c122111e8e30e8867018918660ae861d110511ce41f831482bb056c0ae847924321cea14fc2c3002d057618a83ff02b608343d2815d06d20a94472831507a6179c3478369107505760ae80c508e61cec14f837f07fe083434783150bce056c3cd81810c3201f43d1913b0bbe0c5444f837f018a208440b83351f92005c2e585c91bee0434438d59905051e8e3d1820c8c3308342f3807b067618643d1c1ef0362036c3d147db8bc233c23d1c6050419186644f842b13d6478c31f80170ffa362c378447382ba03141ff820d062a0da419784730c32344415246198fb62332268c763113e0cf40f38bdf13d511ce43880c4853f03841ff820d062a1e6c37f895f17a207c20aec31501c21cec3cd8887105e09840ae87d10b2e0a0c14f837f17a218640f8429f8a2a3a443aa856e82bb056c39d8887105e09841ff820d01c2179c18a879b0a7e0d040f88bd102ba221c2378b1f083a211c85380fd0a1a06ec3438d450b2d05761bf834103e21e6c43d86ff176e141c3a482832b0a1784a6f415b87fe0c54057815b0a7e18720adc315053e11e43d187a5015e0f1c1b480c508be056c0ae8407163a382c5e482a50fb61aa4157415b82b60f9618a82a1815e34f20afd23f0bbe3e620adc73b07fe08342f282610d660f1c062845f053e11e4239815f015e0c541b4879b0c461a140ad887709a20604152854f05420f92268c3c7230e134243bc5df0b323e6439481b10ec60dfc1ce8e8489a3117c26886610c660dfc32087eb9e5a06c23bcc6b30d0914061c981b089a313447af429f82be1cec44f8ee282bf057c0f883c7053e001c23c429f98fe1cea0afc73b0a0249a4239415d87be0f740af815d0ef20a7c08e886f0d4e0aba280c3c70f36140443b472582b61a12280c9df065d0ffe39283ff117222d4141873b0f361fac0578bd106fe240411d9481036234fc13086351e121402480cbd1079610942138e288fd71c943cd873b11720ffc45a87ea91eb277c1bf47eb865e2f441bf839704ae1fac30e882f04c217b4a40850c8fd70fcc1c14725862a1e6c39d83ff16ea11e419781f1088e031430cc61d068220bc30ace9104c1111e1b4883487ff22e439292570e4a1e6c45c83ff0e76111c3988d550c31111e44f844703622744405873103e20dfc10c8e8d16d5111e30a80d1088e07c41a083931ef11c963cd88b907fe22d4141873b062a18d4326826103621fac64084790f4633a43928c8108f2209c2f685ef0be2187430b80d111ea111c0f848f5872603641b18219044224341bf47eb913e1fac42a847911ea1c96411863504c2227c81d87248fd719340d8863519d20982392c48906fd114646d847887ff22e445a873b0f3613fc1ff847908a223d432681b10c6a098408782830e4a145469f862506fe17b430e890c8e4b19340d8863504c2242c06286c3919e) (ReplayFast.packedGroup 6 0x840088015010a38446f68aa515da2a4453d806b0dee20a43398caa810b008400880151c221a7c53d8aa515221a142278c3c802b004457a8011002a021480192250c6e3d3c3d88393056638ac0e28ed0810b02140088021048e20ec183886308521974a3d81470bda36e41f3901f0dee127a042c015004203ac0fc80850c6e09fc74d4085802200540428cad029107e632883e10c26489407a8540829303ac0108149244a10b427c83e10c2e3d3489a82c8829315040b983f081d71ec442e86c324490216010869f0d0a05cc2a0922509f225d200ac01115ea0524010801101d60054708851f134237b45528aed152229ec03583fb07be09b424381610ce61b5c2a68e62802b0084075801528220212075c0eb0297004457a40eb81d60526008873a81d7052400887b101d60054010851f029618ec0fc88650fa236dc2cf41f98c762adc35386a913422bb453d868106821bdc6c18cc710520b041118720829700440a58fc283a31a044b3414b8042004428f935b01d61a9c3548a4914f62a945918107068210ec893414980223d3a075c01115ea005401080850d921fd407582b90b7e1ec42bb92b481d700540108dbb010b10e434286230c76102a00ac01115ea00540758011048e01ae0428aa4802b004400a81d115e900560758011004201ac3d8885d07f2005421e8d2d05c20bac3b486170c1e0344140814902962ccc3fd82991f0e4624537851f06cd074600880eb08e20a040e886171f2651e431141d18042004428f84710c1a03d45e78a7b15220d0c1ac40eb802200841a887b110ba489421686c30d122bd43618247107611243e88e41027603ac309861705023e4c2ce8d6905720fac29480cf0b9a1f62075ce4101d60a040fc8f4d12ee3f9430781d11f2616746b482b90a52173a361c5770a0200121a8c01115ea00441a8883b048e218c74f435180220d442a083f900421b0c7c986230d3e3a7a361c51f26fe29ea1a8c1730f92185c30780f5050106869f886a31542510c546419f94e63eec53b419b8c920d4200ac1a10336185c7c980048023005486190c511022f3c0cf80110c9240fa008c015105e00443618015105e48640108811218a430c6918be50f361e5a361c26105061b0c0d8479798f6480200ac79f00291da67c987968c4f1acc21c45a787f2369221ccf950c4510a678f89c286a317847e0902684ff184c7a687c8802b11ec449921904fe005419780c506a23034177427f8c6a1da200accd50042463400f931f0b4e21a45e4869f05de04ac13f86a914ee2a8456c8a8d093a2cac8938ea907f60b04083801505bd102e7a6840a86a303140d88be104c107261a882e2804349d40104085a89a2bd2010c0210872021493c88550852335431381c9048e2bd20e4c7bd0aee188c00281c91da21e4242ad4810109147610086da890b12142438af510d2219c5e4803105f61fb213fca450256294a042d27510aa008421483f90a3a021457a8cd51c222f2413f935b15221aa473f83491a9e02f421dcf6d00c102163138021087210ec2bb8623000a0724042485588f6189e9348f4e88e311c43094021a4ea189c0108f13020520ee86e8ad48fc71d2c57e47c9800a3b0434247258bda091c35190aa8c4f03e42a044718f0611c430745c788ee05fa2bcc18b0e4100869348020848f04ac56a4021848e23dc42e8bcf01f215e43e48020848f171c12388f710ba1e6c31384d51bfd1b069008afc8c4f185c07c8bce8b87276c03e4247848e11ec39d4247911649d4062402181ee2f5430b90df00422f0412394b68b7f3b448ff45798502184a293caaf075e29b228ec13f29021cec276c39b15490e5e1cb92cb065d12b60f7864d1fd50f9e0dc8fc4872701f430981a110b90e4613086a310dd0bbe42a885905de188c3428b5121790df62ec8e2516be42842e186f086031d8c2bc4291a48a093437a428f83da126ca304289851e0a443b7805483d348dc04941b38aee1e5a0acc6bd163d007e0d9873b0366147c1c68289095a22940f7801f0c3a44241be847903e204e491383fe8273227c948883f0981007e0d9801f0a3e04e423c851d07221bfc1c94139836604e41e381e90e7606cc0ac84ad0512147c1c688a5221220ec1f384c11cd6131a0f4c1b303e20d0400f88ae827306cc44b401f803e0a2428f833d03660564256838d03d2147423c8301114a04e498785df244e236a26dc061058246b447081148273190488488a5067a3b443f28b110d7e11b409c86331f324a446aa85270ffa0a421adc57f0f210cc63d4822b0e3507a60d981f103d20f1c00381b30a3e11e444a872483d306cc28f81e91bbe11e212fc5bf0c7d07a60d9851f02b60e4400f828303e205640f480bb10761cea0f4c6ff06b5007e144851f067a06cc0f88159095a0e343b7862700ba136c19891791036085412f93b9112a13b42ee8479003e47ec003889a803f1dbc3608f3300fa07a400f472582b2215238fc57d098119fe6c486750e020b7a33acd890e7e1cf412e88b28c8b36244598744872b507c00b86b90c450c0639d81b385120e540d983f9071a12b428f833d060118b63c889af0aee01f20d9c1b3072a021c54284ad0a3e29ec0f7864d0fc6227c22488690d3e1bba280c1791da21af20d9c289072a12b428f838d067a06cc180cf9114f506ce1ca81b314f5)) (q (ReplayFast.packedGroup 6 0x22dc0278fef042e1aac84a860a860f2fdc183447d8c7a1784ab786f51ffe01ca183cf410dee094681181692af604742a78306804f0044541898514fa2a147fb848b10ba186c0138a7309c621b4900879b0f4e537423e81250c822324359801f04a2099c2c58a711e3e3444469851d1ff9162e44f8fd084a3007c092861b14aa1dcca4e82510a161f4453786331b6e0d6c021447d802229cc2458ff71506451453e84e324021e6c64a82d9130a28ec00f847d04ce14d441390cb11861a6406d8eda8a6b2cf441490f7048d11f651d8a7309163fdc1918a55293a029c44f8e7d0a69009e0088a7d150a217454189851b063464013886d04121a3c2f38daf227a0b6c23e8d110aa71f3c08e447d802226145418a7108fa0c32104c01f0c7a178430d8a850d66367c3dd8f1f1ba2219c46987d11ffa18b48c640278022122c7fb8a83003e1ba453e8d190a5e21744c28a3b10da082413381df14e22ff484c8d11004e162c46141df913e264c19e8d0b0f3637443e88ed103be1062104c48b0c7a17847fb8a7d0646014c3b9949d113e142c3e8855309aa48043cd881d066a082228ec71d24020b6428e486d802229f4541848b29ba34647fb898501c2471c0f98b87109a219c432873d0d320b5c2cd485d80222a0c4c28a770b7e3c0cac1902d11861ea44918b8690b30fcc288832e90af40b44c34855841e2a9a408c59d119111c63ab8ab08667004456780e1159211c48388a5d0666423c2068a8b08d22a7a403c6230afe22d23dec4210f7909ae0088aa704d62bea3fdc4c1002e079c25847d9843e09ca314c6290c3917ce5318aef013e2bd22a2cdeb100d037e37f87531a7a17d42f98f970e7a4a2c31082e31166151406f47c1994a06c2008cc2500211ef626084b2800300041c747b1875a3f5a3d1c4991c791e7e16087210fd91e5e52183ad14e9136e1a486f71a8620a469085e909b51df61118cc682f31fd449b81788e532a4c5458c3f15111c16311868500da403a36bd003012d1b2e6bd86228d1b0b0416282df029a1a34774468983720dea2e7d0a5049116fe53a85e514ed05c62f38d78802305c4408801088eb237c162811510f10a9e12d82a6860f20a4020c3470dce01020dfc2c11eda06fa042c0d708ea0d8a008c17100b605c4417830702e2021c43080111a3602122cfd321159510b61c0887e8807395413042498dfe173a0c2c5e70c0613743028b71050220a41a4869d11d224b40c28248860f49d40b841a191c604520b8c1a115ea0684552830702e206840088ac70bce29ec22a8341224e3b844334307860e16fc201896d03424e02201c171034200442018307158e179c3654403958e2bb43148a7a860f06845488beb0b7d05c600885bf0b3e1a2418387b10342100c7c387631a6652243948d5309e219840b886850d3e10b47058aae885b00442df87b10b3e1a2418381a108063e1c3b18d3329121ca42788d530cc205c4342869f1c1610b2201c1a115210c1e3d8910708060c1c70246898b7e1ec436185bf0f62140436b8b43262a2f2a2cfc6890b3d1b5e3d886b18a021a122dbc5b70d610d661fd83588d1306843448af48d931b6c41b8b868d13068400886c919aa2b1c3448aa48d93068455285bf08aa1ec443388690fa21a7c1ad8db711690bfe17f821f19291a76413907500711a265768a9107360d2437b8d83191a3ff446946818ea62972328cad10b9b173454f45bf8b7e068457a463b82ee20a2306c39b155d173e414856f1a42473439b437b8efa0dea2e6d2b917ad16fe0d08aa51df22f5a2cfc1a10e75167632e89848a9b149400b454b817e060a2a0c74b15ad14a656b92ef21b911ee2f3869129ed10f653b931121b910ee5618fbb15610bbe3a58c70834311ec4498b7b03420c54008820d098e4864057843904c214fc1774439815e32320d0c47b03410826039956e83430684008921905de10ec0d082ef243200441048a9f155210e454342098a5210f43e081a105de486430d801124d20822272c7d10b2e4c1a104c2090ec651cc395836d1d424c42104ccd509ca209489c947317924a3c1c1908906da0f2409e82090582525c083870505bd14a60d082ef243200446f584e485df224c35982ee89cb33549d094730bce31941b6448b8e9629f20d0c47b087a486400881a1085110f6934801e8343486466a8011274221a4a39933106da49a40d0843d262111c656586f9159110f61fd854a88772b445818a9b0873179c744435986b221a2216ca9b080652945a58a8488532c0c68d8e891535102e0bb8d3c87d7076c44243e7891621b424343e18aee168a1c9ce9715850d662a58cf286a3047434e86a30f450c9e41492dd16d10c1e2bb957e85d70e6c69b42e182ee3232164c6b9002d0a660b8868482f3005c0bc86848503179c2728fae84ff0aec0ba4247904a0d041a59095056907e63488df482971acc311414989ae05da010c1b90fd9005601c82c0802300444088014802300840088aa48043052c0a4801115ea008400880150a3e37b454883fb1dee1d8c1af91bf04325292069c0d3020e04ba0bbc34502ed071678683268297052400a87c10042147c42e83f9244a13fc4b741498042004453d4147905201ae2f68ad4802b0054417806a81d74c8418a40859bd6552a035c01100420054043861d15da341456a40158296) (ReplayFast.packedGroup 6 0x1bba0eac89f1da2205c40c85d90781000e9058bf7000e1bdc374800314ae297c0fd82790096296a001d20b17ee346437b86e9113e120c00387750bf208a465e879b06462a340ea80a715661b4c192822920462ed408e814d125224242b480031f6d075611481d51e350c8e1148f1b09aa32f43cd889f24162fdc00381fb2b16029c191832591061404768868510321ad41e043238dee0a8e0258a8883f71bdc2f68829068e07ea129c1390036482c0008985150a3fdc52a8d191e6e53741298a6f054629dc31a832514e20c8c31384018f9e260c08e432394e22a1437494dd14aa3cdc4c28f1f06462ff403782090d5222c2192c0010c6a3fdc905889f08fa029ca4e87d1143e489c2c589af18562c82151ca6f150a1ba4a6e8a551e6e26141518a711a8e230c0c0841100de374442784490d2a1404361903500f90a8e52a89850546050453942a394de261413c85ed10521dcc6a4834d0696194a13cc89f1106440c17a86b51ffe005a129cf2f150907de44f847c8273006c00085f904a604e20b2c11d02ca23440fb425381c237ac905907113021fcc533413981c22a1453f8a55238e4a3443286e104aa094c90089d7109a2d6c43383d70545003e37b85072aa6003a00dc0110dee2c24535920b00021d6433c80110eea29ac97b8f1b0b261bdc3748a0f0f362a0c2fc84011532006c55682791a8e44e409c8adc84f30a544ad87ad08120c94442899701c604b413c401b80222a0c53592f71e36164c3ba84011362120c1a0801a880300444d884011d7220da33cc0110dee2c249a28b528c530d0c5cd460baa9617b45c5440188023b222ffc4c116490cfe349884a86171c8441442fb954a115428841c580222ab454c93e706860fec6798e8704da22ec17d88c5120e0712174c79305d22064185833e8bd704dc914448d80923fba112c175002d038e0318225064a3a541b3848d068e076c46b80e280073b1c8118bb5047223ac10b800704521b4c0248177000619e41af872110923ef22b3d1390acd162e44f958900e5159e3ca9051119914ee0c9819506cd131e2248db2891707b43de40e580920392201c1950e36425416b84ee87830cd400b40e5829a085c47788d922be0392199c4c72a950c1e06e88c8808320bc0b8400180021cec0208001158d010600f80408607001c54540858e2e19a2020c00115da000453d80d72046010498f80850e96122a020c825104e1d2c02040d780222bca042c8230dfa1bec2228084814302844c94001800202ec10681f106660a0c07d801f00221d3437b847906d20c1c2f585e901ae2da411182df078208ac1818697042d0f0634c860a81af004423c83070bd21d3461987a90f4e3d0406b43078e9a0c1a199c001017608340f886290666000420180ba81430cf41e080a08807004406286f7041a07c423c8369080620a42f384e90a3f20d419744e98d66130e44f956e8667000443543038bd61b9c305405d98e221045bb83030ca501067a08829204605a40204001800229d45648d7100ba0ccc008899514ea2b3c558804b15861d2c0038a8b0fe62b2c374902305ba0eaa1d6c74b1052407c1a380fe85bb06045da8dd102731acc35840ff80d2047449c82dd0ba21364287853280971d2ca6e86e920461454aa585ef0be22f64413879911860abc19480ff1b8622dc1d6804a80bb000453a8d7100ba2b2409c833395a2016c19941fba03e53748118d19000e1a8c5da812b023a230c39382dd0986465a09cc011159e1d2c4ca805fa0461ba4aa588271b860eaa027c5ef0be2013a02eca7500ba1e5a027c069023a248416e84e72281009e347820311910006000805b1bd618742f3954b010d00060088027009e269457d8afd0002017c09c8a4b11921904359820f0b162a9a09cc01115f6245c55c8007152605a44d280dd0db21acc19381fb027237ac1aec68503fb05cc6e8850083f7004406e83ad15f626944138de3196a104c08e854f03f607f4420880715ed0c9e34b84df1a1d04e61d68169221a31047d5882909ae0d141a3817705ba085c20985ff1099017e008891715f62ae44d28ad70bca3c0c886944700be2a9c28f8cb71005017e00889a515f6179478185151e6a017c525877b000e2a4c44f81ef064e44244058139244d0c9e4d2814114c9017e2f2910d2a3a14540b483ad1f56042426b82dd00be047465b875a8003009c0278afd00022b5c0088afb134a0c9c09288c90d66367c42a432780222bec52580dd20ee0946359863d0bc255bc3768685113e55c2000c0110a5e2bec4d285e502d2511c38087030002292c02e90e9196e01a406b892109d2181a000c1690bca0eb47d590e9196e0002027c027009e0c9c37b891717ee094400f8f40864f004448b89b1157e307c37b8c950452088c1158327104e14ec2a78065116e24cc3e59047032a45cc02543078dee0c9a027c74b004e013c183835d00ba159c37b86aa90bb1f4498746ab936a122a2b3cbf7204605a423ac6f70dd20eae8ac88c286bb004458480110dee1d2c4d8861b00ba04947a086e9068220a42f5858322b211d2183c027009e01741ae874b060d017628f83ab1b3e250402e85672211122e7a0825086bb004437b93a32a96009a027c027003e1d2c2978307002226c452880dd0e961bdc1a0882906ba3d0469085e91bc6153c114822b05be))) (q (q (ReplayFast.packedGroup 6 0x22b47818d47190e0b1415788fd11fe24ac47687ab00c6221416c869b03b620e40c140bd800602f453e826b00221dd400180bd154e29f457d89a5186e2c6c2ca86cf22c2064c16c8918817b000c57e8253017a14a4008800315f6094c05e8ad70bda2bf43518139134a21943ee8fbb1572077c532865f1a92082c41440bd8022094c0018afb15fa02f49778deb15ee0384151430981c22ed40f98b470f021a4c10b85650cde18ea151c865109619ac3c040bd827202f40fb8916817b00441298139113e000c57d8afd14fa26940008007176a2a4c7fd847d15720a8c354865f1b063db416282c111ba0a9c2fa8829196e563c3498e19109602dc05e83630e7247cc35042a780c219fc43183828547227c23e8ab90452219443487d1089209741908335067a01cc5328b5504ae0e64525425d913e0c22129c139113e000c57e8a7d0002013c129920b122e006c881949515ed094e008889f15f62bf40038a9304464bbc97190d910c9088e0fe81fb0e3e0012027c89f009d04e60018aec8123016c0f9405f86821bdc10b82350e42241411182a68007004400085f90006017c30e80870e96016c5fb80910dee182a048c7f315dd017e00180910272017c57a40b190522de405881768457371c12e832c80bf1d2c5fb805e83f707f48a181d18f661b0a02fc74b0dee017a09cc00314f503662be861e812300440018af2801f1fd430f40038006016c048800f01c220bc02d80870c3a1bdc3a58b67225220a42f68aa116b22b62048c0030002021c007882f012201fc02d80e10dee1d2c30e800717ee0d0441485ed15b22acc546813901422912048c05b01c21bdc30e8cbd105e38fc52f400f8006021c37b80110c161872001c00f000600042fc80910e961bdc5fb8dcd01b22a145578b1b186e1e9c0e88dc509dd07463a58b1b0f4e1bdc6e68bb5042e341456f86350caa088c0e840d98e96099c2fc80d9031a29c400387f3150e2aa444181fd0d0a1a7c35a88690eda005a0c6c74b141e346437b8dcd01fe00c422c806f0cb20f9a07fc74b0dee1ba450789c9011610444878ec3109d03663a586f70dd2283c68c8dcd08020c2c5384091801e000c000889f067a02440c68a8501b2006c560804f15be001c54d918f110607f43e8822a81b3063454280910006003c00089b50dee1d2c0038a9b0142341456f863503ee2b0463b80d9066203fa06cca530682036207fc6f7042e07ec80f8829068e05dc07f84d90a1e158426541fb904e07ea0c6c74b0122000c19e889f001e00040ef8bf7031a013c192800704a61bdc1518a8c864b1d2c37b86e9141e34640ef8a7314ee14546a08799055e24cc2e8853309b220b4463418d8e961bdc6e686e9031a0c2e5da83aa86134c3c31f85df1b4d063614e874b0dee1ba40ef8a7314de3eec0508a771476063416e88c2831b08a431a889f03021a5442783f9032206342c5812f020a18cc03693bb16410b76354846710d10a7613c840712fd09e6505874b0dee1ba468c88c30a8625ea129c88303fa3b44115c685000a1b9435a8577232508a631a8dd103da10842c591d283f71df439041398e962d9c11180f119de31dc055834706aa03fc34a88508143227c05040ab9a7a036414e40a1901612b4913403f8022000432485e11a16264c050803f0c22172482689770a59024600780e1000202ac31a80908157003c0708deb000217e43a5884b17ee2d9c84a884d05ae0ee40558a850fe62c0a055c74b0dd210f40fd87f315b1013e31a86b316aa440c382400f80221bdc3a58b091506000c1338001141e003c0278011155a1dd454189b1027202ac56e82290d660d740e2422980222ab437b874b0dd2283c54189b122720b040e8c7212a9502ae37b874b0dd2283c6a380aa8273004437b874b13620d1411189b7074e0d7c5b3871d03221242055c6f7093e35041a080aa809f00443a586f71612283c007804f002218d40fb8abf0c4e1dd437b874b0dd2283c0e88b670e3a1b4c2c99159002226c414a82c112b605dc09c41d180221dd437b874b1362088c8ac823f05820744475872100ca138484a88291cc6048c2c4871883a3004411582230dee26c414a82c112b61c843d6882903a205da027c0110e961bdc5848a0f001e004456e86f70e961ba45078267003654f455f8bdd0f32013c1844139a4061eb2027cf431a95006e3248d0b282e3b42007c01116121ba44d8934507b6219443381b90582003c3f683411b120c2a007cd89093d000e12981390036482c00085f917ee408c0018a6d0dee08a4763800f155e103461b865506be14ec31a8649104e13bc56f8ac116e60eb2007ca6d045232f43cd8f1b24163b1c0038a9b20462fdc3ba85f90906227c0278bb5001e053456f890908fa3edc56085310d05013e13c88830097029c0ea400f84521bdc7758ec7204617b45da8829023a003c4ae8b730fc1000e00d82530272408c9058bf7000e0004001804b009e295c52c82dd081a22ec4e4404f8c6a408c00382290caa2a1c16e84748097346437b86e9141e408c2fc832504523ab43268dcb1392012c55083a51489012e37b804b009e552a192d02314be29646a38c3711860abc85788a88007408c9058bf70bf2227c00186f71a320c940fb80a703aa1e6c6e8884b16ce21340c084ef04460d541858216864b18d40f383238d7e) (ReplayFast.packedGroup 6 0x2a3427b8a8a838b0a2c0008709052607149438209130a29d45388a6f089e01bc5d9884d0d2e0c0e8a68b77123108261458293038a08241818007250e2a1c4c48a8915160db454a8655109a1d4437f86970f4a1cf4289880286070a2c14981c5041200043358007150e456c52b41c586aa071413380f484130a4c1818a7114de113c1048b7714fd0826537800304a2350c104431b889e253c6a188d286070a4c0038ba7041e2a1a149c61b000619c4274829314de29cc8e38a7f0dfe1d4439e851306350a4e000800309d219c41458303065a0c2c0fd84d9075a1bfc3a883430e7e093c26584e9113e1acc3b1833d052619de0f7833f8c821bba149c055066245a4149431b90ca219c6a184630fd90c0e00184e90ce20a2c181800714ae027c54a43038006227c000833d06061e6c5f381ed067d0c0e19e80010ec6000c44f912323c60c7418d910900aa0a4c10c8303000e463465a8a3c8cd71d8c3354671851619c2248c7af113e1d8c89187d10922219a338c001000613a444f866b0ec61ebc359890d0c461a149b2873113c61e4c3f387fd12d119ae3d7918a8517000c14580008ccb0c2c13584d912e20eb22ffc7530bd71d4452d428b82063ea431a90530d66197c2ff8623033a242c036828b0bd618ca32fc6350d661c12137c3a7061609ac0fd8451038a18446a18d4704da1d447818c4904de0ca232ec0351146337a0cecbe7033a474a2ffc6350d66337c382454fa8b2082a21fc00715351066027810287ff0cf418b889f244e22845f381ed107e1ef219fd08f06da106201fc7af03a9003e152833f0239000e001873a801307f40048421244e18b42bb87e7001d002601f83cf066a1fd2001caf50006002453d8aa522b6298a07ac5c9087d000e57a80091f0e000c0008ac714f6035c4d08a9114c61d4c0b480f50f5e14ec97d8d8322b20f6421a83ff055e04748748ad48a771a3c2f38c41119113e606e878b063f027c51c400980121cea01fc1fd079e359c36287f50cee13043f3831e80132bd401f8008888f0eb42e48b7686070c0c196403f800600fc2348447180229ec06b8ad51a5613de81681691b06511c65b898689331a7c1e74447807e000c234844715de3be44d080d714f63a7c433816900462d1c08e83411b0634f42cd84658a9e096c3a3444788d2268406b8a7b00021ebc1a08d8322b20ffc34785e710223fec774878e87ff186c4698449044a1f9c0bc422583fa35cc3c987910c5a0d6c15c857d084208921e7c1fd0c3e15f4472403f94f600fc06b40038e762bd4001800994f6002406b4333874e0c2662d83ac85f729fca6388ad15510bd60a08ac084e7268455b8ad50282298a001c003020502ce0a08a88800729ec57a80031f0e035c54880b301eb2bbc04f8a628167000474e861b09061ebc18c836b156e298c97d834107b24e9c2328467086a0e1c402823f04e609dc4718219022a0d3c7b780b2819f14ec06740ab8fa2161a001ca7b01ae2bd400180098cba0bea001ca7b01ae040c17a8001007e000c18484ff01ea2bd432e84f709fe00fc1e7879b17ce212c426841307fe0ccc3498a4915de00241a680aa87ff05cc3e443cfa44e0cf43b18d33215a02cc199810107ea40641f882150f460afa199cef91d3e0dac5778ab70d521bfc33a40f58cc203d47b9430980021d8c000872f0432185c0688ba280070cf43b187af1eb6000c699889109fe19dc913866102de15ac1f8805509320a5a17ac0011d3a040a01fc007152100de27f866080071ebc45540018006000402d81f10c3a20bc13085ed0665000600180c503e20eac1b4885900060eac0f88037000e0f1c32f800101761d34141874f06fe1bdc1b4889f1a161f4400d8315061200fa01bc003006e0cbc06281f10447111c1d541a383de12b4913807d0d6e4a4c0d14145a42601f202fc09d0fca18fa01fc05f00020bd48818993007e07b435a84f90bfe01f202fc04f000100de00181f101760eac1b480010bf2017c01b800301761bdc13081f11c7e000c1d581f104460ffa01bc0370002000c05d85f903e20da41d5805f8fe60c5201bc003018a0f3c000865f000607c402780bb028a0eac01b884b0eea0eac1b486930d2a017a1e7c0010cbe000c1d580bb009e1e9c3d481f10cca0f3c1e9877501760eac1b48bb500bf360c1a086f700bd0f3e1e783aa8ccb02ec37b83ab0f4e1ea43ba83690d2a001c1a08d8300bf017c414465f80061cea0a2c0070755004600881448cb3004458c40c78022031a32ac01127c518ee00889788c4f0044386441b8022106a308c0112a79182e00887cc83c700440f145c98022426a2b2c01117e5158600886d88a7700446394531802219c2296c011183d14a600893a28a0f0044978450180223e9a270c0111d89110e0088442887f004421f44d980224d12265c01126cd127e0089382892300449f6447980224d4223ac0112829114600893e687b7004433243c1802226c21d6c01116010ade00882b68757004423c43a780222ab21aac01115050cc60088a50865b0044567432580222c22185c011157d09ae0088adc84a7004457d420b802229aa0fdc0111531077e645869f03072c9c31140d983f607f426086c501b104e60088450817b1ea44aa4003800602f402d8deb0cbe04e430e8e7115ad04e641780bc80c730dc58d8595000e)) (q (ReplayFast.packedGroup 6 0x79c44f8fa9000e0c2c7dd826b08360c8a137c1fb05aa09ba17cc6bf0c7a1bca16ac1e7113e00047d4817b059f1afc87e40df81be04e2158c75115110a2e0fd8343051509c67818519091d09b669e83ac8393212c42784071a862352084c76104e1037e004810901be07240cfc19f1509072613681c9053f09ac7dd830a8393001c0bdca8d1f762a2206fc00900021c2406f817b130a2a141aa8a6f037f29c42278bb300de1a4c181915682f709b406f800902f60f041d381fb08a20d0c2708bdb1ff6350c743867302c206fa0bdc0df00120a7c943800320a603448c6836081bf0424004800300021c2444f80df130a2a141aa8a6f14e61d446a1817b14ea3ec489e8daf080a101c46a891882f718d43078f09181e13fc2c081c9273d037e13681090012000c000817b03f60d0c06f832d16ca1bfc1d6803f0ec6153a06fc30b0ea20d0c1e0889f0c6a414c3078f09181e034427f8581002e072419a84d9075a0ac402a80df04160d8c420876325a50ac632e809f041505ee0018109001205ec14fc00704df262429d8a8a82f7227c00086350c1e3c2460784ff002e160417981c9000e2a243a88bb502f5072600b87af283d05ee4c4836d152a1bfc46a82a28213000c00087091f520724137817b150a0d545378a71250e04220bdc26f0392000c0008fa9001209b40bd826b08a204aa137c1c9000600047d48761001200fc01e826f087a2a12137c26f064a2a6c529916d15a109be1378343000e0a2e135832d1d260eb2137ca8d06da43720e4c00300023ea400481ab03920d545378a75238a29c20e4c1c904db10fc19241c98002000c0d5863d0012072413783431f521d842f083a708a20cb41fd85e704da121c19081d30dda34f41d687af1da21802137c003000206ac00381c983f6262441a8a86835718f42f0889f21f61bac0f6807317ce0cd43ed41938d3e42ca0b4c89f084220fc14f4131913e0c5c913880a8213113c53b8355130a29d4874884d00de04248a6891882130d540938a77130a29d42df90e9137a560c81689870a863aea004c00907560da40f880c50a3e0a2c00480c503e206ac001800103920c5401283ff0dfe0dfc0848261082a0834084826103920c540ad87090a5e00f40d885e50dfe34f45b78c430f020d141a38591097a0e3a084c1c902b60c5402ec6b30dfe060a004c1ab0516000c000800915a20c944da8a8500ba2abc206810915be214c61b884d0d3204c494c8b0282631e6c3848775121a0e5484289190aee15fc00b82c7229a1ae403e8449210222d2084c0030d660c945428aaf186e1a140fe8b03150a14c41a08d0680bb2b4438481c916060ffc37f8a6d0ea6017456f8d1b1a7a0d141a3928b16f204245608ca9111a06dc67341099a362b7c1928ad10a5e00f452993b101ba2dbc34b907b071e22347b1405d8ea6072458189b515a213a41048ac114a603740248f3f25161884230813103520ca416282c10a1e160c205400983560a2c00180010012261453a8355021229dc2df9583205a01745388c87130e103c4268f1f2299042600481ab000605a4084818fa38e2e620b4c003000201760e48a7f07fe027c52a400985160024137816900ba0cb413592990759017602e818f1802083a0c7caa125322aa202ec995153e2b0c565840d163630dc5a38f03190e351c2ca808b09de243c0c9818f06c20be41a283470ea601720b4c26f00120ccc14581ab001209bc2e6861b07a605a42828023081a2c6c64388bb0abe234c3f682fb10c616bc2d986ff168e0a9417e8788804714140b4898d15524cc41a0849d00462d1c69e859b08ca0472137c003000206ac3d7890d210a005c35c835c821307f43bc40098002000c0d581c907fe0a2c0048109044a3004137809f1576050456c426f8bd6223a084c28b0356000400181c907fe089400487090a5e00f4084833104d614a410584d9075a03743a986ff0c1620a423a8f3f068e554c2c8838e8213000400181ab03920ffc01e8053051600243b085e10a5e089444f870909f209bc3a98f3f013e2b6452685e521d22dbc26a8c270aaa0424285838f1ec2554c34f855d09c909be1128c0114be3f3427b422594ba027c56541c98f5e2434260822511063b42004c48303560a2c001800109d20724004820907fe09bc1058753099509be0b4935b09f20d041b0841304de533452d8a670ea21bfc8ac8d210ce909be04f8abb149a0c9c230814d11de457a104c6b3113e19da0e4c46914ba027c56580098f5e00220d5c1ab038b0ac419241ab82720a2c00181c5035607240bd826f06a9072600081c906aa0cb4185826b0a5207ec30887511f7e3b543328ca91e521ab40fd83c11a861244162820b1d7205320e4c209130a29d45378a770b7e29ccac18d4321d21454781902d19ce1d4411f82c5052a215c79a88eb1272101479085d1109a14cc16784d703920f8a0d5c1c50516000c289817b06aa0e9c19681fb08a20d620bdd28702f6261453a8a7114de29dc2df844f00de21346a1914d10ad05ee0039287150e26245468a8b21d21954781884d0d32200c16c82d5222205ec0d58c870ebd144e000851306aa14a40fd829324560eb2149c89f0ec217841494513913e00043b085e10412261453a8a6f14ee16fcac1902d1a86261c0938a7f052700fc0f386b90de1082600392f31312) (q (ReplayFast.packedGroup 6 0x45cc4148f6d08121c0c7fd8c870d19063e00180011f52178401180590012063c5388a750bce1a3c4c2870901c628ec87b8603109e212c62d81a38b26103c48c418f800600047d485e100460164004818f081a068c6d781a8834718f47d487610bc21034427868f0345038e31e86bf01c5063e31e86bf0aca2a7c2f38c41147e038e0f286ec8047016400480030046034e1928a85155e1034427868f15a218d430980d10a61008e02c80df0012008c069898506aa29c45398c8701c629d46d78fb1081e1002071c003000208840c740d381a6008c02c80df0012000c00080f50bfe07745da8ffb045e4d6c29d8a5d01c62a7c558863b081a321c89c80190d2647e4162850f0ee108be11081c5081a321c2af882b298e1442110c6350f5e3b443368db701df414c92c85e301dd077609281dd01c61a3c61b898d11910776320890b058e19b40e2840d109e1a4c2af81d3990e10020e2ca9d14b22aa43a88d1281a7008c02c80df0012000c00080d3074e0c2c3a88ffb190e44e43e782c111da241c0968331037f0e9c89c8ffb078217243a088690682041c7b682a6825b0e9c13381250cba172419683e70682315c0ed40d380021c240df80d31ff64d6c29d8a43153e2ac431d83a5081a2c6c64387510d260abc200891b1266444416c85d106ce04b427540d3837e000431a80cf081a00de3b1884d0f363c24309860f1a6603bc01b40cf80021d8c4c68a3f153a1d441a08dc31eda3fec6c19159058208fc479827d01a619fc03082a70fa2288c1c185051066041422487af0d7a224406741bf8002049432e88110285008e02c80df07a6002400180011f52008c4c2835514e229d40b0c68f0bce213c425840f0822321c7fd91390213100416285930b12239c8d940238006000402c80090046042407a800300023ea40b081a98fde2a7a084c1091f5206a4196912d075906a60d4868f0bce310451f897d106906a60848fa92599042631e87610bc21ebc0848ed124921e4440d80170b820a142ac41a3932a2ed461b8b1b190e1f3c349879b054a047456588852492074c03986ec80470004001800900b2008c07a80010006002402c8023024a3ea407181618d1e30dc89e8a590f36027ca7781091da25432071ca9f132a2974206884f0d26321c89c80e30801008e7d487610bc22504291801702c2111c0a188cb004505863d7924882872a7c4ca820e80b3016408141318032012412a8f9f0e89016602c8a85064a0024001813101ba04e4568802f14a504c602c80010006002406f81ab15822a14192889f02862b4434785e71882294c0f781310ed611ec8868ee90c0629b416184d706820fe4110835e80b3037c0048003000201641aa81a314ee3eec0b08a7283470d544c2848307a6000c00081ab14e606a406e8139034506a61aa8001000606ac539898509060f4c0e28245034729d451d85e71b5e44f47d890f70efd05de0f3889f095a22640d1405980b2040a0bac89f0c9a02840f784ad00ae489c0d182c30f8a0cec12f801680b3037c00180590d7e04e400084d103ce227c378846d03ce227c2ef922710ed04e635f81e7113e0cfa06ec6bf03ce227c87e405980b2120c06f800900060004384813907820c2c3a88175065a179c23d81bf066203747d584d7046a082c23080491e7e1ec40d481dd045e05dc47842358ec600fc99083ac837f04c43b584cb013a09620bac30b0ea2186c20d8175083e06fc265413980b2037c0048003038a09149ad8001046a227c09c803f04b21ebc3a4805f0a760c845588a5d29e209dc52142599da2227c00b84c1066a122c5f3825c827304e427c9076848b227c32081ef0ed60cd47f5842a846b11a434785e70c0a00a418341c5800600040a1c1750c6a107c44f8c0f0c26005c260833502860af425741bf8c6a227c3d7858b007e3b4484286eb102618fa0bac635083e227c0508c0f0c26130471a40598006227c06f8009000217843b08fa902ea06ac13586a300b21ebc4c9859704161f443a98fa50a16043426a803d08e9016600081ab04d61a8c7d4832d0bce0f0426c83ad037e082c3a98d3d1b72146c28c825900b221ba0dfc89f062e264c098833d244e2f9c0f684b3089211e20bac0030002037c004816182c2000c145846d000213440f38761113e06fc6d7913d07f21e6c259859706763f246be8175048a13c439641bf9f52227c56182250d461ebc65c859682c306ac3b0803f1f5214bc44f813902c244f43cd84e521ba2b6404f8a5e82c3227c18b8993067a342c9138be70fa2131c433413988d2089206fc139038a08d406f81a5001209a40df83c106aa0e9c22883431eda312431485011a863fec0ff8161039906fe134823500120004384826f130a06fa137c00704d308d40fd8a6f13122a1c66a8510846b071406f8009000600043848235130a0d54537826f14ea1a3c1348a77051629cc3a88fb1109607244278405080e2462145c1e7113e178417c42698d1e43a40958f0304d2213a137c1e7113e00047d48a731f760b3c53b423581be000c0f3889f0906069400480010e1209bc1a182d5000e0f0419685e705160c2c7dd8b6504d61c0c35f847b045e0cfc198422f81ba3eac65a836109be0b5c0a6823511de23ec0ee8461045d0a2e16a8007113e079c2f082f904d60f0414587af1326165c3df820a85ab) (ReplayFast.packedGroup 6 0x13540a2812d0c46108c7c9857f02a6047c31382370795051652b8a93150e28f4a6e891d0216234a09cc02f24162fdc075861b009e04f4000804f0906482c52b8a9302722744a6e8ffb04ae3cdc0d2828b147a201413b8a888287482c5fb8a5715262a1c68c94dd1e6e100209cc0010c6a011c52b889f013e2a546e881d508fa029a017c02f022f0c9412986f70e9607ec1e0861b1a861ba41a48e0b22ca3ff4414825b0f3d033e000823d0466170a051c001067a27441da863522a2089c5d485df045a27640f38c0f261e45d4144402f800203ac31a8143022e011c051891703120b1c03d80970fc6033c3a589a51766455c34a8693005e0382067c98d053a2a9a051c0d301d618d40a1811717ee051457e83490dee3db46e6813919aa2f8c55780a304b60ff45d99147019d04e609c8000828b2fdc07586350286045c30d813d810e0a747fd939d0692117c8b2813d1eda129a0a1c00104ce262454d8a93031a2a1c09cc9d10c1e00043a5833d076a1bdc26a92010e3a1e6c070821913260a247c9824f042a3bbc9464117822e03aa096c0e11bd61c64a504117800218d430794810d66188c1288f9281d7035c0758a9115ea516453140eb84ce045c07183fd01d60ff42418cd50c36121208bca91154a045c3638aed17ee0a7457a41178002045c36b8916822f00041da80ef012e01ec2bb890308460014a0f862b022d03be077929c81eb49e400040ef8002190c57740eb909e1a544d08af504f22bb2071c9891536063454940d386a60002067c6930d2a04743ce88d1289102863dc8577121a0e52046d01900b1022e35985ba810f118c4bd40318062286a042cd5f011101ae42580638d1e2b1a02cc883121a005a00fc8d50305001e356846310d1000e417826a8003007c000800300b60c5404383410c3a1bfc03188ae8003018c001808700b602140318003010e016c30e800102e2033c2cf400180d6000c30e8087000e018c0008fa90116016c069808d16361e6c02c87630e5608648b0408d92022a82045c06b00023ea40318003000e021c2dc807b00ee1984326859d0116184c068808c81172a8454e814114b1021630e826b12020eb2041cdaf158d00d65f38d8700f9001e001808700c6001c30e82610bda016c075400780c6000c043800704d618742f683410141001e03580630006021c02d861d006a001c041817126422b2c1188a4c810718740b8932100b62b2c4d48ad901be0d046cf869f1e160bcc24b4007806a01ac0318003010e016c30e80010ec6020c04280070115021619e910906ca086a01ac06b00c6000c043805b0c3a00047d4808501be00d402cc9010bfe4d6c5598a4514be18841a0949304ae34f479680491d52494c2fa8f1d043a073201ac06b0002018c001808700b246343268035095a24bc8ee81ef1112086c2d384b281bf26a456c8abb0282299a042c06b00023ea40318003010e016c30e808501a6001c041c3170ec611bc26892270cd2020c2d44007a31a34f42f6800681a72b6455d88cf1499021619e8763111200d404240cf8d1e310440840a180b609b2035c0030c3a016c043806315de0d040358d3c81172a54565878b2025018e4178002805f1dd448c402384d61724095400982560982003c0071519000e01181f1018a000c111832e8007008c0628009000600bc13086a300c6083424483ab041a1a3c13081f1007a310c0d840638012008c0178261018a000c0008fa910bd01667d480a102ea015c0bb402f8006008c0f883ab01be00240008059041a018c01781b080c70d0429f83150f5e421409c876a80b3000400180df0c6a107c06e889f181e183c00b84c109fe0cd4245814480470024000870900b2008c06780b1033e022c0778c370d1e018c56840b1853e0c92045c70901a626d45578adf158210342f687510a2a213c42686930d2a2dcc61c86a501c60b04162808b055e05344b182a5196e02c2071c40d00261d6c65b891881a7034c2fc870900c7103461b884d01c61a4c34a8f111ff6321c3e7882b123624cc08e80630ba20b644428ab3051a0d9a071c40d176a30dc58d855f2272321c3e7869311da0fac08e40d395423eec54e40cf80460164004800300021c242978fa9019e2a141aa8a7114ea29dc34786a321d204ac64c8f6108ae116413840cf9f52033c5be8324819f3ea406783c1074e09ac19686a302563c0c32c886508ae116428c873505c20b02067cfa901de232c7d487091586265486e87d300c5008e02c80090006034c02c800901c6033c011898506aa29c45398a750d1e3ec4427840f03a5008e06780e30046069402c8009000600040a183c1074e0c2c19685e71f6211ec7fd8c870f9e0b044768907023a10240a48331025a03d20a4cfab02923f3a0a1c0ef1196050a077c98d0a762a7a067c05901be000c0008635019e3c7c5bb886714fe1f443d78db7135e03ba067c003004618d407180590012033c07a82e71ff6063c206855f041d063e2ff8057034a2a7452c83d904ae360c4028a2304ee04148f68a3e819f000c011863501c61afc0d2809b00b2037c00480010cba033c1d3830b0b920cc43a888690d4e321c0df82c0819f00043b180cf081a21343cd8f090c26228c21994290c65038e00180011f52178401180590012063c1aa83a7065a179c1e081a501c60cc462083410d22))))) (q (q (q (ReplayFast.packedGroup 6 0x38430e884b0d261a545fb884d07f212bc224821b0b4a00bc202821711f200dc4178cc306921c1c8e18b6715ad021e5fb8aed0af21b3201bc001076a413a017c0d31526373440440078002001c19280b3005e127c4b684d928e5001e0008007016600bc0438a9b155e0ff466a8349274e29b44b68b030dfe36bc5688e7115ea2b7c31a8036810f02cc66a8007005e04e40a18107010e050c38487750279041e01780b3000e335409c8107028700045438a9f0692179c9d38d3d14b225b4554413981663354003802f0272058404380010e121ebc4b68cf7028626445fd898082c304e40b0836d17ad05860008989027202cc66a8007005e1ebc4b68cf714ae17fc54493a7123a2734412882706960d3498687df227222ca09cc001016633540178a8706924e9c52c896d2661021e227813922ae2ecc7fd8b77010e350c8a685952b2504f622783fd027236bc8ab8bb3132a04f2083c007131205845454007800202cc0178007020e26d454d8aaf15a233541a493a714da25b458181d38dfe0d241fe806f1a7a455c1ee85e91c920a941028814837f11348a54107820602cc66a861b020e06fca3993310e660bac1b64107820e02cc66a802f0f5e0726359861b28e638445e487d10fbe0d6c3c987910fda15dc2be81a5002e48b4156829900f906fe059802f0e124fc40df86ff10822ddc374830e837f4f8454a8aa91352050a083c0b3005e140c3cd951300332f440004007800202cc01781071f52520432f9483000202cc0839481005e3ea432f800712da3354a398b771cf20db46298a4c800f02cc01787090bfe4d6c0df8d4303922a8452c8a3f153a3c0c0038515003107262278142837f2a1c52b8a3d15122a346a38c87009214547818328820f2bd40598cd5056e00bc3848b7710ce1f442c3836d0792050c55440b3800202cc19281fb005e04d42a740b38002041c0598a9b136a00bc09a8a6d037e2b4434785e706922bd444f81c915be013469e81410fa22c0c2ea8ac0839329b412b834915a2179c0e48ac100ae34f4581860321761ebc26a8731020a08640e6925314a507261a48ad10bce00fc74741bf800202cc017813514da2a6c4da81bf15be2bd47d482f4837f000409a8a6d04ae0d2424180f51d3a4e9c22d845d039242ea083c00101662a6c4da802f026a29b41a481bf15ea041c56f8d1b028234f456082931605041e536825706921d4c4da848309d22b0402b8b3b2176116c22e8105039a294c0839252839b00040f783b70c82055a0e4cac114da095c3a989b514a6133c083c399020e012416888050c8a16d42d58538837f2bd40aac18f020502ce05981028293155c000412d81d20552059c0b3025a2c743999164825b00040968149016600bc384813519623e8c3478daf227a179c20287670c06164c0e48918807f1d84145803e8353000403e868b0b1a1a1429e8549201d067eac2807c829300bc0a4818f800218d4023925900f610bc121889f17ce0cec7b782f1042a4c4c154807316c6303c38a92288293000401780b3026a4bec8b2412d8166186c09640b381a6120c017817502922a340c78a8b21d202cc89e87b71b5d02ce0008a8d1522262409a8a57013e2a5414980b2831f2a347818a9100022a340ba8fa91512520428a8799147a000409a813114ad05d60008753026a295a0a4c98909060524545817503071a3c6d7913d0bce0b6c4dc80b482eb00bc0008a91090604d42748a571512082451e80491b0600c612b803102a73e6c21a8874829300040178a910c6a011c92c800100f610bc121813517ce0cec8908f6f1dda024c98941458002188c2bf857702a647a43da8ed70125050e5d9813922ae2ddc09ed14d0b2a246209cc44f00dd045e406830a80c30d2408788290be217bc59f90bb2016117412d80610ca61cf46a587d50b6d038e0008649023d00be0178102818300042bb87831f8d00be017861b022e03040718afd154e2a4c56483fd069236bc18d40e3822e030466a802f01c62b4454d8aaf0dee1d2c1fe83491b5e01bc6908dcd18de0f741ef857b1c91038e08b80c101c6186c3a58bf70271038e66a8989150e1d2c0718f37123a01bc7e989c88183186c0608afd1526269409cc13d025b117c1a481391c1503060a1802f01822b444da8a9b0dee1d2c09683490f4e348441485e70d6605141048ac1034e294c02a8c9502ee05245364139a1122f2409c40c1828634640ba874b17ee346414e80c101c21e6c35994dd0c360514104805502ee029c0ea81a508be234a0bbc001113e0cf449f8dad01d505d606986f70e9637345fb8143090600bc5458d21016a05d4425884d0d32202205ac0d31b5e02d483b41758002034c3cd874b0dee051454484e3192a082451e80550292295c29a833d127e21743894149843e0bdc45c898a828b07dc070414395da2bd430d86f70e96191ca6e86e915220a74ac0834902733ff43f6412d8dee1d2cabd884b0d1e0302075c79b01c23b4440e40c18e961bdc6e6884b109a480420383b909ba04742fd8820805f00bc06081fb0a9e0c92060c02f24162fdc0758ef315362bf4536868309060d2437b82571e6e2cec115838716a620a422e85b5098a030440282c10fb20b7a075c02f24162fdc075861b02723354096813d028504b600094730fa2384434f920b0c6a011c30d94810c1e) (ReplayFast.packedGroup 6 0x1d2c0bd8bf70539006e19e889f0bc2342c3b7864900360294375808f0fe106d60008157026a013c060812513a24424224817715362b7c0da8afc82ef21a401386a31585055e0008135067a030444f8007071a086c04a8177045617843b78156845700040608135043605dc0038095067a013c44f838d122e015449f884d07f2484411381e71ece12045e9831d05120a3c10c8deb0e364b8a0bbc001067a227c3cd899300aa24fc0bb86b901d5086e000804f0182227c003838d0076274488488a5089210c491f85df07a21a7c35c848124d63744434842882bf000457e874b0d82135410d86431605055e42683f90455013e00080c1113e001c1c6804f1c6600ec32081ef00ae055c08d876b066a057c25b422b903e3c14257422397ee35c4201404f8182001c1c6804f0442025c05185e70d1e180c01683a103e1028e1d08a42812f0004110833d113e18d402380cf01460a247b38bd303ce3fac04b4221800219040f788a502bf3fac91f404f800204d40608007071a1acc0af804f09d201540bb80950002030402a893f026a0cf444f8007071a21341fc86f1044e079c2248f670902219c5e9831d05120a3c10c8deb25724bbc64a930682bf00040af88a4843b2fdc425913d0d2a2a2c13c8ac881830304081421b9ba20f82060c0070182074e1cf8a6281df4ccc00040c18002001c09a80ef024a00ec060891717ee232407a8ac681df0e8452440c18002034c060813504ce2a4430d81250076245c5fb8ac715da203c57a8ab72b021bdc3748d191f46136c28e82b508be06dc12d838a8183000409a8a91000e0e340e9891701de000471b80971ba2030210ac7611ae9083e2eb87e51035074e36b8000829f00044e881ef065a053c06885608387491400041bf94da1d74560417588920fa20b6c09700010586070884d1a7605841fe8a9d154e211454f416195261be439441518eae385209ec001113e0edc16581ef066a0cec41f84b1002e072c35c814f07a203cca9a413995da1d5c55b412995a2069c32d8ade824f1a7c8e94107850e000206fc0010d0a188c07e816d0aee174a047c09d0132199a030c3350779004e49d8000800f004c003805b075a1bfc0fd83490c3a20bc738826a806f221c2f08657226200be78586ea80270184009808f005e0ac4094875114822a746348ab2805f00dc0098061005e001c30e8fa901be1d4c52e8a57238a296206fc001000e00dc01785e1110e004c3a48d311e1600ca01bc01306d6001c02d8061020e004c017861d1d3a037c01b4107800e051c30e40df9d3a140c3cd8106811f00040098749005e037c0008007005e004c047805b03c23ea40ba875314ba295c533932d14bd023e0098061005e001c02d861d011e051a06fd1530bfd023e00080070c3a49e43a8803703c20ac454e8abb13222ac422581d2806f1d4c52b8a5907fa020a009c061000e016c30e886101be04a409c935b02a2058437f8037027a18845d983fd0026049c3498695011e0b920b0caa915b250f45264151952a1bfc0e141318a2a2dcc0984139800e016c03080df02520544017861d10c23ea46018139287e1a3c5d98aa90dfe04f20a8c0070c3a29249ad8a91154a05445d983fd0d2a06fc5778ad5054a004c5b982ae820f000430e830109aa317456340df80c200bc003805b020e04a410280df000e187437f943302c2534a102c0010ec6454a0f2d27b0001041e0008061005e001c02d81e1020e3ea40ba80070c3a05c409c8e89292d05d632b85e1110e2e4a083c001005e0784a898061800200bc003805b0c3a04d403081750bfe04340f28fa90bc220bc0b8820f02e21d243a98a5d14be1a3c08341e580c21d4c000802f026a298a086c03b0001041e0878c9909aa31340864061800200bc09a8483000e016c30e8861020e079409480df0dfe070c9ad80370c42081403094930e46297c22e8257009209d2098ca330261081651c87a114890796000800703ca041c017813500b618747d4882f02e204e41078e890409083e1a4947c840b299c6cb8ad883e323245214139980605c409c8a8c83cb001c02d861d0252051e56a85ed0d99041e000802f026a001c02d814713a200f441780df0dfe041a0a3c001024a00bc09a800700b6187401d81e501ea037c37f81c30692051a0f2c0070c3a0776563814396e22322017c007005e050c3a5805b01c240920a1c00700b600bc0708143000e18740ee913d1515077642591570ac9050e003805b005e050c6f5861d105e50cc2f68829069200040708a93152a2d9c637821907f20f2a0a1c00700b603846f5802f1eb202cc30e886117ee050c41781c322ae04f20e1ca8d151205862f6880c8287221c2f081c2827b2a840308a3e81675204000402f827a482c003891700fe00bc059413d800e016c0178deb0c3a2fdc0948171105225441a48139952a173c5454129905e001a083c0070c3a00f44178171105225441a4880d1511039e00083b503de04a445240b380b6021e070806b0c3900de5598061148100be00080d30906001c02d8deb01c2187401b920b10961a4c34a8bf7109a00bc202821711f202cc04389d101ce48045b384d50c1e18d48e18cc281670f541eb88291eda17d4337878715ee299c36a8b66806f001c01b89170e9601fc57640378002034c19e83b5000e2224241805b1bd6)) (q (ReplayFast.packedGroup 6 0x46689c811882a3034c16d800707a62a7c40485e71b063fec1868191030e1aa4304867b0aa20b120a5c00101ea195c5ea413da416006c092812d040623244278177153e2b242078459023104b634785650d26265452e8ac9024f3cdca6c8400802703d4028801b000e004c093866314da2abc5688d11000a04b209bd11b235104b657e80e1160638542fd86f91cbe473469086e6824f006c00980ff800e049c07f884e824f482c5fb8007000a4b640708deb295a17ec84a871b0e32373434c870f042d03fe0f983f9011b07f4046405980b22bd207acaf500a203fc07a812524162fdc06341198822272207fc01b00b305847a740518002006c092826700b203fc1e083a704a60c940939481065a179c028830b0a5a1d5c59e942f0c0e44e409e85c90256219c5e48385048e0fda028c001000e049ca4080ff064a094c02c83bb003601443b786570bc23ac44a0813718aa156c03e84cd075a008c22085a1223e0464096412781ae03fe0008059024a052ca408151010e0004a40812501fe050c09341518002052ca408059024a054407f808682a300043b785e10cae01442ad84d52902317405140ff80025204133801b024a2fdc4648a9f159244e484c839b01fd052e57a805901ea04e60318125027103d600d80f502fa2b5209cc0e7158d021e4da88c915a1016602c8086826f0c944a0850b05dd021e192801b074e001c2e48bfd10ce1a7c1ae84d880b300040038087290204e40028059034e2bf40a88ac080b3245c02c412788e22b2202cc001000e001407094810776099c09386b30c8221341fc814b0d0a01b4319837106e604dc11e91710bbe1bb2002c00103fa001402c8577078504e60008087290201443b786570bc225042ad84cd0882052c70d8622824f034c070884d03e606546f592e3044655ec38d8dcd187e17ec36d89c51575021e133801b024e2bd40b0813901a6038400383d3109a021c0f98411081e2bb4577839b08aa062c37c9147212a1b6a0b0c007021a04a600081fd02c1043600381fd021a0fd480c83f108922f2c23f88670c3e072c3e88128824f2bd43638126825315fc3c681570c59049e069801b04ce049c09480e103e62bb434c869715de2a9484c839b08aa062c36d91468253000400381fd0252058615d8d6722361ecc0d941298002001c0fe801b0776043480c83f1179611fc0e0861f039615fc0cc41278002006c49d8267153e2654564839b03190436000800707f2446c0e893968037000400388470002006c1928007076e1074086812701ae07bc44f84b1058611b43b5829e8037000400d83b7000e4a8420e8373042203a427a80d1259e04943e18127025207bc44f85df05861fec2b685a28253031c83b8994824f000400d8007083a0edc9508373042203a427a857309a6040c3178622813f2b0452d809f1575025606c8102808b138c12b86f71e363504690850f0da9006e0008007076e1074022884700360c94086805701ae07bc44f82cb058612c4236876b04d6049c04a401b8002001c0228847259e0edc20e8125021a015c13d801b03de227c16582c309621124236876b1806025409488c902562b0a00dc483000e0f4c04381dd0035021e06980e103e64e5c6768aed156e065457786f91b9a31dc40440458002001c96783b7083a049402288a5029e021c06b414f80020cf420e8ba108de2224a1b4087800e11a41338917010e050c00d408781a64e5c07081f315da1a6434b880f066d006e0008007083a07f458f8af5089212644344007800e021c00d813e828f3bfc000401b800e021c9658087000e04f40008147095209040a78001003618743478007071a213c1fc909d06f1053e0439337000d051e0038147010e4b2a0a3c007010e053c09e801b00b6051c0008007010e04f40709481000e021c281813c829f001c043813d0036016c01b8f58828f021c0b040a38e962b22043c007010e38cc0438007029e001c04380a3036a006c09281430c39039e2f38603005a2322051c0b302f6021e000801b0c3a001c0a38087009e028c2f3868f01ce090430184d51b69039e0038087003618740278147014602463478090810f00040a3801b00b6039c09a80d7010e006a035c0e100d5051e00081350036001c1c6805b1bd6051c027937b0e9603840e9c00103b221320a3c01b00b602cc30e80f5028d072652e83b3148506d61cf8a5c82f7074c00341579b2a00020a7c39f0415049e824814e818f2324563401b800e0e3400d92cb19aa183409380c702ae0794003839b150e2a9c37b834923bd055e0009481027d049e0008007027e4b2c063864102ae1d8c120903116c607ac093886882af001c1cd8007018e04fc09e80b307422a1c4c68aa7153e1d2c37b8349119220a42fd93310f36072209ec39b074d031e276800681831d2c52583b1154d02961d383af041500ee3c8879305d215dc2be85472501006e003801b0076013e1d083308077000400d81fb000e0e341cf820b026a035c4e882210a52031a00dc001000e0304027801b014a38cc8be81250076274460188c908750296000801b009e030444f8007071a38cc8be803b03de015c04a8f91096a48fc22485df0945025600089d1066a023c09e927107a1023e35a82c88037000402780c1000e04d40ab81b5012a4dec3a5808f1326006c3cd821c811f) (ReplayFast.packedGroup 6 0x4ec64b84d280ab001c03380130156011419e81bf02da059c0f4908509e615d426982650a4a148426080550396381414b402381c2001c009800500ce07440fe813d02da01f41f880f91cad006e0e881fd027a40640bc40158402061a009c01b0026016c00a8023075a031c44380b3105e14a413581130dfe045a063c0d70047005410280130036008c44381130bfe031a089c6570bc207bc5f381eb0de9031e0098861004620bc0598d1b00b60054102861d024a300c4648a5d15864bfc5658257251634f48e68743069a194c08986a519c1008e009861d024a008c10d8c03018d086e00a8f33040a008c13940d381a61b22108c0d30a39039606980e4800310b4000420381a60cda0fdc291000107be1d1800082b3056400041e983d200020f2c8a7000107867d0800083bb14dc00041db92da00020ecc5b10001073e4ed80008397089c000411f823e00020b3c1670001071648880008383274400041bf878a0002019c033000106ee8538000837306ec00041b7999e000209ac135000106d614d800083670aac00041a7908e00020d0c68b0001067e1ba800083332e8400040ed81da0002049c0930001011e02380008323361400040c9819200020c5c4930001061e06986da82fb4bac000417b81a62022033c067000105de908800082d71a1c0004161a6f200020a8c3cb0001052e91f80008287458c000414181a61dfa09ed11b000104e688e8000826f38dc00041159aae0002084cb8f000103fe5cf800081f303e400040f7963e000207ac377000103ce1b9800081d3109400040e7884e0002055c41d000102961b780008143090c000408784760002035c241000101161da8000804f0edc00040158026016c30e8861002a20bc0598d1b004e0cb41e08253075a09ac3a585ce804f004c4308015105e02cc68d805b0c3a009c01bd20b01c237ac425868f0d261a544148a5d15922b2ca7891471c260d345ec84bb0da9009e000801300b60054059882f0c3a04941dd8037122e00040138ac90c862b2a00ac01501ad00ee3a58736804720bc00940158002004c02d80e10c3a01ac00a920b109a0fe457690c7117900564ea80008027011400a832500460a7c00a8045064a004c102820b00360e9c092861b2272321c7fd823f11c6172448e93a7069a0452011c0070026081400a820b0ea6011401d83250036178401184cb0f5e02da022c03b002a0c940038013040a082c1e08753008a0c2c043814104d5021e10280a10995011605281028077035c00ac007002608140928045007626d45368ac1010e00544648ad10156050456f4015810e006c0038013040a011401d81bf0a4e2b045578a6d136a095c0a08adf0c821acc0508b0325161884a71850b0a1e18cc0828389070e114c00a40a1800202840fe81370115021e57a803b808a004c10285ff007601140038013040a021c07380ab0205039e00d92cb01ce2a7c4ca8a5d1562014489c8d8304ae485459d8825069a073a073c125028502ae000864101ee38c448584ff2a41021e000803b0026006c15b813924f24aac055883a8077040c00380450026081400d861b0076021c43387d101ce4cc4a66886910ce2f243ef87ed036e2472073c9af0115021e30d80070892021ca638505038a363c31081b910f5021e0fe9035011500ee00d8013040a0adc04388670fa23be43d7803a810f1154552405188aa2a7a022c013024a3ccc0228051010d02de000876103c21a2c18c80651aa608549758ed100fa05ac2b5406580021ebc842868b1e1d0146022801300363ccc0928051180623241c98a9e80a3000400d801303c24b2c0228f330a5e1c24092861b00a22a7c0bb8a5c80a3034c00d8125000e0f4c2f3868f0ece44f46d782db00a244e468880651792230448c8e190b2616243048fbd016e0caa032cd11227244f46d782db0bce1a3c3b3800707a6115c7fd810880a3034c89e8daf05b6179c3478767000e0f4c0a8830d1b063fec03286a9058a244c20b404580a2001c00980050089029600085e10cae1d8435987bb1aa6067a03bc75314c501460098f33000e006c09c8001056e078402287af025207f410a803b01d21324768404580021d846a99585223601f40b980f303764b5a009c0d3003604940288013074e094c1ed80a5064a039c19680450a5a035c2e48bc910ce01dc89c85e70ac204aca178385060a364a03bc32d0616006c10583a701fe219c3e88007099603d403b808a81ff14a41358b3d285e03fa022c01301ce0cb400d825300a2082c19283db074e049402285c9179221a409e91390d46321c37b891d047e34840d0413d90d21a7c43387d10bc2195c3dd80f481ff0f040038005075a31e472f835081eb0004105801b074e001c265891d025237440fe835b020a37a2073c0b3008b035c009c0510036004c13d813d01ce2bf45368aaf15822b4468889570089039e09e801b00a2004c13d92cb01ea03fc0a5884f10960b6c09280e717ee0582073c0e71591058600d812501ce046454f414b8036049434786950aca1a4c4ca8ac9213244e411c811d08aa2ff4479886703b6192a07fc01b01fd04f6000948101e9004e02881250026052c043852f00364b2c092920b025a04f4425861b17ee05845538a6502ef095c89c8d831ff6115462f8ce5047e0d340d041618036213c16d87a702a2))) (q (q (ReplayFast.packedGroup 6 0x154081403780b6001c00d8102805b406404786848057159c08e40238156066423780fd0376563407a400d80461874006805b0056010401b402b8046016c070800d002638cc42683f917ee187442586950d2637ac0158483081e0e040a8814d03a603cc10c8a4b14ca2bdc0688eeb01e201d4162402b81c200340098007004638cc4268bf70c3a212c34a869307a600b40bd8a6504ae4322011c02301c2003403c802b00b2120c044884a80b3026c03c402b80f2008c6f580e1001a004c00383d30bf201640c080691096213438d86930d2a0fe420782190056085c07a8719123e034406e8a6d14a62c0c10f928b0e420594a42800b017e44bc273409b804637ac070800707a621345fb81f30d261a54089408b844a2b4203cc0231bd60384006801300b201e41c081d280f337ac0708afd15ee33040ef4069805a2a9a02cc023001a120c2a2802d97ee37ac070800707a6212c4268dcd212a06540bd40238eea008c0348059002600b45218ad117c22b0a02cc007000a016400381fd002601a400680ab079e03dc34f844910d229b45298adf04ae0ea2034c0230eea00340348bf700f20224425884f05b600b454f8ad102322b22044c12d170501e600381fd00f2022c07491a880f30164034cbf7000e02ac00687750046036403c858b113e01a408b80131096213c3cd82db01120a2c2f0863d1da2005c07586f306fa1ffc25580c8811300343ba802300f2004c053802d03e207540e48ad11592297455881a51ff601247f788c280f300b45634069800e036424180130d1e018c3498695132a290c0e48ad11592297444f847d00d22ac2011c0070026003402980230b7a2fdc05a808900f2031c1c0809b0d26039406a87b3031503960728c870802426456b8fbb157103960098a6d14a62b7c0988ac081bb44e44e440d58c92178408f8db71da23b9c2e240c780f200345fb8007018e213c56a83f90e4a2bd2063c69515aa2bb45318af51a8e3cdc4e4408983a207f409e808907e902d60118007001a02d431a80471ba20c64829860f002a0d3c15d9085014a071a05ac0070036008c0068bf701361a4c5528aed14c6049c57a409b801a001c425884f0f360fe488a81c7011356340a8404b8452012a011c0230205021605581b308da09fa011c00d17ee120c042884b109e1e6c02580890c6e008a044c0131c66298c00383d310962bb43d381411492123455b4085800e03640098e33090617e43498695004618dc31a8ab715da298c57a8a4900d33cdc072404b81ba07dc0254023800e183c30980f91ba2005471282bb03663b4200ac1cf023e01f41598768801b008c00680150c3a37ac133882f01c207cc09d91d4805b179c347800707a602d442786030822103c01690771096164c0348239126223ac7de84bd0109005602d800d801a37ac070809b0046099c4258bf7109a245406381950bf611146e6871b002a20a2006c09b004604945fb877504ce001c063810d00262fdc00383d300f205c434790771b5e07c4688840f0c06212c06a85930eca24640348239001a3cd483f893111d602242d98122824b186c3ba809b0046099c0928bf7018e1a3c2f38daf10960b6c46480b520ee3e0c68880d50b2624643278217167a41fc38584dd040e249482b8742818f004c5218a9f15a2031c56441238ad2048a092c007013604360028129021a2bd204dc023000e120c2348125000e008c04d8469090605d405ac68f016a212a0bac007002602ac0fe83cf01ee1a7c0ba409b8906001c0118469013604966f580e1000e0f4c42586990d2e2fdc426811382f637341668afd15ee330436f40ff81fe0cf43fd81ed1ba2017a04dc007004611a4089913d0135045e23582b90375044e003802308d2120c04d80b58bce1a3c00383d3109e180c16d802d0b2602d204dc0d9000d008e089861d0136045c0118267002604946f5884b0d261a54426813b14962a9c56b8af714662dcc20794932b1d04ee34a86930e3637340c3820103fe20a42f6866f0f0e2b62092c05b0227045c081409b800e02ac02281bf036a04dc08981e90136049430e819908de05fc0dd80990425049608b8013008a001c0558023037e05b408981e9013604946f581d314962bf45f08ad6824b37ac2b986230d3e074ca5a8afc8137001c0b680ab008a06fc08981e909e606d410c8137022e008c2ba84d3020618740cc817f013614ac80693ea822f20bc0118117024a37ac09d81810ac618d47a741819bd62bf457b8cc1054504ee6f581170c36008c2fc826710962fdc09d92d9133d04ee42681950e36373484a8187047217dc1008828824b045c01182670026001c00d813f10961a4c34a8bf7109a049457e8aa71ff644e464383cc824b212c34a8693040613543078635154a063457a41178046001c0df816d036a086402a8deb039e18d40d7405582da1ecc02a402381c2016c01141138322059a063c3b10319008e070879b0046040c0098055027d008e011810280f3004c5578a3f17c22a82011cbf701c2008c3cd8055000e03840338267018e044c08b807901c21e6c57a86350312073c3078f93223d045e03e80f920a62bd2089c0e10eea063422a806f229a2bb448c8635008e553a063c0e10f362abc5538ffb0f521bdc16e88c303021a5403e884f07f22a9482980070b1e0aec04984f30aea) (ReplayFast.packedGroup 6 0x13430e800b26b6013c0f280d101fa41dc1f88a43153e2b2c6f89493130600ac2d282af001d013e0098011003a0134003800b07f204f4073804f110e177c4178d53049a409a027c01101061872026c039003a001c0058019009a04f43e181d8809b001c005801100260e04026861d03ca054407c8087009e20f42e380ca809f18741f783f1057e032c04c817e8073016c008401d800e004423781bb033202ac005801300b620bc444801d01fa06e407a816b1a8a084c43e809d066a0b0c31886e309162f9c96a401d8022222402d800708de06ec0cc861d0016004c00f8197037a35ac5f3801d02fe07140ae82bf012605aa00fc0ab09660b0c19d821301ea03e471440118026007c1988011065a013c19283c10016001c02c83a70b92321c62d8bfd0056219c5e482c1058a0eb43e887af03b61af46db820b242a4e9c48e824b104a0d3401c8105261a22fc25c90ee80b3004c00f8331064a002c00380ab022a082c26582570f5e045c04a80d717c2227c13581ab06160e64190863f00be17f4768401180b2007c192800b0026001c00c83810996001c00c820b04ae004c3d7831919ee05f40088219028e067a02cc01f0016001c08a820b04ae141c00381150416095c05580130f5e0c6467b817d00b2004200fc01f001601d4009813e80eb001c00981151c6501c603a8071159501d62b3800f801e0a9450b40718d1e36bc89e81a31f0500c62b98622803f007c08140218d1e1d840388f82803f00c4010800b002601ec00f89b514a62c0c55786ff1a22524c690802b00ea1f5439e8d890b5a145c31c878080eb0abc16282a51096213434b87f68057004c0eb845300ea0234243401f8c36002c009802b0a0a1a7c0448d1126b6022c5fa86ff0fa6007a045c0130116531c64388d3117601d4046c3f901a20792045c013062502264c68aa926621bfc42086e908ce0dea015c00b0e121a3c2f38daf227a1d9c16d808b1a223e0c2c9802b123101ee009800700aa01be6d783f9213a079202ac7af210a05e2018c103006200840058013000e194400c8381009a3d3c028c635008e0d5a026c07b014204e200cc06b0ec600641f68be701f20582018c10300161ebc0ed80210026001c1e9803126b601345688a4314ba321c1c094f100a2050c90a8bfd18be10d4433806f2056247434f824b104a0d343e8810502164c3435e823f05820b1445988eb0072053455881630972161470c81570351013600587af03b60084003831902fa01240268af4809318d402380490c25013615b914f0b0d01260a380a106ad00c600587af03b600840098007155e296451f8a9f19ee006c0448a9c8043002c0098007022a01542fc808d006e4d6c010803114da2c0c56f8d1b04ae02a412440318016001c08a8055011a004c01b935b004200c464586ff10822ddc37486888063299c56c8257194a013443183a88043001c2418055001604540468037011602ac009861b013613a404f802114da2c0c26782572516188410c813304ee03d440280d1021644ba010c08b1b06008402480308043299c7138b770c42008204dc08d0016001c08a85f2811b01540038483012a022e009935b000e0f4c0c140798b26050202ac1030016001c08a80550116063c0058007022a3a7404f94d715e90156005805500f22b44081800b000e045452e848301b23fec56381ab15620124a788d8305ba09d203cc00b0206063c00587af19ee004c00381150156120c06c8a63063205f403c8ab70113095c6c182dd0092054a03cc4cf00b308640a380f480ab004c5218155149100de0098a53063e2932006c5e703f1002e005800d0006004c0068331006e0cb4005805b075a18742f383c1131e0922005c00d064a01541d38309001a00dc1968013066201541d3825300b2001c00282810bce0c9489c877507620f0437b8a0f0dd21f3c14a82c11052254c4938931011209ac03c820b05fe002c16f845509ba210c3d692008017179c00580b9017e030c2b48561025e19f431e85e1032501e600380050eea099c03c4089800e0f4c095854b097d01e60098331074e0a041d883c10b920d2c34e88430d22034a02ac00d00aa0eb419284d900b200dc12980130f0a132c1278045067a0a2410c81e316ce1e6c4c94055800e0034055832500260cc402c808d17c201541354069913e045c055804501fd01560068037000e227c19680ab011a179c12986f710520d2c0098331050234843ba83c11ff6360c16e82c5030a0b8c34884dd08fa084417b830a807706fc0e7816c806f003401b83ad00260cc402a8069074e0ec403c8003001a094c0098331078217b408782d3069615bc1a68a33007501e600683a706120c92034c055001a00dc1d6801306620f0400380ab00d211bc444882f039609ac10585ed021e5214026862506960d343eb8a330ca501a602a800d006e0c9402c84cb000e01140c881b5026e0624067830b1f76106a02cc00d01ad015600680370c3a0c9426c805517ae0e9a02ac00d006e187419284d904a60154659820a80ab001c055800d006e187419284d9008a06fc0b680f3012615cc3654037801a015402d8037064a001c06b805904d602c4351946701c50166003805b064a18d42e4860f008e219c6e887d11b6e005202ac00d0082001c009803700b60c941988be104d6012c06b404180b6)) (q (ReplayFast.packedGroup 6 0x117c05787eb004e03ba002c015000a002c0008261018a437400080bb018a0cbc00190990fba1f7c003884b109e104400e40078006001c34a8693029a000400d8260803b0004001800704c202f400dcd4705890016000801d00160314002800c802b0004005832f0176031400d802906fe0054106800700061bdc3a7868f2af6536479b802b0aa5005600080bb018a00a41bf800d003a02b43e88025135e0052014c0010036003400e800b018a00a41f987c700ce0052014c001065e02ec062820d07e62ff435486a718da00a4001402b9c02000a00ac635008e183c6e8807d0b32447c00a401b8002002c00e83f300360004239400587e60012014c2c5227a001c0018d110179001600080050f8d007600083c701761bdc00e820d0052323c130402980160074014800d0002000c359832f078e03141fe82ec8053000c000820d065e47141e3401d8002001c001801d00160cbc1e380c507fa02ec6c1802922ae1aa435382c512fe02f2014c0011c22031200ec00100160cbc1e3800f001a0314743869f22aa0512007c0010ff20312005c001018a003c006802b0016000413086a3041a32a4141803d0f81002e000800f005602ec0068029003a03140058001000608342f3868f006202ea005c00101760dfc3a781f7001500ae00080bb001e0034014801d018a040c00080bb06fe1d3c025800a803b0004055889f018a01a40bb81cb02b600940f6844909820074015802f072100ae000802b041900be35d84c2803b00040c8803b03120072014c001001e00a4017820c806300041068b3d050500be00085e7022100ae619828280530004007801f818a004c13086a30bda00340e08120803b18641414013800200340e081b1078e0314057845f00263cb41bf4013808a025a007c00101760314006800f003a001418a80130002001401283150156227c05d8045067a072c28484c1011e007c130918f05061dbc60d8622803f000400180bb09860a0c07d941c803b0004007820d001a02ec37b80c5078e02bc00e837f003e3234130401f8002117c10487ea803b0004007820d01761bdc00f8001003a056c007800d01761bdc274828301f610da00ec001001e083400680bb0dee007400fc43904c1007602282210d661a1421180df265e052c0794013a32a0dfa007c419001b000439d400b9a260c52003c00106d1000e1d580018006004c003800b001a00043a9875104160c2c00c806b003a03d407e901901ae3c2c44385e100650006003800d0c3a000c009800f00b6007c01486811be60002014c00f000617fc0058fa900ed007e006800300b617fc003800b0e92004c055819908de20bc44481bb003e03f407a81b902d6084c6a283351ada3574318401f8026001c7d480119ad6007a007c00d0c3a003c34785e70016001c08a80130061003e003800d00b6002c00c8013022a01ac0018749005e007407a80fd20320fc423b8df123a21fa42eb800f10961e6c699881b06724b5a007c61d00c63c2c357400d8016000c003800d064a1d4c105811503b6111a006c00f001a002c3848003002217fc340894d0056179c3478035006e18144278029082201c201bd191000500d600187490026001c0d087af1aa60854016c13d00fa0e040db402b801e00440068007000617fc0058077000a00ac01680f5037220f40b9810117ce0852016c5e10026014c0018749000e04f4074801d0f86176c043821529be1b7445a402b8026001c07e802d014a0072008c00f001a002c009802b002201bc01740318c0a03446f981e4805f377400140118056002c035801d01ea034400890a30016003c0ed800d0ca10046005800700d6007407a80110056076c00680030e921a3c56892b921ba2b0c31e802f1a661b44039819c805f002c03580030e92007439784f109f603d407686608057002c006801100d6004c003802b01ea03f4016402b800e01ac001874901ce2d8a00ec0030e92001c07480e70069004600581db1e9e003e00680030016001c08a85ff00220074340868f0bce003c24183d30c0a00dc01480db1f06213c03c884a803b001c0558013110600745f38107042a0404016401d83da05a2008c00b0006001c08a8076801f000c0058007022a17fc0558749022e068418c87af1aa605f410a807d036e02140b7801701ee1254107400d8016000c3a48007003217fc27e861701f20522005c0030022002c051800d01221872006c02f003a000c008800b0146245c009802b26b6003c00680e1227a213412885410bca26f4816874b15ee2a9c20788c0801b004c9ad8003000e1dd4002868f11923e0c6d7913d001a164c38882db123100be00189172416001c017807f029d00be001920b067a001c05589170e92003c44f8d5d03961f44224886700571f8c001401180061d2c129400b8006245c90587490016003c44385e10c9234c4017400f8d8e000a005c00b001e004200ec00300260302008c0030e962452007c00b0006245c9058103000e019c00782bb03c2071c801813c801f18dc1df400b8006245c90580070322011409b818901ae000c9058041000e245c0228137032206fc0c4814f002605b42ee8167012603840da80ab25ae20c46b5817f021200c4970815e8007002c008805b0006002c026832d00220eb430e85e70782173a005c01d0026001c0088039027e) (q (ReplayFast.packedGroup 5 0x98430e85ed0022016c44e4011800202cc7d481b119d20a0a007c001000a016c18a861d000e003c0088013034e02ac0cc846f037603f410980f48027000413085ed054100460008005000e002c444805b062a004c05781a7033211bc00881ba802718740008614801f18c46b6400b8002001402d815b000e0984006800b019a00f403f81b106fe043c12b839d0046000485d83c680170004002800d0c3a001c13085ed0176016c18a86ff02b607040d8800b06fe1d3c67482830c92158a005c001000e0984002800d0362043c30e85ed00fe00266738282800f20bc002c001018a0014003800900160834009800d002a098435181ad0002003c0ed87610bc201943e890dc802b000400980c510e6000400680130016002400280c50f5e076c842826307e605f400a808100020dfc141875504ae0e5c03693650e62086400b8cff0361005e03986410c66046c2a68042802b001400487af03b6003400987610bc2354c10a81a1016e00b2009c001000e031400a826110be000400380c5002a098435180050016083400987c30f8a070c3e040138002031400380130e76001400a82610d46227c005820d0b2e1f6c7e48335002e172c6cf87c0802b000406280130e760c54002813506fe06ac4384013801202ac00580050f5e045c006889f0026005476887e5010a079c3bb8d8d0ff6085437980270499005644f81170f5e1e444d781590c7e165c260849b0bb215c40fd4013800a0024006889f0f5e02ac2c5801309423b42009c89f022e056431f84a50981002e0008007018a004c012885b0002001439d800b0012006402880e901420542009c0010012001400380c5002609843518cb9000209840fa81dc80270004004800500321ebc18c817d00921cea005c001000a001c062873b1f52063c18840098002000c00383c700120834347800b17660cba005c0010012001c00580af1139003e3bd828280170014003800900260004062800f0015004e0008007001208342f383e50002001409a837f078e0314006803f015e015c000825708be1fac0e681052359003e000800300420832004c001078e031400488010002007c003400980020f1c00380c5004a003c197844f001200040628025001e00140ed87d1001a18d402880470142110c0a8400f800200143d78cf7000e0314009800b80020c42003c10300020314002800700160154439400b8002001c19783c7001e0004003832f078e00140ed88f4800f0004062800701b20c540ad802500ba1cea003c001000a04d41bf80c5000e0c5439d84e910e1001e00083c7018a2c7400080050f5e04d41bf80c50fa21e442bb8001078e) (ReplayFast.packedGroup 2 0x500b6001c00180010c3a0834347815b1096000a003c001000a187400382610bda003c0d8810f0012001400688870016066a007c0b30019002e000800500b61874444800b001e001c13085ed0022004c05781a70156066423781bb0a1a03f40dc816b1a8a018415f40138002002c0078005000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449439 : (runProg 6 (evenMask 217) (s2449439,get4 s2449439 0) p2449439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h48 h51 h58 h61 h64 h110 h120 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449439 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2895 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z800 1),Z3981,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1487,Z2135⟩,⟨⟨(R u7 Z286 7),Z3293,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z4060,Z986,Z986⟩,(R Z1586 u91 91),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z472,Z3521,Z472,Z472⟩,⟨(R u7 Z1126 7),Z4160,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1741,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z633,Z3905,Z633,Z633⟩,(R u27 Z1339 27),(R Z1900 u69 69),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2911 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z850,(R Z3999 u48 48),Z850,Z850⟩,Z1510,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨Z315,Z3313,Z315,Z315⟩,⟨Z1022,Z4092,Z1022,Z1022⟩,Z1624,Z2393⟩,⟨⟨(R Z525 u91 91),Z3641,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1163,Z1774,Z2579⟩,⟨⟨(R u70 Z676 70),(R Z3923 u48 48),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1385 27),(R u70 Z1950 70),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3097,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z4020,Z886,Z886⟩,Z1530,Z2256⟩,⟨⟨(R u1 Z383 1),Z3375,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1054 u69 69),Z4112,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1650 1),Z2416⟩,⟨⟨Z564,Z3743,Z564,Z564⟩,(R u57 (R u27 Z1220 27) 57),Z1835,(R (R u51 Z2617 51) u179 179)⟩,⟨⟨(R u71 Z720 71),Z3943,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1418,(R u71 Z1997 71),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3211,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z4039,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1549,Z2272⟩,⟨⟨Z442,Z3425,Z442,Z442⟩,⟨(R u70 Z1091 70),(R Z4132 u48 48),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1705,Z2469⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,(R (R Z1292 u58 58) u154 154),Z1863,(R u120 Z2685 120)⟩,⟨⟨Z769,Z3961,Z769,Z769⟩,(R (R Z1452 u61 61) u157 157),(R u120 Z2054 120),(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2899 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),Z3987,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1492,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u7 Z296 7),(R u120 Z3299 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z994,Z4078,Z994,Z994⟩,(R (R Z1611 u64 64) u160 160),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z478,Z3546,Z478,Z478⟩,⟨(R Z1132 u151 151),Z4167,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1745,Z2541⟩,⟨⟨(R u6 Z642 6),Z3911,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u6 Z1915 6),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z4005,Z860,Z860⟩,Z1514,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3320,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1031,Z4097,Z1031,Z1031⟩,Z1629,Z2398⟩,⟨⟨Z529,Z3661,Z529,Z529⟩,(R Z1187 u56 56),(R Z1796 u115 115),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3929,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,(R u7 Z1967 7),Z2771⟩⟩,⟨⟨⟨Z161,Z3178,Z161,Z161⟩,⟨Z895,(R Z4024 u48 48),Z895,Z895⟩,Z1534,Z2260⟩,⟨⟨(R u65 Z396 65),Z3382,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1060 6),Z4116,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1658 1),Z2421⟩,⟨⟨Z568,Z3753,Z568,Z568⟩,(R u57 (R u27 Z1229 27) 57),Z1839,Z2647⟩,⟨⟨(R u71 Z727 71),Z3947,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1422 u91 91),(R u71 Z2003 71),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z4045,Z952,Z952⟩,Z1558,Z2277⟩,⟨⟨Z450,Z3445,Z450,Z450⟩,⟨(R u70 Z1099 70),Z4138,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1716,Z2480⟩,⟨⟨(R Z605 u5 5),Z3866,(R Z605 u5 5),(R Z605 u5 5)⟩,Z1306,(R Z1875 u5 5),Z2689⟩,⟨⟨Z777,Z3965,Z777,Z777⟩,Z1457,(R u57 Z2072 57),(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2903 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3991,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,(R (R Z2165 u105 105) u110 110)⟩,⟨⟨(R u71 Z303 71),Z3303,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,(R Z4082 u48 48),Z999,Z999⟩,Z1616,Z2336⟩,⟨⟨(R u27 Z490 27),Z3598,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u71 Z1146 71),Z1751,Z2553⟩,⟨⟨(R u6 Z650 6),Z3915,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1377 27),(R u6 Z1923 6),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 (R (R Z3050 u91 91) u115 115) 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z4011,Z872,Z872⟩,Z1519,(R u123 Z2215 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3325,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,Z4102,Z1037,Z1037⟩,Z1636,(R Z2406 u48 48)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3670,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1194,Z1803,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3935,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1394,(R u7 Z1974 7),(R u120 Z2781 120)⟩⟩,⟨⟨⟨Z187,(R (R (R Z3183 u58 58) u61 61) u190 190),Z187,Z187⟩,⟨(R u27 Z900 27),Z4030,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1539 27),Z2264⟩,⟨⟨Z421,Z3388,Z421,Z421⟩,⟨(R u6 Z1069 6),Z4122,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2430⟩,⟨⟨Z575,Z3757,Z575,Z575⟩,(R u57 Z1235 57),Z1846,(R u51 Z2655 51)⟩,⟨⟨Z735,Z3953,Z735,Z735⟩,(R Z1426 u91 91),(R (R Z2035 u48 48) u56 56),Z2806⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u123 Z3243 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z972 u148 148),Z4050,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1569,Z2283⟩,⟨⟨Z457,Z3471,Z457,Z457⟩,⟨Z1105,(R Z4144 u48 48),Z1105,Z1105⟩,Z1722,(R Z2485 u110 110)⟩,⟨⟨Z613,Z3897,Z613,Z613⟩,(R (R Z1317 u89 89) u122 122),Z1881,Z2693⟩,⟨⟨Z786,Z3973,Z786,Z786⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2080 57),(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2907 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3995,Z845,Z845⟩,Z1505,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u71 Z311 71),(R u120 Z3307 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4088,Z1003,Z1003⟩,Z1620,Z2348⟩,⟨⟨Z504,Z3613,Z504,Z504⟩,(R u71 Z1153 71),(R u51 Z1760 51),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3919,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1381 27),(R u70 Z1938 70),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u123 Z3085 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,Z4015,Z878,Z878⟩,Z1525,Z2252⟩,⟨⟨(R u1 Z376 1),Z3352,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,Z4106,Z1045,Z1045⟩,Z1640,Z2412⟩,⟨⟨Z555,Z3696,Z555,Z555⟩,(R u120 Z1202 120),(R (R Z1824 u44 44) u164 164),(R u51 Z2610 51)⟩,⟨⟨(R u7 Z706 7),Z3939,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1414,(R Z1979 u167 167),Z2785⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z909 27),Z4035,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1544,Z2268⟩,⟨⟨Z433,Z3415,Z433,Z433⟩,⟨(R u6 Z1076 6),Z4127,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1696,Z2434⟩,⟨⟨Z579,Z3816,Z579,Z579⟩,Z1277,Z1850,Z2662⟩,⟨⟨Z751,Z3957,Z751,Z751⟩,Z1431,(R u120 Z2045 120),Z2820⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 Z3255 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z977 u148 148),Z4054,(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1581 u91 91),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,⟨(R u7 Z1118 7),Z4150,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1730,(R u57 Z2493 57)⟩,⟨⟨Z622,Z3901,Z622,Z622⟩,(R Z1321 u122 122),Z1889,Z2704⟩,⟨⟨Z791,Z3977,Z791,Z791⟩,Z1481,Z2117,(R u120 Z2889 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2896 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z802 1),Z3982,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 Z287 7),Z3294,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z988,Z4061,Z988,Z988⟩,Z1587,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z473,Z3522,Z473,Z473⟩,⟨(R u7 Z1127 7),Z4161,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1742,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u6 Z635 6),Z3906,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R Z1901 u69 69),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2926 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,(R Z4000 u48 48),Z854,Z854⟩,Z1511,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3317,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z4093,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1625,Z2394⟩,⟨⟨(R Z526 u91 91),Z3644,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1168,Z1777,Z2580⟩,⟨⟨(R Z682 u110 110),(R Z3924 u48 48),(R Z682 u110 110),(R Z682 u110 110)⟩,Z1386,(R Z1952 u110 110),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3098,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,Z4021,Z889,Z889⟩,Z1531,Z2257⟩,⟨⟨(R u1 Z385 1),Z3376,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1055 u69 69),Z4113,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1653 1),Z2418⟩,⟨⟨Z565,Z3746,Z565,Z565⟩,(R u57 Z1223 57),Z1836,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z721 71),Z3944,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1419,(R u71 Z1999 71),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3231,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z949 u91 91) u115 115),(R Z4040 u48 48),(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1550,Z2273⟩,⟨⟨Z443,Z3427,Z443,Z443⟩,⟨(R u70 Z1093 70),Z4133,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1707,Z2470⟩,⟨⟨(R Z601 u5 5),Z3824,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1293 u58 58) u154 154),Z1866,(R u120 Z2686 120)⟩,⟨⟨Z771,Z3962,Z771,Z771⟩,(R (R Z1453 u61 61) u157 157),Z2059,(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2900 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z809 1),Z3988,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1493,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3300,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z4079,Z995,Z995⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u27 Z480 27),Z3547,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1139 71),Z1746,Z2547⟩,⟨⟨(R u6 Z644 6),Z3912,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u6 Z1918 6),Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 (R u121 Z3026 121) 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z4006,Z863,Z863⟩,Z1516,(R u123 Z2202 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3321,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z4099,Z1032,Z1032⟩,Z1630,Z2399⟩,⟨⟨Z532,Z3663,Z532,Z532⟩,Z1190,(R Z1797 u115 115),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z694 7),Z3930,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1390,(R u7 Z1968 7),(R Z2776 u56 56)⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z162,Z162⟩,⟨Z896,Z4025,Z896,Z896⟩,(R u27 Z1535 27),Z2261⟩,⟨⟨(R u65 Z399 65),Z3384,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),Z4118,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1661 u161 161),Z2422⟩,⟨⟨Z569,Z3754,Z569,Z569⟩,(R u57 (R u27 Z1231 27) 57),Z1840,(R u51 Z2649 51)⟩,⟨⟨(R u71 Z729 71),Z3948,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1423 u91 91),(R u71 Z2004 71),Z2796⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z953,Z4046,Z953,Z953⟩,Z1562,Z2278⟩,⟨⟨Z451,Z3446,Z451,Z451⟩,⟨(R u70 Z1100 70),Z4139,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1718,(R Z2482 u110 110)⟩,⟨⟨Z609,Z3868,Z609,Z609⟩,Z1307,(R Z1876 u5 5),(R u120 Z2690 120)⟩,⟨⟨Z778,Z3966,Z778,Z778⟩,Z1462,(R u57 Z2074 57),(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2904 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3992,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 Z308 71),(R u120 Z3304 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z4083,Z1000,Z1000⟩,Z1617,Z2337⟩,⟨⟨(R u27 Z493 27),Z3599,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u71 Z1148 71),(R u51 Z1752 51),Z2554⟩,⟨⟨(R u6 Z651 6),Z3916,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1378 27),(R u6 Z1924 6),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3052,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z873,Z4012,Z873,Z873⟩,Z1520,(R Z2218 u105 105)⟩,⟨⟨Z368,Z3327,Z368,Z368⟩,⟨Z1039,Z4103,Z1039,Z1039⟩,Z1637,Z2409⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3689,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u120 Z1196 120),(R (R Z1820 u44 44) u164 164),(R u51 Z2601 51)⟩,⟨⟨(R u7 Z701 7),Z3936,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1395,(R u7 Z1976 7),(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z188,(R (R (R Z3184 u58 58) u64 64) u190 190),Z188,Z188⟩,⟨(R u51 Z902 51),Z4031,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u27 Z1540 27),Z2265⟩,⟨⟨Z424,Z3390,Z424,Z424⟩,⟨(R u6 Z1071 6),Z4123,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1687 u105 105) u113 113),Z2431⟩,⟨⟨Z576,Z3810,Z576,Z576⟩,Z1269,Z1847,(R u51 Z2656 51)⟩,⟨⟨Z739,Z3954,Z739,Z739⟩,Z1428,(R u120 Z2040 120),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u123 Z3244 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z973 u148 148),Z4051,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1570,Z2289⟩,⟨⟨Z459,Z3472,Z459,Z459⟩,⟨Z1110,(R Z4145 u48 48),Z1110,Z1110⟩,Z1724,Z2486⟩,⟨⟨Z616,Z3898,Z616,Z616⟩,(R (R Z1318 u89 89) u122 122),Z1883,(R Z2697 u115 115)⟩,⟨⟨Z787,Z3974,Z787,Z787⟩,(R Z1478 u125 125),(R u57 Z2081 57),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2908 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z846,Z3996,Z846,Z846⟩,Z1506,Z2170⟩,⟨⟨(R u71 Z312 71),(R u120 Z3308 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z4089,Z1004,Z1004⟩,Z1621,(R Z2351 u48 48)⟩,⟨⟨Z507,Z3632,Z507,Z507⟩,(R u71 Z1155 71),(R u51 Z1763 51),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z3920,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1382 27),(R u70 Z1941 70),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u123 Z3086 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,Z4016,Z880,Z880⟩,Z1526,Z2253⟩,⟨⟨(R u1 Z377 1),Z3353,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1048,Z4108,Z1048,Z1048⟩,(R u1 Z1644 1),Z2413⟩,⟨⟨Z557,Z3701,Z557,Z557⟩,(R u120 Z1204 120),(R (R Z1825 u44 44) u164 164),(R u51 Z2613 51)⟩,⟨⟨(R Z709 u143 143),Z3940,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1415,(R u71 Z1988 71),Z2786⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3208 u110 110) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4036,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u27 Z1545 27),Z2269⟩,⟨⟨Z434,Z3417,Z434,Z434⟩,⟨(R u6 Z1077 6),Z4129,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1698,Z2466⟩,⟨⟨Z580,Z3817,Z580,Z580⟩,Z1280,Z1851,Z2663⟩,⟨⟨(R Z761 u48 48),Z3958,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1433,Z2048,Z2821⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u123 Z3256 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,(R Z4055 u48 48),Z978,Z978⟩,(R Z1582 u91 91),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z468,Z3495,Z468,Z468⟩,⟨(R u7 Z1120 7),Z4151,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1731,(R u57 Z2496 57)⟩,⟨⟨Z625,Z3902,Z625,Z625⟩,(R u27 Z1333 27),Z1890,Z2706⟩,⟨⟨Z792,Z3978,Z792,Z792⟩,Z1482,Z2122,(R u120 Z2890 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2897 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z804 1),Z3983,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 Z292 7),Z3296,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z989,Z4062,Z989,Z989⟩,(R (R Z1609 u64 64) u160 160),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,⟨(R u7 Z1129 7),Z4165,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1743,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z638 6),Z3907,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),Z1905,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z35,(R u57 Z2927 57),Z35,Z35⟩,⟨Z856,Z4001,Z856,Z856⟩,Z1512,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3318,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),(R Z4094 u48 48),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1626,Z2395⟩,⟨⟨Z527,Z3645,Z527,Z527⟩,Z1174,Z1783,Z2583⟩,⟨⟨Z686,Z3925,Z686,Z686⟩,Z1387,Z1958,Z2762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,Z4022,Z892,Z892⟩,Z1532,Z2258⟩,⟨⟨(R u1 Z386 1),Z3378,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1056 u69 69),Z4114,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1655 1),Z2419⟩,⟨⟨Z566,Z3749,Z566,Z566⟩,(R u57 Z1225 57),Z1837,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z723 71),Z3945,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1420,(R u71 Z2000 71),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z4041,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u27 Z1552 27),Z2274⟩,⟨⟨Z446,Z3441,Z446,Z446⟩,⟨(R u70 Z1095 70),Z4135,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1710,Z2471⟩,⟨⟨(R Z602 u5 5),Z3825,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1294 u58 58) u154 154),Z1869,Z2687⟩,⟨⟨Z772,(R Z3963 u48 48),Z772,Z772⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2067 57),(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2901 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z811 1),Z3989,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1494,Z2158⟩,⟨⟨(R u71 Z301 71),(R u120 Z3301 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z997,Z4080,Z997,Z997⟩,(R (R Z1613 u64 64) u160 160),Z2334⟩,⟨⟨Z481,Z3548,Z481,Z481⟩,(R u71 Z1142 71),Z1748,Z2548⟩,⟨⟨(R u6 Z647 6),Z3913,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,(R u6 Z1920 6),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 (R u121 Z3028 121) 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z4009,Z866,Z866⟩,Z1517,(R u123 Z2206 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3323,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z4100,Z1034,Z1034⟩,Z1634,Z2401⟩,⟨⟨Z538,Z3665,Z538,Z538⟩,Z1191,(R Z1798 u115 115),(R Z2590 u113 113)⟩,⟨⟨(R u7 Z695 7),Z3933,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1391,(R u7 Z1971 7),(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z163,Z163⟩,⟨Z897,Z4027,Z897,Z897⟩,Z1537,Z2262⟩,⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1065 6),Z4120,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨Z570,Z3755,Z570,Z570⟩,(R u57 (R u27 Z1232 27) 57),Z1841,(R u51 Z2650 51)⟩,⟨⟨(R u71 Z730 71),Z3951,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1424 u91 91),Z2005,Z2797⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z4047,Z957,Z957⟩,Z1563,Z2280⟩,⟨⟨Z453,Z3469,Z453,Z453⟩,⟨(R u70 Z1102 70),(R Z4140 u48 48),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1720,(R Z2483 u110 110)⟩,⟨⟨Z610,Z3895,Z610,Z610⟩,Z1309,Z1879,(R u120 Z2691 120)⟩,⟨⟨Z781,Z3969,Z781,Z781⟩,Z1468,(R u57 Z2076 57),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2905 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3993,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z309 71),(R u120 Z3305 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z4085,Z1001,Z1001⟩,Z1618,Z2339⟩,⟨⟨Z496,Z3602,Z496,Z496⟩,(R u71 Z1150 71),(R u51 Z1754 51),Z2557⟩,⟨⟨(R u6 Z653 6),Z3917,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1379 27),(R u6 Z1925 6),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 Z3083 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z4013,Z875,Z875⟩,Z1522,Z2250⟩,⟨⟨(R u1 Z370 1),Z3328,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z4104,Z1041,Z1041⟩,Z1638,Z2410⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3690,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u120 Z1198 120),(R (R Z1821 u44 44) u164 164),(R u51 Z2606 51)⟩,⟨⟨(R u7 Z703 7),Z3937,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1412,(R u7 Z1977 7),(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z189,(R (R (R Z3205 u110 110) u122 122) u125 125),Z189,Z189⟩,⟨(R u51 Z905 51),Z4032,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u27 Z1541 27),Z2266⟩,⟨⟨Z425,Z3412,Z425,Z425⟩,⟨(R u6 Z1073 6),(R Z4124 u48 48),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,Z2432⟩,⟨⟨Z577,Z3811,Z577,Z577⟩,Z1274,Z1848,(R u51 Z2657 51)⟩,⟨⟨Z742,Z3955,Z742,Z742⟩,Z1429,Z2042,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3247,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z975 u148 148),Z4052,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1575,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z460,Z3488,Z460,Z460⟩,⟨(R u7 Z1113 7),(R Z4146 u48 48),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1725,(R Z2487 u110 110)⟩,⟨⟨Z618,Z3899,Z618,Z618⟩,(R (R Z1319 u89 89) u122 122),Z1884,Z2700⟩,⟨⟨Z789,Z3975,Z789,Z789⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2083 57),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2909 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z3997,Z847,Z847⟩,Z1508,Z2185⟩,⟨⟨(R u71 Z313 71),Z3309,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z4090,Z1013,Z1013⟩,Z1622,(R Z2353 u48 48)⟩,⟨⟨(R Z521 u91 91),Z3633,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u71 Z1156 71),Z1768,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3921,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1383 27),(R u70 Z1944 70),Z2758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u123 Z3087 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z4018,Z882,Z882⟩,Z1528,Z2254⟩,⟨⟨(R u1 Z379 1),Z3372,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z4110,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),Z2414⟩,⟨⟨Z558,Z3703,Z558,Z558⟩,(R u120 Z1207 120),Z1828,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z714 71),Z3941,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1416,(R u71 Z1993 71),Z2787⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4037,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u27 Z1546 27),Z2270⟩,⟨⟨Z437,Z3422,Z437,Z437⟩,⟨(R u70 Z1086 70),Z4130,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,Z2467⟩,⟨⟨Z590,Z3818,Z590,Z590⟩,Z1286,Z1852,Z2667⟩,⟨⟨(R Z763 u48 48),Z3959,(R Z763 u48 48),(R Z763 u48 48)⟩,(R (R Z1450 u61 61) u157 157),(R u120 Z2049 120),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3261 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,Z4056,Z981,Z981⟩,(R Z1583 u91 91),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z469,Z3517,Z469,Z469⟩,⟨(R u7 Z1122 7),Z4152,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1733,(R u57 Z2497 57)⟩,⟨⟨(R Z627 u69 69),Z3903,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1334 27),Z1892,Z2707⟩,⟨⟨(R u1 Z795 1),Z3979,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1485,Z2124,(R u120 Z2891 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2898 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z806 1),Z3984,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 Z295 7),(R u120 Z3298 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z4077,Z992,Z992⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u27 Z477 27),Z3545,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1130 7),Z4166,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1744,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z641 6),Z3908,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u6 Z1912 6),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z4002,Z858,Z858⟩,Z1513,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3319,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1028 u5 5),Z4095,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1627,Z2396⟩,⟨⟨Z528,Z3651,Z528,Z528⟩,(R Z1186 u56 56),(R Z1795 u115 115),Z2586⟩,⟨⟨(R u7 Z688 7),Z3926,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1388,(R u7 Z1965 7),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3158,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,Z4023,Z894,Z894⟩,Z1533,Z2259⟩,⟨⟨(R Z391 u137 137),Z3380,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1057,(R Z4115 u48 48),Z1057,Z1057⟩,(R u1 Z1656 1),Z2420⟩,⟨⟨Z567,Z3750,Z567,Z567⟩,(R u57 Z1226 57),Z1838,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z3946,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1421,(R u71 Z2002 71),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z4043,Z951,Z951⟩,(R u27 Z1553 27),Z2276⟩,⟨⟨Z448,Z3443,Z448,Z448⟩,⟨(R u70 Z1097 70),Z4137,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1715,Z2479⟩,⟨⟨(R Z604 u5 5),Z3854,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1295 u58 58) u154 154),(R Z1874 u5 5),Z2688⟩,⟨⟨Z775,(R Z3964 u48 48),Z775,Z775⟩,Z1456,(R u57 Z2070 57),(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2902 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z814 u145 145),Z3990,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1496,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 Z302 71),Z3302,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z4081,Z998,Z998⟩,Z1614,Z2335⟩,⟨⟨(R u27 Z484 27),Z3550,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u71 Z1144 71),(R u51 Z1749 51),Z2551⟩,⟨⟨(R u6 Z648 6),Z3914,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1376 27),(R u6 Z1921 6),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 (R u121 Z3037 121) 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z4010,Z868,Z868⟩,Z1518,(R u123 Z2213 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3324,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z4101,Z1035,Z1035⟩,Z1635,(R Z2404 u48 48)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3668,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u120 Z1193 120),Z1799,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z697 7),Z3934,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1393,(R u7 Z1973 7),(R u120 Z2780 120)⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z164,Z164⟩,⟨Z898,Z4029,Z898,Z898⟩,Z1538,Z2263⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3386,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1067 6),Z4121,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),Z2429⟩,⟨⟨Z574,Z3756,Z574,Z574⟩,(R u57 Z1234 57),Z1842,(R u51 Z2651 51)⟩,⟨⟨(R u71 Z732 71),Z3952,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1425 u91 91),Z2011,Z2804⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z4049,Z963,Z963⟩,Z1564,Z2281⟩,⟨⟨Z454,Z3470,Z454,Z454⟩,⟨(R u70 Z1103 70),(R Z4142 u48 48),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1721,(R Z2484 u110 110)⟩,⟨⟨Z612,Z3896,Z612,Z612⟩,Z1312,Z1880,(R u120 Z2692 120)⟩,⟨⟨Z784,Z3970,Z784,Z784⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2078 57),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2906 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3994,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1502,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 Z310 71),Z3306,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z4087,Z1002,Z1002⟩,Z1619,Z2346⟩,⟨⟨Z501,Z3610,Z501,Z501⟩,(R u71 Z1152 71),(R u51 Z1758 51),Z2560⟩,⟨⟨(R u70 Z661 70),Z3918,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1380 27),(R u70 Z1935 70),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z88,(R u123 Z3084 123),Z88,Z88⟩,⟨Z876,Z4014,Z876,Z876⟩,Z1523,Z2251⟩,⟨⟨(R u1 Z373 1),Z3351,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,(R Z4105 u48 48),Z1043,Z1043⟩,Z1639,Z2411⟩,⟨⟨Z554,Z3691,Z554,Z554⟩,Z1200,(R (R Z1823 u44 44) u164 164),(R u51 Z2607 51)⟩,⟨⟨(R u7 Z704 7),Z3938,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1413,(R u7 Z1978 7),Z2784⟩⟩,⟨⟨⟨Z190,(R (R Z3206 u122 122) u125 125),Z190,Z190⟩,⟨(R u51 (R u27 Z907 27) 51),Z4034,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1543,Z2267⟩,⟨⟨Z431,Z3413,Z431,Z431⟩,⟨(R u6 Z1074 6),Z4125,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1695,Z2433⟩,⟨⟨Z578,Z3813,Z578,Z578⟩,Z1275,Z1849,Z2661⟩,⟨⟨Z745,Z3956,Z745,Z745⟩,Z1430,(R u120 Z2043 120),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 Z3254 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z976 u148 148),Z4053,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1576,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z463,Z3489,Z463,Z463⟩,⟨(R u7 Z1116 7),Z4148,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1727,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z619,Z3900,Z619,Z619⟩,(R (R Z1320 u89 89) u122 122),Z1886,Z2703⟩,⟨⟨Z790,Z3976,Z790,Z790⟩,(R (R Z1480 u89 89) u125 125),Z2086,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2910 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z3998,Z849,Z849⟩,Z1509,Z2188⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z3310 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z4091,Z1019,Z1019⟩,Z1623,Z2382⟩,⟨⟨(R Z524 u91 91),Z3635,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1158,Z1773,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),Z3922,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1384 27),(R u70 Z1947 70),Z2759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 Z3088 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z4019,Z884,Z884⟩,Z1529,Z2255⟩,⟨⟨(R u1 Z382 1),Z3373,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1053 u69 69),Z4111,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1649 1),Z2415⟩,⟨⟨Z560,Z3742,Z560,Z560⟩,Z1210,Z1833,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z717 71),Z3942,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1417,(R u71 Z1994 71),Z2788⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3210 u110 110) u122 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z925,Z4038,Z925,Z925⟩,(R u27 Z1547 27),Z2271⟩,⟨⟨Z440,Z3424,Z440,Z440⟩,⟨(R u70 Z1089 70),Z4131,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1704,Z2468⟩,⟨⟨Z596,Z3821,Z596,Z596⟩,(R (R Z1291 u58 58) u154 154),Z1860,(R u120 Z2684 120)⟩,⟨⟨Z768,Z3960,Z768,Z768⟩,(R (R Z1451 u61 61) u157 157),(R u120 Z2051 120),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z3292 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z985,Z4058,Z985,Z985⟩,(R Z1585 u91 91),Z2317⟩,⟨⟨Z471,Z3519,Z471,Z471⟩,⟨(R u7 Z1124 7),Z4159,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1736,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z628 u69 69),Z3904,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1336 27),Z1895,Z2713⟩,⟨⟨(R u1 Z798 1),Z3980,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2126,(R u120 Z2892 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449439 ok2449439)
