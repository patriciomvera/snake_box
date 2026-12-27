import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2462287 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (lf 100616656707747) (lf 118211393151171) (lf 136905372803241)) (node (node (lf 1695879) (lf 1089660) (lf 1695879) (lf 1695879)) (lf 4228259887) (lf 6376005711) (lf 811091)) (node (node (lf 118208171548823) (lf 92369177608216) (lf 118208171548823) (lf 118208171548823)) (lf 31339772813337) (lf 136903762026697) (lf 3375385)) (node (node (lf 4228112407) (lf 126457259802696) (lf 4228112407) (lf 4228112407)) (lf 34638576148511) (lf 13134568226422340206660) (lf 3342661))) (node (node (node (lf 303109) (lf 3473785) (lf 303109) (lf 303109)) (lf 57727649128485) (lf 12101424440460528091144) (lf 62129722712165)) (node (node (lf 1812111379) (lf 14227767303) (lf 1812111379) (lf 1812111379)) (lf 91882494582086001678942224) (lf 7583965261) (lf 208915598770236)) (node (node (lf 10330428900450345598984) (lf 11274764328) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8120639513) (lf 12765570287405265141786) (lf 3309861)) (node (node (lf 88521290514576) (lf 14362165334) (lf 88521290514576) (lf 88521290514576)) (lf 5033746499) (lf 13208364209916567371814) (lf 3178833))) (node (node (node (lf 79790579942186610048679940) (lf 1187845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560081976655523119240) (lf 50033081294923) (lf 110016382146554406048989228)) (node (node (lf 46732801155093) (lf 1015815) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834773) (lf 1744981) (lf 3449251)) (node (node (lf 10404224882845128286226) (lf 12080332852) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064487963) (lf 68725718556701) (lf 3178801)) (node (node (lf 55528894275619) (lf 131956831289446) (lf 55528894275619) (lf 55528894275619)) (lf 55531042054213) (lf 62129454243913) (lf 3391835))) (node (node (node (lf 1417349) (lf 14228168788) (lf 1417349) (lf 1417349)) (lf 3288703013) (lf 7315529805) (lf 1974385)) (node (node (lf 7822122132367603810436) (lf 14362001425) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 30239992635415) (lf 12617996332616565440534) (lf 3162383)) (node (node (lf 12684861595) (lf 136351656640566) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 193520355377184) (lf 3359035)) (node (lf 125906229502117) (lf 47833655337027) (lf 136904835916005) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 7896134315035445444742) (lf 8855486620552901755048)) (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 6375989319) (lf 2039929)) (node (node (lf 118209782145171) (lf 109961363914776) (lf 118209782145171) (lf 118209782145171)) (lf 8120639543) (lf 977398781112287384) (lf 3490073)) (node (node (lf 10805829783) (lf 13422788680) (lf 10805829783) (lf 10805829783)) (lf 4094107697) (lf 13134568226422339960868) (lf 3342663))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (lf 89464347826474012186542088) (lf 114912455614661) (lf 68726792478821)) (node (node (lf 3422740499) (lf 737287) (lf 3422740499) (lf 3422740499)) (lf 1080961229026328720) (lf 132505178595529) (lf 1711436585126035516)) (node (node (lf 119307280490633) (lf 11275026472) (lf 119307280490633) (lf 119307280490633)) (lf 136901614297269) (lf 8389369947) (lf 3309863)) (node (node (lf 2885984291) (lf 15301640282) (lf 2885984291) (lf 2885984291)) (lf 13356277955) (lf 128108608413863) (lf 3391829))) (node (node (node (lf 6198790635083801870468) (lf 10201636888) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 25841543503907) (lf 12175328513094859710530) (lf 1080994217999302828)) (node (node (lf 83418980840616371454885892) (lf 11274616849) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11363446580124630417428) (lf 1531270608053633044) (lf 3383707)) (node (node (lf 1286173) (lf 131953475846196) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 6376087583) (lf 3375413)) (node (node (lf 55528894341157) (lf 16643981418) (lf 55528894341157) (lf 55528894341157)) (lf 112713432342723) (lf 57731273269289) (lf 3408225))) (node (node (node (lf 1679533) (lf 1089626) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 100344827939109294114947140) (lf 62129856913489)) (node (node (lf 47830433718291) (lf 15301640209) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579666835947542) (lf 12617996332616565440534) (lf 3293455)) (node (node (lf 14832378013) (lf 14362001466) (lf 14832378013) (lf 14832378013)) (lf 8389107765) (lf 6778806339) (lf 3350935)) (node (lf 1368103) (lf 56630687899719) (lf 132506789404873) (lf 3539303)))) (node (node (node (node (lf 1597575) (lf 3473779) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 44535120453701) (lf 59930565173323)) (node (node (lf 401425) (lf 12080021511) (lf 401425) (lf 401425)) (lf 11879702695) (lf 114363102478534) (lf 206716307046456)) (node (node (lf 7896026205551422750854) (lf 125354526933016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3825639465) (lf 52232909905995) (lf 3277083)) (node (node (lf 2214846489) (lf 126458065109076) (lf 2214846489) (lf 2214846489)) (lf 1441185969645944864) (lf 127558718357668) (lf 3457353))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (lf 101716168335525) (lf 128106595131529) (lf 68726792478765)) (node (node (lf 84672462880915) (lf 15435874311) (lf 84672462880915) (lf 84672462880915)) (lf 3557187603) (lf 6107603027) (lf 3187075)) (node (node (lf 7969822190145161576596) (lf 131952670539816) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973658265) (lf 68725718605901) (lf 3457321)) (node (node (lf 6644097059) (lf 16643981402) (lf 6644097059) (lf 6644097059)) (lf 42336097181763) (lf 127558852591782) (lf 3539285))) (node (node (node (lf 368657) (lf 12080685108) (lf 368657) (lf 368657)) (lf 32438747488291) (lf 13826097355) (lf 62129856929871)) (node (node (lf 99516339626131) (lf 12214255633) (lf 99516339626131) (lf 99516339626131)) (lf 103366442524836) (lf 120960776315076) (lf 3260681)) (node (node (lf 2214830101) (lf 109963377180726) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 52232909938719) (lf 3506485)) (node (node (lf 88255274414894044026257412) (lf 16644014200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 125908377182403) (lf 66527500738633) (lf 3514795))) (node (node (node (lf 647185) (lf 15436128358) (lf 647185) (lf 647185)) (lf 12685025453) (lf 14832771277) (lf 13577312605488510992432)) (node (node (lf 47832446984211) (lf 868369) (lf 47832446984211) (lf 47832446984211)) (lf 12349530278) (lf 118761685827734) (lf 3227925)) (node (node (lf 1302559) (lf 868410) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 6913024035) (lf 3473729)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 128108608430249) (lf 3309933)))) (node (node (node (node (lf 873787397950718084) (lf 3375481) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 57729796874309) (lf 13355938164705535475754)) (node (node (lf 1450129) (lf 475143) (lf 1450129) (lf 1450129)) (lf 3288703017) (lf 62127843434569) (lf 16711884985)) (node (node (lf 84626873552489231146975240) (lf 136349643374616) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524279119913) (lf 12765570287955625001034) (lf 3359011)) (node (node (lf 2214830105) (lf 14228095060) (lf 2214830105) (lf 2214830105)) (lf 4765294659) (lf 61029942616135) (lf 3195211))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (lf 128105521160357) (lf 8560262138234951729288) (lf 68727060930637)) (node (node (lf 46730922074131) (lf 16107044871) (lf 46730922074131) (lf 46730922074131)) (lf 3959840803) (lf 5839151171) (lf 3260675)) (node (node (lf 1269787) (lf 12080070708) (lf 1269787) (lf 1269787)) (lf 833265998702641304) (lf 6241820701) (lf 3244331)) (node (node (lf 1351717) (lf 131956697071716) (lf 1351717) (lf 1351717)) (lf 55530505150531) (lf 66527500755045) (lf 3473751))) (node (node (node (lf 1286289) (lf 1089594) (lf 1286289) (lf 1286289)) (lf 10994736874783114616866) (lf 5167996997) (lf 61030076833871)) (node (node (lf 117108525703317) (lf 13422362641) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163456660) (lf 990910679573102740) (lf 3244301)) (node (node (lf 6241361941) (lf 125356540198966) (lf 6241361941) (lf 6241361941)) (lf 8389107771) (lf 193520355475536) (lf 3424567)) (node (lf 125906229436579) (lf 7822338331541218279556) (lf 66528037642281) (lf 3424613))) (node (node (node (lf 1433745) (lf 16107217008) (lf 1433745) (lf 1433745)) (lf 15906349229) (lf 15906611405) (lf 13577312604388730732592)) (node (node (lf 84023517546408279781031942) (lf 16643981329) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282282134) (lf 119311441764505) (lf 3211543)) (node (node (lf 6375612447) (lf 116561655005256) (lf 6375612447) (lf 6375612447)) (lf 4228341791) (lf 57731139264549) (lf 3490115)) (node (lf 56628540203047) (lf 127007083520195) (lf 136904835899593) (lf 3285391))))) (node (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (lf 127004935774371) (lf 127007486173379) (lf 132506789159081)) (node (node (lf 1433759) (lf 1187847) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 7449747535) (lf 811059)) (node (node (lf 118209782161559) (lf 98966247473176) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136309) (lf 119311307448473) (lf 3408153)) (node (node (lf 6375596055) (lf 13422641224) (lf 6375596055) (lf 6375596055)) (lf 11732412989545260630046) (lf 13134568226422340206628) (lf 3162439))) (node (node (node (lf 565253) (lf 3506553) (lf 565253) (lf 565253)) (lf 89462576903014139050622984) (lf 12101532526851584983048) (lf 68727060930667)) (node (node (lf 3422724115) (lf 14228185172) (lf 3422724115) (lf 3422724115)) (lf 132503030849705) (lf 7583965257) (lf 208915598639164)) (node (node (lf 10330428900450345582600) (lf 109962437656616) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279021593) (lf 1810525) (lf 3162407)) (node (node (lf 88521156264080) (lf 131955757547606) (lf 88521156264080) (lf 88521156264080)) (lf 6644359235) (lf 108202919607636519910162470) (lf 3211601))) (node (node (node (lf 79791760533807327459983364) (lf 1089553) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118005452542083208) (lf 58829979623499) (lf 110016824868412175078228012)) (node (node (lf 46732801187861) (lf 1106044) (lf 46732801187861) (lf 46732801187861)) (lf 29140480991253) (lf 46734814781461) (lf 3482023)) (node (node (lf 10404368998033204142098) (lf 125356405981236) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576115755) (lf 14832730268) (lf 3211569)) (node (node (lf 29140078370853) (lf 136354877866086) (lf 29140078370853) (lf 29140078370853)) (lf 55531042086981) (lf 62129454243881) (lf 3490139))) (node (node (node (lf 1679493) (lf 14362001413) (lf 1679493) (lf 1679493)) (lf 4094042157) (lf 6241755205) (lf 62129856946281)) (node (node (lf 7822230220957683957892) (lf 14362484822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307581975) (lf 1540282755446358038) (lf 3211535)) (node (node (lf 14832345243) (lf 12214829110) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 193520221159456) (lf 3391803)) (node (lf 6641602578041397330052) (lf 56629748359235) (lf 128108608659657) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (lf 127005338427555) (lf 8486430125394151096454) (lf 9150666052578913616040)) (node (node (lf 1187857) (lf 10201653272) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 7449731143) (lf 25233924200)) (node (node (lf 118209782210711) (lf 116558433779736) (lf 118209782210711) (lf 118209782210711)) (lf 31339772715033) (lf 1117012018962530456) (lf 3522841)) (node (node (lf 87971601793174) (lf 117661971955796) (lf 87971601793174) (lf 87971601793174)) (lf 4094107681) (lf 128108474179749) (lf 3375433))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (lf 89464347826477860678582280) (lf 128106595147973) (lf 59930565189709)) (node (node (lf 3422773267) (lf 1106010) (lf 3422773267) (lf 3422773267)) (lf 3691421747) (lf 941365585509941392) (lf 2040049)) (node (node (lf 119309428007061) (lf 125355600674856) (lf 119309428007061) (lf 119309428007061)) (lf 101717107875993) (lf 6241869853) (lf 3375401)) (node (node (lf 3422855203) (lf 15435874394) (lf 3422855203) (lf 3422855203)) (lf 13624713411) (lf 15571148998) (lf 3424597))) (node (node (node (lf 7379382255801213173892) (lf 11274616837) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 58827026571307) (lf 12175328519692063703115) (lf 131957301805228)) (node (node (lf 86321931657363) (lf 11275477032) (lf 86321931657363) (lf 86321931657363)) (lf 11363464594523139899412) (lf 12544200348022960848916) (lf 3178761)) (node (node (lf 2214830107) (lf 136351522422836) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051482) (lf 6376054863) (lf 3391797)) (node (node (lf 88253503491431971867082756) (lf 1015914) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 117111478853827) (lf 66528037642341) (lf 3440993))) (node (node (node (lf 918828892453732484) (lf 15301640197) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315365933) (lf 13758980293) (lf 62129856716849)) (node (node (lf 30238650343447) (lf 15302008932) (lf 30238650343447) (lf 30238650343447)) (lf 11437233557518980268054) (lf 119311441649815) (lf 3326223)) (node (node (lf 12684861589) (lf 737338) (lf 12684861589) (lf 12684861589)) (lf 8389107757) (lf 6778806307) (lf 3375425)) (node (lf 30239321546787) (lf 56630687883331) (lf 132506789404841) (lf 3359083)))) (node (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 57729259987013) (lf 61030076801099)) (node (node (lf 663569) (lf 12080701492) (lf 663569) (lf 663569)) (lf 1450033) (lf 1712209) (lf 206716307046456)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (lf 3825639449) (lf 52232909905947) (lf 3490077)) (node (node (lf 2214846489) (lf 14227947604) (lf 2214846489) (lf 2214846489)) (lf 1441185969377509408) (lf 129757741613220) (lf 3490121))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (lf 128104447402149) (lf 8560262142083443769540) (lf 68727060930661)) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 5704933443) (lf 3195139)) (node (node (lf 7969822186296669536392) (lf 136350717116456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280873) (lf 68725718605853) (lf 3506473)) (node (node (lf 3422904355) (lf 1015898) (lf 3422904355) (lf 3422904355)) (lf 46734143692867) (lf 15503769766) (lf 3359063))) (node (node (node (lf 630801) (lf 12214255621) (lf 630801) (lf 630801)) (lf 58827831894059) (lf 13691871426) (lf 62129856929839)) (node (node (lf 117108525670547) (lf 12215001142) (lf 117108525670547) (lf 117108525670547)) (lf 103366442524820) (lf 120960776315028) (lf 3326217)) (node (node (lf 4093911069) (lf 116560447045686) (lf 4093911069) (lf 4093911069)) (lf 4094124085) (lf 6376104017) (lf 3522869)) (node (lf 99517145063587) (lf 125907840344261) (lf 66527500738601) (lf 3539297))) (node (node (node (lf 647199) (lf 868357) (lf 647199) (lf 647199)) (lf 15906250925) (lf 15906513101) (lf 111225344864161882050265136)) (node (node (lf 47832447049751) (lf 1187946) (lf 47832447049751) (lf 47832447049751)) (lf 12349530262) (lf 14430027926) (lf 3277077)) (node (node (lf 2214846491) (lf 16107044922) (lf 2214846491) (lf 2214846491)) (lf 12684984476) (lf 7181459523) (lf 3506497)) (node (lf 56628540153895) (lf 98531217821735768159698950) (lf 136905372803301) (lf 3342701)))) (node (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 44535120437257) (lf 13355938164705535279146)) (node (node (lf 1712273) (lf 1105978) (lf 1712273) (lf 1712273)) (lf 62125695672361) (lf 7583965263) (lf 136904768684216)) (node (node (lf 10330320810210796666888) (lf 10201563160) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 66524279119897) (lf 12765570287955625000986) (lf 3178789)) (node (node (lf 270365) (lf 14362034262) (lf 270365) (lf 270365)) (lf 5033730115) (lf 56631493189671) (lf 3260747))) (node (node (node (lf 1630343) (lf 1105925) (lf 1630343) (lf 1630343)) (lf 128104447385737) (lf 8560262142083443769480) (lf 68727060930605)) (node (node (lf 46732801122323) (lf 16107233392) (lf 46732801122323) (lf 46732801122323)) (lf 3959840787) (lf 5839151123) (lf 3326211)) (node (node (lf 50031738724379) (lf 109963242962996) (lf 50031738724379) (lf 50031738724379)) (lf 1116994424628740264) (lf 8389369933) (lf 3309867)) (node (node (lf 29139809902627) (lf 136354743648356) (lf 29139809902627) (lf 29139809902627)) (lf 55531042021443) (lf 57731273498697) (lf 3490135))) (node (node (node (lf 1417361) (lf 13422362629) (lf 1417361) (lf 1417361)) (lf 1417261) (lf 7315497035) (lf 61030076833839)) (node (node (lf 117110136316053) (lf 13422960712) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 1761367) (lf 3260685)) (node (node (lf 6241624093) (lf 126456051843126) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 1585318752055590944) (lf 3473719)) (node (lf 99517413531813) (lf 8412634141899923931268) (lf 62129453998121) (lf 3457381))) (node (node (node (lf 1695889) (lf 16643981317) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 1695823) (lf 16175177937)) (node (node (lf 100615582834835) (lf 16644186232) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 136903762043081) (lf 3227927)) (node (node (lf 2080595991) (lf 117661166649416) (lf 2080595991) (lf 2080595991)) (lf 4228309039) (lf 59930162520133) (lf 3178821)) (node (lf 88858040197222780681601030) (lf 118211393167559) (lf 136904835899561) (lf 3342703))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 127008023044291) (lf 136904835670185)) (node (node (lf 1695903) (lf 1105937) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 5302214727) (lf 679987)) (node (node (lf 100615985488019) (lf 100065759117336) (lf 100615985488019) (lf 100615985488019)) (lf 3825655849) (lf 136903762026649) (lf 3424537)) (node (node (lf 6375858207) (lf 131954818023496) (lf 6375858207) (lf 6375858207)) (lf 4228358177) (lf 13134550210374361710628) (lf 3211591))) (node (node (node (lf 1122437) (lf 3539321) (lf 1122437) (lf 1122437)) (lf 89464347826477860678582308) (lf 12101532530700077023240) (lf 62129722712141)) (node (node (lf 5570207763) (lf 14362001415) (lf 5570207763) (lf 5570207763)) (lf 132503030833321) (lf 101553901283135817486237712) (lf 1711436585126035516)) (node (node (lf 101715094462613) (lf 116559507521576) (lf 101715094462613) (lf 101715094462613)) (lf 101717107974313) (lf 6241869909) (lf 3211559)) (node (node (lf 1335331) (lf 136353804124246) (lf 1335331) (lf 1335331)) (lf 6644392003) (lf 13208337187768711561254) (lf 3342673))) (node (node (node (lf 79791760605864921497911300) (lf 1187973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034123400) (lf 58829979639883) (lf 132507057823949)) (node (node (lf 83417800140907063963435012) (lf 10200743953) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464596172608782372) (lf 1531274456545771588) (lf 3514795)) (node (node (lf 87421711769747) (lf 126455917625396) (lf 87421711769747) (lf 87421711769747)) (lf 34638576115739) (lf 6376087639) (lf 3244337)) (node (node (lf 55528357437477) (lf 15436054630) (lf 55528357437477) (lf 55528357437477)) (lf 97926090784102505085681668) (lf 66527500755017) (lf 3318163))) (node (node (node (lf 1417373) (lf 14362386518) (lf 1417373) (lf 1417373)) (lf 7315267629) (lf 7315497029) (lf 62129856946257)) (node (node (lf 1237015) (lf 737297) (lf 1237015) (lf 1237015)) (lf 93694038668630720082395158) (lf 1540278906820018198) (lf 3244303)) (node (node (lf 10805813397) (lf 13422362682) (lf 10805813397) (lf 10805813397)) (lf 4094074925) (lf 6913040483) (lf 3522875)) (node (lf 8412490009117514285188) (lf 47834058006599) (lf 128108608659625) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 8486466157489704943750) (lf 61030211084363)) (node (node (lf 139273) (lf 11274616839) (lf 139273) (lf 139273)) (lf 7449600047) (lf 7449862223) (lf 206716307046456)) (node (node (lf 6715326495144419672198) (lf 117657945423896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279136297) (lf 1117012018962432152) (lf 3162395)) (node (node (lf 1318945) (lf 14227816532) (lf 1318945) (lf 1318945)) (lf 1441185969646010416) (lf 129757943210180) (lf 3408201))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (lf 89464347826477860678565896) (lf 110514274869385) (lf 59930565189677)) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 1080978823360118928) (lf 2031856)) (node (node (lf 6789122479188201341064) (lf 126455112319016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 51133398294605) (lf 3408169)) (node (node (lf 6644080675) (lf 868442) (lf 6644080675) (lf 6644080675)) (lf 111063963566275) (lf 15571148966) (lf 3473749))) (node (node (node (lf 7379454313395251101828) (lf 11275378728) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 58826892337187) (lf 113813212455107) (lf 130307430383788)) (node (node (lf 99516071190675) (lf 12080021521) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608667668) (lf 1531274456545656852) (lf 3211529)) (node (node (lf 1946378261) (lf 12080611380) (lf 1946378261) (lf 1946378261)) (lf 11584834534455803985946) (lf 6376054815) (lf 3424565)) (node (node (lf 88255274378863047984037892) (lf 136355548954736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125907571876035) (lf 62129454227529) (lf 3473761))) (node (node (node (lf 253969) (lf 15301910628) (lf 253969) (lf 253969)) (lf 90673421238059478307651620) (lf 15906480331) (lf 62129722499121)) (node (node (lf 47830836387863) (lf 15435874321) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579666835849238) (lf 14497276102) (lf 3178773)) (node (node (lf 14832345237) (lf 15301640250) (lf 14832345237) (lf 14832345237)) (lf 8389107741) (lf 7181492323) (lf 3408193)) (node (lf 56627600613411) (lf 56630687948871) (lf 136904835915977) (lf 3391851)))) (node (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 44535120453641) (lf 61030076604459)) (node (node (lf 1187977) (lf 12214255623) (lf 1187977) (lf 1187977)) (lf 3288719401) (lf 5436465229) (lf 16712016089)) (node (node (lf 18143619768341) (lf 10201415704) (lf 18143619768341) (lf 18143619768341)) (lf 8120639541) (lf 52232909840411) (lf 3522845)) (node (node (lf 270367) (lf 131955623329876) (lf 270367) (lf 270367)) (lf 1441184869865881632) (lf 1062977070777794724) (lf 3539273))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (lf 128105521160359) (lf 7969930299079227113608) (lf 62129722662989)) (node (node (lf 15944596496403) (lf 868359) (lf 15944596496403) (lf 15944596496403)) (lf 3691405347) (lf 5704933395) (lf 3219847)) (node (node (lf 7969822190145161576584) (lf 11275305000) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 6241820749) (lf 3522857)) (node (node (lf 87650737709102135901454371) (lf 126459138850916) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55530236715075) (lf 1908841) (lf 3408215))) (node (node (node (lf 368669) (lf 12214902838) (lf 368669) (lf 368669)) (lf 58827831861283) (lf 1679437) (lf 62129856897103)) (node (node (lf 117110136283283) (lf 475153) (lf 117110136283283) (lf 117110136283283)) (lf 101167217803412) (lf 118761551593620) (lf 3178765)) (node (node (lf 6241394717) (lf 117659958689846) (lf 6241394717) (lf 6241394717)) (lf 4094124077) (lf 6376005665) (lf 3359031)) (node (lf 125905424130211) (lf 125908377215173) (lf 57731139051561) (lf 3375461))) (node (node (node (lf 9961593105864873607174) (lf 1089642) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992677) (lf 14832738501) (lf 13577312605488510795824)) (node (node (lf 84022336846697872777953286) (lf 16107044881) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101167352037526) (lf 119311441764553) (lf 3326229)) (node (node (lf 2214846487) (lf 16643981370) (lf 2214846487) (lf 2214846487)) (lf 4228341815) (lf 7181459491) (lf 3522881)) (node (lf 56628003266595) (lf 113812943986883) (lf 132506789388489) (lf 3211631)))) (node (node (node (node (lf 73733) (lf 3424633) (lf 73733) (lf 73733)) (lf 57727649128487) (lf 57729796874249) (lf 13355929156955920744490)) (node (node (lf 1204243) (lf 13422362631) (lf 1204243) (lf 1204243)) (lf 7583703085) (lf 5436448841) (lf 68726792364093)) (node (node (lf 10330428900450345598996) (lf 98967321215016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825541145) (lf 12765570287955624935450) (lf 3195173)) (node (node (lf 270361) (lf 125358687682646) (lf 270361) (lf 270361)) (lf 5570601027) (lf 61029808136231) (lf 3342667))) (node (node (node (lf 1122313) (lf 1089543) (lf 1122313) (lf 1122313)) (lf 6789194545579406164104) (lf 8560262142083443753096) (lf 68726792429645)) (node (node (lf 29139004497941) (lf 16643981319) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 6107586627) (lf 3350935)) (node (node (lf 50031738740763) (lf 116560312827956) (lf 50031738740763) (lf 50031738740763)) (lf 1116994424628641944) (lf 8389369885) (lf 3391789)) (node (node (lf 55528088969251) (lf 15301836900) (lf 55528088969251) (lf 55528088969251)) (lf 46734412161093) (lf 57731273498665) (lf 3539287))) (node (node (node (lf 1679505) (lf 13422862408) (lf 1679505) (lf 1679505)) (lf 3288703019) (lf 5436448837) (lf 13503521126143398363182)) (node (node (lf 117110136348821) (lf 14227767313) (lf 117110136348821) (lf 117110136348821)) (lf 31339772796951) (lf 52232641372183) (lf 3293453)) (node (node (lf 85837127663781805736280084) (lf 12214681654) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 193520355475488) (lf 3506487)) (node (lf 125905692598437) (lf 8412670172895966150788) (lf 66527500509225) (lf 3506533))) (node (node (node (lf 1302663) (lf 16644087928) (lf 1302663) (lf 1302663)) (lf 3288719403) (lf 5436465227) (lf 16175145169)) (node (node (lf 118207768879251) (lf 1015825) (lf 118207768879251) (lf 118207768879251)) (lf 3825655861) (lf 119311441666201) (lf 3277079)) (node (node (lf 4228112411) (lf 13422510152) (lf 4228112411) (lf 4228112411)) (lf 4228309023) (lf 59930430971941) (lf 3195205)) (node (lf 88859811084653856798556166) (lf 127007486189767) (lf 128108474212521) (lf 3375473))))) (node (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 127008023109831) (lf 9150666052579048063144)) (node (node (lf 1695919) (lf 1187975) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 6375989323) (lf 203416228479026)) (node (node (lf 118208171532435) (lf 10201022488) (lf 118208171532435) (lf 118208171532435)) (lf 3825655833) (lf 136903761928345) (lf 3473689)) (node (node (lf 86441664369572614550798358) (lf 136352864600136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228259873) (lf 13134568224772871192612) (lf 3227975))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (lf 89464347790445215167578120) (lf 12101532530700077006856) (lf 62129722712109)) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (lf 797232803100295312) (lf 114912858317001) (lf 1711436585126035516)) (node (node (lf 101715094446217) (lf 117659019165736) (lf 101715094446217) (lf 101715094446217)) (lf 101717107974297) (lf 6241869901) (lf 3227943)) (node (node (lf 2617548835) (lf 14362312790) (lf 2617548835) (lf 2617548835)) (lf 97322144410151951708749891) (lf 13208364209366475784230) (lf 3375445))) (node (node (node (lf 110512261243017) (lf 10200743941) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034107016) (lf 58829979607107) (lf 132507057823917)) (node (node (lf 83418980732527781374738436) (lf 10201735192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464596172608782356) (lf 1531274456545771540) (lf 3547567)) (node (node (lf 10604478619) (lf 12080463924) (lf 10604478619) (lf 10604478619)) (lf 34638576050203) (lf 6376087631) (lf 3309873)) (node (node (lf 55528894308389) (lf 16107044970) (lf 55528894308389) (lf 55528894308389)) (lf 97926681079912863791333380) (lf 66527500754985) (lf 3375457))) (node (node (node (lf 1679517) (lf 737285) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 7315628109) (lf 62129856946225)) (node (node (lf 30238247673875) (lf 1187930) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835947558) (lf 1540282755446259734) (lf 3260687)) (node (node (lf 12684894365) (lf 14227767354) (lf 12684894365) (lf 12684894365)) (lf 4094074909) (lf 7181475939) (lf 3244351)) (node (lf 8412526040113556504708) (lf 56630151028807) (lf 136905372803303) (lf 3506535)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 1646665) (lf 61030211084331)) (node (node (lf 270353) (lf 11275395112) (lf 270353) (lf 270353)) (lf 91277957943850287122169894) (lf 14027448519) (lf 25233924152)) (node (node (lf 7895918115861830975622) (lf 10201284632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279136281) (lf 52233044189259) (lf 3244315)) (node (node (lf 2214846493) (lf 125358553464916) (lf 2214846493) (lf 2214846493)) (lf 1441185969646010400) (lf 129757943210148) (lf 3424585))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (lf 97318121824421) (lf 119310502109321) (lf 68726792478797)) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (lf 3557187619) (lf 5839167571) (lf 3162371)) (node (node (lf 7969714099905612644488) (lf 11275157544) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297241) (lf 68725718605909) (lf 3424553)) (node (node (lf 3422871587) (lf 16107044954) (lf 3422871587) (lf 3422871587)) (lf 1613893) (lf 127558852591782) (lf 3490133))) (node (node (node (lf 237585) (lf 12080021509) (lf 237585) (lf 237585)) (lf 58827831877675) (lf 113263389532354) (lf 62129856929895)) (node (node (lf 117108257235091) (lf 12080783412) (lf 117108257235091) (lf 117108257235091)) (lf 101716973625493) (lf 119311307415701) (lf 3227913)) (node (node (lf 4093878299) (lf 12214288438) (lf 4093878299) (lf 4093878299)) (lf 11584825526706189451290) (lf 52232909938767) (lf 3473717)) (node (node (lf 88255274414891845003001860) (lf 16107143280) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 117111747289283) (lf 62129454227497) (lf 3490145))) (node (node (node (lf 385041) (lf 15435874309) (lf 385041) (lf 385041)) (lf 11879686309) (lf 14027432133) (lf 13577312605488510992464)) (node (node (lf 47832447000599) (lf 15436226662) (lf 47832447000599) (lf 47832447000599)) (lf 101717107859607) (lf 14497276054) (lf 3195157)) (node (node (lf 14832607389) (lf 15435874362) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 6913024067) (lf 3440961)) (node (lf 30239724216359) (lf 98530627489893313900199942) (lf 136904835915945) (lf 3457387)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 57729259986953) (lf 13355938164705535475786)) (node (node (lf 1319057) (lf 12214919222) (lf 1319057) (lf 1319057)) (lf 7583703087) (lf 5436465225) (lf 16712016057)) (node (node (lf 31337759301653) (lf 131951596797976) (lf 31337759301653) (lf 31337759301653)) (lf 31339638497305) (lf 50033349713947) (lf 3408159)) (node (node (lf 2214830105) (lf 136353669906516) (lf 2214830105) (lf 2214830105)) (lf 1597507) (lf 1892455) (lf 3162443))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (lf 101716168319113) (lf 8560226109437932765320) (lf 62129722662957)) (node (node (lf 29138736029715) (lf 1106026) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 6107619411) (lf 3227907)) (node (node (lf 7969822190145161560200) (lf 100067638165556) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614182553) (lf 8389369941) (lf 3162411)) (node (node (lf 11208532131) (lf 15301689444) (lf 11208532131) (lf 11208532131)) (lf 46734412128323) (lf 62129454243941) (lf 3424599))) (node (node (node (lf 9887797121271134814212) (lf 475141) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 10994520702001000833058) (lf 5436448843) (lf 62129856897071)) (node (node (lf 99516339658901) (lf 1187898) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 120960574849172) (lf 3195149)) (node (node (lf 4093878293) (lf 12214550582) (lf 4093878293) (lf 4093878293)) (lf 4094124061) (lf 6241787937) (lf 3408183)) (node (lf 99517413499043) (lf 125908377247941) (lf 66528037642313) (lf 3391845))) (node (node (node (lf 1302673) (lf 16107044869) (lf 1302673) (lf 1302673)) (lf 15906218149) (lf 15906480325) (lf 13577312605488242360368)) (node (node (lf 84023517438318590189256710) (lf 16107315312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167352037526) (lf 136903762043093) (lf 3162391)) (node (node (lf 4228128799) (lf 1015866) (lf 4228128799) (lf 4228128799)) (lf 4228341807) (lf 1876069) (lf 3547567)) (node (lf 56628540137507) (lf 118210990497987) (lf 132506789388457) (lf 3244399)))) (node (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (lf 26940786647049) (lf 12101532530700077023300) (lf 1941613)) (node (node (lf 1543675923) (lf 13422878792) (lf 1543675923) (lf 1543675923)) (lf 7583703081) (lf 62127843418185) (lf 208915598770268)) (node (node (lf 10330428896601853558792) (lf 100066832859176) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8120639529) (lf 12765561280206010400794) (lf 3227941)) (node (node (lf 88521357631641) (lf 126458199326806) (lf 88521357631641) (lf 88521357631641)) (lf 6644342851) (lf 13208364209916567371846) (lf 3457357))) (node (node (node (lf 40134926082057) (lf 1106053) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123428) (lf 1663051) (lf 68726792429613)) (node (node (lf 46731190542357) (lf 16644104312) (lf 46731190542357) (lf 46731190542357)) (lf 33538661834789) (lf 6107586579) (lf 3416479)) (node (node (lf 50031738707987) (lf 117659824472116) (lf 50031738707987) (lf 50031738707987)) (lf 1116994424494424216) (lf 68725718556749) (lf 3457327)) (node (node (lf 55528357404707) (lf 15435907174) (lf 55528357404707) (lf 55528357404707)) (lf 55530505183301) (lf 66528037642343) (lf 3359067))) (node (node (node (lf 1286277) (lf 14227767301) (lf 1286277) (lf 1286277)) (lf 3020251173) (lf 6241787981) (lf 13503516619794991923246)) (node (node (lf 6641530511650192507012) (lf 14228267092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339772698647) (lf 1540282755446358086) (lf 3326221)) (node (node (lf 10537361557) (lf 131953610063926) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 1585318752055590944) (lf 3522871)) (node (lf 125906229469349) (lf 1630279) (lf 132506789404901) (lf 3359079))) (node (node (node (lf 1433735) (lf 1015813) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 5436465223) (lf 1085497268139327664)) (node (node (lf 100615985504407) (lf 1187964) (lf 100615985504407) (lf 100615985504407)) (lf 31339772813353) (lf 136903762043033) (lf 3326231)) (node (node (lf 6375596059) (lf 125357748158536) (lf 6375596059) (lf 6375596059)) (lf 34638576148527) (lf 59930162274341) (lf 3227973)) (node (lf 88859811120685952419553286) (lf 127008023060679) (lf 136905372803273) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p2462287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c2e1b486a2961303041634b0787822c162c08a6709892c0e12782550a36146409d813f088e110c5014797904e1e5a580c20904892bfe239846f0b192bf610585ac95f7101c2d54af9880a16aa364c6c915f2248c2e7897e95f3176c2e6892a8d931b244dc4af78b6a00a4015885d0baa16444364af5862e1fae01f81228d9326142ea89308a231a9c41586c90fd6202c30b85110d0d2bce1fe85aa95e313e42784aef8bd216b2576c3150d1d2bae50c868a95d32a843454791900a1e42573c61f0b192b962a2855c95c721cc314886a95a7297c40d4ab183d216b2549c3d509a929ae3d785870d8a1f723d4c1e905e90b7e3d4887b05be29ac2da8311109617ec2f7860110d621bc43b8a4f0fb21b0441889f710fd29ae17d8a87108e29ac431869b0a0a217c43f8369156129ae54388470fab13fc34d42df909e1ea443d8a6b05f62b4c34a80e5152616d416f8305109617ec2f78a9910d621bc42d856507d2293c3ea85a494d7218c43d87a905f6213c569869501ca29ac5494ae18b6a17e42f68ab294d716d40728305109617ec2f78a9910d621bc535885a95a72a1c423869b09fe2b4c4314acf8c3e19d23d4c87b0f52213c43f8369159e14a44334adf905e1cb2567c021003e2b3a56ec0e509dd2aee1b48a529537207c3db4a959402137a3d9c8390f651ea655d80e515a61a5435588770f522a4e54688528f5316d45438847066a0394420883b0042007400d8a9510960a7c116872d0d7e1ea4547885f01b604cc02685ed15362a4a54ac5b50bf617bc54c886b10de216c5278aa915292b4e5438847066a008c00e86ab10fe21dc34d85050a0e217c42d8a8f0a6e128c3d486bf0f1a1f2421084dd0ab12aee4318a87108e0cd427f869b0b6a0394010801d0d5628a443f887710be14dc37587a90f561afc360872d10621a7c319886b0bf6212c55bc29f04591f5651787d4952716d42fc85ed156e2a4a559cab310dd2ade4378ad310d52ace527886a953b0fa42cf4a75855629d2543ca9d157621ea375c023003e2a1a171c2e307251af603a86bd0dd52a7654e80ef10a603945598ab695b7128c2b04ab7953a03bc0728ab695b312dc2a2851a956f06744298a8d109e2adc1b4887e953b039454e8ad8955f1ea441787c8953b0c1c1898aaf10a52a563c6872d0046008400e85b5153a08a4213884b09462a52205c3a908152b6643180e50046007c00e887f033a048c38186bf0f5228a4543885e95af0ca434d4ad5833a048a569cabf149d2b46322806a8e6b1b1c39a472f903e1cba567c2cd159b2b243514a4f804600845274acb87aa1632564c9e90e992ac629b8ab1151d2b1e4f487aa958b15942cf4ac38aca1692560c2090b592afe554872c9577067455d4abd87fe16aa55dc321003e00745534ab9841229ba55bc021003e007409182cd0e961c0a55ac6c10f952ace1898aae95631ebc35186c510692abe546884e955b1d2c3b64a93804200742da860515251c2638486c510461a3a3a5c82f0e952a76011801d0b6a2a7421384a310ed2aae1ef8422955320bc3eb4aa78d1e048c552c82315471f44384476b8eaa20e43b54aa18d822072386c8270e192a7e40e881f0edd2a762f3860110de07cc4254a9b83e621ba54cc60514b92a5e31985b714552a563008876952708a44254a8f8046007c5474a9187ae01aa547c4af09912a3619482f295170d6435147318d861cc2544c6870e9220e44054a878a6e1332542c6a31507206c540c82f105929fe29486bf105a1a8a53ec4f70d3529ee10482f49473008c00f8a3894f31afc3f04a6b8aca29aa520ca410451292e525873094ef077c16847538d8e1d4a53ac2c914e71d2c35f8a7190361a3a537c32505e929b636287ae94d7008c010801d0b0a1f5c35f878d08460f7c2784a698992299e3ed88050f5929961648a638f5e29863e8875094bf20bc3d44a5d86661a6a3a7ca110e9d296e1ef85ae94b328bc40c4a5794321a4252ac81d103e2002529c5290d4529461f3859e949f15942c24a4d8f22292e40288208e4f205c39347618d921d82524c021003e0b22523c3ff146d29065208730948b0f5421e4a438e661e4e362879294831b0c4108692947f0fb426f848d0b3d28f61ff85ae8f0f1b9440b8786947712dc2a783ed09bd28e625884c8946f13d42784a358d22285e50b874a94670ca417a4a31855a0d7c1624a2f90721f7a516c3c10b0928ae2b28582945313dc277427d84fa095a513c5910b1e11dc323806a944b16442c7847707b1288e2b386210c31288610185ef0b5d287e2b386290c2d28764158a1b90721faa50cc7d7142f20bc40d4a1585ce16843ad87e5900a1f92509c0b3098d284636187da941f03bc1744a0d87821312505c1f305cd28063d986c90f4d1b8e00281c914011b5e37186b580ae1ad436b4a098c9e1682503c6b101762816357800494070014500c0570d5e209c36a49ff903227f641c875493f70f7c26f49f98fbe167a4fbc63313eb0da435049f387fe13b24f8c1f703f227be00280750d6620a437149ed8dc601d24f5c69f13d31b0441849e78b7e1a324f2c2090b5d278e2e5868c93c3035426a49df83a60b524eec0db09a9276e184868e93b316fc34549d7863e247a4eac9910b7e26524e9c9d31376270c2db89cc93a7274c4da85bf1371274e2dc85cb1381) (ReplayFast.packedGroup 6 0x309a3d5c81f0f56131262dc63318b5317640f87aa98b70f0462cc4c513d61eaa62bc66f18ab1afc3ff4c5393d2160a628c81f0fb11c1640f8704988b0aac58582fd1889313e1b480c106262c2c418881f0f561d341638685098d31362f9869a98972fa434f4c49903e1e3a623c4f513e53116418875905d11d7e3bb875e98871a243564c418aca18cc58d4c3f8c661a7a61ec3c1099930ee32788f29873128c61bc19d0ac530d626f859f18671f943dc440d81360254443807b087610f41e5840c9863307c3b84c2f8136026430f867e985b016402e854298572a2c541868c984b16d42e28c24985317842d647b7903e1edc26f4c278bf22912612ca4511b5308e25b854509be2d643494c2183be233a522c09b012a291260fc805100530761f48c1b8946107a60cc68b15a6131260bc5e3159530561f48bb317d6137a530c1df0bca16423d7c7af14c20b1a609c62118212c964798621164a30462b385828dcb1b9403a4c0f96561a2a606cbff18172a0c3454c098bbe1632603c0e502592ad62eb8ab5176530162a28bb6980706742ae8ab5956a1a4a593c323164e232a3e7c7d10f9d300603b888701b603540864bff8c461a7a5fec43511b52fee310858297f3287430c46bf8d7e20b434f4bf7812e025419a850517b52b3656682c495bf2b7c4164bf5833a1f6c5f9cbeb0ab92fc61af86a297df0d443514bed8b6a1a2a5f5c7b30f8d2fa6517882a97cf01dc4438125015a04325f2c6a3038e2f8e41b875305892f8641c87fc97bf026c04a85b50ba610f41ea88ea97bb025c04a82fb06060c3c46788c709f22f6e06d813697b31a3c47d4bd796561a325eac36917a715743518bd195021f225e7c097012a040c5e6c32f02692f2e2f788ca9793193c2b6859e978f0aac1624bc581662f02362c6c50f9d2f0e19e82d495e3040c5784bc1875e13525dfc1c714551e1e3c38074977b175c5d98ab50d152eee04d809507fe17b427d843a977313ec34d4bb7833a15725dac1f30b412ece251855894f307cc34385a114f220323acc81f0eb11f8e40f87e2976303045868690975f0c244694bad86a60d2a362cb830d8a201a5d5c7bb0fa21d725d4c7b5105e20325d3c7c90ab92e8e190819d0d1e157455acab510392a5654a87d6973307cc5b3c29f04552d861918b0096b31ecc40c4b018bba1a42535c0b301820b4c46747db81de138a360c3af16fa1a7a358c29f0ce1192625784c4871319243608507118e23cc47f86290711192635588f311ee188402d857700ba192435888fe8dab026404a86c3865a2c02360c57711b61b042da85cd16b11b0646d86ab11ee23cc5a086c111be23cc31085050712231a360c567095e0f0426487ad0d861f6c5b085868c9b2d0447980b30c9a231c47f85670c521b0446f85050a0623ec46d85d115d51b0636a88fb0a6e1a7c41886c10f561f643eb8b6711c51b5636a850711c6236c29b83c114d61f5a326c0b3168215dc02e805b172623fc3268ba311f60e24358c8f30ace2d042da809b01322e6429b88df0a02236c2e686b097331b54471869f10621b043d587d711be140446d85cd16b71aac47b47d7895e131a36ac4f716b6237c2c3853717310e264798567168223fc02e805b0aee193404d80990b061f5c3ec86bf0d821c0c3e487ff10622dac34f815b0a6e14ec46f850111b61a541c486b18cfe23da1c4c8831082022c2518b830cde0a0c131865100ae1b5435886e1033a0e2403a811d030615825d2c1930ac12c9e04c809505f60c3c5934ba391e6159c2bb8aeb174316d42e58b5895d72bac2c14b9f8d2628642c14b9d841a16ca5cdc20d0b5d2e6653384cc972f067456d4b9586421a3a5c9cb6111e52e360ce838e8eeb29cc16646c78d8e1dd25c4c4af0a6e2e442634b4191e62d0435f87e1164a23ec5c68b8897232b1c3534b898ace06e45c488cb038e233c0dc805b00b20dcc1684b8f863a048a5c6cb250d3223ea5c5c2b305d12e2604c8095047a091c0f485b50c0217bc47b8a0911dd27a64f487d8970f0ca41684b85894619ba5c1c4a30cf12c965a086bf10362c925c0c5b90d152c960dc8099012a2dfc465868b0b6a2c925bfc5d30d152df629184d696f70efc2c04b79876a0f842114b77897228125bac19d02392dce0778b7186ea0ba25b7c6290a6e1a7a5b6c523075e135a5b5c6290d412da60f985a496cf13f427c88db163a237a5b2c4b3096a280a5b1c5670c560f0c2c047558eaa20e43804b618c5223fa5afc0b305a92d76159868696b713ec27b88db0782237a5accb4911ed1ace41486b296af06741ca4b55817a066408e4b5383361b5e36b807496a3099c5a7c26107192d361ef84e4969703bc2724b498136026402e805b0c9a19fa5a3c26704c20e524fcc3e9094619bc3fe883913f12d1615582e896832d044794b43832a0df41c94b41905a23fc3148b3f8d3e14a44734b3d8666091a59dc353071d2ce609080e509e52cde0ce8120966b0c54156835305892cce10482f896631b5402b4b2f86d20c543518b2d95061a3a595c9eb10392ca635f882d16152c9e122820911a52c9612382fb0d1d2c8e2578b218182131a58fc5f10646232a58ec5d116370f042c04b1990361a2a58bc31b0d1d2c5640d8b138d7e20b44fa4a058d622812588c3e909bd2c365868822961f20d4586ca6d098d)) (q (ReplayFast.packedGroup 6 0x333e667891f060e2402667c31d060a2412666c6230c6626da637c529135122ee48780ef12ad222e44588bb0d3d2c96461854309a1230e26a816d09a122fe08482f291771a841af8529128122de29487ba9127004c44948b397e21a7c3198942915f0d7c319889b11572b2435048a7807600e42d948a38bb21a3244fc903065e24da44dc1c71461225e2db892c91270354447c2d505a609d40f2488b90721a7a443c501110b17b434d4881855a0c440e382c490eb0dd4182838c90d31404422c5f90d3520fe0ce831d072920ee1598375060a07cc173876b071920e6294896a905f071451548298abe200c33c48278556333240fc5bd18dd205e2e58b24803321e400c481590ca2052409c8611025204642a8810901f2204407480d90fa2032405c8751015201642e88048ff321443fc47d190921f423e2c8710f891f0e43687c28f8321343e047bf90b21efa3ddc8690f75022642280888f3f21143cf479b90861e6a01ac02500691da600d8768809b00940264049804a0122025c0250095010e0468042808302340204045811a0112021c02d008501060168040808b00b40224089907e0222008c0110111003e0078088801b003404440199176006240ac8a70031204e45180189023225c00c480f91860062406c8bf0031202e45b8018900b227c00c47f9912600623e8c88b00311f1645980188f8722bc00c47c1911e00623dfc89b00311eee45580188f3f221c00c479b910a006203fc07f003101f603e8018807700ec00c40398072006201ac03500311da641d80188103020400c4037806e006202bc76900ad00163b480048dff1da437f46d38ed21b4a37ac7690de901d63e280748d771fe435d46b98ff21ae23ccc7f90f351b463fc86d08d6f205c35b471f902e1c7a37dc8170df51bc640b86f08d9f205c367477990521e6238ec8290e391bbe41486ee8e6f209c39b4723904e1c8a37bc8270ded1c4e40f87128eef20bc406426d905e09b23b2c82f0f811d8e41787628dd320e437441b5907206d239fc8390f7d05763bb815c8e7b1ddc3b2470b8eee1c2a1d3c7d1074d1b6e3e886da8e331f443e147178fa21eea234c80508d10a3e402828e8d0f2054343471590261a1a389c80f0d0d1ba640586868dbf204434344698f3e11a21d3c779074d0a3e39f828e84db1cf413641b58e3206d20c3c717030d057638a815c8db71c4c0ae40758dd201d202bc6df00ad1b6636c80568d771b6c02b40058d76001235cc6b900091ade35b8004960f16ec58349f1806227c2620c5c118812ec618d8bb08d5f00843574c838aca320a5aac31316a92efe2de8bbe81ef00bc07b42a181220a82063c01f018d032600f80c883a300840e841cb8042072a0e7c021039d073601081cc81f300bc07c40f5805e03d20fec03103f907ee01881fa83ff00c40ff43ef80660fba1f9c03307e50fc601983f0878f008c1e343c580460f12021c01d0085010600e8040894b024c2524045803a0112062c01f01892f3e2fc8bb88dab13fc5e7440b8076102a256c5ef0da9102601d8408809b00d402644ab813612aa235c09b0959037e01380de81c3009c07040e3804e038a153c099054d012601a80488347025c0d1404b806a012a13ec25d04f9043601b810c821f00dc087421180720842088c03702210f6601583d88553026415441a1812e068210ac0390429084e01c821287bb00ac1ee43db80560f6a0f3c02903cd079601481e483c700a40f1444f88d6113a5a6c5fb0d3516c617682e903d21a145a685b08d5f15942b78571000a073435788270e35333634182b50396160a665c19d06260e3a664c4070b651fbe40287ee998f2cb45b54cc5808e04da52dc1e914b51d3640f874c8fdb20bc3f6481d903e2074347482d8d1e20b440d4cc3896e262a370c6e100e9330629e83710d4532fe146828b05cd32f605e8371058d1b7602b87c50db932ee25b84de99732ba44004cb78c461a8265ac529131932ce1d7841e9007200c40287cc99632a043da478f903e1e3c2124c93992619ba657c565131d1ace3598004995b14a45ff477f902e1dfa655c28104fe0b9a654c7a30efb20a43be4c9b8c66326a653c3df0b553296294869e905b20bc41686a0994707dc2b885a09943188c4c94c9f83d208f264ec3df1939325e64b859e993b124c21a4c9b86a21a825f0c66f0fbf2f843ef4c99896e263264bc68109c932563388c938d42324654087fe991f0f4c2c64c8d8c3e19e2568c64715a11e0e4138782991708241784a178b9e1ac211cca17058908de11c8237087932262a5856108fe137a643c10309dd3216251864f0b82188c3374c838b721a3452c85a499030b54168816b01c131fe1ac8970944b28940158590960f15945834c7d860a31ee1598c7986ea0b9a582c4b1160920364068686942b15b450a4c7783aa163a63ac02700561352506c4b1141931ce15682ab129d31c627b84d298df071c6378bbe975315942b389be96bb2d745d487da8dc3209c3704c6f8e9e0b12227c3ab089d31b64d8850112f931ae3438ba909bd1bf6013802b09ad1b9e03a80f50dce1fe437e4c69855a0b12533c4c514ce1612633c2ab141d3196314869e98c7128c30f89eb853e19e23ecc58113d61f62625cc4b0b3d2ff604d809507be0fa45fe4c618b6e160262fc81f075e1f642c04c278a02) (ReplayFast.packedGroup 6 0x3a662a584e6903f0aac1b4881e9d2f0d6441d4e958cde29543464e9383be163a748c29f0bb219da747c3690622071c7424e8d942e3a2e55487fe9c83159c7208c129d130db40cb83949d0f0ba4735837d0dc13a16628874d0b063a0e34182c49d0311641e24e7f9c821602371c1c10dc539f61b7863f0d4139ee2b582af0eed39e619482f09cdf00cc7374e7789ee13b2737c6b51cdd39d63ef86709ce70d7c2978e71858e298c2634e6f891239b60c289ec9cd70ba414482ea9cd312e41f084e49ccf082419682429ccb02dc15882c69cc70da4189874d18a20b3416280bd016e1a0c15785830b0a18f431f83b514052a4626984d502de2a42504c56d141139862e9868c9cbf003c00880369cbb0ebc2684e5b87ae302272cc093011a109c46c4e578962146a72ac0ad01bd394e2e5892a9ca3175c3454e4f81ca12bc2718e4d96b21a3a725c6330cdd3926415873f0a311cf639e88369c8f29b438a4b0986262c22722c5cf1827071c6094e4394c61322720ca110dbd38fe60f866e9c7b024c04886769c7731442c14e39806600bc2724e378ada1dda71ac0570f49281e5038b309c6718842c04e318bce1a6a1b1c53d06c61a8a717c29b0cf138b61b08e2b8c761a8208aca9b18ba35d408a87d69c53317454d87cf0fae37346ba4e2797a21a7a712c5e10b1d388e18e819d072538860f98cf89c3f36f45f84e1d8bf20f542c84e1b8d9e1b6270cc19d018d385e36387d29c2b15640bc85629c271284232866e9b0706e46c14e1189621312707c19b02b21572706c4f509a1382e04f80f69c13141c4224e0795021d5a702c4a31245380e2c785930bf20f62564cac917e1380656482c69bff12e426f4dfd9a9e23826fdc5291bf32fc45e885589bef14a45f84df5812633ca6f9c5e10d35363e1898d8e9be312bc26f4def8f0a0fba442c50711092f3608184ff179927ce27d89f29bdb1cfc3e34d2986a634a24fdc9fb0b5d37ae2808dae9bd31bc40634dc98a6e37226f0c52b1bc1379e4e48567137537961a98cca9bc7128c5d981550ac1127e24f86250cdd378609d851a9bbf00fc2114ddd8ac2117c2ae4ddb841e16ca68ac033005a345444e4dd98b8e07cc34689ff19f1375e2f18abc9b1f0ab46c74dd5892e0f942124dd388c21b5a6e8c3591719373e467800d0022003c3fc4b659b0e0f0431e81bd16ca13126e6c1150ab932d629b8cb49b9705a409b4dc9965a2fc26e3c1850a9627b26e2c5650b7a1612539ca73058d370e00787c09b83003c4064dbf8d1e22f26dec8350f9e15726ddc09f0976138a6dcc4970ac136de0598c70950f007c00e8a87023d36d61ea85949b67040c0994db18ea22a8c08f4daf87aa134269fcc691a7e36b60dd8a029b5712ec05384e29b530f442684da7896a02ec2634da58fca1b7a6d1c48b09bd36663708d9913d936862b389469b3f06744814d9d87be107a6cdc5e9157936561e08d951831366659883b70d65365e2b585690d65365625984b50d65155e2ab84269b270ebc2c84d919a4a101451241ed818602ec59886d9140a1b3c0f680430451363e1a98d769b1b040c27e83ff09e1362e10684071ad5362604680910459361e1e085d5098a1a04516428385060a2c1124d85896a02ec58643b789660edc2624d83875e164a36ac8d3118e1b544714d81878216226bfc567134135f6250855e9af713ec21e4d79896615cc3894d778182332c55682c69aeb12bc2714d7386a606541c74d71895e1c4a6b7c2ad06ba35b606182c69ad7004400680389ad300fc1154d438b2216340db8d429acf00fc2134d658bbe163a6b1c635094219ba51ac1c70ba628d46344d61838e1622586cb0d0d1d357e2968d029abb14e429a86b49a7f0ab469f44c38d02130c2c24a65818229945904d5b88fa11226acc4b3096a28126abc4bf0d6d355647688b10dad354e2ee897e9aa310442ac4bc595521d2c2c28bc50591353e27c8c869a9b15cc25e87769a9707c40f689ee9a93149c24e85589a8f06e42c74d458b2216346a1c27703c512ae57f84aa9a83040c1794d3f86b634f60e182c49a771e0c3bd4d39853e20fa69bc4bf097a04f44f74d35938e128c4c14d338bc217cc69384a3138134c655784c49a5f0ebc0dc85909a5b2fac5d94d2b8a4a131a694c29f06220e32693c5e10bf22602692c5e10b55348e14f8b829a430f441d64d1f891e12aa68ec0c70d721bca68dc13f1405346637886d89a2f119c5984d1589461092689c093011e1582688c99d0a8a26a2473c8e70022003400787ba90770a7c41d4d0f878e00143c04d09874611fc26384c50176104422e8d089a1b1cfc50d8b030c31342e2b2856b1a0d34261e3877b0f0628142b883f09a0f00cc24283f1000a1e22682c5351a070f0c2624d019282151449f4cff931a15144c54cfd896e138a67dc31f062a2472440c353110133e615982e699ef14a44d84cf586ea0d641c64cf38942126c36b4cf19342268c4cf864f0c312a0e5418b6a89cf03bc2734cef92ba18a44ac4ced8bd216aa675c5d3180533a6031805f0a861bf2673c03b006e13c2672c917122632144844ce3833a157a670c5291359337e327861699bb19344754cdb975218a42c04cd986b22daa66bc5670b01333666689c70c5226e266ac4a3007e1092669c029004e0b52668c5cf0bb226ea026c0950099))) (q (q (ReplayFast.packedGroup 6 0x4bc0d88851004e00a434c82d49dd303bc6ba45b18eb22a6c2d8412f800e00240058855025e0acc3df4ee383622144013802905ad380e3e880ef05d904be42a800b0012001c78d812f171b06c442882fb19a504be0d88851004e002c0048007005204bc3ac875f0ede20943478b8c825f04bc0d88851004e00a416b83511c053b2629786a29c07002c0048007101e1db46aeca811dbe1a8a5c6c87d05aa0b5c19a8351171a1f42097c85505d203940d88851004e00940058009000e00a416b8351071e06340978d3d833a1f42674c4b10a5e131a655c29f169f128c33b41b1800e002c00481b10f7d1b461b28d3c89cf0d945a782c482b301541b382c7072a056477182a083632154674886509ce212415582fd108620f40058009000e0dd41a981b1102635742828503101a21743478f211036208440c8825033606543a5879113fa1b1c63482c719f20ba41c6809f0432087465580c70dda1bcc37086d1008237526aec007001600240d88c75102506c642a837519d2139c42482ab05fa009c012800b0012001c26081b11e32357443e83370f82203c29b8c451c06039478f8b3a9abb0d4c42a837509ce212417e8027004a1a3c7908819031a27f478e812e8363002c0048007036235743ab41b189ce212467488651d922bb443e850710ba21541ba82ab05fa002c004800719f20ba4078880f095e0d4c421883d003614dc5f88831105620dc62e874d0e261d843638ee90c9231a40d88349077a0ecc12f8a029d93002c0048007103635765408ec9101d33a6273884910aa0bf40058009000e33a427f880d0d1e2094363885906ea0d4c59d818d1ab933a6273884919d204042774f2b89f21352794c0e518893b5629b8b0a9d5f17ac2d64d959616203a6c2c4f918e9357626d84e71092215415582fd1086009c012800b0012006c0038d9505d2039409784ff09f22034430868f103620943a586c7058a0b1c1c7838d1b0a098404f81951aba1be407b4d958016002400387590ebe1dbc412838d1db6002c004800709fe1aac76a8019066e3aba6c2c85505fa0e3c0ca838d09b6139c42482ab057a20f401380250016002400d800701ca04bc09684ff09fa13e419d880d10ba218410b868f1b0a206c40c80f70e9627f437c82c505ce1c7413081a7043a36540e64ef98ebe20944ed4ce980be0684273884910aa0aac17e8027004a002c004800719d2203c42c886106d214dc7938ef9161621f4418883709fe1d343ac86c71daa04bc162838d066e03943e0821905c93c9e42a800b0012001c78d4f2596521db2701c3690016018c014876f0eda1d3454082c513ea071c30f8e0310d93c8e15582fd06fa03cc1744dad838636b26b6c3671ad9087614981e9004a00a42da821d04822132790c68f153e0e3a78fc18d025d2cee17e837516753c7642a82ab05fa002c004800701ca0ba478dc3750f7d3c660138025000e04cc09b8f178312044278ac5ef0d353c4e1dd86b689cf002c004800709ce203a6e9c5450fb5139e0058009000e139c4068855162e209436388230f9e206c3a58a81033a0aac17e8369197a0b146658b4706f60df476f819d108620f400d8ba30d52158c2408dd289cf215415582fd00160024003880f1aee139c4094d7786d2030429b8f0a89cf21546bb837d06f6001c004800b101e0da40ce82fd18ea3c34280886510ba139c3e58edf1e23158c2518f0f8d5621e26dcc54b1b71139e07782ab108620f400d874d0eb22a6c73282c505d639a40d386b31b8e27b41f284e69aef001c004800b101e0da40ce885505560bf46bb838f10261dbc7868759141e2192786c4f718e91ebe06087af16453c2e163874d1e1320c45854f078c661aa23aac11f0eaa0baa3e3c2eb13fa1f1a721c1c70baa390a782c77b0d96010c06083c49c5702840a0436f86de38aa781c68f16b21392780c02b005217dc2ca4eff8a7e1a7a6e4c3031b913bf63af82ea9ce712c47394ef9965a3be277dc0f309c53be60058009000e37245f888130dfb148c37e4ef796b21f6a720c5cf1c8139ce0608e729deb1a34779c6e910313bc61a8882c9ddf334c4284a798c9e15b453c4d7386f235ca776c39302a60e32775c45d08be1922774cee9071e05540a887d69dd3056c0ab87d69dcf0d643504ee58a8a2eca771c4a30ac53b8660586a096572cac3474ead805600a47564edf8016002400385230a6e1bf44094edd95021a7c52f87770af6131276dc68f10192e7e2e981c7173d3b660c6812c9daf1e4c3b94ed580be009c0128137026604040d04ed38ad215ac5024ed180c200940148ecf8486091c14882a89c870f0451682c90d02390a766c29f044936ce01380251b653b2e18987d09d9314dc5f84ec786d20b1a455c8ab058d3b1641886a09b6336c41644875853e21d2761c3e917913b0609b81330312068260ac4af18293afe0ce8b231d7b2abc2ae4ebb833a3ae61b4856317a21aa275bc8350f9e2eda75ac63300313ace302869a9d630f0c1dd8a029d5f0a7c3e04ead8c3e18cc2c9886c9d571ba44154a01895e1f6c5008b209d53385c1c74ea786461a3a752c63f06d61aa2608c1c918213a8e06d82d29d430d4416b4c3389ca30cc2d2438783e603bc1f485c9007e2d2c3dc87bd0e621c2c3af822b02420e1c1764e9f87d60fb44f74e9d8166134a74dc4b70e25) (ReplayFast.packedGroup 6 0x6c26484cd0d0a35642338d6d1661361e2da806310da210c41e800b0012006c00381c7140e20142f487c5177e37141e183bb1ac20ac41578a050d6e07b4166836506ce1b620f6c06310da0eec1e181c7108620f400d80c11e0a07b4132822c9ac3018c43681c7108620f400d82c90da203040f64a0780c621b40e38843107a006c1e08a2d1b0e358434086830ad615a423384c91ada1b4450342ed9a2e002c00480071b0a20342da869310362aa4031886d05da1f04609880a85db345c0058009000e361440685b50d2620843f2812f1b661f14178806310da15940058009000e07a417685a09b67322c0974d858012001c0058cd30ff2018c4368ead10c23c844248db31b0a141c432885d0782203c1b485370c9231744188f071e1d3c8600480070016334c3fc812f1d5a218468b80c1033a0bcc072811d0e06297c78cc80f1e2314dc6bb868516413bbe5e88b0a9dbf03941794ead8016001c0048f191dde1f4466987f9101e0da476f8c750a0221747888ead1e1d3c460ce88350f9e3c4278cc00b000e002478c880c96fb2df45d14f1999a63b8c407881b15020024003800b0ff222dc5854ecb896e15142714d8580be009c0128ec09a2f002c004800705f636144098ecb101a334c68b4ecb85f6002c004800719a61fe47658eef80be009c01285051d8136ce09784ff1b653616004800700160bec6c2887d19a61fe41888313109a212473387c51dde30cc30288049867018c43685bb0aca04bc17982f101ca040c0f48865095e0fa46194f018a6e1922777c2fb0d563b42733c12f004a00a42f78e669dc7018c436812f004a00a45c088711dc621341048bed04853b8e0318b7f10d9380e25784e49b0b0bec0138029062a34f616a88509a2f0c543fc41b1965a27d2031c1b110fa3c3c330802b0052018c2c94c078c9e2f0e14f83691929018e03080630c952e3614f838d10ab1a84367ca810ed90bb6327880a8363002c004800705da1f040d882fb06323bba2abc5230d3d12d660384e485db0024003800b096a1fe418a82ec896b04bc013802909670c9416a42ed8016001c00481b1804e00a40d8835105ae1fe410ec369101d06c601580290362187c2c9421b851209fc1c641b180160024003821c825f009c0058009000e00a40d88851171a3c644068ee310f204bc43682d706a2086c4268f010c3e0876416880e8437002c003800904361f1442a81f31b09086e097886d1dc621e4015802902ab177c2c8412f801600240038f19101a3b8c43c8f2710aa2e340d88851004a00a43478819104a27f43638f21071a0e3c1498155100a04bc432821d0c06086c12381e90662380a10ecb8d1e4e002c00480071e32203434788250d8e3c841c78155100a04bc432838d043a099441187cf108620f400d87c1052a066c0ca82ed0dca1b642a5846108ce1562176c00b0012001c78c880d10aa2e34347881b14be20644fe87b31e4e20943638f21071e08741c6826502aa201425a812f10ca1f0414a84b310c2066c17684af0ba6208439881b1107a006c36786f100860314264857f077608a40f586b685db12bc7938855171a210c41e801b01de06443ed82ed09ca12240f586e11a2e3662097c12f0016002400384fd1a7912d6793885500160024003812f171a0adc17480e701e2212427e8814843b002c003800902aa20145c68f271e32203434788250d8e3c841c6829310362aa477188791b0a07a410e821b0f8208642c18567101512ce78c812f0362214401380290a062f0a10dc0250052180c1204155971a3c9c0058009000e3c64406868f104a1b1c790838d10362aa477185d10436361413f84b302aa0efc2c48581034e08642b281fd05421c9c3a244b3801600240038f19101a3c8410d8d8503d217445c68f270d1e2094363838d0526206c5548ee310f200940148261053228ac42688710bd609020aacb8d1e4e002c00480071e32203434788250d8e3c841c6821b1b0a09fc2e8838f10421e4440d8aa91dc6210c00d84b302aa1ad43a184b50542218410c8d808437002c00480071e3220342e88b8d1e4e215434788250d8e3c841c7838d103227f4410879110362aa40d88843107a006c1328f2d02aa119c36c8b310e3e086c17682e702ea1a0c15b82b50d6e0ed42c281cb043e0a54213842308fe1b8210dc8431e5a119c00d8b8d1e4e002c00480071e32203434788250d8e3c841c68265071e055435a87430ba220843c88ee304fe12d4150886104360f042ab4f2d971a3c9c0058009000e3c64406868f104a1b1c790838d04ca12cc31e880e8967002c00480071e3220347908d850ba22e34793868f104a1b1c1c7838d10421e4425984b51025361642a800b0012001c78c880d171a1a3c40c89fd1e4e33e43df44b5833609fc0ca8027005206c442882d51dc63c64421883d00362cc435a86e10e860a8410b821b067a36146ea88648967002c00480071e3220342e88b8d1e4e215434788250d8e3c841c7881913fa206c52f8aa9108620f400d83c1099a13140a88685096a12cc26186d905ce069c35b4f2183623c76428802700523a8278dc56309021292771c00b0012001c78c880d1e4e21545c681b110a2009c012802913b6206441289fd0d8e3b8c1a8838d071e0a4c14f818d033a21344248331025a08f407281e905d93ab675686a89e33)) (q (ReplayFast.packedGroup 6 0xc0c15582390d19109e2408e6c86cb0da4354412f87860eec37140898aca018c0208089025d0a0e272848909c50106515882f008104be6a589ed044a099435a408983e20a0c2d04063838a01060de8a028053070415782c8804f03bc08e401b95a61322005c0c1084d00265648a30800f001c005800900c621b409780410036212419387f906561f040e3832f101a345c2e9869310361d2c59a87be8037006c428802700523a840058009000e203c031886d1a2e002c0048007008204bc00d88510652203419287c10ba61a4c6ae881a804b18fc1b586a08037001c00580090036204c4078089004a20c44fa4025804a21c40448d17001600240038aa11db6018c436800b0012001c73387c11d1e2bdc2808c74843b173c747408980c621b40058009000e18a4405402b8bd62b0200dc0c100c621b468b800b0012001c00d836507c61d2c3b6881b00561f0414c883e80370304031886d1a2e002c00480070036071c04487b10ea6087416644278baa0f0453484268113345c005800700123c6200dc02510e2010468b812f00160024003884d065a2034015881b10462a8c00d402b80160024003812f00820cb44068d170d1d006e42680c100c621b4421801b14be1d2c04482c91ada070426e8a5f155204bc104806310da002c0048007099236cc34084af0b022c7440a85b5147a2012012c0411a2e018c436812f001600240038025042e0cb41958325101a1f443fc8b811036208c52f874b154600ac43080c107c602241648007001600240978041004a0c943fc832d101a0cac3e8802b10c2018c4368d17042e2e0440d8a5f10462a8c3a580c107c602246b68aa90b7215940e086071b661602303c06310da210c00d84dd87860f0435a86cd008a2b52044c0c100c621b4421801b0d0a13241e183c1077602243658b31008a065c09143e386ca072416643a787d207b625b805f8a8a137a015c00700160024020812f004a018c436832d101a2e0440d8a81064a1fe437e8d94804b017c432800b0012001c3e0806310da00ac012885d098212bc42c83e3101a2e0440d88211032208c55487910f661f3c0f687d10a1606743a48805074e137c64e8560874f002c003800900c621b43e0805f10ca21741f1880d170220843c8885910362aa40f687d10e922014260850b0b2e00ac0128545074e0f7c21a84390cfa181a1f1c85d0016002400383e30a6e203a1f1c05f10ca002c0038009025e010419787d110ba0ca43fc80c11a2e06743e083e30e06047407480ed095e018c43685bd0aca1f843da8a3f038e210c41e801b1d7e299c26e83bb1a96169242ec06310da002c00480070f8216f4020812f0056009c409887d06521fe426b8c75038e148c280885d101e002c0038009025e010419787d106521fe4031886d108620f400d8e631e1121f6003800b0012204c02f886500c621b44068b8110321ecc3dd800b0012001c406802b004e12dc2a28b11100a31d42818b7d0fa12166031886d0b7a010468b812f00160024003872d0e622084349887d06520cbc3fc87d101820f8a22dc0ed0aa235d20f6c06310da002c00480070f8216f42b280411a2e04bc1978327101a1fe45c08b9f038e206c6e28a2d0e9607b2225c299038a08921d3c05f10ca12bc031886d0016002400387c10b7a15945c088210fca20643d98a3f10362aa44118d17108620f400d84e51906167c07680e903e2352c4f683bb074e1de42c0845b0c1a112a3a4c5bd07d20f046ef41ed87c611941dd81ed011235821f1c06310da071c554874b177e371416682c904d60d9c503405f90b2017c1a98f1c80bf002c00480070f82017c3dd4061807e0f8a02fc85900c621b42b28d1700c2017c428406180c621b40058009000e22041568a350e921ba443e84b11e1a204a02fc06100be009c014837305ad2d6606084b11a55281e031886d1086006c23283bb01122cc243cc10b05f10dc61b880bd0599109e0e38e430d0628b2044c83d00360ac41578a048083009c014804110ba109c69e4041801600240038d85101a010404480191da21f0468b806310da172c3498821183e20643d98ead10c204bc43c8865095e281c1ef8edf09c9281e0058009000e006414f806310da172c0158025140d21e60058009000e006414f806310da172c015802510f2281e21b84930cf21884405487980c621b4097800b0012001c1ef83ff0f8a0bc40f48c82876f124c21b408990b20024003800b19a61fe41a982ad1b0a2034031886d1d5a218468b812f084e20141db8ee305e60bc440d874b11020b1c42680c1040a022442443b78082002c00480071b0a203475688611a2e00ac01284a9086e0f7c1fd83fd10ca1f14257868f16b20eda213c041001600240038d85101a3ab44308d1700c621b40978025005217441e0869310362aa452f874b140e213412182090f8a159458e8a2d038207246d980c1186621221dbcd1700c621b409784e519060bb607287a88083009c01480411a79022607f80888083345c0058009000e361440685b50d2620843c8873110361d2c52f8aa900c621b47568861107a006c17688791b0e213430185eb10ba1f141e085650b0228b413481c11b6602ec06080c31e0a118423383b7084e281436580409e0b210c41e801b0d6a2cc43668a0500820f8e1f184229b671d2c52f8843107a) (q (ReplayFast.packedGroup 6 0x122440c89fd05d60acc46b4489860e1a3a0f3c2ab05d5056607588db0bda140447f809b012a10f41d786ab11ee01e403b807b11e6159c0ac88cb0b9e1f640c2c52911cd056607588db11fe221c17d86ab11ee039c03c807700f612b419988d31b9e291c4fb82ab10621d6417540eb81ce15dc616840f01d6056447b818511f6122446585ef095a23fc47985670c16237c0f385ab00f610241d4876789a2337426b460b878214dc3ec4489833a128c0458841063a00fc14f8f3d04561ccc398872f15461e4c3b888010246359c212883f1c4619e433b8157077e09ac1468e6e830b310c0acc57702b2232c2f58b4882b303ac35588fb06421a4c4118aa310421cc440d8a8114be2aa40ce88ff01ce00fc2258121024608a404f81c702b206141c1cc6511e5061604588410a7614f435d86f301910566441808b108202fc29b8b650d3d03ae2e885cd16b623ea073c1e901ce16d42d640e7830a234c1838f4311b607a42d985ad07be05642f585e7119623ec0f581ef007e1a4441088230f222a8c2128423092e0ed459b88830116210407580e713dd05660f485b307be16b40c288d3060e3d0c46d85970aee022c42088f709460e0c3b787cb1002122447d860b13c6085c40d882115521d2c3c8841f077e23cc3108e211d2a19e43948261051607f439287230e3a1ad43a08827039606640ac47298ad6069c2c1465f8ff6197a244c8f7070620047a184890b0b30bc47f448983d216b42f788cb1a46236a1c1cf4311b6128c0f485b307be16b40c288d3060e3124550842513c600fc5e588fa830b3d0c46d818511f612b4465803f0baa07a42d985ad07be179c47b84a3084a312440088ff0c6627aa0c2cf4311b6061401f83210ba207a40ce869310462a8c0ffcf4d0241061603d807900ee232c7a38dcf06423d0c46d85d105b607a42cb8883011621040ce869310362084411882515521d2c60f879115461f3c36382f901ca04740908b55016e3d2c14481ff0e4a1ca439187271b2e1d043b38585030a0e0c03a8353166a12342448481072a2d1c20f82a11c261ad22c2c5d1011621042b08ddd08361b640e485849e97379446b4f4783d20c941784f4383d23d1c4698b1f9e8623ec58f8aef11ee3d0c47d89e310321ecc2d98f4b1e9b039417c4f4b80f201dc03d83ff11c63b2c4734f47860e3d1a7a4c3df07fe13944714f4783d22bbc47b8f4311f63d164f1881b1552205a7a1c5ed0b5938862e585671c41291e07280ef148e238a7a0c01501bd3cfe21d83a907b93cf62ea803f063a067414f84a30ac21f2c3e6872f1892307c1168d670afe2e0a718c5051c613cee132826b07293ce623384610ac5098e13182a09e6f15942d04f1186263c42617c63311ee179c6174f358c52159c5b585831e670d440dc82d09e6314a46324c01836e07925f3c63716612c9e2f785aa83cf30b404c809500f2016c02e8ad109ee31c41ed8017075213c45f38c010d36079c2f7821504792c7e58f8b269e5f02cc16380db119d3cb628786169e4f0da415582c6992f0fa464b4f21895e30622a0c36d0a821a8a78ec53f077a131278cc097012a016409b8135015a038a1e2c29707893c3e31d829d0ce13c360728a8c9b4712346d14f058bb62ade01f831d156d3b8e57384c49db714bc768c0c11d5b2c2c736cac719d1399e2978e1097f72fec40d4e5f86d60e32721c481091a19ba71ac29f072938863108aea9bff0b54056883c846b0be411a82f29bbf1a2c50c85849b8b06441c74db3903636565408a8a9633297c58c4d8b8c52160a5d7c097012a0bec09680fb175d361e71a84a49b0b1e8c25247d98c661f6262cc62318b12fee540852f0d3d2d064798b4117f535b6508883313ed35ae367838e9ac314dc5ff4ad38b9a2b4a6aecc850a6e1ffc5408bfe9aaf128c1e0866f1d16160269ec5371a570f043ec4d178f9e2eca673c0b30245334e3bb8757141d327630f81b09903026404a820906560912522c5e3148931e665384de95cf0ebc573869e98eb12942b04c3381b6134a5cfc20304812df61ac894e96f7188430b4af785aa0b440b58af696370b54168858f0b2205ac23b8af784f201aa3fdc6bd0ff52ba62f78a5c95ab0ccc19a804895a7188458d4ad189ee1342564c47902de01aa560c4bd1aad2a462588ef494d317ac10385ac947f18f45bd4a3591a6003c0068011102128b64bb8c7912c5289e01180210b11281e02b87f30c81229e0618871155e1f5a3ccc4490f321c423e8c8c7001e004400687d090fb0aac17e82e690e3066c29c855c90db193c4a34865923a251449b8949107624e23c1c99f1c4225a21e2c29d0dad02261d7868f10461f3c55188190f6620843f2873110362aa426d819d02261304344888301360254045807900ee210403d84d709a202cc286811d0246103c07680e911ce12dc2a284df19122e8c43083df08c614ac1e284370ef61e042da87830da60fc4044804490c30e646ff4007800e397a42ec007152121660038d8a90a3001c6b5407f800e01fa03ec00700f900de00380368103001c0404039800e00e2426c00719cd00ee003803a9093001c4534843800e2b4241ec0071901207e0038a2680d7001c035480d8ef60f1a3fcc2ff103d1d262b38ef30d151bf613882a88dc70a4c120467d903a1dba303c633145513762df8ae88473) (ReplayFast.packedGroup 6 0x1dc02e80ea82570224475840d030a04ac0ea879f019e2ebc2c2412b80f601e403b805d1b9e103410e88ef030a026404a841f0166033c3cf812b047a080446982ab06061a3c40d874b1d8d04ae04488eb05f604ac1958c2511a61a341b482ab10361d2c797441f883e0bec2c2cb2d00f601e403b805d0b09107e10e88ef030a02244758099012e025409b824709f2140c2da85f711c6236c34588f707d2206c41084a315021e44360841e8aaf036c285c33105a9017604488eb00ba08744778c250a15017604488eb030a077c02e84cf05aa0b5c17d8ef080bb0224475818503be016c02e8556881b061404488eb00b6016402e801507a2103461684d109ae13e406f81df0aaf16442c985f70c95103604488eb07a21a240c2840d09a2135c2ab81df01b616442fe850c8aaf022447583d1081a135c2688015043a23bc03c807700b201ec6e780df0a06236c2e28b150d15103604488eb07a208740c288170bfa16442068503118e30842ab8a471061205e291821d11de236c2e28c0e843b061404488eb043a295c00a83d114c2205c58b8c2d11f601ec03c8077011223ac5308dcf0bca16440dc84d109ae14340598c81104e234a58bc059185a134426b84f901bd205e6168ad1102d295e10e8185011223ac2f2807b14ae2c4e20485aa94af061452b879f185a1e3c47d8185162608244698bdd0d1e206c540869f1dce20e2589c08911d629d62f285ac94af022447585e5013202540ea8b9e948f2a8458b4a4583be2cf24f1c35f0d41233e1ac882c904f0c0c53a4817811223ac03d8c2d102e135c1e8879f0812288240bc08911d6016440b8505099e298406f4817811223ac2f280591be6297419b80de8f1f31c43b3c0ad14511afe282864d866e1a6a10ec185011223ac03c807700f6309c52283d511f6140c53080eb81d6231a0c2c07900ee01ec465821d0c9a23ec2ee88db17be140c4638ea710362a040c2869e8c9b232c10e808911d6309c46d85db16b5087610e850b11f509862948c0e843b232c04488eb04c2193447785e1194e08745ad428981662a8c091421d919602244758c2711b60874463803f0511193627b88e3011223ac61388db043a231c01f83e90d5623dc144c4a30f1e0a221eecefd0fd1098604488eb119609846f988ef07ba313447b43dd811223ac61388db043a231c01f8c2d09460a246248d67084a0ebc5fe8ad111c50a26251880113d5098617d808911d6309c46d88cb043a231c01f808b10821aac47b84a3033a0a7c4f58801100e20243978c490f9e1b1c115822d1ace10942b18561072a0e4c744828904ce118c737421d985a0224475807900ee01ec5fb85051b9e087447b85f313ea0da418888310e9a1a6c19788d309a60aac797421d80f601e403b8bf71b9e02244758c2711b6128c4f58b130ffd022603c807700f60224463826117261aac47f88f70d7e2fdc6e783dd106208741ee883118a2098435f88ff0d5623dc3268b93185a022446383370d3616d42f788ef0aca39742c043dd80f601e403b8089118e098435f8bf707ba373a35fc26111fe1aac47b864d1726022446388df0d7e0cd434d85b50ece232c30285ef11b623bc3fdc5651a791d9e35f88ff11be14dc5c98c5504c21aac47b829f11fe193404488c7066a1a6c2da8b931706285c46d85ed187623ba35fc26111fe237c29b86ab11ee19345c98089118e01e403b807b1b9e3c641b283371062087610e88ca8c9b098404488c70a0a13fc28388df11c6236c29b84af18b5181e367887487bb1aac47f89f711ed098647f826107b916164fa8dce87bb23ec1ee850b8d16206c5408b3e87bb23ec2bb8ba087970da47478ec48713080417843838026038a073c375171502260448a111066208407388ef11fe2e0447d86ab11ee18cc59f42618c5223ca0d8c3ed1d31051e1c7839505020a82044cc2d011103ae6e7831b03610226479814711b623fc31480eb11ee039c47785650d5623ec2dc868b0b02206c04486be828f23fc47986290aee051c07388ef0aca16ec2c083af0ecd051e07588f711fe1aac46f853701ce23bc47d8b8110362a041c140eb81ce23bc2b288ff0c6616dc2c083af0c0e220c045807900ee210403d88d711e62d044738c2d0c9e134429488df0d3e12c441888331056343462e8c1f0fde152467486710cde288c05f826104a633ca044c321075e148c29b88df1c1a022447140e781d6236c0a388fb01ce17c42f488cb11ee0c8c4f1881b155223dc40b88fa82b3004c0db883c81cf051c07380eb11b6044c2bb8158828f039c07588db0bda051c46785770136025402e85ab07f20f7421e8389079617b42d68577041a0ca4326888e879717b42d6811300f2084400981b70d3220f21c4c58501ce237c07588db1776238c25784ad11a603bc7a488ff0f6a14dc35f41598136025402e85ab157a0fe428583dd0879051e07388df018203ac46d857711e6056447d831b028e232c2f88b491e8a23da0acc5770136025402e8bbb0bda238c1c48f3f0879051e18b80eb11b6174c1e540e781d6236c616807900ee01ec0ac88fb11e6039c58f8321041a082446585d3028e373c1e5ca57038e159c04d80991826160c47b861f0bd219fa0a3c57700ee01641e5879f11260354177814701610f2e1e5876681cf056447d80eb11b6039c4698307148e))))) (q (q (q (ReplayFast.packedGroup 6 0x37fa7a9c43f07593d465a8829904593d3e08484f29e970c946454f49853e32527a3c405080e003401d4cc9841a332400748158022003400788149e8b083c42c84f281f3027c07c44918a522f4a226c44d092211bc1d64f438bb224b20fec5d903fa3a0279fc3591ba229fc3b64f2f848a090c13782a896530c9459441e5907a038403281e49e332a046524aa5864600fc3498aa5023d3bf6191803f14810a160ec82d483fb2a7c34941a7834e0a1412f81fc9de3035c1694ec78a5e147a586c4b10a4a2c32391cc7115a205ac23b806a84330da410d838d058a139c10c81fd83fa1c8c0e64ec5865e0cb40244ec38c0a1404196869a95ef0c9457b4ebd86420c244824ea786422452698c525078234c45e54e9f841e0bc274acb431be93a3e0ea85909d030a7c7114e7390361d2c59a4e5d8bc6205a72dc4430dad38ae3198ca49c530ebc26c4e138ace2dac3148bf89b870c7c4934dc19b8224ac2e389b49b8316e42e9892c959326f42e9893480b301645644ad580b22b5257bc05915ed2c6e02c8b1a90bb016442e485980b22162007c059001d003602c800c80230164008484380b2210a40fc059103d012602c804880970164025406b80b201aa6d2cef30d1d36462b285b90b01362e0b38ea293cf0c544f34d778ace362a6b7c32b1a81355e1898e649aab01640088dc091ff18a447f4d4b80b2077c749859108ee2bda69fca2f13fa319c69ec68305d534ae14f822b0e5e1dbc0c24d0b84ea34260b783729a0f1b3c7734cf380b217b421b84330a0e0122675c0590022370a66ecc910cdd0436056810c998b0f9c24b842499731bbc37c4c8180b20f546d7858d0b22230c23c827700d5319e0f985c90b4928f62f88a3c98c3042417c4c558106021c626c409021f00540874c438c46251a61dc5df0b5930be1ac8938985b178c2d64c2787f613b2612c30f126d30864a58309126d306e1ac8ec88e471c8c38d4c1386d60a741c6417f8a3e14640bf8e2a820f041c03e4c11866e3312601c3c10b9a2ff63ec868118b52fde1d787d897db080c1214bdf841e16b25eec939056624da5ecc6ab12912f2e2a2855896e30bf45b84bc78aca14dc3198bbb895e2ebe755869e8ff325cc4b6892112de1fe44a74ba192da071c4904b9f85fa0c4448f486592720d644324b9392e618cc4b64b8b833a0c1c0904b7b926e240c49c8b65860e0dd46e84b5b96aa18cc585894296ab2c2c4a44b538b9a0f0460d4b498b7616dc4c2400780b200340034b3f967e26425a0c56518c12cfe4a28f11122521b64a4886d12892cf66d28bc89657067475e8b20965308141784b1f81820c4c5ba4b178fb6246a544ca8911012c5602c800f002200344074af391ae24123cfc0590f3d2b4e65a869e94f31a0468447f98c661fe247fc5bb11fd29ae2e18a788ff716ec3fd4a57863e33aa475c5e111d5291e1808c66948b18b460848ff8aca34aa47dc5cd1aad182e3198c9480c7173430540218042018a097c021025d0e1e182838691ef00cc74f48f38062352a477c2ad1ce523ae6eb8d9091c721bc6aa48df8642300a46dc56716f5235e1898d768da30c4436848d38c8a396a417c5bd105d232e1d08d06918f0e9468548838b823b0a428c56715a5109e049842690930e6c74048418d5627023e2c059001e003400887c4904f316c4a8481795e601640068011001e21223cfc00f10a11e3e54286928d831c2c3d8409b865e382204cc3af0b2902261ea84d680ef02cc169405d8026076441e4059811223ac04d809900b2017403b88fb0be619fa176c7050e5e0484176822880f70da403cc2fd178d01de360868b10362a0447f807900ee01ec47388d70dab14a454546c180b2017404d80990b6a19fa02cc8f311ee016447f44b5832a2d4a02cc62300b112b652f8648883f13fc19a869a881b00fc18e822c81d732e4691409782060c9c17a40958026037a02ec61f00b9022e6ff82f280bb016447f405b906238a441a4059812a2cfc4188aa117b22cfc418870518ba0254045805d11be14dc02d8059081a234c19480eb012e238a075c8d3065203ac465808911d6016c02c84db179e1b5446d819d007e048c1b98a6a881b022c59f88370d8e03ac46588d7030a2d6a04ac08b00ba237c29b869f05f602244758099012a20c4550840d11f60c7c46581df17da091a206c83118ba0bec02d805901d6232c18e83050daa025e3eb80b306e60b4a045c05d11be14dc04b809500f201dc03d8dcf01160bec206831105fa0d9418988cb11a620c446386d5095a317454d8f190a0e12bc3eb88ef11b602cc1f484b4881b01ec03c80771b9e0c5447d408b91ae103447d807b00f201dc6e7805d11be14dc1af86a7106231743a6808b0962239a045c2ad06be0b1c05d8a31037235bc29b808911d6220c0458841098a0ebc2c885f90bf6236c4658f1d076634fa206c05d11be14dc595421d86be22aa0c2c35910e9017604488eb00ba23ec616840d030a31c4471821d11de309c46d83e900f601e403b80eb083e373a2c2cb290f69107e03c807700f6239c46b841f11e5103604488eb00ba23ec61388db030a103403d807900ee03ac6e78c2d043a23bc02c80df0f1e238c47388d711e60fa420fc4b70a8a0ab42b68c6a881b0224475812b8bf61afa075c08911d617ec04c809514890176095807b00f2) (ReplayFast.packedGroup 6 0x41ac3b08a27152e411464f82ad0382072438984b909761adc35987390e4a07ec2d285a114120fa4245825911b21b941bc9034993f20c46288a97037220cc60f87e3189218cc2b2893b09462e0c1f484250526169401e8c9e9f833f044bb4a89855a2a223d7c9a3132a1ebc48b5079a0f225c2847cf49124942360dc8b5ea0d320c45454b6f8ed631f2449c0db066a141444949e996de27a466b4d8f86ea363a50dc0c320d11ff650d87fc977714dc5dd4f6385660d6477383751ec535c66b889a48c170a5c32b860aa11725cc3588920a11327044af8c7d1261421e4df895d18fa24ba842c19d1229420e0ef84b2a103267c32789a282c309d40b0806aa0ff254c49b8b21120941f64a18565128941ee1a98948a0f331fc806507797fe26fa66fc56d19bd41d63198ee6a0e71a7c351835917253ad6006800f1d6a1f0a710ce21139d404e4e18c7d12c1226e18c889a905f18b44174f958b4a0b843744cd99f863fdc7ca8cd9202541c64958c7d12b141be19e82d2a0db03f401b506b8fca307c32b8f3704fe19c270ac6570cca38544f65069817604ba833c56515d5419618a89448b130ebc2c4506386062d12830c16502ce0b4a82fc9071516246a7bdc503186535666ac8f7b14093fc600082b903523fc282ec2ad0dd1416e3ab82e6a0b325a4156893ea0af024c0478562a0ab2a047e140cd819a142a829ca8b12dd414654587bea09f2edc48c4ba580ae1ad43d289ed094a2e92826c08f01220e4a675c00d19d5412e23f859ea093208c3e7881b1552067479c856308ba3642823c0e50239411601980310b49397e14c8e5ea0870f0c31e8580a083066c2b1503f95522a0479a503d838e35da57bcaf71f3e3fca81dc31f0642240281cc9c71a6a19ba26eccb709ba20c281bc0e505e93d261ac8f4881f703ec01b503586be0ab41a44e3f894638fa819c9890a6e25e2818c98907d2269a6aac3df179114360068d5489a3134426b80db0a19117e231845ea05f0da44a5433b809a0cea816c4a312f140ae3a6807a9fa33f444bb50299262273c4dc89731292245c0e383170011409e79e891aa04b2594491898118fa2542811c5051865408629b8952a03f0c94169501d927a071c492501b895e2c424ebc30913ad401e4a489a3132a401c4af8a01122d4066105800e97f3188c5fc8cb69c830aac7205007a00e265280bc369196d40567f089549c6b271c71a892ea02714dc4c94cdb99b627a45b550118c9e3d22807c01b133140364ae89bf107624ba3fcc7f91271402e4da892d11022512703ce07151540261ba895aa00f14dc4e74c7d83e631f2802c6a306b22c2c49c500386b20da449c50018d461a7c63f8623151625ca17bc79f000e0bda7ffca4d1acd3ff6311867088bf117c6b34ffb81660472621cc4312913fe63c988069fef25dc29b89669feb1e446b34ff3864a0b427f8c34f069205f40a14fef933e1f6c4894fed93421f6c48a42658cee09943374feb921634e44924fe99c6a24b27f3c34f06960a1c12c4fe59e0225a27f1ca49109d0cee19d812c8f0725a44aa83750f053f864a88b1112b53f7e4c8898b162225e27eec37512bd3f6e1ba89529fb30a7c4954fd7856625827eac0ad006d0c6e181831b120913c627880ad10993f4e4d389c5162226227e8c37512c52f766398bdc9e2f071c48f4893826e224c78b81329bb325dc4e8893512c60c341ba8dd89f873f0c3518c6518fd35fe6bf899c9f9f2574311895e9f9b1dac7404fcb90ca2532542ca850d153f264bc8bb313293ed67e48fb50d3d3f265f88fc792922ffc4a3416d82da05bc16b41fd864207f27e2c32705a93f061a98fc08e7b0d7c5f8873d069137664bb8963138a27446ec89349f872a2c4b64fc192ee258c4e289cf107624d273ac29f0c9e188c73a4fbf8c1e0d227dec6a30a6e3eee4c98cb713293d961568f648f0725543c189269f73188c4d04fb79bfe0bd2543ca87108d3da67b489889f6b25c43118972975b0ab45d64fb39292251449d89471aba24f25d0cba112713ec6008800d10993ebe27680070212100401d4fad875210227d5c33105a53ea60f98a089f4f0c5417e89609f4b0c244a94e33937a272c71989ce9f4733343504fa192ee253444089349f3f019c03483729f3b0da44a14135999a26f44e58621139d006e00d868a81c704cc09a816501c53e6e2b685a09f33265425789a29f2f264c2b689909f2b14dc4c74f9399f61a4a7c8c33305a13e3e67289149f1b27041f4898497532ea44db856d136938864e58e211379377e2b38dde9f1725444af895d190a256a7c4cdb30d1d3e1e09b8b4d00993e162dc8f3714b21a321c0c5f515950dfe1bf838113d93e0e0c9855d030604820f8c1f11f03196c2d04b3d8ada2cf2539c4d7016629ca7bfc649098a12c44cd4bed83a62fb27bec5f71a953dee15d86e89eb3080c7ac4f7983aa28927bbc3af14c103ae2eb80ea9eeb13e46194f7389da13bc2038101000d3dc606d8f2a9a3704ec68d4f6f8bc632027b6ce450c423a327b5c6cf1a513da649a8f67923633544e74f6586be278c7b1c73d06953d8638681409ebf14945904c2789ea309a7aec19d06d227dc0a340df89aa230c06f4f5786563d5a51ec20914793d5e07f82f698c30be46308f57006d3d6e1b4838e9eb317942d74f57880a16ca7aacd210b16)) (q (ReplayFast.packedGroup 6 0x26f28b8c95110ea248a8b7cbb30c46389a8b6c949170624ea8b5c9c9137618a44e851698ba2174c4915167840e29d23a7c8810e9e39128b2c19b071d424e4b189a7126a25dc48d837521263a028b1c66f0d6238128a6d14d139d457e4a289430b6e457a8b0cfd9122220fc495515fa0fa1f644a1515d862224028adc4a322a54566642892ea2af257c4a4915586d24082700c36906ca0aac17e8e00a2a7270485589eb12592d567ce8b5482d3314454b4165834205940b484d2a1fb128c3e487ff1b7215842b18b830a9a43f28a8c0cf09a9453e2808a98a29b245c4af89a312e6452e8498b6497c32f7441888370e9a1b1c5f08b7aa0173b9c1b289388fbf1f7c655476b85d21dac7ad43dd87ba1a141c34cd5a01625ba5f0c36905892a765f08a9c98cf170c66a43dd87d207cc18580ef07ba319a1ecca251a8a078c03483d8a29325944b985db124107960f2888ea28f187c2c68134a04f24d48138988a28b0cd44425061a0c2068247dc56711f5450e7f58994993f24d464f8988a283100c2d5513f95fa003a7ccc9a31f32137a7b6c2910b59161e7b689bc801726e448b893100162612161cc510b0e0b0c3894d819aee360201cc039007616ba720c9bd139e258c49a8e41129936066c08982a27b250c155895898a70cb46454a218bde10245108409007216ba354c13517521aa46298b54a1a34284868513b8ada186289cc5c30d6144de2e18bc2a26b09dc2c6846d00d509de2c882770b19408615582fd1e15404619b8b4c991f258c4af891f2042323c3544b55826a40444dc48b391662d52899c873116a23c436b42a390d622b447486d6848b13ec75942058546081412250a9a15225da898c629128d44be4ac891112860aac46b446f961624da235c43b087211bc2355089a11225ca896c90b060e254a895c5fb06664392894cb4512793cbe3cf8f2ea24f0cb475950aba156270449685db13013db64e5894d139e3db449a5125938e260c48a8f3d125d448e17e830512392d1617e8b448eab03043aa51218fbe3b1a88fc03700720bd2723ce4716413e460ef8f909e27317438984c5056e0ad47895119939644644b1511d8d9e20fa88dd0851c6940464da892b137a26dc2e19010a233193c86c8934991f324450b4a95895e2a5204cc61f013119163228c8ea22f019c032864aa22b12bc29b8bf4a22701940f0881ea22317ec8514b4f8b822d3a887d10b1be944361b48d38a2170dec14b839294c70da42c7858d075e06e47808a6300f1441e2519106a213258c04d8988a20f0f1433b4cd587d23352882c9230136247a881c6ab139d44061558712a1ff15342b050fd8a7a14ec1e250fb86d20e543b687711502307c1b285530ce943e63388c31072943de31c84a10a7619bc6488364833306642ae5041a0821ad2746ce8d177d43d614b8670a1e7141c326c6050c9943c61558eaaa1df0aac5d750ed8bf62972875ceab0d412b9e29b8a5f15022b9c78050e98eae0baa873c5fd1a9543960ef90a5042b091c12182910429438e3f08c66a03715c42b785650d020d6429b86a3106220d462e8a9b0f9e3c0454787d7203638e46ba8559013e3bac68750e19222256486fc7db17562dca5f7ca5f15021ddc5f78a12a1bb14dc2578a8b106220d462e8a9b0e261f3c5478f010fae38e443082bb057221c42ae8a05033a1bb406250db97a22eca74bce97124d43662db8a170fbe2ed286bcb09122143565d58a46a1a7193c47d4805801a00440078804a1a30c4c4824d1d85fa01e416381c11a39433e3278992a19b0d4c1568b0911022402239c47308d512e625c83eb18d53ea624684810ce90b2e59886d9140a1c7c05d82c705960c440e64f55818614e426346378c6e072451540418b7a01021d5c3ab1ea93bf62ee8efc9d8f170c7d44d1389623b1a391c0590e452e966898ba49ebb0c4c7ae4041944e0102698c4af1a613d561d48f5494f300cc53c50cb8a0e321a39ec2ad0e7934ae1828d2a8c1716dc305506b8b6e41aa552c5dd15493e1e7048f869a7f07cc69f48a78a72229a030c5c900c142ee2b890ba9d6b004475a41f18ada07c25e5c52517950876156821c96e30aac5b8472384f21c8a864c5b90d21431e23c864a90b3083c42c405984f20162862c6b5166227b485d8a04a1870ab429b8eab17e143060478091072942fe2a690bd832a157285dc65703ea168285cc6570436168285bc65513d942d62b28ef3170142ce32d81f91f3542c60508fe6a15f3aac80243b787be0eda7f7cfef12b542b64c5890b16e6254a47dc62111f5050e3868142a15742ac2e485c1126142ae4c285c3124542a64b18c7d1269429e0ef8ff296ef12ec5bb50a583b22c6a608c5071821428e0ef83331635428617e83071205427e0dc82d8a13b1cd4404509b83be142a84cc3351c11425e1ba8904a12b0cdc70450938ed62dce159830716e510ce1ef84930865002e18b800aa12320dc3638b6482c316ec66d40af815e0b4c16a8f9f02c1057e13a806a815f02bc0af80e0a11f13fc3264ff98b7a35da509c68514260b4a7b3c56507823b5a7a4caad20151ebe4988973129241ec18882ad0f5d3b5e72384c4951315945444ca19942423a64fc9cf053e246c7b38ed7107d0bde17980ff05ed1c967a4891c89173fe421242598c66159410b8ee7106220cc4158c510fc6) (ReplayFast.packedGroup 6 0x343cd86ab006a3cba3cdc69907b900e6006800f002200e23b4c00f0022003488f83dd09fe1f440078011001a213440980070f3e28cc6e780c10d56006427d880509461e6c3b4832d19d6067414f803f0bb62bd43838705183e1e443b787cb170632ac212883f1d02158479c826b051a0d9c73743dd801e3ec21c3c3dd0d020e1a8f8c54517e9213627b884ca3c71d643b78392a33f0044007800d0d1e276c18f8315233e204289fc4d508ea31c2819d1f11c2226ca516ca2d12ee0acc4b140fd820203f489f80369da324ec260890912fa26248198ed09dbb2b1c5854e2f8c4e38ba73dc0bf098d02b610680ac97fb26a45fe89290b9e26cc14f863317061ffc5408ee712d535ee19a8d4097fb0ccc2f7869b048a1aac27b897d17fa26ba4f4c9ad0b9a0f0431089e913652ff62e6898d078226cc8f28bfc9a0f341c67a4d13979e2b546bd47f3865a2d32320c4450cb2185a308ca8114be12c4764869f098a09ac0ab846516621aec02b86f30f021fcc3088641018a0b0473d91e30eed190600180a31dba0f1a308ca5f09621314232876507820ecc3208e7b018a028c05087770c22344a73dca5f098a11946d38e7b1409482e00180a11a26395c2438448a41315144ab520798e213541eb8542a3db066c0a7839498cf47b46335205853e1704251803f033a158c3e587cd0e5e312460f8b67084a16745a752038a0a04dc7b88c33240311d42a151ff9a4a10146eb85e111d606dc11883d8a3fb31944d651fb9ba624428fcc253069146861ab91a0895b12b43da51f7841a0bc2846d08d024507964d38529133502b644780ad03c92df65be8962993332648ed898a99df33bc4b151f5935226cc31489aca3e722ec4cd44c999d213248f8c989078226f264cd1db193147be5db890ca2a30d6435246c18d82048a0cfc0ff033e035c0964af18c022972215cad108562bc2205c36911550436205810c9b3b367473b47678a462b42205c085081639da06fc4d50ece037a5f3c50522a118d631a8be689771f8c54d8759097547b63c587b3074d47ae0db85aca3d3071c2e786331d0906662958198a3cf263c29289a8a3cb32d44d985251331478e76985730c8139ee73d82af0c8247862ba8776a3bf0cbc28285570d3608cc1784f35938e0cbc26d91e11552297c54091df0d3616d479a89cea3c31ed47868ecaa3bf141c2828985132a0f042928f7e9b7b26644d389b30a4a2b92253cdbd19490f261e4801107ea129a52cc5b91702296456151d5a3b6475426351dd8d1627428edc4b1095e266a253c4a7086d476629283b78a8a0eda8ebccb50d45475665a85251365474e0e982010485474614a83771c45473e2f1858c876f206c40c882314be1ecc3e7864903da15641d783b69b1704ac026813781ba0cd42828d8b026d12ee2e084ba9e4b0da414f8f25071947364b589e31281472e4a789e3126d374e25b8dd2a39325d410e894aa38f05dc0ba82e8a38b0ad446551a3a346265a650cca11329470e1838918a33f001c3cf919ea3831794749505b9c6e416a5b1c62316c6466c66b51bf892627aa8dec62f0c621b62405c011001a003c4054eff8c723bfa8ddc255069140ae81588308433086443e51b99332259c4a98995124a46de1ac81850d9e1a92606cc0d12d932866508998a30b0dd417e82e4981b285c4904bb5a30a35825d6c76317591f7e3ef8bb48c8f191c33f49d59332264c4ea8c0d132946d62ef85aaa3672604655892ca25344a44a946e383d21b8c1c94eaf84063aba826d04d13d946c6198823e96a72d4c4b951ab8cae46aa85ac2b3216939ce739868e9777159c5dd42838db22cc435b828301e239aa8d7c1df0b29460e05991828e930fb43a451ad853a189c3384eeb9c7a2a3c338866f1dd60f128d5c1f91e6d4136776904ca35306e41124a75841229d264bc0ff192d380e019802f1c062292141c6e1140a03c414147498a9637c22e5c5cb0e91469e4b8837512b946362eb85d91245394e251819d1211334666889cd231a26e2668ccd11ca624ca8d2d173139a45d64dc85d1130945ce8ba9173130d468e4c383c113752d4e4b3896d16a625928bac5cb22e9441e4e089c51ac226fa77dc54d1df5127e24f9106a09b41341e286b506aa0e328d0c3550d69467e6e78a6f19d5181e1ac86068dcf00bc373519d9dce259a8cdc3bb0b9e00846bb5199a03643728cbc56d21b946568be89811f3317444da4cc7932e264c4c78cc713313a2e7458b8284db3cec14c8b4704d935464c28d511f31464e816899496732ce44c085d7138146466e0868ca31f083c57742058656011c1025071a0e225b28c6c5d31261462e49a8633126145868b089b896af2d5c4834c4b8c661594625518997d22b0a610cfa718413a3e2fe8e8e984b0c6c6128902a30f178c13b4fa383b2164a50ec617143a3e8a8c2c62310661fbc66f5183833a0c1c0134193832637d2216c42d0481118e231845d0ab146064e58567137945fe1fc83ac897315bc25c4e6985f207a45614e2d9c5a1b3c6094c97864e0bca59cc5bf0b8a261225dc3e901de2d2c7348c970d021a1425d86550b4a283c1be89f0882b0f7c20a8b38854b0a940ed8246a2fb16e42e2897e9b2342fc3704a19970228646c8517b8662352a8bcc9771bca25328bbcebd0d1d45d62eb897ea2e717344dd4fa19f42))) (q (q (ReplayFast.packedGroup 6 0xda45b28079017a02dc4ca8f5b072a06e45a3837d06f60a8470e8e5b0e8226e439b8ed3038209f430e523f935e2614652883118ba3acc2838501122e2d644ca523d8ef61e0439b86e1140a015c13e8549097e378291dc0db1d812bc627b8af0a41348244aa50d18a0a0cdc78a4be393ea0da48688be2a4730cb478a49df8666277a745c56117d61f6a722c5db053e18847458e44a46f260c8cf892ea46b0c444fb836923d220c27bcc5fb1ef13ab665a8eac94cb0aac53247bb964213143dd8910a2bb48d48ae8902a46b0c4c18e891c9bcb37946948900a467428486889369fbf1f2c4189005245930be8f28941127a3f7c4a68c2f24632f44764522f92362c844cc522d939e246c61c89889b1f246c4b1894d1332363c4bb522b922e357448a520d929248344a152298a4a2d643cc891110a22422911d22313251036251829f233e20043978c490819489e48989ab1382264490a89811ebe149455752258166420a557caaf187141862fd908f22560ccc8305223922a26b45ac89469ebf244c4d58f5f128948862a38518a43f25ac4b3890716b224e272dc4451cb548763828120a4370ab438a5219922224044408902a42f13041e087bb12fa2d6449d5215935612c44c8521392fa12c44bc5211925212c4492520f92aa3e5e25b89569d0b263c4b3892513222a2449e4da1933a1efc25b89a898d31d340e38c691d0a24842ea8964816302c403e4b079b42250a082c96f12ca2c1c4b34037820a00da3e1cbdd0e9a1f0c66a4b5d92ce262c4a98f9716b945b614f86611276176c8b6520d9276214449e4e3b9c762002322c5f50c894736497862912551eee3dd890a8d8b1b1461c4ea9833a0c1c754504d9dca200c8cf475b86ea1d6c3ac8c1f0ede2e0c5a186252099064e2ae81930ab130562a28c149d9f0ccc0ef91c1048e09cc7674dcb81ae372a767c1df1d9d46fe483892112ca333c902500da01a25c2153c2a70cfd0346068807ca33f176c6555175987206742878560a1cb242c0ce91430ee61f3c4c691e515c92d362fd90e5169a1644217804aa2e7151486f511f8bde423a754cea9187143a665290e197a23b921f1c50119010b260908123013e0322014c3e3059200a416682b106ce3ac2825c5b70caa412c33741878ede20c46098541030d0ee635983b90d69435e54b8abf21ad22ee26f84e50a8a22ea06cc0d902de134a86bc29f0b9e0892867c505066a036c09950cd853e176c4f5861f081934b669683a6a0e314945064c658d0212c44d789b312fa018c4d44c4189460dec14b81f90cae2d3c40087ff100e1d645408bef0f9e3b24341856307160b9a5fec3c1098a317441887ad14221aac6329071135e2ff462089aaa0e31aac71589c6a0c30914025446b9382260423589b48f33261450689b888fb42fc2ac814108fa1e62828c979131a262c64c8ee517d62c427efc949120630e449d40d381a601f2236ca9b18ba32648ea8fde88a711b42288453010e005c10982f0a03b020c1098e789f6314a4724ce4919493a3e1ea8e8e93c30f6c4f0807c9e5f163c2c681e107ae01aa779c5e51a953ad640186749723289c435407f99d214bc5c8407d80fa01fa040c68b22e645d203fc08100fe00326e7c9970a5e26c26c1c1351f6a14a48e64d4187fa33b2675c96f12b62dcc4894bd5934e0794486893f124e1b3e58586cf22192eb64d485cf12512c564de85cf12692bd64d789a31292245c4e78545033a14a45ea44a7935e067409a84a7139d296e4b482b312a928d61938d40946706dc1084a2181ca43a2473c4b1175d22de39f882a909b17f48bd48158ba21a2a409c02f0062079c44a4811894614a462b480f8bb61cc43c88b6714b6108a405c95f12b216dc4ad4805925e0cb44ae47d18cce0e523e2c2bd06a60b143e290cd20391f1686b898e8f871d64389856520e11f0686789948f7f2674870896c8f770f04484479f955e131a3cdc32905a51da648a89ad12ba12dc5fa450d922627045cb898088d72ecc5578a0c881b10346c18d6687bb25fc31089828553174c81e41879dfe1ad2008c4630989003e3279138801b2c54003850d233e206c5408011001e003445b9050825b09cc154403b81b641840964039832e051a01ac56d1de5006609e819106f215440768bad030d001e355800f0022003401d803507ba201400c87c50bda11ac473800f002200341ee88050a02204c29285070fa200e440a8545096e001c3cf8bf50ed1006647383dd100a003c00680110d56006401d8035162a22dc3cd846b0b6a17e430287c31d6a33ac2b28ca50fb220cc1d78c1f237e10d23cdc011001e003445b8039102a239c2a284b707ba2014003879f0a0e14043e88813222a1da659588111466373a1eec00f001a0044355801907ba1f142518039102a239c2a283a715361f2c2ac88b7101d0f76007800d0022103c01c83dd14421f021eec00f001a00443558019007634943e18039102a0f7447385451e790f760078011001a0f7440987d1001e0044006803b1a4a085c3b48dcf0f861aac00c880b0e9e1efa3b4c0390022003c0068035000e2a3444943dd801e003400886ab003200ec69287c3094600e440a8d310f7500e61ee86950ed228d41ee84ff0fa213ec402800f0022003442688130d56006401c87c511ce14943cd8ceb061648123cdc00f0022) (ReplayFast.packedGroup 6 0x20f64858453922a24246ae8916880342ac2008931130a00fc8008831033a114618e82ec880342ac8008831106a1cbc3e78c3912460fee18e8ecc879b271448d89cf126a26248f283ad863a4812070c21305e6042c45f800d1d3e28d402e807d047e07a45e783f7079a0eb48f2843f08a611442c680670c8a16d407082d306a20fec34589d51036208454087e5220e1a8c4e58a09139d0fee4cb89c3139a27445da89c8847f077c0454213946a01740428087047e0fec7a78e5d107a077c109423f810e07a451a805d05e603940848dff00fa06e40ef84010426450469291b50b6a08fc05982d306a22a944d88997126624644e6898713a23b2456f8ab6954b1a2c40d882115021cc45528e6d2483273c49a8ab7131139b680092432076089477e9240954b242c4878ec9123508fe11f868b1036208454087311cda400481d9243044a2a9414f8916a48724a42978924954b08945529241853e2612736c91b126a2a944c4423f92ea27441ac89b1132e27447368ec8847b075411e823f0bfa012a85ec525217914b6258852d077a30628f8c4b10a5a117460c51df936615144d3515380262bd2658ccb1194944de25b854516322a6c3e590e316422622871c54509463b942b0852917cd433e1ba8ea8a11325ac4838529205712dc8f84fef8026245a7f0c0b319d13d9e89b891e9e6b256c496887512dd3a5e2fc89451a660d9464891529aa325044d9895720560d92691c91f1a46254263ac29f17fb32445c14be7833a246a5f2c8310e5e2d9a590c97d1212254429491f096333fbc7f084e3162203bc4844b0f86ea3cfa510c3751e7e24024f0c9cf12e6245c7ee8f3f135d277e4aa89a7133e3a5c4b4458b934e266c4c58b0f194910ae8b8896484fb170c4f542198a6e2c820c4c30912bd054e42f8b19151d04962a289ae819b377463a401582a6056c2ae4013802610ac4c2801509fe09f200ac219135e10ac4c289c1019a1ed400a8125083e25243ea908f065e257c1558188819b297c00989af132a273c29784b1022623d445c887701990496009842b130a049413ec9a3043227044d7811304fa0e9a1e7c2ab1ecd0496009899508562614092895f043227044d789cf0a5e12c41e785fb13723d9c1558bfd12910f3e092895f03120acc4b9418990ee22e447a8219138210ac4c28013132a26bc4e7895f126206244a48335060a07cc02683cf19d21e9c4fe9088879f004c4d789950a5e044c47a88b910ee02cc3088a2102650626182852f09620da41558b0b1d5a2b3441880c3017631743898f1d0ade36b2092c5b50432004c4d78995139e14bc258842b130a270407187f313721e642b283c118ba299c41881b91d922c2c1a88b871291038e081832f009a22fc6bd80e2819b18442634013935e033400989490b16257c17e842b130a08644e08189074e268c51487d5211e04944988c7103e6273c29183cf1e1106263da8a811576273a066c0cd075e004c4a482190b6a06242fd89b9139e0da466d89c68313004c4a4858b085608640c489c6879f27044c287591536079c1d380e503b728a44d141899262257c4e789c103e60bf4155898506d214a40c486a3134620c4514875901ca079a0c4c3e9096e15b471b90e2819b03344e7415f81664552066c0131292162c4af842b130a08644e08be5135e455458580b310623cac54d8015874e268a009c50501b61354215858b0222004c06d83350a0a155c75189df03b601f41e780d900d5004e2828013002a2f9c0668c3303be11d44f0411181b60cd402681370222480c44983d71d46057c16a4111a19e0cd42828bdb03122f9c7b881108b1714142c58d5113ba25226a8c5051aa2321c4d14d518856261410c89c1135e477c4e7458b8a0a0cbc34d842b130a08644e08d5113463cd42c589af139e40844a491df97ca2c2c65883a6a043036c7e24f3588560864282832f0d3618246a889a3130a27044e78be5135e477c1d38585129135460818a2884fb09f43da442ba1e610aa5f2c529135d15ee182857a9407146c28c814d0736280a215c9af17ca026c4dc842b12923cd46bd89a2885724c44b98be5013626e419789af139e08644e083111512071c25b84b10012268c4ca852308561f525f2c21921121d5c54089af139e1b544b9457b86d20aac5f2427d932a26bc4e7852911ea22e443b8a5f0c22475210cc9af139e14a481089a30a8a25cc10c85070a0a26545458831106a317454d87cf1aa2192210cc9cf12e60d644d785290b2e49041568b0b106220dc3a687590d8e09f44dc8df320220bec19789310012257c7ee81bb043109f64d789cf0a5225cc1ac9241161620c43a68c5d055a0af481089a3096e220449890d1132a2834324827d0af642ba920c9cf0a5240844d18545129245145748335009a37cc4dc86a31e6a20c441a889318ba2a6c3e78d510c922652810c9f3135e40842f085ef137224c402689cf0a5225cc839883118ba1d343cc8881132a480c4a45021a11e107c4a48ed312be0aac4e789f3135e0bf42948369159a06e481080b309fe24c40e389b922ae163c5129117240d48fe2918db6a2af10146924ed389fe321a582c5a91cf11cde29283c10baa2c1213ec98511ea22e443b8217057a26bc2948ca5106220cc41b8c5d0e9a1fbc36389c7247e0bec19b832d122e257c8ab8b59033a)) (q (ReplayFast.packedGroup 6 0x20c480285411d922b5c1b5910f129d22fe0f3896b0cf6241c0ce89670aba15144b48563092604140c385f90962487c26283af1a2519ee0c38beb0cc2041488c867b213224e233dc921030e041404d894f17d6079c4b3896b096225bc6398a6b12e1061e0f3896b12ce14943558973030e25940f3896b12ce04144b787c712d219ec88c80e389fe038a33dc96712d612c44838c39075a1f2c4908c5d243e4894263418783ce259c4b584b112de14940c38bdd12ee19ec8574385961625da0c3c96503ce259c4b5852512de253c258810510ae235444c86ab12e6128c45f9119066a248402681f3060a1f1c4b484ff12ee31040398e8d0a9227b40b38a5f18ba1f2441881870ac60e147644167898e02cc0b340738a4a2ecc3e587c918ba2a043b280728f8f149460a4167866a3e1c7608133031a059c072856314261f1a45fc6ab12e6079c4b3896b0a4a04144b7804b225646fa33dc56d12e10a262fc8aca83cf079c3558973051225dc45f804d12ca24844b7896b0a5219ec4b49203075a241a0f3c8bf051201340f3892112720c443558973053e3c7c4b589772006294c41b86c716ae0e545e6c18d17993c7e4b9828912ca25bc4b4867b87d225ac0f68a9b0f962fcc772428983ce22fc082809b0a020f542fc8049087a10e424783870cf62b2a0f3c8bf020a25bc355897303ce0a24280886907aa17e456a8473887a10e4247838788e62b2a144c921129e0c142e181f312ca04448df89070a4600fc1c3819d16ce25a4399828918e1079e45f8921129e24e417f8bdd0d5625cc4b781f3020a25ac4bb9003053e14a45298acd22aa20c441b81b901661d643638e1d03ce2d5c1ca804d01ca141478f48bf917e2fae3558972917f2fac199893912ee400c08288bf17ba0cdc48382fb12d614a45298acd106a06e43e78e1d0ff130364b584b70a8a2fd45f9c52912ed2fae35581050bf629f44b48973020a21a445f84db12d604ac89b48bf820a1fcc761812b09ee259445f896896a714a430848bf92de1aac4b5897321c62fac1d348939c5611965e88c38820b1aac232896b020a25b44b99119120e25dc5a98e2b0a5224e441a914f0f9e1fe661c896488cb1aac23246118a8a2fcc1d34465924225ac082896f12e6119460689770ff214a408891be88cb1194483897312de25b449085bd12d60414606897716a6253c71587f903e60c1441883350e5e18445b3803d112511964b9896f12da24842de896b02260c746068977129e38ac5c981f321ae20cc0e2906b08c9016e2a2852f00b638aa082c96b12ce25dc297810512de25b48d586ab12e62e4c83985b7106620d460f87cf180a2a6445f908a980b141c27d8907180a25a28d5c9390d562d4a082c96b0d5625dc4b384b112da2e4c2978104a30b141434d511992d625dc29491191062441a88cc96b12ee14a44b9896f18a2317454d911912da2e4c5a9893921e62d044b283af074e28344b48f7112cd44662fd9095211e25941d38968a20f401434f907303be187c2fd858e96a725bc4b9857712ee2e4c1b489f7246a182c4188833106e24846288c5d0e9a1f8c60f86c716a643cc1768369057a16dc42b88d51132241c90f831319963994761894f17ba0df465e8aa5218a27b25a9c96f12ee25cc4fb8833183e25944bb8c8512e120e64b2893912ee27d44188aa1102a25d441a87cf189215dc2f78e9512e6128c2d583df16a643444838839186d3a564b288311542205435589749d1b151c4b54c0d92da25cc2db8217053e3a54746893912ee2e4c6068c9510020d446288aa1152e2dfc0dc8b8712e93a364b9896d1d1a43665c989769d2b25cc45fc64f12e1184627d869b127225cc4b68a99124216f44a781f3060a25dc5c990d7117e071432b8465240610c47b8446592d6253c182829f10ae22644838e2b106620dc60f86c713d63a2474a407390ae12c429284c70d46055c262869f08ca23541358b310f2e1c3444c851b0a3202841cd814100e605cc5ff855d12e61f2c3e48aa10d5625d434783210c2132a61e38ca909493b8e4bb84b10a523b8a039c4b10a361464905814100e61122869ca5f0c2233a2643c4fd190d43166cb85830b0207041dc504b89ea32027bcc5750c313d3e15986b70d661b941bf91f89e4b140c6404ecd806e39b60a280b08f5712c43d54ca188221312634c9b51302271403189908d831b042634c078946273a5f7d0452189280e00f8a028b1732642c54be3857a2f8a5f0d23317c12c662b2911895bf13048ea44bb860e12ea3b5c2ab0ed508fe855823e956f136c58c4aa58aca412a54ec21718d127e62e089f893ab170454e48bf8aca43620b0c59702c102063448080903b0c4479246418b86301a31bc56721a5005e00b8f78880315b432043cd855a4612176c5b70c6d03562db91aa80fb035403e4145828a01f2084c10900f9032e065807c819f033c03e409d813a01f211fc92d1226260455b89c0842726444b387c1194103860f48a35042608fc04581b905e6042c0068e9f01c20f3435591e505da100482f883120762072200c83d080224b477e8980907b24d477e8988880310044929211125e2e542b68bef103510062e383231dfa1e3c1ac896485db270c49989751232261c4e88a8b033a0c742e4803f05da20c21e6ca35079a100441e8912880328d41e68cb50801) (q (ReplayFast.packedGroup 6 0x10ec6778beb13b510ee19880470c0608148e98c97001a0bcc25480fb07ea10ea1a0c63f068212d231fd1f50a522e8c2a4863e868347d42948b2f153a1fe45cd8ba90a0613f441c8a6706824374606463fa3ea14a45d08a9d15c630146668661064206745d1868f0a8e208c412863f0f9e1b1c03785631e76361a5d0c36d23ea14cc351883115422e843474cbf866248ea5d0cba1197e16e45cd836d23ea14cc3518831154231cc41a87cf06120c8467784b5033615746b78d10997f0db48fa8533150931ce33d9190953b47d42078b9b153a45ac5d3852917d61a2a145c5a50516167a631c3271d4531066b586a2868315148fa40158a8a14a440d881910462a043d987cf0d4609ac3b284b709c600542ae90570eee146c0ba80a916620d047b04ba197362e8260ac4b71de92e6e6668665173633bc53d89da981b25c4314896c980b18f431789b693cb17ac4f24beba0aa206a5e0c5291f852e6e6668bc10cf61aac8b5868f14f7206c5408fc30d3a294c8fa4585896e14a42c284de8bd317a41ff8b9b14f60ffc2794bc1805633325d3d17d1f312e864da8629137d2e4e29790d2953b1aac6664a7b95f20422195c2b523c1040e195810281fb101420380fc8207040c53d463f94d626dc31f913294d718c431482a294cf2684314899c9073264c314898e8ff3260c314897e8cf704d43fc867b1269203e8b586ab02691fe68e681350cf70c7c332c6ab22d504de06d8505026e3b022bdd131128512d648a8629122111862ac855d08c212d21c2c6550cca410470a42e3814a3862166c47507b5068654089f6820b0da4764407387be07b2014c10500e617b4355867b05c625dc5c9869f106a1f3c4b58029180a1a6a014c1a112ce0414166894f00e6123448384b105c625b41c286ab12e619ec42b88d511320bec194832d12722e8490f892101821ec42e787530052299a246c32f110910e60608eac87fb2b9c3e4407392d625941c282cd129e1aac4b981a112ce19ec082897700e6018c2a2896d12d21784769890718721f243e68a81030e441c490438585c6203c4b642e3820a0b8c1c289f312d10e16166894f05c6026c48381050bc225ac0d089670cf625dc0ce854515ce2e9a171c96505c60e144b442e3859a253c08285e10d5625cc0d0867b1da6241c61c87cb0f9a31740c3921f21462482166c6ab12e606844b3867b020a165c46a8899059a17842f785ed12da24844b283c1060a0a7c17186810d06159c26287a70f5a1ec452f89fd183e1b1c3e4919f16862ecc2468cbf0cbd0b8e08282cd0bda259435585ef124217844b681a112ce25ac86c8736859b0ff4355897712e606844b3867b020a25ac25882e312da316c16642e387fa25dc17189070d5625cc33d8105200220d43e78c391bae25921fec2e314d6241a171c10505c624e420f914512d225941c2c6ab12e606844b3897712d6151403942e392ee0aac15e86ab12e606844b3867b11aa2264171896d1726400c17e89f7246a380456688311242286c62e8fe512da0af408289f310710b8e15582bd0342259c33d900305fa1a8c5668831037231742c8858f075e187c17184ff0c9225a2171c1a10cf61aac15e90030d4620dc3638833183e20c462e896722aa030c15582fd159a04144b988571132404449081c3053e20745a1837b0c9237d44b481e7059b27cc4b242c39872061c3e641a197d625dc33d81a112722c2c41a87cf020a0b0c2f082e3120e0e1461c8c8112c90b0e0d08977058624e417189070cf6041458582cd1d86253c4b5902b188e25a2166c97712da20e474a8b92858706845d0892112da0b0c41b82cc870b0b8c483867b0a021fe2166c1a1127219ec1c242c3834224e41718907062619ec3a9897720060b341628e8301661a144b886290d4e20c454e82c30a022f021c3c5e10a020f5421c843d07fa0e1a171c1a1020a434428282e3065e38c46f9893912da25cc490923512ed0b8e08290d11242068449c867b129e2f7417f82e312ee15ec801896d159a06e470e42e392ca04148688921034224e44a782ff17ba19ec4bb857b20062b34585896d037220cc2f086ab0b1e307c4b9914918c5068608281a105c62fce8688bdba28a0442241c48322160e544f6836b0cbe1ad422e8cd693bb0df40c8839285c7277419982fb0342253c5f58907033a248433d81050cc20a7c5ab8969188e25948a4803f18721f2c3e987050e5e1b1c09082e316cd2d5e815896a93bb041448381a1129e27744908ae909ee29ae606896893bb041444389650d5625cc48381a1129e19ec2ed897721120a7c4b486c509ee37cc5c9480f8ace25c20d0c1050652221c0998907101e1aac33d8f4b12ca25cc25183af124245246b387910f9a30e2099c329110e434428280db009a04cc09b8bdb01fe0682407c80f0a0a2772407c1050652221c4b286ab12e619ec40784f712d225ac2a2897122de25da45fc32923ed203e08283291be625dc33d86ab17261a7c418872f120e221c4b28ae9124200fc8a489731cf207a418e8b668cf72fcc4b541e78bb627aa0f1c1b703c5061e18e803f0e62203c6978f04820b079c4b3896b0a4a079c4b3896b0cf61f2c62e87c9150204140c385f91dc519ee0f3896b17d6259c33d8907033a04140c385f910ae2264602855d0ac61a6c2a482fb12ee22fc3d88c5d0d8e) (ReplayFast.packedGroup 6 0x57c69144b5901221cc25a8529135239144a04809853e2024439c9bd131239144a64809896a1cde5fe8bfe83b73fbc4e78985126226e44d7831d033a00fc2b38737194a14a44ca8831106a1c143e781210aba039409281da84d7037c2f081190bde16d43298025809a009449a8929124624ac294856700c638ac4928835026e1f3c61c8900804b04d4026802510fe23f44d989bd2302262439b84a303ce26644008807101204dc3978c490f9e1b1c813891b1e0a48b474081c50a56149c7378f68804b0af4026826b196a14a429e853b0a6e04dc472886712fa26a448784a303ce0c740ce803f10021ffc3828a81004a346416447878a921e1a135c29f04d621cc18e86c5113a25f442d897f1c5620c4419883718a2307c3638d7713d63a0441f8e89037207141a88df5170e0df469148739222243c4848e2b0993128c64881e684d70a7c0268335026e2b4c418883318a2317460f89eb170640b44be897f242635dc0dc8b5f099104de19a813681bf04642da8d6f01be23fc44985fb009a128c13589bf125a26ac31186510ca614a414f86c51d2e2aac634891284d7128c026864f116a21cc478892f135a33841d6891513ce251c634899309621f1c4d08d7b09fe257418281f302ce1eb452f8c5d183e1f24418827d1dfe3ef4135838493cf24bc14f8b0b06d20c444198837183e1b1c1ca819b032a279a634c505066a362c91d4aab935614a4311921513222b4c4188833106a316462e8c1f0f9e0ef46748e2f1766158c2a4815111c5224e08c80df0b6a2ea409a88ff1ade1194449864f136e26b448a8ce1194a018c3ec88310f820ebc54d83a713423cac7b880b310da45546a7895c912735bc47f813508ca2ea44da89ab122631a46528529106620d43ec8c1f0f9e0ebc772899f1e563dc4059886d22aa353c7c54465912626ac652852908c9224e327889291ff26043278982912726dc67088931359037e6b781190b6a004c7f789c7130a27044d78529171200a455589b920e623fc0ce8359106226543088cdb18a2268c1d78d7709ee037c56888c303722e1c7cf854295573fbc08c89850bf624c401f8d6f171200a44d78529033a0c7411082f301ca04846ca87028e4701740ec828509ee2e1c05987230246164c38384ed075e1e44555422184420ca44a44b899fde257c183801313c104662da85ed0bf218145d48d6f026a2e244dc8013138e24c44e080490cb619644d7811912be07cc2948fef11ea22e4207869f033a20c441a8c5115361f8c3e785811ba62b0c1d789a307be0e641f784fb086a1e2424986bd0a92157a08ccb890bda35bc4d785290c0a24c42fc89c71fde26e409a85b50d3e0f2c0ce831d106220dc4a48c510e0a1b1c1948d7703720b5416880b306a220fc10f8f0d02312e262fc81350bda35bc5d486050b6a361c4db89bf125e26b47158831106e31443638583177e06e44a38d9106520b540598b8706a21814497829f107e245481089931712432c4d04d918bda26fc302892f0bf226dc4d68e2b106220cc60f87e30e5e33845d485b50fb20ebc4ae81f30b4a0f7c182827d053e08ac249803d0d2a10d26c3c5f9026a17b46b78ba90c0a16d432786510ca626d449689ab0a5238ac3ec8831106620dc6288c1f0d8e40f46bb886d037207146c3895b125a22c44378305053e27ac5a18df503360db47f44d878bda26ac2fc89b51c5620dc36388350f9e18144968b8706a2361c4cf829f107e432c4894d8786520b540598b8706a226ac29488b111da103c2a284b717123ec44248d910ef535be4e289cf0c9e272a6b5c5e10b1934be61c897c95eb319426342219fde00a415688d7132a06741b482bd11ea21dc00982fb135e2bd44f08a530a523cfc1968831106a20dc0048f0b06ee24c481484f718921f3c36381b9038602cc05e883f1c3a135410f8221130a0ebc61b84231c3e12747374d13922a260c4a38eef18712fa64898945137e2604251819d0c463ae25e4c5c117fe2fa45e4485d85aa078442e82d28003031c00090b099a70f542fc8ccd8a0211ca639c3d10b2530362a28dcd1d9512562a38527092a1562602c91f233e25425f5c4ff09dd2e862948ba296ab128c74542cb935e3fbc5ac89488433165c1b482bd0cc20b2c3118641196e232444689251252490c418821918a231745aa85b7152e335c50d8ce8859719844c98ba1125e20741888369135a3b2441b86c71c6a05dc2e1878f139220cc60f88310e9a317415e8597246a2d5441584b1116a23c443992230336279c04d895d0556455403d86d10dd202ec0dd856f0595279e49785c3053e260c91b8b830caa195c31c863b22650b2e1b482cb0d6629ec87b421990622a844f38833183e3174311856d0c8248444998219190a240487791049743490c29789af15c719044d64a9d83ba0902278cf41012a13c2441ce7511051906311864094f7195c85b4a67896e334a477cf6b202d227e4a289ab132223bc4894839923a24a449288ef12011fe64be893b12f223bc4844767935a264c48a8947125e0c5c4774665921e03044c6463f8a5212dc7d88613175d15ee5548a810b021a7c1d787668aa3044c19b8335123e0f2c44f44b592fe248c1e5893a868333341a08664887712dc2a880ed09c50d065cd834114f631ca1a0c34123ea14a4597857b0c7e12d454e87f9199a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40462981a31306227442d88d9121225ec491897d1312194c0ce829f063a151425b86230a5215743e487d315021d9436386a50a3614647118e8906d605f472d41a380c6037c0808c53004a106425181a3122a2404486890f1236438c31187990f99068e20c84a301be314c012819d034624bc49389290a8a15843e48a81125232b449a41a38832128c06f8063031700fc18e8158830b0c7401f85db033a128c55187930f9e048c6b38c3901662db20acc5db0b5616b41ef81e9030904061979184804b037c012810100c61f546eb804b14fa10648f281591366246c4cc922d131212c43e582c318ba24d49178ecf185d056606f806315f20094080802914fa47942d688eb036e06e43ea8dd70096106480088350f9e0464311818b07b203840ac418b94ea3b3c5f04159906e1b1c4198c1f17c20d646a5821d0856240425181e68233260c61c89148203018c012869b01be018c2d584eb09fe27cc0128a7d0202106409a91e5005230bc17983f308d20ab49198d8f2446102c23292290cc9040606f802500c616ac27589f315f213fc2d68a7d02b202bc05880b301a2068c8f2813505e6062c2348f47040e2bd48dc40258462037c0318025020247fc2d64101804a08c48f281010232037c20c813507e627cc906846908ca31943dd446994be31743e488310d3e48b2232c999121640b475d43f3a3ca1f745088a6d10661a7c4d9894d12362d644cc40258462040420c81190ca2194c06f8063004a47942d681e90052375c199832905f61a6410e84ef01ca0fca012c3330832046432980df13e61b2401242319452037c0318af9005216b40f489f30202106408c86510ca60bec07282ef04623f5410183f308ca24d44948923123e0d6429490ce88cb0a7c172896312ae3f3c4a885290bb61b12172c37505663f3417243f3918a211c4448909120a240484b82b3053e176c3ad82e4846313dc06f806315f200a44f985ad0202046420c8c7109aa148c23a854307b6445c2c78231043a246c48289010763188c8db421d843a26241618934843b188c1ac9151106a20dc3e786c7187210aa0c2c42502bf290c5b3410181be27cc19b83350232018c57c841902be26244a689351c8a26f469285ad080e2fac080901920d9057e08c84190c460cd419b80df13e63b4c32882fb0052400c0af81851096232444689291246247c48e85290946405c39e8f651882341c419882b0c2a09540b9813f02760f143b08f4f076211a20c2c623053e23bc1c68c3122d9057e0148375123e472c26489508233106408c8ed3066e0cd44978947139633848d3881c8233106406f80630232272c6708abd1a25046648a841906520ccc497829f0232469c7114119922a26b406f84190eda1dcc54087cf139633847158c39136e375c4c140df9ade037c20c864f00c606140af87870f820874879811907e5087620c864f18fe018c0c2815f201a0864436841f043a2b5a0afd185066e0cbc83c411982be300c27f9011023108760af85071305061620c864f122a1f040c28c39130642144d68063005231fc10e886d08ca3ef441b85630aba1b1c335854516ca20fc4d08805048a24ba232c501229e2b5c806421d8832193c48a8c7f00521f040c28c39130626b432b865506261b3c10e8f3f125e1e1c76191a6830b106432789ad0f922a0471581190fa61b1c48a87c100c64214228886d0d3e199c63f87d1107e0bec6a5892e81bf10643e089bf1356188c0c2891301be06744cf85450aba1f245408872830b10643e084651616061441a83370f9e224c87988fe9127106403189ab137e1f0477287d52101119620c89bf0c4626ac3e0806310da0cd420f91850d36267c56985070a8a20d468b83f2830b24b420c89bf0c461f041b48b0b246a20cc41b8119183e1b1c79a809b22b60fca06fc4190c9e188c3e0891308ca24b4367886d01be0ca40c28873a2a225ba0c2c95b083220dc363818512dd119620c864f1226188c4398419066609141f9911108c921ce031908f122610644d587c110da2fa4189802909f6449c8048f3e81bf1064327892d1356194432980630d3613ec1f990ab01bd1f0667085290c9e26aa228cb0b202e338220cc0631fde26bc4e78529083225248a987c1161620c462e8f11132a088453e4419935e271c4e785291fde067420c89a30a8a12dc2ae87c915021d9428c860d22a225ca20cc0630f822b5c1948fef033a273c4d7852914fa13ec4ca898509624004418883518ba1f3c26284c7096a158c20c841b01660b5484181b908a224c23e0c9c7139e26bc2948fef0f8225ca404cbb71fdd1f064af82b31fba0d645b2876d15021d8c7df86a48f5f265429287ae843b0ab40608313161208743a5876d0cce18e431d87d11d120644899429b8bb60a6c31d8b8284d73fbc4d7826b13451e6660f81e68f0f1f044c844b58a4a1e621f9c8ff130909ae4af90d51ba5076e4a08903126e374c5d58a0e82bf193c3e089ad0f8e268208cc9b5136e193c4dc40df807e128c2948bff106220d462487cf084a359c68a8ee51766415c1cc878707e5018e06f85e1026a17bc08c85b500c6271c4e589b7130624bc4d68c751c55018e06f85e1026a17bc08c85b503b609ac25a89351252248c495891d0a5232942b380630fb220cc41a8925075e307c3e78c391dca24044938ed31e56) (ReplayFast.packedGroup 6 0x26aa256c91712be2dcc4d144838a5e264a219c649075e15642198df0820f041c736416982d238aa21ac471086905a60b4883088333c1420bc1850e65102e6a185ac87fb036c42e43f38f2a1c2c19cc19d063a0482076c9b3125218cc5e140df8bf20f5453e81271e55032607680e913dd018e2ed8cab030a201a013c025004e269c01380251336268406480df0832188c294806312aa12346298bd5121a249c194888715a6162c41b80b30d8e1e6c1a88d3880c700940138063124e0c1420c829f1342188c683802880c7009401384190192037c879899b0a52268431188a510c623842cb890d033a0c1c031914f1932262c5698c59106220d441b858b075e31443e786c7017e29842b191ef133a19ac33485490905018e183819d133614a449f836918820dd40144027804e068c01280df0832314c19c833700c6255c29484ac80c703240d1802706720ccc19b82fb0832018c1f98523196a338429485010c4625041b482ab1d3a22aa031c915121e240c311854500c50fce8a58b568673037c06480270346009420c8887196a3264629840f0b2e43cc25684c90a8a0fca013c1a30192037c20c8027125e188c49485450a520ce448f848d120206742ae87c9150238ac569821d12550ce629485450c4640ac4809145123a018e155863e804f037c0648027228a0ff40d1841900c6105c19c861f0c4604d47e78c4314c6264a19cc02507fa009c20b8c9901be03248a281a30832102c0d18ad31062317465a80c9004a037c0318339185a350c1d786492371102e569883118a2103c2cb92350b9e289c44291450aa225042058946882f068c20c80c9004a037c443821d228a0bec09a8339246a250468088cd1122251c58384b70a523ec422385cf053e1a7c4188833105620dc6288c1f0e7e1b1c4f5851b1aee128438980ab23da008219cc9a91a2244f431f89b6804f0ff40d180c9004a037c20c8063199e1624260888706720af410e8135082e33843298651053e14a429e853b11ca219c4548957121e47cc01386a106d62cc4370837d168616c43b74027906220dc38287590d8e009c1b58d38882f106420b81a28b130ff466781a3083232d420b44c98ed22fd431188470816243a256c95d2412241475b8bfe882f0a7c014900106b220dc3638d3919ea24121fec0df0192018c24681a3083216ac2d68bdf102e00a41fc820d006e0d6454683fd043a360c41888370e9a1b1c69c921887fb068c014835900c6037c2d68419004a326465a8fb521ca1d9c418883718b21d3436383af1a72350c90c41a38192009406f84190346272c2468be704ce221c76183291d8a24d44a68cd3137a1d3c0144267891a246c8ef899923ca36f475f87cb0fa6253462e86c70fae02cc3cd83511a723d2c49a41a3834612dc4d94231895a37c20d1c0df004a032420789cb10fe23044b189b323be068c2bb8d2507be08744cc91e509be2a543da8a5f0eca192428d851908b2028422386131a1e0ad4635421d8a023dba0d1c41913961944329802523be26cc03180df019204d48c081a312c6087415e82ab1c821ddc87987b5162d087644382fb0a0213044de88fd118221fc4a69145229e2b5448d8be7126a2c546e9902b1d160a7c3da87bd0a56149c2498aa90e161d7c3638027087a0e541338588834726cc4b1899923ca068c4a691452056246a0d1c963057a280472090f3123505f64bd89a71316316c4ce40c980c6106406f802502fa0ff406489a1133625ec4aa89a703ca188c251821d127e068c025890d18721f243e68a81183e38ac0f3899d1d9e249a10ec97b094607944d389a108a20da417e82ab106a2b3410e87cf0372262c2ac8c5918b6364c68841a383ca269c4bd89a1066a46140d1898b18b2316c1d78a61133903261fe80630832037c012817d019208c44e589891366477c6038417099234941ef84df0f7211943c886631966451a264c9bd1c8234c4868899888cb26cc3dc8a9b183e1f2c0f38ee5126a43448f244179366262419a91851332068c698917b137908c61fe841901be05f42cb82311306216c4a8897d0c46102e2a28ca50c7e3ec441882b7056a2a6c46584de8463106406f817d00c600941fe80c9081626b4118862323ca068c4c68c5918b60ebc4d4859114c206e46a8440b8a8a14a477287cb153631e2064c41907fa05f401280c9032326244b191df12362f9c5aa40c982fa03241f9895681931064012817d07fa2c8420585450a522ffc3b4402781de0c1c36c8b310de21b847438191056e0324013440b906a1f3c871883115361c1454088e510ce22a44d68957121e47cc3118b4b060e0674090841721f90ff620c80df004a05f464c920f043a12dc4d9823107e7243c8a5896a846326b4311897d0946434408889291282079c6488450843b26844bd89a703ca128c3118bff106620d460f87cf03ce30e449390d1121905f603180df004a05f46298c990832068e8f281a3043a264c4d689cb1342316c77283fd136d08768f2821d124a249c494893521c2358210ec4a3053e176c10389a71366477c77287c90f9a1d9460f85190c1a079a103c6230e6d068e4c1889d11b225e44bd892312fa2624329865118b215143118d611c9220c44158835088e110c6288c5d0e7e1f3c3eb851b179621c485e80a10cd21b845b1880c82fb009406f841900c6)) (q (ReplayFast.packedGroup 6 0x23a484180b3154d013e4628227011a023c02780e500a31c24090404f918a07fc4648325044e0234038806f00da014c047804f00a22ae447190c910462a8c09180b305a6089c86488250d8e1ce2113c30911a207fc464822711ea0c6401588ec86330c244688315119a0c844628319146a238218cc8e5062a233417d81ff1192023c04985450ac21f2c54d8aa1074e2e0446c90e711d1089e113830911a20c5446681ff119201c4037806d00a6023c027809300a2239421288e10a8a15843e58a9b1d96039455c8318884b089c18a88cd0612234419088c503fe2324038806f00da014c0278051012e082418cc9d911c5089e18488d106422314047809310461f3c2b0905711ca14942a2831884470d4453b41ff844e23e418f806d00de0144038804f00a6088c471822711f2171c048808d011e1a3441088230e622a8c11581e903e6234421281ff11891096036806f00a201c402780530446238c048808d044e23e42e388fd0d1a2084398822b03e623440f488250d8e122c466832705e10c666fe88dc844f23f4036806f00a201c402780530446238c35588f50b86089c470831911ea2394048808f012614a42a288290abe187c31987c911d217e41448ae711b90c6611388e100da01bc0288071009e014c11188e3011e23645a988e4844f1aac47a806d00de0144038804f00a6088c47185c30122024c472852920ae1f3460f867711ca156c624872f0d5623d4036806f00a201c402780530446238c2e18091011a024c2c587c90f9a2a0460f8e2b0cf223a430f831911b2396421283af0b3a089c2c943198ab61cbc35588f500da01bc0288071009e014c11188e30b862f3c2fc82fb063206e46c4458b91ca14a482b455b8d5623d4036806f00a201c402780530446238c2e1809101262004013867689170da4860431991ea024404986790c3e163a113c1b9044d0aa61948b1a8547148c6f591e48447088c24588f9055206e4028805300da01bc038804f0546174c18c448b80a201c4029806f009e01b489982230546159c15481b90122024c24585b50bce23d401386211c7619ca245c05100a601b40378071009e088c15182a9037244cc245872d1552156c6bb88fc89170144029806d00de01c402782230546122c2adc5cf0e6d122e15481b901220234558822684470aa40dc8091011a024c2ad88d90d9e23e42f0822311ea009c2ed858b044e07a42d783df091638f2367c55b11b2177415481b90631156e2ad85b18bc616aa2c5d09d1c79156e15481b907fe088c47a858b0ab623e42ec83198d16208439883188ab7237447a88e10122023c049802711ca14942a2855b0f961f3462e8c1f1efe0ebc56791ce8b17162c10e88f88b17305c30f822311ea0aa40dc80910126176418c872f100219e218cc31f1b11088e11186ab11f1088e15481b90122023418f868f10421cc411181e918750aa6028807100a601bc027806d226616c446686cf11f223f4154858b11d10aa618c81c70ba60aa455f8d888b170144038805300de013c03691330d9e23e42d888cd063223f42c588f5193a35922c5c09101261764311858a8d9f23f42d888cd00a201c4029806f009e01b489986cf06d20c4442a90c08d9f01c4037806d00a6013c30f8e2514d516c62d888f90d9e0b5416b82fb06a243043b88c1f0e651b3e2d888f90d9e1cce39987378d5623d2399c05100e2014c037804f00da44cc33080270e651b3e36788c50166023404788010e0a2e3a399c091012619d471e861f0c4216d42c788e88d9f16c447c805100e2014c037804f00da44cc0488093066a221406d86ab11b2237447a80270bb619dc4008c5110a223a42f08b1a8b630144029806d00de01c402785b10546174c47e873722662dfc399881b10460d4452f8aa305a202cc046808f05f6048c46280db11ba33a447245b191fa1cdc059805100e2014c037804f00da44cc046808f0b622c6c17d868f0d9e208c47a8aa3103e048c06b88c48b63024404985b50bbe23d431185b08e730d448604737863e1a3c41286c71d424302399ca830d151b3e04880930bb21b3c45181b91042163c60f8c8c8b17162c45146cf8bb2228c5258d888d8b171434546699e36157206cc33701b63a8c61984d501b24802332c5fb1a95117e7ff8b60873b15944ce4061917a21ec4f7400195020d7c5298a8106be1a8c31f8cf7062a00045408cc110ce0d7c35189e308ce117c3a58a3104d22cc438686d90de21b7439082ad058e06e4454863f19ee479463784c10a46187c3b182bd0d5a3fc43308d65039a281c4d582170b8e38dc7c980a5104229cc063879107aa01844be40018c7e117c3b1874b15020d7c156839d1362219c44d8cc113c61a8c73e8b6b08ce14dc35a86dd0db21d0c39d86f1062a2cd4163857d00021a3454f8f5c8cc73ee44d1463f95020d7c331863f0d45198e54086ab1bee26ba31fccb719c1185639c8fe688bf23941ceca811bed01865408e3708be1adc1ce806088bf1b648de845f0d4d0e7e1cf85191be21164463848509370f1c69d83f0886b126c2a3855887ef13d47b88e0d09aa230c024807d00d60fdc21a46138efe0f1a2d8c68b0b17295433c45898b1a09dc32545518a9242f2264c56b05721ba20bfc6bb0db21c4435b839b02fd0bde74f82f6888315a409f8d1b1b2e11044f642198432) (ReplayFast.packedGroup 6 0x229404c88b107fe05542d888ac82ab047c45e8033111a00b444a830d006200bc7308103903227f417582b3113100b6019888d05ca229408f88bd013222c40818155113a375c4568e610066223417288a502aa22744118aa3013222c4016802f1b1a0c020aac033111a040c45083f3115212c408f88bd013222c4018802d0bba2c04520881b0372088c52f88b9098a28341d781551159040e08f831f117900ce17288a51142047c45e8099116200c4016802f00662244081889d147a108444a888906361092081c1030066224404c88b11142047c45e85d1115a29d444a88c11b922262081c8a11152149408f88bd0066224417288a5096202644588bb11112040c44a83030d2227fc4094223823e22f42eb8222861f047c45e8099116216d42f585f11172088c44e4033813222c417288a5006628f444a811f117a1084444830f00a110861ff84fd09d900ce45083f3115212c404c88b1023e22f40168033113a108426287ad0f22108c2da85d10bae22b445c81df012246d21f9c52511510b96450811f117a0b9444a830907e5108604c88b1075e0f0453088ac87e7136c08f88bd1c9a380a172c4db1142047c45e8e030e2e208c347811f117a0264458831f062a22347a58890823f047c3d982e50916229208fc7011056047c44e809911620fcc44a84211112451444888a915762302245c02f1d9622a2210c02d005e2e2a1f9c701013222c408f889d005a00bc1f98891228a222419c8c5311190fce1f988a10e02047c44e8099116200bc58f848d11110fce38080991162047c44e85ed005a00bc7618101111a0c0619c8888823f122c08f840f05ca2294016802f006622a425b854509c21ee43de87910e1634542e685db115a223429f812b112222241898b36823f228408f83f31159047e2458099116200cc17288a51142128c016811f11120c0421083af1ad6187c33084af081e22a48f290e901250c063c887cd179622a208fc40f05ca02644588113023e0bec18085091be50c0618088ac87e70f0417288a5095e00b401986ab1172173421183f30f15047e207811300960b9445288a1095e02644588301115a178408f88910d563b3c45c888d030e1ee471c411f895e00b401780c1023e1c041f9c7b31c710c0646088a10a6e300c24542e58916026445888a90602230417288ad0c6619842e6802510210c064f9889c85cb0c041728329112202644588ed3111229d4446802d005e0ce438188c10c7e00a2172c8c11152225418082fb05ca2244409875715021d2c58581051e4e148c6db88a085cb0c0417d8031005e1aac19a83331172222444682e511310c064548099116217843ea888914fa22845e7889d005a00bc1f984df0f5a1ec43c8870b0a7e2244060811f06020c5c44a8a75111914fe04c88b1005a00cc35588b90bb6128c4468f770841137e29284b1013222c45ac84c511220ebc3558a611172176c44643f3813222c42f08a7d1142149425887d511122f3c018802d07e6225426f878d0f2a297c39a8b59098a22441d78a610b2222340dc830b04510fce5e783f309bf3454245c6ab11710fce04c88b114ea22342f087d5111200b401783f2884b0aac3aa4051805a00bc0ce80508447103c7288a4d1a290266460848b117a00c40198a590a7e224424588bd044622942ad88ad084a228424588bd013222a4297878f06b2226204cc8a90a5e12c424588bd0a7e22442da85c7111a077c347881b14be2a0426280990d3d1096245853f1122088c452802f0b16137c40c89fd084a22542f3c0e71131167627a8a92884b122c45e80330062320c45684df10462a8c41087e50a7e22442ce888d0b8e10922cec02d005e077c84185570166047c444458b917a156e1908309111228d444a453f891622f445488c109d314a45974425884a411226fcdbf0917122c456803100661aac45488c1117216dc8c48e2a891700c4016848b111a137c44886ab1152230445c85290b860c445f28b0a89bf230426f85291151137e245888d04462294018802d005e1aac45c85c309be222418e83ad16ce227439585f909f628bc4fe8ad7208a34f444a44df8916223435588b90b86088c452802f0066426444e8d7b112a0c1469f878b1a29122e11188a50bf6423c44488c1005a00bc4548529033a44444488b0b062648744184223805e00cc45484b70916088c2a284e915361f2c35588c1117214a42db8bb30b8622b444e888d212a2edc4444223891622a445e85c70b72223445688c1096e00bc01981ed0a8a14a42c287b51e06224454082fb04461a8a245c8a9096e00c401780330a8a13a43dc87e50b4a10962b688b486330e6c3be8779078e18a422442278a4a262a047c08f02f907fe3ce8448811b02344b1409382263fbc4d391df1312301c23284de812316441d48a24811f137c3da8a9b15021f2c5d9897d1c5625fa046c82712b101c64d98963123640ac4d3406f8a7e340a00ec04f003a386c022406d809e007401686d680a70bf43b5404f91fa013c47c86ab11ca013c47c852903fe232404780930ac61f245409106809f014c02788d1044e024404788250d8e0e4c1ba88d4809f013c46682270d1e2094363848b11f9013e027822700a6024c41188250f9e1b1c860835118c628d446e88e117962392029c2270d1d013e46281ff1192089c046808f009e))) (q (q (ReplayFast.packedGroup 6 0x16442fd85e104310dbe4d98369030a255c14488310e9a01e40dc8833183e090448786ab02563874494828f12f9000e14488310e9a0904487818512ae0aac4d988670a76479429b853d025624a43688002851326cc35580a588a226ba001c31b0de60aac17e83690e9a1d6454d8f2700f23c8c06381bb000602941414241830a255c15589b306d21aac4d788670226067446b898d070a266c8f9805306f60df412086a306de27d4660853b0bce187c18182890b6212bc4be856107ca1f2c54d8e988483067415582fd13660da435589af106220dc382874d0eb21b1c090807905d644341ca803d037207a449482930bf609021c2c9b3030a255c15588d7131a0bf41b486ab135e13dc1c287cf08a220c43a68f2700f202cc0dc84d31c3a148c697438585fa0da441a87510d4648fc793418593660e144cd840b121e06144c691e5189d0616205890f0d5626bc4d984f70fe624a4024910d19a61dcc0c2897c8817026c27f87f31a9e038a1c2c385131a102c2f0840d0202243a205c385131a102c1ea897d075e1aac4d789b31356170460e878d15021142206c6ab135e314c393892888170e144c686ab135e26cc20585e11ad6040430f890f13ea20dc363910d18a624a2205c385131a1aac34489ab0816243c013840d12fa31b4460440d8d5626bc2e086ab135e128c4d983691926187c2c6840d0bf624a2205c9ab0d5626bc4d9812b15c624a21c2c4db13660af435589af10ce14dc8ed8b0b106220cc41a8c5d183e1f3c788864915be3d5485f890f075e02cc04d832f12fa128c78e8bb30ac6152c0c683c51f0e1a5420589ab0b822d3c5c1863b0709102e53a840a85230c0c2134247a2222502121c1df0bf60ccc121824705223b3c37e8b8704291c9e4b589b300021db4886428f935a26bc01385db0c462e120d9c1af03660a3a0fdc48b0e4e07ea0ffc685145e1ecc0ff48d5a3d6163a04ac09509ad23460bd8754919b37846f6819881f3067418e833901f2048a465c13b027a2326129824f0ea9231628088c18bf2320245ec9511212452c4bd43b192aa269c49389a103ca0ec2086c10d145122e67e0894c916b307c8ac48b1a482246a456c10905e522a663880b3208e28a2436c1a903a11fc64a2894710da44847fe43fd8a0a0cd41fe4643861e1fc432148a590062e12451cc0512bd22860cd8195093d227625191749137021c15346f19ea21bc4164489980fa134a44bc0871625049609289a2912b24345cb897a912726a48fd895891230f1487c464784aa1ad2135c9491fba09aa2e7ceb50ac1037e06f8cd28b7b16f42e788968b7b24c42de89c088f3036c84d447192f6176c4d142738c46260a11bc3d508f211c411b8db484df09cc54e406580ca191c137881e899f077c574833314c2133c16a46f18de20c32446c0db064e13e442e4889934e477c7e981ed07be46d2442c5f710e70c946a5485595f62f7c00648298bea36d2413c1950789205e12982550191204e5968fc2901b0aac78b46578cae43d2402c0fb05e51f5602886e88f833b3442c47998c6218bc1804795934a15144d844ef8a421474357852b06190e8683684ee8287066c0ca8143060107fe7ca84e4829f1d9454091e517fe1a7c351851b0a3218ec31c814f0742121402b81fe8e2333ac4cf458b8b161c423c5c36722c91e1e49f84b712811dfe6578990873b0e744cf417f89be0c02030c4250601013e0278060805b00b4027817e888300b402784408ef300b40278b92819300b402780c8870b013c016838488c300b402784608ed700b40278a7a8ecf00b4027923c8eb700b40278f4e8eab013c0168e5a8e9f013c01690c48e7300b40278a028e6f00b402790d28e6b013c8d04635809e18d21dcc04f005a0ee20c9c02d03251cce027802d1b59197e027802d0cbd1cb6016804f1d6112ee02784ba850700b402782828e5700b47754709809e46f224fc02d009e127a373c04f005a466a372c04f005a43f2370c04f0dcd1b760168b768db300b468e46d7809e2fba367c02d1a1d1af60168f12878b00b402783c48d7700b46ac46b9809e00b450d46b7805a2e921bfc04f005a0dfa35ac02d009e346a359c02d009e3432357c02d15810086016804f004104be016804f025d109e01684268083013c01680408d0300b40278e628cf3013c0168e868ce7013c47b45f1805a013c6cc45e7805a37d22d8c02d009e371a002c02d0009162e01686b88ab700b4359453f805a013c69b44fd805a1ada26fc02d140912be016804f13d9122e016804f0dc91096027802d0dc10fce016804f0d7901d6016804f00e90c6e02786ba861f013c36e4057809e015a186c04f0db10c0e02786b48603013c59842e5809e23ca111c02d0d5d074e016804f1605055602789f0823f40e44df85c11305040e8b48d53125502664eb8c2a80a33f5c4ba40338d022da490840319de201aa017c5dd0d1500b608f88bd005a22541848031005e179a018c11f117a00b477c8894805b0264458802d023e22f4028888900620bec18f8315111a2244104902114de3d5c74f81d3001a03ec1879140806300c445288a9096e047c01988bc80a322a401888a5096e047c45e83210067393471c4031823e22f40188d4f005900c6444832100a100b608f88bd006200bc019888d005a22541868155113a040c580415585ca) (ReplayFast.packedGroup 6 0x445c23b806b04b6073438d84df013e19e21b2c3c507290cc605d80c302fd043e0878fd4855310943cc428f848e267a144c247124d09de1ac8d110ace3d8c28a8a1c84af2684123c545006506c601f91d1036203e2120ccdd22a108ee02383311b9632fa10cc30f0e8d06fe4d3899d134638ac4cd41b18df6122a0d0c849000a1e02094c64f19be44ec6b186710ece2122086c36b1e7620b2019c033136503b618e8bb700ee3a24711836b06060a342134077a23a1a82019c6ab135e000c4d4863300ee00cc49489ad004e159c0768941053e1ac464a88010ffe0d446288705150240fc6bb8ad3066a0ca40dc857b121e255c16b9183133503b63558027135e000c4d48077006603b2052cb6f16c901de0018033175a0862029c633171900ce02991e50065014e029890f0d7e18044d78003135243444d585650b6a0cdc0df80330a4626cc319807713f22e144cd880118be2b4203bc053121e1afc300802680a7014c4a080771e961aac4d5805312820ccc0df80a5133626cc00189a90aca26bc2518633004e2752052c00313520ccc0df89ab0b7600cc2918af115a226cc4d783af094618cc5a087dd0f26367203bc0531282453c08980330a4601dc052899b15a2043463840a5800626a40298941066606fc03b89ab0b76255c0198867136614ec29e86ab135e067425d84a30c661f2c4008db9170643fc1e2407780a6250419981bf0bde29f44cd89b3000626a435589af0b9a0ccc4338633135a067481f86e480a71aac02989ab18a601dc4cd89af12ae0aac00189a9022600cc43389b3135a2e6c228853b0a7a2f8c2b388310392070438986dd0601014e03b899b0066000c4d488670d5626bc2db89b30a7614f4319819d00a60cb40df81a10dc9014e1b48313033a16dc4cd811310ce255c8f9805306f60df4052876f10020e5414e83c50bce195472540a598a21c1454d82ed024206c403640778066148c27b8ad118e226cc1d780b300ee26ac10c8003135218cc6b68b4080ef48e478a895705f63c9c3a686ab10620292019c6ab136601dc4c681291282000c11d89ab006620dc36388350f9e20cc3f788310e9a434448789af135218cc43383690626067461c8ccb072a25f414b829d1d8626b401389571aa2159c5fc8a1f05562d941be81c104ae32f42f3873b19c6121c03a423b935e000c4d486330252250403b898d0d12219c2db836906ca20c4419883718a21d343f18c1f0d8e0bb454b8b410cae070411d897d18da06fc3268ec305f6243c4ab8f271cca332c05e83b906fa2a94257423b935e32144d641bf8d1225f46368eb282df13dc56888c30a8504a603b898d000626a4199914f12fa04a45788a7d136626bc0df8c39121e04dc7b880db204608ec23a854302de0b620dfc6331c4d04a6355899b136626bc00189a90c6601dc4c6812913564344487914f12fa1734433819d0dca2a048fe412980ee26348a7897d07d226cc5e489ac81ab0db41814077843201dc487812921e625f203bc9b300ee25042608003135209044be8a9909f6266c64c86ab135e091c4d5856501aa437401440d58b6e18cc0ce88670a9a03543e588011062158c32b8f071d4a0db42f340d58a9615342db85650c66044c4338c5118ba2a6c3f18b411456410c3eb83bb037202cc05c80bf09661b5c4ab88bb037e0354339424780ee2504120897d1532067435589af098213ec64c899b000626a44338f4b135a3f0c4ab8567106220dc1838bf50d7a1b1c2a6854b2216122a120c12904331aac4d74129800627a44d440778182000c4d4807712fa30f476e89b280ef26cc0608edd1646131c4cd8685048a0bec1b48f0a8067000c4d48c3f135d000e34486ab00062504094897d0bf2426410c8049006631b41ea847280671aac10c8003128204a44be9099009217e403b869900660ebc120403390ce26cc35589af00062504094897d2132243c10c892923ca263403b832912ae09dc34c831d053e06747bf84c5099a375c27680bf13560f7c2e180330fc21f9c3f48a810f9e1b1c12386a284ef0c7414f819d0f62297c36387c91a723a24123c9dd2216158c1b585e6848309dc2c6843d15fe192a03bc12912fa17e45dc899b0006250484c890f131a479410c89290d5626bc4d989ad15ce2ffc3b688311a7231741a8807715bd08660018246830b090c21785908253000c4a091110d5626bc0c289ab0b82000c4a0812907fa243c0ce89b3125200fc18e83ad0a46086434a86971b5209044ab82891336220c4d6428987fa1c8c4564241863a00fc14f85c103e6105c11542198006250409483fd121e24a401f86ab135e06144d585c1136608644ab81f31a5600a210cc2a9037210620c2c003128204a41fe890f081e012c35589af09461784767818b125104a635589af00062504207807912520a7c4d991e50bb6081c4d64079802e077c8768243009604a4285400393661aac4d78241121e000c4cd84ff202224a403c845101be20cc4be8c1f051d01e635589af0482243c001899b09fe4044494829f030a255c15582fd13660da4433898d23ca2c2c5669155103a20c44198835106e06e40dd81c30166030c05d837b06fa317460f87cf0d8e17c42f383950ab206347d48f870c3e1a5c2c74003800626cc1b4818512ae0a24418874d00f206e462e86ab135e0dbc4c68649075e)) (q (ReplayFast.packedGroup 6 0x69600188870d56314c76283870125068e4d38be70d56273c001807118a6099c0248cd301250646815803282bf000c2fc85ff026a17b44e289bd0c0a273c0af8b188317258c0148a2d06ea478a0afc0030bda27142fc85ff139e181449a85b5139604d4049800f10021f8c50481e91cf1024e013858680071aac0014067807e0ce2001c9cf1312000c0af89bd0b9a246c60380331396009c09a866f0ffe201c3f687cf113a236a001c067138a26244e78033012626643e389a70b82272c013856d0c6e000c4de40939312273c03389c50b8200cc4e580270ada024c8ef89a7206212dc61a409380ce27144e5856d004e26244e785c1180e024c001c003081624d43ef89628127272c01389cf026a19bc40087e31aaa39da033c9cf1312019c8688093126a01344de8137129a39144e54067939e26244cc8067126a000c4de89cb004e23ea033c989133247944e78c070066062c77289a71da6019c4de90330f5a284442889ca80cf258c4c48c07139e47944cc818b0ac6066c0198ee5134e154421a85db042e12c443f85e100ce455c4a689cb004e0f64155849f034a200462e874d098e131436883bd07660cc20c5c9890bb600cc25887cb0f9a317460f84c5206627ac1d7861f1ad5057e4e78003126a262448d8be702be178404991e50585057e18e8989139e176c6038033138a0eb4633852323ca269c4548ad10e0e0ebc7fa4093800624d44c489cf0bb6301c033894d0bc216b40f48d43075e024c48d803f062e057c6b340938bc2062c00180670b5a350c1e8889703d226244d38033096e477c49a89cf0bb6301c4a6887f230a040417d896314660a7c2c7861f1706024c2328801100e0f84765872f0f9e03c41128de31a921cca0c5c067129a000c27b84ed07be1014014835303162fac7b9906d041630a20c5c9351312273c2ed8c9e80cf1784001893513121aac4e78c0700ce0ff40c5891a80cf1aac4e785e1000624d44c4803323ca0b0c48d841f134e009c82640038bf6000c847891b00ce26648f28033222225345ac8a5f0f921aac91640038066019c4cc84b1131247948ef80031fa62a6c3e58bb32205000e4d391df0066019c4cc84b1131247942fd86ab139e0e144e581a31dca25343e587c90f9a229c62e87590eca307c324851914ea0ebc2228963228e000c791872a80cf00cc0ea89a7096e477c4c485fb0d7e06440ea85fb0d7e019a0eac5fb0d7e29f427b83330d560774916852314522b442698e55222e07520eec5fb14fa0ccc4a6832d12c61afc5f387d30d8e2cec4bb41d58bf61afc48d83d707a23a4c2c7894d03aa0774189806b01a6096c53e8c71065a1aac2918963145248b407287cb0eb2039c014425b931200cc8ef89a7096e019c0c8cfd315361f2c01986ab21c6273a033c033134e12dc2fd86ab0b5a273c1048190800716248a38067000508c601989990962479449a840f129a21fc88482ab05fe27cc8ef89a7114e096c1d78f7f1dae08c43d387b1074615d44fe87b30e7e1d4c791851908861b44141425b9a8630b2093cc1707aa21a46698501230e012409390c709b1095e1898217081e00cc8f2899909622cac0608b5923be151c2a486c10f62091402286c7065a1b2c4b1910b0849000e01389cf006625342da89890bb6170449a89c5000647944cc84b104ae447c234922e84af00cc2588989139e17044e291df134e2ecc59587cb1236317432484130125000e4c484a300061afc0258be704ae477c4d385cf096e0a4c361819084af13dc9038e551451061639280010ffe458a092c6ab024a06141448033004e095c311825b1a22285c2b387ff15021fb4796869e84b700cc29482570c460614144829f0d56009c5ff8833106e307c36386751ffa091c2aa847104b6340484c890d039e34e212dc29f062243ea0e5c3d519990616019854504b600cc2a385490d56268c431827703963444147802704ae188c652883110661d3460f87ef190a337c4bd844321e624341438d0103be0612143c19d062643ec1b883c4830b17ec19990ed214a061212dc6ab1346095c31182770396095c35580270066151c2a481e513460a3c34f8863042e20cc41b8c1f0fde1b1c66f913b03523214221825f12f60734879871b0e422434212830f033a0a5c143836d0721072e13b828f042e00cc35585650396454c68086330b6e27dc1b48831106620ac3058c510fc6307c5a08a97149e390c0e08549091612bc357825b22020a3c0fd85a484b70e642ad82b10dd1072e13b828f00661aac0e581b90a8a05a44d141cf86b200a20e5c0330a8a0af413b828f0aca15dc10b80330d56268c2a48547037e18cc2db81691066307c3f7865709161c7c0e79209170e12cc0b5825b039606a4678425b84b60dca0e7c0330a8e152435589a30c6609dc14785b70aee06fc4198c1f0cae122c38f88310fc605a410b82572102328c0e742778d560dbc1c282771a210e160ef838484ef095c31480330d56009c62992090aee09dc01443858bde29747678591099e10bc03c41cf8396073c1b5825f1c250dbe629920904ae1aac01385ef0b2e085c8a98d010c460da4228883110661d343ac87ef05fa01ec79382ab14920dbc46d86170c36069c2b9857504be0bac0e6809f09be1c6a1b7c1b904ae1aac0138033088a143c22385110ace15d468885910b1e) (q (ReplayFast.packedGroup 6 0x94629b9231176508ce01981b38a6e1aac76490db0025062e04585070016049429b84c106a21aac0098bb30f9611b4059879b2005047e355801281db12c429b8ec917a620c4415883518ba1cfc3e786eb098e131428c851b086a118c5d980a1073605cc1e386cf0ef61c343cb842504ae1124329825117f1022e0e7808a81570d44092853710122ecc1b48bb703161f5c059879b1276026c481408b8d56002c0928033096214dc2608ec9106220ac41a8c5d15361cfc3e7851b10122ecc04580ed0dd202ac0d9811f065221142368bd301662edc0c68f87121106ce2bb812500662d64157818b151e3c0443084630d9d03b604585770d56002c0198ec9106a1f3c092853710122ecc4188a9b18ba03b408f8b590296062e486809b12f5052e6f88a8f14f22f2a08fc93f127617e421940ed806614dc005812509621aac764882b0e7e14641d288350f9e20245d9851b10623174260832915ae2114693846d12f615b45e984c508c602840a8901b08f9022e29b800b024a1aac0198ec9106a1f3c4048ba90066002c09284b11d9220ac374808b096214dc764882b0e7e146c0558519106a1f3c4188c5d10662f4c37584c7098a10d4231814b02e60e6c12d83c50dda1c343cb842509be095c224865306ee06ca045c0330016049425885370d563b24415873f0a36146441a87cf10622a6c62e82bd22a62ecc04590c30051022e1ce8df1151e2f2c6d588c714f1002e355811f1da6099c29b84c10016449c076832915ae022c2da827681db457401984b10a6e04144188833106a20dc62e8c1f0f9e1b1c1658f5f01da0da4788916123d22402076c537120624744278943033a170c14f863300de158c0768670820b2d6c652400b823e3b4c1338033096214dc260800b0466062c3dd8ac7020908ce196869b006612c429b81cf1d9220c462e84c7016612cc1198e788017047c76982670c122b5c00542778372073c354400b806613040c58033096214dc26087bb04ee002c3d886330d8e3e748b0411f8d321aac27d8ed304ce00cc29b84c105e62ea41a08fc3004e09dc2348831106620d47d984b518a2307c3e781cf1bfe047c0dc8a1d19ca22744bf8981169236020ddd15d037509de01984b10a6e13043dd8c5d10622b4a133c40b0d5600cc29b84c104ce0bec5e782772222022c0e781b91d9220c441a872f0f9e08fc229819d063a158c702893084ef130413382fb179e1aac0199227185e3b4421c922a84cf099c260832901c239e2133c6ab0a6e13040149005113e20c44198c5d183e0b2c133832d048a3b44642922284cf14dc80288370d8e20c462e84c10052227c80188391a72240c32092228377130441c87f9200612c429b9005106220d441b8c5d0e0a1f3c36381bb0dd6131478e85510a8e0ecc0d889030012369c7aa8732837714dc0dd8d9f17a506ee15684b10a6e1304082836916563ab4418882b159a240448480bb18ba1cfc0e181bb1e3a1ce4262425b896220c4415883518ba1cfc3e784c70a362edc43880a10189095e050814d028108c64a88a0d12b1089618581c714c9068e481893f126e2b9c3da8ee88343159431987a70f5a31743748a1110622a5c15f86a682bf13047568032802f149416d8375002e333c0d089010006181c82f401786ea1984159852505b61304258804b0346005c42389090486128c919890306a639c406180031fbe37e40008c4118ba05e42a3876d1e3a057a0d1c375060e068679f800283232a2c014418b9292240c49d893d128614945578a0c82bf0f141c6412793324794506411787e61e92049c303052a12ba038c5011d65000e0198003022e049c4b1815f23be269c25b82a300e242545fa891a80e3000c049811702be0a8c09386ab032201c20afc11702be000c27d8c81022e000c35589cf09f6049c049818b0c9a418448d8be704ae25320c5c11700061aac04981270316064684c88b88317000c35589cf126a0a7c0938963012627140f9815f17720bec5f3818a824f045c0af80030066026c48d8be70d56049c5dc84fb05f63b14194894d19a626645ac80c10f621c2c56e811c824f000c08b815f07c6000c08b809b1236269c01984b723be2f9c8f289991b7a2cac3e5894d15360ca476f8d74822f024c4e289bd0aca000c019887f024e246c0d084fb0a02477c4d391e5133232640c8896317ce2edc59587cb129a317454d871306522b7c6828d7508b628ec50986ab094e02fc08b8351004e04d42db88908343049c48d89cb137a024c4e2815f0006103c019887f0d561a6c4e78027026a0bec5f381a306660cb44a6896304ae0aac26081d5097a12fc0d084b7134d068626082ab137a273c2db81351396159443f84db03ba2aa43f68bc51c66337c51181a9034107762db87e10ffe2b146518aa50ab637ba0eac5b70aca1ddc36f8b3d0e2a39fc3f087ff0fde41ac1cc871919462a948d681288347024c0af86ab026a009c4e789bd138a161c56b8b18824f057c00185070d5643cc34d8027066a161a049c00303464514355815f21e6272c04982310006068c8a286ab024e024a0d1c6ab139e057c00181a313e607548a7850115ae424a0eac0030d5627cc4d38be7139e479413380708347000c4f981a2834b0ffc73b41a38006068c8f285010066269c25b894d123606944b18dd305563dbc3da91810eed) (ReplayFast.packedGroup 6 0x9c56740ab925a0a7c29b8981215646cc10384350cbd0286005808f00be2bcc27f86ab2022257c48f864112b9023e019800b002e017c26d808f0d5602bc29b80a112b621bc4e082ab1c56300c3198369246a0bf48aa88d701da20c441a8981159a24b405980c30176244c2b5856918a21d643e78579039230443a78331031a02b46be40a18066002c00b805f09b6023c35580af096214dc2608565014202ac30284fb01da0aac158880b12be05a40d087d9037241fc0978337008e052410a83831d8103b601984b10a6e391c5d786331fdd02be2588537136a21ac4ac913d020a0bf48aa88d7106220ac41b80bb0eb21c4c39f86c70ade15c42ad84fd0df21c3c056851b015e471c1be8f5a815f03dc5b88256815b1be42a38549095e03dc73540ab896214dc2b280ab106238ac4af83cf130902ae2588c5d0e260aac11840a1801600cc25885370142257c0098931044a245a050c5650c6605a44068bae811f017c26d8017001600cc49b8945109e41f44a18bd9011b12c429b8e2b180618cc2db8169106220cc5408baf0fb206ac3f18c1f20d60adc1dd83c3000a156c55281dd0f3a12bc327854908923ec202fc017001600cc2588537024a023402f8661011e028449b8945109e41f44a18e2b0c662f1c2db8831106620ac7d88a9b0d7a41ac0ff84851df6122a050c4b10a6e3b54418882b106a317454d873f0f9e1bac2638f011b4e3b2c28c851b1766157443080a102ea1c4c8618257055e162a050cdf11b4e231c0a5408f92aa24fc0df839d21e1017e08f805e811b023449f800b12aa0aac00b899f006612c429b8b0b10621c4c2b689a0811b023402f8125023e15dc01984b10a6e1304756858516160da400f814f106203b43da87c918ba052a046c05f0226002c00b8033126e2514427807b12761aac00990f3128a24742e1829f0fe101ee1d387c70ef21ed202fc00b024a017c03d8937222a24fa03dc05f1db600ca02fc00b002e049401984b10982241448989030556017c48885650e2620c471586ab200d017e481890d002e244c09280330a6e15dc2c28b0b07d2050202ec56d1229005e355807b00be017400b8125001600cc25885371f8620c4415883518a2317454d873f0f9e131c262851b23de2edc43888090142118c3b488930dce240203dc5e10d56017400b8125001600cc258853700f60ebc2628a5f18ba1f2441891ef101235843b4407b8a6e451c34f85ab106a0f7c3e780ab23dd017e02e84c1002e04940058033096214dc2f7805f0aee01ec0d18439161624144868831106a0aac62e8a9b0f9e052c389407b8d560e1202fc05d002e04940058033096214dc1a0805f057a1aac0138fc31f6220c4419882b106a317454d87ef0e7e1f3c37584c7098a146c8f788711012118c1cd825b01421da444986ed0de6288c26f824d0635017e02e84c1002e04940058033096214dc8978fc3106220d462e874d0f9e131c262907f176e240c35c807a802f017400580330962130429b805f0bde005c1a089f30096023420286ab08d2023c263833315d22fb405984eb015e02c2047c53708d2131490b912e811b2c9c02f401780be17bc55e805f0bde017402586ab1d9e002c9198033098200a44f08c2f17ba005c579405f801601744f986ab199e00cc29b802700be00a480089e11066307c00b88a280bf14dc1a086c91f8611a441984b5183e458a02ec05d13e60174879812500ba17b435580130016451429b85ab005240141ef83b110622a6c6f8405d823e00cc25885370cc200a402e8125011a043c800808f10620e142d58a9b015a0f7c02f405d8cc213fc7b9805d0b5a2be410583a0821f00a4330800b006612c429b808d20020ec44188a9b194e017a046c4c10cc2009c0058033096214dc2da85e1068205f40468c5710220acc69a8bbb12fd023e2588537194e023a056c12512f624fc1b4823281572b9c3da8df0811f1304047405d8bde17840138fc3192216d42f0834122c5002e005805d1da604941978033096214dc355900105ee0bcc17888311056083462e873f098a03ec28c83af08063d4a02ec4c1001601740458c5309b60b6c019802913e606ea045c32918a62a3473c80e10159017629b81910a6e049441a87cf00ba1aac404405d8a6e20d43e7812523de1564249855d1062002c25180330962317426283af153604546f8890907be314c679400b85b600cc2588537001604940c586ab00ba022c4188833105620d462e8a9b0e7e1f3c263851b0aba47bc4048435014205cc08a8d750dc2244c488863320d5022e02e86ab0a6e41ca02ec08b0d32062c0058033098206cc02e80ab1d920d441698f9105e6407408740ab8aee022c355800b03161304284840f024a00cc2588537106220ac41a8c5d0e7e1f3c37584c7098a146428d855d23de202405580a108b20e6c08a80ed0d9e15c448941b38aee022c005818b098214242078125006614dc8028141896214dc26088311056317454d873f0dd6131c2628b3f2446146428d80a108b20e6c1e3856d029a1b3c3bd87130e1a0abc15c8903127e116c0a0418b839e002c0458507031625ec4c08113024a0b6c01984b10a6e130408f8ec917a620c4419882b18ba2a6c236873f098a35d43a48dbb0a3211641cd817501ea1b8437c877d063241ac1e3418b80160494019818b0365))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2449b8a8120c22bc4839403d807a02ac49b403d807a1a5c0a080db07fa255c4ac814f17b604444ad85ff12be0b544b181b902d1053e0a083fd12b2036c01e86970b6a14143008f1512be256c2b28c3309aa148c1d787d912c502ae01e8697028202ac2fd860100e225644af813112c502ae01e8697028214140a788690be637cc4ad895f12a2128c5cf891f10a6258c1b489570a522c2c4198837183e1b1c451829b04fa1f44055863903360c0a0a7c91f007a16d44ac896319de0f2a01ec1410a0a00f434d414192a6002c4b1403d866e247c19a893712c61aac4af923512b20a7c4ab836905f614a4351883110661cbc60f814119a600f470e821d0372256c2e1822c8283257c0138c048263254401985cd0c661984097c027102104a6482819d12ae14a4005895312b21aac4af8e2b106a1f3c09481a524121572094c95712b2002c4a986ab12be38ac415873f10661fbc60f883118a218cc207885312b6202c32b81691682045448f914f126e07240e0895d023f337c2008447025104564ab86ab12be38ac4198c1f0c66009c50b410f93a2258c244891a820b20c441587610e7e146c28c813d027e111c22287130aea1d6a076c87b12960d7c353883110561c4c3b084bd097e0d2c81a813d04aa1d6a06bc2fb1a9640ea061c1f906f60b9a056c8250d8e20644fe837d238e0e3a055c6670ed60e340bb839481430c8c6b4408f8b6a2a12046c3090556206c3a582c7104a1b1c40c89fd09ce418c665830d013e37a203ac07500f3264400589c480eb01e448989ab138a14a403a4079938226ac1fe812b128a24b414f89c5118a14a4585881d130242ac4198835040e128c60f87cf0ab2467c21a8549051a197a03ac9c5033a2704005899100ea15742b18c39024a34cc4c084f7190101d64e087c9150241da02fc0750e8d01762948bd68087035c40f403983362f4a016c36910621d346ab831318a22efc2b288370d8e16ec2c08681147e0ed40e481c109be1d0401c8300804b027c174401f8baa335a00bc93f133a48d4493400f9fde24048f4891080171aac0058b89001e010c355802d002e002c01984b10a6e009c00f89831a6a26fc4ae8c03136e4184026892f03e6467c1d683051002245462e84ff02cd007e3558027001e010c0168017001600cc29b86231ac220cc60f8f8b003e26046018811136a4184855401f8a6e00cc2588d611062317400f87e3001e010c26d802d002e002c6ae8ec700ba25fc8308922801f00b402184fb004a2a6401985490a8e1aac00b800b096214dc0e786a3106220cc41b8c5d0fc6307c363801f00be426466784ed07be009c88d800f122606747f4400f8c4612c429b8bb5088e15b4007891f175e169c15b815480bf14dc01984b1039e1a8c4188c5d106e1b1c397802d008613ec0128a9909b61aac00b800b098e02cc02f9161136a25647ec892b066a170c18281f323520b5202fc53709621a8c4188c5d003e20cc60f8c510c6616f402f855500f20bec16a81b91456256c182892c80f314dc3518833183e12c44188c5d003e017c31988370d8e13041ca8fe90cd60174647401f8046007c265405f8c6616f44f5891f125a01762b2808c80b72b8442d40258052010c355802d057a00cc258853700b62ecc2ac8435094201744188833105631743f7873f0dd6131428c851b1bc204fc09e805f0c660094258853710561cfc28d813f0a3220c462e84c50736378437580790e5a0c042b587970d66112203cc4b10a6e20ac39f851910623174262839b0dd60d8403c879d0892074c70940798a6e1bd412d405f87360f1c367877b0f021e5c21280570892194c125863b1ef101760148c1b0065016e3e48a812001010e0198125005214dc02e804323de2f4460d404380ba00cc00580170d56049402f80290962010c03c87bf011e016c1598bc7122501e6016833300ba002c00b81df1699010e02e800b002e00b40928029057a010a02ec0790066002c00b802d0d56049402f84b10a6e0cd42838e090c9a41cc4ef8831106a317454d87cf00b901e6019800b002e00b4355812500be00a415e84c1014201e44ef919913020d6412840a1896214dc260846b233205f2047c95900b6241202fc0132299017676584c70aba0394059818d0261010e29b9069199e1d648438711232e1e0a016c6ab005a25240058937002e2514427808f0aee00cc25885370086103c4a38fc70ada2ed462c882b0dd2110c22382b5056e1b3a021c02d002e13047d9402d8d5602ac047805f002e002c01984b10a6e030c02e811309fe004c80890ab0086214c050846f123e254415882af055a20c4419882b18ba307c39f8f5502be131478e829b0059010e17e84db0a6e2c2c15584b110621cbc3a687590e263f8c2b78571055614dc1b491550176156c36680ad04a2248c0218b9880bb02ac0058033096214dc260805c818702ac047805f001600cc258853709822f3c17d80af00bb030c78482ab006612c462e871316b20172061c46f158e41fa057c5f90026425401380af1f9e3d9a057c2ab16160da44188833159a1c4c60f81b90ada163c497861f227102ae047805f002e002c019853712b621bc1558b0b06d20bf48aa88d7106620d441b8acd0186244c60f87cf0d8e06e427f86ab2022004c4968fe9103a0a7c0e1819506f6179c05585f90b1e) (ReplayFast.packedGroup 6 0x2a6c25b8dd30e26159c48a40c7804e24447f789151212159c31085cd1c7e1b7a012c93d05fa44a43c580251996031c65c80f682cf471c1be8c40828b2674772897e821b13dc89f40ef924a26544bc83ad1215029e1ef8f8d1cee268a04cc02912e9023e223844302fd02262b388230f9e206c3f687f7061a125431584430cba185a02bc3031b0900960518024806700cc4d8886701de25040b989a91366015c04c80891356051440d88211046209454087e515461b1c4b58a8b06c63b9c8f2853b0c3e023c06d80dd02ce243c79780e5033a37442da810d06ee0de44d6830105f210942b681e90cb21682047c9b3006626c4077894102e626a404c80891356051440d8a8112d62a2c8f285230a760d8c41286c710421e4402b88672106135c49483d507a2023c4be80a7121e0c9c1428804814f06746e891d1007e04341bc8cc500c102664b5817512ae26cc02b8173135203bc4a080331362219c1ac8177121e11e4494868f105a023c0538467013105de33e8b6482eb26cc02b803313624794347881b15022a2c4b54143833a10542b140a785660dd440d8819104a1d8c4fe86c701ce0d241a5838f071a0974053814282e700cc4d889b300ae15dc0b991f5105905ce4d9835912d505be06d8faa82cf02cc06d8b75121d03be077896a82a30544163415f8a7618bc5eb4159a19216e417d87a91f35022601989b101120824494831f006626c453889b30112083c104896b150200044a089b315163b9c8f2861f135a47d4311801d135e234c6b285df236a078468f82a6811325ac0ac89af187626cc4d4805706b2022440d8a8116d626b20acc0330cc21ab20aac4990caa19ba00dc593075e006a02ac36900aa065c1b88cbd028e0abc3a1871d0399051602b8088811f00cc4d885dd0b8e174c4be89ab003a26a202bc0331362015c18f892880af00cc4d88159028a015c4d481df006626c40aa91e51fe60d44190890f011e45ea02bc145006626c402b85b91356057c7a5895682bf00cc18489b080af00cc4d88155131a47940a288670d16206c4118aa914be2a043e78ea5181e18cc31e86a305f60d441b6838b02be015c1e087a50cd1057e26284cd0166427c2614155806626c40aa81598612255a0aac15912fa00cc4d8815f135e394440d8a8102aa051417d84791d46326c4d4415f828a00cc4d8815912fa0bec44289a9102a174440d903f135905660a280331362053c0aac321121d053e281823b1ef5051601989b1062a2502087c729056a0b9a077c0ef103600044d940ab9c1e02aa077c03315da26c204ac74105410226019868f136100be2ba855a803b178c5658095222e178c640850307aa01645308acb230e025486380890166085c280904b0b2206e430f840f00d6395422a8b3317ba00bc08789d1129a269c48d89771366477c6128775096e03bc6d888cd06b60072087c10f1062222a087ca9b1542043c61289a51362374c48c410f8d1e472204ac5e3159601644218c810a020f545308e8f0a06187c5348e5d236a0fe406981451d9a02240588bdd0a46039461d802f03d2308417587570ebe2a04412900b021d01662f183d50b22025402c81b715dd01660a785e3159602544218c810a0614041ea8d4501ba135c02c906e829f178c565809510860f540a7918f1a8a46d46a0800d01ba0fe4766414f812a083461d4095812a178c1ea859103b2461c56590c7222e135c89a917f00f902562f18c810a060f548c38acb1a8a431c88b8094805f00bc28184f512c600f44b0895724122e84482409d8ca612ba017c02f013a258a0a0cf83055102764ab8529007a25848bb881b15022a2c4a7402f92ba13e40899209241e25544a88957005e206c410881910462a043b28c1f0f661f3c76581ed202a0f7c1f28141123e02744af91b5029d02766a4803d12c2214c2eb84a31bc62b6c0ba81550152029c2e5852112b210fc7ac8d210139055607a86e10df2194c1328302828325444ab88230f9e352440c87b31d96206c5408141029f25647988962828325444ab88190f6607b41f283df10461f3c4108c1f028246d44af4141807a25844a885dd042e214c60284a31bc62b6c3298e2f02ea0182017c951007a25840a0802f123d050601e896112a22054576895908f224da098c529177904a62b28ac3051607ea08acf19103502ae2f38560807b258c01e80ab123e04544ac403d828200f44628950807b1aac055891f0252256c4b189570a5200f448283ad12bd04a63558963015600f4667895f0092247c482800b12a604a42f081cb12a200fc2518158825304a44af40ab81561aac4af40ab92c602ac094c959026200f409440ab8016254c05585ef029e0f8c4a8414f8016254c05584cf126e1984251803d120a255c7e785291d7504461da8580815702ac4b18529006502ae055811112a2053c055811112c605048308af112b204c44af4111828213dc4b1803d00e218140948daf07aa08dc0b740ab807a24140ce80ab12c6050490489550aba1f2c3e48a9b15022adc8a7846e8157258c0a080ab024a13dc08889511cee0f7c4ad814f20c22bc44ac880b12be009c625414f92c600f4482846f106a1aac3e78c3912bd04463428141007a0442055cf9701562552088c071229e0bec49b836902523c2c0598a928157050401e8905033a258c5e9855d06d2)) (q (ReplayFast.packedGroup 6 0x30dc2dd86211149056e00286ab023200cc001813523ca002c78c87c91f91046603b8333000a012c2fd90a50485029e03b8333000a018c01986ab000604942948665026a3c643e487ff176e3e3a03bc6ab000a018c03b815b051e072a03bc003006614a4031800b000a42ac1098077065204647f789851262068c0ce803f0c22268c05384f714fa1dbc304870519ce217208cc0030a52001403190ab004e05cc0e780a70ee21dcc60f87cf22c6188c08c41cf92f6249c1d6890c82e7000c00284db03f101de00180330a5200a401e80a509b6091c45e8d2d22990016002807702e60ca4434820680ef0ccc0ea400580c600a4002891300ee00f41838003161e26aa03bc063000a244c19481d500c600a4496800306820d6403b829f10810016019819100c62ea400281dd03ee140456b85b50bfe000c09a8529039e1a94418883718a21b1c8b085830b0206e41d78b871f3e2c920fbc329040d0776002832903ab453c103400580c60014199914f048a242c64c8cff16b90016014803d0566018c5d4840f199e082c425892b120224bc1ba86ab004e24c42de8621142a07dc53381d5097a12fc00281dd0f022aa43f685811092236a105c03d00520dd46678029007a0acc505875715021b5400142078052000c8f2800b06b22a2c41b86c703fe09145dc85ff228507fe0058029151620d43e7890b033a04942ae41cb925a26044e081cb122507e6294812503ce2614484892302ea385c0d941e78a5234b45a9819d1fdd079606d8505066a461409b84311d460b5468584d883a7264467f90508387066c413410589de149c28e40c7818e200c0ba40c78d92458c1ee84a30cee3f64310912481171864464861680c7018c014800300160414045898b024a031c3558359121a268c44a87c90fa62a0436390751a72267426789268117070c0e98d7b011613dc58284ec83a704140e185ef009a17843558003001600cc29481d3026e004c4c786332371074e0e185ef02e5070e001800b0052107c0e981c3066629f44858fdb225a3cfc01941d3883e0ca453e808a8387107c0b9c6ab006604ce0018529199e00f401489e11442181c545410593e64514001800b00c600a44c5890d110e0bec194803d01932c3c01940638052136c03180330006479400586ab132a0d645458831106a20dc3ac87cf0d8e3b944bc91452286314c856406380c6031e0998bf280c700cc08280c718a60ca435588bf110e223c01380b300fa0e5c73c81e900c63fbc4808909209a14a40014063804e032449589b900c625fa064c6c9004e091c0149125033a05cc0d1893110ee261401f81230e0e1c0439887910f6608a41158dd51d9606f414a80c882e7067425b862122c620043ff880718a22a6c3f687cf144e3b2c64488171445031e0828033096e091c014803d02e6070c0634173820a091c26d8da1007a00cc01486ab038624540b98fee838712dc86f4105806612dc12384db00521a2426786ab00b2070c01e81d31d961f6c7f682df1fde041400141d38066091c26d80290f7a2a6c3af87cb095a000c294817483871aac2bb8247151a039476587b515361f2c0018529176e062a0b9c1731201041615983590c4614a408286a482e700a415986610c42009c50b81731001031e014803d05661aac8a780c6837f00cc01481c3051e25140df89128397198479e80751369070e0e186ab17aa268a0e1c0330a8a070c1f481cb1206161400141cb806606745a9800283871514014893b121206fe1a9819d0922000a0ddd15d1452039426d815b014a00f435580ef005224c47f789851292019c38181a58002000a071c6ab05f6457420580e30c124612077c03302b603bc6a78003034a247449d89030a520eb2077c6ab01c603ba0d2c02900060d6435590ab0c7e1db40148027030a188c88d40a78d5606947f78985126235ec0ad90ab01de39e454681e901ca019c3838027138e029c3f2856d0b4506960d28d7b1202248c0ad8033000614a461c88b50f9906966bd815b0d5606cc48481a50006009c019829f169e29fc3ff41a5834a00a20d9c29f005220fc0d2c3590005056e355804d005224b44e0898109460a7c0d281bb037e25146bd81b312261f2c400831d1d02067461b883f23a2079c1bc8f3b1e7214340ad89ab0a8e238a0dfc92d00520d4c1888d391fd22f3448941bb8d5627048558771183e009c8d941b38e5e1c140d28981125a1aac6bd8329122608fc18e819d007e42320d2c6ab138224b4014900900ea18244da81a50eda2a0483a8002834b0a7c0148d291c46251420f891283473fbc18e8930814b029401480330566069435580270346260c42d8985000614a4311837506b24544419882b0fde1d8466f913b11960d2a0d1c6ab0066000c2948003004e00a40d181bf22a206ec41b85c10d8e06ca0dfc02906ea000c16d813520c2310c7948a28837700a48a88833106e307c3638b8503672d947f741a3925e42ac49884a3034506964bd86ab134200a401389a30b82128c00181e50347188c12040a5800600a405281a283173fbc01480011e32310c311818a834700a41ac883b0d563fba0d0c3411e3106460058002831726dc1fe891481df000c8f2800b01de26420bfc8d50b5a225c108417d8f9205d2083c0d3020d043627b810d09aa0f6c1d48e7682eb1564729855c82e7) (q (ReplayFast.packedGroup 6 0x2f743558689200614a45298865188a310441d915510620b7c04f819b12561d343e184bd0db1003e002800f000e00f400c89f3224600a41ba803309f62f74355800302663f2c80185291e16004c06f881d016624b449584d50b7a15945fb4019801e005e0198003000e00f401483750d5600140058529132a24f440e8924801f00a401984db000a001c5ee803d0006002c801852914a620c441b874d0eb21b1c0078fdb127a0bf416381670049003e0028003200600cc52988370d8e20c43ac874d0c0a13ec0038bdd007a00a403886bf05f62dec51882c703720dd443e8b7119ea02cc0f480e5052613542168a36800f064400786ab000a00a400b8007003224f44c882ad06a63b4c62989f3121645747f5892512f2464c3b787710e5e1d346248c1f219a1f1200cc00f003239dc514840502160424664885905e21a5c5ef4019800e005c00786ab000a00a44a2807506a60064489819d062600b41968ec314fa26042da8062805b3fa45568cd480333b4c0074007802e1aac4e08995001e1aac73b8a29080e042c001800704423a7a00bc00f0d5600140148017003200cc0248fef129241ec43b899509ee1fcc0018135137200b452940498032005c00285c100c6012449e4063801e00cc35584f70fe6000c09a812e8093005c251800f1da600a4485800323ca00043e48c368033005c2078597001e001407186ab01de004c0dd8994802f165c00786ab000a00a400b800320060064024832d1d8629f449d898510b625fc01985b5055a00044fb85650c1605a43198529215e1f843ff883310561f640e081c9154a1abc3f787610e7e14fc08f8614809300142cb80190006400c355800f09ee00cc2948a53106220dc3f186c70092458481485650b6e1f641d788c309aa13c472a83df1cd101266a7800e80331aac00784f7000a1fcc205804919a606ea00bc597001e1aac4ca897909f6449c49285c30d56084a007c6ab000a003c00b8c990032004c0c8898b19fe018c4bc809b21e63a12031c991006647946964019801e005c03180c7065a00643f982070a1100660078c990066018c0148019121a262c1138313014d0066014806306a6003c00b803319320ab435582470322265442f899112161dfc4c7819d0626006434386df0e2616dc3a986c714221f943e582c721720bb405540c78322001401986ab0f5e326401482ad1322242c49283531a721dbc3b68c5d1c6e488a00bc00f0322262c12380c70d56464c00b8062818f003c8f2848d001e07fc00140a7855a243406083531ce1018e0078005004f064449e400f800a003c761802700c624ec03bc0050d5624fc680803303ce000a031c6ab000a454c00780630d7e16d409580271d860cb416d8005005200cc00181250a5200045f887c90ffe20c40a28c510aca096452786330fb225ec5c18155077e128c0e1855e80c7003c76180290066000c0928529000205f2013c00f18a61aac00289c1128a003c7618c53004d016e8688027851e26042518017805200cc6fd8002801f1aac0028029001e009c2828101002600cc0018017128a24b403a8311115e26d200bc0030a520494002900300521aac009832f151620dc363805b20b224fc4938017053e0c441ca8f0b031a02cc7c3405b8a5200a4545882b0e7e20cc60f883118a216d425b8d2d1bc2146c28c805b027a04fc03182ad0e2615bc2b884fd0ab61dac87b8f0f0619018e2948005123a24ec2fc894322be05a422c839b0041009e013800500c6240c0ce86ab1292247400789450b86213c123915d005200cc0df8787119a23144a1907d03661dbc3b9872f15361f8c3e78a3b087607b42718ddd07d603a436b82e50895018e0138247000a457400786ab00520ab41a98033037e018c25b88c5109624b448089311256067400c856524361c4c63588cd0f9e1dbc1f68ddd06c9018e0138005001e1aac0148033037e12dc462807700c6270454489b880ef244c544891080c700a41a98d3900b306943b64027801e1aac0028029127e243449389a306a634e40df876f118a1d34440899c801f1aac00280290066009c24680590006454c09285291166005c41584b70e7e378401486ab000a22cc41b86c72006003c48e8d391205003e00290030d5600a445988370d8e458441a87cf10621d348ae82ad159a003c5248de503920ddc0c9402780c617842da86ab004e00a4002800322a604d40c2406382021aac0138033000a00a400191532006049429480c702ea15dc3e487d3031600043638d3912390016355800500ee07940c88063000a0cd403b85070d3616d4879821280ef01dc8f2806300ee001400980a7083e06440e940a780ee018c2da80a70006002c10940a78b6a17ec002801300ee00cc0138003026a002c408897880ef001409b850501b20132002c0630052001403b82170666029c355802702322ea4019815b098229f400181350b6a14a41ac9151106220cc4158835106e31443f18c1f0fde1cfc3e786c717223e3c81c86170c322d94222824f04aa094c0b08981130a25fc08f8b4082c306742948811186e27044dc855d02c2152420881fb0b45056e35581190066018c5d48027000a00a40ad85470a9205cc29291e70a5626444bc899310be26542dd8621093e1ff4045417380c600143558119004e06444c889792326264c485898f132a) (ReplayFast.packedGroup 6 0x14c08f4045808a047a0f2c4050f8107761838b0e83b720f408f41d59c42047a0e9c45d195102862ee80a0839f0c8c3f541cd8b72419a0e5c5dd08bd070e19291d2837f180c1024189831204920ddc25f10d906d62078ba682a7054c09941b3a0ca03c20d4cea7025d069e564811e81c70c5467d81a305f6038c645894481c7165c07141a59dbe3b2a071c03301da0c8448190650346038c03b881b0d8a24ec64381a5127d038e0768321120641940d1803301c6251c03b87b51036069c64386c51275069e802882b0e7e24e4019856d109e24fc3c38d0103da42bc359851b07d60ae431786310d690696071807720061ed4542859903d903b64a68315023d006683680188007000c07641a3800630820c9c00319a106460018794831b000c3ea405180060142027c003009d062e0018de6830b000c8d2417f8006468a0bec003198d05d6001901282e7000c6b8416f80060cea0b4c003205d059e00184d082c3000c7d3415b800637620aac00306790516001833e826f000c4994133800621ea097c003139104ae0018960824b000c4e6411f8006274208cc003130d045600189a4821b000c4cb41098006252a080c003123103c600189c2819b000c4dd40238006274a007cc9923ca00cc3308023019a26f44d389c51332037c0078b810c06011c1db4023804621ac437885f10c616e479040cd81e2264467f898b0efe03344c740f181e234442a285470092267c2dc8b81150a306440d882306da0dac1e187370f9e015c61b40f1965e2e8c3bc87c9103615742ac868f07161a8c418882b04b6317439f86ed1efe14643cb84630736356a077c00f134d038e294894c81bf40c4029400f806612dc4de91df001e246c5c08ef712c503365c080cd1036005478c40d986da00e2066c63d1e323ec43e484570ab1032e67e84b7015236ac38a87190a35032603e8899059a1352063c4bf09620aac11c81c10d5e1d140a3819b033a1b62057c07714e102ae4e2852920a5029e40a8950814b000c4ba89331c0e404a02dc0031266246418e805a81371d2c7d08077950201dc0194079800627444ba8cf7005222dc5454077a006294a03ac861004101c625b8bae80c7000c827405b800627444ba8f3f1231016608a89db12b22e044ad4053934e26240f68717104620544de40498ba20f0460c4007800e3dd2022c9c512c642d44de403d80063af48e18960805b1b544834029800600cc4d284b70f2a274467b8518804f3264013868f10362a047de4027800627244e68dcf18b2265a012c00323b9006606580b0802f000c356401397ce0332007c00313a2085c330891b0642269c43f8033096e2f9c8ef868f1746206441188250a56149c29287b315461f3c363843b09c632240f6856101d20f7c4f289c516220fac02b84a5168e1e843d187a5084a137c37786d30ae207d412481b5008a0abc164400b898a131c05f872c8013000c43d8975139204fc09d808e800f05bc6858556800b000c48c894b13a20c4c79f40038026003c003803d000a002419b80030016262c8688071014a267a004c005001e00a4003801706a600f41ba890d00b2332a002c007007a005c17e802900321d643558005001e09ac01983750026085c5ee8a47096e0ba40788025004e244c00185291c5a00241118712804f00940148007007a0dd400b82fd00321d6467c8033096e1aac002800f04d6004c5ee8337004e1c4c2cd807900e2016a013c2470f6d00960148007007a0dd400b82fd00321d6467c81e9006612dc1238a9b002617bc4fd4019805200cc00b83531062294c00140178026001c01e80050032428400b802512850066003803d000a00a41ba801912860014007893f0026001c5ee81db004b04ac0134017800e00f400290a1000a1aac4a4801321e624ec251800f127e005c0194019800a1aac4a4800f127e001c01e802906ea004c5ee803303b643cc49d84a3002f34c449e90d100ee2512009c017001e001c3558005005200cc1358013003200942bb801d0bc216b46a1800307a2400c294817f0c3e3c643b687c908563b94029893e804b1aac002800f0052001c135803d224600940168942804b1aac002800f0052001c135803d22460dd40198bdd06a600946b98875071a249c144892b10960a7414b84b70006462c29490af1ec639242b58440804b0164014401980261aac002800f0052001c1358945201224b469480751e91004e3558005001e00a4003826b0066005c260803d0b2e000c7e589df200604942948001096e452c696876d224604cc00980af22e1003e014800f000e00f426d800500064794005900323ae3f6c49e8831106e0bf48aa87590d8e35cc012400f801e136c003803d0032165c0524019809200642bb84db0066000c029c029000e00f417e835306ea00145ee86ab000214a45878c410eae1db48aa8acd0e7a3fbc0ca8875182606a40d381cd079a1c6c37b8e0a809300144a28033000a012448e80070d56252401e8029000614a462191b68093003c002893b0d562524003803d00520dd488f8003120600cc80185291d510066003803d000a00a400c89450092447c00192330192240a024c00512861aac4a48007007a448c016c91d0006001c01e802906ea001480180528033001c01e800f000600cc294915501660432009c007007a0014891802906ea)))) (q (q (ReplayFast.packedGroup 6 0x3043e487d302121d9436390831cae146409b831d1e76002205fc0390202064403cc033033a047c2948bd306b2026201cc0a1019a04bc09980bf021a0144019811d0322047c3188529013201e415d82b906b200e4047411d911a03a608480d7855a026205fc0bf023e03a406b810881d31a1434190c30131035e51a8050817f047c0c8811501321a0c15690dc816331cc03e40a18aee203a04ec255009d024e25885250f3e2eda043c5391cf50216323834880c3066c0ca806080db04240b08311005604da004c09905720022029c341134e0d044de8341175200cc029806d138a272c04389990a4a00cc1a0854512ee272c316862b10fe12dc3458f2110360eec04240878066318c81080db04ea06e468480df1bbe140c71440858eca1ddc72b82b90d69014e1a0805300db16e44e2405386821a2c40d8aa91566246c34588230f9e20643d988210fca206c33080331d9607b407489cb0c5618b44e2854503320c0425b83a707da0fac71b86b70cb6137c0d78f36806f00dc09a403b817e015a01bc0af004e0d044078037012e246c1908879139626f4315862d10fe19840198be7172a208c4128aa30f9e1b1c01d800d00a61494295899906360c3c61386f30e8e2624164803f126a051c537835101ca3fec80f4053806e21e43308341101e26f44e5862b012e2f9c48d8b9510462a8c3e7803b001a209436388210fca206c3b18819064227142dc8977175200cc46f856300a63d3408e40538a9211ec315862d09b60b6c0598053131206c420a89351586167c094901f0c1e13240d783510a260d3a029c47b10fe103c6138057017e266201dc09712360c84019827b16520be449a80e500ce04744c480b30076295c2b186690902152408b403b8a4614944cc84f509a500de1a089cb137a18ac316880f03d227144e589bd006600dc51a891b17ce2e5419088231f0a320c55187cf0cb2196c1ef84ed09e613d40728999024204742a880bf00d900de0f489c5137a26244e58033146a246c5f38b950642320c4118f8507be0f9c55187cf0cb613cc20a814301ca158429581210a9201b2013c0af004e3d2c51a8037101e04d41a089bd034e19ec3468d9b126a262448d8be71042208c01f87911546048407282f909e607a41ef81db0afe108a01bcf4b0c3e375c00b8c3b0bbe0344107911309560a9a013c61f015e00cc7a581fd004e0214043847b00a63974068803701622e742d9809d096e024c4e5887f12ee273c313862501420c9c17980fb01ae0784226806b029200ec181837706f212ba06bcfc50b26408405983af201d02864c4893503d2246c34588210e6204e2049c09d03d200dc019868b1036208440c8a810e621ecc09889c710ee24c44c286310c5e035c48b843b014240042998092826300dc34588190f6620843988623125e260c09c8131122904e630f8efd014206e43368593075e072a098c03301af0c9c0d2409d813a268a058c085010e397430f80d101ae198c01984b707be3d2c01b861f0d1620643d984e501ca0be417981e90b520c9c6a380b081af3d2c01b89a7139e26243458033096e3d2c49a83df104220643d984e501ca0be417985a9064e061c48d40d1826246d2029c033026a0d0402989bc804f02bc0fe8f4b0066009c09a8341137a46040d3867b139625dc4d389350c5a18ac0688989182a1a4415d82b9103620843b2879101ae00341078e9f1bb60be41938c4c81af00cc25b887f192e246c01f8b7909be0c042a28de081a3269c0198ced07be308a058c03701ae1a4c0ed88210e62082a01bd18d126217744c24027815e187c7a5820703fa03445ce8ddb0b6616ac00681e90b6a178c64b868b103620844118731154600dc17982fb150e009c4e789351312246c14f80a0804f1d8c54085770c3e02bc01990010a6214cc34e820b037209a42c9830f075e113c390802703a206ec690807d035a06ac0588777027212dc1a78968806f003464b85b503d2187c17780370756164c0dc81db0417082c49889851dfa245a105c623125e0fec48a40d181a200345ef820f1d3e178c17c832718a9034630f8f4b040e07f40198c9701a23eb48a385930b6a16a40dc868b05e2206c41082cf15021cc445890010a4614bc34e84d71f7503462f191cf185a0fe41e9858f041a07840684207a36a177c5ef858d22263eb421482a683fb187c08f880f024a30ec8da85df17be08342c69113075204c4204800d0c8a034603580d11d9904c62478206813b268431189a68077463402685450262272c43f893513120c7c0fe809d156a246c0728525064e00ec4cc4131826209ca04ec4a30a8a3b2c3dc8a9b183e1f2c2b081950139014e6a089cb12ee21fc8c089a7131218b431581a70cf6014c60a868b096e15141f082bb0572206c26f87651bc20c02103d1c10bbe444c44d41db83b6246a092c12f0c460492102c3411dcd03d623f84b707e21e2437f80f51b56146a04ec6270c4a066c45083030139063e1f787850f12156c85d83f282f30de409e834d06960e341c7825d04aa1a1415d818f02f2023c29041ff8ada086c7c041fb8ada196452840af8212038c057894c83f32fec345410b82163eba0fbc4b11d563b220fac9d702560c1409b414b8a8a052a0f3c5450b09036629e80d883cb08340f2419f864e067a0a5c5250295037e06f811e80a7) (ReplayFast.packedGroup 6 0x1d143768131028d026e056809b0066063c4e285291025063e00b86610aca16e4057803301361a3440d8821104a2aa43a587e50d8e2acc0d089cb018e291434281af06ce066c0ff82c5072a071c0e0818f054106be01985b90d1a1594063881b1552272c52288250d8e20843f287ed0eca1d2c4bb85b906a62cd40ff81c1011e1abc200862b0619050e10c8142831f1abc3a2409b813602b60578a711502063a04dc09b0cc2005a04dc09b165a2f04019409b815e00cc0be9181013602b42e88989188e269c25b81ad8d1e031e40c905d12ed02b606389cb0d1a206c40c882515521d2c36385810b0629140e08977042e21fc019905d096e1abc4d38745188e26241df8353061a02b40a340c7818e15f47398976818f25dc34688250d8e206c3a58819139e272c3168eaf042e21fc01982ad20ba0d4c6a684b7018e269c4b1820918c1026e49a8e610136206a0d5cb2d194905f60be811f02120434002818b0066035c038417d81c606ac0be893c835702bc347881b150200cc2588bc123021ddc1568977161a0d04160882c832b1a2c3bc881a82fb26641b4817c831f26f41a089f4820b37045d48ef4811f12f425f855b0a7e023c0498104830f25b44b38b1d12c9058e2ec8920829712c466141398a92471c2ae40f7855615442928a5f16b228e42588d4d06561ddc2ad84fd02961be438780f716e239ac04981628023149421a84c50a8a07b477288610022126a049c5470125038619281df01c2025c7db40f58a4a1314263854503da3b2c5e58c0d10c2328407a4135864a3bca024c4b1099210d452f84c50776131c51c81350f661d940248551030e159435d87770576156c257876b051604e4092818e830f267c2a281ed1d962f2c60680f482e7066c1ab838e802314d400841638962297c0b141578336055c3348395071e1e84140842482db2094363881b155218b45a38a2a82c3159c316816082c71d9426382571cad05860e2858282ab18b45a8858282a32a3c431414d805633ea0a2c9930ace263a0a1c39304c60e3a09cc3c50c6a19c209ac4b11abd04a61848c7b05660a7c748887503de0e4c24c8735238e12ba056c2ad06ba0542046c37506a61a3c094881b104602b404684bf097a1d8c3e7849523761d6a098c19b05c504a61a9868f1036206441180ad011a1d2c3b1832b1a9a27f43e78495058e2d1404f875a80c301842b185610a560c0c0494125833614ac572412390461f3c0ce81210332015c2b041218a4e4122088c1b50221047620e841b19ad008e0c98f4b0045043e24b85470ac103a61f2854f197503664838dd312d1030e2a485470361030613f881913fa206c55480890d5e043c0f5862b04320a8205fc3211221029e0c883092411029618480a712b1028623080938a9212ba046c315104a1b1c3c5808c80fb17dc8d7407b81ba47042f28a6107ae0f44035807d040609ba038c52f11cd01a60388114807717f479240098bbe2152002c0c1025e02fc078856d0066002408f8529000a045425b86e910562a2c04c4005814200ec08f812f0c5e18c400480bf0c3e001200ccf7107a213e47b88c3308ea150c0b6816303b20062002c033019a047c294800500d213e405285f7012631dc1d04069823e016e09580330202077404c405585a60b5c0ef8154800b00cc066811f0a5219840998099151620c441a88370e9a1f3c363805b042e22140848d4f020200140ce831300aa0ddc70f82910ac5016e08f852901322a2c418870506b203c409b805b02120c4456681b9105204646a78101028a3b7c033405b826e047c2948099151620dc363883118921c1416d84db111a01a4080805b023200fc1bc85c9198a06c201dc03b023d01e60868525096203c408a819102e63b5c25c87cb18d62f2c1f483ed03a500ee019810d0a4a12c409780bf01e215b400480a1026618bc01d811503223b5c25c807901b201ec30987088077028400480bf01d2042433080cd02420424097862f0c6200cc0868525096202fc00480a1019a04cc0618099151620c441a8c5d0f9e048c08e8a35020206745db84c70ac6151c01d4123821221cc06640c38c62043429284b101e215b4099861f0e2a1ddc0fb87190eae0db43cc80c303be16541d78ed6818704ac0868525096204cc09b81f503e6416c061837d084a1d5491041218066043429285f70bea0464052811d821a04dc26d80330a4a0b6c04c8a8b106220d441b87050f9e1b1c2a88a35020206c461b8481176d03a6019810d025e03c42b6836903ed02fe05080cd0c3e03a406085df1aca30ec2c691b5023a123c05f411d80ca19fc11781e281d30284066861f057a009c06080d1a382177c6b28c3b0b1a076410891b501a23db433f80bf885212aa049c3d10b1900e6089803d063a221409b400980a200cc01c80090a92151c049811f00661a14097852900b6026415d82b915160ddc1a2804f1056111c39f851e812702840668099055a047c08488850249002607480bf001200e405080cd025e0af401380f101262214060c125023d024e30f8137012601a627a83d51c1a3e8c46183f700d2150a049c03302021a140998119012614a408f40938b9200fc18e819d0aba1f2c3e487d30e0a1f8c3b286c70246019c0f8851b0a323cec0a688d0801300cc01c8101033a1a1405080cd021a024c2928bb70166)) (q (ReplayFast.packedGroup 6 0x77c2fb80351312012c2e28693103220944fe86c701423f443718a2c806b17dc48d89cb12ee00cc0468963056600d482589a7096e45ca01ac999172a12c401a405d805e0004001804317ce246c10b89cb12ee27143308033137a03bc34785b910362084412812102da2aa43f687e50d8e017401b8325145610040dc82d106a201c40ff805f028d01764bb887f12c63f4485981730285010e000805d03be17dc021850a80bb000400189c512ee00cc4de85b90d1a206c52f802d1312037c0038126805b0004301814f008e266425891d9008a321c4d340158a5e36cc5ca4003800600cc00a81390a523e2200ac083013601f400185b500ba00cc825802d002a01e203ec0330d1e206c40c8a810f6614a45458094805b00cc825868f1036297c540802d15a6187c03e409b800616d402e808d006601e434785c71036248454086d4811b21cc000408380060174019868f10362a0405580830a52329430f808d151604e2046c001109a0e0400a4083800216d4057917b00c901e60198b2d015500562e38921125e247c1ac82b30359000e001808300661a3440d882315022a8c0558a8700f21a3440d8a8112e225a4652815f0ada0052041c00300ba00cc346881b10462a0455180ab01062a1c04d80a100f21a344118aa3150e1f3c41087e510362a044b8890712ca2484529836d011902864428000813700cc346881b150202ac03c868d10461f3c41087e510362a044a7897112ca3294859815f0c6214a452981fb01aa0282041c68d10462a8c40d8a8114be198401985f520962b4c543861f013601f436a868d10362a0456988210fca25c44908ff712ce15045d1815f0c6207c4181809280fb000401980e100fa0ebc0418e6702ee254a041cff71c22259a001c001015a044c02e80330d1a206c40c8a8113fa1ecc05580830006006423c8783074e4092041c1130cc200cc04180bb80020c9c8108c6301b6076468582f309ae0f4407d40b79efa0002056c00100ba213433080330d1a206c410881915021d943f289fd0f6602ac05680af0f0614a45298ca5096e15147658b7d18fe38dc28c82e10c1a3e6a057c0010bea0c9c322911300620d4452940ad800200cc346881b1502044c00c80838a522a2c041409b832a242a04ac0d9129d02360fd81f10211000e330803301061a4441187cf103227f441087e510362a0452f800314720652001c85f1326254c4bc82b306c6000a041c857032a259a02ec3410066017404185b9119e25ba041c8cf12d901761a0805c80f314a46154077800216d42e385bf10e624c2038c3791b8901b60a8885e80cb04c44c085dd125900ee51a8000805f0af4000c001002d000e85981fb01590006001800100da000c0d1814d0003000c0d180af0066198401780e301da06cc188816901ae04bc04c8137062615b400081010f6a00ec08c83a7022a353c0fb810c807715dc643803b00f100be05780330006068c0be8ba901c603b45e080d7062620c40808d4f1d360452004c2010479000e05780330136002400191b507be00bc08a81e7023d00be04d80030012001409780af01ae00cc6cd802f0202046408f8169026601944fa88ab0a5206742ba8573106e02f405b8acd1d72137c363849d168e0c02017c1130136000c6cd84db187607a48da85df0012047c0b48005025e02bc06b8133006627d4455852910622b343ac81b900ee04ac041887d05d604340c0809f1c1601c46bc802f0df101de6a780908007002408f8169000a04bc05780d7006603c42b68003022a12dc8754003801204bc078856d000a02bc06b80330136000c032c101023e05a40998ca503ee22ac294819d106a20dc08680b3017a2b3462087cf0d8e16741ca8b4702320a0461b855d093a0a42001c009025e03c42b6811f02d2001405780d7006607dc294810d1a9e000a004c0af0066026c04691b507be002434788190f66066c0f689a68013026c0468c3b03d2177c05780331b362bec57c80950d1e206c40c8a5f13fa01dc48d8b591332234c2558065145a01ac004820d01a5025604d808d1b3646d42ef80af006615dc0d089cb0d1e206c40c88230e9627f43d987cf012a258c0418999161a02ec07b409592ee353c59a81b90121020e04d91b50bbe03f457c8d9b09f23dcc041916715fa0594067816e811b02bc019808d0d1e13a401989a71396271425b856d018d02360578033013619840c781a110fe272c5f389c5123615b434780c70d0a12c404a808d12c50256019868f139615b406384b1133220943638823154620843f2881b0e961a1426d82db12ee45e41a98d73166a0ddc1638395168e02cc2ce89890b8a07ec21281b1012906b62b681f7124a14a42e3878e831f063c05780330342258c4e589c50ada06bc4cc84b1035906be15589cb10fe00cc260808d811a25da0d0c0af033713a4019418f815e00cc643868f10362a0403b80ab139625dc4c4856d055a17145488d4f1331000e08f86a710561d8441987ef013204ac09980f10ada10040c68003097e12f41bf855b028309541a785170c39042601f8108827325bc2e289648263171c2e28922821314a40a08ca481a7034c76640ad994a14a409c82a88137005c04d811f006614a408480cd026605f42608661000a062c06b8fc3175e20dc25f84bd0d8e05a44558acd038e07240e086af09be) (q (ReplayFast.packedGroup 6 0x1240198ca5008220c2007c001081e000c006804900660d040a78ca50a5220c4415883518ba2a6c39f87cf001e165c21080a7029601b428d80230dd205146bf84c51b560e7a011c0330296000c0248529014e146c52d8cfd05ba05ec07a8952801f00cc001804906820162006c033001a003c01180811036297c54080130085008e000800d001e0614019902103721a2c40d8a8100260752007c00d0066003c01591950d16206c52f80610085003e000800d2042318c00381b906a23e7c685816707b60ea44f291951752014c7708aeb1379003600080331e960034011868b1036208440c88231502307c3f287cf002600dc4e7400d80023d2c019800d12ee26f401689c50b720092006c001008e000c17d8603054a070c0df800d00d60bcc07f83c901f50036000802f007600cc0a7814b0a5233644188c5d1e96014c1308075098a0ebc5d48baf19d2028c41a87cf15421f8c54d80470c06070c0df81130292067c062800d0dde11ec254843707be0fd4007855103da03ec257899d133e196c0ac4075932216e44c7407380023b847998aea80e30c7c498405580ee3d0a021c04313790126184896280832a84052403f863e2492008c3211225002e18f8934800f001c0004003808225dc43f80030066002c01f89a70022262402489cf0bae1a4c40c8823104a27f43d987cf0d8e01544b180e9145a3f445b980e703d2246c0798071126a0a7c43a81ef1dda0d5421283010a4e3b92038c0010bca47040ef9167025a46c202ac02f000226244e78135004e01d2024c041007e269c0088033096e000c0058c3b03d20124516875d0e2e2222024c001134e262401984b7026a24d458088190f662222008c033008200fc4d384b7001615dc0018597003a2664347881b1032208c52f87b30f9e012400889ce809300cc0398cec807f002c2bb8033008225dc43f800300e2262401f8963056601244e785d70d26208440c8825183e27f43638055126a01ec4cc852d145a3f4414f887503de04a41c98eed06aa1cd48e384af0ca2126432189ea80f700040208055126a01c44c48049139e175c001800b0d2620943638977007e3f4414f839300322f9a02ac001008201c44c48049139e175c001800b0d2620644fe8977007e17940ef8055012216bc0f48a2c8093000c0208977001601c401f8989187607a403c893500922c0203cc0010bbe2be48da91c103be3abc8b388430122041c7a3403f800226240198135126a17743498823104a2a8c3e786c7007d01c60018dd70015012640c89fd1459002e00b804112ee000c0058963056626f4019887f0b2e19844e59181009226242e88c150d1a206c40c882515521ddc4fe86c700e224d40b08a2d1fa207bc0f586af02e60222038c001006646044bb89630566206c3bb84b113322094363881913fa2aa44d389cb0cc226f443f85970bd63abc57c8a2d01923f440aa84f902e603045f38392809346046d28033096e366c4d3400b805e009c005898900e2273c024807581d624d2038c02f000226f400589890ba21a3440c803310362aa44118aa30f9e20943638071134e12dc26487b30fda009c43f85970cc2272c8c08cd7163a30542c183bf076a266415d81b90ab613f481087f5123601d45a8830d06ae065c1c74075868618641468da30cb901c64c48033007f00047a58935146a246c01f84db05b62f9c19c810f01ca06c417c81711e89002e00089bd1e9624d4730881b1032208c3d987cf001600bc0008033134e12dc5548f4b034e24d401389bd1396460466b87770b060aec2a2812508c601d2005c001137a3d2c49a8e611036297c55481a7006621fc01d8c47123626644e58d9b03aa149458684b1017205840de800a80cf00bc000861f004e034202bc0570d3d015600081352382298423c911708ee012c035807b04f20152030c34115522a043508c7f06b225b42b381868083010400b405f82c625ca022ca8106823b9c022405da226000202bc52f233901267a58000808b00044b8892112da174c81f40418002000c01980410356187c0688340808300bc0018033004e06aa00ac973132a005448b40038006005a01bc7b3137a27142df8977006600dc4cc84b10a4a011416d803b009100de000803301b6053c0ad83270076408444789a7036e40dc76540358002036c2818a92804321dc0ca8994802714a48394003805e000c4e58977138a21fc0198035126a171c02e891b17ce009440d88211032208c41287310fca27f43d98aa30f9e1b1c0f890a918fa00840098989007e07ec1d380670362060c2a883791a920664378401397ce246c330840f0bea00dc82589a7096e151421d8c89022e004a01bca5f10fe26642588525010e2e8c2b18547012647c402b8735049e09b2010c02f126a271440c89fd18fa272c2e388210fca07c441286c710461f3c551881b0fda2aa42b6887f0cc200cc4de8021105e048426d80370802018402f8067039e04440d88183013e0664020405f8242209436388230f9e048c02b85490aa604ec1ab81570db5017601a800302b6000402e800300660c9c01d80bb134e266417985451c9d017601a800302b600ec0104043824e2622010c0012322208c3e788190f6626f449a89c50066269c02984b70a8a3b2c0928a19039a041443084630152008201ac001000627140218be700ba) (ReplayFast.packedGroup 6 0x5c01780030012001c08680010a6e001434f8831153646d41ef800b022a06446f8400b800600bc01c8001001246d4003810d006612c461d80050a6e1a7c41b86c710561d844188c5d025e366c08c80791e3a04dc7088ce901320ebc1d980b306b2302442181e5025607d402883751ec6397c0424009805e000c01c80090256001c08680330a5e03340008597000a062c34f800b106220ac54d873f001a04540c880690052032c8e28df0801b000c0198007000a033400581191b360002004c02f0006001c019800d001205fc086852f00261a7a005c003005e04346528ac720e100260068033001e00bc0018007021a14bc34f88350f9e000400580090045003e2f48000801b000c0024007805e000c000800711a6177c02e806b002a00cc0338c3b0a5246d41ef800d0256004400c800e8023000c0178115032232c465d400f801e0402006c003005e0f7c294801d14ea07940268115032212dc78c87b50f921384008855d01ca002476c4007805e000c006800700b50036001802f006600340038099040a20d43e78011805e14a4005400d800600bc04c800706b20b6c00280330202000426d802b1b36329409b81190a520674418883717a61c1436380c2800f00bc001818b000a04bc01980cd00023294294883118a2001c09b800d00a201a46cd802102320ebc00f400d802200248fb801a800f000c01780330a52062c00280010bd600ac757803100a201a427c8af9006d0006001802f000a04bc01980f10cc214a40038577000204540c884b71e321ed43e483a70232002c01a810d194a3ec45e587491062111c62e81d30c91002e001819100c500060018033025e00140058003005e001401980f1025e000465288330fde100441b86c7106a1f3c415873f0ec2043425880070a5215b4050803b013204dc0808359063a474441f819d0aa2310414c800c8003000c0178007006614a4002801902020004095800f813200bc84891508003000c0178039033a001c00080330a5203c4097856d000a028404c813722a20d64419882b106e1fbc3b0873f0d8e10046e891d1107e05e42458299001a1a140a086ae801b00e4001800d001e111c3aa813b02ba0d3c05a809c801f147c1a3861c801b000c15d82b9068a013c223851e800f000c0028033025e002c001802f01e2001c086812f0ada0264006803b022a0644013400d800600bc01c800501e20334003810d0ff600cc258812f0a521a7c41987ef080220d43e7883118ba15b43308101033a021c03785510cd2022c3d0865b0849001e0018007025e0014019800b800600bc01c812b01e214a434f88330fde1004415873f0ec215b404c8051031a0d641ba8f63069204ec127825504a6023a003c02f0072000c002803301e204bc294869f10661fbc200882b0e7e03342b68099000e04540c88029096e2b643598447099204f409f865b009d001e001802f007202641ac82db000a00cc078812f0a521a7c41987ef080220dc363882b0e7e1d84418870518a2033426d8007026e00f47fc8101063a474441f81790916087c37d80f8800f000c0178005006614a434f88350f9e20c43828c51019a04bc0788007001604040ce800d0232012c2dd8c371aee04740dc8025001e05ac0598373023600b40728234801b002c27a800c807b000c0178137007600f40ba85231c0d00e60018132805f000c08f4015802a210c01740018072000201ecf750001006600c8000806f03240004031829e0002017cf2f000100b61528000804f00bc86e40259fe60002010cf710001006e4478000802b0374000401181b60002007c2d50001002e192800080130c9c00040038002000c17d8033001640ec01e801b001e077c84190a7026a2bdc0b5835100220dcc13880090352008405084dd002900860588000801f003c00dc00b00060c8448d400f8682000c00580bf0002000c00581a90ace00f481d82fb1e9600442dc8072801b00041c48b2902160bca005c02f000200cc00182fb001a003c4eb800b003600fc297802100e200942da805f00aa009c02b8359106201fc62e80b305a63e7c70883af0b110096001800f004201c400d8033001600fc2978a8503f2188c63f4021805e000c007801b001a275c01d8dc3001600cc010802500ca009c02b91b510620f7c54d81ec804b1984001800f0036275c01d8dc30066002c01f811302a60652010c0010006003c00d803f001a002c01982fb0bea1914889803106a23b244188a9b0006003c17d89d70076370c0d280328037000c00789d701760032007c001001a00cc00181df08f22134012800f009226644e7898921062bdc25885d70166006a007c001004a0034426847903be000c010800f031200b42eb830912a100b600080330a5e000c17d8a850d160d4440d82d914be3f82010c001004a00344268479022600cc853813506a22ce47708a850042188c2414025801a000c17d80b680271eac418400f9f4a000a006c00d001e064c001800b0066302c009400f8006003400582fb008a206c00781030d15003e001800d001e00fc33d89d7001600cc17d81f91b82008e6a082f6801f0004001800d0cf6275c005803305f6036c810888f03ae3004652809705ea20c46e180e515363b2a006c00d001e000c02483410006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462287 : (runProg 6 (evenMask 217) (s2462287,get4 s2462287 0) p2462287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h44 h48 h58 h59 h61 h122 h123 h125 h127 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u63 := (R u127 Z3211 127)
  have u119 := (R u128 (R u127 (R u125 Z3239 125) 127) 128)
  have u111 := (R u128 (R u127 (R u125 Z3240 125) 127) 128)
  have u95 := (R u128 (R u127 (R u125 Z3241 125) 127) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462287 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,Z926,Z1783,Z2691⟩,⟨⟨(R u71 Z310 71),(R Z3936 u126 126),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1118 7),(R u7 Z1967 7),(R u57 Z2926 57)⟩,⟨⟨Z507,Z4015,Z507,Z507⟩,Z1378,Z2263,Z3432⟩,⟨⟨(R u7 Z703 7),Z4107,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1546,(R Z2562 u58 58),Z3641⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3862,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z964,(R Z1821 u44 44),Z2754⟩,⟨⟨(R u1 Z373 1),Z3957,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1186,(R u48 Z2025 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z552 u44 44),(R Z4034 u93 93),(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1394 32),(R Z2302 u61 61),Z3495⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z4127 u117 117),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u1 Z1653 1),(R Z2616 u59 59),Z3689⟩⟩,⟨⟨⟨Z162,Z3900,Z162,Z162⟩,Z1000,Z1854,Z2776⟩,⟨⟨Z437,(R Z3975 u126 126),Z437,Z437⟩,Z1275,Z2117,Z3333⟩,⟨⟨(R Z601 u5 5),(R Z4054 u109 109),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1434,Z2348,Z3545⟩,⟨⟨Z854,Z4154,Z854,Z854⟩,Z1707,Z2653,Z3735⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3918,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1069 6),(R u6 Z1921 6),Z2859⟩,⟨⟨Z469,Z3995,Z469,Z469⟩,Z1336,(R Z2192 u44 44),Z3382⟩,⟨⟨(R u70 Z667 70),Z4074,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3589⟩,⟨Z889,Z1748,Z2675,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,Z933,Z1794,Z2696⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3943,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1127 7),(R u7 Z1976 7),Z3052⟩,⟨⟨Z516,Z4020,Z516,Z516⟩,(R u32 Z1382 32),(R Z2271 u112 112),Z3437⟩,⟨⟨(R u71 Z717 71),(R Z4111 u126 126),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1598 32),(R Z2567 u58 58),Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3868,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z975,Z1826,Z2758⟩,⟨⟨(R u1 Z382 1),(R Z3961 u109 109),(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1213 u96 96),Z2043,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z568,(R Z4039 u109 109),Z568,Z568⟩,Z1405,(R u48 Z2332 48),Z3505⟩,⟨⟨(R u1 Z798 1),(R Z4133 u109 109),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1670 65),Z2630,Z3708⟩⟩,⟨⟨⟨Z188,Z3904,Z188,Z188⟩,Z1005,(R Z1875 u5 5),(R Z2802 u117 117)⟩,⟨⟨Z446,Z3981,Z446,Z446⟩,(R Z1293 u58 58),(R (R Z2141 u44 44) u58 58),Z3341⟩,⟨⟨Z633,Z4059,Z633,Z633⟩,(R Z1450 u61 61),(R u48 Z2386 48),Z3563⟩,⟨⟨Z863,(R Z4159 u117 117),Z863,Z863⟩,Z1720,Z2657,Z3759⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3922 u109 109),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),Z1926,Z2865⟩,⟨⟨Z478,Z4001,Z478,Z478⟩,(R Z1345 u59 59),(R Z2196 u59 59),Z3388⟩,⟨⟨(R u70 Z674 70),(R Z4080 u93 93),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1494 32),(R u57 Z2496 57),Z3613⟩,⟨Z898,Z1754,Z2679,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3839,(R u65 Z27 65),(R u65 Z27 65)⟩,Z945,Z1800,Z2706⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3947,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1142 71),(R (R Z2005 u111 111) u119 119),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z526,Z4025,Z526,Z526⟩,(R u32 Z1386 32),Z2287,Z3446⟩,⟨⟨(R u32 Z745 32),Z4117,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2591 u113 113) u122 122),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z979,Z1841,Z2762⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3967,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1226 57),(R u57 Z2070 57),Z3318⟩,⟨⟨Z576,Z4044,Z576,Z576⟩,Z1415,Z2337,Z3512⟩,⟨⟨(R u1 Z808 1),(R Z4137 u109 109),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1694,(R (R Z2645 u119 119) u123 123),Z3715⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3908,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1015,(R (R (R Z1902 u69 69) u109 109) u117 117),Z2809⟩,⟨⟨Z453,Z3985,Z453,Z453⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2164 u105 105) u122 122),Z3355⟩,⟨⟨(R u6 Z644 6),Z4065,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,Z2395,Z3569⟩,⟨⟨Z870,(R Z4165 u126 126),Z870,Z870⟩,Z1727,Z2661,Z3763⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3928,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1097 70),(R u70 Z1946 70),(R Z2881 u64 64)⟩,⟨⟨Z490,(R Z4005 u117 117),Z490,Z490⟩,(R (R (R Z1370 u89 89) u95 95) u123 123),(R (R Z2220 u105 105) u123 123),Z3415⟩,⟨⟨Z686,(R (R Z4085 u93 93) u117 117),Z686,Z686⟩,Z1500,(R u57 Z2503 57),Z3617⟩,⟨Z905,Z1769,Z2683,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3858,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z952,Z1811,(R Z2722 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3951 u93 93),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1174 32),Z2017,(R u128 Z3097 128)⟩,⟨⟨Z548,Z4029,Z548,Z548⟩,Z1390,(R Z2297 u61 61),Z3477⟩,⟨⟨(R u48 Z752 48),(R Z4121 u126 126),(R u48 Z752 48),(R u48 Z752 48)⟩,(R u1 Z1644 1),Z2600,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z992,Z1849,Z2767⟩,⟨⟨Z425,Z3971,Z425,Z425⟩,(R u57 Z1234 57),(R u57 Z2078 57),Z3323⟩,⟨⟨Z580,(R Z4049 u93 93),Z580,Z580⟩,(R Z1422 u96 96),(R u48 Z2342 48),Z3521⟩,⟨⟨Z845,Z4149,Z845,Z845⟩,Z1699,Z2649,Z3721⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3912 u93 93),(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1027 u5 5),(R u6 Z1912 6),Z2818⟩,⟨⟨Z460,Z3991,Z460,Z460⟩,(R Z1321 u122 122),(R Z2169 u122 122),Z3375⟩,⟨⟨(R u6 Z651 6),Z4070,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1485 32),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3575⟩,⟨Z880,Z1741,Z2665,Z3778⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3932,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1103 70),(R u70 Z1951 70),(R Z2885 u64 64)⟩,⟨⟨Z500,Z4009,Z500,Z500⟩,(R (R (R Z1374 u89 89) u95 95) u123 123),Z2253,Z3424⟩,⟨⟨(R u7 Z695 7),Z4102,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1537 32),Z2545,Z3629⟩,⟨Z916,Z1775,Z2687,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,Z928,Z1784,Z2692⟩,⟨⟨(R u71 Z311 71),Z3940,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R u7 Z1968 7),(R u57 Z2927 57)⟩,⟨⟨Z510,Z4016,Z510,Z510⟩,Z1379,Z2264,Z3433⟩,⟨⟨(R u7 Z704 7),(R Z4108 u117 117),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1560 u63 63),(R Z2563 u58 58),Z3642⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3863,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z972,(R Z1823 u44 44),Z2755⟩,⟨⟨(R u1 Z376 1),Z3958,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1196,(R u48 Z2028 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z553 u44 44),Z4036,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1395,Z2329,Z3498⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4128,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u1 Z1656 1),Z2617,Z3690⟩⟩,⟨⟨⟨Z163,Z3901,Z163,Z163⟩,Z1001,Z1860,Z2778⟩,⟨⟨Z440,(R Z3976 u126 126),Z440,Z440⟩,Z1277,Z2126,Z3335⟩,⟨⟨(R Z602 u5 5),Z4056,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1439,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3546⟩,⟨⟨Z856,Z4155,Z856,Z856⟩,Z1710,Z2654,Z3739⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3919,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1071 6),(R u6 Z1923 6),Z2860⟩,⟨⟨Z472,Z3996,Z472,Z472⟩,Z1339,(R (R Z2193 u44 44) u59 59),Z3384⟩,⟨⟨(R u70 Z668 70),(R Z4075 u126 126),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3591⟩,⟨Z892,Z1749,Z2676,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,Z937,Z1795,Z2699⟩,⟨⟨Z315,Z3944,Z315,Z315⟩,(R u7 Z1129 7),(R u7 Z1977 7),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z519,Z4021,Z519,Z519⟩,Z1383,(R Z2272 u112 112),Z3439⟩,⟨⟨(R (R Z735 u95 95) u111 111),Z4113,(R (R Z735 u95 95) u111 111),(R (R Z735 u95 95) u111 111)⟩,(R u32 Z1599 32),Z2583,Z3652⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3873,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z976,Z1828,Z2759⟩,⟨⟨(R u1 Z385 1),(R Z3962 u109 109),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1220 57),(R Z2059 u112 112),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z569,Z4041,Z569,Z569⟩,Z1409,(R u48 Z2333 48),Z3508⟩,⟨⟨(R u1 Z800 1),(R Z4134 u109 109),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u65 Z1673 65),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3710⟩⟩,⟨⟨⟨Z189,Z3905,Z189,Z189⟩,Z1008,(R Z1876 u5 5),(R (R Z2803 u117 117) u126 126)⟩,⟨⟨Z448,Z3982,Z448,Z448⟩,(R Z1294 u58 58),(R Z2142 u58 58),Z3351⟩,⟨⟨(R u6 Z635 6),Z4060,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1451 u61 61),(R u48 Z2387 48),Z3564⟩,⟨⟨Z866,(R (R Z4160 u117 117) u126 126),Z866,Z866⟩,Z1721,Z2658,Z3760⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3925,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1077 6),(R u70 Z1938 70),Z2869⟩,⟨⟨Z480,Z4002,Z480,Z480⟩,(R Z1346 u59 59),Z2205,Z3390⟩,⟨⟨(R u70 Z676 70),(R (R Z4081 u93 93) u109 109),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1496 32),(R u57 Z2497 57),Z3614⟩,⟨Z900,Z1760,Z2680,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,Z947,Z1802,Z2712⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3948,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1163,Z2011,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z527,Z4026,Z527,Z527⟩,(R u32 Z1387 32),Z2289,Z3456⟩,⟨⟨(R u48 Z746 48),(R Z4118 u117 117),(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2592 u113 113) u122 122),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z981,Z1846,Z2764⟩,⟨⟨Z421,Z3968,Z421,Z421⟩,(R u57 Z1229 57),(R u57 Z2072 57),Z3319⟩,⟨⟨Z577,Z4045,Z577,Z577⟩,Z1416,Z2339,Z3514⟩,⟨⟨(R u1 Z809 1),(R (R Z4138 u109 109) u126 126),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1695,(R (R (R Z2646 u113 113) u119 119) u123 123),Z3716⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3909,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1019,(R (R (R Z1903 u69 69) u109 109) u117 117),Z2810⟩,⟨⟨Z454,Z3986,Z454,Z454⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),Z3359⟩,⟨⟨(R u6 Z647 6),Z4066,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1482 32),(R u48 Z2437 48),Z3570⟩,⟨Z873,Z1731,Z2662,Z3764⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3929 u117 117),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1099 70),(R u70 Z1947 70),Z2882⟩,⟨⟨Z493,(R Z4006 u117 117),Z493,Z493⟩,(R (R (R Z1371 u89 89) u95 95) u123 123),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3417⟩,⟨⟨(R u7 Z688 7),(R Z4086 u93 93),(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R (R Z1531 u93 93) u96 96) u126 126),(R u57 Z2505 57),Z3618⟩,⟨Z907,Z1772,Z2684,Z3817⟩⟩⟩,⟨⟨⟨⟨Z35,Z3859,Z35,Z35⟩,Z957,Z1812,(R Z2724 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3952 u93 93),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1176,(R u48 Z2019 48),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z549 u44 44),(R Z4030 u126 126),(R Z549 u44 44),(R Z549 u44 44)⟩,Z1391,(R Z2299 u61 61),Z3488⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R Z4123 u109 109),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u1 Z1647 1),Z2610,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z993,Z1850,Z2768⟩,⟨⟨Z431,Z3972,Z431,Z431⟩,(R u57 Z1235 57),(R u57 Z2080 57),Z3327⟩,⟨⟨Z590,Z4051,Z590,Z590⟩,(R Z1423 u96 96),(R u48 Z2343 48),Z3524⟩,⟨⟨Z847,Z4150,Z847,Z847⟩,Z1701,Z2650,Z3722⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3915,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1057,(R u6 Z1915 6),Z2819⟩,⟨⟨Z463,Z3992,Z463,Z463⟩,Z1322,Z2170,Z3376⟩,⟨⟨(R u6 Z653 6),Z4071,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,(R u48 (R Z2457 u44 44) 48),Z3577⟩,⟨Z882,Z1742,Z2666,Z3780⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3933,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1110,Z1958,(R u128 Z2899 128)⟩,⟨⟨Z503,Z4010,Z503,Z503⟩,Z1375,Z2257,Z3425⟩,⟨⟨(R u7 Z697 7),Z4103,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1539 32),Z2547,Z3632⟩,⟨Z919,Z1777,Z2688,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z929,Z1786,Z2693⟩,⟨⟨(R u71 Z312 71),Z3941,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),(R u7 Z1971 7),(R u57 Z2928 57)⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,(R u32 Z1380 32),Z2265,Z3434⟩,⟨⟨(R u7 Z706 7),Z4109,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1590 32),(R Z2565 u58 58),Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3864,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z973,(R Z1824 u44 44),Z2756⟩,⟨⟨(R u1 Z377 1),Z3959,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1202,Z2034,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z556,Z4037,Z556,Z556⟩,Z1403,(R u48 Z2330 48),Z3500⟩,⟨⟨Z792,Z4129,Z792,Z792⟩,(R u1 Z1659 1),(R Z2618 u59 59),Z3696⟩⟩,⟨⟨⟨Z164,Z3902,Z164,Z164⟩,Z1002,Z1866,Z2791⟩,⟨⟨Z442,Z3979,Z442,Z442⟩,(R Z1291 u58 58),(R (R Z2138 u44 44) u58 58),Z3337⟩,⟨⟨Z607,Z4057,Z607,Z607⟩,Z1440,(R u48 Z2383 48),Z3547⟩,⟨⟨Z858,(R Z4156 u126 126),Z858,Z858⟩,Z1715,Z2655,Z3756⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3920,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1073 6),(R u6 Z1924 6),Z2862⟩,⟨⟨Z474,(R Z3997 u109 109),Z474,Z474⟩,Z1343,(R (R Z2194 u44 44) u59 59),Z3385⟩,⟨⟨(R u70 Z670 70),(R Z4078 u93 93),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1492 32),(R u57 Z2490 57),Z3596⟩,⟨Z894,Z1751,Z2677,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,Z939,Z1798,Z2703⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3945,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1130 7),(R u7 Z1978 7),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z521,Z4022,Z521,Z521⟩,Z1384,(R Z2274 u112 112),Z3441⟩,⟨⟨Z739,(R Z4114 u109 109),Z739,Z739⟩,(R (R u32 Z1609 32) u64 64),(R (R Z2588 u113 113) u122 122),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z977,Z1829,Z2760⟩,⟨⟨(R u65 Z396 65),Z3965,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1223 57),(R Z2061 u112 112),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128)⟩,⟨⟨Z574,Z4042,Z574,Z574⟩,Z1410,Z2334,Z3509⟩,⟨⟨(R u1 Z802 1),(R (R Z4135 u109 109) u117 117),(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1687 u105 105) u113 113),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3712⟩⟩,⟨⟨⟨Z190,Z3906,Z190,Z190⟩,Z1011,Z1879,(R (R Z2804 u117 117) u126 126)⟩,⟨⟨Z450,Z3983,Z450,Z450⟩,(R Z1295 u58 58),(R (R Z2143 u44 44) u58 58),Z3352⟩,⟨⟨(R u6 Z638 6),(R Z4061 u126 126),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1452 u61 61),(R u48 Z2389 48),Z3566⟩,⟨⟨Z868,Z4162,Z868,Z868⟩,Z1722,Z2659,Z3761⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3926,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1079,(R u70 Z1941 70),Z2875⟩,⟨⟨Z481,Z4003,Z481,Z481⟩,(R Z1347 u59 59),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3412⟩,⟨⟨(R u70 Z677 70),(R Z4083 u93 93),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1497 32),(R u57 Z2499 57),Z3615⟩,⟨Z902,Z1763,Z2681,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,Z1806,Z2716⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3949,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1168 32),(R u48 Z2013 48),(R u128 Z3095 128)⟩,⟨⟨Z528,(R Z4027 u117 117),Z528,Z528⟩,(R u32 Z1388 32),Z2291,Z3458⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4119,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R u32 Z1613 32) u64 64),(R Z2593 u122 122),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z986,Z1847,Z2765⟩,⟨⟨Z422,(R Z3969 u117 117),Z422,Z422⟩,(R u57 Z1231 57),(R u57 Z2074 57),Z3320⟩,⟨⟨Z578,(R Z4046 u126 126),Z578,Z578⟩,Z1417,(R u48 Z2340 48),Z3515⟩,⟨⟨Z814,Z4147,Z814,Z814⟩,Z1696,Z2647,Z3718⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3910,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1022,Z1905,Z2812⟩,⟨⟨Z457,(R Z3987 u93 93),Z457,Z457⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),Z3372⟩,⟨⟨(R u6 Z648 6),Z4067,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1483 32),(R u48 Z2444 48),Z3572⟩,⟨Z875,Z1733,Z2663,Z3775⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3930 u117 117),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1100 70),(R u70 Z1949 70),(R Z2883 u64 64)⟩,⟨⟨Z495,Z4007,Z495,Z495⟩,(R (R Z1372 u89 89) u123 123),Z2251,Z3420⟩,⟨⟨(R u7 Z691 7),(R Z4087 u93 93),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1535 32),(R u57 Z2506 57),Z3619⟩,⟨Z911,Z1773,Z2685,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3860,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z958,Z1818,(R Z2725 u61 61)⟩,⟨⟨Z368,Z3955,Z368,Z368⟩,(R u32 Z1178 32),(R u48 Z2022 48),Z3178⟩,⟨⟨(R Z550 u44 44),Z4032,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u32 Z1392 32),(R Z2300 u61 61),Z3489⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4125,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u1 Z1649 1),Z2613,Z3670⟩⟩,⟨⟨⟨Z141,Z3897,Z141,Z141⟩,Z998,Z1851,Z2770⟩,⟨⟨Z433,Z3973,Z433,Z433⟩,Z1269,(R u57 Z2081 57),Z3328⟩,⟨⟨Z596,Z4052,Z596,Z596⟩,(R Z1426 u96 96),(R u48 Z2345 48),Z3528⟩,⟨⟨Z849,(R Z4151 u126 126),Z849,Z849⟩,Z1704,Z2651,Z3724⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3916,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1060 6),(R u6 Z1918 6),(R Z2831 u63 63)⟩,⟨⟨Z466,Z3993,Z466,Z466⟩,Z1325,Z2188,Z3378⟩,⟨⟨Z656,(R Z4072 u117 117),Z656,Z656⟩,Z1487,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3578⟩,⟨Z884,Z1744,Z2667,Z3782⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3934,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1113 7),(R u7 Z1962 7),(R u128 Z2902 128)⟩,⟨⟨Z504,(R Z4011 u126 126),Z504,Z504⟩,(R u32 Z1376 32),Z2258,Z3427⟩,⟨⟨(R u7 Z700 7),(R Z4104 u109 109),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1540 32),Z2554,Z3633⟩,⟨Z921,Z1778,Z2689,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,Z931,Z1789,Z2695⟩,⟨⟨(R u71 Z313 71),Z3942,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R u7 Z1973 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z513,(R Z4018 u93 93),Z513,Z513⟩,(R u32 Z1381 32),Z2269,Z3436⟩,⟨⟨Z709,Z4110,Z709,Z709⟩,(R u32 Z1595 32),(R Z2566 u58 58),Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3866,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z974,(R Z1825 u44 44),Z2757⟩,⟨⟨(R u1 Z379 1),Z3960,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1210 u96 96),Z2038,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z567,Z4038,Z567,Z567⟩,Z1404,(R u48 Z2331 48),Z3501⟩,⟨⟨(R u1 Z795 1),(R Z4130 u126 126),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1661,(R Z2620 u59 59),Z3707⟩⟩,⟨⟨⟨Z187,Z3903,Z187,Z187⟩,Z1003,Z1869,Z2792⟩,⟨⟨Z443,Z3980,Z443,Z443⟩,(R Z1292 u58 58),(R (R Z2140 u44 44) u58 58),Z3339⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),(R Z4058 u117 117),(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,Z1442,(R u48 Z2384 48),Z3550⟩,⟨⟨Z860,(R Z4158 u117 117),Z860,Z860⟩,Z1716,Z2656,Z3758⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3921 u109 109),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),(R u6 Z1925 6),Z2863⟩,⟨⟨Z477,(R Z3998 u109 109),Z477,Z477⟩,(R Z1344 u59 59),(R (R Z2195 u44 44) u59 59),Z3386⟩,⟨⟨(R u70 Z673 70),(R Z4079 u93 93),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1493 32),(R u57 Z2493 57),Z3609⟩,⟨Z896,Z1752,Z2678,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,Z942,Z1799,Z2704⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3946,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1132,(R u71 Z1991 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z522,(R Z4023 u109 109),Z522,Z522⟩,Z1385,Z2278,Z3445⟩,⟨⟨(R u32 Z742 32),Z4116,(R u32 Z742 32),(R u32 Z742 32)⟩,(R (R u32 Z1610 32) u64 64),(R (R Z2589 u113 113) u122 122),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z978,Z1840,Z2761⟩,⟨⟨(R u65 Z399 65),Z3966,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1225 57),(R u57 Z2067 57),Z3317⟩,⟨⟨Z575,(R Z4043 u117 117),Z575,Z575⟩,Z1411,Z2335,Z3510⟩,⟨⟨(R u1 Z806 1),(R Z4136 u109 109),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1693,(R (R Z2644 u113 113) u123 123),Z3713⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3907,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1013,(R (R Z1901 u69 69) u117 117),Z2807⟩,⟨⟨Z451,Z3984,Z451,Z451⟩,Z1309,Z2158,Z3353⟩,⟨⟨(R u6 Z641 6),(R Z4063 u93 93),(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1453 u61 61),Z2393,Z3568⟩,⟨⟨Z869,(R Z4163 u126 126),Z869,Z869⟩,Z1724,Z2660,Z3762⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3927,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1095 70),(R u70 Z1944 70),(R Z2880 u64 64)⟩,⟨⟨Z484,Z4004,Z484,Z484⟩,Z1356,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3413⟩,⟨⟨(R u70 Z679 70),(R Z4084 u93 93),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,(R u57 Z2502 57),Z3616⟩,⟨Z903,Z1768,Z2682,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,Z951,Z1809,(R Z2721 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3950,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1172 32),(R u48 Z2016 48),(R u128 Z3096 128)⟩,⟨⟨Z530,Z4028,Z530,Z530⟩,Z1389,Z2294,Z3462⟩,⟨⟨(R u32 Z751 32),Z4120,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1640,Z2594,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z991,Z1848,Z2766⟩,⟨⟨Z424,(R Z3970 u117 117),Z424,Z424⟩,(R u57 Z1232 57),(R u57 Z2076 57),Z3321⟩,⟨⟨Z579,Z4048,Z579,Z579⟩,Z1421,(R u48 Z2341 48),Z3517⟩,⟨⟨(R u65 Z821 65),(R Z4148 u117 117),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1698,Z2648,Z3719⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3911 u93 93),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1025 u5 5),(R u6 Z1909 6),Z2813⟩,⟨⟨Z459,(R Z3988 u93 93),Z459,Z459⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2168 u105 105) u122 122),Z3373⟩,⟨⟨(R u6 Z650 6),(R Z4068 u109 109),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1484 32),(R u48 Z2450 48),Z3574⟩,⟨Z876,Z1736,Z2664,Z3776⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3931,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1102 70),(R u70 Z1950 70),(R Z2884 u64 64)⟩,⟨⟨Z496,Z4008,Z496,Z496⟩,(R (R Z1373 u95 95) u123 123),Z2252,Z3422⟩,⟨⟨(R u7 Z694 7),(R (R Z4088 u93 93) u126 126),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1536 32),Z2541,Z3620⟩,⟨Z913,Z1774,Z2686,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3861,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z963,(R Z1820 u44 44),Z2753⟩,⟨⟨(R u1 Z370 1),Z3956,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1181 32),Z2023,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z551 u44 44),Z4033,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u32 Z1393 32),(R Z2301 u61 61),Z3491⟩,⟨⟨Z766,Z4126,Z766,Z766⟩,(R u1 Z1650 1),(R Z2615 u59 59),Z3675⟩⟩,⟨⟨⟨Z161,Z3898,Z161,Z161⟩,Z999,Z1852,Z2771⟩,⟨⟨Z434,Z3974,Z434,Z434⟩,Z1274,(R u57 Z2083 57),Z3331⟩,⟨⟨Z599,Z4053,Z599,Z599⟩,(R Z1427 u96 96),Z2346,Z3540⟩,⟨⟨Z852,(R Z4153 u117 117),Z852,Z852⟩,Z1705,Z2652,Z3733⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3917,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1063 6),(R u6 Z1920 6),(R Z2832 u63 63)⟩,⟨⟨Z468,Z3994,Z468,Z468⟩,Z1330,(R (R Z2191 u44 44) u59 59),Z3380⟩,⟨⟨(R u70 Z664 70),Z4073,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,(R (R u48 Z2459 48) u64 64),Z3579⟩,⟨Z886,Z1746,Z2674,Z3784⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3935 u126 126),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1116 7),(R u7 Z1965 7),(R Z2908 u119 119)⟩,⟨⟨Z506,(R Z4012 u126 126),Z506,Z506⟩,Z1377,Z2259,Z3430⟩,⟨⟨(R u7 Z701 7),Z4106,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1545,Z2560,Z3635⟩,⟨Z923,Z1780,Z2690,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462287 ok2462287)
