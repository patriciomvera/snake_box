import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 140203706269886) (lf 155655) (lf 155655)) (node (lf 128104447402149) (lf 15704342624) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744817) (lf 15369789603)) (node (node (lf 139273) (lf 3178857) (lf 139273) (lf 139273)) (lf 16040452263) (lf 1044953874766020744) (lf 16712016101)) (node (node (lf 119307280507029) (lf 15301640199) (lf 119307280507029) (lf 119307280507029)) (lf 1515577) (lf 14430134467) (lf 16040943791)) (node (node (lf 87045020344130017658339344) (lf 126455112319016) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311901) (lf 990912328639266970) (lf 8523817079))) (node (node (node (lf 172037) (lf 3227907) (lf 172037) (lf 172037)) (node (lf 58827831861283) (lf 138555109113976) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 130307497681093)) (node (node (lf 14161191059) (lf 10201636888) (lf 14161191059) (lf 14161191059)) (lf 3557187619) (lf 7315497035) (lf 131407546245323)) (node (node (lf 120407194837147) (lf 12080021521) (lf 120407194837147) (lf 120407194837147)) (lf 12953526441) (lf 4353854988144777773126) (lf 16040960209)) (node (node (lf 8338730055520019054755) (lf 139650057355316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472877) (lf 138553297944780) (lf 140754200363224))) (node (node (node (lf 9740061023700435124228) (lf 3260687) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1053944579064422562) (lf 15369609413) (lf 4353927054535982596134)) (node (node (lf 99516071190675) (lf 1089632) (lf 99516071190675) (lf 99516071190675)) (lf 31339638464533) (lf 8707854109071898132676) (lf 68726792478797)) (node (node (lf 14832345243) (lf 15435874321) (lf 14832345243) (lf 14832345243)) (lf 9150449853405299277976) (lf 999917328870719638) (lf 1153052362061512880)) (node (node (lf 125906229502117) (lf 125357211287616) (lf 125906229502117) (lf 125906229502117)) (lf 11732417495893935505438) (lf 69825364418591) (lf 2072701))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 127008023109831) (lf 1908841)) (node (node (lf 10671546515) (lf 11274616839) (lf 10671546515) (lf 10671546515)) (lf 846776247694688404) (lf 16040714439) (lf 15906676909)) (node (node (lf 10805829783) (lf 119856968712216) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 136354006220952) (lf 679987)) (node (node (lf 127005338427555) (lf 14362083414) (lf 127005338427555) (lf 127005338427555)) (lf 17114325151) (lf 436900847076180000) (lf 69826975227999)))) (node (node (node (node (lf 1204357) (lf 17249067257) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 126459138850916) (lf 128105521160359) (lf 128105521160359)) (lf 106115557105825) (lf 15772442819)) (node (node (lf 1187977) (lf 3342701) (lf 1187977) (lf 1187977)) (lf 11215908654132681342992) (lf 120410416455883) (lf 136904835899561)) (node (node (lf 119307817394325) (lf 15704342535) (lf 119307817394325) (lf 119307817394325)) (lf 31339638497305) (lf 981902380672499858) (lf 17114718415)) (node (node (lf 725166411895472272) (lf 139649252048936) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115557187765) (lf 68725987057755) (lf 8523800663))) (node (node (node (lf 1220741) (lf 3211529) (lf 1220741) (lf 1220741)) (lf 129204361732267) (lf 14161600707) (lf 128108474179749)) (node (node (lf 14161240211) (lf 12080685108) (lf 14161240211) (lf 14161240211)) (lf 11289668610479358230546) (lf 7315497029) (lf 131407411962059)) (node (node (lf 102815008776339) (lf 12885426193) (lf 102815008776339) (lf 102815008776339)) (lf 16711622825) (lf 4353854987594686316566) (lf 17248936145)) (node (node (lf 29140078370853) (lf 119859250413626) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 1826911) (lf 1153058409375531192))) (node (node (node (lf 368657) (lf 3211543) (lf 368657) (lf 368657)) (lf 7315234853) (lf 56630687948871) (lf 128108608643239)) (node (node (lf 810733704834072708) (lf 15436128358) (lf 810733704834072708) (lf 810733704834072708)) (lf 4279896855820162596884) (lf 7449747535) (lf 13429788191944442740780)) (node (node (lf 12684861589) (lf 16643981329) (lf 12684861589) (lf 12684861589)) (lf 4501275802401721630746) (lf 48934106603545) (lf 958563)) (node (node (lf 8412526040113556504708) (lf 138551351017536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117051) (lf 140202699612367) (lf 4612235521360850026556))) (node (node (node (lf 647185) (lf 3293509) (lf 647185) (lf 647185)) (lf 7449468971) (lf 15637995717) (lf 66527500738601)) (node (node (lf 7895918115861830975622) (lf 12482723847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416606359) (lf 1513254010252525584) (lf 139104127590573)) (node (node (lf 12819095707) (lf 128653061865496) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 122610379350219) (lf 1728691)) (node (node (lf 1384489) (lf 136353804124246) (lf 1384489) (lf 1384489)) (lf 35738356260897) (lf 1859683) (lf 572024230804963390)))) (node (node (node (node (lf 1335431) (lf 141304224751809) (lf 1335431) (lf 1335431)) (node (lf 6789194545579406164104) (lf 139653278580836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 59930430971973)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (lf 12953460911) (lf 129207314784459) (lf 1908905)) (node (node (lf 7969822190145161576596) (lf 16912449543) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023593) (lf 4280059004650550607940) (lf 131407411994799)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 68725987057749) (lf 545000433883349048))) (node (node (node (lf 188423) (lf 3195149) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 1613893) (lf 1044961022799544484)) (node (node (lf 46732801122323) (lf 12885991488) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 14832738507) (lf 1071986469458690218)) (node (node (lf 837756402579759250) (lf 14362001425) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184565) (lf 122610110881943) (lf 17248919729)) (node (node (lf 99517145063587) (lf 128655343566906) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 53332690001951) (lf 8389615707))) (node (node (node (lf 1286289) (lf 3277089) (lf 1286289) (lf 1286289)) (lf 12684992683) (lf 14430036163) (lf 131407143526567)) (node (node (lf 47830836387863) (lf 16644087928) (lf 47830836387863) (lf 47830836387863)) (lf 103915996995733) (lf 14027448523) (lf 15906726061)) (node (node (lf 1302559) (lf 17046683665) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 66526963769429) (lf 974947)) (node (node (lf 56628003282983) (lf 786516) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117039) (lf 1144036915530088654) (lf 141304224522429))) (node (node (node (lf 1695889) (lf 3342663) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 15637995657) (lf 15638257893)) (node (node (lf 31338296188951) (lf 688135) (lf 31338296188951) (lf 31338296188951)) (lf 12819259543) (lf 1728595) (lf 61030076833839)) (node (node (lf 14966841503) (lf 98967321215016) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 121510733373595) (lf 8121131093)) (node (node (lf 2066251531580122365960) (lf 125358956118106) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292768064666533936) (lf 6778806307) (lf 141304358887647)))) (node (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123400) (lf 139653412798566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 4280113054993776934948)) (node (node (lf 3422740499) (lf 1187845) (lf 3422740499) (lf 3422740499)) (lf 12953460905) (lf 129207314768067) (lf 61030211084331)) (node (node (lf 1269787) (lf 10200743953) (lf 1269787) (lf 1269787)) (lf 12953526453) (lf 4280059003001081724948) (lf 140203773452463)) (node (node (lf 12013854883) (lf 126455917625396) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 68725718556749) (lf 544999333566283832))) (node (node (node (lf 1237127) (lf 3326221) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 11953940561512599404548) (lf 61029942616163)) (node (node (lf 46732801187861) (lf 14362386518) (lf 46732801187861) (lf 46732801187861)) (lf 12550824099) (lf 15906513101) (lf 1941613)) (node (node (lf 4093878293) (lf 786449) (lf 4093878293) (lf 4093878293)) (lf 106115288604825) (lf 999917878962176198) (lf 1153052362330144976)) (node (node (lf 125906229436579) (lf 12885590080) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956079) (lf 69825364451415) (lf 8523833403))) (node (node (node (lf 1417349) (lf 3162419) (lf 1417349) (lf 1417349)) (lf 15906250925) (lf 15503909063) (lf 1071984270166999206)) (node (node (lf 118207768879251) (lf 17046741118) (lf 118207768879251) (lf 118207768879251)) (lf 103915996881045) (lf 13893198023) (lf 139104127639757)) (node (node (lf 6375596059) (lf 102264782405656) (lf 6375596059) (lf 6375596059)) (lf 105015911276699) (lf 16711885015) (lf 1007699)) (node (node (lf 11745435815) (lf 16643981396) (lf 11745435815) (lf 11745435815)) (lf 17114325179) (lf 1144036915261587614) (lf 140754468700348))) (node (node (node (lf 1433759) (lf 3211601) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 1044953874766020804) (lf 15638257833)) (node (node (lf 3246879172297385738248) (lf 14630469639) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 104465954128022) (lf 5704933395) (lf 69826438291503)) (node (node (lf 53330676293663) (lf 117659019165736) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977645) (lf 120410684874907) (lf 8389566517)) (node (node (lf 3837174995301750308872) (lf 138553095848026) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691421873) (lf 106993846205060452603936802) (lf 140754603065566))))) (node (node (node (node (node (lf 548883) (lf 141304359002361) (lf 548883) (lf 548883)) (node (lf 101716705222823) (lf 16643981408) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744801) (lf 15772475619)) (node (node (lf 270353) (lf 3260777) (lf 270353) (lf 270353)) (lf 16040583343) (lf 1044953874766004360) (lf 1908965)) (node (node (lf 119307817394327) (lf 15301927012) (lf 119307817394327) (lf 119307817394327)) (lf 35737953542185) (lf 14430134419) (lf 17114718439)) (node (node (lf 88521357631641) (lf 128654135607336) (lf 88521357631641) (lf 88521357631641)) (lf 68723570810925) (lf 999919527894007962) (lf 8121147495))) (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 10994520702001000833058) (lf 139654620758136) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161584323) (lf 125909316706469)) (node (node (lf 10403111059) (lf 11274616837) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 5436448837) (lf 131407546245291)) (node (node (lf 102814874558611) (lf 12080783412) (lf 102814874558611) (lf 102814874558611)) (lf 12953526425) (lf 4353854988144777773078) (lf 16040960177)) (node (node (lf 1351717) (lf 105565599039546) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 121510666272924) (lf 140754200363192))) (node (node (node (lf 11342651529) (lf 3326223) (lf 11342651529) (lf 11342651529)) (lf 1417261) (lf 1026932878448541828) (lf 4353900032388126785574)) (node (node (lf 99516339626131) (lf 15301640197) (lf 99516339626131) (lf 99516339626131)) (lf 2213861519564692815892) (lf 1695823) (lf 68726792478765)) (node (node (lf 10805813397) (lf 15436226662) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 1777753) (lf 1153051262549885104)) (node (node (lf 6641602578041397330052) (lf 126456722931776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12953575611) (lf 122610245099727) (lf 563017031416119388))) (node (node (node (lf 918828892453732484) (lf 3178821) (lf 918828892453732484) (lf 918828892453732484)) (lf 1433647) (lf 8486466157489704943750) (lf 66527500755045)) (node (node (lf 118208171532435) (lf 11275395112) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163456660) (lf 16040845519) (lf 16980484301)) (node (node (lf 12819112095) (lf 10201333784) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 1794139) (lf 4501537042519412064306)) (node (node (lf 15503515811) (lf 125358687682646) (lf 15503515811) (lf 15503515811)) (lf 9371810785588751483038) (lf 436900847076114464) (lf 69826438225983)))) (node (node (node (node (lf 1335429) (lf 141304358969537) (lf 1335429) (lf 1335429)) (node (lf 101716705222821) (lf 128658162139236) (lf 101716705222821) (lf 101716705222821)) (lf 7121298999747529801888) (lf 15772442787)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (lf 11879702701) (lf 129206509478091) (lf 15638241449)) (node (node (lf 119309428007061) (lf 15704580202) (lf 119309428007061) (lf 119309428007061)) (lf 66524279119913) (lf 46734814781461) (lf 17114718383)) (node (node (lf 864779649745649808) (lf 102266661453876) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557187757) (lf 51133398294605) (lf 7986798679))) (node (node (node (lf 1351813) (lf 3227913) (lf 1351813) (lf 1351813)) (lf 102815948431523) (lf 15235342531) (lf 130307497435301)) (node (node (lf 7748434236364146507923) (lf 12482723845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482931) (lf 7315628109) (lf 131407411765419)) (node (node (lf 120407194820755) (lf 12886089792) (lf 120407194820755) (lf 120407194820755)) (lf 16711622809) (lf 119311441748167) (lf 17248919785)) (node (node (lf 55528357437477) (lf 12483035194) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 53332690034775) (lf 1153058409375531192))) (node (node (node (lf 630801) (lf 3227927) (lf 630801) (lf 630801)) (lf 7315365933) (lf 12027664488512300269574) (lf 131407277777095)) (node (node (lf 810733705035423876) (lf 15704342533) (lf 810733705035423876) (lf 810733705035423876)) (lf 4279914870218672078868) (lf 6375989319) (lf 15906726117)) (node (node (lf 14832345237) (lf 16644186232) (lf 14832345237) (lf 14832345237)) (lf 4501284809600976371738) (lf 66526963769431) (lf 958547)) (node (node (lf 8412526040113757855876) (lf 139650862661696) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12953575599) (lf 140202699612319) (lf 563013732344234044))) (node (node (node (lf 9961593105864873607174) (lf 3342661) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 14564335815) (lf 1621361843598295080)) (node (node (lf 1253401) (lf 12483354682) (lf 1253401) (lf 1253401)) (lf 12819308711) (lf 14027448525) (lf 9298226494919463764140)) (node (node (lf 14966579355) (lf 136349643374616) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 122610379350171) (lf 15168323762)) (node (node (lf 57727112241189) (lf 138552827412566) (lf 57727112241189) (lf 57727112241189)) (lf 35738356228129) (lf 6913040483) (lf 572024230268092478)))) (node (node (node (node (lf 1597575) (lf 17249050817) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 128658296356966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933327044768) (lf 59930162274341)) (node (node (lf 1812111379) (lf 1105925) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 120410416439491) (lf 16712016041)) (node (node (lf 7969822186296669536392) (lf 16912539772) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023577) (lf 3394597273064513765396) (lf 140203773485263)) (node (node (lf 12013838499) (lf 119858847760436) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 53332555767837) (lf 545000433883217976))) (node (node (node (lf 319495) (lf 3244301) (lf 319495) (lf 319495)) (lf 129204361715875) (lf 46734412128323) (lf 1062975421309026468)) (node (node (lf 29139004497941) (lf 688133) (lf 29139004497941) (lf 29139004497941)) (lf 1532083) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 14362484822) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 122609976631447) (lf 15906513073)) (node (node (lf 125905424130211) (lf 136351925076026) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808193998979228) (lf 69825498701903) (lf 8389615675))) (node (node (node (lf 1417361) (lf 3162411) (lf 1417361) (lf 1417361)) (lf 15906218155) (lf 15503777987) (lf 127008828350631)) (node (node (lf 10256524826167014998022) (lf 16912449541) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103916265447589) (lf 14027448519) (lf 139104127639781)) (node (node (lf 2214846487) (lf 17046839422) (lf 2214846487) (lf 2214846487)) (lf 103916399648923) (lf 53332287332377) (lf 974931)) (node (node (lf 96218610196643) (lf 15301640276) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117023) (lf 1004422578034032798) (lf 139104127525053))) (node (node (node (lf 1302663) (lf 3195211) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 14564335813) (lf 128108608659625)) (node (node (lf 31338296188949) (lf 1106004) (lf 31338296188949) (lf 31338296188949)) (lf 12013854871) (lf 5839167571) (lf 69826438324303)) (node (node (lf 8191210140627843104918) (lf 102265856147496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 122610245066955) (lf 8121131061)) (node (node (lf 3837174995301750325284) (lf 126458467762266) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064666533920) (lf 7181492323) (lf 141304358887615)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034107016) (lf 136355146301546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570617411) (lf 4280131069392286416932)) (node (node (lf 10134659219) (lf 1089553) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 981897982156300482) (lf 59930565173291)) (node (node (lf 10404368998033204142098) (lf 10201735192) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622761) (lf 4280059004650550493204) (lf 9372022478413690945710)) (node (node (lf 15235080355) (lf 128654940913716) (lf 15235080355) (lf 15235080355)) (lf 106115557138605) (lf 68725718556701) (lf 141303956185305))) (node (node (node (lf 1368199) (lf 3162383) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 13758931139) (lf 61029942616135)) (node (node (lf 83417800140907063963435012) (lf 14630469637) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550824083) (lf 14832738501) (lf 68726792478821)) (node (node (lf 10805813403) (lf 1187936) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 999917878962176150) (lf 1153052362330144944)) (node (node (lf 99517413531813) (lf 117660629778496) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956063) (lf 69825364451407) (lf 8255266907))) (node (node (node (lf 1679493) (lf 3277113) (lf 1679493) (lf 1679493)) (lf 12684992677) (lf 118211393151171) (lf 1044962122311188646)) (node (node (lf 10671562903) (lf 1187975) (lf 10671562903) (lf 10671562903)) (lf 846777897163571364) (lf 14966972619) (lf 139104127639725)) (node (node (lf 4228112407) (lf 105563317338136) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 14564384921) (lf 1007667)) (node (node (lf 127005338443943) (lf 16912449620) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 53332690051161) (lf 139104060407996))) (node (node (node (lf 1695903) (lf 3342673) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 972891882010476680) (lf 16712016103)) (node (node (lf 3246879176145877778440) (lf 14630838362) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 101167016493206) (lf 6107619411) (lf 16040943847)) (node (node (lf 53328528777241) (lf 119858042454056) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977629) (lf 999920078253867210) (lf 7852564565)) (node (node (lf 97318121824421) (lf 139652607492186) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421857) (lf 15504023779) (lf 140754603065534))))) (node (node (node (node (node (lf 548899) (lf 17249067261) (lf 548899) (lf 548899)) (node (lf 97318121824393) (lf 16912449632) (lf 97318121824393) (lf 97318121824393)) (lf 106115557171377) (lf 15504007363)) (node (node (lf 401425) (lf 3309929) (lf 401425) (lf 401425)) (lf 8781505959783715651750) (lf 12175256455500821782594) (lf 15638241449)) (node (node (lf 101715094462601) (lf 15435874311) (lf 101715094462601) (lf 101715094462601)) (lf 35737953542169) (lf 14698569923) (lf 16040911055)) (node (node (lf 106113677910169) (lf 136350717116456) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810909) (lf 1810525) (lf 8121147479))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 10994736874783114616866) (lf 139654889193596) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235326147) (lf 130307766132933)) (node (node (lf 14161207443) (lf 11275378728) (lf 14161207443) (lf 14161207443)) (lf 3959840803) (lf 7315529805) (lf 130307900334283)) (node (node (lf 120407060603027) (lf 12482723857) (lf 120407060603027) (lf 120407060603027)) (lf 16711688377) (lf 4353827965996922093590) (lf 17248936169)) (node (node (lf 29139809902627) (lf 12482936890) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 138553297944732) (lf 140754200232120))) (node (node (node (lf 6198790635083801870468) (lf 3227925) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234859) (lf 1630279) (lf 4353927053985891008550)) (node (node (lf 99516339658901) (lf 15301910628) (lf 99516339658901) (lf 99516339658901)) (lf 4279914871868140961828) (lf 5436465223) (lf 68726792429645)) (node (node (lf 12684894365) (lf 15704342545) (lf 12684894365) (lf 12684894365)) (lf 4501284810151336230954) (lf 53332287348821) (lf 974965)) (node (node (lf 8412490009117514285188) (lf 128655746220096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405487) (lf 140202699612375) (lf 563017031416119356))) (node (node (node (lf 253969) (lf 3195205) (lf 253969) (lf 253969)) (lf 3288719399) (lf 14027382981) (lf 57731273498665)) (node (node (lf 14429642899) (lf 12080021511) (lf 14429642899) (lf 14429642899)) (lf 12819308723) (lf 8781650092566125297862) (lf 16980484269)) (node (node (lf 14966595743) (lf 125354526933016) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 52233044189211) (lf 1859795)) (node (node (lf 15503581351) (lf 126458199326806) (lf 15503581351) (lf 15503581351)) (lf 1581121) (lf 436900846807679008) (lf 572024230805094494)))) (node (node (node (node (lf 1597573) (lf 17249067201) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 136354743648356) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545776) (lf 8634112179769926238370)) (node (node (lf 1450129) (lf 3252619) (lf 1450129) (lf 1450129)) (lf 106114751783081) (lf 120410282221763) (lf 2040041)) (node (node (lf 6789122479188201341064) (lf 16643981319) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119897) (lf 51133264076821) (lf 140203773485287)) (node (node (lf 864779649745617040) (lf 105565196386356) (lf 864779649745617040) (lf 864779649745617040)) (lf 106115557187741) (lf 68725718605909) (lf 2039929))) (node (node (node (lf 1613957) (lf 3326217) (lf 1613957) (lf 1613957)) (lf 129204227498147) (lf 14161633475) (lf 1062977070778040516)) (node (node (lf 1220629) (lf 12483338298) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 14027432139) (lf 129207851638955)) (node (node (lf 120409073901723) (lf 688145) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703145) (lf 119311441748119) (lf 15906709681)) (node (node (lf 55528894308389) (lf 125356808634426) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 69825498701915) (lf 8523849851))) (node (node (node (lf 630813) (lf 3277079) (lf 630813) (lf 630813)) (lf 11879686315) (lf 12027736546106338197510) (lf 131407277777063)) (node (node (lf 1237015) (lf 15704563818) (lf 1237015) (lf 1237015)) (lf 4279914871868140847124) (lf 7449731143) (lf 16980484331)) (node (node (lf 14832607389) (lf 16912449553) (lf 14832607389) (lf 14832607389)) (lf 105016045559979) (lf 53332287348761) (lf 958515)) (node (node (lf 1368103) (lf 14362001492) (lf 1368103) (lf 1368103)) (lf 12953575583) (lf 140202699579599) (lf 141304224653533))) (node (node (node (lf 1302673) (lf 3162439) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 14027382921) (lf 15638257893)) (node (node (lf 18143619768341) (lf 12885426183) (lf 18143619768341) (lf 18143619768341)) (lf 12819308695) (lf 1712335) (lf 1957999)) (node (node (lf 12819095703) (lf 138548666662936) (lf 12819095703) (lf 12819095703)) (lf 68723839311931) (lf 121510733439179) (lf 8389599349)) (node (node (lf 26940786647049) (lf 139652339056726) (lf 26940786647049) (lf 26940786647049)) (lf 35738222010401) (lf 7181475939) (lf 572022031244836926)))) (node (node (node (node (lf 1335443) (lf 17249018049) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 136354877866086) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602263833815416992) (lf 4280131071041755430980)) (node (node (lf 3422724115) (lf 1089543) (lf 3422724115) (lf 3422724115)) (lf 11879686313) (lf 129206509461699) (lf 1925227)) (node (node (lf 7969822190145161576584) (lf 17046683655) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279021593) (lf 4280059004650550607892) (lf 140203773485231)) (node (node (lf 15235063971) (lf 12080382004) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 68725987057741) (lf 4464643554372395663416))) (node (node (node (lf 581639) (lf 3260685) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 55531042021443) (lf 1062977070777794724)) (node (node (lf 46731190542357) (lf 1089620) (lf 46731190542357) (lf 46731190542357)) (lf 1466531) (lf 14027432133) (lf 1062978719843958954)) (node (node (lf 1286173) (lf 14630469649) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 118211661586583) (lf 17248886993)) (node (node (lf 99517413499043) (lf 138550948364346) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 69825498701855) (lf 8523833451))) (node (node (node (lf 1679505) (lf 3195179) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 14430101703) (lf 131407143297191)) (node (node (lf 10256777031044682629126) (lf 16912523388) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103916265447573) (lf 14966989007) (lf 130307900350669)) (node (node (lf 4228128799) (lf 92369177608216) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 66526426865689) (lf 974899)) (node (node (lf 11342766243) (lf 15435874388) (lf 11342766243) (lf 11342766243)) (lf 12819325103) (lf 1144036915530088606) (lf 140754468831452))) (node (node (node (lf 1433735) (lf 3342667) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 15638077637) (lf 16712016103)) (node (node (lf 3246771085906328846344) (lf 14362001415) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 12819161239) (lf 6107603027) (lf 69826438324271)) (node (node (lf 1318945) (lf 105564391079976) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 122610245066907) (lf 8389566565)) (node (node (lf 3837174991453258285064) (lf 128657491050586) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064398032928) (lf 6913024035) (lf 141304358756543)))) (node (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 138554169589866) (lf 1400875) (lf 1400875)) (lf 6644359235) (lf 128108474425541)) (node (node (lf 10403094675) (lf 1187973) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 1053955576194228418) (lf 4501501009324950700074)) (node (node (lf 87421711769747) (lf 11274616849) (lf 87421711769747) (lf 87421711769747)) (lf 12416622745) (lf 1761367) (lf 16040960233)) (node (node (lf 12013887651) (lf 136351522422836) (lf 12013887651) (lf 12013887651)) (lf 106115557138589) (lf 139103053766861) (lf 141303956054201))) (node (node (node (lf 1630343) (lf 3211535) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 15369543875) (lf 61029808365639)) (node (node (lf 83418980732527781374738436) (lf 14630821978) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1482805) (lf 15906480325) (lf 59930565189709)) (node (node (lf 10537361557) (lf 15301640209) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 972895731106496662) (lf 1071986469257216176)) (node (node (lf 125905692598437) (lf 119859653066816) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705583) (lf 69825364451359) (lf 8255266875))) (node (node (node (lf 1417373) (lf 3277117) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 127007486173379) (lf 1071984270166769830)) (node (node (lf 118208171548823) (lf 10200743943) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163571348) (lf 16040714443) (lf 16980484325)) (node (node (lf 6375858207) (lf 10201235480) (lf 6375858207) (lf 6375858207)) (lf 102816351084699) (lf 136903762043033) (lf 811091)) (node (node (lf 15503532199) (lf 17046683732) (lf 15503532199) (lf 15503532199)) (lf 140200551866527) (lf 53332690051105) (lf 1153060608667254972))) (node (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 1044949476048404616) (lf 136904835915945)) (node (node (lf 3246879176145877762056) (lf 786439) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 104465954029718) (lf 5839151171) (lf 17114718443)) (node (node (lf 53330676293661) (lf 11275075624) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311925) (lf 999920078253867162) (lf 7852564533)) (node (node (lf 101716168335525) (lf 15301640288) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744829) (lf 15772459235) (lf 140754602934462))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304359002305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104984289447) (lf 17046683744) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728441) (lf 15504007331)) (node (node (lf 663569) (lf 3178861) (lf 663569) (lf 663569)) (lf 1450033) (lf 113813212455107) (lf 16712016101)) (node (node (lf 119309428007063) (lf 15436144742) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023605) (lf 14698569875) (lf 16040911023)) (node (node (lf 106113677893785) (lf 138549740404776) (lf 106113677893785) (lf 106113677893785)) (lf 95507501207548606221221916) (lf 53332555817045) (lf 8523800679))) (node (node (node (lf 1122437) (lf 3178761) (lf 1122437) (lf 1122437)) (lf 102816082665643) (lf 13624729795) (lf 130307766132901)) (node (node (lf 12013756563) (lf 12080021509) (lf 12013756563) (lf 12013756563)) (lf 3959840787) (lf 6241755205) (lf 130307900334251)) (node (node (lf 120409073885339) (lf 12483436602) (lf 120409073885339) (lf 120409073885339)) (lf 12416524441) (lf 4353854988144777674774) (lf 16040927409)) (node (node (lf 55528894275619) (lf 117660227125306) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 138553297830044) (lf 136904768684216))) (node (node (node (lf 237585) (lf 3277077) (lf 237585) (lf 237585)) (lf 7315267629) (lf 56630687883331) (lf 128108608643271)) (node (node (lf 702645114753925252) (lf 15435874309) (lf 702645114753925252) (lf 702645114753925252)) (lf 4279914871868140961812) (lf 6376005711) (lf 68726792429613)) (node (node (lf 14832378013) (lf 15704662122) (lf 14832378013) (lf 14832378013)) (lf 4501284810151336230938) (lf 66526426882133) (lf 1007733)) (node (node (lf 8412526037914533249156) (lf 136352327729216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405471) (lf 122610245099679) (lf 563017031415988284))) (node (node (node (lf 385041) (lf 3227973) (lf 385041) (lf 385041)) (lf 7449485359) (lf 14564253893) (lf 66527500754985)) (node (node (lf 14429708439) (lf 12080701492) (lf 14429708439) (lf 14429708439)) (lf 12416606375) (lf 1712209) (lf 139104127590605)) (node (node (lf 10671579287) (lf 126454038577176) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 122610379350227) (lf 1859763)) (node (node (lf 8486285992611741450374) (lf 128657222615126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356260921) (lf 436899747296051232) (lf 572024230805094462)))) (node (node (node (node (lf 1204359) (lf 17249050873) (lf 1204359) (lf 1204359)) (node (lf 101716705222793) (lf 138553766936676) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595545760) (lf 1876069)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (lf 11879702697) (lf 129206375243971) (lf 16712016041)) (node (node (lf 7969714099905612644488) (lf 16644104312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953443865) (lf 51132995510293) (lf 131407411994831)) (node (node (lf 11208532131) (lf 12080283700) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 53332555767885) (lf 545000433883349080))) (node (node (node (lf 73735) (lf 3178765) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 8338874188302428700867) (lf 1062977070778040484)) (node (node (lf 29138736029715) (lf 12885426181) (lf 29138736029715) (lf 29138736029715)) (lf 12148170915) (lf 13758980293) (lf 1071986469458690250)) (node (node (lf 120409073868947) (lf 1187924) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703129) (lf 122610110881991) (lf 17248919761)) (node (node (lf 55528894341157) (lf 126456320278586) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 69825498701911) (lf 8389615723))) (node (node (node (lf 9887797121271134814212) (lf 3277083) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11611234469) (lf 13893165251) (lf 131407143526599)) (node (node (lf 47830433718291) (lf 16643981317) (lf 47830433718291) (lf 47830433718291)) (lf 103915996995749) (lf 7449862223) (lf 15906726093)) (node (node (lf 8117414157133615939732) (lf 16912621692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 66526426882073) (lf 1007735)) (node (node (lf 56627600613411) (lf 14630469716) (lf 56627600613411) (lf 56627600613411)) (lf 17114341567) (lf 140202699579551) (lf 141304224653501))) (node (node (node (lf 1433745) (lf 3211591) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 15638143175) (lf 136904835916005)) (node (node (lf 18143619768329) (lf 12886007872) (lf 18143619768329) (lf 18143619768329)) (lf 12416508055) (lf 1712333) (lf 69826438324327)) (node (node (lf 14966579351) (lf 139648178307096) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 121510733439131) (lf 8121131109)) (node (node (lf 57727112224777) (lf 14630518874) (lf 57727112224777) (lf 57727112224777)) (lf 2398355985748246003744) (lf 6778806339) (lf 4686022498755334094910)))) (node (node (node (node (lf 1597587) (lf 1157564759124410560) (lf 1597587) (lf 1597587)) (node (lf 8560118005452542083208) (lf 138553901154406) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 4280131071041755430948)) (node (node (lf 5570207763) (lf 1106053) (lf 5570207763) (lf 5570207763)) (lf 12953460909) (lf 129207314800843) (lf 61030211084387)) (node (node (lf 7969822190145161560200) (lf 17046757502) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11511308769138242289688) (lf 4280040988602572242964) (lf 140203773452495)) (node (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 68725987057693) (lf 545000433077911608))) (node (node (node (lf 1122439) (lf 3293453) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 55531042086981) (lf 1892455)) (node (node (lf 46732801155093) (lf 14362001413) (lf 46732801155093) (lf 46732801155093)) (lf 1466515) (lf 14832771277) (lf 1071985919098699946)) (node (node (lf 2214830101) (lf 14630920282) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 122609976533143) (lf 17248886961)) (node (node (lf 125905692565667) (lf 139650460008506) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956091) (lf 52232909938767) (lf 8523833435))) (node (node (node (lf 1286277) (lf 3211569) (lf 1286277) (lf 1286277)) (lf 12685025453) (lf 15503843527) (lf 1071984270166999238)) (node (node (lf 10268893331) (lf 17046683653) (lf 10268893331) (lf 10268893331)) (lf 101716973625493) (lf 16040730831) (lf 130307900350637)) (node (node (lf 6375612447) (lf 98966247473176) (lf 6375612447) (lf 6375612447)) (lf 105015911276715) (lf 66526963769369) (lf 1007715)) (node (node (lf 127004935774371) (lf 15704342612) (lf 127004935774371) (lf 127004935774371)) (lf 12819325087) (lf 1144036915530023070) (lf 140754468831420))) (node (node (node (lf 1695879) (lf 3178833) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 15638143173) (lf 1908967)) (node (node (lf 3246879176145877778452) (lf 14362402902) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 104465954128038) (lf 5704933443) (lf 69826438291535)) (node (node (lf 53328528793625) (lf 11274977320) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860061) (lf 122610245001371) (lf 8389566549)) (node (node (lf 3837174995301750325256) (lf 136354072559706) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292766964886405152) (lf 7181459523) (lf 140203773386943)))) (node (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 58827831894059) (lf 139653681234026) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 128108474425509)) (node (node (lf 12013707411) (lf 10200743941) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 1679437) (lf 4501501008774590709802)) (node (node (lf 102815008792731) (lf 11275477032) (lf 102815008792731) (lf 102815008792731)) (lf 16711622837) (lf 52232641470535) (lf 17248936173)) (node (node (lf 15235113123) (lf 138550545711156) (lf 15235113123) (lf 15235113123)) (lf 139101174472885) (lf 139103053766813) (lf 136904835801273))) (node (node (node (lf 9739988966106397196292) (lf 3244303) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1053944578930204834) (lf 125907840311491) (lf 4353927054535982596166)) (node (node (lf 86321931657363) (lf 786437) (lf 86321931657363) (lf 86321931657363)) (lf 31339638579221) (lf 15906611405) (lf 59930565189677)) (node (node (lf 12684861595) (lf 15302008932) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 999917878962077846) (lf 1153052362329948336)) (node (node (lf 125906229469349) (lf 12885688384) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705567) (lf 69825364418639) (lf 8255135803))) (node (node (node (lf 1679517) (lf 3277119) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 127008023044291) (lf 1071983720075411622)) (node (node (lf 14429659287) (lf 10201653272) (lf 14429659287) (lf 14429659287)) (lf 828761849185206420) (lf 14966972615) (lf 15906676941)) (node (node (lf 10805829787) (lf 117657945423896) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 16711884953) (lf 811059)) (node (node (lf 11745419427) (lf 119861129461846) (lf 11745419427) (lf 11745419427)) (lf 17114325167) (lf 436900847076180048) (lf 2089087))) (node (node (node (lf 927837191354318982) (lf 3309923) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 1044953874094915720) (lf 15638257833)) (node (node (lf 88520954929301) (lf 1106016) (lf 88520954929301) (lf 88520954929301)) (lf 104465551376534) (lf 14698602707) (lf 16040943823)) (node (node (lf 53330676293657) (lf 125355600674856) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311917) (lf 999920078253801626) (lf 7852433461)) (node (node (lf 92919941079177) (lf 15435874400) (lf 92919941079177) (lf 92919941079177)) (lf 106115691389105) (lf 15369789635) (lf 1153061708313116862))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2abe3b98794955b0a7c1b982c4955712ec0314aa98bd6185a553c4f50ec52a6e2588a9a954b18c431784bd0dc2018a548c4e115212a8e11b86b695431dc43c74a9f8df61ada54cc7810fcd2a4e35d8a4695230a0c03f4a8390121fe2529c6070035291e3bc8a4686af0d5c50087af140a1ed45038a9114a62a0c54c8a9106ae28043da8a070f5e28143dd89ef127623fc4608399072e018c54f857f09122a4c4004a9f86ae28045418a990f6a281c1a7880095070d5c50087af140a1ed4503893b0f7627bc54c88ff15060f6c5444a9d85fe0bdc19580e895330d5c50087b5140e2a643dd89ef11fe24ec3858a8295332a441ab8a010f6a281c3d78a050f7627bc49d88ff15321fcc54984dd0afe0d3c3ec4a9b89661f521a9c76906a615f254cc35714021ed450387af140a2a5e40287fc952b089c1b14a9387ba0f6c03f4a9185660d5c50087af140a1eec4f7859d127623042cf8063072e1ed45038a9106be094c53a4a9186ae28043da83d9140d2a3e303876a951b18043b54a8b8e122a32540c963016e2652520ca41000d29ae056851486af0d5c5458a0694c70f742e7880086af2a04502835714c608d411b822f127623fc46087b714d627bc24c8497092229a400d807f00c604bc15d859f150d2a2e5408a0514c60d5c3558235127623fc54583dd00fe136c546c8050ff12a2e5318357150228143558a89900a1fea540c35714c608d411b822f127623fc46087ad0f62281c4f78499092e1244534801b00fe018c540812f05760f740a68360950f0d840b8857c95030d5c5318235046e24ec47f88c10f5a1ec450389ef09322a0c00d8a6d825e15f2533c3d906c10d5e46088ff14c608dc1ab8a6913de1ec4502876514ce1b343574a67918223fc531823706ae29a44f787b70dfa281a1abca63046a08bc49d88ff11820d5c5338a070f5a1edc50289ef025a04bc093807f14be294403186af0b3a138c2bd4a6786ae298c11a822f127623fc4608a6d140a1ec44f7812d025e049c5418a6714be018c2bd8a7d897e1aba536c35714c60d6c53e435794da0d5c2c189ef0f6e281c53dc3d9100129b647f893b14f60d5c2c189ef0f6e281c53383dd15091a8e2a1853914550d5e53d8a63046a08dc1178a6d13de1edc3d88a07140a2a043518357150e1fd43ec4a8794f62a1615983608d471a8c3f887d695031d9c35387d70fea0d821abc6af0f9a1fec1ab876a94db24ec47f88c10b022a0c50387ad140a29b42cf806294f7298c11a8237127623fc460835514f6281c5408a050f6227bc53485831507172c2e4807e950329ec5038a63069a29f253fc6030ed529f640286fd0ff528c65188a0294f7298c1aa8237045e24ec47f88c10f5a1edc50289ef073229de0318a6d8b3a1604534c5070a0a006a531c93b1182298c53487650ece0d945368a77140e1eb43db8a0513de0e641cb858114f316740314a7794da298c534876706ca0d9c3b2893b11fe23041ee83db14ce01fc3598a7d140a1ec44f785c90b0529b65318a690ece0d941b3893b11fe23045358a0707ba0f6c03f848b092e29da534ca63127623fc4608a69140e29fc53386b714da0d941b182b9057629e400d4a6d91fe24ec5348a0714fe299c35b86b114c6230453e8a7b140a1ec44f7849700fe0f6c536836694ff29a45038a63127623fc46083dd06c60d9c3b482b90576006c53d86b514fa28143d889ef0b96160a53ec39914a129ee49d88c10932123c53bc9ef0f6228141cc839700c529a6531893b11fe23043d687b7140a27bc534849914d60d94536c2b90576006a535c7ad140a0e645364a698d6a29441cc859f06ca1da42c04a63927623fc4608a69027e298c096812f14be29c45338a070f5a29b45028a5114d529c635886b704be12cc0314a6394d204fc49d88c113de29c43d88a6294d324ec4608a69025e048c4f787b70f62281c5028a5114eb20143eb4a69927623fc4608a5f14f604b40938a6900360ae41af8a750d621adc5288497140a01fc3d68a7694f7230447f89ef0f6e281c53d801b0572296253dca7b118223fc52f82b306be29d453c86b694f727bc3db8a0707ba2952534c93b11fe2304096812714c2126452886b7140a1eb45344a79927623fc24c849513de01fc3db8a7787b6281a53ac169127623fc460828300fe1c4c26e8a0714d61eb43db8a0513de049c5284a7193de1ec45028a6b1276230409f839700c612c45384a738dfa1ac2538c9ef0f6228143db8a0714df20143ea4a6d927623043d687b7140a27bc1cb849100c529ae49d88ff11821ad435986090c16006c097812913de1edc534ca0714cf1c54389807e94cb20f440fc04f103e20c2531ca511409206640c800694c3182424c86b494bf1824305801a94bb02e452dc007009e2064447882e94b30f641af4a5790061fe252ac2b306bd294e40287d894a31b6c36c8062949f125c2e4857a949b0ab41c4836094971dcc1624a498ece28d2523c37d0f89291622c85389487124c2174a4180d62074448883c947f20f40354799884a108435747978f321d143cb4a3d8a02140c00d4a3b83ae196a51cc0df0a7928de22c8a3583ba196a519c7710f2528c65188a2b0f2528c63b889d0945728ac517ca2d139a152c4e84a2d8aa2151c4f04a2b93b227a42a28a0294531e3c3b7877113a5289e098800900c5) (q (ReplayFast.packedGroup 6 0x19a43c84023919e217c01183010e8e2b5c44f474b866e1e8a011c85f0eb61d1c011802115be233c56e874b113f233c42f87590e8e009401087a70a862b9a3a5c8cf10be1d6c3a3874b113e008c010833715bd217e4678ad510be0c043a5889f116f157c3d2485f95aa233c591885f06021d2c44f80cd0f4e157445988bf116e1dfc3bb88a711a6200c46b8af7165d2ca62ae87a69647233c56a830115ae1d2c44f87a70a8615745b188b695c71bf45414ad5919e2b544538b2315c52c9e34387a695c7233c5948b6315c6150c5934b29919e22dc571874b113e1574593c7a715af1984343867b15ad2b8e3a5832b113d2b563a5889f066e2b5457188b30ef6230c58dc6810f452b8e56a874515c6033445988bf0eee234c40188d70b5e2bdc3f44b01866e1e9a56acad516c62b8a56ac74b113e0cdc066854315aa1e9a57bc3b516252b8e45b874b113e0cdc2ae87a715bb033456acab5039a2c6a42fc8b30ef61a1c46143c180d60f04420888b10bd2b3e0df8b16959b0edc3f448af8dca228e1d287d6912717f43b5474b8e96233c59d8893061a1dcc44c802300422b3a44cc30d1669224e3a588cf15ee1d2c4678ad5115e03344538af9079e235c3c0889911260f341e5807f05560c6417d8b3b159a0c5445181dd118e2b8c56e8afb8f021e3a579c1bf0d0a17f4365862e95c70ff45b64acd8e96233c56a88af019a229c57c83cf159a235a56ac74b119e0c4c5c44acd967629de3c087928993131c2644a3d865a2ca2455c32d15e5210e156838905b52096035882510851d2e59d80cd0e9622ac51e88a714ee0c045af4a7795c628f64558b13063e2d5c5b088af16420f3c59948ab8eb61d1c011802115aa22bc45588a7060a0b22455cad5115e2264449801d16262ad4155831f164e234c40188d70f721edc3da88ab1176232c1ca8acd092e0b7416d818f14d22bec3b5830f14be228c09780c3037629da3a5ca3d167603343a58b0116c92da61b9834696030c0401180211602229c18288af10222c8446988ab0ef20a7c5b54b01962622fc1da8b6911a6200c5804b6996d222ca580cb2f11ad1d2e59d80cd15f622bc3a588a716022c8e3bf88b296030c9459088ab053e2b923a5ca3d019a2cec3a58afb115e0c940758b008e9722fc3a5817f115e2044405832511a6235c59087890b5e22ac5c58b23114d2e2e0118aad8ef22ab25a0c7670d612c8e40588d715f22c0e1da87e8947b22dc0668a3d16452b5e4638ad7118528f62ac8a3d115e0c043d380eb0cf61a4c45183091606229a51ec89911260074182830f114e228c5898ab503b2075451e853d0a76137c0b8807e96472cec5a088bf11662e2c45780250042144c01180210b0a164446987d906d20e7c5914b41967600940108b89115e204445f8b4111a52de63c38b78971b0c7c3d34b8b8042007c0bf80fc97132cec57dc021003e2bec07e4b87872a1f6a5c2c12f06cd2e0e36f80629703199c3c84b7f873e1f625bec5a916f71e043f44b798dee1f925bbc37d07e52dd62d787ec95c7229c3ad80230e8e2b8a56bc02500462b5a5b9c6e30e852b7644c801d0cc2198c56e88c307360e741fc84ed00c61b7c3a14b718dc62d0a5b7c3cf15f12db656e878e96d70dcc1654b698eee2c625b2cb6116ca22ba5b3c5eb0c852d9618080eb1602229c5afc30916bd2d8e58c88b296030aac55a8b1307961e8c3498b010cf6231a580c893003a18dc5804b6186020c3c5afc8a316bb1a4c3d14b5b8b5e1fa2590c3c316412d660ee865896af2ad418f81cd16361e8a533c2b314cd2d562e68b538e2e1fe25a8c4590cad2b76330866315b92d3e0ee8ae8969b09fc03f4b4b8b1217825a4c6750f412d1e18f87a4899313243f24b1b8046007c58d4b458b521f925a1c6e500c52d0645985910a252c6e330869316352cfe1b483f2967b1a343d046458dde191259dc8bf0aa622ca59cc5a90fd12cde3498ae08e97008400f80fc8a371fa426787e68a27144c3a5851a966b1dcc3c94b3391ae1ee44554b3185660e3c1b04b2f8b5e1e243f44b2d8eda1e4a203c2b305f2101c1b04b2b86d20b0a594c29908252c9e3d987ad11560f6446b4b25872a0d82591c2c3114d2c8615982f8963f1e143c94b1d8b721fa258dc1f511452c66012802116292c5e345862e962b13cc28b4b1385560c7c17c4b1186da1f1a587c5c3092e160a586c6e900c52c2e33e8b0986761e8a56ecadd11852c1e38187fa960b117c2a04b03864a224c00e82ab156a2be413f8b0183ce00540c782db05be0e740634aff8ab21e8257ec5ad0fd12bee0bf88be95f30aac18c82f895ef1dc44594af58b8e1502579c29908292bc624c858295df0a6410c4aed8e061fe2575c3a100c52ba6155831b05f52b56405881115a92b9e28b88b295cb008c571c02105912b8619a87a695bf0b244534add912600740df82db0ece0ac41578631087a006a56dc5c50a812b662c487c695af17ac30c4ad591ae1eb44694ad3856e0ad400d4ad1864a1e8a166c77f05910b0e161874d05992b3e3aa82c8959b226444983d707aa01fa565c7030cb92b2640387d4958f0c943d24ac58da61f5a561c4450a412b061988abf902a1e8a55ec4590cb516de3c584fb0b6e11242904abb86322ada55cc7030e812ade1cf8414956b0aac18f82fa9567201c558c39f0fad) (ReplayFast.packedGroup 6 0x24bc2d4858500e201b402a8051127617642d38545188e252c4018c4f124631443bf8bd2988f24cc2a280cd188d314e2a48bd098a3022c0448051113a035c19580c9022d313e0668933168e252c626c547188f13cc6234c4b80aa01442b385a29893252c623c7850a45310648d8c41021d31162a48c3e988702a40994c41815a30a261fc77f17a130f6047808d0dfa1b3439f4c3b928e1a340f685ed1862185a61ac6ed0e79302635d861697db13cc288461b8d1a30244a38c3517da200c4a786bb0c352fb660481ed128e17b45f64c39811a02241948bb69813198461a860f10122ae43d189430cca302261bc585185130d62a1892f12a61e2449d85af128e1ed4047808d185216444a7880f15be1d025f6cbed0c2d30ce19482fa98631aec5f6880f129d0b46168891b0abe0b4448d8c310ab624ca618c94b05a2246c49784f30ef602b4085860f0a86023c046808911b6014c44e8c310cc219a43318c07123e250c10c818f0392030400d845308fa10c428b4c318f0a30b63078a28980716443e142d198060b44616894e985f0cd43d14c2d928e24ec3d78c2b0b2224ba615c7750f8530a627985148c37251c2f681ed129e1dd430b42d18c1e03ac1688051113a032c0638015002e0284158861b0ed5307627987628c37183433b8ab885a30b4460e861b181a1f62613c1e30cbd30960f1865a9843023c0448c20981b015402885a28c3703ac038806d00aa014444e80c7002e028404e849d0b06176430d8c0c9847161428a4c218cc211f260fc5870a2930764a985431839186e3b7878d180603ac0f689470bda185c30d86690cc610c448f894317d21582601c2d10a86251c35c86bb129e29d44a98c03183b203c409894b12561dbc60dc7811795306624e858298170edc57e4c0385a21ae44a386bb0fae253a168c9470a860b444a58c0b0d76253c60c82d905aa301c6014c1985a2252c1b480ad03da3062605c2d112960da405681ed18163066491830d0585302e3b789470bda0b6416a8c070c2d300e3b7839f12560c4c6018794980f023404486610cd2086c48f42d186d203ac307808f011a014444e8c0718161ae440787430cea032c06382d1002a005c0508c178c1a1daa605cc11181530561db8b2e98231dec4974c0b86d2301c075880f03da251c2f68c0b0cc2185a605c051113a302a607c6ef0c7d302e06582d50f45301e4a38bf3129d2fd62d787e497e71dd45f9479b89e60fbe2c8851483db2fd44a5879b1816068c603891f035a248c0f6855f123507b6495891f182a02b40d18543061e304415580cd05b60da417c83b5181e0c3c07e81ed07dd30560d18c1385560b7a605cbf51296302c18f89229823150c07b8c0f82fe24ea606c5591295302e0d68c098652247a3cdcbf512961e6c19d8331123e06b4491479b97ea252c55f81a317ea252c603891f035a248c307808d01160154029879b082a104c1cf86eb0cf62fd44a5879b011e0234038806f0e7e0f3c38d4c07811a0224347821a980b0c7c15582da8943023404484a098031dbc5fdc78318012fd62a18bf512561dbc0d18c0317f6250c600c6630f1d2fee3b78bfb18021e525fdc76f011a0224330866917f6247a601c60f0f021e0c4a9894318061e5c3308ab898071e0c4a18c0186020c4448f808d011207741084bfd8dde19025fbc31908292fd60d18bf712662ff448f81ad0cd22fd4491878112a62dbc06f891b17ff0c543cb4bfd811a02245fe878312860774190821097fb1dbc04680890f1e19845fdc21b17f30c043c94bf78ede0234044878517ea247c3c7866117ae086a5fac76f0cd21e3a5f9c7af0d761f125f8c2af0562006a5f7c675101e1e8a5f6c08f011a1ae43a14beb8f121e2c4a989430cea2ae240ec89110392fa604780890cfe116423e4be782fa2996532806a9573023c046805500a61c0c55c869f8dd61cf2250c3290435121634f869d094212125f2c08d01160c1c5e3892a962b02dc58a4be38f061e52525c307053e0dac5254ab9811e02344028ab897c313d45efc5870a2120be417804e97bb023404583010786102a5edc3690f8d2f661b987c697af0c0458f4bd58a8615642af893317a7246c5e8c4f3179f02dc28a4bcd860e1e4a5e5c3130f252f261868792903710c423e4819903620625e3c3cf08252f1605b82c6961f13fc5874bc38eaa1d145e0c0b7035a0c241644bbf8bda2ef635d8614875b1084257844287570eb402e83aa977717ac2f68a150df6286a5dcc321176f077410c4aeb87462baa5dac1e10cb52ece38381e10cb12ec619082f6975f2a6c24d4b2388c22c8a5d6c50108be195c2a087070e0a039c03f4bab8ab227825d4c4bb08852e9e3838740974b014c02a808f0dd61d0a5cfcb9b0dce1ba45cf4ba38bf618c25d0cb9b0dca1b8c5cfca7900c62e761d187d897371f543eb83a114f12e6629d846b0a812e5e0b0816d082129e62cf8a78972b1374268874097271c24276874097230f3c3fe4b8f873e0b725c5c4570cad2e263b88b1e96db0c443c84b6b8cee19625b2c1cd03e92d8e3db87e89687051c25f8b4296c30a642064b5f887a18c25abc773060e2c7a59dc1d505f52cce3dc87e896471c1432b4af78ee61e42573c6610f212b7e37687e495bb150c3cb4ad783c60bea56ac5ab0bc1235e46586bb1185227e12d806290bf))) (q (q (ReplayFast.packedGroup 6 0x1f042d34bd38cf62f4a618c54d18c130ae159876a97a72f4c5f28beb901e1e825e9c08f0112227402a8bd30c0a17ec3468beb0886345423e4beb8d1a251c02a8071163630345e9876514a632fc49387bd0b0a17ec49f894f128e30c46154bd380aa2f4c52f8c0d113a01542c2892f0d1a337455c893f17d6254c3bd8c3b178e1dac2828443184224ec52f85af125e13cc2a18ac29a0b05fc1f94a5f926634444a585591a22252c5f28c0d126613fc58d853b14be200c3fe82ed0f49297e606893309fe2c6c688894b0a72111429d889d11b6254c0728d050ed617a452f894714a634744a187a10f0e1bbc330863e9a3b34444a5880f17c934166828ad3084e160a68dc6bb0f8534663d68c909a2f1a343d34d119a222f92689cc0112853446606893309fe2c6c68985410a76344422f8ad30ed63456323864f190134466888953127624bc3c08d1518da19846434d158ab6204c4958d1112a624bc3c08c411235344e49789331a22254c3c080df1236344c4098c411255344e49d892f0aa21dc44a9878115761e4a688cb1b17ca201462a8cf5127624bc4a18d0f8f06321a686c01701463062685c0df123533f63b68cfc9a131ed43f346ad8d5a0d92683c6ad06cd340e03680511a052b4e44e88db15a5341603680510566340e15b81309a0317ec6644cff8e1a1fe267ec54319f71e0c3c74cf9913a236c5f8876a99ef0ce42054cf5900a2bb2679c08f011a1bb4377873f0d9a251a678c6630ede1e42636c08f011a01bc0388c8118da1d0a654c08d01160ed46544cef811e0234376873f18fe1b34676c9430dde251a5b1c5ad16c533ae047808d0d721aec39e86fb128d0ff61fe82da99d30ed417b4ce7855a224a672c4fb0b56152c2904ce385e21daa670c2ad0ed5337e158876a99bb1b74047808d101e1a043a14cdb8f0233662d687e499af17ec0df86730c6133561db87e6956f02340458331156d142600a80190a11334e2f68616907f20fc0354cd1876a1fba667c66d0c592aee189830d12562aec4914ccd8dba29d262ac08f011a198462a4ccb89f6148a664c2ab0ed5331e37787e4998b150c2914cc3900e2e42660c4fb0b56148a65fc017025e306265ec37d0ef21f2a65dc6fd100132e62a8879286bb1da424c8a6106ba160a65bc62d0c9610ba65ac7af0f8d32ce3d887c699631ec43e14caf8a8632b634387a09957202c046808b079e32a61928412994f1ecc5ec4b118f662c42652c68d0e81328e3d98ca186e61f2264fc9470dfa1cfa64ec76d1937153c58f4c99835a07d264bc2ad06c1325604780890cc2120a649c3c3124d32461be8c8f8ef21f1a646c08b0112037c195811499170ad43b54c89876a1fea642c3e90bc12f2e2ab8bca9907198c3c84c6798c61daa5ebc77d035a2aa258dc05500a22c6c5eb85c50b452f5e5f28b1b125e16a402a805112a624ec2d1856b17ae320c642866118ce321e2a88aa0990b1b34047808d19021bb43a187d10fca1fb43dc83b5150a249a5ebc953190613fc5eb89469907023c04687810f0e252c4a1880f0cea1e843d187431872157418f86dd123e246c4918bc3127d2f5e4a987b50d2a1f9437686ef128631fc5eb894a9903023c04687410f9a1cf263fc08f011a203c63ec6750e812f5e04680890ee215443c787930cc20c045eb893f0cc619a44a18bb7123d2f5e047808d00e201bc36e87430e7a204c38d892b0bf60c1c5eb876a98f71ed43f24c79811e022422c867b0ab2120263bc5590f4d31d62a98c6098e702dc1644c718ef631be0d682c498db1b3438d4c6b81160224634c0df06460452625c7711895317e30186ae989715543ca4c4981be0452620c7710aaa2f2a55dc08d01162aea5f2c05517a701442d34b1b80e201b42ec805500a2169c497893312762f4c58d8c410556252c3b8854512462d5c58f892b0602201c5f24c418b0a2f1e4978bc717af0aac4914bc78efe2f5258dc92f178e1dc43bf877b1296248c49f8803063e2c6a5e3cc4b0ed601b403885d30ad62f4c2d48585011a022c46d889d1882201c6248bd70bfe180400d8c5f0ac22f1c083c10b020e02aa62fc325100e02340458bc697af317c5eb8c678d1a252a5ebc92f126624ec2a2880717a61e342b08c3d127e24cc403808b01120b446338bd70219319e046808b020e2f1a631c015002e1832624c76b125e24cc49d854509e629fc2fd8a53127e0b4405580cd15721a346244c41925631044a58c6312753196218851098c724bc49985450abe246c630c17f0bc1317e047808918b63176215842508f9316e047808900e2236c02a889d08c6110c23e4c599006198433287a3123e30f419f83350c36246c05b8922988324ac49789331276151404680890f0a2d5c58f8aa112460c041888661123e086c10c81bf03ba3102529c8db113a18145294c57811602241808313022a246a62ac7410e861c0c36e8c419286198c49f4bd398ae24bc4998c411296151c3b88bd300e201b42ec8c5512562c7c046808b06022f1a62ac5470f0a1dc4045808918a9315e49789331882252c2a387850ee22f4c045808900e201b402a80510bb2169c403892b18ab2f2c48d8bf9022931460d682c898832f4c499858500e201b402a8051127617642d3880318822d1c4914c41925e151404580890efe3104627c77f188f15145e84bd39266) (ReplayFast.packedGroup 6 0x6a42ac8db003501d603a801a80e701cc00d403d807a006a01dc03b003500de01b801a80ef01dc00d40398072006a027c861009d001e4308006905b2184416406b911601aa411c88b1045214e445888290432234410484b911a212a422c88d108920ae446882a90832244439483991222152154c88f055120d644788528bf321fc2fc42a990b20aa2035c84100d5013e41c804e906720cc0274823906a013a003c823000d208641080069547182c5514cb78c0a32da5d6c013175936de3bb879a9687022c5a14c67814e319a686c5071a19312e1868c4a997f141c65f4ba190262e82549c7af152502ce3bc80b29b531de46d44d938bfa36da534c78914d12e960468ba4880f0f6420346458be619126c4c7810f21357619f8d929aaf00f46ab4d47856a3572653c33f1b1131561918d4697af1de46534b25855a2c925dac66517ad2ece4028c5496af181c5d94a9f8c0e2ed2226c54b16ad0a2604282888303180c54f40bd81060602010c0210179035601880d481a700c4069444b806a112a21cc035089900fe0128438803f007c01f44e9810e13a2020c01f008102ee01080ba9bdf1eb45234ded8d0e31da6c7c24f1b1d2ade4088ab6991b15746464c3d900a30f261cc67d18712ea60168ba888c700f423140c78052031a064c02901910a6e046829a831b022c0c64045806e01120c4c08b03112a4601e8a9081d300e407440cb8052032a0e5c02b0395062e045818a83cf00ec0f34443805a110a0e4c02b0391071601581c4838f00ac0e341c38056070a0afc08b02bd36460148d90990312bc64043ad805a0eb26f5c2b31ac137a60bf830507e5379e0a685a71bcb01841d94de3808604526f0c4970af5377e1da87e69bbb118432f4ddb96e21f5a5aec33b16b9376636687d69baf125c3574dd589c613543a04dd38e76135c3a14dd1876a37126e7c4970c061c3c3574dcd965e273267dc3c319f5372e24b84e49b9315044e64dc78f5a2a626e2c7ad0fcd370e0a385a29b83010c08b4dbf8b721f926dec5571131369e0de862e907b04ec20748318f5a36a4379806b107a22444188da70d861b040274dbb887a10ba6dcc4410c6936de36a86af095e18b26dac16b06c136ce27d89cc96871f5c5a187d89b631b3c36880629b5f08bc1af483b907601aa6d6c253047536ae2d484e70bc936a62cb83850f8d369e3e287c3070a0e0c2ca804e90fb16d43f440b381660e141634837809e21f441b4da58b72368e27d85209b4316244e74d9f8e7612e43a04d9d82ca104a6cdc6890f4d36663d687c4903b2074003486990fa21a25a0cb4106bd219e44688669b2f08d41af486590f222444324d95871e1f5a6c9c6930abe1ea26c8c09d027a03226c7c19103913636021810c9b1706640cb835e9b13010c2af81149b0f1ec42c487c29b0b0da43e24d838abe1e9a6c0c27906cd35fe11b835e9afb0ab41af4d7b8d261e9a6bcc43d0c5935de2e288009aeb13fc3b5415f82be04ec0c44cfb864233ec4ec881516b935ce34487a29ae31a4c63b4d6f8d261ea267dc32116421e3467d8a2b01be25742ab89d09ad313ec4e74cfb864235a415982f703ba27543c181d503b22c84479892f116a33ec330866313a6210c4c7889912ba035c0218d47003601fc227843d1adb13b423e4d6b889e10f423f48438642210a6b4c76f0ee6274c4c78843837e210a6b3c0631acb11043164d6386ce0d7c09f8a7097071b845c14c678152319a436c88f10d935860ee82f69abf28643c489e49abb078c17f4d5b8af6097c09f8a9b00c5356622b865a984b181c6124c4385661dac1af836507ae310a6abc3d71521355613e823a9aa71d3c3c94d518f021dc45e54d4f80be01841d44d4d82e20f8a6a5c54517d933c63c18cf09a930b7c16d8149018d351e1e680db05f135162f987629a8726c41b689c49a8300b43184d3f8be6190269ec68f185d34ee0d9862e9a73202469a4b4d80762d3269bc70b07b61fea69ac559167934ce34086349a63095c1d44d2f8efe1df44e94d2d896e1f52695c3e10b9e1ff2694c90f00fd349e0b685409a4b13ec3b14d238afa15fc216849c9a4317ac2f68a129077223c41d4d1f853e1d8a640c421093931ee014814916e131b62d58bd297cb151c5504b1b97ca297e1ae894b14be1e1458d893b18da250c68f866119ea32044a986ed0df616bc63d89469a3f0d744a5893b14be24bc68dc785190d213603580d31082222c4264c6d86ba297c28e894b1456300449f4c59853e0b125eac3d905fd2f4e3c5852086bb2f94497835d1286297c66e880f127e1dec5ea8c3d17a62fae62c8c3a97ab2f94407835d0d1a31b25e9cbe50d1a2faa5e3c8090f412a763d78d1a94d31eb45fa47cd8f5a1f0a1aecbd316362f941ae880319fd0d765e98c0d0c062f941ae8769113a236c534856d0ade1f3449385071276297c28e806d12a61e242d787b90fd20ed40f18a9c8f9b08dc35a87d306c90d766068be51a3e19ec5e98603163616143b58bd50932160c681835d0f9a2f1c3d04bd5927e24bc3bd889d00aa110c5f88923011e02245ea848297e3227446d8bf09a3f347c33d8bd30c063034028889d11b6015449785a70efe1b4c491862d0c5e06e421e8a6919f1347e5e9867b1276180c52f85851a2a253c369892f1a3b18b4279854518c9345602880551a23)) (q (ReplayFast.packedGroup 6 0x161c27985230bc2145407689570abe2eb43d24e518f1a001a474c5eb0bda2604386898290f713cc502899514ae0a7c3b185eb0bda39720a9ce4910f603bc0a987e91cbd21ee72489b71c961fa20a9ce4901de054c3f489dc82a703bc72481530fd227b20a9c0ef02a61fa44fd415382a61fa4508415382a615144be8e5b1329054e0a987e91341054e3c687e9000e281a011ce510ffa392401189b7135a269c4d289ab0a8a1e244d484f51c96161c49288e90a42148c2ef85e10fd21f94262815304de209443d8511086e13a2011c0231ce239cc73689a10f122642739c9dd0f122732736ce6d0a8639cc4f687871692357a739c7890a8a281a738c9fb0f12277a737ca110f12278a736c7531cda27b44f087870b0e357c28a80b71cd6257a736c7890f16281c50c8587185202dc4b78e6b8cf622f619587a2804703bc72480231342264c4c789951322151427a85870a4617843f480cd02ea0edc735898c81df1ee43df89fa8047392407789d312ee27444e689db121e26e401185430a9a370c4ae45ef8faa1f641d18a508047273c27d88b5125e008a077ce490bde25fc4fe8a1113c603bc4f8486d807e218c43688190bea10e2077c54509f6161c49e89010a4617843f480cd02ea054c1de83b7138204dc1928413061203bc3d182fd050e19840e681f68bdf392445e85ef131225f44bc85450b0e13d429185e10fd203340ba83b712ea39ae19284130f460bf417c82730cf639a615a81e68bdf17bc2a18e5b13c2243c2a989bb1b86257a72dc5430a9215144b1890f137e370e19e87a48bdf13d4724878d1cb6001c50288c11276243c4df80238a42148c22280cd064a0be43b38769056a0adc6f8802315d61f646e1840e80472a6c21784bd09761f52003c4f50b0e148429185df0046131473485f10bde17ac01a8c290162001a734c4f51a3d001e21c800710e1396e0d689ed126223d44f0890f0b0e26ec3f483bf077a0c9472d48bd9c9227ec4f7897b13f2277c45e8301061222dc4b048bd921e26f427981ad0a8a24dc45e893511f2148429187e90fca03341df83bd099a0c9441287a305fa21ec33081cd03e60a1c209840d02ea2bac2f2849f09d139463fe8e509ccf2654732c9930b562642731c9d1139e16ac4e64e5d93fe1c345004e519456392472f8e4b1ca227645018985141a27dc4f4899d1366243c4e3829f035a25244868e5d06020c8c639896a9ca3397c3c08e4914562fe47284e6191ba24644b1813712c1397e5118a0713da38dc68d89dc9ca328ac7258e5113b2280c4c2890d129228344fb89b313d2267448789c71cbb1e244878587035a1fa41df83bd1cb73964184813789ea161c2ef85e1099201ac42880bd026e145272cc5e102ea103c72ac36918b139467258e5114ee39544be898712ee25ec72bc587114a247c3c087e50dda1e3c33085df0bc2139c0ba8739081e0e8c5b84e558f020c2c4c78995132e394e3348c869ca329dc727ce4f06220c1c4b84e4f92ea0c2c4c64e4d86161e4a487c36b121d392e3dc87b7135139267248e4b13de16e44f04e4b8b5a16bc4ef4e49940e27b42d589fa9c8f08a43594e45940616244fb4e438b9a173c0094e4189aa137c2404e3f9c4210ac29e4e3d846e358a71dcc0113c938e623984770e7938de5088669131138d60b281889c6709f414081a09c63078432f4e2f941a2fcc50d4e2d846e36c43584e2b9b621aba714c07d09b61adc48182389c4f19dc32b4e258f661ebc4d84e2389be136c2174e21807a00e429e4e1f89be118a70ec7b10f5e27d25fec5f30f0e2ff270bce171c37287c35d8a109c3305ac0984e17943e384c50842d185a224fa5decd2117793856447887f1c2717b430a4d4180563502708c0790bb1383e015802905bd383630585d5855e1daa2e8c5d500f61742705c07700e61762704c7250e561aba703c7b30f5a26da6fcc16f01d137d66fc8df49c0b181432b4e0385ba0b8c15781c4986326ac4d189591862269a6ffc9fd0aae25926fccdf913c2153c4b148fb9bfa23ec6ff87c29c03039417c4dff8f8a0dcc4ca8589132537f63d887b3135137ee12686b09bf3152c2ab895e9bef21642c488de9beb280c4f4854d12d537ce4ca89910a9626726f8c03900760bf26dbc05f0261363e015802905c5362601e803b0cbd32c646d819705ed23fe0c888fe975b0cac4ab4b318bfa1ac4317819d11fd2aa60d68aac922f0b7c16e825b038923ee47d8cb11351244e33d87a6921f0a7c485c30318dd241e24c842e92071abc12986b691ff093c0e148fb935616244d441ab83562aa247bc605175923ce2a28db68c8b1e1c32248eb8eda362200dc8b90035239e45a88ea91c722c447348d591aa238a46fc8c111bd236e46888da91232364448488f919a223a446c8a91119222e450888a91072324441487f918a21fa439c8a510e52186456886090b322f442c48ef87862cc203fc89d00fd215644e8854806f009c01b48978056363a022c0270089007e040801e80830204020401f805e007a020c02f008101fe44b807e8027004c03f4011802201fa007c00f00fd006e47b801a91d723cc00d48e791de006a471c9130035237e47f801a91b7243c00d4891922e006a447c90b00352236473801a9117237c00d4883920e006a43fc903003521ce471801a90c323ac00d485991f6) (ReplayFast.packedGroup 6 0xedc4c683250a1b15643d2434b800e2f04502834b140627444be830b0a1a16a43c985430aaa258c5d5c97d0f22199c4ff845901be14fa286c0ef13a227bc4be8e9d13fa143418584f5140e0a7c5d582c9058e068c1b48ac51402331c4ff8ae7174610c428c4bab81de27444be830b140e02b405b89630f26150c3f483b5076e26fc19180df05fa0be40898769056a0adc73080368a1b25f414f858506161e4c28682c70dba39422b2c6fb0cad0d2e5e089d113de25f45028a07000e03bc5fc8bab1d2227f47528963016e32bc27a8515053e0b1c1b885bd0b76162c2b28939117e23f414f82c9058e06a41b4881f158a28fc50083bd043e0d2a748c97d035a2fe414f82c9121e02dc4df8dc312c52fe618083090f4a15744b14bab975627f43408e90975725f448789bf0a3a0c945d587a49783001c5e0898913ba27ec5fc875d14452fe64ee858709ea3a945e7896e9783001c0778bf91d522f02755c5930b1e207a754cbf9061632e4754475d861632e2285c75d0a161862754cbf90616276c740c7910cc219a433389d313aa17ec22c86dd0cb618b4317843d031e239c2818c0b856e1daa5e0c0ef1782276c4fc8a210b5a1fa41db8e591392370c4b64bc181de302c2d685b50b66273c45d88f9126a27dc5e089f11d0228fc41d8ea512c23aa45e780b70612164c2c7882f06de06a41614ea98b5a13dc27c88f9117620740d28c309d030ef43f386ed0dea3a044fa4ea7819a03da618c29f18612f062d6829f17822584752c55d1cb530c61848c7298170a7c07787e90fca0edc3768c0b139e27dc4de832518621e944fa855d1d0225845e089f0981703bc3f483b7077a0efc1da8c0b13b223444868949138e39644b580df06460be417e8769056a0adc01d8e610a8604da730c53d0a76117c22d85d700f2079a605c0ef0fd20edc1de83bf1816396443d85430aba398272cc58709ea2f3a605c7e50dda1fa41db892f116a26e456883250f4a150c2ae895d0612302c4eb85ef0b0a396474089d29cb31fa41da81ad1cb1302e3778c0a9d4713dc27c88189b8715746e14c0b8cea27525fcc98712ee25ec6058bf913093a862fd8e578cda2d425fcc5ad0fd20edc4ba83b50aa22fe472b4e9f81be0442605c97b12ee161c27a8c0b12ea3a7c3d2833d12aa2f3e2a98bce9d3f150c2ae8515016e255274ec30b10bd3a6e5668974928325044828a649d3305fc07d4e9586161e42749c0df0a753a360e881cf14813a2e318862d04ba070a73bc3231ceb037c17c4e5186d21f72003c0ef1c92001c72889db140a267c4f58987144a15143f483b7139239c47268a209ce31a1c5684e519ca228ac7388a23131239344d04e719ca228ac73b8e51145639240778e8d1d1639c44cd87e90fca0edc37686ef131a266436e873b0bf63a4a738c0ef1c9239445158e8d1d1639d4738897d14060c2c5184e7181de39c4663898314360c2c58f4e7181de1fa43f283b70dda39c474a85870dba1ce474bc4e70bbd3a562fd89b90dba1cec749c6590c5e0a5c0f181c29d1b19843f28e8d0dda331c7408e8f8f1e286a746c6610ce21e3c50a4e818bfa1b4c35787d50fae2a6c7444e5181de39444f689dd13f62684279829f0d0e3a2c50f8d4513da27742798a070b0e151450c87a31d022f444b74e8186020cf44e5836b0a223a3c62c4e519c9203bc74086871d16279c3f48e51076e26ea740c6871d1639240778e810a862d2474685451402331c4ff4e8d93aa331c4eb4e819d1639240778e8d1d023a463f483b715a226fa746ce8d13e93a3e21881a317453a363f48c31076e26f2740ce8b1c9203bc7408cc715a230544e24e8b8bfa1b4c3ea87d70c5a12ec744c14d0b453a0672480ef1d021fa41db8ad113853a1e27985209d0b1a043174e83867a1eaa740c4fb0a42111456f8e7f8bf619bc32b4e7d9c9e1e4a73dc66115f5399e2fd862c800f17441a180069cc70efc1de8a649cbf1d9c17c4e518fca1bbc192893713c930c63f286ef064a27cc49bc6750f4521ee3d283250656256a436c087010617920a9c5ed0ec5008e5288aeb0fad001e01183b502a6001c4d589a512e6262c4d389b50a8a21b472689b290db26a44d589a70b5626942c38cc31cba30c2003c0071cc623a44368a2b1cce39d443d85ab13d239344bc48e993fa278c2d589f090db399c43688e91cbe277a474c8e90b5639444bd48e992fa243c1e789be800f001c3df87bd139e27bc4bd899313f2277c4fa854511d2295c141871307c2107649b8013001e004442c4007883a28ac0038a0d12fe39344cb40079456001c4bb898f1cf339344ec4007800e39de4f489791c9a2642003c87b000e25c4729899c800f001c73ac97b11d339344fb4007853e13cc3b1800711d21fe2003ce4d000d39c650a8e4d130121ee4be8a031c9a265220ec41d10f639b64e989fd0a8a278a43dc54310da25dc4e889cd131e15344ae87a5067a243c4dc486d8a8621b44f085530f4a0cac4af486d8a8615142a48e5b12c5107643d89d313fa265c4f189f109e60a7c29087630b0e177c48088c3083a131428a85110162128c436487b90f6273c4e6898f13b613ec14f8a570ec617ac2f689d50e1a275a43dc87b13be264472fc9e109ea161c28a80b712be39762af8e5b86561e9243dc87b12f6264c728c90f079e26f243dc87b1ca2)))) (q (q (ReplayFast.packedGroup 6 0x2de2729ce5319de25f2770c5a90b5e39544bc4e5399de280c1858b2d11d6376e51885550cce13fc4b18ecd13fd33be2c88bd68fc70c8c67745ef8b661f8a219c83b086628fa136c5511659001e003826d1342263c4cf87b9132a25c42f7899d1ca6376c7718ee11319376e3dc87e9124622a42d485af132213fc657859f1dc62634752895702fe248c45483f306d2376a771c92311522e82770c30f12ae3a9459789909dbf1f643eb86e914f1394e49188a9076e2e844c645ef933e26544b885511ca617ba73ec17f12ad2eae33b8b508bdf248c4548997173e39f2219c82f08662072136c00704da28144e8897d053e17bc4df836b06062eac48782c713fa02dc76189629dbb17ec2fe89ff18631bbc5004bab92fa17bc4df83031462281c3dc897d0bde26fc1db87e90b520dac14f830314060b1c05b89630f2621ee2a18baa8bdf24ec4608ba084db17bc1368987144a21ec4b68c3113923b6e1db8ece98633b4c6188a209db33aac5e78eb389ee13e440e4c319d6630c276bc4310c613b562fe862e9da7154c44c4ed1832e08e243dc98710f60c2c5108301116d21ee3dc8cb9144221ec4e483b71d4a2cbc4f5487b930e32e4510887b1d6706b47388a0e90f731644c38cb910f6288261bc7b9165d2e6e066852290f70da43dc8dc313d616bc3f4833d07ca03ac1da840d081e0a1c43d8ad10206198417e81cd03e509b62f7800704da1ee43de8a1f13122e6c51188d912a6008c4e58eb3158a1b4c2fe86870faa18bc12d8a7897371ee43ae898884db09b44c4875d144630dc18183091736272a767c36b1bd13b0e2af8cac9d67243c5084cd389e627b261bc989053e30dc4b780b719a6272c735c36b058d334e4a988d9173e31445084c3793121d7472e8a22973726244a988d9173e3b0c5cd8a110d7229440d68e6b19a6287a160c2b5056e2242136c2c1186e09b44c28eb31c9d3b3606f8ec09d9716bc758426d986e0b04185830304da271a762c4ff1d7a078c2a085c31d593b062ad8ebf88b214f275bc5a90b5e3ada75ec1e308c23ab2677c8d10a8628ac27f80df19dd30de1608c37197209b275cc081010a07e2677c2f90a7a0ad415b84511be109b64a588d11741099e133826d03e530de1608cef186d10ce27b84330a2133be1608cef0b5e16a41db836b1bd23ae475dc5431456154427f8e9312d53ae61db836b1bd23ae43c9896a9d731e4c75bc9e91cab13fc6adc0df0ab614ea677c7e9076e30de65c89c68fc713242ef42c18fc633bc18183091caa3adc61b85af191a3afc75e82c11d762e6a61bceb90fc63adc1848303058230dc75d8ec4986f1f5c3ea83a11ab629e2160c309060606b41608ec51d7a1f542a28c369d6f0c241818eb70fca16bc6468ebd035a3aea646c91b191a24ca75ecebd10f53aee35c8ec31cd6185c6ad8a511a4219ec5684d5b9ab6228275bc7d70faa0e841ae8a790012002c00688a11b862fd400d4e5592b6356e2af887a99df1f8c75d8eb71ab639542d78cef053e2e8445c8dc318e6228272ace551d7332a43f44e559d7239543ec4eb99d821fa41da85850fa63ae42a28325081e3b260ba85e09d731fa41da83e51d71356e75d83431d921f8c75b8d5b1d813b1e2ac8b489ab731641b4836b1ab61f62760ce550fad3ade0d181ad1d6e3b143eb87d507420d7453c802d1a66231275bc1ad06863b1c2d485af1d923b0475b4ec980a2014c1ae83a90fb13b0636e8ec113c613fc657859f16e13ade1a187d70faa353c2cf83a90b5e16a43eb82570faa167c1ae8369035a1bb414f8343058e02dc75b86810e753ade02c89e31d6e2592763c29f0fd20edc4e08ec70f460cac4ad86dd0fae0da45e24ec78d022702762cec119de2e82760c6dd11893aee3f285af1d8a1f9c1da83b71d7632a414f8ec11d730a7c62c82c906d202dc3ec8325081a096453c88b91d72228275dc7e7076e0a7c4dd8c731d753b163f285af0b521f8c14f81ad0fce0ed47628ca9064a2b443d28ec11d8e1f641b48bc51d7b3af45cf88b90aba2282763c7d30e5a1032762c7e7076e0a7c458892b138226ec27f8caf14f21ba43eb8369178a3aea761c59f17393b063eb87d506d20e841ae82c714f202dc75fc8b91b86228275ec9651b86278a1b7c36f0352316275dc95b1d73157443d4e6b8cca2e844508e6b11913a6e2ac84829ab7167c4588b708bef13dc2fb87628fc7247c4528e9b0b5216bc4bc84ff195e29e42cf859d0686356c37687e31d6625d41b58eb71bd2255275bc4ff0aba14ec29c80dd01b204c42c184d9084e12747108a511d6b182c11686b09ab7247c4528e9b0b5216bc4bc84ff195e29e42ce8cd512ea2bac3eb82590fce0ed46ad4e9b9d363ace452891f17413ac627985229ca302e416345ef8bde1ee44ee45ef800e39442f789da9d5f05942084ead8026003c01d4ea98bf61b2c7484e9d8bf63a46336862e8bdf27744ec8977061617bc2d78e81139939860d68c589ca3001c4ed89dd12ee17bc2d78d351399356e192840c995f1f643ea8d5b0af917be45a892f0bde274c5cf8acd137117be45a892f121e2e844dc40238bde16742cf8022978329443eb434b89b63202003c0ef000e0d2c4d0898f12e226544cf8bc1133a394c4cb8c870cc2199c4cc85fb08b21b74612862f17f31f5c12d81c2978326544c985ad0fd2) (q (ReplayFast.packedGroup 6 0xedc767896d1ca616b409b89f89ca70edc5994ddb865637362af89129b870adc15a88e29acf13fc522c559148904de2d485af1dce27aa05ec0bd0af5025e09b809713b233bc50148318d9618b204bc137012e25f418588311bb6274204bc137012e0c2c62cccef12ed025e09b809704da25da04bc13704da056404b89ce981718cc47f86b49793141c6054a2d861639342a88e81145521ee33685fb0dba18ba428ca1b0bda28323f1c2b50ebb182c3b545db82d602aa05ec16b0b0101ae05e806b10a10dbe0ef82f6826f1ee40008137140a280c1b787e9076e204c4df436f92fa27441b785551c990dbe2d4897d06de3924726897d12c60c2c43d436f92c616a44be89d11c9a150c47d8a2c826f1ee4000836f0eba1fa41df83bd076e176c48e88e112f626144bb8551179204da3aec5ad12f6273c3ae89f686df1ee400087e306de1fa41db85db1ca6261a427c6d30fb5176e3dc87e9076e37343dc87e9076e1d746e1436f8bb60dbc4c28ee1113225521b7c5db109e39e418485db0bba02dc1b7808101f90dbe7698a211ace3b4c48688cf061216cc003836f1d55213e2ed884e8fc700043f18c591d6e1ee43f483b71da6370a62ccc59130a3b4c4bb4c5998b23ade6de89d898b3154c5728c591da628846b3cecf1acd316605b83090b660a7c76988cf121a001c5e78ee505911f8e3dc80010fc6261c62c87e9076e394e409897498b33b844aa47e38f72000462c87e9076e1f8c6e6c9db102626e23f1c7b90fd20edc1da87e30f721fa41db8e4d1b8728846b3c813138d31662d78c5913b627644e6830b1d0131662d48ebb109d2b9604380830bcd23ee27f8e92909f393475b896a8fc715444e387e312d5001e1df83bd147d000600080070686381c4d0884f131d06ae36381aa914f0edc598484f932a25c4427899315ca26744c989950b5a164449088e5114e0d0c3f483b5077e0ef41db898d11f61f1c6b3824b18b20ddc4ab881f0aa617bc51f4d67864a248447288a7068623ec3e3824b18b20da41bb840f081a207c1488185147e130c6d04ae595ca0c541364ae58b5a1fa41db83bd077e154449088e5026d213e4ca884f133a2b946e187e8909f213c180899512e2393c18a8d6712ae265459787e9132216a472a4d67876a255c2c887c70f860da435c840f081a061c2a8892311521e3c33086690cce265c4cc85fb052e359a598c36d1a09213e4ca884f133a2b9459887e89b43248c007801300222232598c995109e26742c887c706ee0dd43e18ae50fce26542d7899109fe16cc2da86b91242239445386ed1b4228fc40f86c50d82265c4cd86810bfa2cc43b54dc3932a16bc4c885b30b6a1644588898d0f861f1c1bb8375124223944538c59103e28fc3f38da18dda1be437a89991336180c33a8b5095cb0edc4c68325077a0efc1da85911242239445387c70f860da41ba8377081e05d4572855318b2207c51f85b30bc131663628e71132d2b961db898d0b22255c6e189910b5e15142f0484f84da2652423c54b13d91ea62c88da08003000400387a9106320c44f748359dba18ba418c9d10b1a2f5a3d4c001000e33bc4e781598b122f5a000c15900022772112c5eb0cca1862000c15913a205640038001044a25da34dc013001e0d260088872844b0d0c703822484d3004446d4225812e08941818309137225746e18dcc844b23c449688b31b521fa40fbc5b30b6a2f5c2ca836f103e09a451f409793b20c2c3c988eb0aae28ac333895d09fe3b344ea400182b200044bb40218d0618ba000c1590686001c703802100020c241db89b912ba370c4e685af076e26e449688b311e20ef41df837317ae36a43e285950d72025c40f8a3f125a22cc3f288310f51025e3638e7113a5024e3778a148043001c1a18e0702b2000418589d880030edc00080930a86008456389288043000404983b7155200842a6809681f716145eb4093925a024a059c5af10d9024e1db83b50ac600840498031005e00cc47680fb064a05d420987a3050e19840fb409386e60a7c059836f18b22b941de83bf17ae1654049834915ca02cc2ca882f107616cc41a81a51ca6089204bc9b913a627341928dec8043158c1b98c59034a0a7c163836f15ca0ef41df8bd71b521f142ca8093105e208c41a88470042025c3b183490d3608923d4c9b913ae0c943768b7913aa180c33a86570e7211ac3d4483792ba3b9c4e645f981be044a000c3bd077e0a7c1b98bd71b5216544968ae518b20dbc1638aa9034a20dc4118847109e176c4ec85570042000c04b8763000223ac33385f91ca720c43f2484f965a276208dcc5906de069452d4093853e0dbc16388230126213c08d4159800e05646778a06868f05542f04159800e0d0c7038e5319de3bac3f4829f06e605641a34eeb9dd609a63f3829f06e609a41a24eeb9dd625f447e88bf12723bb418189bf06e6146c41d8bd70f8a16642cd882f0d8e39c44fe4eed8a3620ec5eb85990b360dbc4174eeb92fa280c1858ddb940625f44758ddb0f253ba605c82ca9dcf13fc2ae8e929dcb069475940b189f202c428a4e53800e0efc1de83b71ca633bc4be89bf1dca0c244b18dc3137e0dcc1a18e071ce227f45eb85990b36278449c88bf11fa1f14363882f107626fc56886751dc627fa772c9bf12fa39c455489fc899b13342904ee38b7e) (ReplayFast.packedGroup 6 0x1e4a795c00d0016002444e88db0ee600a4013802b06160c3445288a10532086c108866105e61e3c2a18112966b00340058009055622344588b3506d60acc4304f118ee6217a787c05700b63cac5454b358016002400682ab111a22c444e88db060e1dcc14e8b35178a222a59ac00b00120034155888d11622cd446c8f25113a236c183877300ae00a401388cd1e5a006c79b810d1e1e3c440c54f378a62037457f87f89e5b00340058009113a2c7c46d48cd80ae00a401388cc9e4b00340058009113a3c4e46d8d8f8aa2230259ac00d0016002444e88db0f0234144508b350a86151c2fc801a966b00340058009113a236c3c08307166934462d688c098df2294628c29904352bfe3858f24913b3ccc006800b0012314446a880f113a31bc57f42cd835a0b32637c0090016003444e85590d0e1a4c3d288c510e606b418088b50efe0a7416480b706562282628c68d18a117e601480270bf1314644e8c51060231da628c7671a82231444e88b50efe0a74006800b001215643d38c51016e31bc4504c51916a1dfc14e800d0016002462888b50efe0a7419d88b106fa0b1a637c33d067e22c4439837d18dd31466288872944f1dfc16348cd822e044c0b0818a913b233445c889d11b22304004800b001a344446a8f130b0a22d451388c90b0a1d9c006800b0012373433d888b1a821e8c46287d10ef6363c623888c944f230445a8789144e3cb434388c50ef617ac1598f370f7222b279cc68d0f45233645c80090016003468888d51e26203c46088b509e616143b3800d00160024195888b119a1e7c6a088c50ef60aac5e7888c9e6f13cc79ac29d0ec53cce15588a89e5b23042a284f3005a009c5e984451d2e11f2466c8c1116a15142798a27005a009c006800b00121e8433d888317a6111474b847a913b0acc78980090016003468888d5113a200c02b805b1e5a1fec27188cd0e323cbe797807e9e631d9c173879f0cb52336004800b001a344446a8f13113a015c02d88cd1e5f172c2d148cd91720034004800b11061e2c7898d1111aa22744018f2d0ff6138c456829d00fe1c5446688b50f7a17cc27982ab111a1dfc3b14f2d9e260024005800d1a22235444e81711e5a0f7c03f4f2d80ae016c795c5c90b453ca633d86589e4f0f8403f489d9e4e015c02d889d0b453c9e40187fd14ae0a0c1ee8f258e1201fa513c769001a002c00485a90b5e16ac46c88591006295c3fe8283113a0f741ac8f2300fd227652b88030ffa0a0c3b4889d00b2015c02d83e100fe289c791c4dd0b053446789805700b63442790c3c910161ff2789c8c1001a002c00488b51e2623542c882ab056622345eb88ac9e3f16443e34f1d8eee3c6e2c88b109e330df43e54a5b886e10d452d4f178f661f1a789c8c111723c4c46c82b3115a1ee478b8c1511613c5e45a800b00120034155888d0efe0acc45688b91e2623643c4881115a21a4c04b4f158052009c0c280db02193c4e02c805710061f543ec82ab05660ea41e78ad10e3a1fea788c1630ff93c3e0b2818a916f0cdc45b4f0d8eda0c5458f4f0b8d8e0dfc3e54f0980be01743754f078d1a120a782c44708922902781c3a5074e018a555c7d70faa0e941d38aaa913f1f5c3ea862f029a227a2fac4f30a9217d2780c41f08c53bfe1b0825106cd3bf664b836504f636b277dc1bf0c5d3be63ba837d060606b477c409f8ed6027c15c803c9df3185c77bc75f05893bd61eb80e89de71ecc778c35713553bbe49d8011001e237a2f8c5f105421d8a674c1cd19d1159630185649ddb0c7c17b4ee1806a207c7704eeb8efe0dcc1634ee98b9a1c5c4004ee58c0a181c4474ee18996057451f4eb7902a39c2313c6270c52130274fc011002600e22ddc5bb16f139861858e609caf1bec32c4d058aaa226264cc3231d3d303e1828bc4843b08741a24b0d805e00cc64c890085131b9c58642658be6303a0fcc035006214920fac1f903ea099414448f7853e0dc4774458b8b16144241ac30b0606271a2fac0b70a2d00060008835132a17d447b8815131a2c442c8898e914f0c3c45343778b2e0ddc3e3436f856a0dba076ceb101da30a247bc5f5106a26844ca88f71d6e16bc4c8899d1a0a25c43348667132e26642fd8e570dda371a75bc8f7166534164ce8995190e263a47bc99d132a34142d485ad0b5e264c4c884ff1d6e248c4b886610cce266422c88f7184a1504072888c9a0b341475bc99d0f1e26744ca8551131d34163dc8adf12e2267433389990cd2265c2fd8661076a22a45a886591c4e37cc0f181e508a6115c6c48da1056e038417c8301165917d641a8001133e203c2fa4c599ca626322fac835133a267c00085f51026393a2fac835133a265465c898e839f17d40e78640955b393c3c84a2d876e341241ac097106a281c67789dc906b025c0008a25101e025c5128989140e28b4511413789ea144204bc001012e04dc4be880f140a20544df87b9076e1f9c18183730f8a1ae44878aad13fa068c340883483ef157c5934137826e07dc62c4da9860a2cc20fbc137012e00047708cef03ee2ccc2d785a902b220da0fbc7b906e60a7c3f48ed306123adc3dc8da9116623c40fb4ee1876e205467789b89da70c245e24837906e273a75bc92d0b22154c5724e8189fa148273cc113022a050c0c54137812e000440788151392))) (q (q (ReplayFast.packedGroup 6 0x3e2c3d18029111631b417c82fb0d2619ec7384c6d82fe02dc0158ea680533e2c3d288b50052009c2fc8c6d117204340668eca9f170034004800b1f16203c46a4f8b801600240068e0f111a22d47c188b09f0f3d3c3b08bce9e870f643fd4f3b8776299258ec7b716393c560158059118a016c3cb8c010cd223246b088a498db016c02b81030316058c17c4b3580b23004462402b801a002c004802b11cd081e27d8c6c80570c04006800b00123cec4688e0f111a00ac4458309060a22947a188e28057081c46c8f3b11a20c04006800b00122cd41da802b078622b446087b9165e006c2fcc55d0bf100ae0058009001a0c04707888d00ae00a401388b1060622947c5802a966b0c0402d82f9019a037c45c8ecb1181081e0058009001a0c0479d88d11c1e223410388b1060622943498f868057009c015868f042d081e1808f3b11a2016c1e7880b05f203341038f1501be22e47c28eb10f16232459a87fa840f0c0402d83cf05ee0be4405800b00120034707888d00ae222c18488a51f0e081c209816103113e3640587a280ff138c03f4f8b85ea04340b1818a9f1320443d14f87860220243d14f858b521ff2765c7891d95383e02d8e0e9f07164468c4f3b860201644628027005630044648f3b114a077433c82169e773e0c02c88c5001a002c004866906222a8447187811e753e0e02c88c518022324180805b001a002c0048d6105f221cc3348315154222843c280df00353e0627985249eff15ec7bec4e30d5d055e38985c9100105560aa81570fd13dee79388b89ef30dcc3e24f7790021c943fe4f7586463dc606f8b209e4f151c58f42e587be3c9a02cc02d00560b9446880590dba34ca7a5c787000139c613f81e698a305fc7a54aff8206062202cc05911b20024005800d11aa0b944688c51111a00b40158eb71a6622c435c8dee80b30b944688059005a00ac4048e710d021e8c5d183291ee20f7c1f0829b00fe2bfc6ea8a829e6f1fec14081e698a3016c014802b063e0b7a172c2e5119200ac0168671174521760e682fe85cb0034005800910ba21cc6288f370f060b927b9c77111cd3dc602d800b0ff61ff457f870b02de3dbe0f382fe9b1f20347b74c5180b60c041858d8e90bb0034005800910ba238c190868518a13dbe1e787fa9e770f3c46c485d801600240068f6f111a1dcc42e88830f060c1c3c98f3b064e222c2aa88e69e77002c004800d1ede22343b9885d11061e0c18387930a8600b4013802b1e761a1410d873309053dbe02d802900560c6c16f485d805a00ac42e44c78bce131c2744f6d872a0b827b5c7770b1a32ca7b4c80f16913d9e27a858d0a293d961bc81a905893d8e11a83669ec316446484b358e2e2cd27afc2790d613d7611a86b69eb708d41ed83669eb3163468c4f5784760d92728c77f06f639427aac5a90ff13d4e33e87a69ea31ec46484f4f86fa1de45e24f4d84fa0d9a7a5c0b701ed0b3605b82cc9e930cf42af8f47902a1a343d54f458ef21f127a1c68f18a13d06379883a9e6f00b401586610cce3cda79fc27904753cf62a18b2c9e7700b401586850c692d864098b6090bb19cc5d148238efe39622d8cbdb06c10d1e2d88346870f208c42e83869e6f2e8c4644f338b9615ea797c4f10ed53cae1c7835e9bef016c014802b073e0b826c7ce0f1151320e1e487fc877f1ee41df887c98df1dc4614435186a208e259ac71900fd22760ec83cb05f90b9645a87710f21016e006800b0012227446d8f2b00b60b9459a88d5102623044588d8f18de1e4a59acb35118131be006800b0012227446d83071e652cd63e08c8305ca016c795800d0016002444e88db102e363c59a878f060231ba6c7c00d0016002444e88db0aa2239a6a0c2350d61320e02d880d11620024005800d100a235446082e5113a236c155888d060e09b447342e580b600340058009113a236c3a787810f061e1446c88c90036201440682ab0e062354458888d05ca20042e28df719210b96004800d0016227446d878500361e0c464878111b21da43fa83df07c20bc42a0846100fd016e006800b0012227446d805b190635043c088d905ca1fea6a0cc8300b60c04795800d0016002444e88db0ece1e4459a86611a82231445a86630a8e23245d5801a9907016c180800d0016002444e88db190623643c08d8f16693cb63dc8cd49907016c1808f2b001a002c004889d11b61d9c016802b0e06220c3c18f2d0c66320c4624f2d801a002400587031106227446d87831e561d9c38e87211a8223143318795005a009c2a184829e5700340058009113a236c3b3802d00561db43b788d5118a1b743194f258ee61d8a6c7cd8f11693c3e37d8baa966b00340058009113a236c3b387930f2e1dbc3308d411189016e005800d0012239c59a8f2b11b2016c1e787fb0ffa1c2c38487231b3a01fa02dcb351e562364787805b1e493c3e006800b0012227446d878311920f3c583405b80ae016c3ea8f0f079e330c3fd870b1e5d3c9679588d91e4a2cd40058009001a0aac446889d11b6016402b8f2d0616229414c82b3079e0ec42064f2d98de00340058009113a2abc46d4f2b801a002c004889d11b61e0459a82ab1e562232628c02700563142637c00d0016002444e88db0ece009c01586611a8223143348c6e9e5700340058009113a236c3b98f2b1b1e) (ReplayFast.packedGroup 6 0x4f45264fa586320b727d1c2990e753e8634783290f4535f61ca8d7c9f3f0bec73882f89f3b1e1c6844f9b802e031a7ccc2370d693dee16f82db02923dea7c8c2ad05b63e2e1c8839300c53e16157860105be0b6c3178631029212f47bdc25f00c53dbe30086329ebf141c2e3812b0af93d1e25f814d00c53cde1cb87d69e2b1f643ea839915d53c4e48783a70fb1382e70586189e0719e40ed865883571dd40d54ef788a6196a76fc5cf07a61ff276cc8071d8b1c641e887fa9d7b204c756c2990e853a7e3b687c71d0317741f94e3d8cb238f432b4e3f8cee1bec2b286591c7b114c0f1803c9c5b15147104e2b814a37e2445c91b0022004c007888a9c4305f42c985e09c1f1da417b82fb02da03a2705c7491ded2aae16f80a11611106620c8e80801300245554df780123c0a6f8c0091d3d0a260048288978300245e0489f8012227a04fc009013d32be0048cae9b7f002476f40238012008a6d8c0091d7936ae0048eac9b1300247624d63801238b26a4c0091c7901d600480749a2300247054c6d801238aa039c00900e500e6004803898a700246f84077801201da01dc009007531460048e20807b002401e4ba1801236225cfc0091c7d2d0e0048b42970700245c14b718012358a59ac0091b612c260048d4895d700245b84acb80122e7a552c00915d529e60048ba094ef002453c4a7180122a92031c00900c529460048a70921f00245284829816e05fc00e802d01fa3b64414804091b305340a0836291a31edc6df48c9895e126a1a8c25106a1231609f813091831fdc2a048b9849e08e245ac009007600e418c82ab05f522c61cf81470fb122b60a381889153050409948a586021e5a450c009007600e455a45f985ba0b8419a81c484cf16bc2ef405983a2099c3204057888211f2015c321078637aa014c009007600e414e829f17aa218200ec1a705420b22006c3cf00170c8417e4009803a00340058009115a3c4c456801d1182003400580090aa61514450801b065617e200ec059118a00340058009005600a400e88a106560c9c02b489b8c061c446a0401d805200ac02c88c5001a002c004801d11520c7c18d805686f31c343fd401d80120034005801d11cd0b960b380e8835f19e45ac401d80b22314014802b001a002c004801d11c60c94190805791b621cc013c6690f2d007605b8059118a00ac016802b016e009c02b8059118a1df400e851680af016446281ad0efa1d84164401d805602dc02c88c5004e06b43be8437086a0b2402c88c50efa226c00e876105ca145441785931181009e02c88c50efa2294006800b001200a419488db004e23240ee802b0f2e3c9c3c9866100361e0422c8acb11b1009e0148059118a00340058009004e0ca453b402d86f206bc1614027801a002c0048059118a29dc02b88b9115a13cc460878b001a002c0048b09116200a418f832b111a222c0bf88b5004e16442d788d511b231b44018f84804f00a401680270a42179422284e708f61e7c23e48b580ae22e40068009001600a4195888b115a0c7c44688c100b223143bd8c46915b0034005800911cd22562c28c9080af230402b84ff001a002c0048b09116200a4015802d004e314c4468b3511a20cac44588b502fe31442ac853b1b563c1a42cc77d121d015e006800b001221cc02b88ad161222c444a8059118a1df442c489598a622a242cc059121e231202bc009001a002c42c8057076a0f6446c87b70f0e34443f4405b8f061e4a02bc00900ae18dc44a8133001a002c629805b1119314e004800d001600a402c88c5063e29da02dc00d00160024439802900560164462805b035a314c195888b116a02dc161836906c1314e02c88c5001a002c0048a76961301644628029001a002c004832514ef300446d489580b6002c03c80e71edd01fe07382fe805300a4006800b001201fc46c83cf112a3e64005805b079e0bdc4058f8d0cf63cda44ac02900fe236444a88d10d2620245844895805201fc46c83cf1e291e967af81e680ff0164462807f0eea00a4015800d001600243d28f4911291e96006800b0012222c02c88c500fe1dd4014800d001600243d288d11c1e3d1c4468559116a230445c859118a51e9603f8059118a1dd47c8407f805200ac02c88c5001a002c00488d51bee22343be807f11b21e947c4889594ee236a3d2c02900fe236402c88c5001600240068df7111a1df47c588d10cf61a4c40888830f4a1e1c2ac855f000222544308f7b164101fe02d83cf198601fc0b782f880ff016c1e78cc3100e0bdc3fd828100fd3e5e11c86b09ebf0a047af4f93881e1cdc2054f8f89f63e5a7bdc00b001203a403c867503cd225602d800905ee0bec1e680e885cb225400e82a305422062014c00b0012003401488db1ef63c540058009001a00a446d8059118a22d43bd802b05ca3e4a7bdcf8f001a002c004802911b6016446288b50ef600ac016802709da11f422a8f7a9f333c5446d4f978b72148a628c00d0016002406680df18a2222a7cac17f01ed3e4e53b88d89f2300ac53b4f8f801a002c004802911b63e2e01588cd8cc21e5a014c8c1005222842af88cc9d4f16446a54029805223640058009001a383c44688b5116200ac02d80b702fe31b475382f89f0f16447c34c6d876a0f6476788ac8053002c004800d1c1e223445a88b100b6)) (q (ReplayFast.packedGroup 6 0x3fba2bcc2b31276016c037806d00e216bc53487e5129e1edc3da841d128e3f7c11b83670af21b3435a4f87860a3e1a7f7ccd908392dd649d8fef16e93fce7c18da09fe30aac7764fed80b601bc03680710f723fb27f7c05b00de01b403887e71e5a3fb63db8927083a3fae27f8c2a85a324ec3c8878f0a86152c1684ceb8cea33aa765c5451d953fa60c781c49fcf0c4442f4fe580de01b403882b30556249c6d0877d000133ce4078cf290bf1dbc42f4fe3883a3f863b58fdf8a0e141442a4fdd811a022410d818f04313f6e10d8219031e07227ecc5030ed53f5e36687d496eb2dd44994fd58eda1e3a7e9c313163d3f463f4815b0a453f3e3bb83811f9b166c3e34fcb8f5a1fa208bc08b0112014408b8115013603227e3c32b0f4d39a617c8e6905f93ef63bb8bec98fb023c046870318f93cf633787a29e2f03345894d15832e0d9a689c5050ed5343e1ec82f89a1702dc1614d0381a2170429144cf86423582266c4cf099929b62838a6c99fb141c28280c710aa32560dc82e098af016c2be876b055a340a58dc7b306da1f12529c4990af528d63398a348d3f108c3b5447b96b2247a168cc570626342c499405b85a232544a1805500b63eec04780890906191c23d42d180b632544a1860305a224bc49f808b011201bc03680711a1e246c67e8a53021a1a7c3aa8327063a247c6d08b1b18e11a7e2a18d0f1236016c64a89430c060b4467e893f0d3e252c3b7879294a732544a180d714a533f664a894319fa294a687cc951286015402d8fbb0d3e023c04480eb0ac2116433b847c99db0b7c04d8b08992b24bc34f894b192a154449d4c9580b624fc34f8be99802252a5d9c81316fd1886060810c84130bfc10482f880b71a7c4a5805b0ee224ba02dc6830d3e252c2fd89430f0617a4047808d0112016c3c78543090612043108445186a18fa02dc5fb0bfa016c4a7869f1296023c046806f00e22ecc36e8fbc80b7345402d452f825e0d9202dc69f129624ec02d81ed8aa224ba02dc92f00b602b4297869f12961db43b2806f00da01c402a81ed0bfa17fc24e857b1ece10720f6c1ed1276164402d80ad0d3e252c3b680551f76325428a87531451016e49d869f12961db43b3892f0b22016c48d8be906020c34189892312560b741c483691e2e249a5f4c92f0d3e252c3b68be91e4e24ca5f4c69f129614bc0f6893b0eca24bc2a8853b165a1e0c4a180e514a5016e04581ed127624bc34f894b0aa21db40448117021e0c0406b8a5300b6250a0f6c52f0eca01bc036807100aa150c0f685fd0bfe12742bd841d17d224bc48d85ff0c02215434f894b0bf6250c3c1876d19da1e4c67ec08b01120c0406b810c99db1a7c4a5876d015a3d9a5f4c1ed0d3e252c046808917d207b434f894b0bf6250c3c18f3c97d30c0418683151246247c356c1bf0d16086a0f6c5430d3e252c49f81ed0c06344a0f6c7c10d5a24fc34f894b0eda17a44a381ed18111ab649f869f1296023c046808900a6198433186691286247c30186071a1e3f2c5d2873d0ca2086410a81c9065a205a297c69f12961db42f4806d00e2015435689530f5a14bc676893f19fa180c4a381ed0d76185c334891f0bb23eec5f44cfd8d3e252c35689530f5a14bc2a18ced1a2624fa676c69f1296254c3c085a90fca17ec2fe8cec8a5f33f4356808f011a01bc0388fc7127e17ec341852f1f793f1e49d8cfd0d3e252c35689530f021f0402980550c1e1bac59e869f1296023c04680890cc2198c39e84810c9e250a67ec6ad12a624ec30189430bfa24fc34f894b0cc61e0459ecc87125d1ab63e0805300aa2cf435c8fcb0a5e1bac3048cfd1f9a3f1c3564fcd811e0224038805508c63eec23d4cfd967a1f047e589430a5e1a7c4a5893f0cc633f2297c08f011217fc341862108fa120c2978e1e9f97014c02a86030bf61baa687c6030bf62ae259ecb3d0cee250c330893b125e1a7c687894a9f9321e42744fc780de01b403885c5083a162449d46ad8c12182c42a869f12961db43b3876500de01b403887c30f961ec43d98369083a249c09786ad0b01308607985e0967b023c046873d0fe21d0a34fc08f011201c459e869f127e17ec2fe85ff0ab21a1c231847d0c4230827e2c58d0f853f0e3bb8c0298ff1bbc5344c21811e023403780710e7a1d0c404871a8d3f1a7c3078b3d011e022402a8fbb0ab21a347e2469f9f8619843078b3d011e022402a8fbb0d3e15647e2469f8cc2183c301869f0c9e308234fc08f011a014c02a8c7f0d3d3f1662d842b08f93f0e59e8603125e1dec61d4fc18faa253a7dfc55f01952cf659e892e977b1dd45de4fbd8e361cf259ec08f0112015459e8f071f7710942214b3d967a1ddc66eccdd129d2cf62fe85fb167a023c046806f00e2203c4048681129e254c38d873d12761ae47dcc5910f993ede0978580993f023c04686b90d76327a5f5cfb7128634e44998cdd127e1dec5f54fb78e0631fa7dac41307920ec2649c29f19252c6e02986070bf60af40e4860300de08ec58d893f06d202340448fb5129e1f643ed880f10262014395894b1256254c3c083071e22247c0ee82149f6b1d9c1b4837d06e624ac49383c306bd3ece046808903ba0c9c10c4fb18902120c7d7c41f08853eb6550892e9f57120478084829f531b5421f86af09c210ba7d3c3c31f4a) (ReplayFast.packedGroup 6 0x161c7f14c7385721daa5f3c17917cd316e1cf8c5790261f5a61ec5ad0b12177a61dc3071aa6324261cc93b00de01b403885a90b5610747ef8c56980f1dcc7264c0385660f6417b45278b5e149a5eec2ab01be0c7417d4bd181be0c8c7344abb80aa24fc35c86dd15752ee63bf8c7296d70aac5848ced002a3e7a55dc10f129d254e3bb8fb88f971a04560410f957624ec0878c39125e1ddc2c8805100aa24fc02d806f00da01c43e18d870f961d3c20e836912a62dac4a5833719fa1daa5b5c26d1275254e02a893f00b6254a55dc93b021e30e449787770b22015449f805b00de01b403883011b0e1f2c20e836912a70b6c0dc8fe0821f24bc3bb893b0b2201bc03680711b42043c5b58bb9060224bc3bb893b0b221f043e6895310162aea5dcc07100de01b46d0894b060e24ac49d892f0eee16445eb87cb124e0da45ee479f80aa24fc04680890ce62ee2087c10f0e9e24bc3bb8c031275043e497893b021e154c2a28c071265043e61e89271876252c038806f00da368461c892f0eee24ec2c8805b18b624cc5e88c291a96246c0568431021e1dac499892f0f8224ec045808900a601447ef832b021a0334765895319560f641d98d8b05ed043e4998055127e24ec02d808b011201bc0368071083a3304066810d021e0cfc3cf8e8b0a121daa62dc07100de01b46d08c39125e1ddc49d859100b6301c7978bce980f30ec4a5807100de01b46d0892f0eee24ec2c8891b0aba301c08b4c3d80e201bc0368da1125e1ddc49d8591194530ee497893b0eee16443e1893b125e1d3c1364b3d8f662cf261cc92f0eee24ec2c887c30f660acc4934c118b662de259ec7791ef128de19f87a6928f1db43e148b78566224a452ca6912a50b4640a8e8280ab22941688953101228dc4a788a5167a01c4037806d116e36844a38c1100aa246c49d892f022e1644603c33d16d73c644954a37914a0b444a98a37128630f4608805512362dac48f86651876396a5b5c8a500aa357448d48b7914a015445b891a928f22941ae86b916d6251c7e04b6b914a0b444048952967b015448d855f114b252c0f68b6b114a015448d894b167a1e1449980df011602242ad811497d7152c6604be98322071259ecb6b12962cf449d4ba5846e1ac25b5c94b00aa246c33086630cd2250c7d9891e95b713fc56d4abb811a022c02980511f6a105255cc1d505ed297e00a80c8928f0b4464f895292470f243fd4055927624bc2a982d112a6248c40280551286251c4a58abb0cc61dec5f1494785a2254c61e8beb0d1a2f1a491c2d112a6248c404868d05a2254c307808f011a1d0437e8ba4924724bc49d855300aa2fa44a144a19f3e0054250461b8aae300202ac67700a912860c78b08813f140c280885480ab027c168895301d6183c3818054813f30e41688953013e1c3430d80ad128e248c30784a103c60aac18f8916813f251c4918c390cf60b444a9805b0cae114c5f886590c1e014c0288cab03c638f418f81c5122e1e8c16d80a1013e200c1d7494785a2254c4a38a371295251e1688953128e1c34075860f0f1a19dc02ac05b011e022402a865716a2114c2b084430905251e49780b705a2254c30789470c36252c52f891f0cfe2ae230dc92f0ef6183c047808900aa31e433d89330c363ec252fc92f0ef619a40d685ed05a2254c047808d0c2e1ae438186770e7928de4048c7c8af30f3c5d844a180b60b444a9847b8e062daa168c07100de01b423d8da10af2252c3c0893b1b7a246c59e847b0af2252c168892b0c1e014c3308669123e0ce47ee8c0688f724bc51b894f127615e44a585510f021dbc23d86ed14d224cc250878e88f715e44a587810ede1e3c600847b128528de168892b0c1e297c5d94579925e24ec3bd8579128628dc4a78ceb1f7128de2bc894305a224ac4088b0b123e01c4037806d156e36843bd87df011a022c1928413082a324c1b4838f124e00043c48c71061232322bcc2d112560c94168892b146e253c4088ca90af21e1c046808b082a0e3c49387b90fcd311e3328b74946f15e43c382d11256205419287ad011a022c6ef84128af30b44495808f011a1bb440a8ca485a315e449982d10c1e023c04480550ab21a347838faf090115e649d8f01123605fc3c485af0af20b4451b86ed0fbe016c037806d00e224bc3bd8fef1fca316c18f8da1188e16442c3894f083a33cc4a1876b0cf6141c71e4fef927630e44a18cf3129e16442f04c5b925e3c043c4851d0af20b4451b86ed0fbe183c7f28fef00da1a3462d8017003203a47cf4fef89e61e2449d85af00b619ec56186569e0315e41688a370dda3c044a1893b00b619d432b8445125e1e242d78e869e030b4428e808f011201c431b855f0d1a3c1c7808480946f24ec51b8545125d28de49d8c8d0aa624ba168c94b0ede1e0451b82d112852ede123824b07ed0b4633182d0946f252c3c0876f0af21bb423d82d083db07b449d447b80b61984334847a894319843078053176e28dc4a58fef1286199448f832909423f767ee81c89fdf28dc63c894a946f198402d86690cc6247c51b8942976f198404680891fde252c3348663123e250c18d8bb69fdf19847f6c31f18ed15e62bc87810f0e1e244a5894318f224ca5bac5eb0c8115e65ba83b7124e0ed4159805b0ed624ec037806d00e215e44998fed09fe))))) (q (q (q (ReplayFast.packedGroup 6 0x9f411c4fef87c23f960288011001e004c4304fe38d5e1acc3058fe184f608e2789c0511e261f527efc14b05b93f76028881100453f0602886dd1aca227a7daca69133d35be19d88151add176e3b3876502de176a7d9c4d9084e126a7d8c019092a08ea7d7c67d0cb12af633f8abc9f5b039417f4fa9836638ca7cec2bb057222327ccc01701d13e5638c88009f1f198c2a88afa9c53059c7144f798ce219627b3c12706c93d9633189989e9f078c03b4f2f8dde266a646c69119193c9e1f083df1b413c6638487f89e230a2c39f4f0d87a60f446d040e381c601ca785c16d0155083e028820f00893c1e000898a9e0b07645d840ed81da1782781c4f30a8a1482780c1d7042d3bae0f286589dcb164449f4ed384b60d7a768c7ad16053aee588898c9d1b16343e64e838f5a1f92730c4b1093939364d681ad12e538fe2c1857b028204c2718c05d0b4d38a605181309c0301443fe8ca50ff136ae028800f1be11ea63d489d10b1a27ba6a9c3ad0b0615ec0a08d1d8976169a681c1d905ed33f605b83051f2906360c5818d0286010c0894cf982920eca679c32906ce065c0f34ceb87be331a66ec5cd0e261fe2663c7150ff532ae02880110026003c46a4ca988fe120425a8442994b05b45484c9f8b0e2962649c04304353236021821898fb0a0402dc05100b531be02885cf1c8600440078c6b807600e417f42cd86120b3204bc2bd012d2e7e3c38b9e890f18242434bbd8efe3e1a34ac695177909963c3826498870adc70045a580a204f403145a18b42017c2d24c3b8f0a2cb261cc0351e09303614f8eea81db152407640978fbe025a5e7c5531d752e7e3da8cc69717155c6304b8980663a32243c4871f512d363b78e608beb1dfc2fa494186163c42035c08300d5231e4638940963f1e246814b1d860a3d3a569c3031ec917c63be85f086ef1ecc1bb4abb8eea3c2a55bc54f1e19142e3bd850a94b31dfc5e7494f8efe3b4a4a5c4e31c51250e3b28b9e835719940d5493f8eea2a7249dc6031c7d24ce3778f9c925f1c1c781492b8a8e31ba493c7891639247e3bb8f6692371e247c7490b8ee23c9a00ec77d003916ee3db85ba81631dfc05848b98c0e38c2452c60b1f312276190889c90ab0acc52c479f84f23b421a8c19d06a11ab60c888b88c43180c77244d388fe134c24142e580a200440078013110507b61818aa8821f0df43aa87451215027e0288011001e004c471408d97160222045c0a305c90226028800f002600445d04071930a077450a406f86560c9c4bc8785130901b60288b4c80b700446d5405593b6289476589ea80a3015449f868300a1014e0e1863280a3022c038806f00da02246d08051060e0c144a581ed1235014602a893f00a2252c0468cdc80a324bc49d807100de01b40448da10ee6154402887550f250146038806f00da02246d08773021e0b14045807100de01b40448da106d6249c1598369013e016c0288053032218846218d751265014e045807100de01b40448da106d6249c159805b011a253c3b5836900aa24fc02980511fbe3034621884f04751886038806f00da02246d0893b089a022a087c055127e016c0d18c38813f01c4037806d0112368402a893f00b618c4497877f1276022c21e8ad30aa2113404f408d821e1ae4497805b00aa24fc31781a3011a246c49d859100e201bc03680891b421de404581ed1296154461d41ed80aa24fc08bc32b03ed0236045807100de01b40448da106fa0c14685408b8116252c49583250119023e1c787d8811b015449f808b12961a1c495808d1f12253a046c055127e37b4499868718f9022e4978055127e022c48f868b125602340f6894e811b043c35c893b0aa2015449f868b00e201bc03680891b42023c046862106020c3448d81170ab624cc3a1873d101a1bb44524621965a1e0c3cf89428117022c310894f1276043c35c892f0aa202240f48055127e016c029862f0386063c038806f00da02246d0830b0ee6393458f87831266327c4a14621811607b4495435d8aa21e5a0f6c08f011a2aec409874281170154341893e81132e241ae894b0d5a247c04483111255022602a893f011206e40458c6a8113022402a893f10aa10f4649808b8cc20d744a586ad123e2adc499878503da3eb2044c35d12962e24356891f062a246c180808b0112035c3104c6b80aa24fc02d8c39957618ba356cb890602015449f808d01121ab255bc35d12962e2418a891b0ab631aa1aecb890602015449f86871bda24cc1ae892b156e32321aec1ed06b92e2602a893f187224ac5c48ab70d0e0cc44a78ded18fa24ca5c4c1ed129623345c44bf186320f3c17b4b89929607b45f88b891265323663e894e97e3015449f805b191a10f45f8876b191a10c4497877103da24ec037806d00e213c427f8bdf0839323602d808f0112323264fc05b1579324e02a893f00b62aec3164c8d890611f4295845119f131f663e892e83db01540f6893e9873015449f8c3903db150c0f6894b063e2c9a61cc35d129623341ae894b125e1dc41558c39013f24cc3c9805b0f06250c22c876b184a027a61cc35d12962e265c4892e86bb0aac02a893f12760d7418f892f1bda07dc499891b02fe31e461c4c7d80aa24fc49d805b021e1ddc2c886b91a3931e600a81b9161130e649d805b00de01b40388c390bc2) (q (ReplayFast.packedGroup 6 0x425c53d50a381ca0aac18c8a4d07120bdc0af835f1b16102c13c824d007237c411d8e432129427e59f908b17be039431382ab0f06427c4e1831905ee203484b87ff0b9a36ac139840d082642861ce8188a13f1e0c84589ff17be039459f8783212e35dc4f989af0e8a1fec4028a17213b0db456c4b3f8f06422c3138967019a0aac1da83cf05da27fc4e1817f0626155c59f82dd015a03da59fc9c306262cfa84dcb31142d42660a580c6a12f1c2c3848df0a12b1c4c400509385560c6c681508b97be039483d908b211a197c230853720a236aa848c7450e9e423e3d487c6a11b181c3028038a1172f7c07282f503ca3ba46f850899612031c839c05d03892f7e3c1878513ca41ec5ef866120e6278c2fd90858cb241e60f2808ca0e70aac334897906360774813907d1b552f7e839862701d2029404d80150f0a1e0c4f2907b05562f7c1ef82ed05ea36ac68084df20f12f7e313878512be2f7c4dd90730f06279483d8a8913d642144f050879622269a842c5a91716420e2c889cc97bf189c3c2878313ca257c155878d17bd41ce31380e9013600543c2878320e627925efc3cf099e25e418a8bdea0e7414483984571b5541ce83d82ab20e617ec40082ed05ea41e648b90758cfe1972839d07b20a20aac32f904505de077448b4bdf9bea1e5a313c2ab063a2f7c839907520f2036c83d907d1be2189c03b81e30c0e420622b865ea0ff06e416f4627a0f2036c83982ab063a2f7c83a907d1be241ec06f860508ba189c32f80ad05ea20043c289cd0f1a1d4c3a285c913c228ac60f89dea0fb07941ef82f68c4f41d43028bdf20f2036c83d865f03ba189a83dc7170e3236aa313d0750c0a41e45ef865f05ea200418e8bdf20ea41e406d80df1c0a181432f81e520e637c483d85c909b613541558b8f0032168416f82dd122e189c1cd507b8cc21e144bc89bb06221e345158796a0f32f7c83a82ab063a0bec17c83e120e6078c01d806d0c0a1c5c22e8e26a0ef390c2808540a0eb41cc18e82ab0f061e144f28bdd13aa41d4280803b031e0b7c05687830f0a279427f89f30f061d4c3a289ff0aa2307a83ac7830f0a27945ef831d055639d41f083df05ca17346ad507397be0c7415587830f0a005406b80c116de0bec17c83e120ea27947cf8503015641cc0ff82dea0eb0c7415580d705f60be45ef83e100da0f7c060801503ba1c5c83a8765208a245a83ac0c101ae0aac18e82fb03ba00541558d01122d41ce086813b03152f7e18e82ab0f061e043c289ed143239d45ee81e317be41cc01d4bdf8f021e0c50c81e50f0a27b406f87530e8a181422f85010a7a15044ee854302e2281c0368d891c4627ec2188bdea0e7140c7664cd7943226244d08cd7142141c627987890ec541be35986af033e08e27a0c6f51e8141b61918b20a0d334dc3fd87091b551f4e3e99068a0d7031416e506985ba0314575506783ba0bea1f3c7710f5a16443e3890b07ce2cba832cc8713f91cde39b872b04c10e6e1ce839b00c5418e2be857b024e124403150618eca1adc481879ea0bf14142838882a0bb15444ea505b902a34d282cc32b065201126d7c3971b5d415e18d82ab1ef541563de87bb1351414e70781d5007541461ef8f94a09f1f643ea904d8dc637da516c3691459412e3df8afc846708cc00850498e321fea823c38d0716018a822c6710119410e3ed904187320e5c031503f8fb21f541cc8288a07b201478a503b87b2300c40082ff064e37e281cc7650e2e200426f865ea06f0f0c17b503592f20c444dd503386021e42818c7750ef2265a7f0c35b1fc140be37f8701001d40b681686090c1621ca816c6af0d6a09f437f834895b3158c6fe8ad8a05740ac4bf8667141140ae3318669130140a65078669130d3d1e501858713ed01460288f469ef701447bd4f9180a23e4278ac0511e293e160288f84801301440044df780a237da6f8c0511be10a260288288978301445e0489f80a2227a657c051195d36fe0288dbe804701440114db180a236c26c4c0511b11358e0288d629a9301446a44c6d80a231b2008c0510021003e028800e802701440094e4380a2390a5c1c0511705355e0288d5696e301445b84b3580a22cd263dc05118f52bae0288aea959701445654aa580a22a9253cc05114f129de0288a7694e30144538404580a20112548c0511521018e028806294a30144528490f80a2243a454c36506be05a44544b818f062e02813c6770e0a409622b865ca047014402d800f0026004401e865c98930c9c62450218d9a1aca604c5ed1811407e12d81c8a03b0d9c80dc13f026540661938e74a02f01446fb87d704ba0b82134c051002609a2057c779015e0b1a694c0510b92172c6944ad3903a207c1508ad2a02b1fec63e82fea02701440df8efb0c6212f47bd4f8b80a23e2a808c25b201f05341d7500d84be0974171500b818a0cbc70150098c0a181c439500780a219ec23e84790abe011234dc0510ff61fe45aa817107be1a6a802c051121e1ac21a4c05100260d22801c0511bee1b746b24ca580a20bec32d8ca50cb1400626e8fff89fe160c56d857b1ffb05047144db582e236d27fdc6610cd2199c5078a170bf61c0c5a84ff99fee141c28288d50f5a22427fbcff7144a1ec44fd4ff78f5a1edc4fc4d5193a628344e08a111aa225927fac6b50d5e) (ReplayFast.packedGroup 6 0x25bc2a1878113ba33f450348cd8c4e1e044d0878314321e144f68541119a28442ad896f13ba43045e18988a18319fc86050bda15242f2860c1dd184a197452490bd05fd23363c2878113da1e0c50c8ecd1199429e63e865a919b1e043c18a190f0a27b42a0862705e61e344664a358bf628d2466c5fb0cda196c612865703ba42f41a08c43218a2242179c6270f021e0c50c878513da432485381e505e623348668b2300b63154073896f0a82171c50389fb13421d4c86050cd8f021e0c33b8a18a183327c4ee48cd8c4e1e044d087831432429c0ee89890616078c864878513da18142fd88911c6e039456e42f38f021e0c50c90a703ba26240f190c90c4e26843c289ed0ece0b04179853d0a86430418588cca1831e048608e37218b10f474550c18f0243144d050a7a192189c3c089a10f0628643c289ed214e1d9c15a865b0cbe198433c87050e0e262485d830b01ce2b7656e853ca14f43243c0878314321e144f690cb219a433c85d83cb0e0e430485382fea19f1e043c1902714314336303865f0e0a1c1c00850cb81ce0f3417f50af88c20f341e590aea1931e043c289ed0f06116450c50c783ba2af2862c98906161e5a861c45f0cbd430615b81e507963eb2856c32120cd42961e1836097ff07741908679167f32942674a6397862842329c2750e7d189e3c187810f0a298c4f68a1908b21e04531878513da42b47ec86530f062864313896f05561d4c3a28bff167e22440728fad0a7a2be40f285431396281c4ee90a5001e05ac2e380ab13f602b460f50a58b52170c85289faa157050c0c44b3f8ca61e045318b3f02de1e0c50c86050c4e25bc5ff908b13120c545038557217e004c0f2865b0ce242aa85fc7810f062864302878513da138c5d54b3f8f021e0c5318a190f0a27b48568fd917fe422c4c486530b52189c4b782ab05fe14f457c81e51396281c59f8e0509c6004c2e389fb214a277259fcb3f12dd2ffe3c0862714c625bc3c289ed0ca605c485f8a070aae0bd43c18a1903ca36244fd81dd05d642b485e82ab0ea61d145ff86570bf6245c0568c1f13b92ffe3c0896f140e155c5ff8988a17f1e045318653215a42f43c18a190cee197285ec17109c60a0c85dc00f00262242856c78114c61e144f687831432116433b8c24a153138c0b882830021194e3c0878314c628643c289ed08b2194c3c0878314c628643c289ed0c4e25bc85a90ad13960c4c85488910c0a14042a0853905ea150c85cc8cd0cb542a63c0862714c625bc85689cb06261e0c50c878513da309433090a9216f2b7429f50a98f021e0c5318a190ca61e144f6816d215142b6531878105561e144f687831432194c18c83cd215942d607285030a8142ce17682dca1630f3403682ab06320f2c6d582faa15f00447a750ada152150417d85030a02078c44850a981ca0bd484890a7a11a197a329c7810f06298c50c878513da189c4b782ab0ca6429c072908d21521daa855d08b1c6e1e5a854c0e52116262418a850113ba22442aa88cd1849429e6a385411fb3140c28088908ca70aac22f90a705fe351c3298fd91121429e15580e50a6a42343b5509d8e221c3c6d550918e0a1c1c6d54bff8cc22ffa59fc661167d2d2e3a0873904b20a6a59fc54317fd298e1558783167e0f845a580e70b9e2dbc17f8a63138620047fdc5cf01ce0f8403c8d470caa41dc2a0850300e5298e59f83e11696173c54b82ab01ce0be418d87830e8a3fec4c089870e06298c6bb897312f60db456c897c9ff72cfc5a580e70b9e1e0c7fd85430a7e116482ed05d13fd3fee59f83e11696173c3c190911ff6426c4ff5091967e0f845a585cf152e0aac07382f906360bfc03c878314f61c0c0f38a171b16065c1b48367025a42427fdcb3f07c22d2c2e787831ff6426c4d74ffb8f062cfc03c83e116960aac07382ff05f20c6c8538ffb2139429e27f8d770e06079c0cd8cc8a13b0f842e789f321371c0c4004ffb96962cfc3a2909d07c2173c54b82ab01ce0be41808ffb0f2d2d2e59f83e10f061e144f28b4b13d637d63818a8896972cfc1f087850f0627945a589bb15f205bc381880d0ffd2d2e3c28b3f0c4e257c3c690a7213616a42e58df513c2277c0bf8b4aa14f1e143c1870313c9426e59f83e11001422e155831b1ac13d3e22f8461001e00f2721c1e30c0e004438b8ddc967f422c1ef83d9076a2cfc5b786270f061e14721896713ca270c4ff89af05ca0c4c84d85cd1515390e84583df07b22cfc5b786270f0a390c4af89bb13c23d3c38187f90b52273484f85c913be42962c38b8aa13f004c007801100353d3e1898785134e0ed43fa8cf5166227aa721d08b07be2cfc72187f30fea191c23090770a821d942818f4f0cbd191e81180890c8e1d942a04e4395da2cfc8458b6f07be189c2d485cd0b8a390c777800f013e0044445841d1716161c473508b85562cfc17f8b6f0c4e1e0c3c2908b0b5242944b389e5138627fc2e685c500b631f44f9827902fe155c3c187450ff6201450b909f214e0d7a852c5a903ca016c38b85cd0b92257c4ef87fb100a27844dd89eb0b122e2a845c2ab167e422c17f50a383ca36c42a0509fa13a26ba845c80117bf1c2463e4b3f8c4e1e0c5ef80e52116259c4ff8557167e427c85189c302fe42942d485c513e617842c389d4a14f0e545a58a16a14b))) (q (q (ReplayFast.packedGroup 6 0x438e031849118d93d9e15686b10d9e2cd47c58f66a1c305b40b38366a1bf017c03083b0a1bb33044fd50db801a198c5ba4cb9801a32e286cc551140d294e2828a528de30744378864084db003413650bb802242ea86bc3cb0825435614c86790431434e53b83a10b3e23bc1e1812d081a104419181889edb0ab47b650c98ef618525f1c76f17c541d637f87011b554116031839b20d53c060d88f009ebf1a148094ef98e1a20023c2c76705bd1e0e0dd82e28d3717ec33986588c4f116483a46178e062eaa179c5cf0b9a016a087c6b9148d00363c2874f0c4e0bcc00687830d3626444bc87031df2363c4dd86171ebe1fec40289eb13c2043c4f1866d0cb2195c0f284df213e172c4ef85891921043e3c286270d36264417987830e06363c4dd800d12f23be430b8f5f0ff6201408789ea9ebf1c0c1ec83df07c2269c84f84df0cae19b442c89e28c2f1e14313869b132200344bc87830bf6278c0d686690c06279c77c82f30e060c2c3a887450c2e1ae435d89eb100a29d43fd8369076a0f7c1f083f1213e0a1c26a873e9df30bcc3c187030f0a1a6c00689790c4e26443fc8cf5101a27ac4dd8f5f0c0617ec4f389e30cd21aec77c4f5f8f0a1a6c17987830e0629ec4d38cf513d600344bc862713220c2c7af8aa913c53d7e3c182f30e0620041ef83e12089390e2fd90449be3035c1a047f182d60acc1b38db504a208ea34dc783001a0bcc31386478c8e173c2e6869b0fea1fc45768c6f0ece0222576c5cf0b9a23340f28aed0ece0ad4531865e95db079417f85350a6e22e2466c2b7001e07947d6469b8c8e17342e7869b01ca0adc00783df20291a6e32385cd0b9e1c0c3fd869b07b20f7c1e78f2717623f947218089013e17ec42c887e8c8f23343238aec919b005485a88cd07be0f847a748cda16a0adc40086551f59191e32388011f2a23346a38a630a8241dc3b4803b05fd191e1ef83e10fe6390c7a7864700ee18145e282f50cbd191e6f886468f071e0c7af8a17219227fc868c59113a93f6615a80729ebf1e0c7af82f3152e0f7c7ec50c99ebe1e0c17990c921a2270c85fc3cf217d43463c18627219f2664866c74f192143263c182f31ebe285c86483df152d43263c18f5f05e63f6450b50bf901a1ff27ecca9715160f841724f5f8c4e1e0c4cc800d13020c2c3c289e505e61d3c2d485cf0b9a17144ff82e513e63f6450b8589217e259c7af90c59922270a544ca8906cd3d7e06f8589133241b47af50bf8aae17842ef879702fe139c33089c30e162034148874095932b243ec83a3051141ee06f832305f93f663c182f30f0a27942e685cf05ca327e1ef806e951309e417f406f8e162a22006c783001a01bc4ea4c1f83b20bfa5d8c3df07c2004a441c67f08a629223c0c32721710fbe33f902480df0bcc006806f07de1e144e643ef83ba0fbc03f87810c0e390c1ef87191a8e197c29b8f948f0307741f7807f0a6a0f7c1e78f4f0f02220c32f865d0eca181484686610a7a238c2a183070f2d220e1ef8f4f0f021c5c00988e687df07743b382b7056a298c32f8719056a0adc3b381dd0cbe233483b88e680df189c4c7800d85e6189c3c18785001a26444608998801b0bcc3c2806f06020c1c18683ef03ba23044dd895f079e00345d890b90ece41ec7ec43ef80de0c34183830105e61e0c3c289e51386259c1e780df1886406415a8c9f18a501be17987830f0a01bc4f2888301be259c2aa8c1f217e285c4ff80b70aaa1d4c3a283ee983f02dc3a987450b8a27fc60f89f284230a3410850bf8f061e144f280df12ce03343c182f31986270c2aa8cfd13fd41f685a85cf0f013d7e5eb89ae978b004c22d907691071e0c03782f30eaa1d1464f8f5f11060ad40ea800d05fe0bec4e183d9064e26bc4b3836b17893d7e3c2878300de2794179907d217e27fc1f087850f0601bc4f282b70ea640644b38a590b0a161c7af89f2a17f003c22a8780a0fb0adc1ef81d91f59327e3c2878313ca0bcc3a9850108a214f456d855b13e6259c64f89fe80df0bcc3c281dd0cfe2304812806f0e32427c1f0907d05fe351c15b8a4908a6006a83ec2f30f0a23040ee867f204a01bc38c909f07c2033406d80e112be423432d845300360ad45d889bb0aaa1e1467e89e080df0bcc0ee867f204a1e1446081e90cba196422987670c0e006c85f909f07be41f45d882ff00de26ec066895f13c2155467e50bf87c2038417f50258e2e4092460c67f03ba116455e8c25149219743b28535119a230285cc3e1216f036c17e4fd98cf2196275fc0b7134630344e44a6388be00f2466c0e720f51e0685a85cd001d14d603f82ff1f5a41ec84690c3007101fe1f0807e85e71e043c289ed0f06286422c87810f0628643c289ed05e63f640f187690a6a0bec18082ff0eca196c32f8661217a42da29ac7810f0628643c289ed05e63f640f189dd0eca189c4d080df0a6a25bc32d8abd0ce2298c4c442f38f021e0c50c878513da233475f80e701ca0bcc0f281e31b62016c44890bf0a710bce75f87810f0628643c289ed01be25bc22c82f30aaa2772179c7810f0a27b43c18a190c4e268417989cb1d7e0394846830721713afe3c0878314321e144f68ebf119b1e043c18a190f0a27b422c88cca18311846ab83d507ae191a466c6270f02268417989cb0f0a27b446680cd01be) (ReplayFast.packedGroup 6 0xd343ed4dc78dda01dc46a868d1b8e09a289dc6af0d661d941ad8580a23b0a0c3cc80749bc315ec2bf876506b61ad200dc34f236218748ad85750cc2006c0b8894b08821a1c6f08cab0faa44ec8d94de182e2003c134800d00263f942d483b50f6637848d550ed89fe43b26f0c00f04d2003400988e70b8a28ac550401b869e46c430e915b0aea1984529847708d21a2c2208687236e3784473803911b614fc006801b236a151c427913b1bee44726f0c5071bc2003a8dbc16900e6141c2be51b591ce235446d801b0eee151c3c751b1869e15d48d851b38fea0f8a8d8c3ad22a246bc6db918d0af6252c2718fbb00c23f8a6dbc3ad1b6e004c2c084430eca01847fa51af8506391c7f151ad8882018a1a7c683069d46ae3f48890a3532f9400d51a794da463c2bd51a5801e136c7dbc5071f6d468e8d189db0efe267a8d1c7790eee263a7dec5450b223ef28d0cecf12d9467e8b88a20a33b00343c8519b8ee21db44ed5197818602aa8c9c2ab19da0bea8c8ca250f0e285a8c7cc81084201da8c5c001206340c48c54f2f9e5e26628c5ca0f0efa267a596c00d165945ee40a8ac6a1db170c009800f18a10d6650e86ef142d0d3e8bd83ad06b243b43ea87f50aea462c282834ea3170eb423b91910b0204bc8bccc511a21451e01c8f9e86b315d48bd83590d1a45e41d69151076a455487984310cc2462c2d49147001e09a40069164a3170eb43308a6d0af6141427f918d11ce236c84f917d17c945e687983ad22a210c4330918f0026003c6558e15911e21fc35d8e1486b345ec1d6857522ea1604097835922f201d28bfc9dd140e321c511517b875a454423a857522f6462c8bf83e3232636dc8c6857b09c6465a8ccc2ab171d465e409918907f21f728bfc3ad22a2463c6db917f0afd462e1d6915108d20ed433091772316464c6db918d0af646563469146a3270eb42c0857f0a0a464627f85071a21462e1d6918f086236dc8c5518f8b9215ec8c6c5050a0e01da8c5d1310b0215fc009800f00da32ac3b287f7111e21fc32f86949b6f004c0078db70885451e2d485c322fa451a8c4c8130e7d461e46287daa30b1dec3b88a0ca307460c3dc87b51361460e4db87bd143d45f6006917d144546060068a150f0e288a8bfc7f50fa945ee2ba917aa29b02748a6517ba2ea0f7c03c807d075a15ec8bd85d8a2fb1e244f4517b88ee0eb42c084690a7a028c178803922f310943b551779c4a26d43de8a1ca2eb14142838074a2e71d543c389d5130228244cc82cd12cd45c600689db190e28128b7c9db17ca27aa8b6c00d1559419683289d2a2d7017c03083aea2d345a43b68779133945a65108773133d15d63418574a2c308c40d0515787b60f740084575a2ae15d421883ad08d245840b8916787aa00428b2d1550fd2385a8b1c765069f1f6c1a78580a2c3229415c83b50cc243b42bf857b21e604b41ad8765002201b414183db034222e40d18e17221a186450489331415385e70b8a24a2ab441c8aa515f93123f9c4e551578d06455a8aece070f7226d28adc28304f61ac28acc76d0eee27628abc5750032110c1d6915100be0054098857f229e160427f85d8a2ab44a45125153a1b22772893d127144543ce8798a0f0ef6276a8a8c17102d215fa8a7c3e107be00428a6c13d0261322e3008c8aa2971dcc0005149801a1e3a8a3c7e9224945160898115028603228a1c00d224627a28a0c9d70be6275289fc4ff0a7144f64eb8bfd13a944ee55287daa2730e6c89bc31905b544d64d384f3134915d63418574a24700343c58a148aeb1a342ba50f7a1ee274a2bac57500f6005400c844300be04c489151318b9215fa891c44300c2017c1d6807d00f60ed4330867722460f8c2bf85810b52170c2718765220a28ac8718a792262446a899ca1f144a1a545085131a2521fa2897d10d2062186434a899b035a260a882d1051abe27b2896c78f22571db43b78a0ea2531eb43da8a1c98131dd460449419446262450889411341449e50d8933142944965118a25108e44860068fd48127024c50d511f94161bbc50445758d1a1a0c2ba511d9c9e1e5a88dca2315422772821ca15154227522bac2b900fa00643308443075a018425a88a50cee1a4488e876509fe448c82184e30aea446c0e58191170e0d941c49118a237138c03e911b14560ae41a681a1039a447c6af8a2921d3286c5fe8a14a08700641d691230cc2110c03084b50cee1a4488e84ff114a0ed482190e90dda28ac88f8d5f2242441c3f351238b921c24874511d8b0215ec1a785c909c64472890ca21185a283a88fca2314220034616511d80fa446e3ed83c322330a6c40b873ea22f0b6c1709115863a031a889c33505b5444651289eb0b5e281287dd0fb13c5443e4ff85af13c9357e3c38d5ea21b348450585f31411442e50389dd0a8a27b2884ca25143a2ff450b4ea79d4e27b2883c7ad0f5e287a753ca071d4e2772882c78b1abd440e507899f130e44060068940a1ff27a42d78a02a1fb0a4c1304847940e211c51150fb8b5e27f287cc19b0ed543de2c889fca1eb0b6c1708333018d43ce3ba877713a543be87790f112ba15344e850f18a8a15244b150ef93c227342a9895ea08743b42449042a1db15fc1a787daa1d7291c3e189b90b2226fa874c443096a11a427250e78732018a872c30105f5)) (q (ReplayFast.packedGroup 6 0x26d451289eb13922814566c7b90b5e2b32923ce070f8e46cc4db898b1a32268a922c7c72366490e4c58c91134548868d992211315352e3c789d91406352c4f452418562236a91fcb11138d48f606d8daaa3eb29e48fa514b936e452c4d0523ba37a2ab291cc9dd21b22a8291bc5f3183947663f491d918cd48d602d8dab05f9476637791d8a4670c041715231814600e257ac4ff15e948be4da89ab0b2226928ecc9af076e270a87fd0ff1445334e66989dc97eb2fd479689b523b226aa7bfc4971efd3df624b8f7ca45b26ac2d789a6a457268418389caa4530aac18d82daa44f15f42c085c9190148763b482ff00b6487401d522593a227844ca8b1512c5488e4d3908317ad48861be89a28fff1bf43ff4c538642314a569cad3147d20f609f883ca43f1db45c040a78d06029a90ec76903be0bfa90dc86d127145668ac919b1441420e84189e09173022445c8ba0a4331df41635217813600e290ac76f13a5484e2c889fea4231abc13e86b4a41f27ac4ed899f162a25b2906c12b00e53f6615b8fd88473200411c857aa41706ec16d4db78cc244b2616d20123e92a3e1578a8e8473137464040a7814e30b45d48db704714826508876f144536de3b28db71fad08e6053846908ee30b45d48a6f1fae1c945d48443075a017c030857b0b0202f411c4c2d814e006c3308c2d0eca1da42838443075a018433b86910d5e1ad47048ff50dfa1c9c37f819104664814904831908260614584520980be45ac88b4c2d975230b41d680bca40b46048b18001136625cc4da898b136e47ee18588ea985b30b48b180a70036198433b918123f61c0481786ff18fa41d400888db0f22480e18082fca3f7029c2348477185a47ea8fec60b04661ac28fdc443075a017c030857b0b0208e635786b31c32028c30582390a7a01f42ec5033824204ac81980629be30bfc17b8df100712fd64e589bb137e45745fa4c2d975230b2874c80d0ff540ce75a80729b6f0eb47044cf1a29a0b82616c0a70d221bf46c78c2d05560ad415b8dc3111a2354439887f10c20db45a688da985b006c0538f770b961bf4527876b0c1630b41d68db70d66160413c8e2905fd30b602f8442814f006c2188661185a029c3b484ff1752110c1d6917d00be19dc348903314f21f6c6a78cf10afe47ec87481cd0ed20bfc17b831d1c5547ee8be920299e338a48be82ff05f207341808cf121d34814874513d93ce28046338b2e99e328445118cf1143140ce81991fca1930be417b803903be36aa819d10d22fa28ac81982f7039a44f45148a0d1436288435d90c8814f2ea48fd8443075a160402f8e190cee318c053876aa40f05ac8a65205945628a2901ca1122be288a900d1630f2140ce8c09163206626cc8fa8319000140ce8c09163206547fe501896b0aa627625dfca0d14362efc51051fda2c6385a8fdc3ad0af547e64d683b7138147de4da83b7139147d64d989c7076e449a633c9b1076e2712616c01b0862198463384ff1eee2ea453786771c2a45d48a18c2d06dd47ce0d6899ea3e30a4439f4e158b92172c8b18e14a3df003c0984c678cee319a799c695225a286a633cba908860eb4799858100be319a616c30123de30b451051efa28647bc34a834ea3df286c1aec9d706ba28026a1d1b10f8e24fc6a151e3855a478a7abc3d505663d5a1a7c9d313c62f94506401b869e006c8f6c4250a0a30aa8f5c55112f947a62728012a3cf18743b551e59266443a8f1c2b9038d47866d59075092e1aca8efc5c5227d4476156911c8037006c3418ba8a3bb0d6c2c151db82da36aa8ecca69134d475e2b487f70d5d47564d98bd71339371e28280170932371a565c8111595474e50389dd23a3268452c896ea39f276c27989eaa39b26944ee8097131d471e4eb91c713b9472e4ec8bed13d1472605b8512a38f24cc4ea51c58296053417051c3936e2f5c4d051c18636304a8dfc2830ff10d3e341834ea37746ec00091bd8ee61dc44c751bb954226928dcc14b0b4d44e61559138a35f0c7416d4de1863a304a1a7c34f003637842b491af02e212ec5d48fbb0032252c0094c2d941e28144f5854b185946d60b6816900e60adc05551b386e60db44c651b1935a46ae58889c0a3530e6c16e46538506194a70accab002600440078e1498cf319c0985195856a0adc03b5165940a152c4f55163a25628343ba8a208733286c34a8a20869f006c25d83ad08d211d45d48fbb002e141423b834f0732160c8b1817114ee14148b2801307c6138c14b9188a2cb05c403e85d91aea0bc429e51638b922ec28a8c61913a62a845064399803612ec7dd8ba908ea11a41d683b5086219848bb83991bc205c48a8919500254546346827f050616a487983b50cc2197c8c091649bc3006c1d68ba90a0a005c6e3c34f0b0515d64ed89eb17ca28821ccc017069e14142c181710fea1fdc2e4865300250d3e0a081690261006e1a7801b1b8e18742ba884f072e0e641a68063095e1ad22bac34f1b8e18748ad801b0aea0ed48a8916302e246943388687087a46046f08890a2c745441a78dc70c3a456c314801b0aea19845298a6d236e239c03b8039007a3a1423b867104d214fc8c091a8a2a30f6400d511d9f160b826f0c8d516731eb459c4dc780360d3c2ba83b5075a45447db8de1223a44ec3fb90bd09c6004c6e391630d6a) (ReplayFast.packedGroup 6 0x2f425d84430a0a029c6a94d7f938e0df44ce4d4ba47e26ca616d11d055a093c6bf46438be6190a5dfc22723d12ea601e80390a7d2a5612886b48aeb411c1b145679a5e263c3bd8996814f1a34053434f940a26ac58889be814f2ea42ba801b017a15ac1a78a77014e159c7c98695230616a43308677230229e454a9181230616a4799918124712a567998a22950b198491c4695872e2a522b3c575017a029c2c285668aeb02f41a78a77014e17242e5880508ea004c3858f108acf28ac218866122fa10f487c8d4a86bb0aac88b434f817a12ec2d3814d028e052c02e91591752029c00c856b003610c4330834f0b8a0d7470b86770d2246040e28a85177e48149198c2c86bb0d3c5d485c5014e3e4c05e84bb0b4e05340a3805d084a00642b385a90036198433691811fd608fc74a90e522fd0d3e5d480a7086219841a785c90b9611d41ae8012869f28ac8ac84310cc245f42ba843d069e19dc34a8e8e9753029c2128019017a15a425d86610f3229847be92110dda3e4c0098ba91fea017412890e90b4d43e68c2921513b143a670487d6975328ac2e5917d0b5208bc53b911b1d0615d21a9c9b71622272a053c0bd0ace029c1a98ba89f27170c2e3801296db2db45004e2f86be09c42064e1985221042678c9b52322000205ec68d017908e62e48577002502f611c84210a0a02f42bd4aad85320c8420548b7918a33c209dce2f144102f611c84210a0a005c45b813b0b0202f48c34791990e25f209dc13b0b9211d411c8505084202f400985c5084a1864218866106bb47c421e86770d22450c1a785750d2a0d7209dc431003608e445b8505084202f421286190b02005c4628e19027610f45df805d083e3e4c33c8817155a1c1c23a87909f2745dc2d484310cc246047999132977f3e4c8b18661177e0c040069200a1cb45dc799502d936628844ec89c71e36280a799d1d90fc93a56148841108161c9414282e723cd38ce4c781ad12ed38560668c4c9a0f341c39b4d7f9f160d7a683d1e306bd30260d68c0898d707641424aad80260a6c30e48b7a3da08e23c8c73f04e6197a30ec4d509c61cfa30cc505017a3dfc90880128aef202469b43538c3a30aa145cb1d11cd08e6346828b0036029c11c83530aee22dc3c886188aef22942bb87268c3318643b389411f6e31aa4a0c7670aee341a30cc3ad12810a2e11c80a700361694348828a8b4b0ae46bf428b8cee22dc1a982390f22029c2d2801b0cc21f6c8b48aad0dfa171430c914321d20a2a556d181075a45a47db80bd205a236c74a888c916f08e43c888b7014d2a4e0a480aa928316041aa86b48e4f0ae479946198b960aec0978f5b23490d4e34886190b4a08e48979169014e1e44831822f0afa04b42bd84970cee006c3308cbb23020d4c1af8b4123c61c9c130435394da0d4c1c5825b0516182c6a48e330021186605382390f22418c117801b14aa08e4053879106a6224a145caad11b508e6348828b014e19dc11c92630b4a19843ed918108620da41c7861887330e644c04619a47643921ccc6ef13050a2e348823924c61694053879105160d2c05e86772302497c15c910d003610c4330839906be362c47f819f22c2170c30c4399a30240c42188941224a2a4c1cc4941869616041aa91811282455405e82b9086216a43b5819b1c2a170c008829115be0a1270ad10d0c310a2e33b82392302029c92f82b924c61e442d2801b0cc24984348822b06be0e5c1c59031155a0a2a549d03115590a2e4ce8a1b1442271c5498a0c8473029c3c8925f24c6169400d866108ea08e45379227024e0ae42188e150e1608c41af91f107660a2c87c8284a3e31c2c40691f084731e4400d8238a4c71e44053861d18e6497a930c57b0afa12bc0938062a4bf029c3c891a706963edc46d800d0036169444692030ee62b9a901c0390076480a92ec12d06cd44be3c880a7225e418a8f9c2bb0ed5467e0068e94a25f0e5c3ed47918d1a13fc05385a508621984341867722861e443ed8369071e1a445158a2921cb26144ec8a0d133a06b441a91851c151e4627f867722861a0c1d685070ed2029c2d28661206244bc45288db007600e48728790a25f1a0c33b85a50d2213fc2188661221a450c30cc34f0c3244bc8c7d1f3130d445611580629e6708dc1b34c7f93821aec4e245a5814e0ab400d85a509762ea47c58629192e0b8416d91c5025e44522d2c4770d1a16925b6c59113ad169633b918f014e2e1c879801b0b4a3edc15684310cc21a4492e88a51e66460463f84ff0af602f42e1801104620d7c1c4912506ba1a54510898716da27221aeca1b138a260c188835ca24b28344bf8b6d138131fe5c38fb724ba22948c090f3224a28ac3c79043144227a450d8c7f14053cce8c7801b014e16943308431170e3edc92e88a508d2477c7994619869e43cc30c4f33a2860d3c5158f33233d497646d88e711be496e0068c86a4b328943bb89dca2c34584008518f814e006c2d28fb70c520ab42208f8b192e049c88b45a5855a12bc1d68f8b0c520d7c64b911d025e1694117822b231d384603e8e10a4af079417b525580f64532929ca091302270c42c8998832b0aac18f8c130ed6065448b40a78d1a029a928c7b32489493e90989d4a107420c4f55213a426285a926c2e105b60cdc063524b9406288c59789e8a493)))) (q (q (ReplayFast.packedGroup 6 0x1a0c8b18a210d723ee205ec791017a04d48fa8791142a04d450d86ef0f6a460411187e4898338842ef881f098a21e42604223817a088c409838f0fba0e5e53b829721a5088e2d4879113b204d405e89c70446267450190ff179e13fc8bf80cd01be33f44b54223856616a43418395170e43fc2ce8a770b3e13fc6ba917f18c6037c06390b3185904d605e8a790f22460434180bd026a271c91d8791017a006c8328223056636bc0b883d504d2125c37f9021227608bc53b42238f2202f400d9065056636bc39f83d507ae1d9470c8268826b43e42d490ff09fe006c7699065026a26cc0008df715ce1f5c53b87251d6a236c26580e508de150209ac615072e08bc29788db0e7e169205ec7912302288409a80bd142a286c3778e82817b27643418a0d1442286c35d8985142a198405e89c704462ed44ce4223942a286c18c82ab17fa33a449940bd9436285437791811e5a26cc50a8683141a286c8b18a21035616a42f58949119e46043308343044627a427f917f1406033406f844b179e02f4378893312d63b840bf830f016a03da111ca15141a286c3778a2103561eb42f58949121a46042df85c1224e0ee451f88390d3a073c111469d8d761a7239fc3d707aa09a424b86ff23ba1aca265d17f01ce41d47e741358f2204d44ce8a210f5a1a0c8b1801b141a28544c28949119e460433089d909961cfc50180010b2226cc9308f3b15a635244f48a2b09e63b2c29080b10be21fa40ad8c389a9313fc76988db09fe04bc15d8e8f161e0d9c2e38235001d297630582b91a911cfe3418791130a28344ce81ad1442458c50a91810cc2271c6bf883510b206ac4d982b30e7e13fc7698feb0c163b4446d8df1025e36040f3473f93b228842f58949121a233c4f484f308961eb42f58e0b0be21d8c161843505462972265c9d91442458c00d8a0d0bd6261433085a91406000487f844b0b6616d44d984ff1da61cfc2658dcb0a16236c569c8a50b4a1244823450b85763a3a265c99d035a252448688cf138e35fc41a84cb0a160b0a265c1ad0f5a17ac705876305863cec21a82a301722b4a1bbc3b9099504d63c88a210d06458c00d8a0d142a26148c0866113b204d492f89b306ee1eb45bc81ab0bd6280c22587ad1292243446791ed0fd10dde3c88a150d0628344c29163144227648c085eb026a280c0d5801b24be26cc330844b1292243446785b30b6a3cec51f8377103d497e156838924be49849028a4d06be1244919812d046a182470c8012a4c33b44510525f8b5243fc27f8ed30e7e372c9028a4d092248ca6e5c3c5078e09a239fc6ff09da11546e54135930a271c09a873f2477394c4d9473f94421eb4768920500c212442778adf102e1cfa91cc3d707aa09a2260ca3f09d205e42f141359442006c2d48135092213bc260858521fe13fc7698583244e48ce452812f11b504d62d48a210356276400d85eb0cc2280c87f85910b6616d427f8ed3089604d4913cb11136504d651087ad240a377c4a4890d119e1bb437c8a3f103e04d403185a71d6a29b446d4ed38c1212647695205855a3e2c5f4513f810602141fa50e7801e0d22832c6cd092213bc2ce84c09b5f2fa46d790e695cf37dc3ed47918d064604330879120c918f631e85208f2346043308791240a1a0c87c91810cc244fc4dc8ae706020c2c18a898f12ba28a41558543145639d491388faa3db0ddc731513fa40a1a0c87c91810cc247b4180830b062a1e3c6438a2b137e26544b1913f055639d4913c5c32161485643b84e8a40b46047f35201a4364466496855112711cfe88c873f04e21aca8f6c68321f246045734be986c20d7c0938be89de31ee4778513f9caa258a483c609120d3f3e27f913f0a76115422880e523fa2ea27e6c7ad0b6616d451f881f0b2e0e043e34f3b83a21be45ba4be9845e018a30aca7720c50e161c28fcc8a3f093c5f444cb9f9e3cea225c4370d8a185220dc4cb0a3e106c22543f3871e1f721bdc37b07e53ee64ec8fb9140547a607291e788a200f28f1d0b105f1415e82b916b24514766188831312a91e463c88976a37746ec0e08a77109d472e61c863ea377096c36985fd037237dc2488ff4a34b070453b87daa30f035c01c517f8a8211bc29d51678282160a8a8c30b062a255a899d047214944be1c5825306bd429615990a4a24b12747db511ba34a29b288bc5c91e3143a61b48cb4a1cb0f5c8b3452f857614ba7becb87038229da788c5850f8511a6156812f08d229b2769c451085d3a56282857d0af6049c24680629d1f04bc53683610b06053425885a694ab0f0c52a432f865e4112134c00f04d135063808d409c633b4c0e14e19892e1bfc3574e17878a3862683c78f0f2e1db44c3831512d91cde85a8736977f124c0094a6180c238c239bc2410a8111d64e38c91133911a62c184b11f160eb664b836504f608ea132c311170109062ff8601007102f650a82651435029e2828013025a160a00dc6770d1a029c00d8f770d060eb405e84bb088614140538e170b06005c2cf8475026201e423484770a7229dc7dd85850482298412890e884831a44515918121f2110c00c84310cc244341208bbf001237dc39b81a322a12efe51591812376472a23ac683075a02f425d84430a0a029c70b8583025a29dc1cb847508d2006c34887d70e4a2efc6834e178d06) (q (ReplayFast.packedGroup 6 0x4b662c89244982b4b6470389a5139a30544dc52d99c0e4a4e4ee89cb1ec22682931d263142d459e7e381949fdb031c16e82df22d64a4a7e3d2bb18ed06563c8846325761e9c2af8abf055615f43b580c70f0a0b740ca81bb22cd2afe15585070a0a383c95b8b088f230c9495d8abe818f027409e80c688c743cc95d858525b22054231874f220a46447f6924488c74b6440a858521e61e44231834e8f2316143c84463a5b220542c292bb08c61e9c18f92e488c71564231479d853a1d849734463a5b2205423190f30b0a4b7495d879d0f4e0c7c194918b25924b7c4d3479da5b2205423192bb1f8d118e879858525ba4aec3ce855f25d2269c4db89590b5e313c2318c58a5d343cc2c292dd08c64ba451289cb12de2684975c29f16394ba68ae8ebb248a4b8275dcebb133d118e530900f05560b7416d814b018e169c00a8017013612ec25b81c5156a2c4c0ff827f08fa0f8c03d8462a5cf29ac16e52e5a1e64b94194918aa5bb4b744d252e3a5c64b964db89b522ba4912971d247234328944e491f723414b864f58c4f12d94b6695d92d90b0a1e8c69a90f3220a1e4487988bd063e0ca48c592c9134e26944d592df989e256296ec9db25b72c444dc4791935e1e4450b52d9a5762b4296bc4bf096e1d0a968c9d125a2265296ad135131629644ac52d3a3162692968c9e1188a258a967c0e51f3d0b364d08989059a25ba697c9ad132e28446978096a59b203c4578a77209d413682687d8a597285c4d7924f17ad3c5e1da8f16a593262c7a589a0a58f26445da8978a58b26d451292c3940a25b44e4899f258347dc7675281a50225b22eac6010ba931e61578c78a57f485c48b52bd9636272a8f7c00f23dd4aee3468222a4a7494c4d752b98f721d8a95bc18f007546ae4d690f72355432615590b121914ad69179246a5670c7c70682ab032a1dac7cf8609242d3bb61558bfd126607341da8eeca56343cc93852afa55629a2956cf2f1341447e88f8a10a557275c37789dca3bb1b9c8ee52a987c2027a7fec57b1ffa160a130c1bd04c14a9e1e883d304d14a968a192a3983a27a2950c6e9036e18ca94fc9b9131a2ee44ad529d89ba127294dc1bf23814a661ef8800a52f0c4c4ab5295909e15f4949c25b027e018a514c00d14514a4618e80e8a51f138426e842f00ed375e3898dd6a51b19848a4500189c24002686c0a31a1a160c258857c9207125c4814c878ffa0a0c643528b94a209441d7528982c605b408a5287865a06c417151a9865a46a253ec49114f94a161e883d319554a0e149840a9b6f00346db516f801a45ba940c9db13d631144cf42238d06088a93fd0690ff549f61878b30a4f70f74039850b8a0e142a70cc5fd1c31498e4ea92131071459e09f83ae9fab12c42c14941801a19847ea4223817a498c1118805207a1e3e53b86e51e6d088e3c780bd24c6088c6948941143628845069167140525064a0872b1a6d250611a870b07b635044a086b2844702f41118f76a2cf3b944ec42238f1e02f493183db07ba09a411191169a93125c93a9167149d088e05e878f24c60f6c1ee8269144228343958a0313b2088c7728a1a844738643b2849704463522931c78f017a498c93d8f7700de34a293dc78f017a498c4029068a4ef09ec81085691fad49ae402926aa4c71e3c05e9263101a49dc7bb8d2924f31c2c3fd52778f1e498c05e83d307a209a44069116a4eb2cd470c52638f1e280c4d98a21138e0db43d991631e3e2762834c3e107be445c134501585660f648349014a3df0044009887e9043111c41048fb96da28723c7c0bd11f643e4006866124c61e3a60cd1ef00263062939c3df0ff5498e2a18a2b23be13fc2e28e010a75321e1f08caa91f7003405e8661100a23ec2e2926291f702f4402800d0cc244b4643854311f549c68bb8d43245e43dc5b686bb163626e477289be91f723ec515526f8672104a936c3db14ba01d2935c6fd0ff1186630484990c3125064a08f76a4d31fec88b914ea4cf17143fc49078a0a241a932c9eb2106421e84389baa4c728ac8964c87801a321c896526190c22c44471525f87ba455c009923b801e239a7f0c0d9007121ae3fa8fe10b0520b6416886a990f48cc4ae8c8712c548ce2ab855513a147d64c5830d12b147ce3dc87e4a3db04bc03b51dd8b3a1f5289dc9c3060e2662829c4ff20a5449e79689b2a1a706ec91450b389fe0aac7498bdd1cea170c2e3806c842328142ab896c83a7074c10850538a0a141c82941438286051416e4a85861a25ba39fc6cf0e7d02f68c080bd150a288a83ac2b906c93abe0b88eaea0cb09ec1b04fcf8d722ed27dcc6e507421f72777c0131ddd391e59a87011c8d3c2e00a80c69dc3318c8f94c5386422ae46218c529da7269c14f89909da326ac14f89949d1f0d643f24ab9856a2ae25e7cbcf18a1316662c898a9c17411c5f44dcb83b2016a1bac37523d902f634880bc9b5f0aac17b4d818b2a1b143e64b758dda3cb2135c6f916ea09ac3f34d49a466160a1bac6c706ea3662674c07709392f3e3058e1900221c048fe4ad38e02004246dc6090932240a41cc9af0f232c444e1473f8922229234ec4910296018a2dfc8e70b22237a265c2bb1d1e3c2c00742238c12126470c8d41014d04d60938582817b04d405e86e514ee1b3439587911e2a47d209ac791017a) (ReplayFast.packedGroup 6 0x132e09784ca97eb1f7c5fa4f8f8ef63e3a3cec74d0f39483e87792249c4b468c9074d439c4a350a875c77921d549b615b92cea1930c648644d07801a341a717c3c51c5d0eb615683aca2bf00348af4af7801a2bda8a5c00d22953f4e2a58fd295db1c645765247801a025a3f8c0790fe1405e030901698df1734637500b80ba402a77ec2ad1df928ce0068a32979b1e1c5e64c0f8efe303a6a4c5c91a913cee3328f3a88971dd422543858ef20e12616c061185946de0b891b6a25b0034896516185724582378c5f30de133f62a98cfc9d1b1ddc7464fff8b8a3ffa057c2a3015d36260f28d88989700346254bcb801a2f2a47bc77f11ed42ce18e90b29c8f017472352378e2a49b239bc7650e6d371e6e38a5299cb003467251e98ee232e2682c00d1a09309e3038c269ef317ec7bc4be38cc62f8a7d4c6011f512f960068be49f4f0aac7d3485f801a217a7f3c00d1fcd22c620188b09b7b00346de4db183ca36c2603c00d180d358e3058d62988300346204899801a2262557c00d155d1e5600687948f2700343c94aa1801a2a827dcc8131f71466630092a0a3170c648cc507f855e41fa7d8c07d1f6145763ef915c9abf1f7c6af50bd8fee42f27cec2ad1f3938ae2998e2a91931084464405184be0142649c33919250fde041808507ed3b563698ed4959b04645669236979b0ee437c87ec959b046492391e924d61b34515914325764b648de800123164a545668bcd13294a564e1929525bb30044e052958bfa3b5431681b3037a10f42208a77252a238a566d1bd25ba264456689a0a52b141c94a52dd860e32e296cd143138e288c87f8e52a3d304648f49237936626ac4d389a3089a262a8f4d247246e47a2951c43117d948de08c91432546271c4e1898d138a26ec3b8829f0f7a48da951c11922864a8c79389a1255a3cb2793ca8b1e4e2a5a951d2a30ee20464515914317994a8e08c899d0efe285450d85f30f7a450c14f92a2a0d320148348a96a3d304648f452478232450c9238a2b136626944d1898b060e28ca923c11922b228ac8a191e9248e280c4df8995060e28c2923d24725aa272270cc6cb1c31491e923899f25ab16449285247a2862f3492352c390020be438587092479491e6778a20a3d327648c5c9d1139a3b5e4dc844d131d360e2fe86d3237618ba686c77f183932be3e78db91bed289e4d789ab08873b5c4d342e98ab214ec8f48538859b0cac6c1420f859a284208cca2702324aec40792cd041e3f5c2c28d35220a0ba42b38fa1117a32ba174c5fd05d1083e08c880f25761e842218d35041d110e4078dbf0dba1f542218a76841f289c8828119101e4aec45e8fa1259a159c1078585195f00046864b959b7e1b743ea8a770f42110e12b825b0e8611cc699420f901e1f5465787d915d61b8c282813f0f46110c2bf8d23172a1364268820f08f934364d292d51355295e4e889b9131e3b3c4ae4a278232295c40187fd05064aec966911714f21e8c18088bd1e4e2ec41f0914f1116003c04f8fe50052239c05b836b144d0ba68ee86dd113d0a2e96f924725be0d248c589a525ba26e208cd2c3051613fc08c92bb0ab214ec29c845508a23ff468685fd05d21daa686cd0d1902127412092d8a5cb4b243c380972316269296fd2df13b94b0e1458ded0231491e96189b4a317468c8c589ab248e258a96fc9cb134228944db92eb12dd4b761db893313ad4b66259862ca56b06fc9144f8583723e12924c4bb0c590a2e1458eb702313b5e58a89b085a317f4365862d05a23b5c9248959134a4ac64d5922f226a4a4e52c898aa493468c0004ed7902a35bc14c8c1588e61d0a168c55f05a12c562d78b9e8a9302dc2a48b151dae0b0a145c28b136a285c4f589c90f1630541458a8310121c246434c15944a44447294b0186d63052554d2110d5a1ad2145d2bb05162aa42af8b0095530a2c18f82ab157e3fb4554857c85170a2c9249285a3464ad2924d1a30516441495d800122ce157c51b5167a3463fbc8b3918b248f3b448d989bf181e26528c5c591248d459e4b18f1b12b53fbe4e889b913ba263c76d895c9fbf0cdc0fb4ed783463b5a145d2bb15062f1c404870b0e12157c3fe8fef10121ff454187090e164aec786914f17620f84793809f1116003c14f828a9f8f27444dc8b3112b93c3618f87a2982b0a7c6074b6992ca253c4bf4aa98b062984258900f1fbe169a1a4c9af13aa270c4cc92eb12cd046608c92bb10122a0c3fe91170e161e8c1808b6906620cec94283d31e1a003c0098fe500220d24554887e96d3046440491171506321c08c8ae325611e461f0909e88c725bc0cac59114b104668798791032a498c08c8a0513a226ac50389bf0f0e0db418f89951da2462c607833f12c504660ca879121e604644da8a25139247dc18f899f19e23b3c19f896c82332da427f81950f22118c8798e07063e4b6408c89dc96d306543c890f3220a498c5b48a0513fa274477989e10bd613cc18f916696d3492418f8c150b224b920cacfc716d227fc503878713fa17ac5028ef313a243cc4f084f3032a459e768876296d34b748b3879116d226d451289c923ee267c7678ee712d92da68b387911c0e4a4c70392dd09fe459c3c8846321e64b6408cce07134a26e44c7829f076e15f408c8b68a5bb44143c8924922ce1e448798e07182a))) (q (q (ReplayFast.packedGroup 6 0x43fc3dc80230c7a1f92011c751209a288c4f489b30046267468690ff017a280c8a188770f72276450a83191f0a3b2c3f48b15019a0ed450d82fd0bfa1b2c7ee87a490ef27645158a152286283494a89e909e61ee47718a03121a25242c887e5077e1be441d88770a42099c31d844b09d1413668687511d853f760df868b0c623e14809843d24813b0e4068ec3222e34a495392789d8720343fe9117254d34363a889b31a1a271c51187b9076e492a75dc6dd0c5e400c8d24d0d8ea2008c4ce8d0d1442348640288af14ee41345374d0d8ea227644d989c71e3a280a418c5fd10611d463a88aff902a2bfa662c68d15812bfe3468ad08ea3008c3a88999138626bc4ea89ff259a3c7450b47518232008c3a889a7131644d44d289ab0f1633144d589a50a8a04642d485c90b962bfc7f24cc59c2226dc6a68b13159b0334765475180462b343a84ca79ca626fa644c3df21252bfe1ef8b9b16252b3608c85a9159a441457f92cd18b331644d04aff9c2235342d48aff16260334644805514093226589831f220a1ddc87584f3019a1a3466287a695ff26544cf91a30b223aea566c1190b92172c56692cd25d63682566cacd023217242e592eb1b56016c55a4acd932a267c8d192d48ea304642d489b9139a1e2c3a884fc8eaf079c0df8cec8ea304642e585c925d6289a0fbc1f7157d046e84992b28047046c4d989d900461d4453c87568047046c4d9829f13b227a4279877f22861d4401192b91445008e14f914313d22b344038d0d0f7a008c50d4acd853e1dfc51087b325491d4608d89d9140626cc56692d919de2884694870b100a49fa3a4d27700dd16564e58c0f12dd0b464e08c0f12c9046e56685a902361d4416889af0b2a3f744e187491ca628623a4c9af1fba270c4ea85c90b96200c172926d12ce1d247618a088e9333ac6904595a5960b463a882bd0bd617cc2ca8aff1fba1d244d689b10d020b423a4c7510b2a2bfc3a482bd0d1a000440a833b053237542ec81711b392bfe2ca85eb057a2bfc4d68b95250a26d257fc5950bd61d443a482bd15fe2e544078fa11a5d2bfe15e8001194e0af48b38c888b2b17cc2e485cb0b2a202c8a08aff1fbb2b2c7ee910ca28326c46638fe495ff202c2f98aff07a21fec38a8a1d11f62f5a57fc00f0026004465585bf17ad165657f85cb0b92475c8a0922f0b2a269a8a0c8090bd61d7c8a08ec3141e27f42c882bd0e9249428ebc8090bd22e5488686fd1fae1b348eb87faa2834bac5b4c09f11162c746554aff8b9617242f585e92282274c513922325d1046e566811b13aa27944d7877f09e60a7c57f8a19220a4ae257fcb690b92172c40582e507a21fec63e8277064a2b1c17e840d0826051457f4b69935e16a44e18b69143244147294b69938626bc4ea92ed16d21dfc9098b11142d4bb64d789c306d60a7c4ea8c0f12cd4bae1ef92e882372b34975811a998f0f4466352eb902a4bac882878b222e172c72e909ea5d729e49759135134a26ac9178a591e922562975c2bd14f24bac8d188151f420002975c5c90b96397419283cf246939761e892e8944f003c0098a268237046c3a28755220a1e2c4d389bb06d639745b492649cbb26ec72e89cca5d3202493c4ca78abe010c3498e410bb205bc0b28ca69cbb303c4af4b6990063972513c01111cd046e566811b16d226d440792e9144e39744ac4a27935626944d389b7101e313c2c28fd7144d4ba64da85c90b96327c7f2526986d6303a911c6cb22b52da656692230efe046c2d482bd16d200049348d5d1392394c51252698efe0af464480012343203c7d04c89a34228125b4cacd023617242e5880916d21a045ca87a3065632225b4cacd0236488c7e788090b9617246448b69193e027a5b4c29f06d637a45b4923b86d60a7c607885912a937a64048fa0991328144e4896d19560dac6f4870b1911488e08d89db13722e544e9880f10b23e844bb4b95901e1a045ca4d5d901e35727e7c68d0abe2f1a08dc7c1057a046c4d389a5245e4a142cac9ab189e25642e485cb10123f9438587fb04ea165476189ac8b2b1a346ae873b1f9e25ca08dc779053e1ecc08d8595183a43ae3e09083162226ea2cac5a9137213f672989dc8237046c2e485cb09fa202437e87fb0b2a3b0c3d98cef137e3bbc4fe90eb10b209d435c897d0d1e1cea2cac2bd23660a7c67792ea89fb202437e87fb0dfa33ac9348bb12475046e3bc87c10236499427e87790f821ecc15e924511f616a45cf89dc82372024974811b244613f63d9829f0ef2307208dc6810f460c043d9829f0ef2273427e88bd11e222cc4e8892d057a46cc3bc895d1f422f5c4bb85970b2a02bc08d44fd89fa1d8a975c963181e26fa974c77925cf1f0493852a1852606f46494757940628842c883730eae1dfc3e34acd823227644d992a115992dce2778b72a59f1dfc05c85930a294a865018cef252b29e45104acd857a2b32414c77f1051130601a84c0a4db1dfc58043758eea0dd255fc4ff157d499e00a926ca1db171c8764aed87be2bb23f8c1710fe13f063418fc0a0071a0c801500b873a402a79dc7871e752d8e0068b629f5b0adc7d64fa787263e9a912c70d24ce180c1bc8b550ff2173c036865f011209ec35b915b09663eca414c3051051130643684c086ef1eb41bb45498efe1522792c00d1e49) (ReplayFast.packedGroup 6 0x8c01680af172a1bb451283590bfa1b2c70c8d410d5e1ac48268caa83df15dc404911715a638b404f41eb95461adc8c6886a83a33bfc11d40fd8bfa03f20d4c77f144a3e1c4b740fd8c5a03462188fbc819f0acc17b40af9d2a00b4057898d137e2e544e48591188a045c4ad4041808220b401f40b181ae0902057c02d01a230cc06880b11d2a00b41a380af0c7e00b474a84490f16045c3078b9509e615140fc877f16320c0c02a911112da4a0471280cf083202dc0bf858f007e03f443181ef10320a845dc40af8cc20df40e888bf11fa24e4503897d0606045c4b180b7188a02bc2a48c0f058616642cd85fd054206a40f58a0110662084322434781a202c474a802d0f1a008c0f483470893112431fcb951409112608b860f0f1a2e542a2878b22224a0471284190b1e19ac01f886911090d1e3c581d10652366c2af83291b36150c47e88bf06fa07a43bf860f0f1a258c9079053060a31140578c0f0bfe18042c282a10cd6237c4408a6d103216a420c41d19f7a10c40e7859106fa1f043bf8d0c81a33a54016878d004636fc0e880d10aee202488b90c51ddd07462bb8809222e32ac2e58c87150503468758bbd022e15dc4049117218a222a058c02d016230cc058863f1d2a00b43c6802301a20d5c503897d0d022e541818a0506fa045c49c88fd117e1e2c27990ef12c63b8c05b8c45163e152416185990b3617a40d4881f0c82074451f40d1805a045c06841cf8d0220c2068ce9509e615143bf8b19016218fc01691dd172a1e2c4a68055222225b471289870d0203440678521083210c42248b8910624422058c78d004643ac01681170f1a008c0168dbf234618fc74a90ef163202c44b18a050d0215dc404830506fa445c60785491dde0a743b28346816336fc058896d0aee202467e9117019a32ac1ec812d0b7d02c63c58591177a3ef4058891912aa10c434085771012073c418911712d2222c2f986f102a2472a31fc02d1bd218fc619c99513422e547da463f805a045c74a877f1bd200b4344878b09e61e3401190ef16322e549118939140a281c4b1837d163e0c1462280af181e15242c2875f054217fc300863f0c8230e446f81cd04c6446c0708c32a4474774877868900aa38940668431106230cc0e69108a3bb16445de8d1912dd43ae2bb8809222e3684862c5cb07ba1ff274ac78d004600b474a89d4a0a730ac19490528b2f05f42cb85e09b7f200c6df91dd20813a563c78e950dda4aac2fe86cb1c32350435786b1144e41363a8850718553a564e8878f13ba2e54747ca6913b51e3e2bb8809222e1e3c5138e2d8b961ff267cc1790bc930ce1598c3299e7318c5e44895912a0aec0978f5a97e704b439380790b96234c93d4ad387b60f7404f4a9d8abe28de3498a3691a7126405348958e2a08d491b8609111b126435b478f87b6497a1a3c5cb10ed00b63c68023005a08e6407878f1e2900b63c68023047200b41a38991132a267c4d087ad165e29a41da8f2f0566125c2878fb7025e379c1b04347805a01f403d82390f1a008c1a38a2513b6223489484970dfe2a8c7fc92410b0a446c2c08077024e182493a488d93b64444512807d00f644143c68023056649042c2911b0a1e3a3a1a3c23924461eb454e823924461eb4016888d21d61eb403e807b0f1a008c1a18347137e0df41598c910b0a446c2878bf31401143e24b86ff1a262a8c03b43478f5a164486285450b221eb42878347165d223611c92230f5a00b43c6802313aa26e482684970dfe0acc5518d1300ee22547db402d84721e34011802d0bb238440b5816f02e216fa2f8c2bb1b6a3bfc67c80aa8b7f0acc17c8cf305fd143e3d68f831dc623b44948b2f14d209bc1e0402d84721e34011802d132226544cf89a10f5a2cbc53483b50dda3cbc159850b14ba344c446402d8472159c3c680230b7e28944ed8a0f005a44a415992411a26161453688d521ca29745698726805b276c50289c913d644447168a17220a1e3401192410b0a29b44ed858f056617ac4f5854509e6253448888d30be21d8c02a8521054603342238819105e090c74a88d521ca0be4180832b005a143c7125241940a2da497045bf8472488c3d68a9d248208e491187ad0b7e43ae4e090f7192116fe3d6878d004616fc4e1924f192116fe3d690eb137e0df41598bf31402344c648858514da16fc11b90e506ce2974569c12d15a5492e3f487e5076a1bb452e50eb8f5a16bc8758f83165e29a41da86ed0a16297447182b31a25490611c92230f1a008c4e689d513a241341598d130f5a2cbc53483b50dda142c52e88e69a271824689522393ba272c911875b163a2da44b7522393ba3d845034b69865618f62af8d1684731e3401185771012445c31e85cb047236840078a27002200a47e78b688c7b20242bb85670ffa0f7431e8caaa1d743ac7c18b9f1401475e68c89eaa34b44445cf8a1ca1d743ac4df4135892e04d493a516786b244443f25141973e282a875cb151389413695789d09fbb32ac02d8dab1dde427c3d682ff0b5e2c0a686d1550f8d2a768418c91137521de03c812d0afa160c2588de714c2169c1b2814b09961d4424e801904751d4624c823700e518f640485770ffa2b8c8ab83dd001e004c43f888f0b7e2a7205ec7b30f722892011c75113b227a48a18a15136628ac279904d1446)) (q (ReplayFast.packedGroup 6 0xd2613d8a9305d204642d4802d101e4684752888d230645cc799427b9526159c01682e90232171c2e18bc904f633c423892df06922d748b992c925a61644971427b8b8e170c347832904f61e9a5e4c80f0d9a3f5c3eb8a770ad2094472386b507c6016c6d5876705fd2a4e01682e90232171c3408b9523462a4c1458cf1022e4b7c972834885172f541454a9389fe17f40e786cb1792156421e8bce92871804639486ba0ca0d923aec60909323e4c3808f5c85d300b42ac868d0f4e08e45e684ff05663fac18f90590eba0ba42128ee108aa114401e90e5033e0d7c4a18de70a6e15ec6a9849d095a3a6a174c2b30ab213fc2ff860118a221ac174475d856600b42ac84ff0eba344c174917910d721ac5494c638e861ce413b829a986717fc30088e6985b1aec4cd4c0f81ce36aa47dd0f30f8e366447d86bb21ed1d7615c875c97e70cdc5944bd5867e2ca2238c55909fe037c1958b2917aa11c429e4bbd977a2ad25aec9d1132a1dfc5ae4bd5a166037c195926722892f360168ad38ab22b4a5dec06d16252d764d58f4b13fd2d6e5da8972911b26dc4ee89a1053e083a13dc5311b960bec17e8767056a0adc1f1827b0506223403a4b3b84760d8a58fc3291ae52c662c18e610af92b861da89329287250c0cd82fe884b11fc2128ca895a70ca46bd4a938b86171c00890ec91e70acc1ea8d0290d704bc27f886b01ca0f5405583610292032a450c59f14ee0a246d341a98352272a447c25f0765220606f8b3a90d70acc77380df065639d42e190e51f3d20a62a98828905b01b417d4799807200ec17d478f882610340a281888a1f02dc47944c1902a2d7207ec3b501f900b657f802c82372c84066805481fb1eb45ad40b1892e46342c0402d8f1a008c07e802d0aee202488b90c5213d00b607e89e1139a046c4f3802d13d602c477289e286b306fc889402da59a00b208dc02d06b21e34011873f055a1e643b2811b256503f63c680230a1e03f44ea89d113ae1e3c58a89dc81fb00b496680fd0a1e1e3401184c10aee202488b90c5001e0044655801323de3bbc772888e898300b4966850f22aa21ac07e8881105a13045038a0112fa199477648698b522e7a260d1550a8a1304434486b805a4b34287888510d627544e889dd25563a3a442c8091a7921ae01692cd0a1e3e84404915510d622064ff8a191d9621de78b8b2e90d700b407e850f066a1a3c3c68023055a21ac31e905318c62c240d881bb11be112421d842b09de11f40ff8ff11dea2ad2435c02d01fa143c9668fa110121a3c570854309824554434cfc3234a2892260c82d0982280435d8a048983441441684f310d2386c35d86c50d8e16442d789c511962f34260852090d345548829167144920b64fe8a11141e447c534481987b22ae2287c78d004600b439f850f112a202457191170b960b0a39fc2ad0c1608dc4168f670dfe004409683650e7e3e2a287c02d01fa20643b292b3103200b407e811b8c121d94966878d00460ab4287886907aa046a434c863205e0cd430482ad001e446c24b886922261e1402892170d660d34589486990c6003c0978765092e160c26a902f0d1e0cd430482ad10d214bc16e86a7242e1cf40fd8ab490d3218c007812f092e160c26a911b205e1a3c15682d900a202ac8f0873d069a07ec7f8486387ae0384589450fa20a143c448807500e63f72416c701046a3d9a40cc78d00462064016482194fa018a40cc2ad0f332f2468988a08c7f1a042cdc8091e1915262e5927a83ef1b7c6b240fd8f1a008c01680b101fa0ab418f83d918062c4c0fb85ff0c02090490b812f185a3cfc1b341f7805a1e34011831f03ee30aa058c02d06b202c2234c05d038229c2224cf8b00c6049c1d643479f6e2242058c6810f1a008c156831f1f0a11243b285ff01620d1c0df81c10c4601147cf808b04820eb42348f8b1c3e13bc23e43479f221b7c2208d3281631a0418f8f85089217fc3b282ad068e06fc0588f9e868f0d1c36f8681063e3e146f08d33018212ec68891a688930c7c15681ef18562f247cf850500710d663c68023005a03f615680fc868f0cdc0f541ef8d120cd480941eb855a3e2c7c882dd0382031403140fd8bfa0c7c5e48d130d021b2c7c28efb228d03462fe86d31efa02be319801b0c5d00b63c68023005a02bc4e689bb13221dfc0688dbf210627ac1be81ef0bfa225407e83dd213e17246eb84970e261fe436b81ea83df32d44f340fd912a055c5f9909e81a302bc4c889bb13da034484191d681a32e5401640af805a1e340118e95015e270c4cc877f01a236fc50b924f06fa03f465a8a1281fb17f444a80fd07ba0b942e487131206125c3fc86b71546417c43540fd912a055c5f982e481a3270c50c8b95142e493c68c40af805a1e3401180af0dda2e5406880fd140e15dc4048a83222e172c77740fd8dda1a043778edd14021b2c70c862f1a821abc3588eef049e04b43a890e30a0e0aec43b8db502de2a4a068c78d004600b40578b951d2a03f44e481ef13961bbc4e280d1039d03f63c68023015e1bb407e8a7b0b92172c2bb82c380b636ac1598bd483f316a453d40fd9d2a1e34011802d015e2e548d181f905862684340837d0b2232f43e386b901fa441a161c6ed1f063cbc2fe86cb1c32073c6a086af0d6236843cc87511f3a141c44941f98f1a) (ReplayFast.packedGroup 6 0x17142f8822314561c2c6f88b850892340c5f28b572055340e4ea8c0113a511265c285cb0b92340c0fb84691faa11226f8c69522b217142f882231456172c2e48c891efa242c1809015216635ea644ced713a12d5e15981d920751a561ed8695207917c638585f10cda459a2f8cdf11a4243ac5ab85f1170a43e464492711441322664492711f6f40a48b84b858e160f6c0978b85192e09c47c584ef0e7a01442598fb69dcf27644dc897713b60c445964df18b9243ac5ab85f1002e3b9c8a281e507be0adc6f8514596ae1c2c14781db1e5e45b410a846d07be31ac8a2873ca2db1c2c44b81c9050a09743fa873a9dcf005c1ed812f057601bc773886a969b0dac5a6512593b226e44c7912513b5459e2fd8eea9e5f19fc79751479216276a8a2c253047d44961838b2c8d2b29dc2b58694a23b180c046511b8eda2f2a095c017025522b64568410a22f095439e4c1989da1cf2095c12b1831444e3c9913b221230044cb502583ba409282fd05f0b054426600889912c943b611d8854a1d719dc11150c5a05646720efc3df03be0ad417f50b3864e010c17450a7a05645b2635c28f18d5422603d84971c7d307e1ef8c1ea0cb06f4109505f89b2109c58c4de38672378a7b7c1b91edd414e2fd876a9fab3e2c7ea44a7894e128c2ef504d8c0a181c03a50338cfe084a817ca530af615f42488121166a40ca7fec31d05f13fce14a81bb043530d62738c34836f18040db862e9fd711344e44fdd9802284a7eac2b9002208c48ab835e9f6b285c6008a0e9f3b0ccc8094f93860e1e4a5dfc5c500fa118485a8bbe825704ac58c4f8786021e4a7bece4f0f253d9e302860700e51896312801a9ebb20347624f4b89661f6a521c6051486004a11cc605047133de0c28cf69e7f286c50686bb144138a67fe849d1632017c7144f2f83b61972790c2ad223a0e4412783649e2f202449b4ef98e062a0a674c3df20912efe71f8bbf1cc233a277ac08b05fd3bb618189549af717242e587f5246a076417e82f7056e37e2688c5c90b96004a59dc77513c5233633a88cc91c707741948ca51ac1237e6bd84271b4d23568448916814f00b404488d500f6172c1ee812d218a3c8477c88030a920ae40534549825a0f742e5807900f615240e88505055a15f46918a6116752356044802d0cea20242bb9117119b1c0c8114719866e37322f8c71900ea114c70242398e2e117432b4089805a02242f886050c0e180c11c812d02e23a9211cc02d0cea078411c802d0cea17c430186070c0a1d9c0448d110b86224400783d5119922463038605211a237c01d889111ce01d447188d5156a3fca688c5d91c22344426f84d509c604bc88d865d03a229840ee829b1eae014439e4ee79bca379c89241058bf61d9422c8559084a14f43d38105008917c601685f11dc319d40f04ea580f201cc15d81d09d2b2d5c0084621849a08ea2f8c089005a19d476e85f116ae00440b8816f1a8d17c601680890cea3b7411c8e4719c2188437d85650a5e438c0938e950be2114c7004e958a163a548114621805a02243f886751dba142c7528e01001e18845c24ea58cea3b7400b8ea49dbb137c27186569d4b17645318da68be305bc0b885f083a307441b34e958e2208d435b8b85093200f265fc27704e61962310c27904fa1962297c22f0da21ac2044c02d047202243b286070c0618840978a6d1742160c530807d091214ba5d0c12f197e29b2044c02d0cea3a545ab808900f62e82691cde71a46379602f8de49d2b00b433a8e4701121c146bd86570b0611748f64089811200b433a83d70a1514be2d3823b029a14ba747c33d1b99398626e84d9184d32fe7ea8cbe9c8f14142838e008a17369c0368a910cb1022611c850b005a19d4310808900f601f45d0c7050119188630286070bf6188446f88e711aa3b9443f4089805a19d404481e1902a2b42044c239005a19d404482b916ae078400886fb025a029e77f836106ce065c053805f029a348a053cff10765022611c850b005a19d40448e010a0a2e847238427014e160c38381270cb2169c13984bf096e1cf2700c03b007a196a5d0c57b0afa04b46d38427007902262858a931c021bec59a80891742049c8ba8af09c8f08e4530802d0cea196c32b803b0e0e31f4282823b025a33846f38362948711745214e2d802600444464e2580fa01ec2828bbf0af538062858a931136004c008803d1173429c45c41e18cb207840cb925d2045372e4c88a5912bd36fe4e989e3142243ec7434da78cb631f432b4d7b89ba136432b4d73865223ca6a0c0c706c9344e447835e9a1b21ac29782b900e9340e2ff860100e933c62ff860100ed2e1615d8b84997b0a6c126825706bd31ce12e81c8979f1b2c2fe8d40977b2ef431684b300c52f36282918d007248725e4c05106c92ef6318825d0c592a4e469812d0a161c9c03948d380f201ec469402d805a13fc54985c50ab2477c29d88091c012d762ff8cc8952700b482d81188f1f0a441e5878e94cb3f9485d8f4b05c9251695589d49197232c484894514c9230e4618901127a2992446c03d00721502416c0df065620b473a4471a4e24b121a4c3e324690ba6147827b83b2086208cc27b005a0ba408c85c70b860c7c5de85311a2d0a2e4078d3484f70ba40168a930ace09ec1a4828b24e233c2145c68f0515)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bac0a5820c826301148a688c502623c24106c73d041a0b8c8894791a00235dc27f8a4f163201ec26c8790963301ec27f8461177e12247ff490384720ec43848a7a916f17ec3368656911b08e41d88a8a8f2333cc71f423982ae13fc5ab83b10f2208e41f08cba8d2b48cc4ae855112c508e60ab83b116ae13fc3c880e715b61ffc11c91590d2a34a42288fd91f0e0be23ffc4ff02da05a482f8ada8f23003c716469582ae13fc5ab83b117421a543fe8239101a38b42a4c12d0a92006458c469587ba455c009888c84730ec454b415784721a540ab80230e1a180c3ff849712061adc3cf908082af1a5411c8a2b16ae0ec43c891590ffe1c4c24b81570ff2371c1e79195149e1d9428390611bae22dc39887930602393c6468e0e949f125c3899089149e160c5308125166a3f8a45bc4970e2601ec35b8d4924ea1ab428391c5116d32d624b86030302240c704879f0cb1289e0568d8c8fff08e41d88a27079e1ffa513c3b116ae08e43c891590d2a32ec6e3914f07c232ac513800f1dde164493047ff901a1ffa45bc8b722611d5e1d8926a8d2b08e45ab83b10f22172e1ec815715260b0a11cc239076242fa1f7c80d0ff108e63c88b57076208e41f7802314f60acc38482690b9604b46918d208b970ab45108a1b13b2280c2c8915916ae09a48748d2087df1e4411c8a03138e28844ec859122b2489c1d88791213608e450189d916ae0f7468887031c8508e61f78ffd076208e495d8de10f2245645158b570f26452418085cb00f61d5c9318c010cce32d462089c10d2a25d265ac667055601ec1d892bb205a3e148c68cc919e21a547cf80d712a91a5634a81bf14c2403c9144c9f81824a6a3abc757137e327c4d147578f260c1c4c5899b132a46cc2c88cb48b9745645158793060245dc816903b05563e1481e85cb1e520bdc3ab82f8a07b0f845d8800f0f3140ee3c992450b2226fc1838994a05b45649384d9f87c23ca2644c9ff180227f21f7cffd076208e495d8de10f2245645158b5713d628144e48a1707de1c244008793180231042268311141e25b44cf898719124a6c0608cf099130aac6648469231a08f40dc8f8505d6068234ac2ab0636404c94d876519110fbe3c889c9140a27ac6f08b5719560f84620844d12da3ca44cf42399bc21e447fe915914562d5c1d882391b3e1c0c40083e1204640b42c883ef137e1a544be502d96ae1c0c1d8880107c2408c8bb92711ef2078c8c68d0124893b9e30389169b3f456494642398f2245645158b5707622724381928d10020f8465582390f260c4c183831112da267c4c38b4f1b3e461a6f0c7911ffa456451589cd13723b9c95d902d0f260c4c183831112ba263c4bb82ab1bc140b693889da9bc306fc7ce8de1018230ca773c9b913a245643818fd312ba40b48928ee7169e2d6406b908ca05b19e47734ffd8f2245645158b57076229ec1ec82b30e120b0c2a4812d06ce065c7c38c029fcb06fc31a4d21825a0f741b0479194f21e441d890688f232d5c1d88fe51a422a5c54587909fcb2a5c54592a89a430ec454583b116ae348477783e1152d3f561ec8a969e4f2a5c54583e1144d3486690844d1e4d3e06127823a9efb06fc19982da8b97003c02d85ca9e530aac7944f61a37a1e4a7aec1dd0d353ca606d8ffc9daf00d40188f8111e90fbe0ee83ee9d8b28ac3c94e2997ca23d26f8c0ad1ed9367e30381d71ab135ee4d28551135534a627f854323be14ec2288e289a2328846f88a1a96af0ec45ab4c89a29a15f25abc70b253129c653881bd00c51ef6301847a8b970aac17b929105fd17263308be48b8b1ef40a943b18b92172c1d885c5119a00b244ac66f0bf6369a2e2c5cb0b920ec40088d11001e3bbc5138d290b8a32ac1618fe51e3a027c1e7920304d917161d885c90b9634a477785c5213e34846d0844d14f2027a3a4cda115d2439a38ac30b121511263308aa087630ec4224802d0c061c540f28f288be300c4426444988920ec438a8d8e8893171451583b1112a112401185f122b2088c6448749137e268c4e489c316ae327e677898c8e93171451584490be245641d888950046088c644874922b2498a644c5c50762225401183df13aa452433389772166424c4ae8899131d2d5e5508c010f26199c1808ed68e932a843338d7a8be317c41d844498b8a28ac1d888950be2456481683b10c061c542248603125e26e44bb869586221e4a2f8c715100a1d22224c7712292198477543b188920ec4016880b1d890ec62248ec30b8a17c4515844907a229e4385880d0522088c8ac8d9f0e763e1c12fc40d0826411c1cd825f028a0ec22f8cf5d08931c2c224802d25d2202433a827f04ea2d2432e846b174d11262e285f10892008c34a89cd0ee2327c93246958be217142248023044628ac64f91590d2a2d5c4858be50602322460086671af63b5e4e08975051e06fc0ec82129af731046bd8ed71e3a25cc85989589daf261c859896c9af725f485989629913270c620831112ce42cc4c04b5793721e4c188831312ee42cc4ae4695993e45642f885c50892008c1118a2b0e1632247be890b060242cc6bd9272889317c4111869516ae286c50189c713b228843d78f61133a11246f8cee514192d5e34a85f1044617145158b5713ca279c4dd908313d61ebc648899108922e1660089e296af) (q (ReplayFast.packedGroup 6 0x419c2be85810a622ea626d828c8e53195c3948480970b16e474348a799a604c413dc8a704f627325a4ce1b14492ba64f889f90d7627d2412c58d0f9117162e28675063e3e122e2c5fb0cea171400b8e3d112a171438f8824914f09ec6b448958cea3c32438c95f13c231844dd45c58cea3c3440786750bf63804158876b0a0e21c44048e491ff202940f78ac1114e22dc2e288950dda218c58983b51fbe1fac51289cb16922622453c6750bf638044538ae90caa17ec83c48a7901e19d42fd8e0105621dac2838871101239247fc80a503de183c56082bd0c6e3f7c5c688631626119c1da8b850fd21e244f5895f137627844bc88a7134d2e1651289cb140e335c5a4c96f24fa26da574c6591ab21c1c0074895916e1c1444a48718cea17ec700850319bd2136158811d232d20962fd86751af1171645b87050bf619d432d8c7d0e061bb45608a07063e3c340f18bef0e3e18b421e82ab063e27843c4879910c62fd225cc7b50f6e27d225ad20b00c511de0e080628877452c51144398f5227e4502858713b510a64cb89f1104627f21fdc3691ed50d7630182d98cfa238a146c16f0ba5000e412887109e63ac4290884d000610e2100d2a12359074e4db85c5143d044e2fd8b59146a0f345484103887a11f207fc0630512359201dc339008603fc5a4803b0cfe348c780810300c60a6486a8c930212016c0c2810d0182074c22992b6821313bc6718705097a1cf2081c03b0cfe352201dcb49022603fc01d839f020611dc237810921a6018a084c39f067204245c79287056222d40dd84b11e950426060839f021106ee3b38769085d04261ae820115d1040e01d8b4900860424149828d00c606ec0608103116a0b6421d8c5d08fa10a466441bb873e03fc19c8043171e363494382b1030a13ac45a41098076462c5a48c930376018c19c8043043200ec1cf81130182042495b8cf3096a13aa16cc39f096e12e43ed403b86720b64056803b05620fec16e403b8d2200ea56ac9db13d627e42c38ad480770ce416c80ad00862e140d8803b15dd13ae21d84eb002500ee07f833905b202b46c6818516921e0c021803b08762ea403684eb889e13aa5d4c0ff15f10fee16c80ad01fe0ce46c683fb15f12e1607f83391b1a0b8c2048c9288ff27644f48f4718510b66089855b0abe150c07f8ba9088a0b6494d8b6f08fe27a45c289e488ff45648a1847f13b228843cd8a0288ff11fc6814ca99802275223fcc891b7e3a1c60085af14310b660898ba908de0ce402180c1021211fc65481b105b200f4227801315de12d60fd84b499530a646494ba9975203045a4833900861a4414c82191926063c0e94ba981fe0ce46c68af905560fec16e4b4981fe0ce406281871b1912d61e68cf688ff03fc0218339021a0a3467982d91925074e19c80431fe6018c19c8043053213bc646847d087600ea089c0ff0672010c0898cf11bc603040c28d211a52074c5d48d1108fe344469480ff1bc6061402183390cfe2d246918013195111fe3488fab08fe12d47f980629a2303fc6f180430672044c0608d29030a074c688803c975314fc2288ba89a9306ec1498c929a5303fc021833902260304348833900860a642768219192612040c7844f007534860218d210d223902690c0ff1bc606140218339022603042e981d323ce010c19c80ff1bc606140e985d31a4234a20e9c1b103a60042694c043067203fc08980c100762f72690c5d30a0214f22e9c5d302621762688c89d002533c619c80c5030e370207fc69101fd333e13d8d210a2909ee27a84f313bd040e0d882af073e43d207fc0db02060ce402180ff19e209ec6d5844f01ae333a13dc339008609ea07fc1030672010c06080c501fe34a490b8d1108fe113c6d5827b851a09ea694c019199d344690b843b0736018c1498d109a47076c146821899c7115c275c4eb08f9040e081833900860a643488c931a220e6c0d880d7007210ec021869109de338c23e4d218f52161c4fc4d1184320bd42054cf380fa01e4146821900da102a678c33900863704240847f030e12d43c1c39b0f06018a671c33900860a6410c82ab18aa035c0ec8dab089e333e01c8cbb8362075410b4c158bf6333a13bcbbf0c5a09dc2398738977f30543164ba1901e0022585c4f513f52b2e1cf88110fad083e4d089b7041e272c1b5829f0b2b16544ee420f934226dc14f8811159600b44ee8b0b041d2d5e2c68c44908f211c8a44b498bf619cc6d34b198da237ec39d4adb838218ba3a4cdab00b61d22527c6731df5240e36086c3106523161ec87fc911b25d418a895a8fff0c0459647918862198431a47578cce1e52370c18524dd172e38592728a9311ac32e448994b2256a1fac54316910ec627985c482630ec40988ef9005908e67ec888308a6401a0abd1c5249904c60988a0313b2055c5108591047226cc8ac8ec3247d055e3ab8156850f0a1c1fa415787622a2c098815716ae0ec413487ff152d08e61d88a7b0e120ec45ab81311faa172c761823880ff3fec03f42398262055c27f8b5707621524134413182ae13fc1d88239120640046bb813108aa2b6c39b8ce2841b1b8439e413192060ec40ab8239200235dc1e7888d09fe293c58c92bb22b201ec5ab8d530f222b6c29c8fff20fa037c17685430912134423e8045026215f4530900f0b4e) (ReplayFast.packedGroup 6 0x10a44b24de3932627bc52c89609bc327ec27a91d29bb30f741ed800e96ab2d543fe90491827173c0074af186c244bc536c14100c5294e5298a6d00e51d461be8f6a8c2b035c17c44bd85560c7c7cf807902da079c7f841019f0a0aac60981891f3e040467641898bf62e8c31784bd1ef5050e0a181888a0f141457844cb846e41d220ec5fd1c321b2c5e7852f0d5e1ac400790e30ea2141c53686150296132a1e8c3d307a210726a5cd4b1441308629e8c210a711a5634a91fe9baf17ec3388dc29b8f09740e24dc39dba369a555c769155535a630184b31f6635a26e0ca2524b21f0a6d5c5ad13a136861e3800e971f00ec5c74d9994c6197c693806c971f0e7c1968813171e462c409909916fd2e3e1588b8f05b6030c12e8063097e2dfa6bbc5070a0a01ca6b9c4590a81349e0b88d2680ef19e414c821280eb42c4845407380e601dc03a800e9ad31a8432b4d218df6017c367873d095a3482090c1210b01354e0ee86791a4535263bf8ea69a831c1c382800e9a53115c7134d238c06395a690c60318d934465108e83144533ce4058ad0995716247a84c51863a39d2624cd87137d302e3b6919c980f155c3c94aef8dba2b3a532c9b90aa226fa473c9cb026226f245cc3df07c24094007418d80863a4c06f8c4902ca063245ac4f10ec522a658f86891eba17ec47182b30e3e1d9c6e182b513461a24317862d037a107c2108ff5146a00b44e289c3137a1bbc3c391f30b5a26fa44fc7e504de1fa2448c54b0bc1222e2fe86d30faa18b4439c4bb113d0eb61f0800e85a30b141d68974858b0af42b3836b058a0b4491d8e32875b0af44e081ad253d0b4616889d284a70ab41ca8365075a017403082530b462e1a3ccc31f05b91a7e16d82dd0a3e35020abc80f02ad17e634f862c82af17e405381568bf30e543eb87d9097e1e6415680150bf22f040318efd013a405a2fcc05d029617e20abc3950fae1f6425f8799055a22a4129806302ae052c0c885f88fdb1a1c31647eb8fda1d3c3f54799855a0e543eb87d9158a0a243748141238a06e41d643839dbe00a2134c5ad1ca500de3348c0880231b0c1c18d98801f00dc873802904d221cc0098011001e1e6404f88b5180e36823ccc03721ce00a413483111115129e2538510883b107401b90e7005209a433387988e931b4c2fe8c0a806f004c008800f11ce00a41348037013e07a44398749060e28ca445c0110026003c014826910e63dcc3c9487f872a4ad201bc02904d210744398037005209a420e88730f25218627a8a588f3321cc8a4441d805209a40098011001e1dcc45a8da085cb00a4134887305c90d261e782fc807b18d43d182d30fad00a66d580130022016c0078ab51b4200a440a8eb710fe1df456884c10cea36ac02d832505fa0f3c5908ab514c900a604f8dab00b62ad46d080130022003c4738029217600f44078cab1f063bba01ec03d1a6a427a01ec0110026003c47380290692222c6d5805b156a368401e841d0cea22e43b38eef11220bfc1f18c4f0b0a3c5220ec0110026003c473841d016e1dfc4398c28883b00b420e80110026003c47385871ddd00a66d5805b156a368404f83491116004c008800f10124054014926910c10d261958fcf00260044007879905660d22439c0110026003c4738873213e151477748738026150c007801110e631443b48eef0aa620b4445487384d20044009800f11ce154477742e58eda2cb401b8cf3013d00de8a486610602004c008800f006e016c68882e50cce2bbc4394d118602004c008800f006e016c68890d510e53446009800f180e43246d04cf3965a0c44183874899e31b745374ce39026376266fc3350119335e4ee859114493176155901298af037406c8e950071308629b816f1b4d2eae05a8514952b3b045d580dd212124ee51a845f03ba19cc2fd8d591eba3eb470082b51a8e3ea460749138aae1dc427a85870f26308428a4871873e1b7462b47cd80a2053430484bb08422a54031453189aa38921a3c619068d14ae09889bd13ea0d4e37e8d8e869f24d4098895081fb0c7c04640cf8c063382046c0cf17de3c5c04691110cea2b042e2853101fa0d3c879852b0b5e0d4a295cbef1e2e023488886751582171429880fd21e6421a1a7d0f3069d03f60468bef1e2e244c29885c5014e392407e87cd0a5628123e6cff721e61f343e18863944a16b44fc47cd969216b4574452b8b8a27f4489853101fa24fc50040fd8cea1594301852b19c1023633a8ac10a62244c0468543019e1c6443840cf8ab2244a046c7190b8a2fbc87986751226150c2988ac118ba033c4df8b1113563c5c50385c513fa2fbc87986750a621f3449f86b91402226c30186fb1276218c04640cf8cea2b042e285311e2e2fbc489854321e6033c4ad89cb13721e2407640cf8cea2b042e285311e2e2fbc489854318ba43cc15585e102fe25bc5888959019e03f484581dd20ce35cc1eb8cd3a04e36aa067c60703c6329406740fd8f120aac46a80fd162531764b68a0518c227225facc6112dd2afe3038f67209a01dc81145318e320c7c5f78439014e3c5c1558675171a16142e28ac11fda2afc5fa8cd318ba14c42e38d8905f5334e33a8585063e0aac5f78439014e2b047f68abf0af9235648b809b11a93176155831f1c2235347f88b1303c64afc00b8df897eb))) (q (q (ReplayFast.packedGroup 6 0x1ca04dc05701360aac36e8ba1001210c43418caf05b60b843ed831d015a161434a8512858f2e1c893409b8dba1a0c31a405780ae46f415580570f1a43e4341809a84ef03141d2409b80ae1e3487c919b0dba1fb402b878d21f2466c8de809b0e5218b43e789dd13a209dc4d28b8714ee12ec4e7806302822c941da8b6284ef015c8cd89b9237a1e3487c87290f9e277431781b90c5a0d0c1db82771b062aa40fb843d0936137403e8f9684ef09dc8e3409b8fda015c3c690f9233646f404d82c713ba1f3e53a8a6f100a37dc25d84b70c6a06fc63143a5863a0b72163c27713aa015c3c690f90bfa275c37789b9233646f43a283a5170e0b1a1d2c9d104ee27544eb86ef0f9d026e02b878d21f217f461987650fda26e48cd91bd00c201740e083a515ce0b84060809d0136257444a884d13b9225609885a2909b27442c28b8b0b4616a42d7905f1b911fb602b878d21f2466c43891bc8f9f015c8cd874714ee336c4e740c3818601ca394c6e915b509de02b91bd055627443c690f90bf619b48cd86dd0c5e06e4316846915de3aec21e80ff2006273c03980c305ba0c7402282770556030c16e831d1c4e196c6a082ef109a38942b087290fad09de222845919ca273202bc9d900ae09dc8d185c521e509de4ec80570cea203c568805713b22fbc7b4880f0cea1f3c2b385fb0dba2efc13b862f04aa082c14d47cf93b2015c40788948f3336ac4e7405780ae27623a4c5591959055e27185d280af00b44e789d502ae275c3a48057168e32b42b340578a861e6401689cf0abe156434689d1008a27342d58f0d15a2159c8d186dd0f9e277453792eb1e4e29d47e0814d0bfe168c70f84ef00ad1f3e4e8895d137205fc8d185670dba1f7c2f28fef09ce269479b8c628f331e6487985670d1e203c6174799963e00b44e789d502ae275c3a4c80913ba274427ec5ad173d0d7613489d082af055c1ae91a321e613f41cd8f8b134a1a1c4dc87450e9237b43d185c5101200b44ee8e491ca51d261ae831f23451c4619a8d9a8db711dc16d44fd86ba468c0ab90f309fa070403185fd03721b2c0e786d5087a01cc06187988db338943b546d5855a0ac47fa842100e517662fe86cb1d0913f61ae8c0523450d76407815706ba159c6fb87d71e262f0436d814b0ace3e8418f8e0286bb17f43698ac50faa0534031825b1d090b1e79689a485832a6c25d874882af0b1c16081570eca17f42b391a12565055e163805f00c20d742b386d902ae13f4554880f153513f6163805f00c20d742b384fd066a2a745558cc889fb0b04163805f00c20d742b3868d063e2e342af8b6a86bb1a1c07f42c7a1e61b542fe84410fd90b0630182c121e61b543378d648583180c36c82c70cde364c316862f0e2212bc25d86b505821f6c1a8835d11fd0b1e36c87450ace055c56589a513720b042488a9b139e200c70084fc85831b6456589b902ae269430187450e8e1abc376870d19aa277215dcd0d10d6067410ec2bb00e5085626f816f001d028e33c8a111aa6077450f85ed1dee0b0478089a10efa31cc1948327144625bc006821d05fe0b1c3b2908d01ca038405189ed2122197410a89b723060a7c3b184fb13f6417c26f85d8842b077433c8ef70582087417f8d531e0231cc1808329064e25bc163908d01c2424432e8a2301ca27b42a780a30c0e074477f8361051e072410a846d174e1cf43e78c3b14490b1e16082ff019a288c006865b0cb211146a080e702ce05bc4f6854f0a4a13c427d905f13f5087677b82c11e0231cc19089cb0652288c1808a1113421df46a98a1f0bda077433c83b51cd6196c32c8d590a16355c4db9183053e0dac45a8a4b058e068c05691b5043a068245ac29f001a22d2735cef705823c04639832914460c844e5832712de0c0450889a10efa07743b286071cd635043138efd13d939ae8da83d7015a26dc14f8e6a98e7077433c8d6120ce05b465290910c0e077433c865d204e003c14782e9206611b4639873c9e033bdc16081dd0cf20c6c5a7908b011a05b46528a2324124244846865d01ca035c4f6896f1e02115c03a4f0193963bf67e98a069def19e40ee86051ded3bee19390b69ddf2cf45124edf8bfa18b43178aa911fe232426e86b09d87006400a92b70c9a18ba6f7c6ff0e02003a6efce2520a51c7636586cd0e021bfc37d86fd0e3a003a412c2ad06c91c7638f871d0dda1ae41da83cd07ae3b7c7618ddf23023c344128787138637bc4cc4825805a381c4e589b713ba27ec1b688249bbf0ed437683d71d86377c1eb8e070dda0ed43f389b69bbf0f5c1da86b90dda1c7438f83cd1d863b7c95e83d71c0e1bb46ef4ec3944a46448ae8ec29dbf458c78690309d871f9c5124ea788721f0a72bc4f513b538fe331919c9c7b1d94719c6b109ba1ad26eec70f1bb938b63b2850109fe1ac435b84b309351a7e156831f0d3d3896281850100e5386e1908b209c230f547b14e0f80f601f41f14e0982fe154c6f0ce490bc135762c389fa841f27741948d71114e083c7d089dd10220cd46b88d5d1c92023408c4d5d866a35c44f68a070a8a20444e5808d005a27ec2c38a9d17e9083e107802d1aba27ec50385871bc1083e6e68a07011a474c2c389fb0112083a524ca4920cd380640189d10b5a27726fdc0a7234216826fcd0ef12ae2654630898c8853) (ReplayFast.packedGroup 6 0x26c82787a3007a2bac3ec83a30f42157c2ac854306020da478a86e50d9a1ae4105823d0262172c14d842903a6176c07083e10e422a5c2d482d102e6256c4df898d1372208c4de417382e615244d7417382e611cc4cc423d934208e42ca4173853e0b12083c9bd076e26a2055c0ab00e5026e01e86e5101e026c39181070ff61e8c1ff82751f420a6a083c80f1f42041a095c7bb0255041e0b9803d0d9a1b9453b828b1c9209ec04d872315d605042c2880f126e3da407e83f5064a0a6c13a827304e232fc32e88d90bd21d943b38605157e11142028107047a1d542908ed2847b008c3c787628137203c3d18329013503863fd81710ff1026e04d880f0f42150c3d1820b007a038411e8d3908523f3c23585db801e174c3858a8288d71f7c366830115d6051c0a080510d7211ac53383e1152e1fec2d4872124a61524168c99705a226b22a4c47316b6262a239c045114e008c96382d1133625c43328bd3088a206c70942d1853e0b42235c3d3082110a66ea8a8a85d7050446c8361033a08ea11ec0e102e700f4105809b101e1e843728a770b0a1ae456888bd0ab239246fc8173047a2ed44bc895512fa313c4bb423d93aa27fc4b38c4f13c9068652c896682e710a44e940e1901e1e842ac81a10eaa0a7401e86cd0dca29dc0288aeb0282203c3d18473080a026c10581cb0f42052c0a386e303a639242e8823905d621cc229846b0e822e9c6a086550c9e08f4070817285d70ed417585490dda1fba11cc9b7053e26820d0c03d0d9a1b940288aeb0282203c3d18473117a026c3d0814b028e29dc10585850dc615640d081d38b961c0c67a8b93001e05c43fd41a184f610140e58e490ba2176c3c781d310e6114c23584670e822e9c6a0864f0caa08f40b9823901c3068401cc0e1007121ce79888731c4e19747028765157e0bbc05548738e42350480381731f760bbc32d41d380460ed417585490dda074a3c7c78f140e1e244f0478f9ce647443c48dca83a71fbc0e945db9cde34ba2a4c5490e8111ce159836107ae0d947ab82eb1a82067c32c4405a0aa26c43df89f485cf2c2c4ee412b80461d8a01ec12b101e1f543eb814d0f461e842028063154a095c3a1846b007a04c408c865b05ce1dac6128e468257203c3ea87d7029a1d943d0840500c637dc552904104ae1d0c39d8dd31f7e11ac01e8131023215946a087071ece176c0954405901e1e8c0a6806125ae12dc2028c631bf634f41d4420b901e1a0436e84730f461f543eb814d04ae101403184bb096e34cc1058c628eff21cc3ea44738dba1a0440787430f421f543eb92d7029a018c239825b1a651d162ac867b08b229142718c208c2b202c49145a58ffa0f4c007453180e6003c721843d251d0e5e1558bdd01be31546c441f780f21e3a037c68303ed006e4b8830d12aa1dcc7278301001a006c4bd839712e6000440683cf00de25e42e5864717a101be1e7897d0a3a05644c38cc300de1dfa1cbc97d1c9e0f0c1808971061a25541598e7512f2152c00d897b001a1d14836401b92e20c344aa87731c9e0c040068131000225cc15983c30c2a25f409889891c9e00344b88773000225cc1e18301061a25541598e7512f216bc2a58397112a42941af8127025a29b42d289831596495c52582970456003c6a09203179a290c00d85310e792b2e0988989173e2602536c3c3056644bc59a8b8312fe292c60089809497495c17b81e3047522564be81311312393c00689710ee600044b98369071e22544c348b593061aec4bf48958f5a3c7c4bb439782622624727800d12e21dcc00089730b0a0e5c4c387ad17b6393c00689710ee604c4000897305660f0c44a8301061a255473a897912fa42941af856f11fe22d425d89771a36198431a902b201230aa45ace4f001a25c43b98131000225cc1e182b3214a049c2c2897d13120c0418689551cea25e42d7854b00c60a5c764840a912b12fc0288af0872f204c1cb45a58b4a1864901484d82ae1fea3e7c29121ad1dfe6c787030e120a3473446d5873e0aac89b42af855e1b523a2c0cd1981187e66e8ceb1a56003a2fcc9911cca16bc09889a0858f10fc31940d781ae09042fc807280af05c42e9402380ae1dec3b88023141a43cc2b3868d0ef61dc4506809b901e3c32011c02300ae1ddc50291a30ee228842e2802d0d023adc5c681171392150c2ac896d02fe2b52011c02300ae1dc43bf899d23421b7402b87710efe26744078681013634cc316860117f1026e22080570efe1dc44ce880f172a1b7401ec7d51d121f5a011c6dd0046203c3408ba10079008e36e80570ee2008c04d8c151429026e02b87710136008c3148a1b10e2271c0e086dd0e8a225430f87cf144621343778a77058d225601186dd0d0618b2426c0570ee222d451146298d0620c2129ce251855008e04d81c1037e015c3b886290c46008c50a82530df62132129c0570ee21b7443881c10c521f3c31189c70372015c3b88a2314061d146808e47084627dc03980a904a609a44d9402380ae1dc436e88710136070431487cf1446188c31b82ab112a22d453b8d75170e008a45ac0570ee2286c50184fd13ed22563118629038206fc36e884d0dfe22546c188c9155122561558395170e48e41b084bb14d9213643886dd1b261abc5738a77119201f427687ed85361cf2158c2af0562)) (q (ReplayFast.packedGroup 6 0x336e858850099af03344f58a0522ca330266accc70602335c4c38cd51391335e6638301116a335c66a89c099af22d466383010d76271466ac3110c7a3cfa663ccc7116a32fc1878c7f198e32fc45a831515fe3cfa616cc2d132d331e4c3896d062a3cfc184899f061e33144e44cbf92d21aec4b24cb58cee13b439c4923901a1c0c4914cb193ba32b61368a06993f327c0b38014993f48c40b3813297cf177c2f084a517cd317e65282f698a319cc111423384660392618cd2316321e7a2dec5bd07761fa21aed22506b9256692189b480af136c02b447398a225642398675102a0c943d5495988e619d44d28c310abe15644d58959226a317c4d18ac12525314601e8c33136a008c6188c5108e5317e01e8c33136a008c618847307ca314607e9244956b0c7c15581e305ee2ad4621c16d01d130ee0c781c2986300f49174bd38b6a33e2521c67b09fe11c2239c9a5005a26a423989b716d2256452189ab0b0e16b457f8c3094872da44ac89a50aa626aa239c03d08e645ec2af8559134a1a345608a4288e711cc4048f3888e700f418f89b5005a26a44d2858d08e510165e98404986726d405e81311bf930c663089a290cb00fc43284e8985f19a48a44a3d853220341e78b6f181a28f40b090a0981b0f3c190840c97f330044d64bef8226133a5e9c13123052f4660089ae979b0c9c2ad818c978b18143039216978300e408e80aa91f744a447d4bbf8a9a17925d0c553239111fe515847e868f04c41a34b098df632d2580c2b1257d00463bc80108e1b1c3488e4881856a2202468c1291d4909de155827691071e24468411982620462391c13122a517563b992468a7f0acc70845018556314215bc70d18bd048e44180c9856a0322039c12300e5047608e8072825304a403940e581ca01ca05fc0bf00e503060608072825f04bc03940a9815201ca050c0a100e5027604e807281930adc03940a5814a01ca048c09100e5005e00b80c88267005c0994015802a04ca074c01501d1090615581110a02173c2e6806d0481140615581110a02140c120c2f918860904664453193662c44510450387c201b2280c2df18f20aac088807b00fa115439b90b50a622c240df81e685bf0aac0888c5101be2f741f083df178a0bcc85185d503ce327c03941118ed2140c71285010e460bec17c81df256e453c17981111556062e22a855b0a7d044671287690e460bec17c82df07c2140c1e781d51bda03240c58b010ab60442580c131160227dc4ec899d1406208c4b54b018d2a1c841d5c0230f250b7e3b4872305f2140c1ec82fb1c4a077c179914f079e0ed428092b703aa008c16f82db1bda115429f85430ab61c843c98b0085bf1da439182fb1c4a077c17982f9229e0f641e785030a024adc0a482df15160eaa580c99d1366271c22a8a030a7e3b3c2ad896a8e47389428187690262039c39183d91806065c80e8d8a8e471c8c71280df18f2039c28180df1c562c0484b8800960338941da83cf229e2c044ab895b060e25748f4896296032c04682898d06262c9e8f489949603263c4dc830715162e3a391c52d1c4a037c63c8b271c56039c01185010a061da44b589d9133a1c8c4d980b71602271c66183cf14422ae4606830913091c8e09883d919621c8a109c1b30d16084a2a4c53f0a7a173c2e68548972b27e450285ab13d51c4e01185108053202c66387f90ffa1c4c1e98028972728144e4817f12d92b1e4058ac6971f276c7e389a49717335c5034b5b98862ae40394125824a01ca5a1cf8501860b7205ec0bd1c0e26d259dc30119392c2e0a3841095e31c9c8548aa295af08744494ad1860e47a2565c49721c9087615c821c957f0c543c942598ec21d342a88514811f0e3c04787d7097e103c206814704b2018a55ec39f171e1f5a548c76705f6066c7cf4a8381ae3e7a536c33d0abe19ec3d540d981b24232416c32b01be14dc3b48ad71c4914de195855d1d2628e4230853702e229b43b3882c8a6f310c29b4a6d8aba28e42308e9302e220b454882b5056e3662531c30f1d3114de53185371a8d142e0b8850a820b11640828c251c4a11c2525c9ff148b30c45034983967627aa3a2cd410cb902260168089067e3732238c74516a102262608983007a04c4044802308e1290e95889589307337c016494b86523d4a46cc1dd0cb9225622f8e0490e716bc2f2480f901e04c40539182903727143da89ca901f00f432747a187ba003a327ce1d0c9e287225cc4b9143e1eec4fd478f801e037429f477d8f523242391c36720360d7a16cc7690eca0b62390c72112b63bb44ab47218e420c2418289748e43263418789708cab173478c45958b2a25b2327c7bb13f112264dc8489137d17a64dc895b1d7e26322caca0514b2276a2a4ce25046638b2239c02308d737f492244299aba2772204c5870bc50ffe0668cfc87eb047c6da836102da14fa0ebc1d715790e8e4e5878913750d7630183790e1a33fc0b885d31296137c61342d18efa347a162cb4308290a2e4dc835d1349082e030805d0b463ee201ec68d007905ce20481851bde462204dc023239900f6105880f007a2bac04d8f15209e1f641b483a323421e8c3d083010ab2157c0b9828b0f1226444d389e112be3b6c4dd428b8fbe08f44c589a51c9a342c4ac423d804600020e9c07b00f21c6a0b9d1a1101e) (ReplayFast.packedGroup 6 0x229c0ca4bf581fa318c4e58a07063e31a468b910b005a10a42af8e4917e931a618f85591a2d318e82d8f4913da281c4b7854d220a318c58980cd005a4372631c331079a31a47cc8c6298d30aac19884a189420bea631c0e916012cee59d8e06956b2c4423940a1863e0aac55a80a098c329442654c3d8d621ad426e849a985b0d7c1eb83d5001d2d2603084bf18c52cee0538ff695232cbc4ef4a8780464b9a509c28d05fd282e45c908a927f030405548e78b561792318c631031e3a2a46bc4590cb921f61988f8c8f57111459d47a194d6245a35dcd8713f919f64de85891391189e15980df1cea3e7c548823721ca062c85484db0d6d18563378e668bcf1bec35845db8c1e38dc3318d53143114e629c886b0afa160426d800e8a7304b454344e98b5616bc473405380c21b9c02940dd9d82156c06e8dd70a71113e0548c1688030a0c8ed40a18ed6245c55580a120e63e6a1fec58d16210f4633e8b5887071814072433d8e120b963d087fc82f7162449f40418f8205ec79f804116d232fa020c0411a1a154c20040419a1a1f040bd8f3f008231fc1728b490c4e00b4574858d080216b463042e58f8205ec79f8627005a2ba42c6880f008231fc64887c102f63cfc404868d1e1a30b20bdc6270f821db469e82e500821f040bd8b4902622ba420085890eda0f646a142e58706010463f87c102f62d240988ae9080216243278c91185a0cf465f833300861a448598cbb05563ca417282f909da461c22784808707010463f87c102f62d240988ae9080216243278c91185a0cf465f83330d221ae41c1855b07a2343468f85d30b52055c2768f1d0e721aec3fa82ad1c2a0be21e8c04118fe1f040bd8b4902622ba420085890c9e324461683331a1a3c7435d82ab07b24b0a1c1c04118fe1f040bd8b4902622ba42c4864f192230b419e8d9f197d0cf6020911b18fd0a461dd887c82f734340bd8551080105ee0208c7f1a1a310465f86270f8244b4596866120560c041838043185a32ec20083e71a3e03ce2ad8e25031901063e080411e7e331420087c100823cfc0798b49185a3434313881519de11cc30a85770792320c38483830bb60a3407ac16b0b7d03ce3e080411e7e10043468a130f0e1f040208f3f0c4e00b45748d0d01e6205440786b90fca1bb439c84e7187a150c2a987ab067a32fa079c4010f82010479f80f3169220542d78d351a3d03ce20087c102622ba40208f3f102a16ac1c18d1e8083189c1e8902b0cc20ff468f8a130642331c5968185221230b40208cdf19ba424c07382e4808332fc50983d10cc6282c313902b0532199c33083fd1a3e0a4488387c108021db40068c9d0d7201f426184ed0e7a343487b80f302f602d448f82590a2a144c57485f709e2010467480cd01e903ce50983d10cc643dc6868a0b127a0a4488384010eda235c64e890310ce13a4079800d04b2144c2fb803e89d3327446b8a1307a2198c50586c3127a207c43c84e921ee179c20041858642156c0218881216631a471281851d2639040074cc79a5610021e8c3d108010ff63e084010a9644b43e0829116920ff45098c198cc64502148c80d0802189c35c829118320f4692d8d0c85230a444068a1309da0f443fe429188021f040988ae90b12203431386b91ab2139c6ae8d1f18260a44385873b0d22331a6aec5a90a96177a6acc4010f82203431386b9183247c46098d1f0a9644b2609c5cd182534f61fc90c49a73088c39c4a138c4e284a699c3f923390e0e72e8655070534be05384729a57154468646bb93621aec4d64c9d8d8a1b0450544d989be13642bd4b3b8f12369246ccc2701ca0bd4302865e912b19e446c4627993a225468f87c10c4e0fe46ed84010f822cec79f4c9d912a347c3e0862707f232fc6958c9d1e7d34ae44a8d1f080203f4616850f1a192cee2a58b2c912b19dc22c8c251676039c44a4b3b8f82189c33b8459184a38941fc853d1a1a1564200826d1e7d189e35c87c103ba048c3138b3b1a3e039c863845905fe1d946934b3b8f821ae423683291e7e0c9c59d8cbe8c4f11b4190832903ba409c33b800f1a820a3c39d8627102e174c828446d83ba409c09186771ac2419c0b6800f1a8209d41748f2f08da1cf2685d1b9235133e62e385c3001d33a6098871b09c2170c2a04cd58e76374c38d4a1394121aec5094ad98ef22b62663c7c107f223368158c0a87c319d44048ce90e063be4583873907c213544664c198cc23ab481548959a8222540724a3b864e306206cca3b0a7a14e406e80d91b8528ee3b28a3b1c49315e22f846118ad306606f8a4920ce117c06448b585321cf2200cd2f13f90ff628e85af08010fe61808cc719aa22d415583f918aa35041fe8af924ae0bdc00781e3230e181469443fd87f2331c66a88b5055631546a086b921620ff465a44019a5e43ea1feccd5116a0fe48588cc7055631546a086b9080219dc60c43f9916a0aac66a8cc706021ae467c850117ba39c40c783fd17ba1404738818f19b6037c1558d0b07f20b6a685c61d031533e667c8d0b1e7e40ac68f8d2b225934be35d8a009a5733e46858f3f0a8e34322e0c5c11fa1347e4f386bb13c5342e66a8f49198d22d667c8cc719aa22d46858c2c9a1b275c35d89d29a170c2c7a48f3e99f333546638f491f6e3cfa66fc3cb079a003a66ec2ab23c5)))) (q (q (ReplayFast.packedGroup 6 0x186410789ed0192337c80c420f83520b9c0468a230eda083c374c5db0dd22842107c51d011a211c51141a985ce06a455484910e3a35dc7bf835b134208a430c808d14461db414c820f00ba06f412d8c7f1422003c2ed91b719ee2a148ce420f9aee2684173871d0c32018c092820f14be25bc06491870155297e0468a231a0a2772107c08d144602fc10789dc86b708a4173808d1446354c5678a191422198c1ad422993120b9c0468a2314ee180c37d86b10452268447f8a5f0cc218bc71b422994ee180c17386fb0d5e12443588dcf0e3a18641cd8a79052e3ad41148d77001e46dc81781650632102a53cca770c060b9c37d86b10e3a18640468a2321c629e41ad80c30cc238dc0c8862e94f31bec30186af09220e6c30c82b11f490d6e046835b144529de0468a2313122864333835b8eda0d6c8a44a738bfa2b6a52fc76d233d28de1558fa48e3b005c508808d1446176c3e0835b2259131e3018f0e878f131c2f0435b93ba023486c8a2285cf1b2c508808d1446176c3e08a36819727b404680cb144506a615981a905ce1d94304860b0d4a1a9c0978bc90b010b9e0d486b905ce0234511876d06b608d41e28d8506bd0d6e0d4835b0d9e382a1adca5f1aee06a435c82e70f820f1c85d84970e3a1adc1a6835b0a7216146e0471d8e3a06a252fc1a9046e297c5518def078e497252fc6a1092e368452e41a993ba023451181a9140d28de391912c85cf27743e08ff7220e381c0468a23140e0b9c0d4c1a9068f28442ed925a8353005c70c8bcf0c3206a485d821d09220f1c70542e7811a288c2a886cb1422176c550420f9a0a25ba0d4c8a5068d02360468a0705ce00f46b789dd041e06a459b89a0841f0b9c51b808d940e0b9c4ee85590abe083c4b78b8b011a272c0d489a101fa00b47044a419906109e213871f083e32da45ac039001d1ba62fe80ae8c4b24344678a408c4717f4539450b9dba142a30aceb7137910ee1b987c106862cf447d86b90df630c435844038c06179a1e8c6791f45088e7128ecc83f70aac5ee8e711ce9032e5f289dc802f161406580170262029c51291c30b8a00b20dbc1bf06d248a200bc017019704c453b859f036e0a248cc8d7703f6032c2fd8d010c2a19cc615843a83f706dc53b91990b3e04c41e88d2b038206f4127825b0ece17fc01e8a23229604bc1b240cb8262088c20182e6802f04c400b408d89820b9a00bca2514462774656808d03f6052c37480cb0bf6005c64141ff8ce62fba065c1ff011a07ec0a586e9060204c452f802d1b22032c51190bd24563c8c66f41ff83f6052c098808d134218941808f5d14be00b40658a232456337c0468131134218947ae802d144648ac18081fb0296297c06586e90c4607fa065c0cb002e461c450c0c905f11ba652f8d768c4704c404689a10c4a100c0fd814b09aa2e0c45a44038d12088a1e8c1b7051218d20ffc1fb00f60f0c8a68131011a26843128f5d0296160c95d84b109a2018c149820c83f704c404689a10c4a0c040fd81ff144600b42fd8f3d0e3e0f420ffc1fb0d7204c404689a124560c344b781ff0eca1d9c2ff8601230e02ac8368125136e0a2477741ff826202344d086250f1a314436586b91142455451287731e2107ee098808d134218942c281fb015e06f453b8a2503fe288c62886230c5907fe09880a7238507ee09885fb03f600b451141fb8c0217fc2fd87670eca04c404689a106021e34915830d044625bc06b80ab05f20bec09281fb0c6a06dc31141fb826202344d08625060206f40fd81ff00c6043420192d68c4b0b9c4c4830b144502361808131011a41fc53c81c1037e29dc173898914460c5468686250dd225bc02882cf097618b42fd8a8294f31e141718051015d0236180813114f2288c046802c94f3052c098878d14f206e40e081bf00c6262425f84bb062a34344b78cc50c5929e60a5830114f20b6c3b38b83015d29e63c6813100a202bc2fd85ff0c02088c060863512de12ec189839b13951ba618086251f1601441cd90110f0a02ba312c30105560b72311c131057a0c34185922b12de26244ee8625086204c451281851a9106de25d8131140e008c4ee8d3d0ece17ec311802d1446154437489a1036e27b44858a7924551ba66fb8f8705b506de0988d3d0bf600b45118a0713ba154421885850a2634f43128a770dd206dc09889dd015a02dc68f896e9a7b1894695ca77026227740118a0711421ca417389891342288c1858cb89a3f35dc3b385ff1fc2156c055856b0a753436336822299d319e41114c958ed232547124cc79fc202aa5f7c12317dd33162ff80c0824335dc0a68149024212640554cbfa4ae48f417c4c9d84b605240314c8381921daa26cc321113a0be467c8cdf09b2150263fc7010d6208a48714c639fee029c05e4c3f88e211646128e24987b11042414bf58d5a01f446444298bfa3b543698aa90c5a2324220843d00fa1ab461e42e785ce10a44d087cb1396171401e8687140e2e2c0168117063e2e344b78ded0a86118e0bf8de0885300f463f89cb22f63d2482d854312de27b44ee8b8b187d0b9e5fa89a118c60b9c01e8a2485cf2774503802d08521f0459d8c9113960b9c7a4846298c72fd44d08c63139631fe01e8a2517162cec6484c6398c631a640a8ec698c73d245fa89a1140e25bc01e8a2513ba) (q (ReplayFast.packedGroup 6 0xce4646406980e6018a023c939008e47a449640658b5616bc1a7404792720b9c023892900ca2544098830712420c4c48c8069126214045ee83df0a060bcc5458439038d01a6032834f1272020c04388e680cb24e4041808700ca21cc49840678f6a1fa2032c04712520c4c48c8301006e2474025c88101e5011e49c804712420c3448c804b129a01942d48cc312a216bc2d689311caa24d2025c04712420c3448c877312720c0402589510f5a019c2d78931125a3dc42c88bd91249019e49c804712420c3448c806590da00dc48e8691006e24742a581851261012e01b891d05321f7c4068c0d069e0da42c48cb2809307748138074808f00dc48e8301008e01244a6893905ce07c2024c29923160e7c4098b61082a0f348554047806e00ec48e40378312252401b8931008e152c49c4047806e24c405983f6806f06244a48403062a2464185892109b20c040328067009201a4023804b006e231c33381e917ba07ec0c780d10c962532287c2b3206d0fde0c4894907ee24a4188806500ce01240348047009600dc46386670813008c8ce43f792a20fdc4a6880503122524201830109b20c2c18a892112322dfc1cf87d30fad100e4968939031225242a8802300ca019c0248069008e012c01b8757118d0fde0c489490eda0194033804900d2011c0258037118e199c2f3425b85562fc20e5c0231cb224b20c4c6e903122bfc49441c795ca24e20c4c18906020c3c31e89188313100c490803703d20fdc89f836906da0ed449282ad180a3fc40c781e700fa09e46164101826210e2040c31f02022e3201bc6311242071c4948037129200f4201894c806f18c449081c71252072c01b871d010100de3188921038e24a40e58037010310244a640378c6207a40c481930386096c01b866d0ece3a2c31589210ee600343b48a75000230ac49240378c6224840c4804900d2012c033804700ca020446581e9006d071e318892103120124034804b00ce011c0328081119607a428789490c9a00de4618037129a1c740c981c68c9b18c4287894903121d9c0f4866d0c9a064c745843d0191193631889210e3a1e9c4a6450f8c62248401e894d1272205474789191a6a24c4287892c8c630aac0c441cb8312072c0c484d912920c0c494863110221b4c4a64631831213644a48301126d136618581cb855624820c4c18903962524024804b00ca019c0348047118619a43b785e6839700f449c894d09b234d40e544d9807a253440a80fd1252100c490440986fa0fda0c4c631031213642fd86710cb6389c6a0818f0e0625442048931129224e42d792008813020c04380e715ea38946b98935127224b42d4840889b319c42fd803d1cfe24e44a684d9187e24c2318c459126219c40c485fb03d219344a4803d0b8a24e44a684d90cb218c40c7862b08ca445c0e144d98dda1c0c26c40b3816624e2326c5fb08b224c42228671125a19344a687ff0e2a24823ffc6dd0a8e00348018ebb14ea24d45c289508c9b17ec0c4806f08a6193449081c10372018c06187ff06020c4416e839d12511e9e496864d86161ffa0c4c64d12920624490830b0f4e253449687ff84da24e23d3c189124219344a4871d86160124034804b00ce011c032887b118606b43348eb88c9b1934374c03d129919360c48921080624a4634864c8397072c49846d386122464416864d926224e40e5c1cb125913665348950839715140e5440386fa0c0c1fb4189831203f44a441898092012c032806700d2011c0c488c3080625343b69119185d0626201894d223225043ff81888807034488c83aa855f1dbc61740d186020c4416d839f1251032e02087c2810303444a680cb0102100c15784d91292192e3b685e792720b9c8a444d9866221f43d385431272254490d85af0ab224c2157c4d9055e252226cc40301960344040894d0c0619a449e86cb055601bc2638a73065e24c455b8918880724a415789490622131c498890b12590abe07e808083e324b40e5c59115c9021641e8c9e8103072c490806900ce0194025804700923aa446180cb010207346914081835a021404081f106060c2c184892912923d2448c42298cd247ea0e5c60303d223fc11481cb04ba179a138c6cb080508a60f488ff019620c4315840281a3032c114893d11160344409892881a308a449e860301961b4c3168ed5007a252418882710e520abc068835b072a2e1c25d892d0b46242c0a58931192a414a1adced50852034606891ba84e307a40658229127a180c3698ed511fe179a114c0cb03d200f44a4876f0cd2083c409892906224672107c6030df61b3435886af0e761ce458c8271095a0a6c0d4caa519c5032e114835b041e0c04338860303d20c4418a830b12522464490839f2316402c15582db121e315428f80cb0352192c802435b8ce208a449c8db705cf1544496420f841e08a633d8948841f0124025806500ce01a4023867110be230a0d4c6030cbe427417d40cb8c0619340f181e50182003c24a86ae815f023451180af0bfa180c5088a19019625bc30d8a068197023451180af0bfa28442ed860b0ece1d9411482e70e3a18640658fe109b102be11482e7011a288c3b681a9015e28442ed9149011a1c8c51140af836602ba0d4c35b13420b9c0468a230eda06a4107896f061a1ba48ce420f8e3a0b9c6bb8f7f0452) (ReplayFast.packedGroup 6 0x1a374c037005e398a035c02f00d510ce017803708651b4e017881c8cf700bc01b8a3e8c9b00bc01b883e8c9700dc017883a809f00dc0274631806e20ca315c037103d179e01b882e8bcb00dc5c445d99bde31b2274c9bf09d226ea1bbc7ad1dc616e444187e91d0e00dc01785eb0b1a1eb431d844b0f861b1c1bb454b85f6310c17b450d9f36485a0f8c1f11865123e158848e8a0741ac03144d98f1a3b12247c0c105b90fde4e785ab13a10e0e6fe87c6867f1ae46c3403385622d0a018c8b902460bda017c031121a008c4788033122a0cfc46e8555005e306c476404b88b219fc19090c7149230941c1402f91e200c4486833f11ba012c470802f120a341402488e4867f012c47088f1005e241401a83f6809723c4018890d009619843348901067e140a23ccec30cb50fde018890d001a0fdc47a441598aa0e5e6a09084866317ec198433f805e24142fd8031121a0c54185831111ba23944768331855601bc234832e809723c4018890d1c5200cc48a8031121a00bc482804b062a0c2c18888dd11ca23b41cb850111f20ed45b188fc809723c40118031121a1e542a888fc80670cfc472804b11c200cc47a88f1006224340178905066223f42a88415004e240220ac4590bf63a8433887170cb63fec6d34331806224341988311079e23b219fc04b006623d40178905057a191a025c02f120a00cc46088f4806b19fc51d403391e200c4486800d082900c601888ed005e241433d88fd006604c443e880b11f22394478882314da2372019c03311ea23f448a85af0f1200d478188f0806300bc48288fd006203f4472403191e200bc482803119fa376c46e4033805e24142ac867b12960412017c33f11ea00bc01987490066240402588e10cca11e4180831f161a239223cc033067e23d4017850c809711e4019c023121a00bc19f88f500662454025834f972206362e58c128097063446e890d067e23d4476834f06020c4402588e0869f243447e91e911e106364868033122a063460388fc831b03ac1868313062a23944768a3d11c100ce247833f11ea0d3c06f818d0ed2389429388e10cce1d5c26c830105f6062c19f88f51c4a00cc5fe84db09c6242455190608a4f0c9c440418d869e0cfc47a855b1472114422a80c909b22384193901919be063226cc48f069e0cfc47a875706020c4473a8cdf11d9123e47e855111e10d3e46e848f11c20c541a78756891f237424788e5069e2262247c34f18021e4c480831301a223b21a7c55711f90cc618a848e805f23f4017852681a30cb40688685037e0d3a017c02f09b22394198890d0cc2199c33188e1120206fc19680d1069f0e6c07cc6df1b7100be198890d005e2384333833f11ea1364472854b12220d3c48085d9081100be47e833f11ea1364472834f1202152c48885e511ba4a6c05683310bb2243401780310aae03e22f2d29b063622047128b5d01811766476890d06020c4c18888dd11c2220494d80c10bfe2bba1a7c331121a00340198035069d152e198890d001a00cc01a834f0f8223b426c88e50662243419f88f51202152c180831311ba0b7c40b454b91e20cc44868503a3d223f226cc331121a0cfc47a84d911da140c186830b11ba238447e85270a5319840c245278662243492d88f08a071364476881311fa2444198890d04da23c226cc8fd11e20cc4568890c866320241988901122a1e1c019803516ce0cfc47a86610cca23841948c7689af294411b928a86630cc447284d7122a04c4401880b11f2244447e8cab11d9135e1988479007a244447287790f0e1f7c19f88f5006600d4340800108e6191448486cb1062176447f85fd0d621ad437f8421119213fc56b4331866223f2247c50111b90cc6478868708f2238419f88f5005e00c45f988dd0aa6123c1988a6311d9123e19f8ded11e911e619f8ad311e9105628e83f6880706fc0048634867f0cfc47c84fb0f1600c401a85290b5623f219fc78b006200d40988915067e243447e854b0a4d0fde2a38ed6869f198c5b3433f8c6e00b2179c6710bf611645a8865b08f22e8c0c784d71c4a308213ac677174e09d458340a1863e1da43b280a111aa3e7a173cde3139d0b2e6bb81250155083e15581dd21160c6c5a78ca5178a0b720f8cdfd0f7e27e20b9c5f91329047e11b822f0252047c2478062810f01ec61640838d9a00f44098ab1133a1f5c55288130d9a00f42778173141a020c50a8087130a1a4475e40838df6020a0b9c5fd1f81021e01e8aa509de05cc0438a2282e70e84552838f10261b3437e91f1153641ba043c1ad010e00f41c781f113d22a94277803d071e26cc14f836913b2008c366894f059625ac056855b02e632620f8c03d13661ee431b829f13b2008c28e92a483971a447d140839026020a043c813007a2eec2f585ed142a286c041c6770d9a3e8c1074065807a27da023c439192100de0328919008e252401b8a9d1239019603289310106021c0f8893880cb01940238949006e24741798335067e248448c802d126a072c49c4065806e2474023894905ce3d4c2a189390106021c179893100ca1792179c037123a011c6b8894885cf00dc48e8047065225220f8c065177d071e1c78ce281bb389422c80dc83131d94712818f0c5d03ce75e8d2d154a1f5a059c2990165034634581bf05b61d9c5af82b08167))) (q (q (ReplayFast.packedGroup 6 0x276c1798431023210e45d041198d0e13fc08c85fb08e10bce2bb854d0ab245ec3438117172631dc82c8a0505e63a6c01684e70872218c2f1454d8aee153475b89c9022e25b44f58a2513b628142e2899f189e10e42dfc0a7258211ca2a6ceb7022e25b44f58a05172615340168ad48b374a6c7cf45778d1a04c467989c90aee0b344b68b95140a10e463a89da8aef15dc346813118ee0cac18f899f087216522bbc1311cae011a2a9c5090fc514ae0c781e68a170f6452e443b90122c1a210c07907ba07421bcc5ff084218b207dc6df249100a601480fb0f820de43ef8e49005a029c07e847302e60dcc75b88fa86f303ec40a85a9011a04c42a987a908e60de43e58bd702e50de6046813100521ea40118378805316a407d80291c92023401680a70c0611cc40a80fd0cea1bec691817316321e7c138843a87ef04fc64f40fb87ee03ec4048e4881f7029c23983f70b52142c295802d0cea03f458486fb0c06348c0b98eeb03c6003c6bb80fb205d142e2748131011a029c23983b723ca142c07e85768a1713a4098808d014e11cc1db83f70d1e00b416c8d5303ba02242858faf1482196a285c52b02620234285910f0bf60222285c131126602321fbc5a90b3614ac5718e491a5e166c29583f709d216a4571808d076e3c340b987791f42142c00083030f122ddc4f085dd2199166e1fb8f0d1f421ebc2d480230aee39243d488c5248915de0118131014e023423980010f1239cc4f08cef1321142e4be850b12f114ae50089e70a1716bc2d5808d0262011a1fbc50b07ee1f042d48131008e1ec42d585890d022b8c4c180ca87ef14ac1fb45538ffa1fe41ee870910f914ae29580a71c9114ae2d488c487ef0fdc285ce490cea4aea1fbc473004613a44f08131008e0ff41fb43d387a61b82077c0ef1c9626da26bc3210246077459f44639c7e27fa22bc69109de120a19ec327230e0bea13ac84b0c99095622b84ed0901086610b8255043107b6720828d0ba6059408a40818cee1c0c13a8b4a80cb182c26b4047808e00f44fc833d132601944de8081101e2ba45234081810225ec19e899300ca26f402389f1007a27e417388090dfa1fec0f683d908e5019617383e50a560cf44c9808112f6011c4f8803d13f20194604433d8d1a166c1734065810225ec02389f10cca27cc03280fd13250196023808105ce25ec4f888090cca27cc7e789611d8e09ec3c680650872273c52c89ee85cf0b9c4f7433b827e14fa042c32516420f0c04290a485cf02844e741078eea3602050c0a120b6028408389f905ce25842a98b3b0872011c4f8877b137a0cec588899308e6020402389f10ef62f6c34f42e786561a3459441078f1a0192050c9df011a020402382e713e600f44fc843916762c545348b2f0d1a07844fa86ed076a041c4de8a5d1922264c5c692b30abe0282173cddb0f1a019413d843901fa0b9a040c78d00ca10e44e78081153a2582040c0811326221419e4379901e032a19ec08113262cdc2ac8e4913de130463a89bc810302042a989ee867702dc02389f1137a0c141be877b0a2a1d8490c40818d2602044fc833d06763e2219ec9bd008e27c40f488bb100627ba040c0b7008e27c43bd8c450a2a277c3ac8d710676323c1be89bc808f011c040881513790206040808d1012011a040c68101020cf41958b28867b0f943ef803d1fee020434089ef15220ed4083832b05662ca44e782f9159a277a19ac8ff1c61020601e87df0d0227bc19a89f90046273c21c8f831622264c23980fd055a27cc04081b9063e12f463b8f9f1f3239240528ad7173e27d2040c68101020cd619a8993007a27e44e78f8313dd0cd654e89610d1200f43ef83350e2231dc2a189ef0872118a023c047007a27e202bc0a515ad011e3408f0d132627bc023808d0c2a26f47c189ce808f18544de803d13f2142c02b804712c218fc1bc899280af11cc2bb833d0ff1011e30a89bd007a27e43408057101e1d2c02389928a1716fc2fd866f1dba142c58f8f0d117a264c4b08b5513be0a346a38e8b086217d44e748ed88721f1a2dfc5bf08e603d61ec87fb09c64bac80a816f01e916fe30a89bd007a1a0431f89f9117a264c4b08379853e2c744e740578bfa0de43658b1f0c3e33ac571805702ae1fdc0b7816b162616fc3438ede86f317f4337837919fd015e3fd80570d5d0de628583788c2b0f9430a41bb83760872473c07d00f2174a258c4b11fc61fea472c14b074e0b72470caa521f9152e15a854a91bb0d9c13c81d0919703240728f9e918f032417f47ed80fa1c243f648c387b23bd453348c18c061c3c35b487d8ba6003c8df87fc85df032417780aa90e711dc89c43ad87be0eb2436c96d0aae341a423cb231a823bac007483f8c161ad241ec5ff0c020302419c2b31066003a07cc1bf063603e47c8483b8bfe1daa419c3d703a1048609680791dfe0d840e88121076520be4a18ad711a111fe011847e905335dc0978580903f1b0c36085e6903b280c4f490ff0b5604c44fb46258c96179a01bc0370c4900be017803717cd0f0601780370781000e017803700052046017803714b5202e01b89028be300dc2f84375806e00bc1ba4387806e0e1a401c02f006e20a23ffc037005e3f323dfc02f006e3d023d3c03718711d260178eb28e3b00bc7514715806e3aaa003c02f006e) (ReplayFast.packedGroup 6 0xb6c13b80ad107a06e443989cf091e10fc667844983f6037c66d8501215e3894711854080eb09ec03a89f1037e011c4fb89ef139e15443e0843906020aac2ca89bd0626258419284491f3916560df922906d2011c4fb876d10860e0a03ac27b06021f0402389f70c1e19bc330866313e60aac2ca846d21162d3c0ee8f0902da13048138bc500ea003c16e900d11e60eba337c04713ee27bc2a3d25b139d14a60af8aac84f7264c02389f7061a2584185897b060e26f44e7827b008e27dc4f7852924b509ee4e7804713ee0c2c4bd8307137a27bc13d89f3005633bc4d4427b84f6277c4e7804713ee1db43e084390a8e27d432785f30cdd151e02389ef13ee277c2a3876d1f7a30048a4843113e21984418466f801a1d8c15f892a8cb71a2c0df832518b919565178b2c870f28bc3ca413982720e1a326c04713ee15444e7463f87ee0d7a31ec9ef008e27dc517855705b2258230ac9cf23d227ba2f4c9ef008e27dc18385c9a3d2273a226c805008e27dc2e585bf182627bc4ef85c90ff6055c2f4844d132517a64f7804713ee3ca42f1c0230bbb2f2c4b045c9808e27dc40289ef0b9616fc60989df075a1fdc26a85dd13260aac01189cf209e2f2c4b0831d0fa6172439c45dd8b7e011c4fb880513de172c609844d13bd16fe54b8a8b07590fa61ec82b30e12055c146816b07d1165602389f70cd2198c4bd8d5313e515de50c813113e5157e19c80bf0219156622c8e250a8114de6a08e4289830bd465244898ce217ec22c8e2501ce039421e88df085d058e14c840d11563e8c0b18d4088e30aac53f4425909a2e42207c3ad07b71874545434d87ba0f6c00787090d9a2a2c26d86b3069a1f5a1f4c7f11a2a0bfa1f0ccf50e062c1c44a84df07590e8e1808c5d06ef4764446433792f604c44c44325907a1e12179c2d912cd0b9e2ab8b2c85cb1cfc52942d9979a149c71242c98ee2155455f41ef88161cc420741e18f0e16f42dd864a8343235466e411b8c0e18140608ee6822f12a42884085864a0f0c04282f905ee0e3464f87270a7e079a082cd370caa304c17240f595da304a044c8d90a8100a60148089022e16443bb8131008e1ec43e186b907c100a60148809011100a679c831f0602022401480f5022e16443bb87c1014211cc58885e88053157c01440f5864a1a347c64029a2f602240508105011220245a380290262011c08b87c11bd2396c39090ef01ea17a2082c0890262045c2ac8ac7101202845a385910eee11aa07ac5910ea239f42f040a1901203d44624089822e164404680890f0e2bfc0508105219e270a082c11b0cea041405081170b2202340448aff0f120e8c68c89908237028408b8591011a02243e08c630eee1a3c7d0811b1aa60b64065411b8f0e1d4c6af899917aa0682050c117011a02243c380fd005a27cc2d6859115fe270c6af831f0d1a2ca463a896681131ddc04484c10142000408d40a1822e023404481e10cea00b402385ad22f6150c2608815064a1f0463185910bc205d43e780a10a562c0c7f840a183c219d4016804707f63012044c7c118c6023408b80890142011c0f7831f059216b42c887e90bc20fa47b542cd96f216fa0f7c1170b22023404480a1008e16b43e08c630fd20ed468c81170b2202343bb80a1008e16b45888473056631d44ab8bad1cea0be456689908143045c2c88777014e2ad2044c117011a1ddc0f780a1005a029c07e8473000222a404441ef8ac613d40f78343022e1f0463185910eee1f1c235836905560b320f7c11709ea1f0463185910eee11cc15987c706d207bc4c682cd863e0b7405685150593150c68b41ef822e164427a8b690911046e23980a7008e20541fd8084823316b474141178d1a045c2ac905b18ee416408d8119005a290c22c84248237045c346905b18ee0c7c4ca811b137d045e08b8a0710120b24016804713c21a347e787a312c60c7c5ab8994822f0b2401687a9022e3d2431e89bf066e34644ca41178fbe0b244ff8117148a27843c5802d0f52011c014868d1de622fc3bb90ef059a26fc588877d08e626541568377124e492c4fe83b50bfa1b2c0f787a51fe1045e4f082c913fe1e2c08b42cd95824b42164c9e10d1a0b3402382c90a8643c438c8f49132a26fc5e38f5901190b2617389bf059a03f4164899485cf0b34023868d1e922b04540891e859b00a44f08131014e0234239878915fe329a164cef30ef9046e3a88046822f00a4741405580aa045c4b6855f05920b344a5811a859b281402a85770b52218c6b39110859301542788537239d046e08b8577144a281402a80fd133e18dc63189db00460b244f58789012e26d4053811b05cd0b2608b896d105a015208dc7890a8a220c44f85c1099a000a08bc1170aee281402a80fd133e276c23882f2822f15dc02a80fd133e276c0118117141e3d2440a896d1d8e02dc50284c1130e463c184832505920a7c08d89b480ab15dc6318a25140a16544f582cd133e21dc02a45958b2a0b3601685770872276c17384f5059916562ac868d171a267a166c68d059a16522e2c12906c116fe2de889f0cf515367cd8c16811300b46a98088899313243259214884f137c17d817100d90b662fd88e316b228d416c8427019111c64e485770b7e2892179c43910c2028208bc54d0ab245ec3438c77140a045c18f896d133e)) (q (ReplayFast.packedGroup 6 0x27540468799020e1f1c55d83810c561e1c166420b80aa00a467d89b9014e011c3d88023056623b4014836906fa0d644c740ef93ae2e7c4ea408f88e626ca03ac08d1445011e105808f137a27bc02389f7139e01d44bd831123d101d603a8325008e27dc4f789cf0aa20cf494d854680eb0c9402389f713de273c1c189f900ea03bc156839505ba0c048f44325808e27dc4f789cf0aa20e0c4fc80750eb21d1c056832501de12e43668c23170d0d3615584a0864b0e0c1a689f885df18ac7e4402f8bbe1484262802e80eb01d4105c20b13250b3e3058ba482530acc6158a7f0c0e181446880e521460bfa085c0df05663a4c2a0845f218239d417f8d4702160bbc0948db080eb011c4fb89ef011e26f403a85e282bb155c18983aa80eb023c4de804713ee01d44bd83110c2901d602389f7011e18f4205815d037e27c403a89a9072a011c4fb876f011e18f4167415d863a01d44d482ad05b6008c03a89a906d20e5447689f880eb011c4fb808f137a17a44c9807513f205741808311062625ec4b08409089a0aac01191c1011e18f402389f72292198424483251f391226047863d008e27dc4f88c0118f611b44f9444d811e26f402389f70bd2264c13b805f0c7a06fc4f88c0113e62bac2364409811e18f44de804713ee17a44c982ab1efa008c4f882cfa2923004330820f13e509de1558df704ee12d2163c31d055637dc13b86da84f7078c48b8e25160a0302052c3b7001a3a047294075811e26f405283b7008e27dc4f7800d00ea0db474f87e8814b1654105899304f627c42448df7014a008c16786e7058e011c4fb89ef011e26f42ee81118c0217ec41e9187063a166a052c04713ee023c4de80a5089a2582052c9fb0416264c13d89f109120b3c6fb86e7058e0cf418e8cc90222142405280c10b350b3e6fb86e7008e27dc04789bd0bfe10fc319862d037e19844bd831108110b1e3b382b1059e0b1a244c2ab008e27dc4f7808f137a12244b08f7d12f60c442e444cf8a020eb406f85cd0315122602389f7011e26f4226c31302b90d36047844d137909ee02389f713de273c2a889fb067a09ea105c08f0bd226f20b0c6fd100a0d343fd408f8b2a023c4f981610416277c2d285d102e224ec0b085a50ba205ac04789f30416277c267804713ee12244c98773001a000447789a88ba3023c4f981610416277c26785d708c2375a2d2c08f13e6058410589df099e011c4fb8489132627c440985d10bae169414c86791ba91746409816102e205942e882990642104a2e8c04713ee12244c985a5a20225ea267ced91825082e0b0808f13e6147419e85d082c3023c4f9804713ee12244c9820b13f616944ef8161061625ec04789f30056392c4f78b2f076a048c26745a582c2023c4f984891326011c4fb830106160c344bd896103ba037c440907b1c4a42bc2a04161808e27dc24489930ee60582105c8071db22d4c2d2408f84160f0c1c189f910260e0c4fc804713ee27bc4e78551041612244c987730f260c04047420b841627c402389f70cc612244c9877313de273c2a891488417082c02389f713de273c92d838313f2201c02389f70cc2199c4bd86dd053229d4214cb731549082e1c189f90912264c4d48637008e27dc3b9800d00021a2c21488130dba0a6410581cb19aa2dcc1418aa500c62c2c3ee466f900e2b22244c4890b2b0e0c4fc448989121a7c4fa454784f627c2244c547091216541cf8661008e27dc107897b0cd221c44f84489808e27dc2448a2f0815151e244804713ee28bc29b434f901a0d3a29bc0232291122602389f7001a151c0e68489088a14dc4f985950c8514de18c846108be078c0f28f4f00723372244c66f0b2a19842a3804713ee30940ee81e51c4a25ec33489f10a6e12246938af88a8f0aac2a386df2196198466f859508c21d122cac04713ee27cc33186670b2a27c22a3cbdd0a8e258234fc39f19c5151e4f7804713ee155c2a391490f2e36f44fc876f062a264c34f86d48dbf0c646d746899c4a08dc71e465f90aa29ec11a8c12884328bc60043ef827e00521a4c16b08410cf602389f707de03d4517840b02ba0fbc07a804713ee0c0436f897b03ba0d244de85e906261a244c98961075a1fdc15584df0cbe309c19e4349879e201c1a4816f08491b7e02389f706220c2c18a89bd132625841e78807084a0aac62a43ef808e27dc1f781dd12f6057403a831113f2330c4de43ef808e27dc3818cf507de3de44fc89f1225601d402389f710be1e4c31e897a8cbf18145d8845d0cbd05764f780470b9227da067c2ab0c06033c71281e3046e3774616415b82b60574626469f93e206fc4bd469390ba436a347c395041d102e20589f88d1b0c7459280c71ed91a2602389f706220c1c4bd908b13251a1e1598c2d07ef0fdc1b3448b86460acc65f411f850605c4271800e80d308d4117811f001e122c7d88068878b0f146d0468185320cb4206464d818e42922cac0d112f5151e02389f7081701d45964383808e27dc03a876d02c3273c3c9804713ee15444f7414386320aac66f840b0286058466e427b980227ca03ac04713ee27bc03a897b04f627c4334854684f7011c4fb807512f60c444de89ef04f616541b48389139e1db42c883828b2b09ec02389f700ea25ec1558311137a0c544b089ef06021db43e0864d05ba) (ReplayFast.packedGroup 6 0x4c405e811f076604c405e81bb0f5a02bc10e822714a602c429f800f02e205bc090422783761eb41138382815f04c40574227826206ec3d68075044e02bc9154227826206ec3d68075023e02f42b183891f160e4c4e5849100ca0c441898829066e25bc25b8a7d230e089a0ddc029023e04c405e821d144206ec4e4835906260c1c4b6899f07660f8c6bb893e86b300a451089db06b228ca0ddc11f026202f4823849115460d640dd43e3805204c405e811f076614fc5109187007203944b6800f13d602c42a7801287672a8c5658726823f04c405e821d023e125c35486ab0d420d9c8ad83d7001d0e0e0988075002e268450885db15ed047e09880bd023e160c2bf8d77046e20fc02884ca823f00a409880bd043a1bb43a785a909c62bc46bb88290b0a047c1b38361046a33e46888a2f051a02ac1c187ad015e27746f389cb14660304189896e864b12642828581064a0d660148a21140a15444ed42cb825a37ba009c325026202f4009812f0ae22a8a009c029026202f4192821d0e8e28841ac814d0296132c50282cb002627248c38391979625b21acc131017a0d6411b860b18c10d660148131017a0c9410e85850eb228840068d7706b2125c587858313d616a41c18b9b01550d6609880bd0a7e003a192c131017a182424c835900520e444f585050932182409880bd0eb2288400685070b520c940b882b306c21f34561842e864b141c00c83250ba50e4609880bd0722141c29f8cf8872312643048131017a0d66093812d0bb10ca659a8618837704c405e81bb002635dc0588581078a124424c821d1c15004e4ed8131017a004c1e18029026202f45108a4d133e34148c3896c802704c405e86090932141c192816f078a0e4400941bb86b206ec05685850eb21d1c28a89da837735dc09880bd065204c405e82b303750e4611a9211097e15d20ddc131017a0c941e2850703760d9c11a8cf8837700a41ac8d7713d604c405e8759144200340558507064a0f141b087cd03750c960988324870700a44ed8a2113d602b44954359805235dc09880bd0e8e28842c084910932087429c90471f1627247c9899e8653087405541bb9aee16a42b48521088a241c0dd80aa864b00a47fb80bd144a44a4510807d1c3204d41929029145e44b2192c029144a44a47fb8ce9144202f403e81351aee125c2c18a2f09be386450780291442159417acc01142d089e0148ff71aee02f41598ce90c12386c055881702962cd439c41359aee33e458781350c1204ba0acc23507aa31aa08ac0291442008c4b689c90626326c4f541038e16003a04fc391044e2092018c0290cc2271c333897521660ed42ad809f0062268c1ec89bf1376272c4938b2f008e386440d403180520c9c32d898d0cc242cc4df89b9138e0d0c1f1803100aa09b44e4409b8ab626ec4df866100f6026c1da83ad07ae272c61b89a2813726e4193865b131a0236046843d1141023672f89bf05f20acc31689a30dba33bc4e44057808600f416c90b300ae026c0ea808d1cf2045472f807b03063eac07ec4ef14e1023606d808c8137010c10b82fd1df606cc046c09f1ad6461a02bd0b300864a2404f8e7909da134c17a8481083e085c0d99186807b077409185fb18bd00c618383011c9e00c489d8663138204c433089bf00aa272433e803c80ab04c436e880514de29d47e0814d0ece18042d180d71a1e353a018c66103ba00c201ec131008e19841838e4f0602198c4e082d9008642cc01e836924420f6453382b310324b0c0b582f90ba6085426a8103230d00f63d887730f8d00b601481f112b245a40168793007a4a5c4c6403d860e22644ad402d8052280c4e3896b133a36a4510402995fe00a401e8328805300f402a802900ae03f40ac809b011a00b401e8055005203f402b8473137239cc1db882d14ad0566046803d00aa00a40ac878915a627320acc08d007a0154014805708e61ecc07e8325131e26e41db81591db6394c59785a9106d0cf609880468657161c63a43298046015c2398131065103f607e802d805a015c2398023007a0ca602a843900524b6a08dc76702350c9601e80550052274218fc6091fe90b360c88f8084174ab466c8994810b010404241cf9372161c4df410f83a2327c02e813f21d9029e0a683b28143065c1fb8d8a810b361c3e2899506fa26fa02bc0a7007a0154014808500ae0c944c74057821e073c05382cd0142154c10582b3063e12f41a68f9900ae2352192c055008e10e47a8410f807a015404283e5014e0b34014820b008e1ec430180fd0df614bc33a898f1dd6195c14d8d211f66043c35741cf86563734195803d00aa021405382cd0142154c014820b008e1ec41598f9f01b6461c304876b085a108c6f7852f039e1abc0e286b90d9e291c7bd898e810b029c166803d00aa00a410582b313720c9440a8084864b00f402a80291dc226e2050c03d00aa00a4050905b1371028601e80550142023401480a708720c94166820b05660c7c07e83290aba0d34296889325650ca618f8d16859b0b34050c3d908760282166c03d014e0b32192cd19131d0b3602a8029011a275c023843913a20b3468c898f01fa13f44ea42cd80521ec401189b91d6e032a105c03d06520acc10582cd01fa31ca166c055005233ec4e880a70872082c4e988b31372011c3d880230142))))) (q (q (q (ReplayFast.packedGroup 6 0xa4180916306364312050c02901d204c48b1804714423cfc6c38a02810b005c098807d07b21a1c13e8324802f0acc1ec816706c20da40748109056604c41ec8017010a02846018301027a067c3b580a901d2043c09d800e821f40e40874167856604c41ec8017010a028409e819f0ed606440b391610e1229ec609850881530f6455c83271c5629ec1598131014204f40cf8191015204ee0738508821300a409d40a98e124582042c1d1037618fa00bc0a905660f6407482f90636386c17f81d5010a080c10480170fe2304c1f4818f0ba502167848dad1a25005e0148e1b05660f6417c831b05fe077407491630262011c0098a7b010a283c00b8a1681530acc1ec82ff026202a4084819703fa0d9c0b58a7b0e3e2312084c0e901523c2415983d905f20bfc0f38dad0e062c1c491835f14f61cac398888f0fe2304c2e9831d1f16011408440a985660f6417f80a90ed6066c0f386490c0a19444688a7b20461354113c923197a1cf2054c02905660f6417c830105fe03a405481e71b160da409d810f8052458c86240a985660f640988d4703a202a4113823b06be04fc087422787b2351c159813100ba043e09983490e0629ea074c0e905660f6417f810f1b16215413c8dad0476018402e824d05660f6417f82c3041229c43b285ff105e003c3848a7b031f135439e410f85660f6407482ff021e065c13c835503a1043e15983d906ce04fc07482ff021e2e0c15d82cb04e60b0c609818f1eee18d40c4822684e7043c07482bb027e2e0c15983d905f20bfc0ef828104e6389419486830e7a18d471c84650a790ca6169833485970acc1ec82ff05960b0c140832591ce29ea165c2b307b20d9c17f81310c02063c0fe816b1eee18ba161c1e70e0622dc3368a7b09be1fc481142bb80520da415983d905f2004c18d91690262423a113c53b08ce1502074c3d9056604c407483f706bd03a607483d9056604c40dd827d14f6239c07285330bfe30aa0ddc1d10476017464f40e987b20acc098813d046203a209ed0e103f903a608780e914f606ec073813c83e300a434a8b2c837700a408780e914f61c0c08f9143056604c41ec80a118060c040668b2d005204c402389e9103a332a08fc029145503a601482b302620f640508c030602004c0b78c1301d20c8c18e86551c8a11d2087c02907b20acc09880471442003408f81f114f6043c0fe8231032e304c66b82fe821f0f64159810f05fe237415983d9021e0bfc0f88a7b023e287409881bb04f20d7c09f8133015200a451082b3183e261c1ec82ff03ca285c33381cd001a239c11384450c85089e01482b307b20be41808add144106ee15983d9021e07c453d811f001e137c26a822706be04fc45b8b830375089e0f88a7b023e003c26a82b307b2043c098823b1b5a01740dd81330152414a087c3d9056604c408783d9026201f4343827918060c041ac41f1823e0f6415981f1044e0aec7a681d0857704c464f805d027e355442a422787b20acc5ef82fe83e3047c1ec82b3026207c40fec35f07de0d9a0f8c11f04fa04f6384800e823f0f64098807b00f2047c0b781670d0e29ec6438833059a067c38f87250c5d047e1ec82b305fe047c53d87f102d6345208fc02905660f6417f81cd1442003450e86ed023e23440ea8d47130e285c3338d3e823f1c0c08f4121805245bc510411f80f60acc00c8349190e0f6417c82ff00f2079c38f880d1eee0c9c0fe81150c6a107c83b40138026193c0989154817b08742e2401780521bb43498a208027004c7fb86fd002607c405e80170c121ac411a811e802f004c7fb81f1002e08747ad811f805204f40098ff7008e1ec45108c13145e047c50780bd0e8e452460081212052285c180846c802f00a400980470f62047c50780bd002e28840f880690c06285c331917080d31ac403486ae83770be417f81e70412080c39e413d802607c453d8ff6824300a402387b114421d1c8b28792823f004c0f88ff714f6004c0f880bd0bfa1ac435784db1192047c15686330c5a1a1447f411f80263fdc0f880bd0bfa1ac411a8c130d5e136c2e983dd1192011c3d8811f002e01a41b08121133e0e4c3418bbc824300a402387b113d628840f88feb06ad047e00981f11fee02f42fe86b1002e1abc034823507920acc53d8f43080e31bc5d440bd8d9600a43678b350026011c3d88a0f002e28840f88ff705660f6453d87fb0e5602f450b811f02b231bc210411f80520acc51091031f16299c42a865f027a08d416e81e7063a230a05ec02900263fdc0f88a7b0566011c3d88a210c063bac0d78edd22060b0c7c58db4802f004c0f8850b1fed004e09880bd0026005c10e812f046e182c08f86b715962dc208fc131017a0b2c00940af8c12236c4104017826202f4009812d002e37bc46d40178a0a12643048131017a004c096812700c6005c2bd8def14f9005e09880bd0026049c2b58328802704c400983250f5a01d428284990b02005c50885db0e46019655089dc802700a409880bd043a047c03282bb06c20d94265822f1aee14e4058800f161e28ac0578012816335dc0b8816d0b061a7405540af826202f410e8065099635dc29c83570f5a01d400b89dd142215442ed912c80cb00a408f8131017a06ec3d680af01623e2c1c9849100ca20a402884b714fa205c3018d388163) (q (ReplayFast.packedGroup 6 0x41c3ff8263026a003c067ca93025a234c05840c3805200b42639180817700a44ec8591004602ec3e38029005a46041f283691afe0db4067808e817700a44ec8591005a01d41f280231622023c3f4924b076a389415985ef015202ec24f8f1f06d235fc5f4850119ce011c0828d50817700a408e88cf0bce0dfc3e340738052280c51089d9005a004c011917d1456207403940a98522227c3254091913e17c2039c591005a01d43f48c850f8d00b601481310dfa02a40b09163021e00b407180c3087228ac03980bb13d227649518090817700a451581310872458c00980471f6a00a45158c89017623a42d58e3a817717843c983ed0f8d02460148a2b026210e40238a03142a27a440e89d90d2200a42ef8c7509ce25ac021847d088a081a039c029145604c421c91630026011c08088cf14062884506881d00e62764082811d19222aec3188f1d108a023c16780910052276440e8a0308fe31d405d4101805228ac080418f980227fa039c0290c121abc24a80192286458c0098131008e28845068a1513d201cc72285eb09f601a46ec8763053a16c20c0c99f0b1226520acc79318020c1c4cb411d82fa1782082c6c51b0d026666584fb01321d8a080d02b2259030e08280a902c2043c07180c3023a040209fc9ff142e162441c411d80520f948b18131087204748d8802907ca04f48b1879318020c4c179413d80520b6434a411d940a283c50b810913b5041606186fd14f605646094101805205840878a21020202a48b181311c8a004c01483e501410406014813102c2288472280a9021e458c91386fd03f200a437e8161002602a48b1810f005a28840988e45020a0ab408082cf100237647128a0d0f8e1f0c55d83810d8a00a446784c314060bbc22a86a30bbd04065ed818e818700a4071802d02c2043c1f280a922c6004c37e8131018601f403c91fd023a040411a8b410d621acc1b487670c12126c7ad80611bca02740e2878508720c0486287c714410406014811d01c6043c0b080a90262040409e8501027e258c5018a050626233209fc029023a04c40548161021e038c080813d0a02458c298802922c640ac5e591d9181625b209ec02907ca04fc4ce899f205604f209fc02907ca458c2358029144226d45078b4d130d04060b08100823b0f7c061c6fd1826200406184550759030e37e8c1314f6047460986fd1002038c0b0810f01520eb409f80c30a8104fe016810f07ca1bf43b28e251c7a1abc11684d10fd9030e01483b522c6037c06191d92189047601486fd182620041da87f9005a058408780a90cc21cd408e860b059e1ac40ce8197027e037c34a912d018700a44c2896b061e030a09fc801075a0ed41f2854903160bec2a18301171e28cc061411d98262004712917f1a4e003c272849501c9038e01686fd01c6226c08e8c1314f50476014802d01c6226c37e82cf056e180c08783e502c204c4694847b0cee389c38684531bb223247d9821d017a20046908de5095a089c10a8165040a080c22b856101823632071c02d056e1bf430186b102621ef43cf80611f66389a039c029026228844d98e45162100b609886d100e600b41ae872b1ad2348c3cf8180805b04c402380a902c2043c35c8073005a00a48b180e3145e0472071c02922c6066a016c02900e61b4436786b902c2043c05491630dfa04c4023802d01c604fc0b38a20827f04c409f854301be15247d986b70f3e115422883ad118d04fe01491630262011c08ec1671f69038e01480730d72058408780a922c604c402380e303760e4451040e38052458c0b38a04805b00b430f40c38052280c51089b3166225aa016c6fd02c2043c1f28b3500e61d943b3860b0c1200b4352872f027e173422a84e4805b04c407185cf023a200429d80ab076a150c05f80c3087200b209fc7310d4e182430587670eca1b4459a816101521bf400781bb005228841ef80e518d60a147f4813f220506ee01480730d72058408780a922c604c40b38046827f030c170813f0155059e58d8d87135501ce59a86fd02ce2cd40dd87670c161824353807307b20d9a0ddc02903be1ae40b080a922c604c40fe8161037628bc0548fb483fb004c75341df80521bf409881df0cae11140dd86b902c202a48b18013008e3a9c5028ce513d5077e37e872b1e8506ee01486b902c202a48b181310337011c5018d871441063e60987f51b2d059e53d865f0676304a087c02902c2043c1a989c682c31bf40b088050d9a3f5c53a8167074212c45524167900a3f5c0b386cd02c21bf4098814d0752095c12883db200a18245d7902082cf1b3440281610dfa22bc3eb8f13096237da09ece4f181504ee5179120821f1bf46c780a9021e270c09d80a9021e270c3018131137e1bf402386610cae11142638ce5137504ee054912d098e28ba087c9c1137e26e4084c66324b502a605483d90c521bf436585fd0d5e04c446484db212902a62fe86fd0d961abc05481310d0618bc5fa883081d3004c3e340a98d96188a050cd7f0f8d02160148a21001a04c402385a9182628bc66589ea802f03a41ec82b30262005c03c808505fe077c13c81e506be0d9c227813f02650216014801700fa03a48b183d9056604c4009868704f208c460180850a6a037c05084390152032c01480e922c60acc4b68a05179627242bc91028153) (ReplayFast.packedGroup 6 0x1bac1d3820e84ff2f7413f850088af30044e1432d80320cb20b1c67902c50f2611683c887c3101489e43318ce20cc2175c05d05d501a6167806885e320141f042ed85da0bc2088c5ff0221113e2b185a2802b158c00a41338ac604ca226c5630b4111262b18508808f1604023443b8af6011a21cc57d008d10b69068046825f04bc0234125824a011a212c493008d108e2cf8046884315ac0234127824e011a096c12d008d107e2b98046883b15bc02344158ada011a205c48d008d10262ce8046880f171c02343f7892e011a1f7c5c3008d0fb624c804687c7124402343dd9aee011a1edc4ff008d03a63e080e887b31f040098c90865b0c742244163865a058a1e5c7890b810f267368dbe86eb041c1ba43b3880a3cca1d4c567214d0e8640283da83c31edc0f04393879e10921c8c86d01c50e0e33b841485d705341754381819231ca09ec13d023d0dfe3428a7086bb128c43242f185e213021acc06111c103e634180f886af03245e041fb863a07ea1aac4b716910d4e3db85bc830b1a440c242018d160802012c02510210d260308f20868345c4071433ba2be01d219bc3cb1e0909de18e827682230ac4088433599be122a12ac67704a90ca633f8a0a864b19fc26b43078c0a430a179c2b318590ba618c8cdc85cb1c1465a42b5863632ea10cc7051a51085e33f88b884230c6c62e420b8d164a820fcc32d0f05044e339811283db1a4485941d78422038a0e4c3330cb506ce3818f7883071b5c53941818bb601d20b9c60703ad05862fd8a4e828f35ec0474131a276029a087d1f5011d02fe81480e2813738dc03a401b803606ea046cd41059501560ee804302c100c67278055060e00c44e181dd061a256c00683011aa619e41658a3b0e063504274922b10362c0c77d405b821e005a02bc57f008d00c602a8307061a256c3b98e4f05b228bc9468e4f00aa0c1c186895b05b204c402b80551c9e0c1c186895b060201ec0218e7913720b645178773180245244e080310119015e05f8e4f03b2016c7278055060e0c344ad877306020b645178c012292270404d8056817f01541838e4f061a256c16c84e91376003418090b3028e0bf41da8173075a003c91580bf00261fa20b9c3011c9e01541838773061a256c0a382fd00860b64517807b1cf205cc018914882e70154183830d12b60c0472781470086085c10c81c9056a0bea0a3c2d9026328bc00680cd09d226ec75889b880ab393c180898d0626255c0a381730262036c021805502c3048c33f906705d2334a0a3c98d0626255c16c8e4e8263393c0ee898d062601544ab40db860e0c4c4ab80db060242e417e8307001a0f5c62c410d8b06011a05fce4f06020c1c186895b01b602fc4e181dd1aa619e4524906721720bf43b4922b076a05a40b8892720be011a05fc307061a256c06d877300f6003418080bf0262011c0b083ad09f6271417c87bb0be63cd205fc307061a256c28e8a2f1c9e0c0491592dd0d0a26fc58a89c5106211043428ed5036620c42fe80db14e2060c21e80bf1b1901564c683011c9e060489d8055028e48ac4ca82d903f217e40f6810d02b3159c0ac410d821a0b920f6c2d90415051e348804305b207b42df4055931a393c34883010a86008c0a389a100aa05620a3c55b02e6051c172cb9f1335051e4c680230a86393c18082e502b2043636680430d2217f476a883100de06cc21e904114e2461c3ed80bf028e0432172c7df0ab6082e0b9800d18b106060c0802d2456263415d8e4f132a0b644c883e7131d060617280470576004c0068181041648aa0c0c0470302468c009801724890b964cd898d0626255c89d8e4f026248ac16c8991162a2652165c67903ba1a6c5ac82c38ece31ca15dc99f01c60c1c4e442b989c231f438d828305fd024e3b3860703ca181404942b78bfe1804072409381ca0bfa014c02901250a16014881c806f00a401b428180522142139c0291a95098e014869484af00a479f4251805248e2126c029254908de0148d7e846300a48c0422d805245f2113c029241108760149184841300a48ea42078052450a102c0292245080e014904280e300a403841fd805220d20fcc0291be5077e0148340837700a44c2419d8052280a0cdc029119d04d601489c6823b00a42b041058052286a080c029102d038e0148a20819f00a44f440c3805228c205dc02913b102c6014899c815f00a44b540a780522852050c029141901ce44e83cb15f20002028c02907ca008c5018a2113b216446a5802900e6276405384c7005a460434a8a2100ea0f9400980510052280c02385ad0fd20ed42808f83133901460148a03144227642c880130046028427f82ad0e7e01443ae812f0182331a028c73f055a01441728def14c2033a053c02900e6280c51089d90b2200b403a83e50026008c05d85a90b5a011c06180a70dda37bc6a58dd11525029e01480131406288403980e30175014627f810100a2294c05780b114c2029c283821d06c1014630582cf1ac608dc15c852f024e0d9402890628163294c0578a61014e141c10e80b0820313fc15682e50e7e29840578583092248147c580b0815f049c057812e81632c3c43585070162003a071c029140600b403a85ad008e16a40398a2113b2164446780130046324458887c7133a023c1bf82ad05ca1cfc20e8a61141a))) (q (q (ReplayFast.packedGroup 6 0x2ec10e8105005e01d43da85ed033a1ae400e80a7046200a4230809f09f213cc06782e5076a11ec09a83b907760acc17980af04c6035405883951afa053c28f80f78d1a2daa06ac17f060a02dc07b8c1104ea0352179c0df20320bfc0dd81cd188d0b96082802f00ea007416541539026365204fc02f00ea0074118860f0176087408287b502a500763078257017202ec082802f003a027c172847304c50b9604f819d0b0e13d4047860f043a1454288843108b219dc05682fd015e02dc05883951eda083c28f80451ada0bca04fc4f500ea183c10e87b50bda08b43b1401d8c1e02ec10e8105005e01d43da85ed05ca183c12b80b9011e1ae400e83db170e0ab4547876b084610243028063025e0d2404f8bc504f635ca00ec60f0176095c082801d01610796159892f07aa07940ef82f682170f6c085827b07aa05f20bcc13501621ed40cd87e70a360bbc37686f502f2179c0d9837a85df1ed414887bf0fcd00761ed81a70d7e1af40cd86b91d9a02bc23f80b70c1e08741828e51177200742f386130e3a145a10fc81307e5069e76682628297067405783ff1ae502e630780bb043a041401780750f6a095c35f86bd0bda06740cd86b905de052c14285ad0b6a16cc1ed83b1016211342408401017219ec10f81a709261d8a0d3c5ed09ee069c02788750909069e1b8834481731c5431580b911ee069c3a444018c1e08743da85ed0dea1f843b185f709f21002226c19d00ea16b4118802908f6105a200c19b0cf600dc31581a711ed0ec603a810518b604d41db82cb00ea06742d68151855611320a5c6b9020a183c12b802f01760bbc1a1821d0bda11ac0a880b10762052c2468307a1162d3c33c81dd1c1e039c2008e95060e0392246c13500ea0d0c0ce86b90376058c057830f18ea161451687da84f7101c1f7800e82c70aac18e850104fe2f7406f8d4d04f5052e409839f0daa462c23a81630fba052c2278061038a3fa45ee8f0a876301d43da82e482a3183c10e80750f6a17b41d8815105cb033c1168c1c82a31bd437986ed0d7e1af40cd86b9091a11b440983d1037606b447b862b0cf60544172867716a2337c049800e876301d41d8848d09220f6c03a87b50fde124e2368ecd015e2f0c02581ba8923122c0ce448d833a1ae4240848b88e6122641180ae89030edc23fc13508f7204c23a447786020c2473a80ae8763183c10e80cf045a0ec223ac7d70faa102455244738cee0bf2236c19d026a3b3c42c80af006a06ea05cc0b90c1e087428c861311ed0f4640983d088d7041401780a7173e01d2230c7b5154d0bbe082829f01620bbc62d807500521d5420bcf2d02690e9e2c98baa85af033406f82d685df0a7c05882a5054e1d5403a819d05de04d41d38416889b16a414283db0ed62a3c1efc60507bd105e1db87b5033a394c79682910a3616a414286f5006e0f6c20b8a8f07bf03946b943a78eaa09a2177c29f18b602c216bcecb019d0b2e49980a6842b2cbc06742058876481c02342038696320492a843882fb30ac0948607012618141f7812f106505e60be81790c4906ce058830103fa0b2c0dd4171853e0edc3da87eb0d320d12017c0bb0c1e095c01780e1831a047a017c60f020a095c01781b3040500be4028f55100a067435c802f0ff61fe40708171040d038619e8587100a0384609402f805e080e0c680ce81c33a5c329402f8c1e087440286b90a3a1fe407088e7001e135439c866102e2029c348802f037506ce0ce833d0a8a183c10e81050f7617b428e828503361bb438587030e12029c102800f02a206cc6d180990b6e06ec22386650bca19020d9c60f033a0cf42c38545043a041412b81b30c222fb20d9c703014e0cf40ce8545040a13ec3858709001e1bb42c385ed0366190405881cd0f022964057402f867a14741428da3088e16dc3dd85ed033a161c04c86bf03361bc401786ed02ae19040a885e4805f0cf427d851d050a06740cd8d8f005e04d20b8c80519ea37d4473817105ca003a0d9c33d100a1afc35e851d050a06740cd86b9057a2acc82780bb026a16142ef8e21036601fc10141b38b6e0bba0b5cbe50cc21ce4384815702cb0eb4794414f86360aac3ed922905ba23940d88e250a9903d6131853680ff1ae40cc807f01ea0f3c1d683df022b0bc440283a111460a6a07acdf500fd02264b1828d12bd01fe03f8b07075a1ae4172407f805a066403f83ad04321fcc3fa83ad079e1d942fd80bf01ea118404440f58082045205fc6070c0a0aac18e918720ce046a03fc02d03320aac845807f029e17ec05f407f81ea3ba44008f9500fe003a0a7c199211600b435c833d036607943818801029e3a7405fc257008243cc05f8d32829f0aac33b86571dba085400782f902d6059418082d705a611341d3814f008201bc23b41b385560bdc18e908b0366261c4b680e30592276a0d9c1b300810e9e4f5914701c50bf622c8c2504450bee0188792851b00345f5418d900a06342df4199816206644ca803123d2263a0ccc02301620d3c5178793217e02c40188301101a239c1e782fb0ba60a340b282fd05f2104c0cc8299160e079a17dc3cf101a1c243fd411b8bf6046a0b6c6770556117c17d82f7204e0bb40b685fb0c0a2f140078b0105ba0f5423683a70dc645aa22fc60703c6317a1d3c31b1aa600f4236900d00c6) (ReplayFast.packedGroup 6 0x98c05d8087026a0674057810503361ae41da83b7011e00fc00280e2807f2e1c592814100f204ca002c3b70ec21d3436085910346145405a8095103e202c1548867000a00fa07bc01d014201fc1318087022e02e40ce87610e9a041435c8e9d0d06029c05d80750d7218d421881a301c624cc03a8135076a0edc07b808e834716442884117817201d403f8087026a1d843a6801d0142067435c81170d0a02ec1318f830b2202c40df8c650c69045e00e80e3010e04d40ce807f015e1d8405086b90176045c058829f060a02dc04781f30346087459587da844b108c09941f3816202ec057819d03e641043ed821d8b0a29620f9c19d14b216142c386850c6a18bc21f84af0eca18040978046822f01fc13180bb003a038c05c8075010e04d43aa87610e9a028435c8161037e00a408b8f2d011d045e5c38f6d0b0a29aa05cc33d033a045c04381350e9a02ec2c380b90f82071600b8b11011d045e19e807f015e021c09a819d050a0cac05d407f81760074050807f022e067408f821d038a02e208bc0750d720074050807f0a86047c06980290eaa1d6c08b8b451c4a3a4a08bc01d0142180403a86b900fe047c0ce80d3014e0a74082876b09fa0f6a069c5fb0ce20374750845908f101fe0438135053a0074050819d020a01fc0698075022e161c1ed9053014e24cc1da83b72032023c06f8c2b19160bfc2ff81e704f204bc1b34117803a0894069807500fe021c05081050d72045c1278243048e09240f98274859b0f6c82942758ec21d3435c85110862305416541f38ec20a743a683b51cea406406f8501060206ec17f81cd187614443c881f2822f1d843a68116849f01d409a819d049e1d5436482ef110d093e0ce819b076a14040588761259e013a112c0d300fe021c09a801d033a1ae42c883d900ea028408280b1044a029c5708500844b3a740dc80dc81a701fc00e80a1033a034c0e2821d813202c20e2c7c119de054e00b808e81a701fc05cc18d01c5026618e82de80ff03ac3aa8761053a1d3400e80a1033a1ae40678285013202e405880d300ea0cf42c385150a22148c0568431019a3dbc18e807f0b35034e0758099017202c400e808701c60a1406787550ec21d340ce86b902a62e1c069858504cd054e14281350eaa053e729808e81a714842628b870b0a144420c835c817300740718285019e021c09a87550eb602840ce86b9053e023c05480750172034c148889f0991034e14f808f015201d414280cf033a177c5e985850fb6410415182a10eaa1d840cd85210a46034c42486d3088e029c2208c14817312942558266815320142df83e91e85013e02788890d91026614280cf010e04d40ce81050336165c40f8f1d011e1f043aa875b020a005c03a8a690de602a2043c7550ec21d6c00e80a1033a041435c808701d602ec04c808f054e0a7c0588111029e038c2c88acf02a6071410e80cf050a33040668b6f017201d210ec19d053e02c43aa834f0a0201d41da904a838b0c8c08f850117ba1a0c1988f851ce1054e071829f016202ec0a9811f04fe037c66d827b0315054e19e8075033a164414f80b1054e03ac3aa829d0eb60efc16b85ef0122140413f83db04f62f7462a83b521460b2a048c7550ec21d6c06782850122148a0a7c08f053e02c4088832301760a740ce839f23161b541638f7d015a06e4247843f065a033c08f814f07ba102c2048204829f1d342c38c288133021c00e80a1033a041404c833d00ea3dd40678b15014e0cd42fd821881331ae40a9819d0176161c0438f75023e0a1406780eb0eaa1d843af874d0eb6005c03a80991d6202e644f85ef079617c2043c01d0142021c0a780b8832b0a145cf414f8632038c131814f032a02bc3aa874d033a02ec63c8e2501db033c14280ec832b053c131831901a2011405d8c79036a06541cd879c836b34045ae88ca832b0474341817989de30f20a7c19d0b2202ea05cc0870162038c0578761033a065405d40878d72054c047829f01620c641cf87db0b0a02ec131879c80f31d543ad8cd8805f04bc20e883a803b1ae430782570172023c0a9801c804b0f0c1af850f1c5e10346c58620803b00743aa80b90176041401780750c1e095c35f86bd033a1ae40128079057a24cc0bc80a680f31ae408286bd0d7e183c12b802f017602e400e80250ec2023c10e80b1170e161404380791eda02b418e82630a2901e604780b1072a0a74307810500ea01e406a8141029e0c6c0e28061089e1074097876b0c0a0b2a0a7c141002a06d4099c40900c5021e05c808f0c1e095c35c8b87072a041435e86bf005e02ec00e8025053a01d416d82dd01aa021c06340d5904a21ac1664087853a23941ca82db0b0a1ed4043840900c6093c0da882507ba10843ce809d8a863a4c08f40878eaa2bf40ce407980f20b340434025853a023c03a860f020a0ed401280d501622e1c1ca831d1afa2c940a082db05ba147c166819104ee01e404e81330811035609a83bb07720ed43aa8761053a1ed40ce819b05420a8c0a7811f203206ec06a81ad0c1e087401b843508e60894053414f87760ee40a7864b259e179a0a7c7b501ab1bcc2d987e4804b0ed43b0829d011e183c10e819d015e098c04f80b1016e0a841518a590b26009428b409f872a35f459280c705ba0b8418d851e803b183c12b80b9011e)) (q (ReplayFast.packedGroup 6 0x198c50842f7808e0d2c21c42f38bbe0bbe2d585ad13d90b962d683b285c32d8c49389e085bf28446008a1885af041416ac4fd014d0b3e4e5831113110aa60ea854a825702ec27a812a853b0fdc21d42938d0a3f92147c01900fa121c11d427d808201d44a9819c84f30f8c35a4275824e09846b1812e84e716240ce426187da1824357425d819e29a40ce424f95b20672125c293071608bc13042499136180c16786af07ee0fb41f183c5001e411c05e42218c061c3c1104245848a1aba123c6af0a5e09161f1806284871f9461a85de81b3036462b853a8437010c3488fdb04ba086a0f7c4fb0b0e15147588515019a289a0c3cb83030e0e340f7422b9942023a081c80d05323e8c6e9810284430fdc357421d8bf62c8a100c3e3087507ce093804683d7010c21e807f0401076e15e830b0035071608c819c838741041b041a5a4ae303c17c41a3837e0c6c8c94193825e10e20b8c66d0bf60e5a0b0c31d03d503f62fd866d108d00760ce80bb0b0e001e0ce8c7502690016003807501720414002801d067a0d3c07e411380de11a482240fd8176008c05385f30f760932027c80d0ece17fc300834f0726172c0f3804e81ab349406740b9820a007405385f3000e01d419e87bb000a02e4071818d0176008c12640b98f8206740038075067a02ec2c38023038a04d2055c31d1f0a07ea027c03905fd007600e80a1000e01d419e86b9182a06742188023017602545f04007803a028435c80070bf6013c05880b9015606e474840b9809e0aac05840ab803a001408287b50176001c02780b10156023c05c86b9014202540118ddf0d7203542188c1481f7369c07382e881ab2fb406740b9833a066c35c85850b22038c3ed839f026a0edc05c40ab803a013c0588007017602840ce86b9055a3a740dc80d5015616142c88b8701c503562798ddf019d02ae00e80a1000e17ec35c866d0c5a10c404a87130175025613180d3023d01e61568395170e035407d8141089d0176317862d11fe1dfc25d87d1089e01740a081c303260d92027c01d0142013c04780070bf60414002866d00f22c8c42382b304a2039c6a386d880f31f7c05d80230f6a033c142822d09e61f9434b8762809f01e400e80a1000e02ec01187df033a04140cd8097045a02ac04a85910956164c0274095803a0284003867100f2025400e80070fbe008c04b822d07b602842fd884701ce101c6b940ab857a17ec12182470d86092c071887b0cda211c0e18c3b01ce064c22f8d4721960c041da83f102690256003801d014219c4082819d0b5a025409a801d0142001c35c80ab17ae038a055c5fb0c5a204c3bf409586d605c203fc1870abd01e600e80a10fbe001c03f800b0176008c08280950156033c142811f09e6028435c86730bf61ed40ce862d086201e43ef800b15be0f42055c3b51275002e33985fb045a044c0ee800b108d02563da80950155002e073800a81570a143f44095814234243768ea080ff001c00e80a10d7217ec08281af0142058405880bb0f6a35043828135033a077403f808f0566094477d82ff07fe02ba03fc3b71d9e2cbc0578035019d00be33985fb0e0e076c147865d0e7a119431640078176008c3ef8005003a02840ce81050d72029c04a80ab000e00bc0ca81a301c604042c8807f051e43a407e407f833a02ec3ef8231005204140538195014202ac0d180e3034a16443da8dc5076a0acc80c81d1018e4a6c03f41a581421a1404340fd8d0a1d0c66a873b050609f41b1835f024e1d9c07e41a387b621a4342808701ee049c09785ff06f218b41bf84bb087503de3428439021a108c2048379093a4a7403184d1052a0832017c6b9003a028400280950156001c08280a701ee0e3c3ed84230812018c0de835904562b8458b8767005e0d8207bc01d0142001404a80ab020a029c0ca83db000e0acc1e1832105f223cc55c82b701ce039413d81d1001e1094093845b0876347421740b98f821ae42c284ab0b261f6c1b48345048a013a05ac0e30b2209ca003c08f000a02ac08280290176029c3ef8231033a02d427c84f7173e24cc2d985b50be61ed41de8007006e21041108484816b17cc01180b48157041405385f30fbe08c405d802308c102560538105003a02840ce8095011e02e40ca84fd07b60acc61589430bfe0adc465812f015610e41f7827b04a22a22055c3db128630ac2ff812f05660adc055813305aa03dc6f3413387b60acc6158943005e21ac419827b08aa1cda08bd03f0fae03de2049040817302540dd8105014e1f7c1188023000a007405080b9173e023c05d84f9033606742d984f70b6a17940ca8f75015e0f0c32285a909ee13e427882b30336111420d873710de338436980b108ee06945dc40b98be602d63da8762812b0414002802301761f7c1188029003a028420b87df0462000418c80a70be61f7c11887b5055609343b184f1151a06d2043c6011a7501fe0588237191d00fe1ec8134800b01fc0578087026a045c0dd830f017206740bf801d0176098c00280b1016e2edc01f84ab0952144a01fc075033a04d47c187610336013c2c98a58800b0074050807f04c602ec35c80f7037200142fd866d0c5a10c401f40798346038a01fc7610e9a0674288858707ba3402002c0b900ea04140538933017201d4014801d014203dc0e082bd00fe) (ReplayFast.packedGroup 6 0x108c204892b06e2018a033c02300ce04a417d40f787b6015436e868501ee1d9c064862d087e0de41bf8423087503de1ed80550dba03dc3428109022e322c3b585ff056e1cdc5cc8125085a0ae439e82951a62018c20487da822f0f6c64582b3185617fc15b812f022e064c13d83d51511045e08b87d1026504a602a8109001a1b7409481310b520eca098c3db19920adc64586dd0a8214ec34180ff08ce06d431a82d3038208943ed4129872a04cc5c3410987b60b3407e80c9080e039c582406780460bec02a8067001a036c08484e90765042602a806701b60034084410b84060812084c3450659036e02a86dd004621fc5c3840902c202e61bb8792814717ec3368c2b07ba078c0c88c250cb205c46ab835c813f26e44ee80550046019c4a282fb0f6a00343f289d1004616bc4e683db199204445e5895c80cf008c43d85fb05f606e41c5405580aa067405d80670b0e13d403a810505ae027c116801d0162296423980ae803b067403a85ad003a02bc05f803517ba058c0f18252813f067405d858709ea01d409a8637013e02c452c80af08e606742d687b505221f9444f86f3082d027e0ce80750b5a027a033c05500ea019c05380a1020a02e405d819d026a06541ed80a30162036c05788691ab5036e0cd8bb51005028e02a8075020a019c11880a70052065403a81351e5a34241dd808e80cf019c049c11f07b6069a033c055017604d4011806709e21d4c27980cf0126028c047812907de09440be40a3816201d40ce83b706960002049c0550176019c27980a3019d019e02a80a1017601d409a8067045a028c0588093006a042c0dd8859011d024e05883db033a04d4057814b1db60fbc13d808f04a2024c0f240a387b60f7c17c83ef080e01b46a0867711ad019e0518055020a01d409a80db07b6394c0338399011d036e31b80750f6a02ec0ce8135019e036c1e587e51ca6019c44f86ed0de6023c1da82b303be03ac00140db80ea027e04f81348147015414283db0b52028403a8135014602c4094808f076e11b2051c05502a1027e7298067011e0ed404f405580aa27745038a110aa20cec60080a31431036613f827a80ab008c0988055137226fc4e08f8f0aa20abc4e1879312ea00c45b183b52115015609880d9001a01544fe810913a5015606c813100aa003406d81098aa247a4077c5870f6e1fa41f585e081b7036402a8109051101567f3802313a203bc4bb8bcb12ba0c9c09e81dd00aa1e4c0b680da826303640d78131138a2e7c4e14131835e0364006802301de3104144855124b604c48158c1912ce09dc3718409170e0eca0d7c023069226e44df89c10aa20abc3c981af12e90d261bd834923d2496c18080310cc20aac22f83dd0ed602fc1ac837685f30f6c15583df0ed6024c13d41df9d963a1c066844505f222540ef437b81b200341bd83db13ae1ed472987e9134a0e661da817c86f7274c0118a2f1fce1e4c0d78976813f0acc1ca809e869327f44e88109821227f40068fe7018625f40d7c30106b200c206cc0d90b5a06bc144c9fd13fe26fc6008fe7051106be06c85ad13fa16e40d789be8447088c13141af93c22744084cc411fce258c01a897c81b303641a481af1372270408489c2835f0d2406c81af006247a401880230802274a0d7c349035e0364011840b06f62f2c92d896505b240aa1bdc0d9069206bc1ed840b073215441dc83b5076e0dec5e843b98aa20ef47ee43998aa216a488f82ab0ed63f7437791e906260c444b3839901be149c1dc85408817275c4ea8933076a0edc1bd89a4869306bc06c85a900460d244dc855108160bea1a4c1af07b603642d4840b006247a4011834888170f6c1ef434997963b344ae41af81b216bc51789e3035e300488741af8b5e273420585af139a13a40068349245a3cb427485af0dda47a41899035035e257a1acc1dd02d90d262d789cd23d240d433c868e81b3008c50089fd083203644ff866312660ed41a4837b06b1036620c83db13fa27444df85a9004610840188c411fce1e4c8ce896312fa150c33080d888430f6c2d483df951e0aac1ef876a883327f4517818f13c2274420c841d8062242a20cc41906923bc400687e7001a1bb406189bf06260c444b1897d035f02fc0d7441ba09e22bc1124419801a106c4fe83950831106e01880c2883328bc4e88aa10cc219a4107897c840310241004417833a02ec2c3811f019e13cc52c800284471164613822286973b3c1a5440b806247a2144c13d12f9045e81f811708460a22201c66312c9100671f89d487ff278c33189e487e740ac3ca41318f26056409843f195423d944cb43e9858e07ec37384411edd0f46625896e877b1ed454c40ff8d164a6c0df92b5029232bc1448402807b0c0433885fb007a393c1bb8729058e017c07f4245921e09140308ae687770ed41bd43b9885618321bdc2ad06f5027e6be908b013e147c8d743b189ea10dc2c54245921e09121c5c3dd19910dee280809e86e307046f8419387ba064a10bcdf5042e0eb4276808086c70654082435d8566438417f4359806246721a5c035015d04a66158607185604a430283d507ae03947a7854086930d244df404787c6011c13ac275025a37ba0a7c14f02690d2650383b713550d161db922d07650cb68f283b2861f3984460430b91061f942d689e085fb)))) (q (q (ReplayFast.packedGroup 6 0x3e1407f83771f3e0b1c37380d680af0e842078f29001d015601e801d004626e44ea826501fe25da01ec01d004600f43c940478dba011a00ec007067a008c15585bf100a0634827801d138227f44e989e31796259418e87d311ca113c25b816a808f001c40285cb1bea04541d6401d800e201400e8047042e115a023c007100a413c0c685bf05560cf40118c410f262a8460083010cc22394575844f096e0d5439c82f10e12055c0b28966803b001c4dc8fe7180225dc17889d4800f008c02a86cd008e001c02e8135033a01d405d80b10b5a13d42c38a59015e015c08f80df098e0b6411880a7000206ec04781fd0566017c00e80a080bf19940d687b71e761fa40f083b5104e0bfc00f8b6480af067405d80750046021c0508057046221ec6a988ff04e1015e3db85ad04d2023c2fe86cd0fca1fa437683b500ae017a043c0b1033a13d42c38a59015e021c11880ad88e608b2043c075033a161c3db85ad06a6227c2ef83b109910176003804700aa1b34011800d010e047c09e84c70002051c056801d8bfa1a0c02e801c815b04f41d44087800e019e01883aa80bf0acc03481c280af17f4037401d909e17f40379040800f011c02a8057033a01d42d687b7000e098c08f8501076a131c11887e8800f0aac02a86cd003a001c118822d112619b40c4809e803b011c02b8007046200741164007808e015c03a819d026a001c134808e800f011c02b80bb09ea06742c380750b5a0aac01183950a2a001c05683a5015d015e02a805f22a6015c1678af31aa60b7a02fc0550d9a008c02f89b9137e299492d87930cc2019c4e085fd06b618b41d18b8709760582033cf8f055e270c6a9897480bf015c188805f027a47ac4bb405f80ae0c44023805500be03bc4be8af300aa015c188897d13fa354c0c7405f92ee2bcc6a98d0280af008c1d58263023e04f423983e92189011e02a802300ae011c02f80f70216019c1168001022e023a033c0f70216011c2fe86cd0d0a021c76a862d07ba01bc55481bd087a0dfc1fb8423024a1f6c0338c9d06ae174a08bc02300aa015c023805f006203dc26c810b87b6224a07bc0470bfa1b34064826107da1c0435a8aa906a23b543928ac4805f09c401786ac813f1bec7bc405f8d060d6a02bc05500ae04d403a80bb0142011c04783b700be02c407b809f03fa06ec6a9810a813f011c047836b00ea0edc04f810b84622cca07bc057033a01d409a8055008e023c1db805f01623b3c05785a9050a03661ed8d5a813f011c047829f1aa631c40dd405f80ae0154366810b013e0c0406c82ab050a017c1ed8df715ce1dac70684230c12018c86988ca813f015c02a810b046201d409a8047011e0edc04f8b3281b3015c03a8055021608c4023814e813f042c1558047011e0edc3dc819d0d9a16a4142805f07b637dc573876b1c1a108c30480e500c614ec2a08b9921a607ec057817f08de1f9c37682870e79017e2d4828507b6080202bc0550046003402380571382268c532809f08ad015e02a805713ba0d1c503405780aa011c0118057076e47e40a382fb008e0edc0a3810b17a1015e07b80d90aa2017c0ac805f01ee03642a88055004632e41888313022e1ee4600897f00ae259208bc04717f1017e07b80d90aa2008c17d80f701b2154402a80470046042c4d787b90f260c44189898112ce015e13b8b7d07c61024366805f00ae37bc0b48f2882171b3437d860308e21abc20f841500bd036602a8047001a008c4fe89ab0216098c08f813d07b6000406c809c8217008c02a800d008e26ac04f818e80bf2b9c02f82010eca091207bc055008e003401189d3134a027c4ea8c0104c6047c09e83db000238340fd409f8d9a1bec3018d530d5e00041f18471082a2b9a023c6cd04ea027c20483e3008e22941ee409f8a7e0acc82084cb06c20d941ee83d7045e003c03183f7084607ca033c2010872108c031405580aa1b74033819d00ea041407b8095014e13f404f40f780ce041403a819d013e0b54033819d0176027c2c384f500aa1b740118c651829027e033810500ea1ed409a8055013e023c1db82cb00ea0674084821481b7163c253409f80ce041403a8055013e029c08b819480cf015436e802300ce098c08f813d01a60fa401880db0aa226fc4be826513fd036e011807992ee2e044ea406780aa008c03389cb13ba14dc3c98c410cc200c416780db12dd019e03c8067001a015401180f70f2600f417240ef801a16b407740f780aa019c03c80f7004626fc29b879318821984018831112c6036c4be40f7801a0a2a06dc111042101e602a802300f21e4c018887f059d01e6033802301b601e407b810b138a161c2d68b630bc20fac3c9410b804616b400684fd138603bc3c940f780f201544ff802305f626fc011887f04ca25f206dc0670f6e00344e885ad00f225143f2407980ce015436e802310f619b42fd807905f5019e00680550dba008c0338263023e1a0c069813d0156045c00081468147199c4bb4067801a008c0338a1f014610144d88c6707c21fa409485a901ee0002051c02301b60bea04fc0a310f5019e01182fb00ce015404f81170046042c099409f80ce027c02a89ed0262052c085841c8297008c099c2cf0f25042e20d86dd159e4ad494d82930eca1f44085413180ce027c4f6805500460bec36e8b870b0a) (q (ReplayFast.packedGroup 6 0x43cc01e809d0062076c1868301015a03cc0068c010026164414c869112ce443c035824281ef164415f825881e72fec4ff40ef800e0bd2056c2c30649027600390f3132a15441f88199134200c400680ad013a0acc0918f06815b11cc0258046813b26542a8803113220abc7658971019a42b201ec00721e600f44e980190802001c08f826313b6274476684c707b605ec4eb403d800e00f4507826d13f900f600390f3007a00642a88462807b001c593801904c6047c2a8803d006a2814503822912f900660038018811b001c14f81528107004c3b1406b85320ce410d406780260e1201bc013019e13cc03a8231014e17ac77183cb00ce0934279819b05420a8c3d380370a4a10d42fa85f080cf004c1354053824e2cd413a404f800a08aa013c01320e100668798792802b1bec30180150f56389a00ac6fb0c0619dc7138d2308a6078c06483dd14fd004e0098007800e00640138015046206341034027802a009c0568007079e37d2013c015001a02bc07780b101e6067200ac007002a0066155831900310096517902b0a6d0066003881308362ecc62d88e5097e113a00ac019002a03bc058800710261b74012808f053e020c0828067014e17cc0954019802a001c40986dd004a006401381990139009e00a808d000e204c36e8027000e204c36e802501de006403583cf0cde33340278aa50976014c2248c8a811b001c40980150dba009400c818d011a027611e898a811b00540c6800710261b74012801900ce01aa041c007102600645628fd705822a92035c1db0ee601ac4c48a1922a61d5a035c7730baa25cc0a389af0cce2bea033c6dd000e204c013c66d0bf61dfc60a40259b2a001a00ac007102600642b3806b004a020c013838f078623bc15980671eea03bc0af889704c6011c70b8411052e08ec0cf8d8b2196458400a82eb043e1cb459183f28107001c0e38027804a0634035856700323c1c0ed8083142226248a98026810717544d68973028e0aba03bc54304c6027451c80df0646109c73b4025800e204c0418077071e0f0c47782b300ce0094191808b02be0bfc70b8411032e0a5c11d407780d628bc0038813003201dc1e78199160e076c8158aae810701ac003802d038e01de2b380190002262c4d389a503b6242a035c007102600640dd808301620284002828100ee01d41e78b0700d501de0ce80ef011a01da079c823017502360038083000a00640dd806b091602ea03bc0ef000e020c0ce881300ee023c15980bb004a0c8c244407781de033c27d8007010604143da82d080d72ed4053401980d6006411682f1040d006600380190dba1a1440980f280330064003829900d60c8407f89ed003201ac0038299064203fc07b80ef044e204c046910d00ee0e7c5fb86811162337c57586911ba501de03b840509f608e43b140ff800e204c2df83cf1b3a0e4a046c0070532204c041869f005a02344ee89a1142237bc0c083cd0dc20f4207bc00706420a6433c80f6803300640358a2f004639ec0038321053203de00388130852001c40982c4811b1b340038813039501de0038321071e0f0c5b04019800e0a6440981e9064203dc053807100ee2af41c0808d00320f3480f840c81ef001c190806b010604143da829910261bbc142869116e62a946688b6080d7001c409818d021601ac36e86851116061407f80f68217001c4098abc80d7001c0c280ff031a098c0358075134228444b7810b143101ae0c680ff022a03dc372800705321a444098b73154a01ac11287d881ef001c14c869110262dcc55281cb19aa1f740e98283115901ae08a800705321a444098b73154a098c07f856701ee01ac4e989d50cc62bea035c7b701fe443400384f5064201ac5b083b516c626547688f24822b001c14c869110262dcc0d4410b861a2f8a012c007071e009202fc05f133503fe33c80070532204c0b9845916e6389455280ff1a821d0479784ed001d03fe5cb8eaf1ae503de05880bb09120672077c007102611d43728aeb044a2e72035c00706420e3c1e188ef056623cc55c8f2b02be4a0c11d404d8bde177c2f084c9009a01aa070ccdf0349035e3db830a8153098c3c940818102021e66f8cbe8103180c28f8e33061e371a033c00707863caa02fc30d12d101764ae830d131d015e13183aa80ab0fb40864047a2a2006a00ec98f09e62642004c4f51b65001e00e8007199a33c40a6802d00120cf40c6844f0152353a00ec00701c2007201ececd0eca185a00ec03d0176001c19e802d020a1eec0508047014e17ac004819900460634054801d011d011e003833d007a067405d8587100a33d42d485df09ce0bc4040403d800e00240118031007a047c09e8647218900f60048066803b0a7c12640098012001c13184cf023d0026004818d000d002600e803d000e03fc15588050b7e172c36e88af0012017201ec047003b007401e8285033a0aac003833d017604d440285cb0656413c457829b015e0c743e98056807b007405d80cf000e0cf40ce8285007a081c09a831b065602bc003833d0176161c01185e102ea07ba01ec01d000e0674142813506520cf405d8587055613d4011832b015e0c7405f8cc908921e8200ec007003a00f42678262807b047c00ec03d003a015202ecf6f0536079c1d0840f14250076155801d00461e4c55083010cc2) (ReplayFast.packedGroup 6 0xcf4142808d0e0622dc222811f1b45023619e802d020a023405385f301a9028e0518c0a83eb0d3c00541d388a236ea093c0e3000a049a0cfc273017905ce0b5800b069e1362093c19d011e162465140d3923e038a056c66712a902565c1868506fe17f466a40798b321b0405e403f888210f4823913314aa049c88a812e805f04cc4858124801700bc00680e30162067403c8589007e00bc1188015001a002c0ce807901c605ac0694079805e08b41188109002900be05680e3016206740178589007e00bc05680bb00f200540b5809502a205ca04ac0ad017600bc0ce807501c6005403c866d02d60a640b986cb012a07d20b9c0e3000a074a079c0e30b120822069c151000a361a017c0ad033a02c407180bb0b2200bc01f40c381e602ea017c0ad01c6067405d8075002a01e4017815103f900be071819d0176005401781fc815b02b40cf8995025626fc0b9875113a102b603c801502d6067c05680011356030c2fd87930a86098c750845900de2a540698d41208e1da41fa8b82815b00540b580ac833f067c100d1e90265067e03c801502e63d8408f91531d421bb408c417380f205ac049879282a309c447f8ea8815b02b43c9402f8df61b2c124802f1d5102b608f826302e6037203cc01502d602b4000807901c602c403a819d0176164401f80bb033a038c04781e703fa023c0ce80e30b22029c01bc19f07ca00dc2d6815103260f040aa85e083cf047c7ba826280f305ac056807913fe2e044be4079815a05ac65c816b00f102b605680e3016201d40ce80bb03ce3e0c09a41e781760674071801501fe079c02681fd800a254a0fac5ad03e7164405a404d8d960a640ce80e30b221a1402682850169079e0ce80e30b220822056c1e702d6016e09e8792806f17f436583c30566014c01b83670e4e1bb435583dd00b6055a01bc0530e4e1ac4357824704c208d41fb838d006d0136365824b0bfa0f0c02680ad18a61a24719828f208d07be1ed8e1b009a02b462982b7208e109422d843f085d02b61e18f750159079e0b580ff0f2507964d189af04ca25ca0a9c13103022e7c0a941e1805a032a0efc37502a1075e59e80e2809b0acc70d8337181d004e009804c83a7004c7e241cb8026351206ac01301a902d60098242800f001c05a41c7800e0aea0e1c01316f501460038050827f001c09f41c1800e075a042c0070109005e0038016837b004c26440cb8026032a0d7c007072106b600989468353001c68541a7800e0fe20cfc0131821065e00983ca832b001c5c541938026227a0c8c00704bd063e00382568243001c090418d800e415a0c4c00714c10606003911082ff001c1a0417d800e43ca0bdc007245d05de003921282eb001c8fb4171800e45aa0b5c007234505a600390de82cb004c7a24155802605520b1c0071e11057e0098ee282b3004c597415780261f920a9c0071439054600987e88203001c08040e3800e038a0a7c00713910536003899e8297001c4b64133800e276a098c007142d04ae0038a048253001c5124125800e27aa091c0070b4d045e00383ae822b001c507410b80261f0a081c0130f8902f600987c8812f001c4c3406b800e26d202dc5a90219013e029836110d60f1413d83f7021900f6003885f130d00de05e800e803f001c50790f30d7500560818007002600f407180bb033a164405890f307ca0054016805b009d00560038015046200f4053807507ca007c0ce80bb016243cc04b810b006e01660c2806a806f0c0405880af061206ec41183db006e01640038cef01c500de003801301c6164401b410b800e004c071819d050a033c2798ee319de1fa444f83cb078100560038013003e00f403a80e3017606742c880b121e602740dd8309015e11cc08f8014803f001c01e80e3017606742c880b1003e00fa081c007007a04d40ce80e3016202ec2c883d881e7001c009819d1e3e038a01bd0f30195007e01e80bb003e047c1a78007007a02c405d801f023e43cc03a80370462025e08f826301fe01ae7ba8097011d00de003801301c606742c890f3098e00143e1401f800e038c0ce8591016243cc00f8007002600b400283e501c6016c115401f800e004c879819b01c60284058819d07ca01ac053823100ea007c0dd8591006e03cc0578185019e13cc7e186110a2103ce003801301c606742c880eb191e0da41b9808f078602b629490a4806f001c00990f30336038c050819d07ca029c1188075003e06ec1908591006e06140578c8f14b202b41b984f100b3023c61583c30c122d6a00fc0130bd616440d581ad0cca112c03386310c5620ac42b887900b217bc0fa83c70cf605dc00f406b800e004c071819d0b2202c4879806b005a248c02740ad800e09f4071409d864202b2035c007002601d4071819d0b2243cc00ac0cb098e0054067403d807a0c04018806b131e274c0ed80ad01fe32a2035c007007a00c4180809d141e27f44cb80f703b60c343488299015a2594504818500d603cc508880d07a6040a079c0070026278c4fe800d21e643ec68d87e50c7241c204ec03d00620c0404e81db061a1a4414c80ad01fe03cc40683cf181a2ae480f8c931802259a07fc263030a047a079c007007a0c04018809d03b602b487980ef01e62fec50c40f3807a0c04018809d03b602b418680f3030a44244b340f3800e))) (q (q (ReplayFast.packedGroup 6 0xd3c85f80cd11ce021200dc01b03e1007e00082ab037e084494d92b5063633b40b881491cbe018c1d682950e1213b4106401b9816007c00d800100320cf402d81c900b1016e3b68019027e0cf202cc66712e625d41b680a2808f3d7c000403f8132000200fc01b003e013401f866712ce0b9c4ff403f8002006c068804d12fa0b9c4aa401f80321db41a7838680370064016801b00820cf44ff85890359006e00c802d00820cf46058663003d00660118019007e053c098805b01a9006602c803f003226dc4e5836d1ed6277200cc03f003601643b6803f0032017c023879304ca04f41fe8976808f000400c80590eda269402e858d008d017e000876d039e23ac333804712e901763b6803f03c9008600086cb0bfa0984158876b07ba06e401040599962195401f801b0eda00641ed803711d61984333805900ba25dc4ba8f1b12f9017600081bf256a4a6c0e4818d0c6a05c40a480c702460bda02cc0010eda05ec4b98047836e03a200dc76d135e006c4e1403f803200fc000813101a2025c333817e806f0f6c2fe8036807f000401f801901a2262490f8a18807f011c32a40338d06013408e804502f2000402680450d060c641cd8873006617fc21e848309a600fc316404d80020c6434182ab0222044a023c00111d6198400c80d10eda02ac054403f8e66050a01bccc9000100460088f6b0272247a00cc17d218a05f400c805a806b05f48d5403193fe434441c401981fe0062013c3f709c9007617e8a18802b05f400a401b86da27fc0528b10802b04c471f81148027270c4e089bf0c36256a008c2bd0001002e6c3810b0b1a2742003c67101ba3a8422c855b153e1c5c609878e8003000431b800b000e00c40e38135036602c418183050e0635040dd8071015e01d477d8035076a08b41428fca800f00440058001000e006c0588309015e0c0400a866d0026023c159833520da117c382918708ba22da009c01101620054009800503ad004e000800702a10046000800b000e076c0cc800b0002001c0ed8047001a0c0411e898b0566143c83681e3230e18141c1400783fe0272000c00b000200b400b8199067a001c01881c7046e093a003c00b000200b400b8199067a05ac00381db024d001e0058301101a0f3c0168017053230342098169028a06440038e350ff9001e14c880d069e42fc1e9861d0ba50006003816b0022038c058819d019e000405790ef017602dc3cd40018022038c0b58001046e030a000c015000e00440ce80a700ea02c40718231001605ac0098001011e02ec08f83630b2200da009c3e50c1e03ac0ce807501c607a405983170176047c0e6885b0b22214c3358bfd020a01345eb808e802308c40038011133226844c889950bf20534517816b003a4524534863b0a4100460038a2f001600c4118830d002a00444af896312de259c0058013162a017a009c5af00160c340a581db0d0a0a6436581f300b900460b5800b000e00c400a8231002600440948a19140e27744538a1f01ee072a008c16b0016001c01880150026054c00581db03da00c405981d5002a082c0b58007002608ec0218685053228bc118830100220acc1e18187004e01cc52580d6804f0d7c0e89047025a13ac0974011800e00444ea89af02ee2f5a008c16b004e22fc4f089ab140227440af83731266019c00880790dd1009e2218027162a2db45eb402799de2732009c1db016607543428043145e08c40098a0713ba06544f6803f004e0bbc7588e8705e6033422284e703d611f201fc12919de26da009c6cb0bfa076c34282991926010c059820b145e08c40098181025604c4099803f0686009c2c38036807f04cc0ea82990f3e01642c380b480271b2c0ed8685053228bc118801313fe275488781f28027076c34283e5145e004c1a18cfb004e163401b85bb01ae0b844f086f902b60f02013c03f1061004e36585fd03b602cc0ea86850532324c021820b145e1e7c29b8013053e016406b80730c72278401389d080e70bbc2c480b480b309e4554806307da461c03f40138d96076c3428a2f135648b40bd80b4800f002c18080130162005400380af06120c140dd81350532067c712805900e60acc67d8077016e034a039c013033a005400380f300b3002c05880af061206ec1828135033a038c0b9810f19de02ea003c0130162002c0b5819d00ea038c11883010176016409a80510052371400383b5056639d202cc07504620162009c00b011a01cc00989a1132a255c2d6891300b9004e039800b006202341f28231061a25bc4b1814b0b5a162413185e10326004a039c015011a08c40058031008e05cc1ed83010532067c342815500e60adc073816501ca10f40e9842519be003c0fb81d920ca18b411f871f18d5067e0ea821282cb039c15b86cb1bde059413086b109da08ca039c3db00e609ec2a04173878607ba0b2c6cb1bde1cf20aac45108aa337c629408d801600c4118816b1eea02340c28f06811b002c018818503b5004e0aa801280e700c40b5889d00e6076c4c5400b811a00340b5800b0332038c0168017011e0dcc002819f06790236005802d02e6038c0468237000a05940cc41f58b122742051cf6b014505ce0b98201025505ce046800b03320cf40b9837d1ed632ac4e8417394ca3d8206ac265012d02360058199002a05ac0fa8173019e) (ReplayFast.packedGroup 6 0x210c000403186320002012c39d0001007e0628000803b0aac000401985c6000200bc2dd0001003e1568000801b0e240004003800e000c0168016801325dc33389d48007000c0038001022201bc0b040038032000c004811500aa00f2004c00300120004003800f0cee02fc006400f80f240ac5148001063a001c517862700cd00260018001000e0c7400486612056046c006c39707ae3ca2004ca2900020c7400382ad145e024c73a81fb00e64392001c00f003203ac003813d003e0b646818aa107fe0074004800d05c2035c2dc8197099a09bc01a8002801f003c08a812b0266154400380ef003f000419986791bd62d3c05f82ec801f000400c8691008604f403181ed056a0f746818537003e003c17e8576801f04040be800f0195007e87b866302ed003e0008007001a014c00f8c97076a0f5c00783f71672043200fc001000e3e2c2778007001a014c36783e30e72043437685a91d050066026800700fa3dd400c8024802b00041ed8389055a013a003c007002a0104019837700621a1400f403180020054020803304c6001c01d83770652300401840338002001c02080470066011408882ab00aa005419e83010d0601bc23483fb0a05011e00081c9008b001c0228015005a069c020805502fa017c19e404580020054194805b008a045409886630241011600a802d150e0106000800706020054023825b0482000400380450082016400a8b6f019a0cf41468089062a25e2023c007008a010400a806100b20cf42c4876d03c101060268001002a0cf40208b6f019a037c095828d02490106000801516de037c0228007005a42fc0d388e700ba000400a833d04b60aac03c8045000e0c0429582db06d20102022c001002a01f451e403380ae26e200dc17d0195005600a8007003600cc03182cf00020aac180805506ee02fc81a800d0432011c65f8311076a13a47e540338002006c1558015000e0c0401983771cea09fc5ee8e0f1a9a078c71280df160a01b2019c3070001006e00a801b009200cc00a801b009228bc0228097055e0452022c01500460112024c0490001006e00a80070602012c042807b0e0a03f4111801b0136019200dc015000e0c04025806b00360182042c0010556038200dc0150046006a035c001055639d462a8bdd01be0ed40f181c31c4a16a48514061812e0c540a54057862225da01dc96506262702018c9670626270a00ac015000e00c401d8055829e0c4404b403b800e005401882cf007640d409d80470622199c4e1404792ea25f41f3897680770004003837704fe14046a680d90076011c4a080aa808f021401dc0790eda051c5888a64806300540188129025605d401d8159024900c60008023002a04041558007060200ec5179149008e00c2009c0130626100c4b3403b8002005408082ab000e0c0401d8047808e4ad494d8111034605c40a481d9022e0a5404a403b800e0b64009831300ae258a01ac6630c760f22018c0310cc600d200ac001002a04c4003803b02960c5404b80d1022a198c01181c1229100ee00a804d000200ec815817e80831db405e4015802a010401980548083000400a8a2f01a20b7c00080150082034403e8a2f000e01841778589011a015c48d80f1112101865178c888083010400a80330082005402aca2f010901060008015145e0344644800101a2005451782df00020054068807d000e0c04517805500820f8c030869105321b3c03582a9063e022a046c9e513c6186c4af405580020054068807d000e0c045178055008301043b680cb12a632a487b405580aa0fb41fb808b80020aac19b82a9116a0ba202ac001073601540458205146d022e00082ab035101f601d8000805f0f6c03e83ef07ee043414e818902822cd48374015800200540038301005e02140268c791c4a06d2043c6831af102163b6902b229101664be831512c500be00a800105560cdc03f80d105321a44017807919121db4065805900d501fe0008c0f05d101ae27686ff0e7901663b6833e80af259c4b789651f1e2572017c001030a055434880d105560cdc3b683db04f61504073800f09da009c01784dd0196161421d402f8002009c14c873d09ca058c259842503f23c2c90b40278dfe009a00ac2630002003428080df19b6062c8a983b51671001e02c802f002a01fc035800700ad01ae00a807f00b204a4035800d026602140a7890b024a2dd475040858002016403f8015026607fc19880970592052a03fc059026605f465c812a80f316340fa406d800214045ee81e300da03048da407780020c6415580390442021a02ac00107ba06c4555403980020c64155822119be0ba436f9257034a022c0f1800f07ba00e40b7805480e70fbc06c4071800217ec2344067808206b2031c00103ba0c6c0b6405f82ce312202ec7031b1d016632a801508e607c2022c001007e006400d811d0cee0aac18c845f0082040c1b48059008a09540d04059841e000201fc0010cee0aac18c845f0c06159410c839708a600e4174401b800219dc155831908be006422c84c70096006c020800b11aa15641f782e8803700042fd821d01f5006600082ab017e0e0a00ac01b026204ac02c80970cce06bc00a801b003200fc017405b899e000202cc01b0256016402d814b02ba053a02dc0010392005600d801480b3006c00c800116de)) (q (ReplayFast.packedGroup 5 0x16440074001801201740018007017606742c8802300ea0004067822d050a047c2798193032e099c06d81bc8003000c00380750176002c74680030012000433680710d72001413886fb013e015c3cf400b80120424000c00d0002002c003400d8006003409a8051031d00360038003001a02ec000858d0046042a006c003001200fc0c74001800e000c0068003000e0cf403a80a1017600240ce80011dca041401c86b912a500060038003033a00c400e80a1017600240008bff1dca041403b8b350102007c01280188013001c0018009067a00b4002800b8046002a007c005021500260018009026a003c03a8231033a01442d6802902ad00260018007001e01d4118800900520712004c009001e000c00386cb0bfa02ec2c680230d0601bc01a80471062032401e843104c604da007c003001e004403a400f8006004c376800f00ea001c001825c80270084004400f800601d40078011800a0674001800712a602ea007c0370013000c0038009001b04d40ce817d017601442c880ca8013001c0048003001a0f940508075033a003c1a180bb12a6041c36381e70021003e006800300ea06740538231000e0464001808f0b5a1bdc00180a1000e00240ef400d8006001c03a819d001a02ec2c88003001e014c00a804900b2033a007c01b000d003600380090006023c0ce80a7014217ac0be8075046202ec2c8800d037606ac00780cf023e0a14279808302be0efc0c982a7054a10cc1d38090801f000c003800d033a02ec2c8817d019600c400e800f008a01fc66f804306de0102007c6ff005d00360018007033a02ec2c8817d046201f407f80af01da001c00e817d02aa0cdc13d807f09da009c06540098006066a003c0e30007000c003814b00b60032003c0070006098c009876d009a02e2003c0130006098c00383771659001e00980070012005c3308003001e00c4590845f0081004e00980630011004e003802b0013004c00b8003000e00240a581310cce025c019800d829e31040994009801a000c01d8377165a005c004800320ba1554056403b8026012c003400d8026003400181f0806b17fc0434013806a016c0098b2d002e0154331905c806b005c08a86630261004e00b80030025005e00180f4801b0c04001803b000e003c0068033002e00d47cd9217009d0136003800d000600c401a804d00761434590405b800e0034001864d009901661da815880af180c0068069214901560018dfe800302fc000404f869a0002026ca370001012e07c800080932934000404783060002022ccdb0001010e174800080832354000403d865e000201dcc79000100d67d380008067) (ReplayFast.packedGroup 0 0x1c0018001026a02ec011819d00a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h91 h100 h106 h112 h120 h122 h123 h125 h173
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3263 u123 123) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z981,(R Z4142 u112 112),Z981,Z981⟩,Z1622,(R u121 Z2523 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3793,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1155 71),(R u100 Z1850 100),(R u120 Z2684 120)⟩,⟨⟨Z557,Z3965,Z557,Z557⟩,Z1375,(R u121 Z2104 121),(R u120 Z2836 120)⟩,⟨⟨Z760,Z4042,Z760,Z760⟩,Z1497,(R Z2327 u125 125),(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3321,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1022,Z4165,Z1022,Z1022⟩,(R u65 Z1673 65),Z2573⟩,⟨⟨(R u65 Z403 65),Z3904,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1225 57),(R u6 Z1915 6),Z2729⟩,⟨⟨Z610,Z3983,Z610,Z610⟩,(R u91 Z1406 91),(R Z2191 u171 171),(R u120 Z2888 120)⟩,⟨⟨Z840,Z4062,Z840,Z840⟩,Z1522,(R (R Z2376 u106 106) u112 112),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3386,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1056 u69 69),(R u100 Z1731 100),(R Z2616 u179 179)⟩,⟨⟨Z450,(R Z3924 u112 112),Z450,Z450⟩,Z1283,Z1952,Z2761⟩,⟨⟨(R u70 Z668 70),Z4003,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1427,(R Z2222 u123 123),(R u120 Z2910 120)⟩,⟨⟨Z889,Z4095,Z889,Z889⟩,(R Z1555 u27 27),Z2401,Z3158⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3613,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,Z1789,Z2647⟩,⟨⟨(R u91 Z512 91),Z3945,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1320 u122 122),(R u71 Z2003 71),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z717 71),Z4023,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),(R (R Z2272 u106 106) u112 112),(R u57 Z2928 57)⟩,⟨⟨Z937,(R Z4124 u112 112),Z937,Z937⟩,(R u91 Z1579 91),(R (R Z2458 u64 64) u176 176),Z3228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3295 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,Z4147,Z986,Z986⟩,Z1627,(R u121 Z2531 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3817,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1187 u56 56),Z1880,Z2688⟩,⟨⟨Z566,Z3969,Z566,Z566⟩,Z1389,(R Z2112 u106 106),(R u120 Z2840 120)⟩,⟨⟨(R Z787 u112 112),Z4047,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1508,Z2332,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3352,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1034,(R u65 Z1681 65),Z2583⟩,⟨⟨(R u65 Z412 65),Z3908,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1237 u27 27),(R u6 Z1924 6),Z2738⟩,⟨⟨Z618,Z3989,Z618,Z618⟩,(R u91 Z1410 91),(R Z2196 u171 171),(R u120 Z2893 120)⟩,⟨⟨Z856,Z4081,Z856,Z856⟩,Z1528,Z2382,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3424,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1076 6),Z1763,Z2624⟩,⟨⟨(R Z472 u106 106),Z3928,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1293 u154 154),(R u7 Z1968 7),(R Z2779 u56 56)⟩,⟨⟨(R u70 Z676 70),Z4009,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1453 u157 157),Z2227,(R u57 Z2916 57)⟩,⟨⟨Z896,Z4100,Z896,Z896⟩,Z1564,Z2422,(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3639,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1126 7),(R u100 Z1828 100),Z2662⟩,⟨⟨Z522,Z3951,Z522,Z522⟩,(R u91 Z1351 91),(R (R Z2034 u36 36) u56 56),Z2797⟩,⟨⟨(R u71 Z726 71),Z4027,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2304,(R u121 Z2944 121)⟩,⟨⟨Z951,Z4129,Z951,Z951⟩,Z1590,Z2488,(R (R Z3234 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3303,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,Z4152,Z998,Z998⟩,Z1637,Z2553⟩,⟨⟨Z368,Z3868,Z368,Z368⟩,(R u120 Z1198 120),Z1886,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z576,Z3975,Z576,Z576⟩,Z1393,(R Z2138 u170 170),Z2845⟩,⟨⟨(R u65 Z824 65),Z4053,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2341,(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3373,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1041,Z1693,(R Z2591 u122 122)⟩,⟨⟨Z431,Z3914,Z431,Z431⟩,(R u121 Z1252 121),(R u70 Z1940 70),(R Z2748 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3995,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1414,Z2203,(R u120 Z2900 120)⟩,⟨⟨Z873,Z4085,Z873,Z873⟩,Z1532,Z2389,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3472,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1091 70),(R u100 Z1774 100),Z2633⟩,⟨⟨Z481,Z3934,Z481,Z481⟩,Z1301,(R u71 Z1988 71),(R u120 Z2783 120)⟩,⟨⟨Z686,Z4013,Z686,Z686⟩,Z1459,Z2235,(R u57 Z2920 57)⟩,⟨⟨Z905,(R (R Z4115 u106 106) u112 112),Z905,Z905⟩,Z1569,(R Z2429 u112 112),Z3200⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3651,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1139 71),(R u100 Z1835 100),(R u100 Z2676 100)⟩,⟨⟨Z533,(R Z3957 u106 106),Z533,Z533⟩,(R u91 Z1360 91),Z2064,Z2819⟩,⟨⟨(R u71 Z732 71),Z4032,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2311,(R u57 Z2949 57)⟩,⟨⟨(R Z972 u148 148),Z4133,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1609 u64 64) u160 160),(R u57 Z2497 57),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,Z4157,Z1002,Z1002⟩,(R u1 Z1644 1),(R Z2565 u178 178)⟩,⟨⟨(R u1 Z382 1),Z3900,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u120 Z1207 120),Z1895,Z2704⟩,⟨⟨Z580,Z3979,Z580,Z580⟩,(R u91 Z1402 91),(R Z2142 u170 170),Z2850⟩,⟨⟨(R u65 Z832 65),Z4057,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,Z2346,(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3380,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1051 u69 69),(R Z1716 u36 36),Z2595⟩,⟨⟨Z440,Z3920,Z440,Z440⟩,(R u121 Z1260 121),(R u70 Z1947 70),Z2753⟩,⟨⟨(R u6 Z650 6),(R Z3999 u112 112),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1418,(R Z2217 u123 123),(R u120 Z2906 120)⟩,⟨⟨Z880,(R Z4091 u106 106),Z880,Z880⟩,Z1543,Z2394,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3553,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1099 70),(R u100 Z1780 100),(R Z2642 u123 123)⟩,⟨⟨Z504,Z3938,Z504,Z504⟩,Z1312,(R u71 Z1997 71),Z2787⟩,⟨⟨(R u7 Z701 7),Z4018,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1466,(R u100 Z2257 100),(R u57 Z2924 57)⟩,⟨⟨(R u91 Z929 91),(R Z4120 u106 106),(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1573 91),(R Z2433 u112 112),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3690,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),(R u100 Z1846 100),(R u120 Z2680 120)⟩,⟨⟨(R Z551 u140 140),Z3961,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2074 57),Z2824⟩,⟨⟨Z749,Z4038,Z749,Z749⟩,Z1492,Z2320,(R u57 Z2953 57)⟩,⟨⟨(R Z977 u148 148),Z4138,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1615,Z2511,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3291,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,(R Z4144 u112 112),Z982,Z982⟩,Z1623,(R u121 Z2525 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3797,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1156 71),(R u100 Z1851 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z560,Z3966,Z560,Z560⟩,Z1386,(R u121 Z2106 121),(R u120 Z2837 120)⟩,⟨⟨Z766,Z4043,Z766,Z766⟩,Z1499,(R Z2328 u125 125),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1025 u5 5),Z4166,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1675 65),Z2577⟩,⟨⟨(R u65 Z405 65),Z3905,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1226 57),(R u6 Z1918 6),Z2730⟩,⟨⟨Z612,Z3984,Z612,Z612⟩,(R u91 Z1407 91),(R Z2193 u171 171),(R u120 Z2889 120)⟩,⟨⟨Z845,Z4077,Z845,Z845⟩,Z1523,(R (R Z2377 u106 106) u112 112),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3390,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1057,(R Z1744 u106 106),(R Z2618 u179 179)⟩,⟨⟨Z453,Z3925,Z453,Z453⟩,(R Z1290 u154 154),Z1958,Z2762⟩,⟨⟨(R u70 Z670 70),Z4004,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2223,(R u120 Z2911 120)⟩,⟨⟨Z892,Z4096,Z892,Z892⟩,(R u91 Z1561 91),Z2419,(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3632,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1110,Z1798,Z2649⟩,⟨⟨Z513,Z3946,Z513,Z513⟩,(R Z1321 u122 122),(R u71 Z2004 71),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z720 71),(R Z4024 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2276,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R u91 Z939 91),Z4125,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1584,(R (R Z2459 u64 64) u176 176),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3297,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,Z4148,Z988,Z988⟩,Z1634,(R u121 Z2532 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3823,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u120 Z1193 120),Z1881,(R u100 Z2689 100)⟩,⟨⟨Z569,Z3970,Z569,Z569⟩,Z1390,Z2126,(R u120 Z2841 120)⟩,⟨⟨(R Z789 u112 112),Z4049,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1509,Z2334,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3353,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1035,(R u65 Z1682 65),Z2586⟩,⟨⟨Z417,Z3911,Z417,Z417⟩,(R u121 (R u91 Z1246 91) 121),(R u6 Z1925 6),Z2742⟩,⟨⟨Z619,Z3990,Z619,Z619⟩,(R u91 Z1411 91),Z2198,(R u120 Z2896 120)⟩,⟨⟨Z858,(R Z4082 u112 112),Z858,Z858⟩,Z1529,Z2383,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3425,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1077 6),(R Z1768 u36 36),Z2626⟩,⟨⟨(R Z473 u106 106),Z3929,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1294 u154 154),(R u7 Z1976 7),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z677 70),Z4010,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1454 u157 157),Z2229,(R u57 Z2917 57)⟩,⟨⟨Z897,Z4101,Z897,Z897⟩,(R u91 Z1565 91),Z2424,(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3641,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R u100 Z1830 100),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨Z527,Z3952,Z527,Z527⟩,(R u91 Z1353 91),(R u100 Z2038 100),Z2804⟩,⟨⟨(R u71 Z727 71),Z4029,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,Z2306,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z955,Z4130,Z955,Z955⟩,Z1593,(R u57 Z2490 57),(R (R Z3235 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z3305 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,Z4153,Z999,Z999⟩,Z1638,Z2560⟩,⟨⟨(R u1 Z373 1),Z3896,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1200,Z1889,(R u100 Z2693 100)⟩,⟨⟨Z577,Z3976,Z577,Z577⟩,Z1394,(R Z2139 u170 170),Z2846⟩,⟨⟨(R u65 Z826 65),Z4054,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,Z2342,(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3375,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1043,Z1698,(R Z2592 u122 122)⟩,⟨⟨Z433,(R Z3917 u106 106),Z433,Z433⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3996,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1415,Z2209,(R u120 Z2901 120)⟩,⟨⟨Z875,Z4087,Z875,Z875⟩,Z1533,Z2390,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3517,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1093 70),(R u100 Z1775 100),Z2636⟩,⟨⟨(R Z495 u27 27),Z3935,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1306,(R u71 Z1991 71),Z2784⟩,⟨⟨(R u7 Z691 7),Z4014,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1460,Z2236,(R u57 Z2921 57)⟩,⟨⟨Z925,(R Z4116 u106 106),Z925,Z925⟩,Z1570,(R Z2430 u112 112),Z3204⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3663,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),(R u100 Z1836 100),Z2677⟩,⟨⟨Z539,(R Z3958 u106 106),Z539,Z539⟩,(R u91 Z1362 91),(R u57 Z2067 57),Z2820⟩,⟨⟨Z735,Z4034,Z735,Z735⟩,Z1488,Z2313,(R u57 Z2950 57)⟩,⟨⟨(R Z973 u148 148),Z4134,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1610 u64 64) u160 160),(R u57 Z2499 57),Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1003,Z4159,Z1003,Z1003⟩,(R u1 Z1655 1),(R Z2566 u178 178)⟩,⟨⟨(R u65 Z396 65),Z3901,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1210,(R Z1900 u69 69),Z2707⟩,⟨⟨(R Z602 u5 5),Z3980,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1403 91),(R Z2143 u170 170),Z2858⟩,⟨⟨(R u65 Z834 65),Z4058,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1518,Z2348,Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3382,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1053 u69 69),(R u100 Z1720 100),Z2600⟩,⟨⟨Z442,Z3921,Z442,Z442⟩,(R u121 Z1261 121),(R u70 Z1949 70),Z2758⟩,⟨⟨(R u70 Z661 70),(R Z4000 u112 112),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,(R Z2219 u123 123),(R u120 Z2907 120)⟩,⟨⟨Z882,Z4092,Z882,Z882⟩,Z1544,Z2396,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3585,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1100 70),Z1783,(R Z2644 u123 123)⟩,⟨⟨(R u91 Z506 91),Z3942,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1317 u122 122),(R u71 Z1999 71),Z2788⟩,⟨⟨(R u7 Z703 7),Z4019,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R u100 Z2258 100),(R u57 Z2925 57)⟩,⟨⟨Z931,(R Z4121 u106 106),Z931,Z931⟩,Z1575,Z2436,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3696,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),(R u100 Z1847 100),(R u100 Z2681 100)⟩,⟨⟨(R Z552 u140 140),Z3962,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2076 57),(R u120 Z2833 120)⟩,⟨⟨Z752,Z4039,Z752,Z752⟩,Z1493,(R Z2323 u125 125),(R u57 Z2954 57)⟩,⟨⟨Z978,Z4139,Z978,Z978⟩,Z1616,(R u121 Z2516 121),(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z3292 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z983,(R Z4145 u112 112),Z983,Z983⟩,Z1624,(R u121 Z2528 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3799,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1158,(R Z1874 u5 5),(R u120 Z2686 120)⟩,⟨⟨Z561,Z3967,Z561,Z561⟩,Z1387,(R u121 Z2107 121),(R u120 Z2838 120)⟩,⟨⟨Z771,Z4045,Z771,Z771⟩,Z1500,Z2329,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1027 u5 5),Z4167,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1676 65),Z2579⟩,⟨⟨(R u65 Z409 65),Z3906,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1234 57),(R u6 Z1921 6),Z2732⟩,⟨⟨Z613,Z3987,Z613,Z613⟩,(R u91 Z1408 91),(R Z2194 u171 171),(R u120 Z2890 120)⟩,⟨⟨Z847,(R Z4079 u106 106),Z847,Z847⟩,Z1525,(R (R Z2378 u106 106) u112 112),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z188,Z3415,Z188,Z188⟩,(R u6 Z1067 6),Z1746,(R Z2620 u179 179)⟩,⟨⟨Z459,Z3926,Z459,Z459⟩,(R Z1291 u154 154),(R u7 Z1965 7),Z2770⟩,⟨⟨(R u70 Z673 70),Z4005,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u157 157),Z2224,(R u57 Z2914 57)⟩,⟨⟨Z894,Z4097,Z894,Z894⟩,Z1562,Z2420,(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3633,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1116 7),(R u100 Z1826 100),Z2651⟩,⟨⟨(R u91 Z516 91),Z3947,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1349 91),Z2005,(R u120 Z2794 120)⟩,⟨⟨(R u71 Z721 71),Z4025,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2280,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z942 91),Z4126,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1587,(R (R Z2460 u64 64) u176 176),(R (R Z3232 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3299 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z4150,Z989,Z989⟩,Z1635,Z2537⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3854,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1194,Z1883,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z574,Z3973,Z574,Z574⟩,Z1391,Z2130,Z2843⟩,⟨⟨(R Z790 u112 112),Z4050,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1510,Z2335,Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3359,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1037,(R u65 Z1684 65),(R Z2588 u122 122)⟩,⟨⟨Z421,Z3912,Z421,Z421⟩,(R u121 Z1249 121),(R u70 Z1935 70),Z2745⟩,⟨⟨Z622,(R Z3993 u106 106),Z622,Z622⟩,Z1412,Z2200,(R u120 Z2898 120)⟩,⟨⟨Z860,Z4083,Z860,Z860⟩,Z1530,Z2385,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3427,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1086 70),(R Z1769 u36 36),Z2627⟩,⟨⟨Z474,Z3930,Z474,Z474⟩,(R Z1295 u154 154),(R u7 Z1977 7),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z679 70),Z4011,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1456,Z2230,(R u57 Z2918 57)⟩,⟨⟨Z898,(R Z4113 u106 106),Z898,Z898⟩,(R u91 Z1566 91),Z2425,Z3198⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3642,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R u100 Z1832 100),(R u120 Z2674 120)⟩,⟨⟨Z528,Z3953,Z528,Z528⟩,(R u91 Z1354 91),(R u120 (R u100 Z2043 100) 120),Z2806⟩,⟨⟨(R u71 Z729 71),Z4030,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1485,Z2307,(R u57 Z2947 57)⟩,⟨⟨Z963,Z4131,Z963,Z963⟩,Z1599,(R u57 Z2493 57),(R (R Z3236 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z3308 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,Z4155,Z1000,Z1000⟩,Z1639,(R Z2562 u178 178)⟩,⟨⟨(R u1 Z376 1),Z3897,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u120 Z1202 120),Z1890,Z2700⟩,⟨⟨Z578,Z3977,Z578,Z578⟩,Z1395,(R Z2140 u170 170),Z2847⟩,⟨⟨(R u65 Z828 65),(R Z4055 u112 112),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,Z2343,(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3376,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1045,Z1701,(R Z2593 u122 122)⟩,⟨⟨Z434,(R Z3918 u106 106),Z434,Z434⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1944 70),(R Z2751 u125 125)⟩,⟨⟨Z633,Z3997,Z633,Z633⟩,Z1416,Z2211,(R u120 Z2902 120)⟩,⟨⟨Z876,Z4088,Z876,Z876⟩,Z1534,Z2392,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3519,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),(R u100 Z1777 100),Z2639⟩,⟨⟨(R Z500 u27 27),Z3936,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1307,(R u71 Z1993 71),Z2785⟩,⟨⟨(R u7 Z694 7),Z4015,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,Z2239,(R u57 Z2922 57)⟩,⟨⟨(R u91 Z926 91),(R Z4117 u106 106),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1571 91),(R Z2431 u112 112),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3670,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),(R u100 Z1837 100),(R u120 Z2678 120)⟩,⟨⟨(R Z549 u140 140),Z3959,(R Z549 u140 140),(R Z549 u140 140)⟩,(R u91 Z1365 91),(R u57 Z2070 57),Z2821⟩,⟨⟨Z739,Z4035,Z739,Z739⟩,Z1490,Z2315,(R u57 Z2951 57)⟩,⟨⟨(R Z975 u148 148),Z4135,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1612 u64 64) u160 160),(R u57 Z2503 57),Z3247⟩⟩⟩,⟨⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨Z1004,Z4160,Z1004,Z1004⟩,(R u1 Z1656 1),Z2570⟩,⟨⟨(R u65 Z399 65),Z3902,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1216,(R Z1901 u69 69),(R Z2722 u181 181)⟩,⟨⟨Z607,Z3981,Z607,Z607⟩,(R u91 Z1404 91),Z2170,(R u120 Z2886 120)⟩,⟨⟨(R u65 Z835 65),Z4060,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1519,Z2363,Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3384,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1054 u69 69),(R u100 Z1722 100),Z2606⟩,⟨⟨Z443,Z3922,Z443,Z443⟩,Z1269,(R u70 Z1950 70),Z2759⟩,⟨⟨(R u70 Z664 70),Z4001,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,(R Z2220 u123 123),(R u120 Z2908 120)⟩,⟨⟨Z884,Z4093,Z884,Z884⟩,Z1549,Z2398,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3602,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),Z1784,(R Z2645 u123 123)⟩,⟨⟨Z507,Z3943,Z507,Z507⟩,(R Z1318 u122 122),(R u71 Z2000 71),(R u120 Z2790 120)⟩,⟨⟨(R u7 Z706 7),(R Z4021 u106 106),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1471,Z2259,(R u57 Z2926 57)⟩,⟨⟨(R u91 Z933 91),(R Z4122 u106 106),(R u91 Z933 91),(R u91 Z933 91)⟩,Z1576,Z2439,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3756,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R u100 Z1848 100),Z2682⟩,⟨⟨(R Z553 u140 140),(R Z3963 u112 112),(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2078 57),(R u120 Z2834 120)⟩,⟨⟨Z755,(R Z4040 u112 112),Z755,Z755⟩,Z1494,(R Z2325 u125 125),(R u57 Z2955 57)⟩,⟨⟨Z979,(R Z4140 u112 112),Z979,Z979⟩,Z1617,(R u121 Z2519 121),(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3294,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z984,(R Z4146 u112 112),Z984,Z984⟩,Z1626,(R u121 Z2529 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3810,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1163,Z1879,(R u100 Z2687 100)⟩,⟨⟨Z563,Z3968,Z563,Z563⟩,Z1388,(R u121 Z2109 121),(R u120 Z2839 120)⟩,⟨⟨Z777,Z4046,Z777,Z777⟩,Z1502,Z2330,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3351,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1032,(R u65 Z1679 65),Z2580⟩,⟨⟨(R u65 Z411 65),Z3907,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1235 57),(R u6 Z1923 6),Z2733⟩,⟨⟨Z616,Z3988,Z616,Z616⟩,(R u91 Z1409 91),(R Z2195 u171 171),(R u120 Z2892 120)⟩,⟨⟨Z854,Z4080,Z854,Z854⟩,Z1526,(R (R Z2381 u106 106) u112 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3417,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1073 6),Z1760,Z2623⟩,⟨⟨(R Z469 u106 106),Z3927,(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1292 u154 154),(R u7 Z1967 7),Z2771⟩,⟨⟨(R u70 Z674 70),Z4006,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u157 157),Z2226,(R u57 Z2915 57)⟩,⟨⟨Z895,Z4099,Z895,Z895⟩,Z1563,Z2421,(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3635,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1120 7),(R u100 Z1827 100),Z2656⟩,⟨⟨(R u91 Z519 91),Z3948,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1350 91),Z2011,Z2796⟩,⟨⟨(R u71 Z723 71),Z4026,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2303,(R u121 Z2943 121)⟩,⟨⟨Z947,Z4127,Z947,Z947⟩,Z1588,(R (R Z2461 u64 64) u176 176),(R (R Z3233 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3301 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z994,Z4151,Z994,Z994⟩,Z1636,Z2541⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3866,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u120 Z1196 120),Z1884,(R u120 Z2691 120)⟩,⟨⟨Z575,Z3974,Z575,Z575⟩,Z1392,Z2135,Z2844⟩,⟨⟨(R u65 Z821 65),(R Z4052 u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,Z2340,(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1039,Z1687,(R Z2589 u122 122)⟩,⟨⟨Z424,Z3913,Z424,Z424⟩,(R u121 Z1251 121),(R u70 Z1938 70),(R Z2747 u125 125)⟩,⟨⟨Z625,(R Z3994 u106 106),Z625,Z625⟩,Z1413,Z2201,(R u120 Z2899 120)⟩,⟨⟨Z863,Z4084,Z863,Z863⟩,Z1531,Z2388,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3446,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1089 70),(R u100 Z1773 100),Z2632⟩,⟨⟨Z478,Z3933,Z478,Z478⟩,Z1300,(R u7 Z1978 7),(R u120 Z2782 120)⟩,⟨⟨Z682,Z4012,Z682,Z682⟩,Z1457,Z2233,(R u57 Z2919 57)⟩,⟨⟨Z902,(R Z4114 u106 106),Z902,Z902⟩,(R u91 Z1567 91),Z2427,Z3199⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3644,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),(R u100 Z1833 100),Z2675⟩,⟨⟨Z532,Z3954,Z532,Z532⟩,(R u91 Z1356 91),(R u120 (R u100 Z2049 100) 120),Z2817⟩,⟨⟨(R u71 Z730 71),Z4031,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2309,(R u57 Z2948 57)⟩,⟨⟨Z967,(R Z4132 u112 112),Z967,Z967⟩,(R Z1608 u160 160),(R u57 Z2496 57),(R Z3237 u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3313 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,Z4156,Z1001,Z1001⟩,Z1640,(R Z2563 u178 178)⟩,⟨⟨(R u1 Z377 1),Z3898,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u120 Z1204 120),Z1892,Z2701⟩,⟨⟨Z579,Z3978,Z579,Z579⟩,(R Z1400 u27 27),(R Z2141 u170 170),Z2849⟩,⟨⟨(R u65 Z830 65),Z4056,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2345,(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3378,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1048,Z1710,Z2594⟩,⟨⟨Z437,Z3919,Z437,Z437⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1946 70),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3998,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,Z2214,(R u120 Z2903 120)⟩,⟨⟨Z878,Z4089,Z878,Z878⟩,Z1538,Z2393,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3546,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1097 70),(R u100 Z1778 100),(R Z2641 u123 123)⟩,⟨⟨(R u91 Z503 91),Z3937,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1309,(R u71 Z1994 71),Z2786⟩,⟨⟨(R u7 Z695 7),Z4016,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1465,Z2242,(R u57 Z2923 57)⟩,⟨⟨Z928,(R Z4118 u106 106),Z928,Z928⟩,(R u91 Z1572 91),(R Z2432 u112 112),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3689,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),(R u100 Z1839 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R Z550 u140 140),Z3960,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2072 57),Z2823⟩,⟨⟨Z746,(R Z4037 u106 106),Z746,Z746⟩,Z1491,Z2317,(R u57 Z2952 57)⟩,⟨⟨(R Z976 u148 148),Z4137,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1613 u64 64) u160 160),(R u57 Z2505 57),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3320,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1019,Z4161,Z1019,Z1019⟩,(R u65 Z1670 65),Z2571⟩,⟨⟨(R u65 Z402 65),Z3903,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1223 57),Z1905,(R Z2726 u181 181)⟩,⟨⟨Z609,Z3982,Z609,Z609⟩,(R u91 Z1405 91),Z2181,(R u120 Z2887 120)⟩,⟨⟨(R u65 Z837 65),Z4061,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1520,Z2365,Z3098⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3385,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1055 u69 69),Z1725,(R Z2615 u179 179)⟩,⟨⟨Z448,(R Z3923 u112 112),Z448,Z448⟩,Z1272,(R u70 Z1951 70),Z2760⟩,⟨⟨(R u70 Z667 70),Z4002,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R Z2221 u123 123),(R u120 Z2909 120)⟩,⟨⟨Z886,(R Z4094 u112 112),Z886,Z886⟩,Z1550,Z2399,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3610,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),Z1786,(R Z2646 u123 123)⟩,⟨⟨(R u91 Z510 91),Z3944,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1319 u122 122),(R u71 Z2002 71),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z714 71),Z4022,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),(R u100 Z2269 100),(R u57 Z2927 57)⟩,⟨⟨(R u91 Z935 91),Z4123,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1578 91),(R (R Z2456 u64 64) u176 176),Z3211⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3773,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1153 71),(R u100 Z1849 100),(R u100 Z2683 100)⟩,⟨⟨Z554,(R Z3964 u112 112),Z554,Z554⟩,(R (R u91 Z1374 91) u123 123),(R u121 Z2102 121),(R u120 Z2835 120)⟩,⟨⟨Z758,Z4041,Z758,Z758⟩,Z1496,(R Z2326 u125 125),(R u57 Z2956 57)⟩,⟨⟨Z980,(R Z4141 u112 112),Z980,Z980⟩,Z1618,(R u121 Z2522 121),(R Z3262 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
