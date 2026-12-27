import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2466140 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3391763) (lf 286727) (lf 286727)) (node (lf 128105521160357) (lf 12885426200) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728417) (lf 122610245099727)) (node (node (lf 1695903) (lf 3473729) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 138550948364346) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 136905372803241)) (node (node (lf 32437673631771) (lf 3252619) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 17047617648) (lf 1515577) (lf 1515577)) (lf 123709085573321) (lf 140203907735727)) (node (node (lf 1008894837821505680) (lf 12482723847) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 106115557187741) (lf 51133398278219) (lf 17249050861))) (node (node (node (lf 172037) (lf 3440927) (lf 172037) (lf 172037)) (node (lf 129204227498147) (lf 109962437656616) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 123710025113761)) (node (node (lf 3422740499) (lf 3490125) (lf 3422740499) (lf 3422740499)) (node (lf 132504104607919) (lf 123158724870216) (lf 132504104607919) (lf 132504104607919)) (lf 120410416455883) (lf 1941613)) (node (node (lf 4093878293) (lf 3383707) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 5839151123) (lf 132507192107241)) (node (node (lf 55528088969251) (lf 15704342535) (lf 55528088969251) (lf 55528088969251)) (lf 9298010295745849426076) (lf 53332555817045) (lf 141304358969585))) (node (node (node (lf 1122313) (lf 3195179) (lf 1122313) (lf 1122313)) (node (lf 7315365933) (lf 117659824472116) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 811043)) (node (node (lf 29139004497941) (lf 3473761) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840803) (lf 119861129461846) (lf 3959840803) (lf 3959840803)) (lf 13758980293) (lf 68726792429613)) (node (node (lf 2214846487) (lf 12885991488) (lf 2214846487) (lf 2214846487)) (lf 1116998273120780456) (lf 120960574849172) (lf 9445818463007429755056)) (node (node (lf 125906229469349) (lf 12214255633) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372719) (lf 123709890977949) (lf 9482770506747171700960))) (node (node (node (lf 1679517) (lf 3424567) (lf 1679517) (lf 1679517)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (lf 5839118407) (lf 127558718357668)) (node (node (lf 47832446984211) (lf 3441003) (lf 47832446984211) (lf 47832446984211)) (node (lf 101167217803412) (lf 128657893703776) (lf 101167217803412) (lf 101167217803412)) (lf 16040730831) (lf 9298240007368016167116)) (node (node (lf 14966579351) (lf 16107217008) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 6510272537) (lf 2072795)) (node (node (lf 100617059377319) (lf 15301640209) (lf 100617059377319) (lf 100617059377319)) (lf 11806208975238779568160) (lf 9298167940976408625308) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 14630469656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595545776) (lf 140202699579551)) (node (node (lf 270353) (lf 3178821) (lf 270353) (lf 270353)) (node (lf 62125695688745) (lf 117660629778496) (lf 62125695688745) (lf 62125695688745)) (lf 1044949476249747652) (lf 1117024664621449384)) (node (node (lf 50031738707987) (lf 3449251) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136309) (lf 132506252353741) (lf 1144046262788374702)) (node (node (lf 3422855203) (lf 13422362631) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 50033349713947) (lf 141304224653533))) (node (node (node (lf 1220741) (lf 3359011) (lf 1220741) (lf 1220741)) (node (lf 1053937981860438178) (lf 123156577386536) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505150531) (lf 1153045214564942032)) (node (node (lf 82814444134824463330082835) (lf 3342673) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132504104607913) (lf 136352864600136) (lf 132504104607913) (lf 132504104607913)) (lf 1053962173263995074) (lf 62129722712109)) (node (node (lf 10805813403) (lf 1187973) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 5704933445) (lf 132507192074449)) (node (node (lf 55528894308389) (lf 16643981319) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244511) (lf 68725718605909) (lf 141304358904001))) (node (node (node (lf 900799099506311300) (lf 3178801) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12684992683) (lf 128654940913716) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 59930162520101)) (node (node (lf 117108525670547) (lf 3391845) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538661834789) (lf 131955757547606) (lf 33538661834789) (lf 33538661834789)) (lf 14832738501) (lf 132507057873101)) (node (node (lf 4228112411) (lf 14228168788) (lf 4228112411) (lf 4228112411)) (lf 33539064487979) (lf 12617996332616565440534) (lf 203416228479026)) (node (node (lf 8412526037914533249156) (lf 12885426193) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117023) (lf 139103053766861) (lf 3162371))) (node (node (node (lf 385041) (lf 3391803) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 138550679928886) (lf 4228243495) (lf 4228243495)) (lf 118211393167559) (lf 196819964149830)) (node (node (lf 100615985488019) (lf 3375473) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437260579666835947558) (lf 17047486560) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 35736342749213) (lf 16912523388) (lf 35736342749213) (lf 35736342749213)) (lf 68723570860061) (lf 6510256201) (lf 2089147)) (node (node (lf 819750800968704134) (lf 16107044881) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115691421881) (lf 53332690034719) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 16107044888) (lf 58827831877675) (lf 58827831877675)) (lf 9445602263833815416992) (lf 1843297)) (node (node (lf 1319057) (lf 3342661) (lf 1319057) (lf 1319057)) (node (lf 62126769446957) (lf 128655746220096) (lf 62126769446957) (lf 62126769446957)) (lf 1044949476249747592) (lf 1925227)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (lf 31339772715033) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 87650737709102135901454371) (lf 14362001415) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472877) (lf 12765561280206010400794) (lf 17249067199))) (node (node (node (lf 73735) (lf 3309861) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (lf 55531042086981) (lf 1153045214564843680)) (node (node (lf 84672462880915) (lf 3490133) (lf 84672462880915) (lf 84672462880915)) (node (lf 8855301943827497287824) (lf 119860995244116) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7315497035) (lf 68726792478797)) (node (node (lf 10805813397) (lf 11275378728) (lf 10805813397) (lf 10805813397)) (lf 106115288719529) (lf 6241820693) (lf 141303419347153)) (node (node (lf 88255274414891845003001860) (lf 2080775) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 34638576148511) (lf 68725987057741) (lf 141304224751809))) (node (node (node (lf 9887797121271134814212) (lf 3375413) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906250925) (lf 17047126068) (lf 15906250925) (lf 15906250925)) (lf 8412670172895966150788) (lf 13134568224772871192612)) (node (node (lf 954848892909928580) (lf 3539301) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363464596172608782356) (lf 123159932829786) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465223) (lf 130307900350637)) (node (node (lf 10805829787) (lf 14630821978) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051482) (lf 122060220711062) (lf 17181909224)) (node (node (lf 2751782947) (lf 14227767313) (lf 2751782947) (lf 2751782947)) (lf 140200551833759) (lf 123709890928797) (lf 3227907))) (node (node (node (lf 9961593105864873607174) (lf 3211583) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702695) (lf 116560715481146) (lf 11879702695) (lf 11879702695)) (lf 963883583311200390) (lf 1612349146315407398)) (node (node (lf 963857191810515078) (lf 3482023) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015777091735) (lf 138553766936676) (lf 105015777091735) (lf 105015777091735)) (lf 1712209) (lf 7584211023)) (node (node (lf 35736342732825) (lf 196615) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311917) (lf 5704851481) (lf 1144052859522465978)) (node (node (lf 26940786647049) (lf 16912449553) (lf 26940786647049) (lf 26940786647049)) (lf 106115691389089) (lf 123710025195727) (lf 3293453)))) (node (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (node (lf 10994736874783114616866) (lf 98967321215016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570617411) (lf 12986944728738600452128)) (node (node (lf 1812111379) (lf 3342663) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491191824) (lf 17047224384) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 58829979607107) (lf 13355938164705535475786)) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 5704933443) (lf 13577312605488510795824)) (node (node (lf 93469629776035) (lf 15033171975) (lf 93469629776035) (lf 93469629776035)) (lf 7084401006900703232156) (lf 14967070923) (lf 1153061708313116862))) (node (node (node (lf 1122439) (lf 3424553) (lf 1122439) (lf 1122439)) (node (lf 3288703013) (lf 102266661453876) (lf 3288703013) (lf 3288703013)) (lf 117111478853827) (lf 6778806339)) (node (node (lf 46730922074131) (lf 3440987) (lf 46730922074131) (lf 46730922074131)) (node (lf 3557187603) (lf 131955623329876) (lf 3557187603) (lf 3557187603)) (lf 7315497029) (lf 62129722662957)) (node (node (lf 14832345237) (lf 12214902838) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 14765695172) (lf 9445818464107210014928)) (node (node (lf 125905692565667) (lf 11274616849) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405495) (lf 105180088500219139439820828) (lf 141303956250849))) (node (node (node (lf 1286277) (lf 3506485) (lf 1286277) (lf 1286277)) (node (lf 8707709976289488486564) (lf 116560447045686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5302198343) (lf 128108474179749)) (node (node (lf 47830433718291) (lf 3457383) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447573) (lf 136354072559706) (lf 103916265447573) (lf 103916265447573)) (lf 7449862223) (lf 139104396091597)) (node (node (lf 10671579287) (lf 15301910628) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 8120885333) (lf 140754200363192)) (node (node (lf 3691372583) (lf 14630469649) (lf 3691372583) (lf 3691372583)) (lf 9371810785588751483038) (lf 139103053717661) (lf 3350935))) (node (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 40136939708425) (lf 136904835899593)) (node (node (lf 3825410069) (lf 3424627) (lf 3825410069) (lf 3825410069)) (node (lf 104465954168982) (lf 138554169589866) (lf 104465954168982) (lf 104465954168982)) (lf 62128917192781) (lf 140203907735787)) (node (node (lf 123705863954589) (lf 12080021511) (lf 123705863954589) (lf 123705863954589)) (lf 95507501207548606221221916) (lf 8120967193) (lf 208915598639164)) (node (node (lf 10920724719606218129416) (lf 11274616856) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115557171377) (lf 140202833862871) (lf 3244303))))) (node (node (node (node (node (lf 286739) (lf 3490067) (lf 286739) (lf 286739)) (node (lf 6789194545579406164104) (lf 13422362648) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115288670369) (lf 140202699612375)) (node (node (lf 1695919) (lf 3506497) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 17047175226) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 110514274869385) (lf 132506789159081)) (node (node (lf 50029859676187) (lf 3375481) (lf 50029859676187) (lf 50029859676187)) (node (lf 35737953558581) (lf 138555109113976) (lf 35737953558581) (lf 35737953558581)) (lf 132506252353743) (lf 140203773485263)) (node (node (lf 1335331) (lf 12483354682) (lf 1335331) (lf 1335331)) (lf 139101174472891) (lf 51133398278171) (lf 17249050845))) (node (node (node (lf 303109) (lf 3490079) (lf 303109) (lf 303109)) (node (lf 102816082649251) (lf 116559507521576) (lf 102816082649251) (lf 102816082649251)) (lf 111063963566275) (lf 141302345490593)) (node (node (lf 5570224147) (lf 3178833) (lf 5570224147) (lf 5570224147)) (node (lf 106114751766697) (lf 125357748158536) (lf 106114751766697) (lf 106114751766697)) (lf 129206509461699) (lf 62129722712165)) (node (node (lf 6241361941) (lf 1089543) (lf 6241361941) (lf 6241361941)) (lf 35737953443865) (lf 6107586627) (lf 132507192107217)) (node (node (lf 55528894275619) (lf 15704580202) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 53332555817037) (lf 141304358969569))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 40134926082057) (lf 40134926082057)) (node (lf 90673421238059478307651620) (lf 119858847760436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 117111747322053) (lf 7181459523)) (node (node (lf 46732801155093) (lf 3490145) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959840787) (lf 123159664394326) (lf 3959840787) (lf 3959840787)) (lf 14027432133) (lf 110016382146554406048989228)) (node (node (lf 4228128799) (lf 13422362629) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 1761367) (lf 811091)) (node (node (lf 125906229502117) (lf 12215001142) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372703) (lf 121510733455565) (lf 9482770506747171700928))) (node (node (node (lf 1679533) (lf 3473719) (lf 1679533) (lf 1679533)) (node (lf 7449485359) (lf 128655075131446) (lf 7449485359) (lf 7449485359)) (lf 98530627489893313900199942) (lf 129757741613220)) (node (node (lf 47832447049751) (lf 3457387) (lf 47832447049751) (lf 47832447049751)) (node (lf 103366241058964) (lf 131956428636256) (lf 103366241058964) (lf 103366241058964)) (lf 13893198023) (lf 9298240007368016167084)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 8120885321) (lf 2072763)) (node (node (lf 100617059360931) (lf 15302008932) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238779502624) (lf 1826911) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123400) (lf 15033171992) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545760) (lf 8265145767599913156766)) (node (node (lf 401425) (lf 3195205) (lf 401425) (lf 401425)) (node (lf 62126769446959) (lf 119859653066816) (lf 62126769446959) (lf 62126769446959)) (lf 936859236700815496) (lf 1080992018976014504)) (node (node (lf 10404368998033204142098) (lf 3473785) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558569) (lf 132506252353737) (lf 1080995317913600174)) (node (node (lf 6644080675) (lf 13422878792) (lf 6644080675) (lf 6644080675)) (lf 106115557138605) (lf 12765570287955625001034) (lf 1153060608667254972))) (node (node (node (lf 1351813) (lf 3522851) (lf 1351813) (lf 1351813)) (node (lf 1053944579064430763) (lf 125355600674856) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042021443) (lf 1013431976714698912)) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 7084346957107568115856) (lf 138551887888456) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1679437) (lf 68726792478821)) (node (node (lf 10537361557) (lf 196613) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 51132995625029) (lf 132507192074417)) (node (node (lf 55528894341157) (lf 16644104312) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211759) (lf 68725718605901) (lf 141304358772929))) (node (node (node (lf 237585) (lf 3211569) (lf 237585) (lf 237585)) (node (lf 15906218155) (lf 131953475846196) (lf 15906218155) (lf 15906218155)) (lf 7822338331541218279556) (lf 1603340847750594628)) (node (node (lf 117110136283283) (lf 3424613) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661834773) (lf 136353804124246) (lf 33538661834773) (lf 33538661834773)) (lf 15906480325) (lf 132507057873069)) (node (node (lf 4228112407) (lf 14362001413) (lf 4228112407) (lf 4228112407)) (lf 34638576115739) (lf 14899929286) (lf 2039929)) (node (node (lf 8412526040113556504708) (lf 12886089792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309487) (lf 139103053766813) (lf 3187075))) (node (node (node (lf 647185) (lf 3440955) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 17047142454) (lf 7449468967) (lf 7449468967)) (lf 118211393151171) (lf 196819964149798)) (node (node (lf 118209782145171) (lf 3408241) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579666835947542) (lf 128658162139236) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040714439) (lf 9298240007367613317292)) (node (node (lf 35736342749209) (lf 2080773) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 8120967253) (lf 1925339)) (node (node (lf 819750800901554310) (lf 16107315312) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691421857) (lf 52232909938767) (lf 3195149)))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 16643981336) (lf 58827831894059) (lf 58827831894059)) (lf 1597507) (lf 53332690051153)) (node (node (lf 1450129) (lf 3162439) (lf 1450129) (lf 1450129)) (node (lf 62126769446953) (lf 131954281152576) (lf 62126769446953) (lf 62126769446953)) (lf 1044949476249731208) (lf 61030211084363)) (node (node (lf 837756402579759250) (lf 3375485) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136297) (lf 8855446076609772716176) (lf 62129856946225)) (node (node (lf 11208532131) (lf 14362402902) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 12765570287405265141786) (lf 141304358756543))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (node (lf 3288703019) (lf 138549740404776) (lf 3288703019) (lf 3288703019)) (lf 97926090784102505085681668) (lf 1153045214430625952)) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 123159530176596) (lf 3691421747) (lf 3691421747)) (lf 5436448837) (lf 68726792478765)) (node (node (lf 12684894365) (lf 12080021509) (lf 12684894365) (lf 12684894365)) (lf 136902151184567) (lf 5704818709) (lf 132507057660081)) (node (node (lf 99517145063587) (lf 2080903) (lf 99517145063587) (lf 99517145063587)) (lf 11732417495893935570990) (lf 68725987057693) (lf 141304224686305))) (node (node (node (lf 1286289) (lf 3391797) (lf 1286289) (lf 1286289)) (node (lf 12684992677) (lf 102266795671606) (lf 12684992677) (lf 12684992677)) (lf 8412670172896167501956) (lf 1603340847750348836)) (node (node (lf 954862087049461892) (lf 3359079) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11363446580124630417428) (lf 125358956118106) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6376005711) (lf 139104396091621)) (node (node (lf 10805829783) (lf 15033171973) (lf 10805829783) (lf 10805829783)) (lf 11584834534455803985946) (lf 122060220711062) (lf 140754200363192)) (node (node (lf 3154452519) (lf 14228267092) (lf 3154452519) (lf 3154452519)) (lf 7084410014100092207262) (lf 139103322218701) (lf 3260675))) (node (node (node (lf 1302673) (lf 3277119) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 117660227125306) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 136905372803301)) (node (node (lf 18143619768341) (lf 3539313) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 17047519332) (lf 101717107859607) (lf 101717107859607)) (lf 53331750412365) (lf 7584210991)) (node (node (lf 53330676293661) (lf 1105944) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311901) (lf 8120868889) (lf 2072701)) (node (node (lf 10920724719606218145828) (lf 16912621692) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197744825) (lf 140202833862875) (lf 3326221)))) (node (node (node (node (lf 873787397950718084) (lf 3440925) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218878664867) (lf 100066832859176) (lf 96218878664867) (lf 96218878664867)) (lf 6644392003) (lf 123710025212113)) (node (node (lf 3422724115) (lf 3162443) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783085) (lf 116561655005256) (lf 106114751783085) (lf 106114751783085)) (lf 12175256455500821782594) (lf 13355938164705535475754)) (node (node (lf 6241361947) (lf 3473789) (lf 6241361947) (lf 6241361947)) (lf 66524816023605) (lf 5704933395) (lf 13577312605488510795824)) (node (node (lf 1351717) (lf 15033491552) (lf 1351717) (lf 1351717)) (lf 9298023808194401697964) (lf 14967070875) (lf 141304359002361))) (node (node (node (lf 1237127) (lf 3457321) (lf 1237127) (lf 1237127)) (node (lf 4094042157) (lf 105565196386356) (lf 4094042157) (lf 4094042157)) (lf 125907571876035) (lf 6778806307)) (node (node (lf 29139004465171) (lf 3490139) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 136353669906516) (lf 3959873587) (lf 3959873587)) (lf 7315628109) (lf 68727060930637)) (node (node (lf 14832607389) (lf 12482723845) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 14765695124) (lf 9445818464107210014896)) (node (node (lf 125906229436579) (lf 11275477032) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405487) (lf 123709890978005) (lf 141303956250817))) (node (node (node (lf 1417349) (lf 3522869) (lf 1417349) (lf 1417349)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (lf 5839069255) (lf 130307497435301)) (node (node (lf 30238650343447) (lf 3539303) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 138553095848026) (lf 103915996881045) (lf 103915996881045)) (lf 14027448523) (lf 139104396091565)) (node (node (lf 12819095707) (lf 15704342533) (lf 12819095707) (lf 12819095707)) (lf 35738222026805) (lf 5839167513) (lf 140754200363192)) (node (node (lf 88858040197222780681601030) (lf 14630920282) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371806279240076607646) (lf 8265136760400524181660) (lf 3416479))) (node (node (node (lf 1433735) (lf 3375425) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 128655343566906) (lf 16040452267) (lf 16040452267)) (lf 5436416071) (lf 136904835899561)) (node (node (lf 2214797321) (lf 3473779) (lf 2214797321) (lf 2214797321)) (node (lf 101167352037526) (lf 17047568490) (lf 101167352037526) (lf 101167352037526)) (lf 62128917192777) (lf 132507192090831)) (node (node (lf 123708011454623) (lf 12080701492) (lf 123708011454623) (lf 123708011454623)) (lf 95509714830349899919622172) (lf 8120770585) (lf 1711436585126035516)) (node (node (lf 97318121824421) (lf 12080021528) (lf 97318121824421) (lf 97318121824421)) (lf 106115557171361) (lf 123710025162911) (lf 3260687))))) (node (node (node (node (node (lf 548899) (lf 3178773) (lf 548899) (lf 548899)) (node (lf 8560118009301034123428) (lf 14227767320) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197695649) (lf 122610245099679)) (node (node (lf 927837191354318982) (lf 3522881) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1450033) (lf 109964048269376) (lf 1450033) (lf 1450033)) (lf 128107132035271) (lf 136904835670185)) (node (node (lf 50031738724379) (lf 3408249) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813353) (lf 17047683192) (lf 31339772813353) (lf 31339772813353)) (lf 123709085556937) (lf 140203773485231)) (node (node (lf 2617548835) (lf 12885426183) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 52232909905995) (lf 16980484285))) (node (node (node (lf 565253) (lf 3522847) (lf 565253) (lf 565253)) (node (lf 129204361715875) (lf 117659019165736) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 141302345474257)) (node (node (lf 3422773267) (lf 3211601) (lf 3422773267) (lf 3422773267)) (node (lf 132503030833321) (lf 128656283091016) (lf 132503030833321) (lf 132503030833321)) (lf 981897982156300482) (lf 68727060930667)) (node (node (lf 6241624093) (lf 1106053) (lf 6241624093) (lf 6241624093)) (lf 66524816023593) (lf 6107586579) (lf 132507192107185)) (node (node (lf 29140078370853) (lf 16107044871) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244535) (lf 68725987057755) (lf 141304358969537))) (node (node (node (lf 79791760533807327459983364) (lf 3309867) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879686315) (lf 123157382692916) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 7181459491)) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 125358687682646) (lf 1482805) (lf 1482805)) (lf 14832771277) (lf 132507057873125)) (node (node (lf 6375612447) (lf 13422862408) (lf 6375612447) (lf 6375612447)) (lf 34638710399027) (lf 5839151175) (lf 811059)) (node (node (lf 6641602578041397330052) (lf 12482723857) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117047) (lf 139103053766869) (lf 9482770506747171569856))) (node (node (node (lf 918828892453732484) (lf 3522871) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3154468903) (lf 131953610063926) (lf 3154468903) (lf 3154468903)) (lf 113812943986883) (lf 1062977070777794724)) (node (node (lf 84023517438318590189256710) (lf 3342701) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846777897163456660) (lf 136354475212896) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972619) (lf 8855504637150434525356)) (node (node (lf 8191210140627843104918) (lf 16644087928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 5839069209) (lf 2089195)) (node (node (lf 783718705347707014) (lf 15704342545) (lf 783718705347707014) (lf 783718705347707014)) (lf 11806208975238511067168) (lf 53332690034775) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034107016) (lf 15301640216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595480224) (lf 9371954918370892693662)) (node (node (lf 663569) (lf 3227973) (lf 663569) (lf 663569)) (node (lf 35737416605737) (lf 123158187999296) (lf 35737416605737) (lf 35737416605737)) (lf 8560226109437932765320) (lf 1117020815994978472)) (node (node (lf 102815008792731) (lf 3539321) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 8265082710607389065360) (lf 1144046262788145326)) (node (node (lf 2886000675) (lf 14227767303) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 12765570287955625000986) (lf 17249067247))) (node (node (node (lf 1613957) (lf 3178789) (lf 1613957) (lf 1613957)) (node (lf 1053944578930204834) (lf 128654135607336) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530505183301) (lf 1153045214564941984)) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 17047289928) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5167996997) (lf 59930565189709)) (node (node (lf 12684861595) (lf 1089560) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 51132995624981) (lf 132507191877809)) (node (node (lf 88253503491431971867082756) (lf 16912449543) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356211743) (lf 68725718605853) (lf 141304224751857))) (node (node (node (lf 368657) (lf 3244337) (lf 368657) (lf 368657)) (node (lf 11879686309) (lf 136351522422836) (lf 11879686309) (lf 11879686309)) (lf 8412634141899923931268) (lf 1603340847750594596)) (node (node (lf 117110136348821) (lf 3457381) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140480991253) (lf 138552827412566) (lf 29140480991253) (lf 29140480991253)) (lf 15906611405) (lf 139104127639781)) (node (node (lf 6375858207) (lf 14362386518) (lf 6375858207) (lf 6375858207)) (lf 34638576050203) (lf 14899929238) (lf 25233924152)) (node (node (lf 8412526040113757855876) (lf 13422362641) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866551) (lf 123709890928845) (lf 3195139))) (node (node (node (lf 385055) (lf 3522875) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 105565599039546) (lf 7449600047) (lf 7449600047)) (lf 927851487757353094) (lf 196819158614054)) (node (node (lf 118209782210711) (lf 3441009) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437233557518980268054) (lf 131956697071716) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040845519) (lf 1957999)) (node (node (lf 53328528793625) (lf 2080901) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977629) (lf 6510256153) (lf 1925307)) (node (node (lf 1384489) (lf 16643981329) (lf 1384489) (lf 1384489)) (lf 141300197744829) (lf 52232909938719) (lf 3244301)))) (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (node (lf 58827831861283) (lf 16912449560) (lf 58827831861283) (lf 58827831861283)) (lf 4765294659) (lf 6510338081)) (node (node (lf 1712273) (lf 3211591) (lf 1712273) (lf 1712273)) (node (lf 91880723694654925561987088) (lf 136352327729216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 58829979623499) (lf 61030211084331)) (node (node (lf 981871590655615122) (lf 3391869) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 5839167571) (lf 1657386792662171728)) (node (node (lf 11476967587) (lf 14630469639) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 14967087323) (lf 17114718431))) (node (node (node (lf 319495) (lf 3375401) (lf 319495) (lf 319495)) (node (lf 3020251173) (lf 17047027752) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 827491)) (node (node (lf 15944596496403) (lf 3359067) (lf 15944596496403) (lf 15944596496403)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (lf 6241787981) (lf 68727060930661)) (node (node (lf 14832378013) (lf 12080685108) (lf 14832378013) (lf 14832378013)) (lf 136901614297257) (lf 12544200348022960848916) (lf 141303419314385)) (node (node (lf 125905424130211) (lf 196625) (lf 125905424130211) (lf 125905424130211)) (lf 11732417495893935505438) (lf 68725718556749) (lf 141304224686273))) (node (node (node (lf 1417361) (lf 3424565) (lf 1417361) (lf 1417361)) (node (lf 15906218149) (lf 105565330604086) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 130307766132933)) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (node (lf 11363464594523139899412) (lf 128657491050586) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449747535) (lf 132507057823949)) (node (node (lf 12819112095) (lf 15033475168) (lf 12819112095) (lf 12819112095)) (lf 11584825526706189451290) (lf 6510272597) (lf 17181909176)) (node (node (lf 3691323431) (lf 14362001425) (lf 3691323431) (lf 3691323431)) (lf 9371810785588751548590) (lf 139103322218653) (lf 3293443))) (node (node (node (lf 1433745) (lf 3309887) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 119859250413626) (lf 16040468655) (lf 16040468655)) (lf 44535120453701) (lf 132506789388489)) (node (node (lf 13745439023113) (lf 3359091) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 131957099724906) (lf 105015642742935) (lf 105015642742935)) (lf 62128917192783) (lf 7449960527)) (node (node (lf 53330676293657) (lf 11274616839) (lf 53330676293657) (lf 53330676293657)) (lf 68723570810925) (lf 8120967241) (lf 208915598770268)) (node (node (lf 10920724715757726105608) (lf 2080785) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691323553) (lf 123710025195679) (lf 3162383)))) (node (node (node (node (lf 1089541) (lf 3490077) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 102265856147496) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 141302345490653)) (node (node (lf 5570207763) (lf 3195211) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849709) (lf 117661166649416) (lf 132503030849709) (lf 132503030849709)) (lf 12175328513094859710530) (lf 13355929156955920744490)) (node (node (lf 2214830101) (lf 3506557) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 6107619411) (lf 1657386792661942320)) (node (node (lf 24741763391523) (lf 15301640199) (lf 24741763391523) (lf 24741763391523)) (lf 9298023808194401697948) (lf 999920078253801626) (lf 141304359002337))) (node (node (node (lf 1368199) (lf 3522857) (lf 1368199) (lf 1368199)) (node (lf 4094009381) (lf 109963242962996) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 876643)) (node (node (lf 46731190509587) (lf 3277149) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691405347) (lf 138552693194836) (lf 3691405347) (lf 3691405347)) (lf 100344827939109294114947140) (lf 68727060930605)) (node (node (lf 8117414157133615939732) (lf 12483338298) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 14295793812) (lf 9445818464107209818288)) (node (node (lf 99517413531813) (lf 12080021521) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 123709890977997) (lf 141303956119745))) (node (node (node (lf 1679493) (lf 3359031) (lf 1679493) (lf 1679493)) (node (lf 3288719403) (lf 119858981978166) (lf 3288719403) (lf 3288719403)) (lf 5302181955) (lf 129757943210180)) (node (node (lf 47830836387863) (lf 3359083) (lf 47830836387863) (lf 47830836387863)) (node (lf 103366442524836) (lf 17047437402) (lf 103366442524836) (lf 103366442524836)) (lf 14027448519) (lf 139104127590605)) (node (node (lf 14966579355) (lf 15704563818) (lf 14966579355) (lf 14966579355)) (lf 35738222026797) (lf 6510272585) (lf 2089213)) (node (node (lf 96218610196643) (lf 15033171985) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 9298167940976811278492) (lf 3449251))) (node (node (node (lf 1695879) (lf 3408193) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 131953878499386) (lf 12819226791) (lf 12819226791)) (lf 44535120453641) (lf 128108474212521)) (node (node (lf 84626873552489231146975240) (lf 3506547) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 855785096552431766) (lf 136355548954736) (lf 855785096552431766) (lf 855785096552431766)) (lf 101553310987325458780586000) (lf 132507192090799)) (node (node (lf 123708011454621) (lf 12214255623) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187765) (lf 1794139) (lf 1711436585126035516)) (node (node (lf 128105521160359) (lf 12214255640) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728441) (lf 140202833862863) (lf 3293455))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195157) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560081976655523119240) (lf 14362001432) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7121298999747529801888) (lf 140202699579599)) (node (node (lf 139273) (lf 3547567) (lf 139273) (lf 139273)) (node (lf 35737416622121) (lf 116561118134336) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035269) (lf 1117024664621449416)) (node (node (lf 50031738740763) (lf 3424633) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813337) (lf 17047715964) (lf 31339772813337) (lf 31339772813337)) (lf 132505178579145) (lf 1144046262788374734)) (node (node (lf 2885984291) (lf 12886007872) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 52232909840411) (lf 16980353213))) (node (node (node (lf 1122437) (lf 3277089) (lf 1122437) (lf 1122437)) (node (lf 837765199746654370) (lf 119858042454056) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 123709890896033)) (node (node (lf 5570256915) (lf 3244369) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607917) (lf 131954818023496) (lf 132504104607917) (lf 132504104607917)) (lf 1053955576194228418) (lf 62129722712141)) (node (node (lf 85837127663781805736280084) (lf 1089553) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023577) (lf 1744981) (lf 141303419363561)) (node (node (lf 55528357437477) (lf 16107233392) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244527) (lf 53332555816989) (lf 141304358904033))) (node (node (node (lf 756683911430455428) (lf 3457325) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611234469) (lf 125356405981236) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 1876069)) (node (node (lf 83418980732527781374738436) (lf 3375461) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638579237) (lf 128657222615126) (lf 31339638579237) (lf 31339638579237)) (lf 15906513101) (lf 139104396091627)) (node (node (lf 2080595991) (lf 14227767301) (lf 2080595991) (lf 2080595991)) (lf 34638710399019) (lf 47834326425623) (lf 679987)) (node (node (lf 8412490009117514285188) (lf 12483436602) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117039) (lf 121510733455517) (lf 9482770506746634698944))) (node (node (node (lf 253969) (lf 3359035) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 6644359207)) (node (node (lf 84023517546408279781031942) (lf 3285391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (lf 16040714443) (lf 9298240007368015970476)) (node (node (lf 1318945) (lf 16912449541) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 8120885273) (lf 2089179)) (node (node (lf 819747502366670982) (lf 15704662122) (lf 819747502366670982) (lf 819747502366670982)) (lf 11806208974138999439392) (lf 53332690034767) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3227927) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 15704342552) (lf 1400875) (lf 1400875)) (lf 9445602264933327044768) (lf 9371950412022486253726)) (node (node (lf 1187977) (lf 3293509) (lf 1187977) (lf 1187977)) (node (lf 62125695672361) (lf 125357211287616) (lf 62125695672361) (lf 62125695672361)) (lf 1044945627757707400) (lf 1117024664621220008)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023607) (lf 8855378520966094717072) (lf 1144045712696787118)) (node (node (lf 6644129827) (lf 14228185172) (lf 6644129827) (lf 6644129827)) (lf 139101174472885) (lf 12765570287955624935450) (lf 17249067231))) (node (node (node (lf 1105927) (lf 3227941) (lf 1105927) (lf 1105927)) (node (lf 1053944579064422562) (lf 131952670539816) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042054213) (lf 9445746397716005126304)) (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 117661971955796) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6241755211) (lf 59930565189677)) (node (node (lf 14832345243) (lf 11274616837) (lf 14832345243) (lf 14832345243)) (lf 136901614297269) (lf 6241820741) (lf 132507057856721)) (node (node (lf 88255274378863047984037892) (lf 16912539772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148527) (lf 68725987057749) (lf 141304224751841))) (node (node (node (lf 630801) (lf 3309873) (lf 630801) (lf 630801)) (node (lf 12685025453) (lf 138550545711156) (lf 12685025453) (lf 12685025453)) (lf 8412670170696942895236) (lf 1603336999258325028)) (node (node (lf 810733704834072708) (lf 3506533) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11363464596172608782372) (lf 17047404630) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8707854109071898132676) (lf 130307900350669)) (node (node (lf 86441664369572614550798358) (lf 14630469637) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455804051498) (lf 14430027926) (lf 141303956185273)) (node (node (lf 1368103) (lf 13422960712) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 139103322218709) (lf 3219847))) (node (node (node (lf 647215) (lf 3277117) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 109963645616186) (lf 11879702699) (lf 11879702699)) (lf 963880284776317062) (lf 196819963920422)) (node (node (lf 819742003734659206) (lf 3457393) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437260579666835849238) (lf 136354743648356) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8781650092566125297862) (lf 7584211051)) (node (node (lf 53330676293663) (lf 1105937) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311925) (lf 8120868937) (lf 1794235)) (node (node (lf 31339370061863) (lf 16644186232) (lf 31339370061863) (lf 31339370061863)) (lf 106115691389105) (lf 123710025195735) (lf 3260685)))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (node (lf 10994520702001000833058) (lf 2080792) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033730115) (lf 53332689952801)) (node (node (lf 1543675923) (lf 3227975) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 138551351017536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 58829979639883) (lf 59930565173291)) (node (node (lf 981886983952629915) (lf 3416479) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953542185) (lf 6107603027) (lf 1657386792662171696)) (node (node (lf 11476983971) (lf 14630838362) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 14832853195) (lf 140203773386943))) (node (node (node (lf 581639) (lf 3408169) (lf 581639) (lf 581639)) (node (lf 7315234859) (lf 100067638165556) (lf 7315234859) (lf 7315234859)) (lf 112713432342723) (lf 7181475939)) (node (node (lf 29138736029715) (lf 3391835) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187619) (lf 128657088397396) (lf 3557187619) (lf 3557187619)) (lf 6241755205) (lf 62129722662989)) (node (node (lf 12684861589) (lf 12214255621) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 121510330671253) (lf 132506789224625)) (node (node (lf 99517413499043) (lf 1187864) (lf 99517413499043) (lf 99517413499043)) (lf 11732417495893667069982) (lf 68725718556701) (lf 141304224555201))) (node (node (node (lf 1679505) (lf 3473717) (lf 1679505) (lf 1679505)) (node (lf 15906349229) (lf 109963377180726) (lf 15906349229) (lf 15906349229)) (lf 4899528771) (lf 130307766132901)) (node (node (lf 30238247673875) (lf 3424615) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363464596172608667668) (lf 131956025983066) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731143) (lf 132507057823917)) (node (node (lf 14966595743) (lf 15301640197) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 5839167561) (lf 16712007864)) (node (node (lf 3691307043) (lf 14362484822) (lf 3691307043) (lf 3691307043)) (lf 9371810785588751548574) (lf 139103053717709) (lf 3326211))) (node (node (node (lf 1695889) (lf 3326271) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 123157785346106) (lf 11745452199) (lf 11745452199)) (lf 4899528773) (lf 132506789388457)) (node (node (lf 2214797333) (lf 3391859) (lf 2214797333) (lf 2214797333)) (node (lf 104465954168998) (lf 136355146301546) (lf 104465954168998) (lf 104465954168998)) (lf 62127843418185) (lf 7449960495)) (node (node (lf 87046200935750735069642768) (lf 11275395112) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 6510157849) (lf 208915598770236)) (node (node (lf 10920724719606218145800) (lf 2080913) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744801) (lf 123710025162959) (lf 3211535)))) (node (node (node (node (lf 73733) (lf 3522845) (lf 73733) (lf 73733)) (node (lf 102815948431523) (lf 105564391079976) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 123710025212065)) (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 119860189937736) (lf 132503030849705) (lf 132503030849705)) (lf 113813212455107) (lf 1071986469458493610)) (node (node (lf 6241394717) (lf 3539325) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 5839151171) (lf 1657386792527724592)) (node (node (lf 29139809902627) (lf 15301927012) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401632412) (lf 1810525) (lf 141304359002305))) (node (node (node (lf 1630343) (lf 3162411) (lf 1630343) (lf 1630343)) (node (lf 7315234853) (lf 116560312827956) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 811075)) (node (node (lf 46732801122323) (lf 3318163) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405331) (lf 17047388244) (lf 3691405331) (lf 3691405331)) (lf 14027432139) (lf 68726792429645)) (node (node (lf 1302559) (lf 12885426181) (lf 1302559) (lf 1302559)) (lf 864792845495992488) (lf 120960574849172) (lf 9445818464106941382832)) (node (node (lf 125905692598437) (lf 12080783412) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117051) (lf 139103322218715) (lf 141303419248833))) (node (node (node (lf 1417373) (lf 3408183) (lf 1417373) (lf 1417373)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (lf 5839052867) (lf 129757943210148)) (node (node (lf 47832447000599) (lf 3391851) (lf 47832447000599) (lf 47832447000599)) (node (lf 103366442524820) (lf 125359358771296) (lf 103366442524820) (lf 103366442524820)) (lf 14966989007) (lf 139104127590573)) (node (node (lf 12819095703) (lf 16107044869) (lf 12819095703) (lf 12819095703)) (lf 68723839311931) (lf 8120967255) (lf 2072811)) (node (node (lf 100616656707747) (lf 15033573472) (lf 100616656707747) (lf 100616656707747)) (lf 11806208975238779568176) (lf 9298154428528259072156) (lf 3482023))) (node (node (node (lf 1433759) (lf 3440961) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 136905372803273)) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (node (lf 104465886920854) (lf 138554572243056) (lf 104465886920854) (lf 104465886920854)) (lf 123709085573325) (lf 140203907735759)) (node (node (lf 864779649745649808) (lf 12214919222) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557187757) (lf 52233044189259) (lf 1711436585126035516)) (node (node (lf 101716168319113) (lf 12482723864) (lf 101716168319113) (lf 101716168319113)) (lf 106115557105825) (lf 140202833862815) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2466140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x277a666c09301220f142078333199727bc660c567136d23d628e8cc111e9332635589cf0cea278a47ac8f50e920aec663c769138d33066608cc58df218f44f34cc1812a024c39f8cc11987158c4e74cc18cea18d44f1460b9942176c03b80730b8a173c3054cbf9942176c03b80730c1a16ec3074cbd8e9a1ad44834cbb97821de265ccb6f139d32de31a8c52996b2d744894cb3923e216c16748e9924223a2650cca113ed32c6483874c97832f0448c4cab93de32ac4ef4caf812a024c3a8873d0ce61a8464e89e2995b1bbc31e8668995715e44db4ca985660b3a653c45518f932960598c9e9947032c1714ca180a6015c2fc86030eba177264fc4250a7932760d48b58990315dc4db45db80ae014c64089f70bf2180c2ed4c9b8d42192a64cc56d136d325e06182d2992b07543354c9383aa1d243358b9b973623da430c90910c1324648488d696b706a41678b8516b5323e2b989b6991b0d6c1a84c4b98960ba447b891710bd322e3f288f50e91322619389b6990f06a45bd4c85852607da641c42508aa122a640c9d313ae156c4db4c7f85261c5a63cc67f18f2273a63ec6ed0cd131ee19d875298f3015c02a86470dd2279c31b809501261cf43768c0698ef2d0432648858c6e19323f1c7e3110931d6463864c98e724643ee88cb0c9931c65888c4e98df037c4db4c6d81be31ae15d82ea96232c444654c69865e0b72633c4fb0e29319627d871e98c7116c3364c618dda19aa62fc59f0a7d3176216864a98b7037c62cc3a505d5315e3d9878a98ab109429f4c5383aa19b2628c6370d5a10c43254c4f8d561dda626c1d505d9312e15d874898930d6416e4c478c6e3116351864a8f9b24443e64c4382ea0f9a3fbc7f700e1310611e823907cd30fe15982ea82df05bc1d683e4987b03041684c3b86b60f82589c31b056a0d6c16747e98fd20142483cb13120d2c9e217864a8f971f2c5934c398d561dd261bc3c5081d30d61b787789867030c1684c31885e30be3258b13119530b610882150b1a162c0828109093212545924c2b970a193244dc90f11350e7620f84c108a10e6e1ce805f07352fb62848bec97230e4c5c84c29898e130c32e4c2786620bda612c17d0baa18b2611c4cd00ca1754374410f821e1672610c4c90895307e264845091bb015402b80950dd21d022e5c2b3056a294c3b48a6a8b93172c2e445858efa244c3f288dd11ea1a642c28748983b17dc3144c1992161d322a8c4690aa1214e60c88529837256c355895698331f6c60bc9050e993056180875498270c043ab4c11852607e2607cb5d118d21ce3fd88e710e530360e08c0b8cee197a604c63d180f116c3344c05838219dc362865e976f0cdc5db4b93866e2e4a3ffc37d05b91f6603887d90ffd300e1b28350980314742f2858c97ff2fcc4ab4bfd865e1d5a5fdc41d08d92fe636a8064907b1f8c41e4839921220e25fbcbe90ef12fd642e87e5106a07d25f9c02500462dea5f8c4470cb92fbe36c874097db1b543a04bd18db22f425f5c3c517312fa6588885497cf18d43344be588b62f8e31a866c97c30ee417c4bdf919220da5eec27d01092f6e197875497b32f5443e4bd786721d525c7cb8f0e992f5648b885297a717bc2a648c9922e23225e8c6db00c92f3e58f8834979b19fc3a84bcb888e19825e4c5cd178f110c29c4bc590ba248443d4bc38fba241a40ac90f10292f063ee89070e992efe3428b8a977b1ad45ac4bbb893e108a5dcc38f0656102a5dbc2a9081d2ed60e0867d0cbd2ece48588d90cd52ec62248064975f0cbc17c483b86be1de23efc7df10752eb621e853897571b7c0324ba9867a1d4a5d3c19504512e9648b8914974716943ed89150ef12e863de8750973f0ce43a94b9d963e21425cdc7db11a92e6619582f8972f17e42a64b958c0a154a5c9c2a90821216e3f1885a97230e440324b8f920a245c42982d291630cb417d47e18fc222c25c6c7b10ea922b648b88ac97170cec3ab4b898c6a0b4c5c3c64f170b233442b4b83866e07041024b81920e24244764b7f8b4a1de25bec4590cd12dee31a864e906724044194b798f622dde199875290cf1f944334b75856a2dce011802105a52dc6199875496df111c2494b6d86721eec3a94b6b8bf618c244bc901112d2da631e874896cf1eac2fc8630967f2cfc4294b65865e0bea5b1c7b90ea12d8615a8365059d2d7e159830503aa0b4c336885116bb24844694b5b885e193a5acc6350c992d5e3d1875496ab032c29d4b53871601925a8c5170e912d3e12e8216969b226c48788889697198432f84cb0dae01925a4c6370d461a6a5a3c6370d561a625a2c9131687248446e4b4191922cfe48b8904967b282c0618a4496770ba43358b3990c6236647888d8966f066c3314b3581660b4a599c64b119b1f7c4664b3181be0baa597c1d505d12cb62a58b089657198c32e867b03892c8e00381ab164517262e480648fef1fdc3f5c0510f9f1f3c3f54b298dde19aa593c7c9000d2c960038b2380a21f2448787e896430ba44818b1f9242217258ec6b516370dbc3bb4b1983ae076458bc00700e21f3448887f6962b1fdc0384b138eea2c463ee8918961f1d243a688f51242240a586c4550cd92c2e5858ac30aea2a72585c55f0ac62a82584cb0916162abc2af8ab2961715ac2ac8ac296132aec565855515c9) (ReplayFast.packedGroup 6 0xac0e641e7807a079a0f5c03d03d5079601e81e488a300b4228444d805a1132229c02d08a5072e01581ca838f00ac0e341c9805607220e2c02b0389335e2608cd699e333cc678439d805a0e723e4c6350c7e190400381af0f92243c4164d498e8a0af40d6864c9a8f09141574d4582ea0c641f04d0f8f76343a5b4c55d153523de48b88f716d134fe69f8a589a8713b426f873e9a831cec27087409a7f0c5450248e391e2238a42ac90910a9237e48b88de8d931b2436580648feb1fd40384d3d86ee1de2136c26d04d60ba269dc0c106ee0b4269cc12305a134d669a8a9a8fe3014445f87f09a6f158c5574d358af62812699c6a50eed23be2d28ab0918323bc47888c09a6303541764d2f8cf61d5a3e6c7cd000d223e45f888e9a5b169430547cf852a01443e7884a911b24044464d2b84c2097c1744d2981660b42445c9111115349e0ca81ca9a4b16943ba4915922e24543bb4d23839e0bb2690c1d70c8219aa439c6f10de601c443983b49a3f1db455b4d1d88ce153a68dc6a5156d34660e087fe9a2f0d642044d158ed22afa689c4670a953446212845509e2122a687c6810ea5343633d875291d31ad467f48d391d2234a685c7bd0eb31a143ac4d098d0a1d5a683caaf0ace2812682c5f70a95128e25184229a0714745584d018f7e142c39f4cff8e2e1ddc67ecba511d52fe6222865c8dc71b5c5fc46e18dc2018c3714893921e224a46bc90911ae19aa372c06100be1b921ebc15f02c615321eac3d700fe0f5267dcb3f059d174e2ec85d700c908062e985d500c907fe10081ff092533e61fe83ed05ed33de27d86ef0d4a1c5267ac2e105ba04dc0684cf38ece1dbc5414cf195ba33be3b48a7499db29ec1af8a9099d7131c2864ce98616339e15d83a505d133963408c7a99c723dc3a44b3b8c7a2cea5eec03d17b90a7e14f87010e7d3386014802d0a79337e537856914ed3376339866496a30ad41598a52966710bc5998b5099b306a466c8c9c99b72f7c0fa4b9b88b61d245cd86688feb243c3fa4b33966623ea66ccb85059d335e20f84a6981f19a4607864a99ab00a4016853e99a70a4438f4cd1856a0b3a666c3cd05fd332e0cd8b5899931e843a84cc58d421dd2661c2930e3d23d647a8668915f242445748cb9212232a409c909102532fe3d2875499731eec5eb4c89856630d41818c8898df31bc0294ca18ce61d5a644c91910c20baa432c88710c9320e377866898f318d435a8b2698df1d9c4fb4c4d88aa152a46ec8b31101015e3d189f680a7015404a809100a6015c2cf88c313e6177446e863096df2f0441d49d783aa010c0fa49c787460bda46ec9f70f461eac3b489ef1396271c46e883a937719e45b748c38eba27da459c8f111dd217633a8bf08ff3116c5f347e58d4622123eec6750e811f6e3fc80708f272314461460b8d4a1dd22edcb450d351526059853c811f167c65d40559942275c4db80550c3a15844ef4055811e270c02a8c7917b627ba02accbf137e331c30589f30f26272c1b7808f138631e44f7805513d632844eb859f10760ad448a89190fb61f7443e88550a92277c30e875506020cd416889b713760a4c07b83e6811f32844eb808f0c3a277c2a4c561136d023e63c89ef0ea226dc65089d718f227bc02a89eb0c1627cc2ed85e30b3e025404780df0aca15844e789df0cf216ec4f189db0d6a18d428e8775122624643f287dd1166232c2a48c830c951e4e65f8c7913de32244e187a50c1627cc65089d70b3e31341d183bf138e0aec42e8be50ef226fc1ac83390f25217648987e510ba1d541808c6f05d5313665089d7197e31e44f78c8913861e940498091081e10341808339067a26fc4dd89b70566037c65c89130fca21746264cc18d42197a65cc3590c1627cc657c59f0ef132263d2809301220f14199840e98f3328466089d68f27024c04884070f2610425f2c3650ef1241e18d874c91bb24543ed890519121d3202accbf1942275c02a861d0f42277c2af89ee8f2f1f6c48a8c3480ab182c4f98cbf1942275c2ed859f00aa272c3cb89c311ba27bc3a8867313c6241c3bc89130fca234c3b28c78920f182c4f9836f17b626fa46ec9f30126241c37686f9198a279c5f288dd19862dbe04a808f16dd2f9665c8be4920f0254049873f0e7a1a844838be58e9a158c1928cae8f2f167c2ed8ca113ae32fc30589f3012a024c3cb89ef17ca1cfc39e8ccb0d42241a5f2c9f30dda1be466289e717ca332c65cc903120a1f943ed88d3122a19a43ba845b19912f9604a8093011e23742b18cb88f2f27cc5f286ed0df233144f3879713761a043a8479783aa1d44339866b13c6234c355879697cb27cc04a80930e7e1cf433986810cfe1a844f189bb139e075431a845b0cda23d646987978fca244c3ba405593e602540498091199a270c02a88f5081e10443cb83590e7e1cf4350877b122624543f287db11a6241466589ef0ce61a0433f89e31376273c0ea8be499971d342b18313195f273c34189ba91eb0ce46654055999a270c4f980950126024402a8053137e33443cb83bf0e7a271c1d086a106ca10443be891911ea1f744f788cb067a32bc4dd4cd1999a270c4df82b313e6024c048840f081a0c041ac8779122623d43f289ef10ba0cf44dd89b701be3132667c9e70df21cf247ac9130fca23d44ed85f30abe)) (q (ReplayFast.packedGroup 6 0x1a4c0e8858f0dea36ba652c8c917aa193c65282d29b930ad45798a3503520c7c3a6890511922f541698d8b016618dc64f864e9b83190c6dac52310d1368e6da896d160a2ba44fb8b0714a2368c2ba8dc11559368e5828a35063e1d344828bd5056a27dc4b68dc9088e14f46d180b30ba60b4c36f8b369b932c146e3c575155937162ba8aaa9b8715e44fd4dc1888e14e42e986df0cb936fe18f89f89b7b1d7c5484dbb8336197a6dccc290a190d861b081a5059d224e44988889b6f0a4c4a84db595d21d4433c8db3955a36c62bb8a169b5f14942918107162d36b6510857713f136ae2bb8a0e9b530a4c38e4da7950a0ccc52b4da595ea13ec5524da38a7614e4059865505a20d643c5455595d22b3c2aa8abe96d32da4559855715412da62aa8b689b4319cc32f4d9f8cf21d426cec293062e0f7a6cdcb0515d2157c5674d99888e2ab26cbc4410845365631e8aea9b27363c5674d918ac227ea6c7cae90ac2285a1aec75506662802121c1a706ba0a3410882429b1b04245924d8b8ebe2bea6c4cadf158a179456949db93b6004c0078011110d24a61498928886b10d40038890985b20a45a18c2d0d35090e35782429b0f36145598aaf0ac228126c2cd85158615b45034d858ab615545054d838c6a324a6c0ca430bca29026bfcd7f064a0c6c50c4d7f943e0c7c51d496f86b625ba6becae9159e179456e4d7b85760ba26bccae50b4a2b626bbc3a506be0f7a6bac4f909ea1fda6b9cac715921bbc34d4d71819a0e3416f4d6f9ade286c19489fc9adf0c5418989f89adb298c3558a609ad72ba42d28adc9ad31b8c03284490cc5359e02e80590bba33526b2c03f0076153a6b1ca1119ee280a6b0c4e908e1357e57085a515a935666ac8d5d95f61aac5794d5b8dde1a626accafb1aaa2bca6abc6350d56192a6aac6370c9526ae4d58af50d562bb26a9ca1715d235462bb8aac996f2bcc51a8cb714d5353e015802905c1352603e80790c19351e0b080f09a4f349c6a385750af6282a6a3caa10af2280a693cae5142615dc5544ce38886122a4c5c9a3131526ce3778ae0935f26bc50d830d13f126be191830b13f926ae35286b515d5269e56f85a515a5268e4c98ac30ace282a4cfc99b0bba14e24cdc53d027214e24cbc0eb05f1264e2af8579140d25de00a8976931f2f943ba86b5148d262e5728acb0ac2284a4c3c3650d6a25ec4c1cbe90eed25fe03081128a8f151c176497b83522d824bbc0cb12e70b8416f8253038d25be15a831703520b3a4b4c3a506160f7a4a8c17506460f9a494c2bb074a0c2c0ea82e9124b2f141ef4921834e2d62460c61911821c7a48bc2b31a91006e4b0801a9213253448449019292240247fc94111fd23f649c88fc91f725a447d48f992aa23e2478c96511e1239e4b688e6918b257446248bf928a22fa45dc935117522de49688b6916b256445a48a19262228244ec93d1139221e4a88886810b24a40424879924e21e201cc027007100be491802e922300ac693490f84de351a023c027008d01260138048803f021c018801e810b2494042401380260212008c0110109003e00780848037269c00d49099326006a480c98f003523fe4c3801a91fb25fc00d48fb935e006a47cc99b003523c64d5801a91cf26cc00d48c59346006a45fc98b003522ee4bd801a916f25cc00d48b5933e006a450c977003522764c1801a910f265c00d487992de006a03dc07b003501e603c801a807f00fc00d403d807a006a01cc039003500be017801a80fb01f400d403b8076006a028c87900a1001e43c800690ef21e443b4071917e01c23eac8bf0fa91fbe47387ee8faf239c3eb47d391ce1f4a3e8c9010fa120be480882e901f2404407480992022022436c911113921064888840900f2444403483f921e20fa40fc909103d21a648b8ce28153245c0544847922e22da415c91710d1206e490881a9053248445a4191910e06420a7c887029d049e4438126904b221c43644bd918a12f2401c8c510051ff646287fc8fe723143f94823918a22ea121c8f104851d2647f8748904323f43a4481f91f21d2240ec8fb0e9112f645084bc8487211c12141919056064240dc8290321053e412814e9007208c0a748019042053a093c81f024d1ff640e81268ff7206c09340a9900202a23f9c803015101c63fe80708fdf1fec03840518fe601423f6c7ed00a11f5e3f78050800f1f5c00347d58faa001a3e9c7d3000d1f463e88006966718dc5994c0f8c6a303a58cc03516311f2601187c898131bbc6044c258cf62ea227ec7b71849039601980e48533022c14c429781160a5a0bbc08902ed031e01080c6852b022c14a41ad804606b20d8c023036106be01181ae81cf00cc07341db806a076a231c03708c510d60128434886700942194045811a13f200fc01f0089353633c87569a4f091c6934d4b86721ffa6a3c0931a8d346619b8d1899d702546754bfb807e2fea610c02d1841307e0168c1e88e300fc238446f807e11ba236c03f08d9113e016844e8a270254289450d812a1432288c0950a21143e04a850e819f00a406740d38052034a068c02901a10ab604982ac8557024c15542b181260ac20bfc09102fd011e01c8046809300e40244b4f84662d3a0c0c091030103be01d80ee81e300ec07841e9807a07a2225c02d08950abe04982ae839b) (q (ReplayFast.packedGroup 6 0x3a560cd8cc09d2702ac0674e918f7a2dc2747c9131052162a412c825123d3a3604080f098670c646194e8b8a7614f42e68e8989023a1e20e844c9d0b16ec29d4e838c5a18cc26f850e8fcb06a43f24e818bf617dc6f74e7f919a207273ec8b30e2939ee0188035133a06a40fa4bab8dba2eaa73cc42f188d39de6fe81a913c139d609886329ce72a942bd8a0e80ab39cc048809500aa18ca739c091012a18c2738c5cf0a7539be0fc81f504be0a62736c51711ed22a60228051115139ae18f8c169cd32aac2bd8a149ccf173c70940bb817629426f0cde1147939962d98e5d86d21de26f0c57713f536c61b38d998d7a1dda5e5c23f0eed275e0fb81f504720a62460c32302ea0f92441c64103a219aa20dc41f0982113205dc0bb146a383420d487b8ad22ba220dca3515d2106c57981a912f6215c42d88cd123e2f942cf85af157e14e42128b7a88372ba420d885b123e2f942cf85af157e384c6d947d38ed62bea20dca3506ca0ad443d8a3508362c145b0819b08ee354a30acdb115d111de33c8bca88372ba418f856b1b3102ee51a8ae908ee2c1c73187b10f5a2a64580835b0526106c57480bb146a1ec454c87ad16020a4c18b835b0fa62f5443e861507cd1f4e51a87b115320c5c1ad82b505a202cc3e9887b89622afa3e9c53d088e354a05dca350f622a643d68b0105260d6c05d841b95e6106c4b740bb946a1ec454c87ad16020a4c1ad841b017516362b48aac817702ec55f8a350f622a641ad82b50963397450b40bb946a1ec454c87ad16020a4c1ad80bb08372f5443e89d6817728d43d88a990f5a2c04149831706b627d44d8896b056a0b4466880b3033e378456e853b0b3e12c443e887b110620ac4238793083605cc08280bb104e18641a8852309ea0e9c1d48b1688370c5c1ad8cd1033e0ad4168852713ea26c44b58e65083512c64eb8a3488370c5c1ad8cd1033e0ad416882931052322c2c6858b0212106c1b087d309f212c440588c102ea031a732c0b30a4e26c44b585250a4614f43e9844710162ab42bb80c68c87190c3e84e63942e1fbc5824e1b8ec22b723f7c57915d105de3f78176831f063c70d4e618cbe198c33c844a97d32fa45f24e5f8cfe1d5a72ec31d1865396e5f482d09cb338bc5424e5797f614f2147c28f0d7a1c5a725c54b0a9a14ec0558e4a9cab16945f24d75811a35d2729c577154d37de18c8df69ca322542314e4f89f61c726cec35b1b3939362ae8a889c9714ec29c8e3d019e10742ce80610ed6129e27184a69c931b1432e4dbf864236fa723c83f0431209e2d388269c8b2bdc31b8aee9c870d6c6a24e419c7a14ea413c1050b191fbe3f788269c7f078c17b4e3d825602b40674d39856a34e2703ce0715ca2acc2b98a0a9a730d8c69c4e3b8842138c2364e079c0e15b42bc8aba987b0ad41b18c3c9bef0ad46fb4e3991b219ba703ce07140911de23b8a509c6f0d9c3bb8237069d38d636089209b87370c5224b2183aa2c843a64e3386be05d41f049bf937e003c0098011117538c65d28be491df16bc4774e2f888e14f2716cad90af22822705cbc117c911de51a8e0d08ed379e1b282b505a202cc5f28c878b3e14ea23bce0b146a2ba415a847706ca321c48c885505a225ec5798a1701662afc29e84471aa1321e55f8a3506ca2f946f38857119a2afc6438a169c5709840fb4c878b3e354429c84251c26321c5794de78b3e22f26cccabf056a0d946f38af31c56246442a82d1016615d46cc853c9c570d946f38af3157e2f942cf85751c262ab245ec2b51bc516e62dc87d7117938a6091885390a60b42713c32113f1389600888a09c4700444784e218d6a2d6458887769c3f19cc5bb4e1d8666353270dc6970431386622386649c2f111c6934e158a762aea709c4470a710d8666883611c23067c5924e0f888214e2705c47715d228d47058e0d863a285a705c5af17ca246442a82b506ca0b440618a169c13236440e4b5b8c6a2d6a703c56b1425381631d86390f99146e2b68a148a33146428d87cc81cf027c0734e03884a19826fbc35b1bed380628a8ace9bff2a641d28a6a98eb322c63a4dfd810e022c0fc4dfb8ada24b26fcc56d140137de0618d451beb2f641684df38a2a207a6f8c157081937be009800f007937b602181f69bd715e450a4dc5888e37126f4c6d10cc51ade35b84f90e29379e0d4885319a137960d486529bc70b44059853a88ef11dc3b08b069bc3171429d4ddf8ada27ea23bc47715d137764288635191511de23b8dd89bb715ac5824dd9957e375e2b68a1686c30ad41b04dd5973a25ba6e9cdcf1561374628c851b0f95373e2b68a0888ef11dc5744dcd8ebe2b826e5c32913f5372629287d09b4707546bd4d7f9afe1d32641c1a9194911de6d18d93160e2b7452884770bc6362c15a8af3146a06a431b8dc9160a1d443aa854b0602115465288d51b6619fc6418b009b932bcc31b82b5146a06a418f874d194a241223bca51160e28d45798dc9160a11dc6c549d792a2285a23bc75506021d4415a81a90c6e329446a88eb08ee2ab433f8b010d461bbc63f866b153207541998a6a88ef06a415a8755060218dc652883713ea26c44b5847711a2216c4b78a99066629ac4eb8a1688ef06a415a8637194a2354326864f084a14f429c80b30b3e0b4c4288829191611dc334866d0dee) (ReplayFast.packedGroup 6 0xf0c07849239246007415c82b70f953c8e278848c92db1e944b647538f4a1d4a4a2c63f0c821f423c6c17f0c6100b613e81e4805700b401586610f1a259433c800b001200344a288b719c215c44a44f1391a61c72780c3331719353e149836f19fd25863bb8939974a21f2443c17b0c5509a6377871680bb0cb4170405984d2097c1ef402992da00a4004800b001a24e415d8886805300340058009005224e402c8941074a22743b4896c805300a402e89350602353a014c05d126a01644a08029001a002c004802b1e02217c431886110ca232445688d910fe24343a6896505c20b8c19d8359114222dc1f083df050e0a4c146816b02e225847918f2712b218d4789892712460074336866b09ae2c543f5843116f6192c0d084bb0a3203dc29a4f27805a00ac33986609e03003400580090f3e24e4174805d1e0224d2792c5a90ef13c8e02e893512723c06014800d0016002401582e106763c0278bc2931c9d3bde11c83de9c2308d45924c8981aa322261dc82f035d1e5e3cb887c80bb017449640e385660c0c1d680e305d52d6e0d28e1091e30c0c1d28c3a804f00b401386831e2d0176006800b00122d6c02e88f09b330dbc06185af1b312d6e5ad895519c23bda0b3c1670c593c86340833e96b733844a480c312720acc02c894106060b146b382d116b625647838f1d8eaa1d4433d833e9acf0034005800906de0d6c47d876311392d6e6708949058a01644a0800d0016002442b8855119a24646b388fb16b61ee458e801a9acf01643d78d669b330b4442a8919186924f6006800b001215c445f8d9912c219fc49e4d998d6a1dfa5adc05912820dbc49c82b306060b14006800b00121d543a8833f16b619ec342801b12b231e44a24d678eaa1d4419f86850ae2251266acc2b05a530662b8892c97671eec33f875a97530d64657495d8d7e379425b8774929b0dd46cc493d805a009c78b486f8d4232c21bdc37b0fae21ba38cc00b00120034789405980b225b21fec2e107d20b8a042c4170935016e43282ec80b31d7402c8009001600343b387190bf2253445b855b1e25016602d8939001a002c00480590eba23ea02cc08512aa0ff43cc800b001200343b380590f3f23c43c6c92d00bb33842b9894880b31dcc02c802d0052017429e87550bbe0fc431640858c221dcc3b3808487fb002c004800d07fa22ec3d5879f0f4a23ec4788f210e9a24145d2878d110f1da444e478d92aa003400580090ad62f94480859f19a90ff6014802b05c20b8c1fe83e90f310de63eb886f06f10ff6014802b05c20ff4171405b8eba1d9c02d871992aa02166b38dfb1291016e3b380590f2a1e343ae805b00ba05ec3168ce10bbd016e49c805b01091c0e46c8c1888eb07541898bb30e99016e006800900161c144ae8701003609fc376805b005a0174015875d0ece1b9c443866312b211d428b8f1288eb1da449e82bb0012002c00684751e3a23c2042c05b005a017401580850dfe1c0c38c875d17513c8618083091e3f353c49a4ba98dce198a38cc0850e06257400581eb001a002437f801b09d613b4376893912b23c844b28f1f08eb1e94351863d004e00ac3b4893d05763c6c40f88691d8a24c447688d517520cf433486850406251414284750e313c86042870312ba003400580090dfe006c4ac893903d613ac27686ed1e3e1da449e82bb1e393c7e006800b00121d9c443851d0a96242278ec6a30c7a009c015881f19163c6c476890312621c5c3a682850602080a78dc6ef0c7a324a78cc1e107820bf278bc50b09253c560d48c7798ee1d32789cce112013c4641681ac8c7318e431d87ca9e1f016c013802b0412083413882ae9e1b06a45c44f0b8526075475b866a9e130a4c0f94f078f4625b2782c1670c55260e4c182d096b719cc5ad895892d30a4c4b44f038f7a2f5a780c1d511413bfe35a801a96b7003400580090d0219fc4508b5b12893bf64758ba50efd3bee218842b16493be664589129def15b44a448858356221277ac6d10d9e0192779c06100be1ba2778c67f0925118622f8461162d3bbe1ca839700c93bb646a866c9dd70e9476d82ea9dd3159450b4ee78ab6285a772c81f1dc724643bb4ee18a16124276fc9191196192a76ec51d103d3b6e434885e9db30acc31a8c9d19b20754463836f16ba2c7c33582ed05d2052c4394ed786be24a25c0c71517021d32132c265031a085a76ac1c10cbd3b4e1b7831703523b2a768cc7f1d9f23244754e7f8c6e39fc3f24ecd86e605c41f348a98eee1dd41b98371096a22a2765c8cb10aa1934764c745059d055e0ab817e9d8f12b42194ec59cfe192a761c1c10da21b3c16e82e1026e019247cc9df0022003c47c4b2383462c8a760c1cf138d3afe1ba86c10eed3af631d82b710d13aee19782f69d7311ec38a4eb791a61c5a75ac0b705720b42759c36f0632215446582d7059e030405b8745056e193432786bf0d82109c5924e1f8f76387a5d8c53b0a7a04ec5d84b539ae22d4a594c63d16513ac6008801300753abe2b78a029d5b15c45544de7974a2f546f34eab856a0d946f14c1d8a063072754c76b19ae1672753c54f09d22fea752c57b0aca2b2a751c56715393a8621285389d3f1cbc3194e9d8a1218ca74dc57314293a66153873c967f2cfc1684e97830e08d410c4e7d9cfa246a0c5c18b035d)))) (q (q (ReplayFast.packedGroup 6 0x2f441383690c2e1ff27d1c42f08b6303a7d0ca39057628da62cc30318b13e7e77c87749f3b29f453c8a1d138a294c4c0893c9f3729e40d48a1c9a1728ec51c835f1a153e6653e86b514f13e5e06189ea9f2b02bc0894f93947628dc4fd8a391f230c341d28e329f1f014c0078c229f1b18d43254d499a92292a477c8ef156616a456844bf89b612fc2884e099c1232b27c5c1e105ed23ee02980110026003c47d4f8984fe2e427c3c0ed0a992e460298b90910b23bc3ba47098d5e2212383c70701061c22015c023005503ee01180fa88c300dc2304f15863e3c5279fc6371e7d12e618b84b89b330c646cc4f1986623c62763c4171d8d039e0a380e6831f08dc0c74227832a089a7c2c0530022003c00988fe9e5f02bc7974bdd80a62f725c8c01117213e060e286629dc724643bc4ed385760bb2663c32b078a0bda655c2bb11ed32a6075800c993300540dd896c99030dbc637c303195131ae3d28bd6986302dc1694b6d8f361d424fbc3cd05ed27ce00a80ce93df1bbc38a49df92da3d4c00a800c93a719cc5b640738ce63322029c07313a6014c64c89de93d70d944c149e381860c1c168496986be25a24edc36f1965273e1b28776939707044ddc33705b901ce0398caa80b7016c46d407380a6277c03989e3137632044e749b78f4a1d42461c6351861024e18281a91bca2e14668407380e626da048c36f1da63b8a03bc1df05ed01d61d28c6a80e7272c46189f30126014c4ef8091119a246c4fb807500e601dc3ba85a50ece276a049c9f70d6a024c4f5493d8d6a24f24e5c9f700a6277c4e5879b1f01272e04888cd123627dc02989df13e615e44f787a113d61ad43d289cb09b2331a048c9f70eca02424f3c3e107ce098414b409198de230c4f989e70d5602447c1c6351d42192a7c0c57913dd3dfe19d87549efb00540c9896c9ef700642284f79887214e27bbc2b305d93dd62d78c2e830b18ec0c2864c9ee70f146134f719192192a5facbf505d93dbe5eb80ce9edb005c0674f6b8f762f327b4c6810ead3d9e078800c9ecb2f5416b4cab80a632aa7b1c6350cd53d863558637189e19341ac819b05b93d7e2d28c38966f064c0e348d7864a1d3204ac1d511ad02464e980530ada277a02ac6a1166d014e02a8053012a0244315878f13ed015e1b782b305a1014e02b89d30b76014a7aec5b70ef13d6e3f183e696a70a2c5a94f598bf218aa7abc0d5175d323e022871e84771af43bb823b0e2d304602183231821015e64789ef00ae015226cc35f0eed134e26984d90e293d5614983e69ea70b84055896c9ea30bfc0fe82f89e9f1a8c6074f4d82d60f827a5c6ab0c9930be35a8c2e9e9324e41f04ccf99ee16bc4758ba50c1530c62d78c308127025404986a10d56333a7a3c30519b12cc6434885f16612e9e1dc832b00be3d14095813106ae101c3b6826f174e0b727a2c32b05bd3d0e1af8a529e830aa439d4c2b835230ac4b74f3f8d461a622a3c7470a8d003600682fa9e7b04e46108f3b802e0342799c2e105ba04dc7994f3985ba3cde1c2838700c93cd617082dd0cbe198409b84cb1e67095c0324f1f8eea1de435d83690fd13c3e19d80469e0f133409d80649b93148c6e441298b3a1dbc0a8812902253bd63c58eef8a7e196c1714ed991962154764864e9d87142c3144c5d8d7e31724e1c7bb054e102247ec9c30022003c00988fc9d631ed415487409d03142c3df86328ca7009401186529bf7014447286c29bdf19247644da38e9a2d046234d69936e0044009800f116d359e159830305d1359609b80ce9a931bbc5244d0b943228dc5258a3b125228e267dcda314e52d4e14887f6801300245a94cf580123bba670c0091d01308e0048eb0975700245d54c1980123bd25e8c0091d852ec60048bb0972300246f74b4b801235a203dc00900f52cae0048d4880f3002403c403b801200ea03ec00900f900f6004803c964700246b2403f801200fa2e9c0090ba51b8e00486e28403002410046c980121b224b6c00919e925960048c2292b300245e8495580122e422e4c0090b9125260048b4a9283002459540658012019249ec3051db124d626084a49263093c157492d825a044a113c247044d1d6e1c783f10eb5248e098840c924304d40c0479f838e0b723adc13105bd1c6618482b319f61d3217ec36f0efd03ee218842b164500a65ac8921005100ae0d3802983422c92013c1a3056e0b4a00ec33105f9003601682f8801703b417c4009805200340058009003a24d4013832f0f3d009e78f801d803a009c4b28301001a002c0048ce1129222dc60c8dfb063a0c6445f89551262342c47f4027864224b200ec00d001600243cf87190052003400580091bf6255400e8931066a306445f80270d0a3c3c4b6875a803b00747838754803b00ac4ac81a90e3200a4006800b00120ccc45b89410ae2030c45f8923106e21f47998b7b0a5e007442a89191ace24f447d87af179a006c14981f901f60f9a799c8d110b6359c16b4f318d022d8a5f4cbe916c13cbe0ac80f0924f1ebc3a8401d805625641b58b5905ae0074169436b86d606ac16b414f820e0ea40a74923805625640d488c917aa32745bd82d705a6090400ec36d003912e61ad82b519b100760158959124e007425c842b12461fa2796c0ed05fd3cae1bb80c105ad3ca60bd840e9e4f) (q (ReplayFast.packedGroup 6 0x40bc7f190a18cf6427e74890809fc701247f1502f810602041ec86731616140c3df862f02520fd4273873c96172c2c5548acb0aba2b927f1c68f1fc60cc40cc902f04054276720859d09c7138c2a5509b81021dbc041876707b2006400a8425089a018426084c3022616743b587610c0217c42768d9b20e20fbc3dd875498c72b3c6318aaca10302ec541507f95e241fc57f4c03856a300a83fcc4715f1024e1b2809289cb1dbc04180810032420432c907f0942138c26d84e51cc21d9c1ec90998a962c241fbc62907ee18aa84bc2930dde1a9467f50958c7a19aa844c63d156d4216377863d08e93f2e7e58a28a0ff420432c876f0106020400c876707b60f6483f86731cc20ccc84486010be21d8433c867b210a0b74849c0bb212329bc847ca730aca27fa83fc76f0ece41fc8359088a11b4004845c32b05b908ae00c844b1fc608aa844c081003200543b5859d0e0e044c030844b0902121c27750878902152a115c19900c608aa83fc76f2102006433a844b0102005483f508599320e826f5cdeb15cd42063b780830102006400a8451073a0184089876707b60f6484090838ece2dc42ce87bd0c021552840c76f01020e7400a801908a241fe030811320d6167283ecaad146a2bec5838af3159e29ac50b845b1aae075406f83111f9a231a83dcd950c9e355c52481a914590fbe1f983ef0e792d065a08d58a0f3417c55f5075a0ea2c1a83bc2ab0f8a1cf283acb05146a2bcc6ae8f1514a141c65839071160141ce19d82dca0e32ba45568afb1ab23b3c67b506f93ea26c451a8af314a224f45354ee99dd22b3a836caab159a159450a4d639ac6283a774cee91559365631a8d94a0d718042f88b08a0d3295c5328a6319ee297a833c2b31e35419654385731401418e7d9862aa0c31a8c31b8ec48743018403183a08e071c0c7b1505f8ad62ba282ec56b0ab22ba42f78acea0b70ebc1d88b14a0b31a6c46f88d4a0af074c82ac6f70cd5414e2fd85f7206300448184e9d8f7e3a72828c4c3099218ca704c63d1c11413e1e0840ea09b130c287470b80fe0204385504b93fa159c52d504997f6152a1dbc2c3191505360a684d300e221d41db4d8d820a36320bbc14302ed411e3528d4ea08b1f943518ed0a08724e46ce5041808610ca81fc365139e40f64128350a0770d9469940cf8a7a266c06750398c3a14e2757c5731d5d40de1e88f2ca06b18cc2fb850ea06709cc39e5031801e004c473502f854608aa816c3c317ba0cac1e08f8f05f540ae41787eca0530d7c3529027852633fa812c13302fd2426009800f00222422811c6ff1f1140861c68180a03f0d7c7198ba310f9344e7c780eb03c6344c01d501d8416082412682aea0370cb47c55015a02a04e440680d0a02b4054068901980ca405e2248538a02b01840989010a0270e7c030813302764046287862a92db25b4068805f038d403e5d28d24a01b0934156500b901a14ea804c1bb05c1401e0e18f330cc5401613882aca00716a42c85001871a0e2c0324bd987be2f641674fff866a011a7fec685066a1d5a7fdc32d1e650c3e7fd8a01061e27f27fdc327062a29527fcca0f064e2a420abc63302ae18a27fbc1df00793fd633f8cc89fe71f945c2897a849309241154d7586722d5a0b7c16f1ae93fc62e886c89fdf0a4c4604fed83660b726eecddd12dd33ee52d8cfb14493fae3de87549fd306ec3314fe786921a6a7f2c047091506361d2818c844b08940084fe383be1a3a7f0c62b0e6b1cd43164fdf8a0618aa1bfc38106fe01927eec4950fed3f6e1a082dc9fb31bbc5644fd78c6e313c35585da9e0f0ee417b4ef7847a3bda029c0531e0d3c3e0298f0e9e67014c7994f3980a63ce279ac0531e690026029800899eb014c67a4ce180a63382611c05318452eae0298baa9833014c60c4bd180a62f425d8c05317612d2e0298b4a8023014c008400f80a6003a009c0530025174e02985d28dc7014c371420180a60802364c0530d912596029896492b3014c4ac495580a625522e4c0530b9125260298948808f014c023404980a60122032c05300c93f560d58b5904820b3a7e9c0530b8e170c0324e1b8eba386a7a5c6371e953f4618c8eb49c47014c0098e228cc3014c0e08ed50cc2132c7994fcf8ab22b3a7e6cb5d163e314c3a2c74505d93f2e0ea8a5e831b0c3c0c64fc98c5a18c4262850e831b06343a64fc7995a2ce41754f3780a63cda7e2c25302760e7a7e1c93909b13f062d78c389c4b014c0098e249f7f15347dec0ab01dd336e66d8b7a901b014c2e685d100c9201e403880c9f77014c2238e130cba19844cd84cd04aa0192687c33d1a1d3ee6271842109493ede07582fe9f6b005c0784f9582b23e527d9c13102fd3ec63528a489f5f15e42b3857b148a290451e8fad8bee3eae234854a9f530c5451b4fa786be3c927d2c3d1079e26fa723c37105220f7a63ec83f0fd1063648687e312062c7c482882b174a0d7c15d883b09b236c46bd8351069e12ec08d86a50fd201640c68e4698a31a0c3a0429d853a1cf2436c63518f9210628786288ffb05ec316461780a618840be86c90e7914660f08c2684bb10bc60740bd8b5e30e448d88e316922d1c489882911662464465891d0d5618dc6178c510c9a1c5438b842b030e08d427a825d1aea2c54420886d0a321f345a7849b0212) (ReplayFast.packedGroup 6 0x43be5718ae114be420c514427da0020b8a096c76120221d9c1ec80d104e609e41f78659025a1104224807b0a76032c064839b04b20192096c12d20221d9c1ec83ef21de19cc33d867904fa431287ac5571555431655f8aad0aae2b3a13ec27d07aa17bc8628b65210143be3b3905d02593f3e7e78abe825b40443b383d90106335c2ce812b0a7604b2875cafb0d4a2c02869caaf15361594502509f94e6159c4ff50118102335c84f412d8ece0f541f7865901a20f64041827d19ae16740968017015e0bec80890a91cc22d9484e874f098618a2646c2b5191940462a9848108d904b61ec808319ae1674095865900f604a4089841d087610fc09682e30a9642a43399011213942a68758abe96eb2dd449d4ea981060f4a1f7c76f07dd2cae21c8b0a87df1d841f78ea901a21d9c85490d316560f6c87a90ef0bde44243de8755067a438c243868aa213109487b843900f62d5486150f7959e2ab42b18b04a1df3aa48848b2b9d520f0487b910b21ee3aa488384251b360ccc29d907108721a148778b2aa2233e6c51c51078782441a87bd0f7221f3aa48798cd709b60fda87bc3c11d5244046cd833321e614ec66b841f083601f434290ef81560032869d0a90ece3aa421290ef0f7e43dc1ed828104e643d439e85ef090e434c340907ca1a70fbc754876721ee0f6c14090f521de09cc85487bf0e7a121c3108e8504e60a0439e84c3089a005c212859b060210448698d64a21b29ac1848a50a1ef43bc85487671d520f0487b910b8be240c287bc3ef215243bc3df8ea91d86106c87b859ca1df1d9c1f78ea901a243bc1ed90f51d5244261ed80830c1a14ec88484810872153c055807aa213020c5fd8fbd0a9d43be8548ea901a20f0487791072206262a883c601220b004c0078b22a1df43bc881c7bb16e143be75490ef078244062a6854b1f1e43fe075846b007d42a63b38425215143f634590fb866a1d5287cccf3153229446ae8c2b146943de0958e849b572a946d58ae09d53020475450f587de020c03f8cd721e71674095853a8a1b121c261850c87df1dbc1f741c983920962878c00f0035429e2b48ac2a10707545944feb95f62c0486d8acf155a231c5ae8c088e4f15642b78a9c8b37429c86d43ef8ec23fac86b90cb073a03443b3908302b6166c86c872709de0fbc33f870687df166c3b3815b07de1c1a4bfc56b14ed1c9e009800f12fe11421f7c54b0ece0f641ed8683005a0fbc27787270c5243ba1f7cf8f0e1e0fbc17d50838ece3fac1ce80d10b3a058c1ed83d921e20ccc8798685001a420c7c750f39fd61d9c1ce859d02c6113c00985f1118543c63b3816320d6004c0078901164643aa877c7671b3543b63da873ca1d72b3c2ac8b04988f2bcc57d8c471601430e58290c314a1438e1f990ea825702b409550998a2a3c6a7f5c7670ec2426487190df07823faa875c3f10c653fae21290af0d0a0cf47f588c2988b2bc457c8c4515fd43a64d58776a1cf2c1c54c8d5d21b6439658884d8a1c742643b082810ece09cc86b80d10cfe1a0439e84530f761ee43a78063219a071c16e80bb14e229dc870c56d13fd230e5798abf155a2c1c6ae88c315d14266865876721ae109486e905d2131437e21290dd8ece1d84854d0a921b7356458350d9889e114c00b897ea1af121c2618452a1ab1d9c82e50d384e60a0480083ed09861cf2868c1290c55433e7a982faa19b0184031839ea197120420e844e81a31dbc06850c9951e0dbc52344e5836e0962068c4e51d52004413c8bdd01a219640cc509794aa294c5318a1b06be425a817caa9159615945094ea982c6056c75440d18ed61d9c212902f01a21a1433f87612145431e1498a8ea18b0f0417887c70ea9428e0e683c1215d0346068807f002a139466b90a30ece42f2861caf315f62c0453583091b4542f658290bd217d43065628567141942fe5678567142d42f658285ef21732ba42bc8a16a147428c2ce502f89ca335c3b38019084a11b485c902ea1772b9c2bb8a14a173066c3b0807f002a33cc5798afb160e3d2c35588cd123613644e78a9914a20f040d980ef0a9e41f285ac9ab216a2bc2068c76f01a142de1118198a16b2be43518afea1672b2c2ad8a12a1630c3c3a64b41960e2d0485250af946a2c1c57d8b0114d63564855c1d5118e2d7459450a5946a235c54c40d189ca034432c902f0ed6335a301ca35160a294418f8a35160a2c8453540d189ca429400c842508a20e7484f8061205e018c00a81130b3a1dac30180d0839b28d45838af315062bec54c8b0105261bbc1af88e881a3004400a90ab07aa417434281cd06722f5c1f680d105bd417682e8b04a15b1efc39e505da0ba2afa855c19b07823654854864f15e542a63b088cd123633cc5838d5d09b22a62853c8cd12161d345824603802a044c2ce85f30c06361a852c019089e112c32c84c1205f40bc84fc16302b61672817c01117ba09e40cc44e58ede13943b3902f0902111c221808101060f6c84f83d8a14704ac29d509f810214ec84d909f0c0217c48529080a13f14ec84d854b214a427c8518688a14b00540ef833101e20bea851cd9b0f7e3b0a84dd08d019a06dc032412b8256044a817c0810ede020c3b383db07b2139484d86590892423481786010be22c2c84ec67b210140be3b5808101060f6c1ec8015213a))) (q (ReplayFast.packedGroup 6 0x1dac2a350df8bea44ea272c0cd0196400403284e500f1436e1b28354a0eb153c0558b229f4304ac1714d1796a23e825a0c2f905ee00ec0f18f8e8a8f1d843b3802d084a437c89c85ef22861a0c5a08d9515e62a0c5828acf160e436c6ae8a3514d60aec46381d506263b145ae8b1f0a8e19b25a0c4250bea17c46ca903121b6233448d8b0715f62c1457990751682313c19587bf0542345a8a1c76721be44e42f790f6a2830c5489fca070ac6280a89ecc2721b944e63b38e62a26b29bc2ba8a7699472bcc57d8ca3160d437e86f84c9183e3a242a5898aa1bf437c89c87bf226a44ee2438628a27344e4843898aa273106c226859d00c23e542a68b0aa26f421c58451358836113422784c322671674315815121e544c60a8817ea25f16747ca854ca25b06a4527512b85421cf2089c00f0225307e2dd8c1ea2530e945475127a0661de461c8cec805b1dbc0165125954e2b24891c565142144862f884eea23f19cc33f844ca23b1a943778d4e805b1dac01650eda14643b2685cd0b149d03461898b20805b03442ca802c896328d42588a50a23715dc5024cdf8176337a88ccdd915d1445e2e08064827717bc09d85e0a21f0cbc4ef50fb8ef22c1a13cca4b0c162922016c2790ece00b4220843b083a0ff275bcabb1596155c55443fd8a9643121eac3eb0c6104ee09c813b05c509e6016865901a213242cf90fb0b7614dc2e287671d6e443c13c83d507fa427213cc4470cb209e4883c67b017629ec5408a7714fa29bc883860a84f3445413c510f8b76385a75bc76701a243ec29b802d0b76196433b867321023adc1fe83d49d6f16ec84084c9222a16ec2e284471d6e44362a58b0a9d6f11b404084dd1d6d441e67e8cf6a1f700b432c80d1099230847308481090e19f433a876721f616fc59650fb89920e8c87d83d5220e04e42f083f30c06442680082dc87e70fc41f98630a20f0f541d183fd0c0543ee2a587071612170487d83c10786441a2acc5730ab2281a883c59709de40c287dc7c30c6205540bf50f985763c6a859d0b3157500b63b5802c82b7057c0ad80b100f143b65f28825069d428e1b2835f147540ce53c883b151d00b6016859501a13d9e80082e49d6f0f643e2859b850240ca016c76701a2166c2e285370b7613242cf84251ece00b433f8685214609e419c83e9a0020b7a13cc3d50f8e2f6a016cf6704f20344264859b0ece17147e985bb0b3e10942268019005a3ada0e4c3350d1500b61178681005a43b415387bb0eaa2f5c1f481c8a1db0f641ea815f16ca428e05d8a7b14f22a04651c6ab194541be57990f9160d3d9e2cd80d109923a242a585bb131509e606884c91d12166c3b3854b0b8a3f4c2dd859f084a020c03f828104e6143413c8017003210e45858f671d6e1eec74c4f6787aa3d9c345906b8f8e43ea7b3c6810e7a1d3c7b3427981a2166c2dd84c91d121d9c2a58fd30b8a11344c5867f0d0a41ac1ea827907db2f5c840427987aa09cc13c83ed07e6096484081b712ee01ea835c3c1039940fe19d868a8b371d842cd5011854e43b22cdc0d10992114c60f90d70b3e10943b3901102c6166c009903f20d5166e2cd867f0d0a428a2cdcb07215209cc140859f0bde328c582859b13561a0c39e87c5078235ba808c42501a2132486584530ece167c81f854b0ece167c8088d5d194540fe33f8eb79d6e2c1a808cabd159a15645814eb7a16a328e3ba89191196436a068c76b01a12cfe79b82e287ef41bc58043ef950629443a682b5167d0f6e5308315141903463b780d0825b0a4c37786a51d6d03463b0812d20220fbc32c80d10ece0fdc22084470892328c339903f07b6020c03d8cd70a1e11b487991070c1a1ef48718754a20f14ec055854ea07f44548504ca387de0fdc22484410ece04b4808865901a2443c81f83db00f6328c8849106a07729fc57b8b0315fa40ec5265107960a44343a6503f888e404481f910721ed40fe1e084472022440481f510f87de0fdc22484410ece04b4808865901a20e8c33b910f07b601ec3018ca3a002328a887c76707de19dc1fb8449025a404432c83c1221e445454190310be202ea88ac32b00120b72887c3ef07ee111c0969115207f443c5854d378d2a0d3a1fbc767025a0fbc32c8d3707ee19cc33d903f222e42042f79098a22f0ce416e83ed17ad444e57d8b07157e2ab45808ccf15d140fe80883db0106335c1d1859d01fe04ac1fe903ea1332a0c57d8abf160228d45288acf14d60ad484c503f95062c1c52890eb056a40fa884c905174a43565419109160d0fde1f7812d0ece34dc86a83f6a2172c14556857515d10fde80883db0106335c32c83a30b3a04ac1fe910b07ee444c33e9048a227421c347510b8cee180e5418a6b0576180a69bc12d07821d9c80883ef0cb234dc33d86790982444c88b910b2139445e19989dea2270ccc32c859d02560b848504d37825a0f043b3901101a234dc883910b161134de09683c10ece40441f79113222e0fde1fb867d160a1c9e3938d3715350fde3478b09090e0fda88bc67516161efc31484c30a06004c2255113a02204b406883c1210e43fc88944c18982107c22550ff8a9a43fc2a5511587de404409680d1078219d433b91131a4e140c3df862f07ea05f41f890ad001a139c7ca859ca2273e3c5fd8552a2132bec580903b14a1) (q (ReplayFast.packedGroup 6 0x38ec3b581571d2241f22ccc44f0982307c3b384250b32106c22684c31c761dac7f54599807a13043b384250d0a16647518e9101272bcc5418b07160228d4528809314d53a8e2cc803d0d0a13043b38c2195e62a0c5838b01146a29447518a988b3300f47818451807a13043428c20889f13043b3803d089e1a142289081007a130422786850cfe1d9c2128f751d2216627bac03d0982113c342867f18431d9c3b581cc966f1dac86e4451807a1304227867f0ece114421284e395e62c1c5808abf15d218d47ba4451807a130422786850cfe1d9c016842508a2138c2ccc76b215d138e031832f1d763c0c59b90cd05b913063b0803d0cf619cc32c87670982112427185370b323082850ccb50c153d9e5378a770aee27fa610c5bb0ce6167c33c876b220d16662cc83391ecd16662dd87c717b63a32271c4c1007a19e43b38c2109c614ec850913f0b32418e71e912f0b3938ee2f7913289b7167431484db19ad138e01e867b0ce61d9c746803d0ece19ec2608c210ed600b483184e32101166671d85990a95138e5e980ed09c5418e33987070cf24274237853b089219e43398e3d20c643cc2ce91210bea3ecc319874f05f202ac5a0506399ae166404084db20c530862608449007a19646108339221144be30286011f7a11b42a750f38a1e020426f90f2a2172a44531892914593086016803d0ece196433986790982308433d8e8d960e38065418b01146a2a6476b8a6a98432ebc19782e101961dac5ed87c71842056427180f098431dac2cc8e3b19ae152c74644c1807a19e432c87671cc2308426080610ed6442c33d913f1c0244ba89fc6791dd1442e2618679184219cc32c910b1e06444a885c061219a0b743a7815722253e767ce8a3881271ad404950df954243465618565141542a62ae90a78aee281a83bcaa5210628827f1ca3d148215944fd4fb1950a2a242b28a009d4b15745424ea38d6a12e25c3c63503522da65c3896e82770a4c474411396d22a748538aae807b1d843b38b050ece00f4089813b184215662dd8d268277132432c8481088e19f42ac813b0a9638062f79080827704ec8434ce983aa33a2584c7790c07428c8a18a3888971de43ba8ced0d4a29f441d8a92807b1d8401e411194de158c539403d8ece044c3b5803d022219d42258b0921ed112e08981110cea1d9c2258602821f2a0c57d8a3514d6054415d81d50c7a043c40e47fd817644d453f4735a27e3a9475146038226044433a87672189044601e876b0ece044c08886030e6a1ff4584c4e31a4d25fe2a7854d09d211b2271c5ef21e6138c66b47fd8e6a180c225c4c10896018488585ef225d1f1635287168e6b43dc301c67d045509262f7908684572c045828afb146a42145354111807a1dac3b381130cb200b408882490d1e08ac3018331132e007471f8fe28c071f0c6938e850bde14367d9862c880b2ab42bd8a1684571a3c260844b098610141988997003a38fc115440580c2349c2f784050b390926223905d210d04463b3811121ed02be057803a83d33ec452541118ece044c22390a8807b1dac089808119ae056401e867508da2e543fe807f022600f433b87670ed6020466b81590cea11b45ca86590e6a1c3c088859d0bea143483b87c50e7a093c7ed9092822301fc0f4811100f206641248fdb0c06221e6ff8a828ffb2c2c2fa87bf0ff91cd603f86770102335c0ac802d05fe079400a8675161617d409487350bea4342087c8d918c500f63b5808119ae05643b38113005a043c22484470a1e11b45ca803d110e2c2a01ec7c3007a2c2a0acc16102b109165418b07153243ac26c410f8102335c087867d08da112c261897f110e09124bfc7c3007a091658486050aa605660ac859c821f043c34741519c022afa01ec5f5007a1672087c97f0102335c03f8659090e11140f490df110e1f048a7810f0c0a2c22087c59d021e04440a8806500f21034122819892ff01fc32c897f0cfa08ac03c80e91ea125fe8ab868f0cb2121c2228887211a25fa8abc68f21bf1f0c24090df161218142a551558c42103201ec1510c5d007601d803d0039454e528831b1531454619682dca29f111c33e8445200225fe55f80bb12fe2c12443c5f5110d45361a7914b8292042a8a4c83f2289451e6038aa0a247448c55350b3940a288c6db8a869eb70a4c7ad890c9a0f42cc2acc5591a0d45161aa835104ce08628a1c36f14d944f637c8798a2630d441aa83a5075e0ec410a893f130a2c5a865c4870c55431e84a8af8a1872ca45704923826e248a830d02b03593fde54983a514c9309e6138a5882271d840894f95a18e28aa78cc2bb14cd366e055803a984f0e9454341138ed6044a596ca410a8f159c4fd454586120c844fe439d94fa2f9452541138a8e00b421291430ece044c0eec59f1945044e0898767084a077434384810a760e7459690b515e62a0c5808afb159e29ac15d86ef20c215146074c23837a0b72596c5ef0a950e767a8839d01561f0c89d85ef1a8d10163e191310c5d07760898767084a1a1c240853b1b36152c2a786050c0241d40558c2303ba44f47de439d9ea2309c0558ff682271d9c227845100c2432c59681130bde42a2089c70721960e7486b8425227618ac277859d21a21f0c0bd84050802044c7ca80ad1e320b7c8614b2da0ba2cb28a1c6890a8f) (ReplayFast.packedGroup 6 0x1afc3254e4191922e947b04c8d8ec627121c1c3830f1526ee3d98ec288f716ec761424583523d2a0f7ca2b192a2982038c76b0ede1d845828b0715f601c458090eb08f607bc33e81c1155a08ac699824506b226ea115c6ef1c8107be3b58afb00e22c043778761160a1dbc23d8b0721d615f46788cdf146a08ac3478e2b15320cac80381ef1fa6384a0f7c6ef1c562a6455f81ef1d5e417a0f7c6ef0c7a05440f78ba511be21a47f38d3280e319d45568677146a1c443b58761160e2c142be8cf119be01c475c8a51204e2a64195900712462c1433a8c8ca04f28d4192874d120a2e9441d859f0ade14e455f4eb9863e3ae43a64eaf865617bc5e9854b193203ac233803e8ab3156429c4d359d5e34d2803c063200d3dbe7fd90cd22a13cce1948a009b4b0c9419389f8991b2c2c556414795ea2b846d28714813f0aec6468c59028e027c58c41ef8dde235484a88eb120a1f140f7874c9d7301544824e419232246c64888b31d7232b223dcafb0c7a2c043778b0721d6294486a8ba508f516d62db85b50fd138ae1af902697a307045e886628caf195c3678f329c4718fc3344313862629ba02acbd5174a273c02a8b609bdb0c844ff4dcb86ca0ad41a74b21863e372a40dc57b13f50c4e2bd89fe8533074c715419d82e21fda038cafb0c7a2ab451a8b05136225ac4fa90f714d6150c15d831303aa2c843a683b1075e0e94482890b120623dc3ef88d9163e425462982ed0dea115c051905b00e21f6c3e6884f101e085440d819d01ca0a646f64cdf8caa00b25cac8d916512cde37f873c96571bfc3cc4b0b8ade2afa23dc8d511d6241433487150e9a11ec18f8aad0cfa28d24e1c455195924b657c8cad15fd248e7e985388ffb183431644018c521004315479f801e388a306c5bd222d13063fa8849053110ee01681dd8b7614e20cfc19f056e074440d403d957e1634574402d8ec21d9c016803d084a1dac0ee43fda25e024e54a836f149900f63b3803d0ede130421d841d01260ff22faca25158e296c2f8c1d521291656394863088a7189c206444f9446075452c403d8ece00b42dd85c5084a00f4229876b0ede270c227403d807a00b42dd809309921094339867f0d023a242a5876f166e32e484944e39f9a244a243c63d0cd900f60168093099200f42298e890a95114e220907c807b00b42dd876f165600f2228cab322362a6a1f6ca3515f62a645358a8321060a7659c8ce882b328bc57f8aed14fa292c50881a9063a2fa2094ccdf157d044e5378a2114ae33a4542410f8e020a72049c595005b00b4212907d002e006420f841d0ffa1dac3b080930b3a1dbc3b383ed08a6043c271841d083e005c32c843b213a24b40ac8b950225043e3b3876f025218ac2a584870986143c86b80830cf60794087845105fd114e1f6841f0ece1dbc00b8129084a110421c843d20e243cc31543ed883e1d9c00c876f0b3a1074339867f0d020fb486c807f02b207945ca82ff021d0fb6339841f00321674212843d166e1a0433984531c81024e3b3876f07da41f43b587fd005a10942f8809309c610ec88940938be210942f785f5218a1a1459b87bd16e23c0c04945f58be210ec8a745f18be201fc041841d002e110421c85f50c1a153c34589230f3e1f1a491c755066a03ba3cfc07f0a3203ba2fac5f1010610e421e850f088201fc21285f50f7a2cda2facb0b0c6517c62f885f51ede248c00c879f03ca3aec8404f6f8c02181400945f58be2109422089c28be317c42fa80128a37146c57349c3887241c2491c68502251e7e21291130cf242ba1f6c76107d9114e800833913861e7a1f6c7fd0ed6114c3b783ed0ce610943b390e687db1a043dd876707d9114e83e876b005a1ff43b787670bde1ee42fa86810cfe19cc00b89231616114c030817f16e2043a585c0170a7604c47b7817e92471ee43398b0b0f7219cc212853b0c661cdc59b89231edd432e2ab905d8ab6280a7d0caa3156a15c45064b0ba1ae18ca3fed07d20ba1ff47d08b0b1f4210748864fa1802e107c09490cb0d0e1074220854b1a0d1ff683e905d22ae1ff4585c439226d1ff620f876f083a1ff42ce8b0b025614ec86c47fd883e1d9c3b7859d083a005c32c86770ffa24b4585c159172a2c2a496c92d1f41455e83e8017083e41740948fe0a0bb44e483e876722ae10e482e51578bde1d9c87b514f8bde4312894d12914f1439e8738a82a27f28fc0d48a22a267137c276873ca2571c043d4912aa25f2bdc5818c7115dd44b655f91218ae6285a88fcac70ac62a92884c3050086037c5fa5107960228d48338a6a8bb71a942ed8d32a1bb44b451950b786de34ca7aacaf515223d54516507d8ede113a831ca8f0d562a427bac6ef18fd3a8e5d290e898e331c46ab4e3b960e2c0460fca3515322bec87585998dde409a272d0b70021113e3b0844e88a30564078444f8b3200f422784c10ece114433f8681223e106c26484e50a76307c3dd8b7120c6424a60fc76b1b2a41ba272ccb9084a2cda228c59909821d9c21284510ed641c2228c5990ece00f4342908108a2113c221803d0d0a13043b38339200225dc27285371fa60b940db88e689cb11442278443200200f419c8599005a14ec066806505ba091c126840709ca06022ccc03d089e130460f8767084a166433f8681223e1ee420d80610986))))) (q (q (q (ReplayFast.packedGroup 6 0x30843de854b090a18c40bd80ef002a079c6e887fd08d240c414d84550eaa1dac18083f11b2a42d43838af30506248c10789770cd223544648bd511be2d645a490dd222229244bd8a2ca133409c00484db0ed6426287fc9130ef9409e26d8009184201c474881cc9fd73fac5794e0184ea1c325afd17b1429248e55c8a2f15da29945088a4b0352165e0618b5e8aab1ad47a341cda10200263b385550012337c29c892300e2002433d84db0aaa337c5838fd3200e0ce470040098ece01c40e6833b0aaa136c3b586e1005a077429c87550b863f4c00487c6839b1d9c2aa807109b61dac370802d0a7214f406581cd06722c1c2e181cd20023f4c6ca859705ba066c0db88e70846115458089770cd223544648bbd15e525de3778afa92471554038832f12ee337c803892292ef01c42aa84db0ece0cbc3b586e1005a077487f8ffd0a7214f45ed89770b861f1c84d800d2212409c078510980fe0f0c0f28ebaa1ff1dac370802d03ba1a2c29c8bdb0b863f4c3e381bd222915563b38554a1e328a452f8ed71519405600890f0a0272aac55e8571142915563b580710aaa19ec33c84db20262c048898f0307d9404e03891090ed6155433d867909b60cbc8878c99038600340759113065e3c0c87f9013202a0b7a884c0710aaa431633c90c4a1cb159450745558ece2c1c3b38af309b601c454185550d0a1dac8898f031e4e2c027e0c42f1559155626d80710ed643942aa876b0a9611548848ae9157e2bec65b8cb51f81442626d876b0d16152c2a680ed1682073287ac767160d0a7614e8c948aab1d9c579876b09b601c42aa86851fd72afc556842f1fd5155626d876b0aaa01c4872cf0303993c9e35a8abf155a3c9c54c507b9cfa1dd2837ca231c562a1a2aac7670aa93c9e8728c7889b71dac26d4e65978a33a2631c56114191cbe2b289f8889f288c52c844f147e44fc8848a0489b7136c03887b90ece19fc6a944db8ece2c1c39784db0ece01c43398d950d0219fc5798afb1aba41bc5678ae915062ab451a90811cca0cbc50b89771c823c9c43e88d51532318c19190f51c65399622d89f5136225ac51a8a6b196e41ec15d88d511b210b4213881d11922e942908e6500513c9e19c8e4111aa318c0e78b651e4e3aea837ca83146a36542a58455234e357451a906f14a22dc47a38a6aa34f32e45ed8a9922ea29aa87ac1cf07463aea873c19b13bd230e33f88c28e5f01c43b3867f155a1d9c26d8abf0ece21ea26dc4db0b7618a429c872f0059136e038867309b61d9c33f8aad15e62afc21790e6a0f746a46ab44db80e22dc487a80710ce6136c3b386810cfe2b3c781854b08aa2c1c57991a723522ab4217907aa353231c5ae8cb6a34f29c455b8a59156a288c51f86ab1e8d4696236815f2347005c07750f580e219cc26d87670d0219fc87a44db8b7614ec78185391c7a136a87ad0f51b2a468c5108aa5153629bc5518515234e0ad48d251a78d56322c4638c9d234b3c0c51e51a38aae2afa87ad0f5157945de5408aab14662a5c8bb8a688013002461151a18576016a77ec35f1dfa31fa8cfc0df06220bb28cecb39210545960629164a33721ac1a85199878e0f243cf503d85760d7c26c83a5207937ce6f98acaa32f0a2c37988e8a32b070c331519394fa287463f8a6ca3232a4c5328ce9145d463e5488a6319d228b28c6cae102ea283a8c5c1c100b946261ca91849d5302047544fe794be29642b689fc896f12dc7f351878c6a291a8c2c1bd22a1460e549835b1495460627584e7084601f25e8c33717a1356e31e8d5aa2ff255c4f08aed14f22a3c0c68a60a06740cc3ba87791f321ad41af8a929dff003c0088eff11690fa619b83e8a2fb0f1c1e488faa2f72af42ad8acc9ddb075431e88f71dd945e638083c70f3145de22d917599d22ce46295173899614e27a3c2bb06ca3d1a8b8cce914cd45be3808f8ea2db0c7c4bd43d38102020c37f83d30f3145ae5158a8f19d229828b4c17d0c5d01c63b38070a2cf236445986f31ec6097c38b5165817e03ea8b1c573157d0fbe541835b07dd4586193874c9bdb37b451c427784ee065c0f5515f84a6093c101515da2b22ae2038cb0500e242e223dc321142d09264e78cf080e311ec0388687160a285c2b38573159e092455f5157a2ae2b8a8adc3211429092612481dca2b315cc50851578af2284285ec13102660b7a852c9ff140220ec50a4dd18b7a14143144c5f813a031a23dd0bd08f5156662f8c3488f7398c8528559160a1efc23d8404876f37441db87caa14b2afc8908b04961715ec55645598ec2156448c8b07153201c43b78a8309b21dac6ae456f8ade2ab22acc07115e618d45828bc3214a1a0c5568559161537c60b18df0a29f0ad4645461785421bf430b43918db60e443c548f9802623e289bc37f07761032897c337037a080a00ec33100ee265c00e511794ee0ad452245599196326c2ac510d85520cdc3df900108112c463848b111d7d43de1c28c22a1e70c8450750d99d7e1fa286bc7bf172542be09c82e4a12714cc169507d86560bda838c579136940b62bc89fe9cbb022404583e49c4b003c71244d189a219a22dbc5b71cb92ea65d4862ea04f152c5a0c32b08d2119c816899716813f9e25d864a8ffb01940be87fc9ebb00dc01a866c9d730ddc7ae4c9b884a326c0164eaf8862) (ReplayFast.packedGroup 6 0x1d424f1cafb220e2942302c5651481180652d8a570aca27f225fc2b313c5108e15983031cb500f63b3803c825342d42cc8aec812b263c1ce403d9b0e1dbc67d86050c0200f43b581291ed6444c6ca8761157e40c457490b50dc23fac6848757005a025465483c1008e38fc4738467091612fc2115113807a04a43b791b682531dbc01e81290ed61d8488951b79fd63532094cd0f197204a2650c2a10782479a04acb01160e16bc3ba8a3514d624644bb80948fef256c4d089e50fed30864ab899d13c21fda461c33d1a5d00f63b78c210ec2230c65091b70cfe00f28dbc75706022afc8de851aa36b29dc8da8a8c9c772a048db8a96994330848f18e3a9187308471d8761065e1dac65088c30ead32861978ca09c771dbc3b08e3aa40b0cd46975203a4063c9c2b88a0aa4073c9c55052018d5629228ffc0ed1f1d347659180ef1a39446e19a8f689e4f37dc54d856d140537de2b4911a984337dc610876f1e4d47f6248848f09861442878d1930e2a13ec8788ae6a3f7464453e4f278ec23a326fbcc210ede3c9c5df8a83110e2afc6fb8ae8a3f329dc5598a8d141629141ad8c329e4f1dbc3b08f270f8e47de33d87509e4f2a0c5808b071e4e2bca8f9ca87140a0c3452c51d38cf60cec8e94c3f950e30fc51f506b8ad228f2610c76f0ec21f1c83591f317b6367c61051f3a0d61d843e3876f17b647ca835c76120d52ebe5d78b64a3eb29bc78b8a1c975f2f745d751f381763d9a686c3351a1947c657c8a4f152e2bfc8228a32a3df32445f34f8b87963e2a8f6c3030616286261fc303187d47ae0df8664a3d31a143a851e7881e102409981809cb7396c3bc4ce58f4233928c6ca9715f229a451986ef1e153d56548918d1ea916665478a2b15e2166457551e5857e1f428f1c33b1ed14786283874097f31b545fc51db8dde476a373c06100be1b9a8efc05f038625228eeca99160e2c0457d8a6b146a43ac4bb91dba10647664698c7e999b198c016865e97232e447c78ccd11f9388e1b78db688bf117c711471b8566207a309c36f07ce21f44408ba511660bf4309871a9da31c5c46e83e68a433b4464e451f85161c5a071cc9110c20acc071881f0a3e148423087d10cd21bc43ed45f38be633ea8ebc85f05d9475633e8660a3a7070479a91d1841a082413881eaa39f32442fa51cd867634ba8e5ca1f210629528bbd1771599469e0f281c11ea51d6619e87589dcf2bcc3668afa8be717cc7734ceb8e7e33ac39d48bf801e004c00888bea2f30c644fe51318dde2ada263c4c70a2144be471881c97df141c5f746b98d7206ac5ac4e118046384278fcdb11e3d344e0768d129fcb0b147f24ca9802a32a2801c51720052e9e1c38ba69c230aec70840298ca600a2876c2bb226122a604688a8839b0c0c0e64fe5856a43b248bc653122d3f363108fe48983022c2604eff83aa3f32311c0131dfd185e3118616a0af18f482b49eb856a27aa62cc2b318b10a8e151912e833f19040cf50118db6404286dc2b521b5414e1ee91a687231ed41c84f3d8f5245e228cc3c10a311cd63a58734926b17e48294085895a021220fc5371e79095e20f893480a7095c02951c99df22f928e3c08901160f9a8e2c6f11629470e37b81d92129470604c9144a37f3be45844cfb8ec233ea8ddcd9510d13c8e212804108aa3c8a8d5caaf150e281462d8a589f2f37e45464df7942e29446fb8a989e0b0b448a7885099f7002467d876717421d443ab87b91e0a0cbc19d8e8c9e0b002467d875706021d443dc87670ed62c1c5288a83056a2afc5288a83142e43ac7cb4cfb9e0a33ec19c833d235642028dccb390cdd33ee67d91bb19f61e845838f0519f61e848dc833b065e0c048deca8315322ba450b888714d628d47328e32a37300243a891b923771d9c3e351b980121d443d08e3b9c762afa8dbca6919d228ca8daca5f19d228a271dca9914a22c1c5418ae91c76285a8d9c3390ead46c60e091509e6b06ec79a51af899219728d6cc5313f146ae00489b6a35315b453b4ee7959e3b9c55f51a7a13a0c344fd517b865e353289fd14f122544565e28c5aa21f44245414e1189b2244c433835f074a40f41a780991c21316e15d830d18b544263d18750a18b054c0bf509d86060c1c5005099956a28fc55c8987144541be48f87e31f21409e15d8edb19d13fae19c833d21013c1600487569c770ad46cc4dd1950a15c45004d1b899a13143a04cfb80121d425e9ca79143a28e4536904514f500263b08008924b1ebc5ed492389e23c123fcc5f5167233ea271c305063a27f226dcd1b20dd07364928d6680131d9c58380090ff201c40e6867b09b6248c2a5876b08aa153406a8a51146a29ac86a830503aa138a491c00900e2073433d84db21021dac7488a83214638ea3feca191c5628ea3fcc071039a337c00487f903ba42723fcc071218a0732383c557147907360e687070a9a002426d876b0dc200b429e80ab019d1c1e03881cd0012136c38386850ff21d9c84047f983ba00b43b586e08e0f1d9c383409f874a027a383cb070012136c541876b216a2bcc52889cf123232445808977159e1fe455641cd8ece073212ec1551f91073603881cd0d0a136c383854b0ed6115485a8af3160225dc55f825d15591c1e03881cd0d0a136c3b58fea839b409c0e680712132136c3458bd30012)) (q (ReplayFast.packedGroup 6 0x1e7c0088013001e00fc7c78b570a9e4862480c0110026003c48091051212156c6b44ee18cfe3b82968c50519c51e7e968879ea5a7142c24552d18022004c0078d690ace2c8c484510580224412967c7550eae1a043e34b5582c22d5407852cd8986132431749119222243c10152cb92b2033473852c9957e16bc5834fc39f8635da963c6290c624b1609a817ea58713ac2484d658b9e39c46b2878aa583125c37a8698a57f1ef43ac52bd93b21d9c4fa52bb8bca29ac3b38a5c99bf337c0ee52b980be177295bc213069d4ad65468a5f1416316c53b4d6b9ad62c1a7a1cac3159a1694560496d92e602ac4b64d038ada2af228ad203156505460a887670a292abe52a8f4314d114566818515155d35b66b68a68a567357458352b195a62b6c3558ad49a07145468152ad952e16a45434dff9bfe35ea954c35f0ef54a962fc8628a5433a9c5fd80811f7937d61598df4a53f1bbc3b28af8a3d707847b9514393d6450c4c1504993fa3d3e2bb8a5e9c872a645288a6b00ae2c1a3c4c54f0a9605849504783a5521d5c19a92a51c861e242238ea70f0614ec8248fbc8f134aa495285390ba61e248f54e43a54a390c9564df586b637d44784e43a54a1e6c94f8e430a9e11543af842516022bcc57d89771e9d4abe0b08fbc9c8703549548b8b0eae0cd495287af0f621e6c3b18a9915d229445358a83110e31645e28e42a55b1e0c29c52ab98460192954c685254a1ebc3cd8d52a54f15dc53752a5a3d21d443aa867b06760cd4951d29b25463a9e753854ca5474a84824c08102c24122950cfbd01de14ec00b85d708994a7e340929d8f5a1d4294dc53d019e02ac00b897e9dbb3b7456e52998be62b7294bd045157d4a5653581d51eed4a4e0e180649c872a647218a16a52306a435a8ecaa51f19e457981a91779380e42a88af06322afc25f8c33018629ac3a382d7033617cc56e856d15d23ff451a81a915e619e44938b070b52380c29a4c2988ae116458b4511891e124c26e8c290a2103d615988c711a22c7c41e885b1eee07d407a82d2a51b1054231528b91963e0a944c8ef15b62b9c2d08abca50f1f2c1b687e8a50b3af415b86c30c8a21a22a0ccf508861502941c3eb05bd49fe234927ea5032bf45948af685470a8c032527f8c0e152a232c4650915145628b8515158149f63d48b92918306cc0ef8208874f0a1c1d388c098630c8415c8c30a4f723247a581a30e122e9431b8c39189e12dc164837710d21fb46e485b8a4f313842768630964b026c0908b24a4ef49dc223899aa4ef033402f8aad24eb285c29d880d0aee2ba2939c565159d49c628b8adc9bb317cc19d8a51157e0cd453582b3142e0cf454c8add0a2e37645748927160e0dbc619885119162e2c19a8a6b067a0c049388f1d0c6a2bca938ca5105662afc50b80c31532376457487af160e0dbc2d48e5aa4df0954032479786de0a4c3cb83dea4db29fc4f58a4ca4d711540e786708283050c0a082ea842f085c34e4fc1957e3f04579524fa49e2aea26dc4db157149a61868a12a4cf070c32f501580264052932c4f11985498e0df8948a4c31ac435987ec918b004c007801111893cce7998a1e915322a4661525f8ac629ba92ecc911959496e4a389d114e2063452c5259a14628e284cd09914e1136e26d8abc9e3f31fc50e48d391a6325261fcc3f14b116d66d885b51e3d44f63d4913ca4af07540fb4247848e08a292ac45f1631494e14886a90e2d494653d83a514c544a68948a60a49f2aa42178aeea49b25240df8064a497136453852499bc229da923c9210819491642f8f7687fb0ff45814e77937a39dc4dc5243863227aa920d0b1120a23247c6917f15e148fe35a8a4a9f2b2bb456f8a0d14563e544a88a8e988729dc4ff8c4314d923d635a863511e943a665a8be29f5315147d489fa968b1a645a290e8a47b32448414b4d95fe292c1b28a7c8907237c89b42078906081a042cec7169a0212246caf90c6e2bc2137c689008e1232113c26f044d37a60e18de8a4771a8476a514ba2960d5291cc2ff039e2f8a91bcdb11272391a4f7c4fb13dd48d615281bd041948ce0dc865e91770c6c45d4ceb854233aa751cea3120948c65788a4f1e2a28ca90dc4d9151d378652f8ce7151923fe57b8aef0d562c0a45dc36f10a522de0b983e091432bfc90d8a92913b3784522401b8036228445a88b71176227447f8323130d48be18b89f888470dbc211522d94222b8c2b08ac8a457232c5de522993f215845125227941e158456352258aee295a752ca8d1d4a2a22911c561140115262a48982a443158452d521f8aba280a90ec56514b5486e5088a6515c62b2453e9115a22a3e4290cc9090ac223e290bc6811991485619d90f691a7234c78b52138576314a908ca0115122a1450f8c5314a9483e19e8cbe98a7116c0ea831101be016c629504794da29f450e8a7b1502411c51c496d92da25ca859cab321662ae2906c61d0ea147c68f88af0a4172c0463f8a34a41311fc3155207948e0acc53051e7957e46de55690458ae2285a639d04515e51dfe85a8d950efe31cc0945179a0a645e267dc4dd0c6117ce01e85f30bde1dbc67d51378c7a1a6a0e6cb01153229ac5288a3506de0a4c0ea81cca22705f43195107950e2a245428fa3151d3fae12a81ca8be700f43b785f285370a6c89b4ca98d16) (q (ReplayFast.packedGroup 6 0x1eb4397856506bb28344fc835d002227ea951c7ad17b61cba909c72f117e4a7433f868119421eb45ed93068e5f1d74535929d0eba19fc556875d0ec64a74650875f0d024a8c6ca872f159e2a0c9098a16a5474a7465093230eba1d8c33f868125464c62991d04f26254c86510872f8e5e289298fcc5314814c763ae8a16a09f4a7433f85270eba479a6a3c2f905ee413c6a3531b874a312a98bc56514e54c4e3ae8abe917f1d8445f875d1d593a7e5698517156922fe3d6931316e21eb4989929d0cfe22fc5ed929b1d4e03ac07693171acb173c7388d651f663a7a98bd29d0cfe1d746a948bf8f5a4c4c5ed87ad0ec24a7433f868119421d54180930f0e8e2b1454e8a25140e290445f857715854c4e94e867f19421a043b193130ec24c5498b875d26331e2422a92d910c6236465b47898a96153c3c481611f7a14f298bc75d159d4c4e3b0929d0cfe1a043d69313262a4a8c5eb8a40a5474a7433f8ca119724a8a98ac7470e86147454f8a271412314c52e53138eba1d8494e867f19420b14951930ca623296c28e8a5ca61f147454f856514114c36567851d15b94c2e19f8754a6132b145398a41151200445125307954628f45378a2100222a12982cab514e2288c51f8011150d4c0e5218517147d4c06040807f0e1d4bfe4288cd0816302c403c52fd9482289425c8a88a4e30f2420640e995060ad4528403b81d200ea756d271157d3286339929c908309fc138873a826b3f24030813510812fe603f8ca096ab19d45fc472d899a095436486e30dd10dae1e282f706d61b443cc86ff1f1207940bd8193081e42344ef872d0b9a18ba1b5c3c517d60a8479e836b1c7e10242fc86210266187c8958b550dc63ab47a952fb85420f1c2075287945a1aac5154e279c4e2862827c01503c90dae150904e804f009c1b5928705ad315e2e78c56a5f30e3c97bc7b70f154bd610a8d8c9b0336043b38a50a5e317dc236510ba21629ea63dc67b18f50106020848aa4cf1b7c93346d18bfa1b4293ac7b1184936863628da09dcf102c208827305591b462ff800e81933eec5568a83056a191c34880c9146a4bc43508ee70da22c1c1b289cf1232215493a8e0d8166383416852f1a5e24bce3af8b06a5e3285c54183650cbe066c0648a350ea23eec55682b5058a0c7416788570fbe02ec37ec7b90f7a2c046088a9881932a0c9028a6b0dfa197432f84490882066c0df81b500ca01e4064853b0b3e176458392f117d11bf654186470d221a8477386d1160e273c48c891f0fc61bf2978c307142d1bf642a8b071a5e285c5418365056a0c0419a833d05a229ac54c80b31f2214ec4068ae884af1d5c3aa867f0f8d089e39c873b0a06095c113869e8df71bec37e800ea5df05540a982fe89a31bc42688714a5db1f3421487ea9e130d9466c4c4b8576312a5efcbbd17be3c22975cbcd24052f861988be09e2f3c5c54c45a18b422b72973d2e7157e1a143c189271b254ba62f98d7ca5cf149c972c6851bb23422971cd090091373e6e78ad0a5c3342454f52df8b8e17ca96ed0190a76383c96dc0c900f14b6654c8a6b146a33a454152d7a17a0602747c5a51d1e34928b4c7bf22d136d631f8db4a04b0f241e3800e87d70fac81252d59422159c56452c58e6a40ba80cc80d20314aae2fd854d2433054c31551d78cbe19740e1844900c944ee06685d10a753ab612a81c69a6b34d45098ead1575194e3298956877b0ef40075131942e0c54535510594ca0c545084b9f8f622e7a818c3371ae240049554bc5953229ac3af876d160e2a0c6bb8bc51bfd40561bf83bd08193e3e55d85a915b13e163b38ac096ef1e945bb4e23986a24e47114ee194e60aec52d478da54a2e5c2fc85d101da1e3273ac5390a76110c06680649c4b2a5c3ae8a989bbb054c7de4d698f4e17e43cc4ca78f4e17e42a58ca70f31033e2368bfb002e033a680c6751f752e262858b88975f39d40ab4b91a58a18a25c4c5f917124a94318807f25892e2628587690bf20f4c591c54d0c62054c00742d985b21e2a4dfc0d523ad24f628b8f9e92132a643b38a8a92031824303800e91fb00cc01a8f7712f923ee33d875291f313ec2d2907a91cf14745cd48bf8352173c7388539016610945c446258cf235342238d9f1e1e124c3128e12916b28b419a8a6290f31c4c1f3485987a2003a3f9c57114dd1e7e8988ab88c470ce45c6437b87da2c0203ec5d30a7501ee1978a6a80f301f403d8079001d090635a8d2482430b4c167812104820dea157c1a31b9221a206cc251055d00fe0b889e680731bb434f402f8b5232ea00dc2a90d063402009c2b50a3a042406c80b71d6a1fcc42c4011856a3772007cd6900364054007801100261e7c5918909007e00e42b28561117e3b8447c401b803622fc0098011001e2c8c48485651ad1006e388879f0022004c007803f0072441400d874f23fa1e8c818401b8e2244143cf80130022003c6cf91e9116a389448088fb11ce188c00d879f002600440078879005e31ac19989bf11fa3d1c49e401b920223ec38891050f3e367c0098011001e239c45a86231f1e18d48f48e251f0a006c5d788fd1e161bbc3b288c48037004c008800f067e006c1738b9092031d74480879f0ec2004c008800f0ea23e3c01f854f1212183c89d88f90ac235a289dc5cf227614e2882cd692062) (ReplayFast.packedGroup 6 0x29d4529830b052624ec4c089ff1bba29dc120891b123e05be45987e319863b340b74ddda2122e5c2fc87a30a96421c242853d1bba18c2810c2a90f520f145f586db176e054c8104df1878a0f2431883f31f7e4a0a36dc3c506621022363c2a90a161a0c00d87410d8e1b4c36d895912ca45a40be84ed1be21034140800ea65b0ae405f82d29c0b3814326864b03464bb2975cc1923ad4b0632f91d70386033429d85d91fa61dc2412c9cf104a372a95bc17b0c5d469e15d87d10f9a1f6c82d92b69a0b143c26e8d0485371734406861d0c3e0a6a878c71121e11dfe3b9877e99670b146594b458d222d128c6c63523193c2e1ee932c81eb0c4407a44d18c6a1342592c021164937fe31a8f0a9beb149c97549bb860637d208ac2e71bfd03ae31e92c08197173c4dd4079819601e2069c0eb00f102b60568078802f005c08a4015802a034a689c015022903be00a80ee81e300540784ccf999e282a26dca710f3e136a3c7cd130bf21e3c5ed8e069a27344c69a8b57117d344e8d3933f1a260be299fc3d117b9469e0418c99234e153298cd2ad15154b360da8203040a19f4024521f8a0211a42444b9d8ba214ec0988b9c9b8b1b3432b8b031832487c6e285d11c2639a26e2d21f0d9a195c60c8ae7160637144cd521f8d9a195c5818e9b157937662b38a1493b72b745358abf153216a4159830313b5195e06486c50d9a195c6ec8765243e0cf46a688bea43f1f1c8f488be9bb3032433d91090cae37466ec87568caf032433d865718321b140e68dd125364814753876523f2174429d92a11f7a17ec2a54dd1819219ec32b8dd122124cf26e8c0c9039a374486f50a78aca2b0a6e8c0c9039a353e3cb887ba14e2a723cbc561243d13562bb89fc839b19ec7dd41778eda29d2064c1cd0d9a1dac3b286571832046436286a114a203249668abf15ba2c1c2d48aad14a221ec5838775123e1f8c48d88b3160228d44fa89b10c223a4454c931906de353c18b82930f2e13543798dd102ee0f9a966cc19259a4cf63b6874281931dac56e86cd0d4219e499c876d01914ce650b8b07157e16a470e8a990eea0dbc806ce03123107360e687650cae1b34350876d2019073699781cd0eca195c60c86cf0d8a4ce499dc76d21014ce63de85d11d0705f474141cd8d9a1d943628657039a4cde3b68886839b07345835335923220e4642533398ce31fc54253319452353c546532f8cf23eea32bc7650cad4b762e892dca65b3b5c564532b874a407a994c9af1402287c1888a54a64f2bfc5718a7d14222a4c7fb901f15ad3b5e52d8acd14e6289476b8a88a64b06ec0cc5323957a2ac45388a05150e407c559531999862a6232bc76d0cad4b3632a899a8caf1b3436291cd259a195c3ab53098dfa285a966c339065e3a32964c4112612102a8c0d2c915d140365838a83157e285c51a8a51063a030c4f54997932e01dc03c474381922942055c74320020e2c17b8beb07fe09c480286d100ee07ec3cc92cd0eca1c2c7c4918101560b823a1c2f7081209c416e81fb201914ae3a187750a56192a951c5e525462c02984c27320194c160ea830305662a9c1b785a51dda1de456489191d4e2184971c0d51eed4aee2fc854a9ddb116c28e8eeca5471d9c56b529d856618d41828c82a4eb1d9c3d18ad70b4a2b8a92cc2b3035231d25fbcbf7059d276e4ed8c34a3f31e0c8fc48279112224441f87f50f9601445a785e90a4a209a924c685160229449478a34a45f178c901c76f0011450e79889ef8be61d8437091430d0a00b43b3876103ba2ba485a90f50a72167c3ba891b11662bec58089ef1559450e3b085f3216a1d9c3ab830106760cf419a8a5114d60acc9018e8501662c1c3b79142a4071d843b391f89c9716ec2f78b8b1c9547e63a88757067a1f1a87ac76121e9328665089fd146e0c6452a517994be4aec52d4cb396360dbc8bc8cb29243104420481551241423e57d8a5116022bcc73f8a34873304dc12982db0731419e50c8f1b1491414e18b8b1d06de4a4448c504f810205ec2fd8fc89fbb40745c8d27909c22e4212ec25d203904ee5259259143204ec5234dd18ae22ab2584c57114791fce5838abf1ba2285c7ee8b0912322154528836f18660ad43f95035a06a280491789faa06b40d418e8319143d40d651d8323143140767e4813502fd3f762d48adc9ba337445434fb788da137404092c69e431d4479087549f2f3e5c5434dcd8d4a23e2667ca11199e283a681cd0315cd35963d28b708b43168455f4d1d95c62b845228a2920ce297a5ced0350c5922fe79385148417082c45f8019002e342423383350a96153c0b08d1c917f1e0c33d892708a21e0c33d89272405082e45f867b124e082c686879b15d1082e33d89270f0649d410581cf16d21d8c52f8a45056632848fc8b9d2491082e3c185f324ea19ec493876304162da445f8d1723f22acc56888510a2e322c31e8dcc84171cbc19a8d090092082c80e82731c7e3edc03c4ca1a0a6427451d4b69a3a60cec97148bf8f063c9c3d6d1e90f364b9a24bc4971fb91cbe3d6872f16e21cbc3d68bdb0ec61eb4397908f0eba413c45f929d0cfe1a0465093052536109475380eb01da1d7c6b28af31b2a2da4909c0bb14392da65b481a914a12da654c8a5116d22a0a847c7632426423c650929d0d0222fc90992a32612)))) (q (q (ReplayFast.packedGroup 6 0x15c48ce4b5b93562f6c3dc8b5a97670cbc94d443b8d4226ac2f98b5b08762d8a5adcd7523e91afe5d991931f42449c3b98ba911fe37d44d587bb1b2a306c35f86a11a1e2dc4943910f1ada0754159913f23521d44870929b008600b475392b101aa3ddc5fa885f03522f544348db5133a278469d852516b544fe5d98f9d23252ece3b98ba9176623fa7d0c9ab0ee62ea465c88fe9f3b15948704df59f3a1dcc5d488ff233a26ac3dd8df49f3b1dcc5d488ff1e0646743b98ba911fe17cc95885170b52365489392b30ed2143489f8be49abb32e494d4ba9975247d42bc90e0975326ac3508ba925ba142c7ce8d5c975343847d087731aba43844d587bf0d42142c9a1910f0e9a24145d28ba9054e4d025d4cf3d0f7e2cdc007817b1752411a9a1c7bf055231429a0d317267f15cc8ce5317901a3b0a96ed2a7232531462858c50a54f15ec8704d3d8b5a34f27d0c57b23253a6674c880c9de3003c59bc503166d2eee19b82a9078a146461b908705ee05ec81146bf8d7e1ac45754b378f522cda2f0d0310a320cc45cc807701da034c007846b087a2eea1f4d03107d204e42f04e9f8e7635043874d758aee43825d9cf6b135522ae4d587731b2a43846ba919d0be64ac474f85a91e06449c0618bb3240e322c45585351f421094687850b008e3bc25d9cbb31aeb1dcc95989ab1d2243846ba8ff52212464c2b28ac50bf2152c94d92a11d124a0e2e6853a976726ac1998bb31f4149c67fa92b2a41f1da428651f5a3ea2b7a900c6b30d5630828fac6ab15c146a656386ab1589467655b86ab1569464e55286ab154544461e083c3001d443e888928721c20c8c831910f1ada44448709287065223fc88190b4a24f48045235111a21e35b485a8a33142a0c741918329149e2a5c47f87bb17b5443e8878a3306222852887d2870622438650786ab141942463df9001081610240be82a700c9421e3688798986f1eac61b504782f649c27ced12b0da13e6e1528c509ecf13242264f23831206b2621c63511922e944348bbd05921dda608cbf7033611da5e9c65f23ae070c0dd92dc8a430eb40b583e481e3057c078450f89863412286c52114e227fc8d4850f0a1a19e4887479d83363042286ca6f0a1a1486287879d0a423a441998c4296af19e45f842b1844209640cc8271056114865ab85210f462a0a290c5210a1e1e745ab8f1f14fa2f6c5e98a829e3f19cc5b14b5796ae3d9a766c0d31d4d2d5e290850f1b3e111c33c80470926123c26e84c70e622fc2263c4c717e11e76287879d16ae3b347b38d4d088e19e478785109d9b1e7453e8521143a3b34536829314a60c2c5ab81d50a1e189453789ff0086321441a8b5d210629ec3b28bc49d9b2d5c781850f16ae0ce4621cd4d1ecd2d5e5418521143a294c51c83050f3a29f43b38a7516ae1e6c3d287a3150229b453b860305262dfc48f87e318852f4e3b28a7b0dde1d748234b578a1e367c5378521143a294c51c83050f3a29f40ea89ff0aca29cc94d8ea70eca035453d919d1eed1e76287867316ad14863ce833b14722f4c539878315020cf4301850f0cf61d442908d1713fe0c0454187670f4629d453b85a517ee066c23b92a697a727fc287867b0ac2443c53b4b5795062d8c7cd479d9a5e143a290d2050a1f2a0c290850f066a3ff45ab8f668a1f14845418bd30a1e1e846728f208a1f2f4c5368521150629e44ff850f0f461e6c53b879d14722efc953450f97a629b4290850f14f23b343c1879d0eaa0cec51c4ecd8a4247a48484bd38a42483c5414521950629e450e852114ee27fc3ae8a8117a629b47488f0314a628e488881d501ea1d941228a7a97a729e42878a830a4229dc3ae8a8113fe2d5c18087a3143a0f743b28a7b17a61aac53e80911fea28e4537832f14a6159453985f9172e152c1e980d508aa2fec77f85391226167c8934ca98b3e3a82290ca831f3a18447b389ff14fa32a45368a79143a2a0c3b38a750a1e0c8c78f879b0a422a0452982411f3207547664f1f995229f45418f230ea93b365ef891b034e459c2b08ecd14e532a653c8a1d15061e944ff8f9d14fa32a45378f1f17ae2a0451c91110ebe29ec6b287e514a6075407a4ca995063e743d2847319513e763088f9b9fea3d9a6ffc50317f5143e541850f0eba2a046ff8f1f8f4a2f5c6b287591ed63e726ffc5f314ea29c43ae8a810b52143c53c8f1f1bfe1d543d08a7d1f3240cc48d88b3177e421c8c94f1f8a1e3c7c53b87a30ea22f343428a7d1e471d945e94f1fa1c229c26ffca6d14723fd43ce4bd394da29ec3778a790d4628745e98dff065e294a286c50d14e1143e5388a6f0a1b15c44ff44df8a1e020426f850c8f3b29f43238a811f322a0c1b78b1d20a6465c48c891b123e28744658855192222cc3f1879d18f229dc35c836f058a24ec4e2898113fe0c646a28eb51ffa294c68b83ad1a7613447028b1498f31e8c8f4479d8c8e2a047cc8a7d163a24644658f8d084a0b145378c7914e227fc94d93168a4329e453e81ed05264a0c2908a390f3a2a047cc8f1f19fe23b41ac88cb17862ef446b819b18d229fa3cec79d0f3629dc8168a7e8a4329f414981ed14f218d418b8f9b0a423e64540879d0f3629dc53f868911ae241448588c911661f7c46c864f0e3a47d40fc8f230cd14a0e53e90878dde1d9453d4ecd8ece) (q (ReplayFast.packedGroup 6 0x180622d85652359116651b8a3d13f64c7c50c409f825218d40ce910906ba1da4286809f146e28f451d84590d0228648ba845508b64aec5204459833a28f41ae87a30ed227ec12e85f90c09027e0948635033a1e8c3aa830122120d7417887690a1a1d9c383868104ba17e404f875d26224c3c5608ac9140e2a2454e89d513222b34291835b0d6a2c7448c89831966232c06081a318ba384204fc50d224a180431a8fb10f461d5418083a5013e2a745988a02813f18d43d18755060222ac22c845b08ae27544a5881f10d24c6c435885f013d22ae1d2835b0c6a1e8c3aa8301115627544a58e0912ae2d363ae8acc91570e9440f8b3112322c743ae8a1484bb1e64754825c8e0f1e8c3aa835d067d06763ae876518f2442433f87a30eaa0c041ae82f10ed2143409487671b2a42d40098707033a28dc5258a4120ce37749814707943628bc5168a250bf215343cc80d50746152c22a8fc6833b1da40d488250c9a17e4468879910b60e8c2a6854b059e2d8406a8455169a2be47e38a68802731e4884867f0f461d54180850d02521d9c383819d216a365428e8c8b103e207476288c7106a238446c80250c9a39dc0d490dd13f2286c5178a2d06ca2cc43778b2901d6004c1d892548e0f290c51b8a4b0a3a419a280d0b51b2a1c1a1aec2f10f461da428681290ece1d943ae8d9522121d545b88301066a14041e787990bf21aac1ae867f216a1c1e383813b8276293a383c7070a3a06760ce8a268e0f1c1c64588c71226193464e90dd163a287a383ca93002228ba1aec50d16e20cd43558d951fc60d7438346ab958e2b3435592fc86bb14741ae470795164ac46158a2686bb2dc4286835d0aca4c1a280c6d1210e0f4400792c70a061402178c7691a2e1d743a381290f461d943b4850d056a2924527875516e21aac19a89fb02762f3498382f1079e35a42b292fc85e3292452786ab0da2421c1e882f11f4a153428192fd0c5218c438385d102fd04ee51d8d49027520965668ac91fe62b1a0cecadb15ae3fcc56a41298f461d9c569819d148e04a4412876511561da43cc850d0bf20ad456287551aca1474180833d141a298451580df2376075492248ab82521e8c3aa833d14563594530819d240e1bb43b2876715a6291c3b4875d0a1a2bc4455836518f938160bd800e98fb2bac6ca8c9511aa2e9446f88f70efa160434c4825825216641e386d10792003c3d191090eaa0cf41f985018a021a2a2ccc3c70792003c368850307e632fa094c19d148e1e8c54788250eca2bac3b4850d02520e8c1e783d10da2003c3ae8af10eaa0cd4515859915da204628192c68b33410c85b4129951e067452388250ed214341ad87a30eca04a404190870dfe1d7457690b50eaa0cd42cc4129951e067452388250ed214341ad87a30eca31f43cc875d0bf22b143aa8335141a04a45e6881098fb1bb40ce8a47104a1da428682b50f461d94547876715a61d743aa8af1066a10ec5158e2b15da1c045e6800f1b2a2a8c5ad88e7158920960ce88250f463c82412c8250eba2bc2412c19d151e43243b491290ed214340ce8a4714c21d9c56987651049255e1819237189621a440f8c8b03b2075c43e886b12322144478834f16360b4408e82190d7631f2412c30315da48dc4ab899d13c22bac21d8d950dde2d14412903d0932125497a419d8f463c0c5ed8755151e298419d8a2b0eba2bc40ce8aed0eca2bac21d91da833b1e8c5ed8a0d1e062f345518565033a2b12654c6a51df930f654d8ab1211228fc15a88e697eb1a947ba4b118c7a2aba271c4e313f60c4451b42ad82f6102c207838b05592abe8728aa48e0f1c1c51f48118aca2a8a1ebc1d526350a1e7708f1b14b5085e3d187990e02292c51b87691a2e1d943b38a4300fe020c88481350d0a419c981851d1bba290209ac7a30eaa442434581351f920cf40bf41d3a20604fe21d8a61027e074c6878a1a83a729ac3dd876919721d542868d17146e0c04784413f94c2298c4fe843b1cbe085c09f8f4f14ae3fd4535413f827e286a0ceccc91fea1ee43b48b970bf20f4c2a5846d23460f5c0a985951ad104fe3dc830114aa18dc4fe897d126e27043b98b630cfe295c021921d03a609844088a6b0ece1da45cb85f914ba14341e98aaf01aa152c5fa84d908da31c429e891b234610b405988e3048604fc07e80eb0339074e52a81d3050e07dc41b826191922e943258ca90ee9085e72f830114aa27f44be89371382298c5308711087607b4340833b146e085c5b18a5e842f0dbc31b817516222c6c48c891b123e232c42a8ecb11c61f8c3258fd1034635144f383e71092212c130883f0f96381420b8c3d042d397e4fe8e5f14ae1d543dc8f4e9357159452b443b8876464c4d587731eee49c447f4f9da5861c3a7bbd0e1267e43843b992b30876464c35f89ab0af2159c8fa91a90a161e9c3c68b8896b717ec7c3443b8ee610ec95388fe84d719b4135866888771afc4d5877316b610ec79087a1256510ee4d591e308753d267a487789beb167c6bac53b0a724a8475392af0a9510ee87092870ee62d6c6b686bf20c60c3421d92b11f3a46a46ca92b30ed214341d29175203e115495d91f4983700ac0fa4b5b8d7e3e748d4847316b626ac3b990e10aee47d43dc8bf50bf24aca5fac54b083a3eda5adcb5b1f3a46a423990e12536) (ReplayFast.packedGroup 6 0xaf4614444f96722cba13ac56d142106e60dc839b0ee2306415841cb88aa034c6508b07153229445808c350396246492e8afa839730643b6850d0736221c7f28be9041e066c34f825909d638020e4c0d90392072c30e85cd0ba215342a58e931d0e14f20e5c0d90a7214ec0e5841d089a01844f98d9b1d4d072e06c853b0a72106c0e487af0f7a04a42a5854f080617dc2fd806100be003c7de86eb089a00640e582750eae0cd4528842f960e2a645798b0120a628d213ac0b300921d3c3458f8b03c2080c5288a170a1a244413a869f216a2c1c9218a98839307242a5854f0bf610bc1eb8fbd250510be87e875088073db44f9907487e314e429d8fb30c66414468241c98eaa1d4474581c925424a6c06cc0d90ea240fc3aa43d78a96153c2fd81dd9f7a468c226853c81b344ec02480d90a96153c2fb85fb0c3a40e4007853b1f7a0cbc5fe868b03c2406c1398203037a06cc032843d01a503663d78f03025203645fe8b8b1d1a1db40948bfd0f5e2e2c78191dc81b301243a783d7207214f429c880d01b22d6c3458c2322be07840ef910081b307742e68fb9101a1ebc094874f1e0601247df808100fe1a2c50b846d242a06f400c850d03d6080c14283f10e1a0364487869e87e329ac85a8b0715320c347e143d79d1210742e684c325e20a72178c129155a4c2451a429da2763c0c2a690c50c550a1e5838af31f822b7431a85a9185d097649c8968832f04a4746876d23b904ee2d687ec82531e8c0098f1f221219e40cb82170252359478187690eca1d741ee87550cf61d9c09d413f958e3f643fc413b827604fc7ec8ac6842f17e42a58cfb1f91065e3b481290eca004c6b2875d1e060f74884867b0cf21e8c3aa8f1f0ece0fc40bd81970f321bb409d854b0a9a13ac302413b9a2e04ec57c8aab159a28cc5348a150c7a314a09dcd170a1a04fc5608ac71592289452085f50d4a0d9446a813b050e237c2c08d5a827f448c68b813e832f1e8c009875502520fec201817d1aca3c0c3b48d170eca1d741ee91090cf619e478f87670bf2187c8369125032e406429c86550cb209641078217027f2abc377813e842f2b1c5128a5b0c7a3f6435290592105065e892815121a6432c5638287144904fe31e93151736288478d8da6827718f4352877d1232324440f93150be904a63b28013221219e43d18f1f025217e43b4813b04ba1c2c7ee413b8bf2004c88486790f463c7c5ad854b203a137496341298026442433c8fb10026442433d86792642004c884867b0f463c7c0948ac715923f641498b4d223a29043e28bdb239e23b2094c013221219e43d18f1f027604a4553813f0eba2aaa09fc6ef0526447451e87c517b623b491e8a56825304ec00991090cf23c7c094850d0ec641b409691248253116c094813b0026442433c87a31e3e1d9c8ba813f0eba41b209fc45b027e04b45258bdb14c904b60968c08827f0ad409f911d15ad04fe28e8e09224504ee00991090cf22aba094c013221219e409441358de64712094c63d16222b1a04fc065101a18a42618538802704d43d1875506760c048848bdb1e06004c10b809f0dda04a43b3868b0e5e1c0437c87290da23654314859f0ed214348bb843b02760f5c09f413ba20e0d7c3be8919119621843258113085e46aa09ac013042e027c37681290f461d9c3b487650eba1e54884850d026a1c0437f86810e421ca4395800f0c5218c40bd8f2107361aac97781e5032e064c12c880d202630f421d8fa320b904d63d187552212027c3ca876500261a2c385833d172204d2009c21702521e8c09d8f030ed21d943ac850d0eaa2f346b283011a2e1d740098a41104a289209dc217013e1bb409487a30ece1d943b4875d0eaa2f3463c850d0602365409d8bdb05e22a5c534829d146504ee3558501056a04ea10bc5f90d7e3eac35f8c7922121e8c04f844f0eaa0c042fc86ed0252116400782810e0a1d746ca8769216a152c2868455090a18a42cf92c71e0635946ee82170e0e22ac86e8a33142a165c55e48ab86ca1df48f789188e0f286c5348a631fe6299235fc7a3013e442422785f90a9613ac09a84598eca1c2a227c5f90e021bfc3948b22813f1e8c3b4809f1e062f6c22784590bf21e642a5825d07a646942a64605a34611b222cc7a3013e2f6c22c8a5b13fa113c4d54459889e027c3d1875506760c048848bdb1e061da4094876707af143415d86350d16484439783a522ee18141af83a50c6a0aec0ea8b2f07ae217c4319315119220ac3ef8ac1153a27544c88a0718ba0d4429185250086041460d444f8f461da404f8f0317b644243aa833b179a113c094830105e21162302ca2713f228942ccc51d166111663ae8a3315fe29a43b28e3b03aa2be45ca8862889f1e8c2fc87990a961534242815f258d0bc63b3850d05e23fdc3b2844f074a425a227ca1f151629545448a910a3a43e2178c2f1143e2a2c52a8a8903aa147431a8c4a85e31dcc78582f106ba2b5c5328a2f0a3a18d41eb435d8d6a1362178c35f1232247c43087e323f60f7c1498a1b18da27e20cec7651b29027e0ce87a30eaa0c04884835d05e21da428681290ece18d404f833d0d161cbc2cc87651ad211643008a5714ba296c5348a631ada074c599844e8c0318045128acd0d7e3d1a300c635262a207464588d910a21804510897b1555))) (q (ReplayFast.packedGroup 6 0xb417887af1b3e173c3a8849b1e0239c429c865508921e2c09b84df02ad126e013802d05e21ebc3a8867b146a1d8c6cf8aad15f62c041bd8a170aca065a178c027157e00b457d8b01160e0bc452890b715323a443de8a6b1b3e1d441598cdf0cf628d44f1908303aa0c1498688db253621946988ea685e347340168027157e18945808b071e062a6493b8afb0d4a053c51a91dd18fe2ff45ed88ed19be20e4178901903361dc41c28c68805b009c55f8411005a354c147cd9f1a9a1f1c19e8047090900b657d8b01004e104458386a515d22afc4fa896b029e2bcc370824118722b742cf85b30b6227bc51a8539084a00b46aa88c711922d0c4758b4716920a3c3e2871518fe1fc402884f51532211444f849b000a2d3c1a191b321a910465748a171aa22afc0a78b0115f6285c3d88a350822363c02388ab14a2065c2428c73153122ae5808a3515d22bec0a787630c462a641f6832302ea2ff433c8af30d461c5c76888ed06b2232c6658c688f634b9c3c1875ba4e62ab2208c2850ec22b7457d8b0103da0a4c54c8411032e147478088aa832f285c528831d0f622afc56787511e0229ac84188d511b64a744328af3252a367c0cb80d51d4d10463d88339071e102420881550eb60602455ca6b15f62c044558a3492131d8c1bd4027804e1632455d0f90ec61432412c32f146a18dc58086a3153231fc47688cb21ce19322c6cdd715d1072e57486790b19009e29381cb21ea2c1c56e8ead124e009c33c91b6804f2bcc8db814f16021fe44128a5115f61a8c54c89f512d626c43428a35193a0c5c0d488c711a2285c5a1885b01863cfc9968499092a009a412c763208a2ab4342892507d901ee28682bb00f603a23fccba10f5e1fe47818e910eaa2944535833d0566423a3fcc67b1e063a444f147a38c7a32547488a6a83972bec58086a50a4e1dd42d49298829f072c4bb814f0dd601045b6414f829e072c3b48976829f072c3778a0f12ee04a44d987f90aee2a940208ced029e35245df8bfd2215053e0e586ef141e1fe428689770ece04a43d189b3029e15dc5528ad50632388c80f8a2d1ffa49423fcc1cb12ee01044db47a38dde357a3c9cc35216e357a0e5c04116021d9c5b68aff0f262ddc3ab876903951e4e0208b0116da1d9c0948a11136e1da43c9475386721d4a3c9ca6515260c34993472b979e32120a7ca930dde2a42020c0410dcd037606e814e80831d74020470d8f362f6a383caeb0dde2bb2382ca8b0b4a2a5a020c0410e0a1c1c38686ef141d1c364bb81290aee26ca383c6ef15491c160208a1116022a9c094857715c5186694d85391336066c63490cd0bb9072e0e5832f1495010633c86851b2a1bac85a804115da2bd45808a2f008e1bdc37a876702522b5c3828a6503aa18643b4850d1e8e31ac525461995c6169450889e9134a11cc549877502ea246448e88cb19221e4c325856117c6109422a841508c6122c44c84f10fb217a430c470580822c040948ae30dd61d9c56b85a50d0a28bc33c8af514222bb485a8d6515261dd404881750646246448f8a4b1196204c3f1832f1e96066c17082dd01660d644a883e103e20e8c7ab80fc808319e485a86eb1b2a1a143778afb15d628b43b3812915aa26cc1208919123e232c3f1864d193a066c52480411aca31a41ac8685145a2a441498951141d01063428a2d0cf22bac3b38ad5048224644658c9d1492246c4598c91107204a46af8d95185e109453181d50cda11546358a910616330c14981f709e20102375caff0dde2be2373c977160112fe1b284be8d7f160c1aa46ab86ea2f2c764462b8bee003a302cba5195d072e508850d056a2a4c580812915c6366455c82c50ee60c0456b93270b4a0cd45f48159033611dc72940138ee6072c0098e0f1b3614ea0e5c1cb088e3a9a0e5c54d0a72266c0cb920d0bba018c2668940832f19e494d4013802614f44cd8f6d1b35004e2cf844101a63c740e5801315222a4c8508604802719ec0098ca1088e1dcc61a836f1232246c48f8c9111661f8c31581970f8e3d5483487690d4a41dc37790f08c5729945808a2f15ea2b5c094930521dd072e22080d31e3a112425484470b3e1dcc0e585dd0f8e1b9c65087690cbe14340cd8be91139181633d91ca839711042cf8129101a174490681cb0a9517d62b38a008bb30b840e18bb105bd098e38a871f0472098c3e745978bca2422290c0c700064702263c5eb0bda1f6a242c4470cf2124c24784dd098d0e5e1cb83958ba60e5424243978a422eac06683971ddd148629c853b14020334224844719ea0194542878b0386499c16e874f0af62a52242c5d30386121417145018882198a242c5d3038617645d585370cc505be03186dd1f01004e50c8013149a28dc0b790b088b3159c520416f92062c7c51d8ce914721da45284013867e004c0b78d4d147905be4fd816f0ae228fa009c16f147e27ec584833f13f628dc51d91ed002628620b7ca19146e0cfc4fd8a3b23da11642428013948e075449989790eae1d5433f8a4b052629443b380130f36290c5228a4f04822f7c35a891b123e069c8b3816e890b28dc50c8a3b23da0cfc22c87570eaa1a2c3d08a5088b307544fd89bd126625e46a68a3d00861594520929b0eae3a9c33980d514960a4c64288350fbe2c7c77f888105de0bb429083ab057e) (q (ReplayFast.packedGroup 6 0xa72178c0191cc21db4866420f8372065c579820f050e072c93b8bd320321d3c0e185d905b3198c2208078850f1c44009819701922bca107c7110026065c57980c90e22004c0cb8af30ebe2c1c0dc87bd1532294451a831701b22ab450b820f0cc6066c37e883700aa1db4286420f942e1c44009876d01b22ab410780d9155a06e43de87110026065c579875f08823a3476692728373036455681b9043349cc50b41b9832e2bcc0e5871100261d7c58380d9146a1d5418081b914d608640ea8f03209e294494d82b31d4e1db406a8fbd0a1a0bb429d83650c0a217a0dcc75119be1d543af8e9117662f6c3b68b5b0882112476683f1173a06e44064219946a29ac0ea875506021c440098a9905262f12107c571157d072e06c91e6832f1c4400992f30c8e1dcc06c8711032e072406c8ee8832f2afc2f98286820305ec80a40d9832e03643dc87af0f7a26c44b589f5146a18442398af3160e2a6458080130d221db414986b50c6a14341af84d91c56465c48c891b12261bc446588b310ce2ef471a864b0e3e068425980451146229441f87f50fd608641d4810106a506662e6815681b3036452887510cfe004c3af8bdb0eda3c0c74640d9832e1d4433f807b0ea219fc009875f1d2229ac580819715e628d4583855501b1065e33c87510f5e1ef43dc8b071532004c0648b570be62afc56e85a9032e1db474641978cf22ff45288a1706de403461a40d9960e0b1400983f7019219e46cf8bf10cbe1ef42f9819b13b50216397875f002501ee009875f085d009e013859f1c25009e1b783031821004e5808afb004e2464465802d14a2004c03d8aad25ce28d43f28af30cf2249c06c407b95f6009c48c802d14a22c0403d8a3508e6004c48d88b3192221540a78c0921062b3c535808515323c5c57487af0ec614340748b5b142e0d6c6198abf0b9e0fc2042c07b146a2c04013891919222bec8418a6b1812232c0168a510fca2bcc0098b791d22072c0cb407b810a004c0168a51004e24644658afb16022bcc94b86a31cf201ec20840858026009c48c8c9115f62c0410582f08027009c48c8c9115f62c040098acf181202140168a51004e24644658afb16022ab40cc92bf0f7a28d46cf87e515e506665568199005a2944583802712322a641b781a79c06285a0ccc013159e02140168a51160e2bec58086a5004e246442a88cb03322ab40d38a9906de083c7fe8a6b056631bc1818983033602cc74284771dba18dc579420f960e2c041bd81a7a57e1ef451a928f0ea106660098acf004e24646488afb18122c02009c02d034e021457d80271232232c42a82d9142e29440a78c9103920fb454c8319160e0dbc58086a51236238c430929b226e3a9c60f820f01aa19ec7259205002629ac0da81990566348a1f6c7bd184a1e8c51a42d9960e0b649248ba085b32c045288b07142e1a9454c836f06320b647fe8a6b1c8631bc059819b0a7a11dc2128f8d15e50b6654c8b0705b22c021bdca9905b3447451a41a7810a2bec0168027123217cc56e9297155a2c0458386a514a2232c50b81a715e61f9451a92bf15320dbc70141a794a2367c6a6933925ca1ef419f408595f62c045838027123622cc574808519ee2ab2042c02d14a2009c4898afb010a28d4342911923f23ff41478a6b15e627bc1598637261a322a05ec71b14d502160168a5115f62c0401389191922232c3f28af3010a1f1c6cf4085960238748418a6a805b009c48988291236238c4598919119627d44b589b115f62c040a7802d146a0b6457986a316923cfc1bd8b0709363d2c6ac819b0342069c20b84ad1a9614341098f0315d216343e2871509ea02f42938085104e3b1a05ecae9160e18dc35189f512d626c455f9181017a17cc56e8ead0bd230b21bdc37b029e2bec16c8af3005a10442938623104a242216cc02d146a009c48d88b31232324457d8b01029e0fb455682d90b6216cc57481cb173e3c5a2d9c2d90a4e053c57d80271232324448d88b3005a28d41f68aad0b621d84756883916021fe454c8909142e0cbc3ce89de8b632c0458386a509361e8c2c6c58d16010b66580802d146a0fb45568027123622cc57d814f05b22c1c352849b1e0616366338ae889372c0463f8a9885b32afc93b841117561ebc2e78e7105b21d521f6c679005a28d4013891919222bec580908317fa29aa016d1cd00590bc66048ace805b0cec013891911962bec580814f15e627bc3518add005a34245568e79157e1e0c0e48b0711f22ba2016cafb004e2c0448c8c91005903662c68410805b2b3c6048bbf1559009e24d82f107da2c1c57d8af30c6e009c55f802d029e3c0c2d88bbf06762ab406c8e41159e235460345b187da2c1c54c8b0105e22bec699837115e61a8c3ba8125093618dc0168611004e27d44b589b1029e28d490588ed11d6232c46f8e411e9612dc5a3832f03421fa42dc84990b0229ac3e582bf103d126e17883ed160e2bec5798b01005a294485b8a991d221ef45358a17060e1d5419e8a351fe60fda1f6cafb16020bc457986a3004e2afc01683ed14a201ee3d785cf0eaa1d8c180807b0a1a39c429c80b3084a3554468885b05a20b4c1ad81a915320cf451a43ed805a0dee3d78bdb1e061d8c580875506760fb2178c02d05e21ebc3b18d9f09362f6c02491d31e060dea24dc027157e) (ReplayFast.packedGroup 6 0xfb4038849b974a273c247c765087510be11f902b03150fb61f68071174a0d943b98af3004e273c05086b51e622c021f6c0710ece2bcc01e8bd511920d9415a85f30c6a14e464d83ec80e32e940389205004e1d9c094842f0ce6123c5718e5515ad123e0388ba506ca4814013877902521d9c247442f97aa2e94217407197aa2e94038842f8eae0c044e78e9516c101c65d283650ce619ec01380710ef204a42179275091f34cc3b28d5e885f10bc1628f1c89172cbc0ea91b8885f2f541b282b51186009c65f830105a202cc0948767174a1dcc3bc84178b3e14ec9444411858a138c50d830713f10fde036810a87e3394c50843ed8eae14ec1ebc3011a51083e5d2820f13da27d495e81291caa27721d9c9f5025227721bdc84322890bc6643877885cb02cc16a819b19990ac65ea88bc841f38c42cf820f064226d2107c20f13a22f54755420f974a2f9429385a913b207742f989ec83bb15cc4da418b8c92062a0cfc215033d023e2cf8cb0807b1d9c01e808f0be61d9c2dd8ae90e5e2c1c0ee80270b3e343c54c820f06020cec50b8a5102ea0dbc3b788871e910a3e21c8f6d0a79083e3b38f69004d07763b3802722361d9c01e808f804e1dac4f7403d8ece083c01e9205004d00f689c8767160a00f4583876f15060a3c52883650ece00f458381dd011d0a3e3b3803d150616f43068b05160e083c0ee859f038642345b78a98841f1d9c038820f007a2c1a038c76700e20a3c01342579782182a107c2570ece0ac4107876703ba167c5828e630e9a183448281bf174a331466642b18ece2c040ee859f004e2c143a68905174a182c3e942578ece0ac458282e514a2477c12b42e58ece0ac41728b0485631d9c01382b10be50b9617282c50ece0bc41bd8abf05621dbc840437b8ece0b9482f82f18ece18342dd87bf054e1b5c55f87410a1615ba172c76703ba167c54c836f05ca17cc65d8b0485cb1d9c53585c705622524013819b0e322c12158cfd30b8e498a147c67b00e107763b3828f0ed60774582801325be1b8a12bc60d1fa641e20eec76704ae0774528428f8ece095c5288287199a06fc7e985f303ba2c12143c027146a0c7c582425786021d9c158828f038607042e4802700e2095c1438053235d0a3e14782e485631d9c1588b05239a009a158c1390e960ac40e18065099a1324038865c85630c0416e828f80a63332143c2571e6e014c8008fc51999095e18082de83bb1d9c23d403d8ece16fc2e28ae9157e00f46ed41cb8a7214f44cd804700f2019423381dc834f1e2c77a80cd175503264498432814b18ec1608c8a814335ac87d409194222a4c5328c5b159101ee56a85a9156d00b628284450925009e06481cb005a009c00991190cf20a3c3668bf0804f072c0168679004e294412b84471a9a49dc78786e3092633742839292804f072c0138f6b1531009e3978b07005a072c064836f004e460461a81a71231009e3978b0700f629ac159802680f735342238d9f0cf23ffc249873116ad00b60648a35005a29440508a9900f61cbc99d8b0715e64acc048407b814200b403d8a508143072c7b5801325e6072c0168a511ed6004c5808a3515e606a40648ae9010a1dac56e4085814a0902016c0a1153203245748a35010a29ac1858a17005a4b648de888710c22c1c43f872f1fde2c02016c2570192072c0428a6b146a075402387630eda00b43b78d6a805b2c1c5798635005a10ec651867f04c2109446a8b0d091d095e0649118810b0cbc05081cb0192021412b40a1850e02820eec4c50915028605080c903962bcc3118f6b008e2c04009876b160e1ad431a8ae915ba35ac1208c2f1f3e24642128ead192214e44cd866d0bba11542628ce28143032457481cb15e60ac43118f6b142e2c0458386b500260f7431a8473050e028446a8ba504c207743ba42878396188c5838f6b16022f5c57980c915d228d40e781d514d60a1c67c8add18d209040cd80a5a4562462050c54315e618d451a866d1ec6135c379876b160e18d457489f512d626c456e8d6b048230bc48c891d082a232c2318bbd112a22640d087cd10ee1f6416180a501420afc1d9816d0bd2200a158cacf0192363a14ecf7d12d90a1e0e58f6b041f1dac00941dd8be616820e5caad019218520dcc3651cb5065e2a5854f02c2077206cd29d11a9032651a80d9155a0324580872f0f722c1c0e5819717b629ac50b927319723c7c54c913b15e618d40cc83d708aa32dc8ba88d50a1a1db421d8260833314240cc419781b22ab410c8a3514a2032458081cb16c619cc57981a90e5e2c1c3dc80d9155a1d541808a172536010c2128cdb16f6075446888cd14d6216c48d8e9112f62a64286836f0eda0b5c21d80b3190e1df2064c71100261db4143871100261d7c06481b90f7a03642f987f281931c44009819715e61d7c58381b90f7a2a641438a5106de28d418b820f0526032414e819b03261db40748e8d0e862f643a789c6853b1c44009876d041e06e43de819715e61c44009865f0ebe3a34143839b01d214343a78b07153229441b78a35062e036455682b1101a14ec7068a1710ae2f5402187df10fa32147608d9c850f083c0dc87bd0e22004c0cb8af30ebe036455682870376197c331874f20120b7409b82f1089214dc3b69019142e3a34110932503c615945678d05126a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33440c5852d013a063c07c80c6831f2e941b28779139e12ec000820f10161f5c75f8af283172f5415a836505aa2e943bc8123139e12ec0108cd100e2083c434818b064202dc4d48aef0c7243620c5c2b5174a273c21d869117aa0d9416a800115e62e941b287790246273c25d8021041e20ac15a8ebf1d7a1f5c3f888191016211429091450b52063a08dc0f706ca2f54668807107ae2bf207bc20f10562f545d28365056a273c3bc8d33129a12ec07b8527023616b40c58cd105aa00843eb87f11016211407c85208317046c4158ba506ca0004699894d0ef2273c25d820f0b5a008c3f888450b42160c41880f70b3e2f5415a8869031607b41438de2823703dc2938ba506ca00043bc89cf097625341078bd5058a0b941578023023607b418f80bb1a7218442dc411b85ca0abc5d289cf0d6a0d943bc894d1a6620ac08d42e5974a01c44e786a10d6a0d943bc859f01ee149c5ea82b515b22bbc1728e1481ef01c407b8001160903de07b800107922afa08dc3610236436c2d081871876210a1b0c023174a273c35a83650ef212ec4a68d33041e20ac15a87d70fe210bc40c8831108a21a40d785a1014e0d821e4c2af00462e944e786b506ca1de425d894d1a66083c4158bd5056a3ae42da87f1102a20fc41885a1031e0b4418f81af00060d860c3914c831f2e9475c83650ef2273c41582b50a5a02fc434810b0292063a157cba506ca00043bc89cf09762534699820f10562f5415a8cd105aa0c8401081230fae1fc43f6880b108a148429680bf10d226c44a2418f9b96300c1fb818e81ef2e941b280011e4a2afa03dcba506ca1de42d689cf0976083c41582b5082e126a000c20f10562f545d283650ee60ad43b3800100f6273c3bc84bb07920c6c5b98b6105a234e411f87d70fe22064418884501ee4c641578d330b420264256810b1e4a160c4c68869031618fc1b044ad80da0ea4158ce971b950abe56b8f25157103de5ea82b5174a0154000807b07920c6c5b983650ef234e410789cf09762d8411f805111ca1fb430885270b7203dc4d28a9305620abc36140f7974a0d9403d877917aa01541e4831b1a72083c15a8b73139e12ec5b0823f0c22149c2dc87f1108a20c43eb880b05a202cc4158d330d6a14842d0858310d215ec07b818b095a3d6c3a645a186ca0ad41a890db04ce3a5a256ce59151d0c6e18d83211401126e217886887932e94000877300e20b141a18765207501ee038800100f601545d28365056a126c2d883c889372bf43d587670bf21d9457b86a50efa167c7c7854b254a14e423f84dd20990f263b28af680f72f541b282b5174a0f2424d82d101661d9c3b287790b3e14ec03d449b86421d9450743c980022e941b28d3307920f5e1908a1087931d9c0008365174a34cc56b89a512be2f545b082b1841e2e941b289cf0ef216b424d9260800301543b3820f17aa2e941b282b50e22273c3bc86a109760ac42d086910d6610ec1eb83c916e62d841688d3924c2014447284ad0002171c4ca8f251319171e15a849b156214b405f864310d1000635984bb00024a1424d852d156112b602a8ba5139e1a8415885a10d2210ec1eb8de707931e9c1628301063e389c1548677166e1cec380800f07923ca224dc4bb041e20ac1b282b50936105c43443d7974a273c35082b10b420d943bc859f00aa1d9c0388bd5056a3e3c6f1830107ae299c1838a1287af0f1417b876717aa12b41eb8b5b20450ac603885c90b8e18345d283650ef21d9c03885c71f1e167c158460d8632284a2e3c5c90b8e2e941b28779139e12ec388820f17aa0ad418d886916e634e43558def0c0b23dc6fd45c98b8e2e941b28779139e12ec3b3820f056a24fc4c28a8b10d2126c3b28a9089371914359849a8b8f2e941b287790b3e01543d3876710560ad42e38a8b0a3a160c54483510bf22e5c1d192a50c5a35a4281815322dd171e5d283650ef2273c25d80550c221d9c038820f10562f5415a85c71f1e0c6c5898b7305a234e411f852d0b721fb44c684168b8f2e941b287790b3e01543d385270b8e17e45cb862d02a63ecc29d45c780aa18443b380710b8e2e941b28779139e12ec107882b17aa0ad418d8b1316e634e411f85b90fda14744c884168b8f2b6428e8aca8b8b1e9c2fc8ec3254a152c6ff85388b2b1c0436886ff0b2a003a2dfc43b0ef916ce4d48963162d0f5e3d383f50da244ac30d86210a760f5c97d43f58f4e1e648128b370a060a9c1fa880d0c5d16c63b384ad895a2b622d0c76700e2083c4158bd5174a0d9415a85a10eca10ec56a89a112b62bac2d8877d16c216ac2d681ab0fda105c8dd45a180e22f541b285a1033633443b285b1a1e62bda2d0c0550f4e16841e483c7001e1b4459b850307ea18c22d0c0550f4e168479e913d0f321bfc46285958cbe1e9c0bd85948b4301542fc86d12256142c0388765223e2bda2c6c6771e8112b61f68aca893720ac6e086970959105e2c18dc9030e436a02ac365174a1de420b87730ece4a2424d89a700e2385c02a441786ca2e9420b8b7f0ef21d9c0388d790642282a20bc767174a0d943bc80711af2105c2b7c3211411105e3b384168aab34cc259c76515a9105e5d283650ef22f5415a82d101661dcc20b44ad9b1a0d5224dc64709350abe5ea8365056a0c6c5898def055d0fb628e88f680e3) (ReplayFast.packedGroup 6 0x21c4de820f056224343f191c7036a0d6c64689f08563083c3a6428f8872266c14741d1817a26e4198907113ba0ac417281d113a90b9605e89b905f20bdc03b80ed05ab0784670910085630f144fa42af865a4752043c0bd13720cb41078087011226d42bc85730af6159c4ee89d1139a27545ad8fad001e3e2c80d81e10746444445889c901aa397443f881301fa02cc29d8e7105c23f1416f420f841e03fa131c6dd25f108de33b8bec844f1eac1e291eb210d083e10789c9064e26d2107c20f043327342bd89b4841f26d405e89b9064215cc4de89d1179240c20e8c5671369046e1c7908a817b02f408d418f86560daa05ec0bd13da07440c7874c83a302f44f6818f03a226f448687e312161f7c4fa808b010e07dc0e781d51382331c4e491c706be07320e8c9f5017a27b405381cd8ed227120c7c329136902f605e811b93e2042e3ae89f4817b05244fa80bd13ba4af42d2818f1072046c08589e900ce01a4026806b0096013c0468d4d18421ad40e6907a8237046c4de808b010e0c0419781f703aa27020e6c10b03931d940a740bd817a27320c7c10b13d2022c04688ed0e3a053c0c5c76513e9046e08d89cd136a15dc1d94149825227d208dc10b13d205244f086790236066c0c588ed11e620e43f1818f138235341808333139206d61b791c6831727a4045808d19821c7a08dc10b13d205244f08679011602340c588371072046c47689c50e3a1db40a7418b982637f20a4c08b011a06a435a8bbd1d9e1c7a085c10b139205240c5418f8116021c182925683173dac0338069009a01ac025804f220627040ea89bd05660c143dd808b010e27340fb883516ba2c7c17680d5031627542a7875108aa19cc5f18c20831715944da4149821632e44e4410b82160c8c4da410b8216471c1af813b938a048e3b489f48217042c43f8839102626f40458087011237f40fb819b039e07544e0832f16ca0b8406a80b301fa26d2085c1ed058a0c5c1b791c710fe20e473b810b13ca0dbc18b91c710fe20e46d0819b1bf9042e1b78317238e21fc41c806700d201ac025804f02161a8490086731b7637f2085c36f062e040e4b091c681ff41c44ee40bd93ba15dc4da40a7800239aa050c0790a75027644181d117c6135c231406d82f6189c37d90ac807b0cdc3ff401380ca20345e340038026009c972803d004e000c00992bf15324b9c58380a11602073457986b5163624644658ffd14d60acc181836f130602cc64f8f8c807b009c0098bbf14a1004e8f38003013a1ef454c87af160e02840098b01004e029c5c58a51007a2c7499e8af2807b009c00180a70eae0cd45358b8b14a202743de8a990f5e2c1c050806d12322154640819b0cbe000c01380a70eae2e2c5288335123200f40508af303924c3431a80bc814f029c50b40f98eda2a0a053c0a10006009c33d81c90eb5027600180a1155a009c3a8867b013902860018f31004d01b6556806d0c8e000c04ec1c9043101ee46389130c9a1ddc0cd835920e501b6579806d0cae004a036cf1f000500f6001803d15e61dac78f8012807b000c01386470ed6450a001cd9300062ba4013911923f21a146d9403b8472098c14a884911361fd424e81030bd2163a001c003004e1a046e8400380762ba40138d0f1532285c0ba8a5100da00f429d80b3000633ca036c027142e446c53582b30e5e2c1c6878a9906de0c645748175013a2bec38881ed12d626c44fa8add1ad601ec03680a11e922fdc060891d123e0eac1d687e307ce310429e8297092e1094424884b0fea1fac27986b1097902760138d0f15321cbc5838ae90ed635ac50b803b02ea294418c911b06de4cdc7a4407b816601b63978d6b004e343c54c8b070076294488d842314d500ee8f180268007009c88d89bb14d500065ea8365056a00040018071160a28d48b68af3050e0b4405982c5007612c455f403b9c5e1012001c00100e22c1416281ed014e000c07c915300f5000e05381ed000200ec011820f10562e941b282b515d22dfc4e78779047e12ec3eb842f103221a404e806d0006061c8a540f9800201c4582847b17aa0d9415a82d10166000407b8b0100e22c145d288c9142e030c55f8405268638bc3508af30efa167c62a8f8c814f00040388b0517aa2e941b2877908f634e204ecba506ca1de401d882b1b96300c0c3858300db00ec5d289cf047e0d943bc84bb041e008c3f888450fda20bc3eb881910560ad40d78c4f228a029c085806d02920ac203dc2b5041e00ec0118ba506ca1de44e784bb085e21a411f861117aa0b4429685b900f6379c4c6407b80762e944e7823f06ca1de425d8023041e01ec09d409989da18a201dc2b5013a083c07b8ba506ca1de44e784bb17aa0b5401080f90c8e048c3028bd5056a0d9416a8ba50ef214c45ea82b506ca0b544158ba5139e08dc1aa809901fe38dc0a486b301f21de409186a1023602cc66882c503160c7c58983211c4e031c4028815021615f45bf8545140a19dc1a1865f0cba06d422080b10076282c5078a010df61efc113418b800201c4582409d97aa0ad41b282d5174a1de4091859f139e02cc6688071041e20ac296809d031e08dc71b83550292160c08588171012062a0c7c09d0a5a048c2cf84bb016600843eb880b0317031c1908e1481f32f5415a836505aa2e943bc81230042)) (q (ReplayFast.packedGroup 6 0x37ea263c0310096131a09ac031009604d22e3c0310096209a2dcc0310096469a24bc04b0062125a2dac04b00624bb22d8c03100962c922d0c03100963bea2cdc04b006249ea090c04b0241165e02590608b07012c9304435806210d22a2c04b0f9d038e018804b01c514b6018804b16a50ede01883b68a43012c018916486f3012c1bc44c180621302279c04b21d90536018804b029912f6025803120b512ee018804b1b190636025818c896300c40258c2c895b00c46e4402b8062012c01540fb8062012c07d4029809600c4014449b8062012c759446180961182220c04b0b7110be01887d4800f00c4003441780621f321fbc031009636ba1f2c0310fa10f3601887ca879300c40258b14876700c402587da86d7012c01887f4862f012c3eb42f180961fc2028c04b00a10bbe02587ec85cb012c3f542b180961fa2155c0310f910a7e018804b10e508660258b18838f488c544418b951a165c54441678176143207fc7011ad103c639e859b055502f617d80f105ed022e4068e74810f3c6453f406b951e3d2c54840378d06122201acf7b038d00ce1538200806302f47ae88db107a00c4019808700663d7446d8865006e00d4180833511f900d601b80ff0ea900ce01b80ff12f23dfc01b89791eba236c07f897500662f6c4be4033806e25c4432803500660c44045403191b6219401b80ff006a00cc018897900d62f6c4be808b85da0aec2868769136101ae07f8c15006d00c646d8865107a00dc07f803500621d443aa86730cf60c044d2897511fa32141998984806f25c44d489b1006e26142bc89990ed201ac4c0897d074a022a035c06b132203fc4d489b10316059c0f5c20f1ad21c040914167935200dc4c280ff1362062c0f58767132a01ac4c883a3011625f41e883cd079e2604480800f0eba26b480f88111331022e4d48219135203fc4d8818b03d600dc03589910bf21da44c0808b006600d4177886110fe217c5d2898510760d7c2cf816707c100de07f89b1031607ac0358991006a00cc10c85f90ed2260401b83a3078a40944be875d0a060bbc4d6885f000237c44bc403780d626443b489810bf23cf407f8765134218f401a8033006e083c6b4875d001e1bb44d6817b0ce2235446d800110ca25e45db818f1da625f210cc5791331083e3038b2a83d70c541908327065225f44bc898512ea2eec810418b936201ac4c889a5031625c48b0898503d61d3418a8321065215cc4be897912ea17844c641eb806600dc1d183c5077e25f43b28981062a268415d8fc6831700dc48588d9195a062a091cb5b001d040e076910081ff03fc4d4810302461eac4d84103820626620dac33705ca19dc0e0838d1291016e02d866c824703fc0da81231216236405e8f5c836b26144d4832712e1062e3b289a0829319f47dd412381fe1d344d441038af225c207fc9b101fe267401a80370ece1e6c09487a1132a26b44cc89a521d2090207fc035006203fc4ba810312f226c43b3879b02521e843d28995135a26644d289850b4a0c5c99a8c34820703fc4ba8035006200cc4d881290f421e944cc89a5130a25c41918577190a262441a867916ba2c7c5fe8f5d0e8a25f207fc9b100d6264433d8971041626b401880330ece44243d28995133226142d28175239a25e461a83191232204c2b680fd0aee26340598e2f131102f631e89a10eca26c2045c75d13590226094800280d701ac4d480890ac225c2044c999025226c2043c9751cf60c744b8406b8ace25c2034c2bd23c9019e6e78ab0809f3604522404d8d063d02025c04b13aa021c4f689b513ea04a42b089dc8097021c4f680bd1372022407f89c900960cec19a89bd136a270402689f10f06274406189bb1919013605e89b9010e27b4025833b137a0cd44e082b3136a0c0407f89c906de06d443f887d10aa2e941688c3301660bc44e8404b810e27b405e89b9011601ac0348067009e012c026810313ba048c3ab87831a1219ec34089f1139a30844f486b5257a319467e8d248247040c4ee89d1024615a44e64123810e27b405e8d091371040e043814913d903fe04389ed017a26e419e8cbf13e9023619e8b8c810f083c3a6890512062c7c0c58123009a013c033806900d6012c0468c210fee18dc5d280ff039e021c4e0820f138a0aec176886913ea4af406a851d13aa2e5c3ae89dd1ebe27c2046c08d03162792046c10313d203fc0e7808b011a1bbc7898b2883bb1bbc5c04103810e270410780bd1372022c0ee89d1043227240f586a10da61b5437189f102063f0c1b789c5137a07040668b3e83d70ac405e89b90cee03fc04389f50f4e210414f81ea843302f44dc82b10f7e27d4029821886c31b4c4aa8c568563277405e89b90cee15ac4e885751f76273214fc1930cbd07362818d430c5104ee281800e81ff03fc10c410b8f56085a029c6830a160a7c368801b26860aa437f800f02f6411c029862e81ff0ac407f89c913ea021c4e0820f0116022448687e307ca0e940e640ff827602f44dc810b13e20d844f4868305620dac3df80fe86d702f44dc82a900d601a4033804f0096013448288c9000226f419b8b83040a30840cd8b590d422ea47a086f913e90d8610780bd1372022c046874d120a242c00088b3137a1c7c35086b5176a2782172c1c105b907469a186c70db22552043c1d11392) (q (ReplayFast.packedGroup 6 0x246448d8913232e232c64888b31f1a2ef45f984d30346038c56185e907660f2425682390e36076c3364239882a105c15c8c8a81c7324428e85ed01c6207c0ed82b908c219b203dc7db00ae00246be87a1031601ec0cd81b1047217947108ae284732b0c0428ac883630d7c907407b867607b43ed8057001235f43d0818b0362179428e85ed0bd6254c571807b22f2312435a86350eee465c48c891b07660dac465881f116620bc01888a31f1a2ef448b8427085208e4647407b8d6a0b1431a81ed18d2017403d8359026e322c3bb919712320ecc465882f177a0dc479141b1858a18d432381ed0fb6015c0048d7d0f42062c3b98ac3159217a42f386730d6a021448d88b311c6147c1d9882f036245e4634805d026e0dc40d681870eca35ca1b8c77304621da41cf41b18fb6015c56185e70bd200246be87a115921ad40c586470ee619cc48d88b30a3e0ecc4178919192202140f681b10eca1dba0d8cfd91a4206b40d88371046a3f5a05fc0bf018a012a3edc767000518361b5860c808328a40208a24801300243a8476f95c22b1c020c5e500061d9c02b4009801248bc6be400980121d9c02b85e5008219fc43d4041831600243b4850d0ece015c2d285e50df21dbc54e84fb03921f5c35a8d890cf601023ebce7d255101062868a250eca01046548ac68edf143433c8685158a289435a8765008238aa004c0090ed21dbc6be47a395c628a48ec90ee8013178c004818b0a1a2b0c3b380570a3a1f6c3eb87a3148a445c9168c8b12261e4a3edc63d0fb51f5e3d18ae31586062c3eb87db8eca2b823ebc35f1a661a9437789191c5632445148bbf228d1e8e3b38ac30cfe2a842b287a28fab4ccc6338a20894711ac25147d395e62bec6d18b008b8f0c7c2e346b78ed229da339cacd158a2b2456782411f09171e0d48b8e8ab30dbc16b8ec90166193c212855884c33b1c003889084931bbc6ad91370d6e1c5c2e38ec680cf1d7c56340578006015c3ae8ada80af000c3b2867315ae019c56986b5000604a45688057144e2b540a7863704922a2c63f88eb174a098444242498492290c6358002849319cc56a8ad700ce2b4c35a8057144e1f94466891b049119ce3398a4300ae289c504831d0e5e2b6c001806715a61d946788ad50f5f25ec5c282448ce732e400187a1151619cc5ed8a5c8ce7181c286872f15b6000c0948ad100ae289c23b8a088c0f0d0c67844779cca3e42080d0ad0a061424080800e80af015c303892715a211dc6e9460788ee2ac43428a9f011219ca02bc47700ae02249444477941211dc30387af14860cec970857708ed1ebe3d78ac10ac211da3d7c0570b3e1e0c29c8adb084a1ebc17e8ad68f5f019c56986b51f1a000c46687a512362c74545405788ee015c5048607a3d21f4a02bc05705fb1e8400140578c0e2ac402b8adb0f5e1e0c3eb405795ae019c56986b50faa290c4a7800302521e945688a8b06de0bf448c891b123e232c42a8c9111661f8c35c8bbd1f1a147c0d187db153e4b847fe83011412297402b8eb51a8a03042da83ad09a20f223edcad7000604a45688cf70965181e3038a088ce715a456846078ada11de0448ad080cf019c54588c30c0e019c54587a5004d019e303800302521e843398a9f0cf211dc0238067088e1442033c0030252019a23bc47714861f563398bbf153d19ce00181290ce62b4223bca09000604a456886070f362b6c3ea8a5d05663664558836f0f422b5c3ec891910aa31bc0cd84770fa51f6609487938eca1e4a3eac00302522b4450487d5000604a450486070f422b449028047090a1f4a138c1c10cf60cec104820d04e224c463491d08faf2b0456885611411181e30380028fab15b4558460780e6282430387d514b9181e0948ad10c0e2a2c0ba8cf10eba2b6c1af8ad70eca2b54352814f1a1a289c14983231da11f563b2814f15ae2b5431e812915a2181c5458d9f153e234c8fb8a268ce715dc50446078faa000c3038c6b1485181e00187651b3e2a7c6128a2703aa1d0c56d8305000604a456a863d19e2015442f88d51af6425433683a30dda053c22d87990ce62b04480860719d51f565b88a5c8fa715dc54f41db876620cc0ed462b8c563efa3e8cbd1089240c23e7c311165d05be030844902de27cc29f47cd82ae05fc7ac87c28f97255497b47c9a596315a3dcc105020e084c10884968f630cf447d47a394121794505479d94ae280c54e8aa1222a2a123adcfb302aa1d3e0a982f889d313a47df43cb801e0f2c71e874f25b604dc11183568e9f11b4201474581a600320cbc4c91d12065a004c0091af91d0e3ae8002889f113c84147319ffe1212395c25f0a891c6603192b88dfb06cc02e46f9a5462b2232ad32915c62a846f08a0b151a28a4021872a898b112432a41ff888e133426281ff1c311b8633b86d5865a1982366d29321191b1e1e78858898f0f9426346c3819a465403246ab838219f470c46718732198a332c6751c31195636a8664834b06941ba87188c9306cc01e4645847a190e09284408c772bdc524830914c518e621d87748c4f2c143818af28a3f1bcc28f46258f520f143cc4615810e322a306c6b30d620ac2302cae515962c142f2876715b117862c9858f095a169c177406986da22da025c3cd056100c60188068807700c4025803a8b67012c2d945c98096) (ReplayFast.packedGroup 6 0x367c793419d89be0dc4148819d091e1da45a8448f85221d9c02b8517006216bc40f89190ed214341b2848f0ef9137e6c2854306e20a443b38057006228dc4999187148e062452587a1179a41aa0c4c5170b5e09042b486b5010a246448d8ba51f3e30bc0c48c911166459c15f842b0862001c20b84d104ce227c1e486ef0bd2127474744298ed2180a0d8c3590ece015c0d88c690336134a1b8cd850522113c1488d6506e21d9c02b80310b5e149c14e8ffd08520cbc4ef819b09a606c43b2877e89a72a4c0428a8e88530a443b38057006210a45498a8f1476287c0d48084885340d4148876700ae00c42d784291232247c3f182751bbe0dbc2b68f95252227e2214cd250ef230d491f90c8884700642364371852200c41b8829d0cf22ddc6fc43718062149c1b883011a9a3c9a1b8c371052200c4211856d240a27ec50889f90eca4474507442380620dc4148876700ae149c1978d4d0f1e27dc75d850d0746407c3b28ccf14050dc60398290853b00c42938f268523375c018c0030522291401883710a4e1d9c477829d0f622a3459e84231ffa297a14ec76700ae145c1488a4506e200c433c84d315c628a43b28ae11a3a44745bb8a8c852310a42698371006219e414e8753151a0a443b28ae315c2053c35287a288534734018429d8062134c3b9802718f610a43e3429186e245ec018c4d315c60dc42938adf05221a145148ae909be00c452f829d151a06c414988e90eca26ca14ec32f17d60a74663403189be149c2f980570a2e2b7c4778ae918d600c226fc52706e20a442f980570a2e2b7c31a88ef09a62ba43428a2915c61ad452284df24b2297a148c4d315c62b7c35a83710a4e17cc574805711de18d428b851b14be00c43a987a5148a49643ac8a288063134c57186350d6a0dc42398953151a1dd46178f9f1232246c2158431057a0afc01888cb192222cc1e688a709a220b40228cc30e3e0a4448b451b8a4e23bc5fe84df89a62b8c35a8371148a137c48c877d06ca483a26fca45119632747fe8a2889a70dc4230c67f1992000a227cff506e110a6574837107c71e946cf437386b2272a1b8c527117d0a2e5d784c309bd0a2624c84950422012a122c6a30fca39fc463851d0a4614945ae8b4317ce220c075824484c3216c59a8e7083a72a445498a55143e0aec227418b8f7635740cb875081b318d406c8c94829b2c1c0a681d303163eec55e81290a3508d63b48a80829b1d9450a8af915e2074c0c5847302522b9c3b3805712ce33243a8875715fe053c85a87a506022a5c11a833b066a293c534814d0566149c11c85230a4a098428e8acc84c3149c1598af115fe42d457c863512ce150c13388c911be32946228d5b1692061c130426791aa23ac5f38d2109a2091620b8e50847318d4434881d1c12208476288d511d6238c8b38415104634842689253049108d60e987510f4a332485a814f15fe2bc48f88bfd2319074e0c586790cfe1d9485a8af10d0a28cc57f81d314d22be484188d511921f945278c6b2319074e6b281d28327064c0f241d38eca062c33f8a970cf22bc431a8aff0d0a28cc0948ae715f242d40e98f7511da23cc46587e30c9a066c63483591b6e28520e9c14f23e1062e5558129217505463b290b4829b04a4681404f8ffa03dc47587d5266101065818af715fa18f437785da8013074c974800900821d9c02b8239029a013a004c00900061e945eb804100061da428682350ede062c3b38d890c6e074c477860b122605448a7804e808300240e982350ede000c0a887670ed223bc286863d0082274c70f804f1a2e4722020c1d300061d9c00482350ede343c02088ef1b1218e448c88cb048a32e402741d383a600242f182671afa0ce4901875684cf074c11ccc6b0011074e02787db1afa1da428682b506ca015c11a876f047210ec6c4863703a607245a2857f0b09074e3ed8d89009e00246be87690a1a0ad411a87731ed6074c68782e70822180211cc04f0012178c3ed8d7d0f4a1da4286807111aa217c15a82350ede1ec402082391c3e45e4208863d03aa2cbc1d18c610f3108e63ed8d7d009e015c0a6c0090ed214341b282350ede062c699891310ce246c47186a503921ec4020807111d623541ee8cff2106356c144814d0b0e300a11ac7650ed635f203dc1c918fd00263ed8d7d0eca00243ed8d7d0f4201ec0c5c6f915c501ee03d804103161f6c3b786a5052600246be87a1029e06c467f407b8fb601ec6c4826700121f6c6be87a100ae08d42f28ae3031608e448c87928473062c1b782350fb6015c28e807b1b1219ec42a823922f20acc637881f033618f4071876e84731f6c03d92051b1108d63ed807b1b1219ec0c587731e8608d411c86571daa013c61a891910aa32049029178847308d43ed80571586179c2f480091afa1e84564894b00f636240c5814f0ede1a946928919123621544718d5b092a281c11c8267a39a013a11cc1750632184c795852c846b00243ed8d7d0f422b2403d8d890cf6066c071876f0d4a1f6c6be807b1b1219ec0cd80e30ede00243d0814f00ae2b0c2f385e90ee63d0c564818b0eea252c0f6891b123e238c3f18d5b226e061c24a8235035e20b44188a0706d60bc40ba828b04ce0dcc1f140e38cae197a03dc1ed0fb6015c0048d7d0f42062c31a807b245a013c35a8b1d06de)))) (q (q (ReplayFast.packedGroup 6 0x126424a804a81370a9412c400d85f63df400640978136025a2aac469001d113e06a8074880f0ae41f243bf8cd619bc31f8462877b0cac5cc840701da4b5a192cbf91201015e50480570ce505de21d84d88197142c963405780ae2b64318805715b20ef430880cb02ee2b4c31a83bf064a191456d43bf95ae1d7c1df43258eba2b720bbc0cb15ae2ac40bb83250dbe0efe56d8add0aaa33ba192c4df156105de26f8447077e2a2c02b8ad902ee289c1928663077e2a2c02b8ad90336070c5218e671c5e241c56d80b3120a0dbc7b241778cfa113a065cab101962b4c33a84471c922b5431e850b091211542bf861300ae2b643a6890b11b219a43768add0f4e15bc2598251262d032e2bf8ab101962b6c309805715b205dc65d859f1d861e9c56e41778c220efc2bf8ab101962b6c31a864515160d7c0bb464580ae2b64309874d120a2e944648647129e2b5431c8f4b189e12dc32245d59ef202822bfc5d50afd15561df8555151517562fc8adc8adf142c33a873e877f0efc2b7805715b21d344828add077e290c3ae8adb000233c2295c06300c240620b1c7230e4a1efc36c895912aa17540be840d0c5e0a040b184ed001d08de15482368967142c33a8738888302bc17f43bd953e15ec50443bb87760ef207bc0f7182d0efe2208ad70f7e184c02b8ad915ba063c52e84b3144e07543a6890b1206236458f83bf0de217e429546f18f3244f4376909515a90efe1d183bf1af629d233cc7bf0a06142400790011e7a0f1c15091548967110456b87bf15ba014c54f86790c2206d456986350de2015c56c86130e9a24144648ad318ba2e944a78ad5087618e462784b31e951bc63b28adc8cc30aa419b84088aff015c56c852b8cc22822259cb270c89110656e867908822b4c2bf8a08888319e416283dd0c2212cc02b8ad90c261d344828ba51192240c4a78d331b4618dc7a58c39024a08f425b8441056214ac1bc842b076f0b041db46799c362b6a131c0650402098a339c67315a119862b38ac08c27015c56c867900ae2b643098a5d062a2822309c56f0cc21bc45588613151640c42e686f903be331c56e46f9975a0282379c2db0a75184e02b861315b115162a287168de3015c3188ad88cf3289c1948a088ce7015c2bc8ad88adf015c56c856f148519b61d683c8830b061415e82e88a572e9446486b5129e182c31b84b710d214ac321457f80ae2b642bd85730afe2a7c5588149144d15fe02b8ad90af615cc2bf8a9f156224142238e13174a44ec80c859f1bd2182c56a466195a2015c71646578002305a320c64107c918c62b98a088aab1d9c02b8ad90aaa24143a68613864e28222aac35f0ece2e942aa460187821032288c3370cc109ae0308b9c83ff058490c41db8c6a2f8c13581da80f71804534851114d604a452f876714ba29840ff8a1b13fa01ec6358a37035202145328ff5244901ee535812914be1804534851103fe286c53089fd00f64892300c75d14d5147e0c58d748a2329ac30981ff008e04a428f8a570cf2111c7fa85108a3f04a482444d581121cbc24241ff83fe022452f41ff8c2218c430084d50c2629a4684868500061d9c28f8e13088e07fc4cf44d589aa295a318c61313fa1e0c910461394b227f4044856d14bd180619e8cbf14d517ae0e488f88a3f1d9c52e812914be29840188ff514ca090448988291236238c459891911961ad42398a55126e147c0428f8d00f6286c5df8a370356068c124876514c509266ad80eb0932092203dc76714ba04a452f8ff514ca090448d88b30d6a01ec52a45b992c629341b2877d1232244c40f88670a4614941a88dcb020e08542dc45e59baa45c22d7ce6d1575161e6d28f3282871c4c09a83df02860f9a2c2cc3b05dd0a8e28185090f7e44348008b9302aa05f45ee82a28aff0ca43a6418f9776063a28dc50b22561b4498b8631054e05ec77844e38cea111c28584df092606fc02344df901a384a269c32b0a12140c888909089374044100444f837e3862216c03b08c20c165428089151a15dc500403b927e0224546877315262a643b380570e0a0c1454784d3048218d435a8c2f0356068c0d489191236244c2128a1f10aa22cc414844f150a13ec47c8c65085a109c67b86f30de200ea227c0570ee62a343828031150e24fc7fe8d0914aa0c0450082b31a763e7c256899f09560bba182c08900622a1c182844f0e623532227c08915322a340188a87058a2a14227849b2535113e7268a8c860b29541828a9901122a3424d844e860b0c041828d2f143d126e3b38057152600c45438447091f2a143b28a91029e3732227c031150e295415987670ee62a3438282c50a7a02cc2148e5a882300c455f403f86de246442a8fd10632232c64e8635123e1f8c325849b18ba109c0d581a3079a212401f82b0812f025c1754371903e0aec4fe4275801e17dc96340e389c6104450c4031811200c422780e304e90a4601280210a69038e07187690521062631a818881c700c407183710522149c286856d18d63c9c4fe8a01177e0d7c49489f8889f113c148429d93f24cac50f419d857620dc41a88f7163e463a071c0311bbe067414880310a4e123c14e819d06e200c42d785270cf23f9c0718919186a37e2071c2b305221d9c02b85170062149c42a881f0ada3e5c640863d0336038c507448f8f4a) (q (ReplayFast.packedGroup 6 0x1ec0ea86730a1a0aec12e81d3074a221c8948a911fea053c7fb8f63067e1a8c46a85230a4a20ac46f8f3f169203ac2c4834709e5074e99486730a1a01ec15d825d01e62cbc42f8863174a23641cb814d05fa000c2d2822d1076074a1cbcd950e5e053c64a433f951e360c50f41e7829a079c01891f286170224339850d029a4a240188a8706be20ec48f87e31a121d5c33f90b2860b02246c342fd81e60224339814d00061d9c02b8ff50b4a228476b82fd123240ca17ec07b01e619cc2868861245215846748a0084bb1d94001425b8bc2168c2c741f7829a03cc2d2932900f60224339850d264e0a7412e883a83cf053401880890ce61434613932281e71d2c0448a8d01e628a40fb857f0e86079a0fbc0f303ee000c116cff500b507de0018ff50339079e0a6876515c619cc2868ae1029e40a2079c08903ee03cc0f3820b1a121452105c0890f064b3a0f3c1f70112079c3b380f30112082c56f81f70a862a34339850d029a00c41af8ab30eae3424340815115c6002431a877700f62464465864b177a109430c40f383ee0224079814d03cf1e0c3d688be81e71bc404486730a1a0cec522800110fa217c19a807b0602082c56f81e7151a2b8c35a88f101e627aa105c1f703ce022454686730a1a1d2c105867b029a0d7c3ab920517160c0403d9117148a000442f887d11e215fc3b38cc915c61f6448c885505a203ce0798c5883ef02240fb8ac303ce15947fe8aa083ef000c0f3867301122b0c95a885f031619cc2868001214e29145df8aa083eb1d742bf41e78112282a0e4c6351df20d720cec0891a9e437a0cbc0891d4901c681a830500b60224318804f811219cc286805b0eca1d740e4814d06be013c0f486a500e221f47aa411380b60fc4197805b0226065c3b380570e1a123c0a64197950a016c04481970eae1d5434583970f8d065e2b48a86822736b402d874b00e6280c2bf81130e1a05340e4874b0afe1d9c02b82931c9e2e8c47541138ce614341af870d029901ce14986730a1a1d2c4a8835f031615fa02dc05b00e6000a035c089117d016e397814d00620224228805b05fa1d5202dc05b0a860cbc03d80090005016e044889d011219cc286805b0eaa1e8405d405b867e19cc286830501122ecc212805b00d628342bb8aa280d70b9c397814d0ce6180c044850d18e22e1c90987651169016e5148b8715bd00263b280090ce614343b3805702520aec173805b0226053c0358a21154a250c5508aa70f0605342d286a5027e1e9454283a506be4aa448d891311c6219c6ad91370f720d4209fc7550ea20cec6ba867b032e4a6a035c113029e04a43b3805700d632fc19e875d145a28a45178dcd029901ae3ae8113029e04a43b3805705ce19cc286814d012e01ac570895315c637d4352835f074a0aec3eb92a909ee246448d8913192222cc4338d21195a494c1a88457097501ae0a685a500d5025e0a781290ece015c5488a930d4a025a035c14d029e19cc286806b027e19cc28683a5029a0b9c85a8b69253607a46448ea6827f19cc28692a91236247c45987e318ce3e44508406b945a28bc27d806a822719cc286876700ae04a4173872f0f4201cc664814d0eaa147c3408301053a28a202dc00902521d9c02b86730a1a2a745618a2500b61cbc6878ce5029a2a24520909d2656281a02dc12915862b1c3b386730a1a053c56484fb00b62a243ae814d1e8601ae35287d680b72b240a78a2502522b0c563876700ae1ec456286a30eba23e40a64009825201ac2f1876502261e9402d80090315016e0ea86730a1a0aec2a6854b182a035422a82ed00b6218c0a78e3882271d9403585e303aa07b409482e70ce6143409f875d0a9a152c0a680d508aa016c0a7866f11b6324443288ed232246d40898cf7231d016e0ea86730a1a0aec3d08073182a365402d413f83da0b9c339850d151200241d2830b029a1cbc09f406b8eca01ac0c5c75d029901ae094806b1586282c09481d503da19cc28682e71aea167c0c583dd19d20d7c32a885f00e62e942df418b82522a84021831115c20b9c54681e7029e01cc28f406b90f601ac0f682e7031606740fa851f140107d621d81290ece015c0a7868b136e025a0cec76700ae01cc0ce88eb1ac50676508900f0d4a283a0c5c6730a1a1d9c02b8ce906be217c494900f142201cc21d406b83aa1d9c02b86730a1a0c4423b816d0316010c0358a9118d6292494d80011d4e217c971418b8ce6143415d8a8518d64a6c51e8ea7000226fa035c25b05ce35d40ea81ed0ece015c339850d03ce053c37786f500e60dac1d9818b109224fc54789d7106e067446484ad034201aa0f3c1290ee61d9c1738d750e3207540f680570ce6143415d909511b620f443281f703ea0bb45978285033603541d1854d12fe3a9c48080192536267c0f3822d18d6133414185010e0210ec04b425b8ce6143415d825b0dee0ebc4808c4d091505b615d816d01b60ec408382ed10c22002123c42d0e8605320cac195048d1bc690b80028dbf403c46a43ad9a5a32d484140e58ed215fa063c46d0a95025e5428a8d11f22a4a034ca87147e0c0c61f8069012e3514063880701c905060a083ad1e911b662669172826304c429d46738ed2000a335c2b5020e207c8cd46458042008c16b463187e22b8a309c50d14fd15fe0018b048adf) (ReplayFast.packedGroup 6 0x4400386730a1a009c0468623011202ea013c4110299004600880270076000a01fc76b00ad00ee0038f6b0ce614346b287a518d632fc03d87591b3e0c0401d8a411592281c5128ac503aa06a44c380f5029a1f94033403b800e1e946cf875918d6359403d8f6b0eca053c01d8a2f15da0364525403b800e359403d8f6b0ece015c63586731a2e1e943ac8d9f197e0c043b28d95029e1d44286803b125e28ac51686a3007e10942408f8d1d8a153c46385250a4603545ae8b43163e0bac84a80eb0762086201fc0070f4a1d646358a191b3e28ac7b586730eca053c286899b0a7a100c22a8be70eba2354000814c8077001c6b2807b1ed631ac3398d170f4a367c65f83010eca36540a787510a1a32540ea88d511b62e9443282ed01aa153c24085390b3e1d744c7814c804f0044003800300133594004807a8023004401380891541009e0038f6b004e0ccc19e833900f64cbc001876700ae04a428e8ae314522b7c7e58a45141634740d480f50ebe2ef40a64027800e32fc3aa87bd15d1004600880071aca000a008c0070022011c3cb8f6b004e1d843af84d50c46053c02b807b0ce6143415d86110a8648b46c892270ac227e449582451419009e0038f6b00f619cc28682bb029a4cbc001876700ae31ac28e85a5012a246440f863518c50046003833d1a121e5a003c0f30076071c00380f3007619cc28680110e9615fc027835b00f60e9401f8a071a8a21f4000814d0f3647a46a74007802201ec02783030ce6143402d886101e6009c003803b01121d2c2bf8767245a015c1d2803f03da345c28e82eb01c21e5c3428b6d029a169491b8be90556207a02dc74b0afe19cc079804f0a1a0d6c3b3805712322dfc0c5404f800e00ec5208d9101e500fe02d8027000e19cc008876700ae1d740a68d0b03ee10b201dc03f007601aa01fc03b0a86004403d80270112002401f87830f8e04fa01fc6730a1a004403d803b0a8600240448007017500ee003801100764c2c01d8011000600fc3b38057004e1e6c0fb403f800e091c51d403b8ce61434001876700ae150c00380111a2e01ec07987ad029a00c430185a516fe246448f885510c21f8c01d8c27147e2a1c18182d1028201a201dc0f30ce6009c00187ad000e0534301876700ae2dfc48f87e31232218442a86850022345c03d850d1a120c047c98b6100760b440cd83a51ace31646bb80b3039e0354142853d040e153a008c007011219cc286803f1ffa02ec0088031031500fe008852700d500460088027000e03cc339850d009e01c4001876700ae01cc5498a111496460c4af8ab90f0648140a6815115da00fc5bf4073800601c4027807300221d9c02b802701e61e0c902814d02a217aa039c0f31bee013a038c007011219cc28680bb009e11cc008800700e1013e013800701e60224339850d00e6025c0a68603028e013c19a8ffd259e28f45428aa712862a8c3b38057056a000458e8635232e021435a85a5237e2354475891b122630bc0d181ab09a212b4471886710520fdc124837a809f001c04b81470ce605343018027002203cc04490810ece015c2d28b7f1232247c64887e3009e49fc3638f9502b218d46178425133614f42018e9308aa48e2027c011004e001c5428aa7206a013a0a3c0270022001c04486730a1a4814023848500e202ea04bc0110f061d7402d407395363ff455f875d004e19cc3b284da80230c140088ffd0339004601380070ce6143403980111476287c54982b5085a053402d876700ae065c28e932f151e39fc6de405b800e022402d401180e603cc0038d9101e601cc00180110ac227e2008c0730ce614343b38057033a147499780970022283204bc56101e501ce013800701e619cc2868a41140e2a245128ac906b636dc0ce887f265e21544b78ac4804f009c001405b8ce6059a013cff519921a0402d819c800f097407980890ce6143400380730676074c0f3814f036236544f780570416009c2938783029a054404b85a52552246448d8913119622cc47188290ca6358c0a3869b042208541098577154e2a8c1248f8c8417082c03541e7a3c601ca0e9c007033906c6039833b000e012433d8f3504e1044e3b3805680e703cc003807300b6044c03d8003060a1e5c004411380e6000c3d08bda80e7000c3a1814d01e619cc018825d000e136c03983f10e860534079800704ba053c04481b110f6044c44088b30faa1a946d541b181e6001c3cb4073829a03cc04486730a1a01ec00485430aba1e72013c06b000f001c5df917b000e009c397932f0be6079a013c25d00e61d740134073a65201ec07980890ce614340a680270ece015c993829d03ee0eb454840078fb6015c0038031029a01cc386800280e72efc3ed8057000e145c12e807b1b2a19cc28682bb0e92219464588c7103e23b4018814d0e5e053c023918f23f645ac70486a30e2a3444325400784ba365407980890ce615f40038bbf00e62f6c5fe867f00061e6c0a690b50b4a06c43bd8919123e232c3f18f950c9a192c0cd842518d243344cf4073865e09740798ab7150e281455a8a2306161cbc0a78ab90d4631fc46e8072800f2efc339850d00f60aec12e8d9508e603cc99481d3143e24bc51589f9145a0e94230814f145e1a8c59d81d70b3208e42918525000e099c44888c911be192c7638f3e83a7))) (q (ReplayFast.packedGroup 6 0x164e0ea919e8a8f082c06c83230dc208e226fc59f09bd0e5618f85468397111c29c8fe913360e540e580630b4115b615a84e28aa31da404345478eba071a271c7690c25137e0348e1301190bd60c582f5029e08b4350856d033a123e42e808c87071ed41c14487842a0cca0c8c637042a068c0eb819088ff0c740c544578322236a214c56d03150f8e25682ee85eb15fc323875d05d5054617a875d02a10e5e5088a93157208ce1af823285eb0bd438086ff0f2a3e1c00742f5827e0c9417a9037072e1e9c6b486c7079e140c13a43978eba1d9421d848a864b189419587a9031e0c9217ac7650eba10ec17a85f909150bd63ae839705ea35a424542f58d8e0bd42a84397872e0bd42a643979ad202321a9c20703ce1a8c0a7431f840e1a940f34233864e00ba070c2e903ae3bdc07041698e9a24145d284290eed04fe3b28011027e291c3b4875d063d05161d4810706a60d441ef83e1046608543a382c302d205142b78592863f29240cb8a4f07c6180c5e08c4e827f00440cb831f0ed204fc3ae83e3072e28fc1f6822f903628f202cc63d00b241520dfc63d0dea2df204dc677054a48cc39d822f037e026a117c27b045d0fb627184df0dae19921cbc011149e065c51d8a3902260cfe2d48b6e827f0cfc0cb801114760c6c51c8113149e04fc5b7433f8da60cfa18fc31f0ed228e218fc01114961d7452790a3063e293c0cb8d3307c62f0219fca45032e15ac2ba83968023004422841e9878a3cf4312800f0dda03b4796926b0aa5004600885f907d900461f680110eca0cfc3ae8a4f03d21eac1e287990e163524525819708ae3e2417b830119622e042cf84f125490cfe008833f0bfe3e1c1f6cb2d032d0cfe3d58011078a065c01d8b2c86130cc415485191c0a103a008c0111f52065a008c011146e0cfc18489051216240c46c8b1f07da1da468b43ed82261d945248a19165e0e8c23f83ed148111fe3b28a491ad21bb42f840119496065c008874c88af123c4fd433f80a628f440d819686131d340cb427983aa468424340118eba24145d287110226293c1848a410bf21d9413c859f0b5228fc29d8b970022152c29c8fbd08fe07fa18fc76514910c262a38196852b1bfc31241039202040a12fc2c50642115c0008a1480f71d9416288d5120a1d3418d831f06420ff403d8f73039e2ca4507407b920a1d34184875d14d2172c3b282c5120a1d3419f83090ed2294c18f83fd120e0c6c46a836502261a94699863d0dde2ca467f89190bb6073c12f881f042208547b985230a4a0a5449b807a8b6b145c77c8f248b670ad478245af926a3eac00740ab865602aa2d1c42d1c8503760b580dc8afb15f430745a18afa17722cec57d0ee116662be85de8b2f15f468940178afa005a254c57d095112962be84a4822f15f408b40578b86015a2b4c5ef00ad15862e080568abb16f402b454f8b76015a250c4a100ad027630886ef1b9a044c1854005800a027228fc7a717110a2e20f828a855b01fc156430d861a4caa06ec5ed01b9066603081988a2b018474145139a0a144a287d231038d14368bf814e817f19dc9264021804202fa27dc0250b6913de01285a089e7008c2cb4435804a10d2029c7a900a5063e3d3818e89b71eac82344d5865a23020e8c7b703a1123e7d78196891737ac0e34485a182053a240c5d7178d11de8ae81e688c3256439644579bda184a228cdc3032d10b68a9857e88233fe410343eb82aa0faa1fece2704710fc62ce805686370c6c1f1ca3b064e27ea1cbca3f10ba28f2001c0030bc90dee00185b88683000c2d7433f800618ea19ec0030c4d0cee00186048673000c30a40418006010219ac0030f99021e00180868667000c2d9432f80063912187c0031a690c2e0018e62860b000c9404303800649b217ec003249d09be001826e85d7000c47f42ab800645c214ec0031be50a1600191988127000c0494271800640ea12ec003205d091e0018fda848b000c1a04239800628c2116c00315c9086600189628417000c54a420780062bda0fbc00314cd079e0018afc83a7000c3e041c780062c0a0d8c0031551069e0018aca833b000c55d4197800629320c5c0031425059e001868e82b3000c343414f80062bba0a6c0030d11051e001868c828323247c1413f949e169452241298006262a07ac07901423d9c29e405597aa0f7402a8a8115e228cc4b78a4e80ab2e943b380570c062dfc53b8055148903ce28e8f9e81c321a46da8b2f0a4a0f3478840d980060c3c5339269152902ee00192c4812f29e45068a6114560aec3e7409580063ada046c0031a4d0226001876700ae2b2c28e8605160635e42c5407b87ca2132039c00319222f0c3a6928080e3000c1fe406b8006341a034c0031c0d019e2128f7080b71e9c317404f864e285a01dcd69041e1c0400740318bf20cc415483c5186e3cf41078e04804f000c3e1828a80232e5c29d85391f7a143c0ff400985763baa003c38f072a069a001c027000637dc00840038006009c85480108007000c2a1801108e600240034027804e004423980070e9600c42a18089156600242bf4031811243440084027802202242938473117d0046013801100d5009e0038027197e0044013803b009e19fc00387a517ae1a14180875d0ce600c40a6404f936e001a018c031213100ee00383e3004f) (q (ReplayFast.packedGroup 6 0xc086816102ba01fc076812f0b3213242bf86c70cc619747968f51032504be0bc812f02ca0f442bf416180c6017c2cc85be821b0bd435085cf0ba2203417583ed027a152c080c46d17f6140429e81c31ed903fe36380fe818f1e9c3cc401580060bd400a810d033a031c2e782eb02c204041f685d10b9a1b342a6854b1d26395a09ec3ed0175031e17a813d02fa1efc086819d002a031c1c8809e82c3005400182950afd031e17a80150f7e18a417a82eb0f7e04340ce80151d86140c0808e0f018d04f600a82f50f7e18b2086c1f5021a04f20aec55d0ac20192086c2eb0a4e005417a80030d4201ac33a87bf0a161d041509343008e12cc0868f9c827b149c187410d8f7e0f143cc803b1e7a00c42ca81931e59040604c819d0d420bd40d3857f0f7e146c056c5db03150266293806a802b0bd400186a1002a0bac19787bf013224d41e082a10a3202b43e5878b0a121d04057814705ee0fec74040998eba062c3b186131c36053c3df81a70a3a026488883090afa08e40bd816117720be40cb8301056a453c0d48851059e325c1ac8c57033902660c587630c261efc281913309da0aa424d823925f21e2c0cb8359229e06a418e92fe802b0bd400186a1002a00cc05d87bf126a0f0415080ad0f961e2c28480af01320bda056c61f0f0e1032019c7bf0a1619d45aa874100661f2a00ac2f50f7e000c05686750362040403f83c10316005401d85c0802b0bd40568675020202ec2b4830f021a00542ce410d8ad20a6c2ce410185ea24d405d40ad8d420bd43df8101015a003c150873b0e0215fa080c50309da1ce2056c7bf0bfe17ec98084b30175005600a8606802f1efc11b40158d420e0c00182eb05ea00543b487bf002e19dc15485191d3d005e1bf85090f7e005c05680af126a18a2057c2a104fe1cf2056c37f1e0e02661fd8e9c802f0dfc3df818b034e0264150801717d902661bf85090ed21efc056862f02f60ffc04c40ad86fe0ee43df80ad07f2351a056c5090e7a44cc38740178cea176a00ac2f500061a841c182eb07721efc0c58015081a05f40bd80170b2e0d5c10f822306a5005e1dc87bf081210340bd817d0132005c856850900ca087414182f30c421cec33a81b10aca15340d3401781063e2413d82ff06ae005c05740998f7e040400784e10131005617a80030d420e0c17580ad07720aa415382a102ba00540e282290cbe0d5c39b81e522d20bfc49a8f2e802b05740be82a1015a0ee40c582ab001e04341ab813d032a00542e1865e85571efc2819169126a13b40d384b30bb5057605682a905420a9c1dc87bf00ca1424155835306ae165c0ae92b686a701945aa819516960c3a155c1c50452198c1ab81e5087e1102056c3b90f7e0cac1be8ba70ffe102c20482df038606ec0bd82a104520d5c3038017015903962b8818a818b142c3ee4003800615fa050c4b30141000e3b480028143155c0d840218ab6062a001c003033a07dc10382190c26021c010855303ea0bac0e3857f0226145c31e8c8b1042214441180a1018a06d40cb84bf031503160ce81130a2e324c11c40a18dea1bdc34985b92005026e21084a68043000c103820b01363284010835303ce1aa4353857f0c8e184c0cb835b03ee0e940ce82190226145c31e9027229e16cc6258851018a075c2c28c6e8043026c65081970c26082c001819d040e008417581c70afe044c28b800110be1acc323835b03ee0e9410c8d67055618f40eb914f0b66214406285bd1901008670d86130416026c0cb835b194207dc1d280870006067410382190d42145c050863d06820ce433585b3103e312c46a8851018a21ac0ec81d718de0d3c0cd823f0d2a03943568021056219a422e836a81cb302c0a740a18006067428b8613041607dc10382390c7a409a04dc5bb0c26000c0ce82070d42154c04d8c0d0471026e0fb820b0c7a409c28b85be8007026c2a980030b760bd435080e5010e0e140e181bb101a383c0504385981a091c1c2838716950396103809b0d4216ec001855303ea071c10580e50c260d7c60681f7074a08e44d782ab03aa217c59d882b1a6d026e10386a105ea07dc2dd80030aa607d40e386b10d66082c3238219032e024c65082b30afe044c3d387690c260e6c1d2800110be160c640819b0556339c11c81d70cee026c0d784c500ca20c408c82f08b07184c10c885110ce0d441a781050d2e08542c184ad067116f60d7882f0b0514ae0fa81c6800716ec17a86a100060c7c0e385cf202e1f2a001c5bb05ea14ac35085bb0b7a000c17a818b0bb6069c29e899b0d863a4c5cb857e8bb715940d845bd8b76112417a87bf0d4216f42bf85dd166e136c2ed800f0cb21c0439d45dd8f7e0a9c150880d00ca1b440be862c8bb71efc59b84db050a003c2ca840d0f32188489545c38f7e0a9c39b880d22262d2a2dec20705ea16ec00185bd0b7f044c2bf45bd88920dfc04387bf036207dc350857f0b7e17e436881a70e023bb42de45bf8362062c2df854b0b8315940d345bf97f61bfc1fa45bd8b1a08e2183c307031516ee0fa82ea80070bd435085bb05d6053c1a987b30b9e315c3b1850b0a7214ec09b86130886004c3e58cf51f36082c0cb8003047116ee17a83ed063e399c0e342f585ea154e1ca857e88473cf414a800f206e03b40f284230aa516e608281070c19) (ReplayFast.packedGroup 6 0x14e468b8425146a00543af81a905a6215c4668de50c9e18dc13d435785ee0d5c07442fb802a173c3db82fb12b21e140be84fd0c6624d4399860086af00540c885cf06ae25640be8e8101750d5e00a85cf07221edc3c5839305fd0c6617b819113f6116400a80e90b9e0bec4ac817d1d0208ba17dc5cf002a14e429d83910f6e1e2c3e5839309020bec04f42f783ea0a1e9898573263907ce0d081f2850307dc28b8f1a84b7148c292841707ee15bc126825a83a318f4441856f0d3106463ae90b903e9013617b801503220744026875d1dd1064602689a303e9058e00a838f0f91013600a82f705521d740c886d30cee1d7c7588163009a00543da86d31a8236e20b1c0150f6a19dc3af86d302c616320c8c75d06320c2a025c90511921c24486828703221ab4025404d802a0aa434187b517de25540268e9f0f164c0414092468633005417b87b503a20d5c2e78e71072214e41bf831909fa027a1bfd2a10f110d5e17b801503a20c3a0b1c01505521ed40b18e9f1d620a04284895508a61f2a1a9c17b0786103a1a8c3bb08190bde3ae857f01d31d7407442878c6a0acc482890b121a23245ea882b108e237c4348dc111b206447ea80eb0a4a470c20b83f7097a093412d835106c615ba074ca1701d21fba131ca05064228fa130c4391eda14fa074c0e905ea44b2074d12d15e62c046c5876304c628d41a982f714a203a414387e503520984468435394d6098c51a8d8b0b9e1d7c5808539084a42ac6234263802a362c2e7875f1602285c2b3857b159e14ec556853904c6120421287cb188e1b94463840316ba270a17ac0150f6e173c73385390a2a112417a4319802a146449a430796420ff217fc0130175098e2e7801525f2046e36c90308173046c00a838f139502a615d85170212035c05c80a8823700543db838f02360cac0e192c902fa098a17dc5f717f6100a17bce710b9e005497c811b019a1b6493742f597561f2a003c00700290bae897869a84d3000c1348206855736d43208868849b179c126429b8bfa1b44363901a852b288c844879f08e900563ae801485170cb40e0878f219d0a0e5708a5f195629da00ac57f002a44b2139c10f041509262b4854a848f07040b3411d856a0d8c08e82d0841b29ec50e908514a5082641f82b084070adc20341fd88aa21b20adc1a3049100563ae830b0eba005203ed2090a9500562bf8e71002a1d8c059807c8263158c556407d94a22a6421683ee80cb142c0ab81310c6500563ae801519ea1204046801519ea09cc00a8cf50bae01f40fa80650ebe056a0b5c3df07c205ac14140158ebe1d7400a41858c9a192c0d68831111e3b1c2c585250a4610ba00ac30b0f9201940fa80151cce173c0adc539084a1f4a00ac0150b9e023200ac75f0029034e0c284ac802b1d74046876301a607d403287c91ce214e4212828b0f0200543e941178986144a069c0bb03ea019404687c90a7210943e985391ce203343e48e0f20322eac8eb84490386091c16e851303fa4aac04c862a80fb33d41c486dd089219c429f406580ca01f4240808c8163280c1938a8480c3018437e853f087a034c4cb80b102b6045a03ec20d0b9e1bcc032806100c60c0406c807d0b0e004c1068295203201240ac820304120784498420d8b9e019403e830105ba08342c3406580fa0c0467a82df05ba033403281bd0b0d0a562e783010f6609cc67a82df0f1603344ac42738f660662106c1b30df1080e0248159041901f6105807d04720c8c0c5407d8602036403e91890ba6080c066848100c9080e2a082de80fb1d7403e40bd83be02f203ec295034e0364105818b00920c8c11c91890ba61d8c10580d900fa062c1918239019a0c0410182dd230a06cc129c6f900c9080e10580d900fa062c1918239060233d41cc8539087a1be44cb81df05f6080c0af827307b101f618082e105be094c03e42958a8602ea144d2b316362c1a141c1710a5909ee2e780030d421f2c0308063002639ca126c5e9079108de1d5866c8103020427442298d22000c1998229042a120c46a422991060cca111c6910006086434c82890d35087e331841f05c508761be83570b2e181a102c203040a1a0c024421b9fda01e20f1c5a9127907163b28002832b1db400140f381e6069a0aec15d1f520c1c0cb4179813a05963b2820682c316a4303415d9f5207da097c54f1c2503de57a80f714f5026603c913b264a086c80c4015a58246c40b340038afe0e5400182f5002a02642bf87a716b64a9401d85030d8d048e1f6853b16b6383c2a58fb31fbe11b2078c5690bee24d42fd85f907da14ec29c8e0f17f641d40f1859d09ca06ec1e5409985ea16ec04c80f0821f0c640c540f1827a0672072c6c707d6140c02d40a18aca062a010c0e5033900562bf82f50042140c041801500061a8408987a70eba1b4437f82eb210e1cf439c84b30cee03c4031807f049a1e34280846f095213ba010c2f50d42008430e861b014220342bf810f0da1028617a8021014217e42bf40a185ea008430e81a70afe067417a86a10eba1b4417587010141043648c8913076e207a03fc06300be1662010c10d00fe069c010819c80ff043400a800305ea01fc1758b5b02b901fe086800305ea04bc09182f5002a01fc0aec7b3258e142c187412f80060bd4097800f01fe15fa097c2f50d42))))) (q (q (q (ReplayFast.packedGroup 6 0xcc2938611003e04fc018874d120a05a43b4812082d3001c00f813f00621d3448588d902d217e42a584550eca24b20b4c0070e9a18d40898acd0a3a0582090c8c900022ffc0a08a7c8063007c3b28031024210ec0b4416f8d8e140c3c64121800e00c400f87a70eca00cc09f8af9152e04840b785f9172e1da42a580d515020ad41ad819f10be01d45348b5b019639a20cfc8c917aa0b44059853b0a7a402c2e68425083a0a946aa844d0d4231420b7c0071bb22b32090c007152e1d9457c89670c6a04fc0898a3302421d1c28e8523159a17e43b4854b15021154641896f06b612e446a88510d5a1abc5f38867033e12ec34a8354824318d409f81611afd00c6003801f0f4e1d94019813f0226048421d816f00a60aa410085f90ed200c42a585cb08aa087c46a8be317ce073c37680c707ea409477985c50a0611841f98204843f18d44648ba517aa00046528db510d22ffc7c68fd514de068c292842518ba0f3429c82b10b3e0ddc3be420182de07f602980ba82df1d9421d87a703fa23540b785f90a9611545f386ed018e0fd481286d90a063eac2ee81470e7d05be3b282010ed205ba100c7690ace27fc15a836519b227e20fec8c9000232743b48a1c8243001c00f812100a639a2090c007003e04fc86e8c17000e28cc3b28af907ba18d44648bd5193a1c24356874d000e2be44b38113120605843a382cf02420d8c0cf83e2803f184401985270322007c528874d120a23245ff8b01028318d43a68905174a3afc46486b5197a310c5de8777096e068c09283e30c85007e0038191003e1d344828ba514a22a6400080f90511007e0a0801f0066285c2b38acf01722c2a0e3c6c10eee08f432641ab97aa23dc69d83e281d314640744141832210ec0198cb10e9a167c0a0890481731efc05c8ff12685007e52881c7032200cc3a6890511922e945ea8a350352007c2ac8a98803f1d3448288c9146a06a45de8b01193a1a845bd8ba512ba00045418ebf17fe242c46c87df07ba1efc3038d3d003e0b94567884b035639bc0a38aad03c211e45ad8cb6803f23240d48b7b177a18d45d2895d1d7e147469e886905ca0bbc10187e71096109c7378567003d07863df86fb0e721cec281804c838f064430880330a4e071c52841cd895a21320e3c43b1b2a1d3478a8905125e166c51641ab817220342e686cb054e065403690150df506562858e99017106460038b0682df289453987af158d05860038903229e08d202ac769000e259c3b28af9091a143c35686af05de223418b880b05e2213c09f90dd14661d3448288c90c9e242c3ef8903022600cc2938055150239bc15a914f0b8e37048208c5e81f71aec2d58cb081d324d42a5401582fa0052026c2a1001d00ce0268033029e065c0f3857f01d205740038301038e067408985a9029e18d435a8c2f0eea0bf448c88cb177a32741638239053a09cc1e2899700d2119c95d40e983ce001c0e3819d022616a431a86b5032e30bc3ba891911962ef42908769060500ce003804d006628fc55e8ab9157e3454538800100f500ce003804d2242044c0198af10eca06446ca90b503c500ce00391210226145c09f804d01d20c843b287691b2a42d407d85a9006503ee00380e92242456c09f40e9809a448407481130b5232f48ac4071845a10a40ce404d80d20c3c026816f032e09cc026816f032e01c43df804d02ba0c04341934300360aa403580c306a63fac12a86fb00ee25940e6911080e311fc11c404d82de06740cb814f00e2044c3b28003040e15b4026823901f62ccc0d840fb800e065c3b2856d0006071c0ce81130a2e18d402980931dc901363b2856d0006044c28b863503520132038c071061d030e154801b0f7e0cc41a9820503c23e2449a8faa80e3001c07d850b02de053c31a819d032e071c03884250a5214cc2978869191623544898851186a0b4c10581a90472006c0fe803680e3001c07d816f029e18d40ce8197038e01ac0c580c31e1a08e40b080930b6a00fc03841618c6a4d0c00d86a10dda3b14607851708aa092207dc16f029e065c0b08007032a08640ce842b0406213429785330572071c388806b0316087c0d481ab059203ec100877d0416247c0b887e313cd087e15c82b716b2234442d82d71e560dd427b4201856607dc21282b9035203ec11c81190d064d0c00d8519243e1b243874161800e065c15a86130e8e18d40ce81c70402087c32588cf0fc2058429a421f832e065615a81950c25080600381c70a620b341658ed91dc505be0b78a3f04c62ad40038abd128e18443a689050002166c68f8a7083eb0ddc7148cba832304fc15a876914f105be890876501d210ec08985a91b2a145c09f85730ed200ce01989fe82c7001c5af40e9800e3a6a05cc50b1d8618cc30b8934809b322c463885121261942019c365229e43fa00ac38106a1001e0b1801503221edc0b78007009a00cc074875f040e08e40f387630172021c70d8281033900ce00a816f071e06440b186d300664be410081c3043d05be00a819102c60bdc0b7836105e905be0c8816305ee173c026816e82c707d40c8827b01d2058c143427b85ee1d7c13d8197029e0cbc0c885cf0ec6184c15a804d047206a43af800303160c7429d80b319a909ee3ae8af3009a0bdc0c880e9060e1d742e7876306320d5c29d82fb0166) (ReplayFast.packedGroup 6 0x57409d80b8805f001c00a813f006600bc0038015027e00dc05cc3fd1b7e11fa01bc00702ba0c043d483c50ed20aa436d840f043e04cc05f402f802a04fc003802f00670c6c139402f800e057400a87650ed204fc08983010f520f14017852b045a000c309814f0b4a0d943be89191196327411c82a90db6103c099874f030100be046800702ba00543b4813f1b7e1ea415486db043e044c18083c5081e04cc166803306420984505801d132500562bf802f002a2cb2017c57f005e001c0ae831b060e005401b8123045d00de003815d060e00cc117850b01724d0c06780c3006e132c12a811c8247142c9a180cf0186196c01b402f805e15fa088c1df2599033e233846922220072017cdc3002b11ec003c02f0a56005404980070eca000c103813f0ada044c31e80cf034e1474772402f819e00bc168811102b6158c0b983ed02c50446067806b005e0b441f680cf000e04fc3b48110819f001c01787a70ed217e400a812307a6033c0bec51f061d033e00385f905a20fb4067854a8247001c3d385f9024604e618780cb96b6032a091c00705a20fb416940f38226056c100851d0c7a0582017c069000e044c16882f5008e0234016c6751c5e111c70981390926141c1664015800e04fc016802f002a069c0fb80f3022614743b282070ada23dc42f818b0aca0cbc0d88053047103ce089852b045a16943b28003040e15b431e80f2802b00bc0358123005e0052091c9a3005f001c017813d02450316089850b018a2d545b3817d059504f62fc8f3d061e152c1a88554824701a4017c02d000e04fc2e587690eca044c091802f045a14ac10380030c2616941b2852b0efa244c433891b11c6184c0fb82190c7a03ac19c837b0a4a148c25e8417026308541aa85890d3900be09182d11a0200bc17d412385a2001c68087a90bf2152c06786ff183a174437183f4805f0b44003813f0ed20b5a016c02d00d600b400380690f520f1409d85f900760d44211402d800e1d943b4813f02260b44016802f0a56069c2b682070006184c28e863d06ca3b92017c2d1000e00b409e82d1000e268c016c7a9078a34040f5808c80370c2451f4007800e15fa00ac13d05a1001e00380bb066a001e00a831d05fa0b4400385fb0322294454c836f0e9a32ec482859f0b522f5455f81230059001e00a831d05fa0b440c88a5115320dbc00d874d197624142cf85a917aa2afc003802d8a7602cc144401b8322294454c836f063a0bf416883ed005e2afa00ac2fd05a20054567813107da3f3a00ac2d105fa0c7411280150809005e2bd8172802b0d4400b8047018a0fb433a850b0f7e124401684690596003c1508014802f03141f687bf002e0aa400d82cb02fa49e400a435182f61efc2858b6a844b08942bf433d8ac605ca088c6570221089652883190321001e29c84491c1e14ec09185f7000e2fec25286c50df61a7c1129074866b0bf4168833187da01aa062c50b0f7e3a04314817d126a1b8c15080c4865f0acc2c9431d8afe0644528874d120a00043038a8286331d34482800115050c5e36281e0861306a40008a7085fb01a42bf82d115d234046e342fb833e15d40b942f585ea023217bc59f10dd0bd616886771f750b5e680865722690b4e3d385f90f1a152c26e80ce85a3007c16982758eca16ec0cb852b04ea24644e784e284eb007c1698765029e065c2dd832f0ada00cc46582d082771e9c1e283090dfe089a078c13b04e903a607483b901e211ac00e42d3803e15fa168c1970c96109429587690c260d942a440f197c214648ff4007800e03c203fc00700fd0b3e003859c859b001c2d042cb800e166212fc00704bd02260038088804f001c0134041800e0102164c00706690b1e00383e8856f001c375429d800e4ab214bc007253d0a2600385a2850f001c4964281800e431a13dc007248109c600390a484db001c8be4263800e3dba11ec007216908d60038270843f001c1d04201800e2be20e9c00703a507a60038a68839b001c52741a9800e2af20d1c00715fd067e0038ae682e7001c555415b800e2b320a0c007073d047600386e88233001c5784055800e28ca025c0071501007e003804b003e291c57887690cae29e2025caf3003f001c0cf813f0226007c0198527009601545738765000e1d3448288c915fe1ae45ff890b1166237c4238635216a41fc57c916718ee15d40ad4055803e012c3a6890511922ffc0cf813f0066149c02a814115c50156089874d120a2e942d282410ed20e72025c007033e1d943888635027e044c00f80330a4e1d34482890b121a23245ea88d90fc62ffc1008ae715f20584384874700962a5c02a836d02e6016416783e70352068c0e6829680ab001c089874d0c6a1d940b0890511922be4384890d0fc6242c46c88df108e2f5411a835b162601640d1825b095a03ac35682ee8097001c0198527003e067c089813f0eca1d3448288c917fe08045738bd517861da4540804b0232169c1b1811d020a1fec059853d0a7613242d0404b800e00cc293801f033e044c09f87650e9a24144648bff040218d40b0851d159a1da454087a90a4614943a38af915ce242c46c871100aa012c53483c523d6083c48081e884032e9421d8d250b362b820ecc0071429067e00f90b882d309b40ec833c8243148c2d2849d0b1d00c6003848a803f)) (q (ReplayFast.packedGroup 6 0x5dc2cf85ad0b561a8437d853b0a720bbc2128b7b034212b443482c30056104c03c857b155a004c2218fad0442129434f403f80022bcc5ad913b06561efc7208afb0d921bec0f08195028d007e2a7853b003e14e2003c007032100de00081bd03662034129402f80020aa419b910d0cc22edc28485cd0db21bcc0bd8c1d215a3e241024007802200fc85c8a83005e1d344828903121a23245d2882b163e1f8c5ff8a6b15e60aec31a8db5038e01045808037110e045454c80e103ae0d7c41d8f4b000d010665e86b50b3e3e0a01bc0010e9a24145d282a9006d00fe85c8a83005e00e400881ed0e9a241448188c9174a20ac5798635038e2a641af883b0b3e16b42d58539084a193c27982c1014a061c35f403980020cb45ad8519206224d400785cd00c2152c27f846b0802086a01bc0370a72167c4068cb10c720e2c350806d21ad00de000874d120a232415483370c6a10947c6864f0d4210ec0cd9343040a106c0e7827700721c0a017d0b90a9e14e4212874d120a232401f8d58803f15a45ad824902560fc401f8cd70942026a00dc057178d00461628000800f16ac2d682b109764522000c0110002082c038813f021e000400381e70a5600440498071027e044c3b4861303161d9418f8207008208d4181863d0dde085448d80b70182238c111400180e2029c03d813f120e044c00081a90a2e1d9448588d900e204fc00382b7050e0a043338160800301ec0088071027e0c6c00f81130ed200bc000804b02b6241c1ad82b50a3a2414079886917aa3714764819b0cc6111c19e4001805e01c43b4807b003601c409f836f00220c6c00f8113120e03ec65d8905121624342d68ba517aa000448a88d90fc625343228a7300de0bbc22f8203117602cc717925e805f01c4008813f0636007c3b4807b000e029c025890706b60ad4429890b016623647178173006e00ba053c01b00e204fc03d801106361da40038907120a2e9485b876501ed01ee0388011027e389418d874d120a00043b48a6c80e315fc0038011153229440c88907120a2e9458d90eb000203e2037c8790286047c17240158bf22d6c880401180de057400880070afe005411c852b032e1da4309800111aa1d9410381e71652073c7b9406f80f61da403d8113002202e40378071034e147400381e7032e14ac309800106ca2354053831f040e18f42d9914f181202cc48981b10efa16a4717819c814f1d9403d4071800e00440f381970a561da4309800111aa029a037c01100e201bc3b4807a80df0044295800700f6044c11685a5032e184c03780b30172079c7178179036102e6008827500f5029e2fc87650a96270c103407b802215fa037c2b5037100760a980ee802300740e681d906421d340c880110eca03ca028c57303510046003801d039a0764190874d1216236400880378bf21d9462682868067159c0ad401d806e007419080330ed2285a019c01b003a0c8412f807b142d007601b8033003a1da485f4033803a1da402880a70a860d0c00d83dd0e9a03ec482890b12062e9445987df11b22c7c4a68d3d006628d494a896b14d6075417282b305d221c444a814b076a0a7c0378d2b053219bc05f83be80671d344828ba51a7a25344818b1f121623645ea80fb0ed2007c32381ed12d629ac1598db5142e0acc01940a7803a00443b4801b0e9a24144858ba511b2253407480511a7a03ec51a8a170eda25ac46f80070dce43ac57d888303a20ae40d540518c0e007600e8037827e294200ec01d0e9a2414000909e803b006c00880370e9a24144858ba517aa237c00088d9129a2dd400e8d3d00a208343b28a8280a303ec158883f000e2a0c3d58765078a17e43cc80f70dda1a945948265226d00de00d81ed003a00dc68b83dd000e1d3407d81f5120a242c5d28bd5000222cc46c894d16ea294c541876501ee470c35286ef0a8900de00e801b002207b41ee80070e9a03ec482890b174a2f5400088b311b2253469e8b7515061eac3b283c50bf21e6407b86ed0f8a1cac594401d82260c6200dc0071496006c05c87691601006e0038a4b07ae001c00f8a1108ee15ec0a48aa6802300c400383dd003a3ea4008801b148a254c5718a5f14523f2c505874d0566029c0d280d1120a242c48181f5174a236458f82ed01b6035c14f8c951a4218fc1f282ef0d761dd425a8b808037114400e80110616044c2d280c31f5203ec6588cbb0d7a0ddc1b2811307ba157c0284011803a3ea400f8647000e07b418581130022006c4a98ae314be282c3a680fb0566241448589031b6a07d45d28bd511b22c7c4a6803385e20bbc1728831006606bc61883e48067075c69082ed01b604d200dc033061600747d48037003500ce00e8fa9006500761858011003a038c51480a70d6d038e3b483070226169465d8365205900761858129078a0074034828f0119030e0039156817f11f438e40518ed2038c3a68903163e242c46c88b3120a345c529893b143a36d4178805103aa034443a889905da052c14f83b50cde01bc6958e4f08c502e653e80a7145d00de08985a502ba007c2b58d15029232c4352876d1b5500ce00f80070ad615d4019401b82261694008801f0ad615d401b81490036305a01bce0b14dd00ce5538149157100be2ba819e802b2c8423f8196800f001c00a813f006600bc00a813f000e) (q (ReplayFast.packedGroup 6 0xd7450640af80020cb405e407d8bf22e5c07685390a763ecc03e408f80222ffc53c8a6d1f3218d42688bbd038e22a42794071802229f454984d902a24b52030c0010f56017c36680630025007600e8031004e001c0388061017601ce00087ab0bf22e5c135904f013e3ef40e1838b05c50186018801d00020184031808a80e300043d5832b078a331c02f87650156073c366840900c611241ac801300e624643bb86a1013100760038031011e009c038801d0e9a02dc05d401d80021eac553856315922e5c085904f003a468c07a408f800e009c018874d015e023a05bc90b11b2241446485f90eca152c0208455195a2baa057c00100e2242c46c89051192010489d80130eca018c6ca8707206207ba047c031004e242c46c80070f562bb45088567159217e47d6854b204a1154436879880e300043d5832b078a1d94055840906b23a8c3a64031806201c4047806880e302bc0388a8d14ee137c5b7408f816e0232038c08d00d202bc013800702261d34482890b1206236458f80b715c629dc50580c114be0aec061808f158601c42c98a288187052403d80608183000466381cf0eca430a05bc0af0e9a2414000800702262e9469286a10d56072c4d140af80d2001c013874d120a23240578ae300822b7a057cba5022616943b28638804f009c0ec80b7015e001c00b81d9017200ca057c027000e02dc0ec80c1018602bc00b40c383b2159c0ad803b027903060ec8053002d02de0138030814717a40b6402d93f2288c50e8233143d009e01680bb005a268c1988026805b00040168027000e02dc3d385f90172028c2a580bf22760f4c37181012031028e003802d014602da05fc7a702de07aa05cc5f90f4e032c28f40b7804e023433a8fbb00d100b605b80bb000e00b40138081810204f205bc007005a009c057c3ed018a01aa016c02d0119023e561851d050500b60008027036a011c0038113005a01a2036c0431345009e0038765004e01b404780a780d6028e0be87a70bf204e2047c74d121623640038765004e01b46ca843b011e026c05d408f80021e9c285913b011e055a04dc7a70bf22e5c2a58ca71f6e057c23591a301fe03c204bc5f5151101b6003811308761d3465889050b4a2e94546817714ed009e013800700da04f4035406d804e01a202cc0012276004c1c587a90a3609542858059078e1b441f982dc80b3000489d801307161ea428d8251081a142c29c84930c3e1c84063403b800244ec0c787a90bf22e5c04f838b054e136c33c803b1f7e03bc1f98972808700043d483c5198e2fac19280ed041e3e22017c3690ef900a600083370f5200a4029913b0176012401b802f0bf20a8c1ea82dc8053000415487a92062023436c868323c1009e1ee80070eca365421d8113004e01643a68cb1120a240c2cf85ab0b5a23245d28b1f17fe1ddc02180291f06025a014c8df11920d141a388691b6a14942c0869d15d600a4516405980020aa419b8007004e1ea41ee87651b2a10ec089874d19622414481859f0b4a16ac2d688c9174a2c7c5ff877706b249f4204815507460f1c021836705de016433c86d10c5101664648bff15be0a0c0698a5e8087004453c81c706f1009e00087650876044c195818f0e9a32c448285a511922e9456f8f6115c1001e0038190803f19dc05340078146001c00f804312d62a0c54c830b160202bc3a6818d16de2414535859f0b522e9455f84d90d42026c00081c1055e462c01386628087000400f80a3000e2a0c54c835f008629ac44382bb01a228d46028afb0c7a16d455f8a17061a2ba41f68b0a80872a64021833f157d010e000835f12d61c4432386e1146a235c5b78905121624342d285ab0b5a2e943ef88d90fc62ba426c83ed142e2ab4021806d016e17241728059037e0f2205bc28d047e07e2053c6d50001007e00f912c80db0ea47a6401f800e01b4097801f017501b60368006814706440038a830146029c89680af061601c404dc00122764bac04d806102cd02be580874d120a237c5d290eb15f61b9c3ba8777226e356c31e83490b022c3a053d12d000e029c4d183ed0809029e04090b88147001c896830b025e007c774403f807e0c3a036c06d0119026e22480630d9e004c04cc00123ae091c331404d80021efc19584d31ae21b8c36684490b9a3fa429f84cf00f2127c331911105b6102c204817b0099024e00081b50656134c64c800d13be1d1407682cf0d8a0c5c37d8659215a128c026405f80020cac02f838d217a46c477340618002111c70980611c5d0206000913b2032018c366838b03861efc37182a70a02096413b827d01321b0c49a89490a6e30747028fe080f7000470984cd0395007e2b4801f0a9e383c29d854b010211b2038c7d1000101b600084471c2638bc00d806185ee1b0a02bc5d50001001e85f8007225900fe0008b5b16820922003c007032100ae3df800122762d6c0159111078217dc60e9101013e17340db908c80570004269832b227641f484880630db2027c0578934800f001c3a689051216240c46487df11b22c7c5ff802b25b229ac5418af3146a32dc02083dd057618d40ea8e35165e05a41768c9510d20ec426b8419014613041d981f307c900ae00080070e9a24144648bff174a42e489d8b5b003e2a0c5798a35142e010431a8e35160200fc54c8b6f09b2) (ReplayFast.packedGroup 6 0x3e7c05282c3098e0612022c01b012d00ae00d802b000d00be00c801b005e00ce0538068805f001c00d80d90b0e0c04017808d006602ea017c001000e006c06c85870602006401189a300621e9c2858199006e004c7fd8f9a8047000493f86c700ee406c08182f8803b20b445181ad008a334a00dc0010032001c180801d1ade0f14663802300361eac0c780ab00be10241c5802902ce3cd40f2827f0f3217e480c872680530184041401b80d202340008007003a0c046b780231ae21b3400d89a28047000400c801d000e35bc1e28301004600a43d5818f0156103c204813307160c3c03d80ba80530234011c001003200740038d6f078a011c18080230f56063c15680ab029a103c204813320020e2c009850500d62d0424840238002001c00e80191ade2fac023806d134603b45a0927f029a47f200ec01d00aa0064089800700de01fc00e8d3f0b52145c02583db0046441435a87750ae624643b28d9506e1008e00c8023003a014c017402380d20076000806f003200740da8149011a01cc39a401d80de07b4003802900fe012c88283db0c6a0074825809300221ad400c8113000e0c5415d8a070a3a322c63a8f9f1226167c2d685ab1b62015c0c184f2803b000400c80230f5617e489d801d013d008e0008543000e01bc03f86b50c6a012c2938019022601442d28241010a15d461789191236244c5d280230af2324494588b322ce20a44fe84d1058e0aec2558c8b0a4a148c21982671112222c377889b06d609340838120805300a400c4093a282001a03dc5f9013d01be03d806f00d501ee000806f000e0c046b880012062018c17f89a280df000400c800706020f1403b91eb02062faa00cc007003200fa00dc07b0035006600c8071000d0156049830e809701540034019809601bc00c806a80df000400c8099038242e400383010a323d4c0374019800202648d89001071a00640a4808a8133285c8b18001000e006485c83011ae240c403185cd0026056402484d50df1024e000867d0a21022e22486d9013101fe0f4831503b101be49a854c8033001c00c803e809f28341938a8e807f013c54c40358002175489d81df0366004c1528204806700045ad913b006e0b740a082a5040a077c16a402b9c4a0c9c0ec4019800e00d46b7802b0176001c01a8047005600cc180806b0002134c00c880d0b9a0e2c848908d1e8a44440db853708ca01e200cc0010f7e3b0c02b80191ac24b44800909b1e8900d60158033007e00d4035403f80561cd201ac00102364d0a015c00700de35bc0378033000e0c04015803f01260c3c000804700560d445a092d3011601fc2649001059600d4857408b80020d445a0804725a61efc7618c1d126a444471f9091086e1d12038ca350652285a01fc02b007d01be0039131055200cc3df8007060200ac1a985190b5e0c3a02ac9ff062a294a019c0331345014652f8315141500ce019804ba262001a019c08d0066001c50b83290af228a2019c0010d06033c03490310a0e110c2444017802e1dd2018c0012276268a017c13d0e4d00b62d6802e804f4b5435a8484803b018c8184017853a16a49254007803a0764019801d03b2005c00e81d9004e012c0188007005a01440008e250bf2068c5cb854b22761154233801300c601540a48e2f088e01e480386c3048a0bcc125932480ab04648b086351216236414b8668805b014400087650f5617e45cb927f0a960354136845501161e6414380630e16236c8188b4110ca01540f481d51da5007600e830f003a01ac00080070226009c00e80a9008201c4016828b0cfa01bc2d48bc1000248ec3ba406fa4b62a1a020c39714f900b601880070bf202a400e8113005a1d34482890b121a2e9445987e3008216a42b98270808302a40208007022603ec00e8031150e251c53884d906be0a4c5b78db100de0f9c2cf89231b5102a600e830f000e1d940208007004e00c400e80710106044c060874d01f624144568ba51b62030c2d48517052216dc30582ef141e298c15d80a90555030e0008a59156e0a541b98d3281830074003811314e229ec2d48256810700043d5832b078a331c5f5805f01561e3c7a986cd186e0d4c0e08193088a3ed4041827f08e23f343cc4071803a009c003811300e21d344828ba5206616a414e8a71156a0d7455c4071804e00740188007008201ac3a68905174a1eac0898765047a18e42cf85a9254a2adc27881dc8083009c23b801d8062009c003801d008201c43a68905174a02ec048c001172e44ec80c80630a261d94225859f03fe0b22047c0010382462c057826305b101f60008b9701da14e489d8117059101c60208027003a00c4223874d120a2e9470980010b3e20346f4844a8083009c00e8031000e1d344828903174a2c7c819859f0082143404886b5004e3a8413d404180fa001c00e874d00e20c4c4828ba5119202ec00881510082486a038c0270e9a24145d28071000d01f60038113004e00743a68905174a40cc2d685ab0b3e23245ff8903163e242c46c88b3006218442398057030601f42868091011e36c41ae82ef14aa12b431a82bb161d024653e8a93012229942278b9680fb00c4013801d0e9a24145d290330b3e015c0c18473000e044c2d685ab1192242c46c88b30c2201c4047807d016e1d3448288c90ace010456240b79402)))) (q (q (ReplayFast.packedGroup 6 0x1e9c3b4861306be17e43b282070c7a000c0898033033a1ddc28b891302720ce2019c0070056007c3b48613000a082c3b282070c7a2e5c06a80b9017e07dc06c809b167201d200fc007001a00ac089822d0b4a001410587650006062c00f81f709c6003483792a8803f001c0068017000a082c1168175006603ec01581130b4a1d94103863d00061da400f861304724aa41af891b1226247c471886710521f8c0758e33074e25440a283b3051a00fc3a38131095900fe00b8007007e010424c8497020a049c1aa80b5090d01062c8834d0d3900fe00382c305820d2c19984990b2100ce01580050066001c002803f00561d9410380030416001c11681130ed2001c006801703ee16943ba891b11c603ac489882910ce18f4309808706720d7c1d2903d069e041410882150426096a01fc00d002e001c01587650006044c103822d0b4a1dd448d88e301d6244c414814f0c7a1da4309803f034e0cec044851d180212c424c80a5020e042437b8332807f001c0068017000a082c01587650ed2184c1af82e70a4e000c0898207045a16943ba891b11c603ac48f87e3122620a443389191026232c0a78543007e08e47a5818b1aae06841918175074e25442128145076607c4407888d095a15dc29e8ec70166164407380fc807f00ac04680238032008a002c007005600fc06b8551000e001406d8239007e00ac06b81f70082069c089804b0eca081c1a0885f0085012e00383ed01590106015803f0102001201fc041007e361a021c59303150106003800d0056044c3b282070c7a000c3b48043010e00ec01fc0051a020232002c00700561d94103863d022600140d3851d007e035c0fb8041012a014c0c5823901be07541888769000e07dc30980871db63b4a020c007005600fc06b8113000a069c28e814f0f521d94103863d0006062c02080470aca06c4285851b019a016436c8013084a10e404185dd0496095476280a709b6013c03380868083001401581fd007f04a4002c00d000e00ac3b282070c7a000c08987690086021c002803b83c60672002c02b0f52001401d85f9018a0334031809e800b0234003822d00561da40c58043010e07dc30987a90eca081c31e80030226001401f823903aa32541888c931676235405185250a460ebc46f80eb045100fe1548683018a018c68d80ca800b00340038017005649fc1428473022608b42d287690316149c021808703ee184c2a1814f0f521d94103863d00061bb437a86f70f32178c304803f0472075418880a30766223444b8041095a0684002821508ad0106003814f1d8a207c76388b90b1500fe00d80cf018100f60068edf09b100ae003857e802f001c10c400d8a56001e0038769032200ac00b803d007e0c0403f8007008201840258d6f00de3cec6cd800c8057013400b8301007a001c015858701b2009407180c300da0144045402b802e0134293803d000e01846b783b90055013600b803d000e025c6b7858700de0134371848e802f005c038874d12162364459890511be2e94003834312d643ac57d8b010dce32c43bb8b29226e356c11d812504ca12bc104402b800e0104030805500de03d40278abf01a603bc80c9005005603dc0e9892081d3033480c40d380c600bc0364097804a19dc07c84c50dc6014404b401d819a034c00e802f203101c6890803d157e285c2bd8d01155900f60038769032203a401e912c80cf14dc03c90e301fd00f600b8d95087600f4579807100cd00f60748007007a448468a403d81d242fc01e80e98ed2001a01ec103002e36540858103000e03c4062803d226203ca01ec03d077203a40fd80f482172bcc01f806799621d342cf890500ce14e2079ccb10b3e03da074c041077203a40794103802e10ea000c29b00010406145800081ff087400040fb8a8e000207ccc0d00010036006800081ef1be400040f5a0fa0002079c3bd000103c6324800081df1b3400040e3855e0002070ccc70001036e0da8000807b00f400040d7831e0002069c5d90001034626a800080f301e400040ab81560002067d2d70001033689d8000819739d400040c5a0620002008c01109e5030e8c5800081832edc00040bda46a000205bd0f7000102c65a080008153308c00040a784fa000204cd1510001017602e8000812f2cfc00040939ff60002042d01b0001020e800800080ff3264000407b9ea60002037cba7000101b679c800080d33cd400040619a32000202fcbeb00010156195800080a30334000404f85ba0002025c2df00010116170800080830df4000403187160002017c1c3000100ae0dd8000804f06f400040258382000200dc337000100661968000802f1db4003c001000e0c0400c801b0b0e036400b81c1231646c413181370282093c088801d051601aa00ec2d90001005e008802b000e006c2c381ed0032044c027802f004a010435a801700d20c3c83289191236244c3088473064e232c64888b3125627fc50286351d5e2ef47c684d10a2e10ac052810d00390096008800700360364015802f0032009405880bb0af605443b289ff142202dc1158410804b00040088007003603642c383010a4e00ac017804f003207b40898473004602f44d18031213e009c96a86350baa00dc009859f00ba08c48198c2f00f2246448d8913004a104c4659167105201141938a070a3a) (q (ReplayFast.packedGroup 5 0x27411687ab0316003c0b3806903ca09fc3cc85f90b81003e00087ab00aa0f14055835300be14641138025018601dc00784e700f6366c2758d968037000401580110052001c000800d005603840e78009063e044c11686df060900460038009040e00ac089801b034e147400f8011004f000c00381f70aa23c6a008c7690002001c0068003003e00ac089801b034e14740a78009040e1bbc31e831f0c26021c19c881f05d631d448988e1042a08440168d5b092a004200fc00300020034003802b0226006c0d3851d0012081c377863d063e1da40708613039e0c1446a8ba511be23dc01682c30582088a00dc00d000600040038009040e1bbc18f802b0226006c11c801f036223e411687ab0ed217e4309818b061e2e5c135854b01aa027c22a8031004e07dc1888278804f00043d58055078a02ac204401f800200340018007003608e40a78009040e1bbc31e831f0056044c00f81f7192a23543b488c9174a237c3098f4b005a43e40d085250445007e00d802b00be03b405892bb000e000c0068001029e002410386ef0c7a0c7c0158113045a169483d8c2f09e21094137401b801a000c00380010056002410386ef063e044c00d801f036223e411687ab0ed217e4187803904d600dc8278fbf0089007e0018001000e00340f68543029e002410386ef0c7a0c7c015811308e6008c0fb801f0ed2184c0438027033a0d0428b88d506720bac63a8ec51a42244c1088431005a0042013cbc90189007e0038017001a000c11685a5031241ec47a8c2f09ea13e49468415019100263b2802a800b0004003800d063e01840a480870075000e000800703cd0006019806b000e007c00083ed036200cc05081a6800300cc03580070056044c01981a70a3a00141058765040e18f40c5800103ee036406f80090c261da40154001801a001c0c5814f0056044c01981a70a3a00141058765040e18f400187690c260d7c01a877d1232246c489891f1196324440f88e3014a037416180eb000208e41218d5520ae10941e4853d09f602cc0828171024d0006006800700561d940018113040e001410587690c260d7c01a877d1236238c075818b0066069c48f80dd029e147448980a512323244173801f0f4e07b4000880d0b9a009c152809318a206c422d81da806b001c0c58033034e167c2ed802b003e1e9c00280648003001c01587650ed2184c173818b0066069c00f80050416000c103811303da006400080350362012401f819b0132017409b80e50eb60504063805b0e5202f201fc007001a116c0a7851d0c7a3d2c63a88c711a20b045ae80dd037e076a019c00d000e0014105802b003e) (ReplayFast.packedGroup 4 0x4b411c4011801a000c0008007001600ac0078005041601f40748b5b019a167c2e6802f02fe3bf410b82390f22006404980770039003e001800d000e00ac00580050416038c11c8293001e1d9413488eb174a1da400d400f800e0712005c00d0006001c002814f0afe002c11c86b504161da4309800f1c55002e00080070afe0044009800b02b2012406880150175006e26c8612802700340018007001606c42bf81790459002e0008007001608e40028047029a053c31a857f09c6001c00680030d6a082c1ae803d1236109445992650925003e37781648017001c2bf800f001601ac0068007000615fc007800b015e062c08981a70a3a00640a786350d6a001410580cd00ae004c01b859f015202dc02e87751f3e0d6430980791232246c48f82c30582465c06e8413192222cc26883328017004400c85af07a2002a008c3cf0109003e0948007004615fa002c007005600241038011001e00143b48007000606c4377863d0226021c00d88e7034d006e0018001000e00340d8809d045a01cc01040058006001c0fb82070dde18f4089801b000a08e464a81d511b62194013851d034e2e5c3b4818b01aa184c1888ed28037001c001800d03ee081c31e822d000a0eb411c400f801a0004001800700220024103802b00aa0f14070801b0362))) (q (ReplayFast.packedGroup 3 0x5aa008c007001e00240088239029209740038003000200340158009040e003c0088239029206c404e822d000a17e42a58455195a23545d28769012100460068001000e000c103831f001607dc00291db0415003e003857f0ed2001c0068003002e15fc089814f0d6a002c0fb80050416184c043835d06be0e9481e81c91232246c489919711963244459886716b213441a7818707ed002e0158769001a000c003802b0226003c0d8800b000a082c3098011033a3e9c48c891b192222cc004820718122fd40d3810104710046000800d0006001c309800f0362002c002820b00120c7c10386ef013a08b400881a7011e) (q (ReplayFast.packedGroup 1 0x82c2398009063e081c31e818b01b200ac08985170b52078c3ba82bf057a246448d891f115e238c3f180eb1ab6126424a8417086a08dc29a8e470b62) (ReplayFast.packedGroup 0 0x11061e0004003800d0006005c008819d001e191c00581f7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466140 : (runProg 6 (evenMask 217) (s2466140,get4 s2466140 0) p2466140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h63 h64 h76 h115 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466140 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3403,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z992,(R Z4019 u76 76),Z992,Z992⟩,Z1629,Z2419⟩,⟨⟨(R u71 Z312 71),Z3617,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1156 71),Z4088,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,Z2691⟩,⟨⟨Z583,Z3854,Z583,Z583⟩,⟨Z1375,(R Z4164 u63 63),Z1375,Z1375⟩,Z2042,Z2841⟩,⟨⟨(R Z787 u76 76),Z3951,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1510,Z2281,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3463,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1037,Z4036,Z1037,Z1037⟩,(R u65 Z1679 65),Z2470⟩,⟨⟨(R u1 Z382 1),Z3677,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1198,Z4105,Z1198,Z1198⟩,Z1880,Z2753⟩,⟨⟨(R u6 Z650 6),Z3881,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,(R u57 Z2080 57),Z2886⟩,⟨⟨Z849,Z3969,Z849,Z849⟩,Z1532,Z2330,Z3295⟩⟩,⟨⟨⟨Z141,Z3519,Z141,Z141⟩,⟨(R u6 Z1077 6),Z4053,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z433,Z3761,Z433,Z433⟩,⟨(R u57 Z1234 57),Z4123,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1938 70),Z2771⟩,⟨⟨(R u7 Z691 7),Z3914,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1426 u76 76),(R (R Z2169 u108 108) u122 122),Z2911⟩,⟨⟨Z886,Z3985,Z886,Z886⟩,Z1565,Z2359,Z3311⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3575,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1118 7),Z4070,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u51 Z1763 51),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z490,Z3805,Z490,Z490⟩,⟨(R (R Z1319 u89 89) u122 122),Z4142,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1994 71),Z2800⟩,⟨⟨(R u71 Z730 71),Z3932,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R u44 Z2230 44),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z929,Z4001,Z929,Z929⟩,(R Z1610 u64 64),Z2381,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,(R Z4023 u76 76),Z1001,Z1001⟩,Z1635,Z2427⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3632,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1170,Z4092,Z1170,Z1170⟩,(R Z1846 u108 108),(R Z2695 u115 115)⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,Z1379,Z2051,(R Z2854 u115 115)⟩,⟨⟨(R u1 Z800 1),Z3955,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,Z2294,Z3198⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3477,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1053 u69 69),Z4040,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1699,(R Z2482 u108 108)⟩,⟨⟨Z391,Z3696,Z391,Z391⟩,⟨Z1207,Z4110,Z1207,Z1207⟩,(R Z1903 u69 69),Z2757⟩,⟨⟨(R u70 Z661 70),Z3902,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R u44 Z2119 44),Z2891⟩,⟨⟨Z860,Z3973,Z860,Z860⟩,Z1537,Z2335,Z3299⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3545,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u70 Z1091 70),Z4058,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,Z2548⟩,⟨⟨Z454,Z3776,Z454,Z454⟩,⟨Z1274,Z4128,Z1274,Z1274⟩,(R u70 Z1949 70),Z2782⟩,⟨⟨(R u7 Z700 7),Z3918,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1433,(R Z2196 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z895,Z3989,Z895,Z895⟩,Z1570,Z2363,Z3317⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3591,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1127 7),Z4075,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1777,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z512,Z3826,Z512,Z512⟩,⟨(R Z1344 u59 59),(R Z4146 u63 63),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2002 71),Z2804⟩,⟨⟨Z742,Z3936,Z742,Z742⟩,Z1491,(R u44 Z2234 44),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R Z949 u115 115),Z4007,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1614,Z2386,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1013,(R Z4028 u76 76),Z1013,Z1013⟩,Z1639,Z2435⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3641,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1178,Z4097,Z1178,Z1178⟩,(R Z1850 u108 108),Z2700⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,Z1383,Z2061,Z2859⟩,⟨⟨Z814,Z3959,Z814,Z814⟩,Z1522,(R Z2301 u61 61),(R u125 Z3241 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3495,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1057,Z4045,Z1057,Z1057⟩,Z1710,(R Z2486 u108 108)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3713,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1214,Z4114,Z1214,Z1214⟩,(R u6 Z1915 6),Z2761⟩,⟨⟨(R u70 Z670 70),Z3906,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1406,(R u44 Z2130 44),Z2899⟩,⟨⟨Z869,(R Z3977 u63 63),Z869,Z869⟩,Z1546,Z2343,Z3303⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3563,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1099 70),(R Z4062 u63 63),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1744,(R Z2566 u58 58)⟩,⟨⟨(R Z469 u76 76),Z3783,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R Z1292 u58 58),Z4132,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1965 7),Z2786⟩,⟨⟨(R u71 Z714 71),Z3922,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1451 u61 61),(R (R Z2221 u108 108) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u51 Z902 51),Z3993,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1579,Z2368,Z3321⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3608,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1142 71),Z4079,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1798 u115 115),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z522 u76 76),Z3830,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1354,Z4151,Z1354,Z1354⟩,Z2011,(R u51 Z2812 51)⟩,⟨⟨Z751,(R Z3943 u76 76),Z751,Z751⟩,Z1496,(R u44 Z2238 44),(R u125 Z3155 125)⟩,⟨⟨Z963,Z4011,Z963,Z963⟩,Z1619,Z2410,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1027 u5 5),Z4032,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1655 1),(R Z2459 u64 64)⟩,⟨⟨(R u1 Z373 1),Z3651,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1187,(R Z4101 u63 63),Z1187,Z1187⟩,Z1869,(R Z2721 u61 61)⟩,⟨⟨Z633,Z3876,Z633,Z633⟩,Z1387,(R u57 Z2072 57),(R Z2882 u52 52)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3963,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1528,(R u125 Z2316 125),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3510,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1069 6),Z4049,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1721,(R u57 Z2496 57)⟩,⟨⟨Z425,Z3737,Z425,Z425⟩,⟨(R u57 Z1226 57),Z4119,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1924 6),Z2766⟩,⟨⟨(R u70 Z677 70),Z3910,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2906⟩,⟨⟨Z878,Z3981,Z878,Z878⟩,Z1561,Z2351,Z3307⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3569,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1105,Z4066,Z1105,Z1105⟩,(R u51 Z1752 51),Z2583⟩,⟨⟨Z478,Z3789,Z478,Z478⟩,⟨Z1307,Z4137,Z1307,Z1307⟩,(R u7 Z1978 7),Z2793⟩,⟨⟨(R u71 Z723 71),Z3926,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,(R u44 Z2226 44),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u51 Z916 51),Z3997,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1584,Z2374,Z3328⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3613,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1803,Z2687⟩,⟨⟨(R u44 Z543 44),Z3837,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4160,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2025,Z2834⟩,⟨⟨Z769,Z3947,Z769,Z769⟩,Z1502,(R u44 Z2242 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z977 u52 52),(R Z4015 u76 76),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1624,Z2414,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3408,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z998,(R Z4020 u76 76),Z998,Z998⟩,Z1630,Z2420⟩,⟨⟨(R u71 Z313 71),Z3618,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1158,(R Z4089 u63 63),Z1158,Z1158⟩,Z1829,Z2692⟩,⟨⟨Z584,Z3858,Z584,Z584⟩,⟨Z1376,Z4165,Z1376,Z1376⟩,Z2045,Z2846⟩,⟨⟨Z792,Z3952,Z792,Z792⟩,Z1511,Z2283,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3465,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1041,Z4037,Z1041,Z1041⟩,(R (R Z1687 u105 105) u113 113),Z2471⟩,⟨⟨(R u1 Z383 1),Z3689,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1200,Z4106,Z1200,Z1200⟩,Z1890,Z2754⟩,⟨⟨(R u6 Z651 6),Z3897,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1392,(R u57 Z2081 57),Z2888⟩,⟨⟨Z854,Z3970,Z854,Z854⟩,Z1534,Z2331,Z3296⟩⟩,⟨⟨⟨Z161,Z3521,Z161,Z161⟩,⟨Z1079,Z4054,Z1079,Z1079⟩,Z1730,(R u57 Z2505 57)⟩,⟨⟨Z437,Z3762,Z437,Z437⟩,⟨(R u57 Z1235 57),Z4124,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1944 70),Z2776⟩,⟨⟨(R u7 Z694 7),Z3915,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,Z2170,(R u57 Z2926 57)⟩,⟨⟨Z889,Z3986,Z889,Z889⟩,Z1566,Z2360,Z3312⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3577,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1120 7),Z4072,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1768,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z493,Z3806,Z493,Z493⟩,⟨(R (R Z1320 u89 89) u122 122),Z4143,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1997 71),Z2801⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,(R u44 Z2231 44),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z935,Z4002,Z935,Z935⟩,(R Z1611 u64 64),Z2382,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,(R Z4024 u76 76),Z1002,Z1002⟩,Z1636,Z2430⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3633,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1172,Z4093,Z1172,Z1172⟩,(R Z1847 u108 108),(R Z2696 u115 115)⟩,⟨⟨(R Z602 u5 5),Z3862,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1380,Z2054,(R Z2855 u115 115)⟩,⟨⟨(R u1 Z802 1),Z3956,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1518,(R Z2297 u61 61),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3486,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1054 u69 69),Z4041,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1701,(R Z2483 u108 108)⟩,⟨⟨(R u65 Z396 65),Z3707,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1210,Z4111,Z1210,Z1210⟩,Z1905,Z2758⟩,⟨⟨(R u70 Z664 70),(R Z3903 u76 76),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,Z2122,Z2892⟩,⟨⟨Z863,Z3974,Z863,Z863⟩,Z1539,Z2337,Z3300⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3546,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1093 70),Z4059,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1741,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z457,Z3778,Z457,Z457⟩,⟨Z1275,Z4129,Z1275,Z1275⟩,(R u70 Z1950 70),Z2783⟩,⟨⟨(R u7 Z703 7),Z3919,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1440,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3052⟩,⟨⟨Z896,Z3990,Z896,Z896⟩,Z1571,Z2365,Z3318⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3593,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1129 7),(R Z4076 u63 63),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1783,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z516,Z3827,Z516,Z516⟩,⟨(R Z1345 u59 59),Z4148,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2003 71),Z2805⟩,⟨⟨Z745,(R Z3937 u63 63),Z745,Z745⟩,Z1492,(R u44 Z2235 44),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R Z950 u115 115),Z4008,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1616,Z2393,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,(R Z4029 u76 76),Z1019,Z1019⟩,Z1640,Z2437⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3642,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1181,Z4098,Z1181,Z1181⟩,(R Z1851 u108 108),Z2703⟩,⟨⟨(R Z627 u69 69),Z3873,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1384,Z2063,Z2863⟩,⟨⟨(R u65 Z821 65),Z3960,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1523,(R Z2302 u61 61),Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1060 6),Z4046,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1715,(R Z2487 u108 108)⟩,⟨⟨Z421,Z3716,Z421,Z421⟩,⟨(R u57 Z1220 57),Z4115,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1918 6),Z2762⟩,⟨⟨(R u70 Z673 70),Z3907,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1408,(R u44 Z2132 44),Z2901⟩,⟨⟨Z873,(R Z3978 u63 63),Z873,Z873⟩,(R Z1556 u63 63),Z2345,Z3304⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3564,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1100 70),Z4063,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1745,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z471 u76 76),Z3784,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R Z1293 u58 58),Z4133,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1967 7),Z2790⟩,⟨⟨(R u71 Z717 71),Z3923,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1452 u61 61),(R (R Z2222 u105 105) u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u51 Z905 51),Z3994,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1581,Z2369,Z3323⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3610,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1144 71),Z4080,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,Z2684⟩,⟨⟨Z528,Z3832,Z528,Z528⟩,⟨Z1356,(R Z4152 u63 63),Z1356,Z1356⟩,Z2013,(R u51 Z2813 51)⟩,⟨⟨Z755,(R Z3944 u76 76),Z755,Z755⟩,Z1497,(R u44 Z2239 44),Z3158⟩,⟨⟨(R Z973 u52 52),Z4012,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1620,Z2411,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3454,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1031,Z4033,Z1031,Z1031⟩,(R u1 Z1659 1),Z2463⟩,⟨⟨(R u1 Z376 1),Z3661,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1191,Z4102,Z1191,Z1191⟩,(R Z1874 u5 5),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3877,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1388,(R u57 Z2074 57),(R Z2883 u64 64)⟩,⟨⟨Z845,Z3964,Z845,Z845⟩,Z1529,(R u125 Z2318 125),Z3291⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3512,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1071 6),Z4050,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1722,(R u57 Z2497 57)⟩,⟨⟨Z427,Z3739,Z427,Z427⟩,⟨(R u57 Z1229 57),Z4120,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1925 6),Z2767⟩,⟨⟨(R u70 Z679 70),Z3911,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2907⟩,⟨⟨Z880,Z3982,Z880,Z880⟩,Z1562,Z2356,Z3308⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3570,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1110,Z4067,Z1110,Z1110⟩,(R u51 Z1754 51),Z2586⟩,⟨⟨Z480,Z3792,Z480,Z480⟩,⟨Z1312,Z4138,Z1312,Z1312⟩,(R u71 Z1988 71),Z2794⟩,⟨⟨(R u71 Z726 71),Z3929,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1482,(R u44 Z2227 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z919,Z3998,Z919,Z919⟩,Z1586,Z2377,Z3331⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3614,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1152 71),Z4085,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1804 44),Z2688⟩,⟨⟨(R u44 Z545 44),Z3839,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4161 u63 63),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2028,Z2835⟩,⟨⟨Z775,Z3948,Z775,Z775⟩,Z1505,(R u44 Z2243 44),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z978,(R Z4016 u76 76),Z978,Z978⟩,Z1625,Z2415,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3412,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z999,(R Z4021 u76 76),Z999,Z999⟩,Z1632,Z2421⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3619,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1163,Z4090,Z1163,Z1163⟩,Z1831,Z2693⟩,⟨⟨Z590,Z3859,Z590,Z590⟩,⟨Z1377,(R Z4166 u63 63),Z1377,Z1377⟩,Z2048,Z2847⟩,⟨⟨(R u1 Z795 1),Z3953,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2287,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3467,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1043,Z4038,Z1043,Z1043⟩,Z1693,Z2475⟩,⟨⟨(R u1 Z385 1),Z3690,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1202,Z4108,Z1202,Z1202⟩,(R Z1900 u69 69),Z2755⟩,⟨⟨(R u6 Z653 6),Z3898,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1393,(R u57 Z2083 57),Z2889⟩,⟨⟨Z856,Z3971,Z856,Z856⟩,Z1535,Z2332,Z3297⟩⟩,⟨⟨⟨Z163,Z3524,Z163,Z163⟩,⟨(R u70 Z1086 70),Z4055,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,(R u57 Z2506 57)⟩,⟨⟨Z440,Z3763,Z440,Z440⟩,⟨Z1269,Z4125,Z1269,Z1269⟩,(R u70 Z1946 70),Z2780⟩,⟨⟨(R u7 Z695 7),Z3916,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1429,(R u44 Z2172 44),(R u57 Z2927 57)⟩,⟨⟨Z892,Z3987,Z892,Z892⟩,Z1567,Z2361,Z3313⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3579,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1122 7),Z4073,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1773,(R Z2593 u122 122)⟩,⟨⟨Z496,Z3817,Z496,Z496⟩,⟨(R Z1321 u122 122),Z4144,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1999 71),Z2802⟩,⟨⟨Z735,Z3934,Z735,Z735⟩,Z1488,(R u44 Z2232 44),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R Z947 u115 115),Z4005,(R Z947 u115 115),(R Z947 u115 115)⟩,(R Z1612 u64 64),Z2383,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,(R Z4025 u76 76),Z1003,Z1003⟩,Z1637,Z2433⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3635,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1174,Z4094,Z1174,Z1174⟩,Z1848,(R Z2697 u115 115)⟩,⟨⟨Z609,Z3864,Z609,Z609⟩,Z1381,Z2059,(R Z2857 u115 115)⟩,⟨⟨(R u1 Z804 1),Z3957,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1519,(R Z2299 u61 61),(R u125 Z3239 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3488,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1055 u69 69),Z4043,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1705,(R Z2484 u108 108)⟩,⟨⟨(R u65 Z399 65),Z3708,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1212,(R Z4112 u63 63),Z1212,Z1212⟩,(R u6 Z1912 6),Z2759⟩,⟨⟨(R u70 Z667 70),(R Z3904 u76 76),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,Z2124,Z2895⟩,⟨⟨Z866,Z3975,Z866,Z866⟩,Z1540,Z2339,Z3301⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3547,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1095 70),Z4060,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1742,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z466,Z3780,Z466,Z466⟩,⟨Z1277,Z4130,Z1277,Z1277⟩,(R u70 Z1951 70),Z2784⟩,⟨⟨(R u7 Z706 7),Z3920,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1442,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z897,Z3991,Z897,Z897⟩,Z1573,Z2366,Z3319⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3596,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1130 7),Z4077,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1795 u115 115),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z519,Z3828,Z519,Z519⟩,⟨(R Z1346 u59 59),Z4149,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2004 71),Z2806⟩,⟨⟨Z746,(R Z3938 u63 63),Z746,Z746⟩,Z1493,(R u44 Z2236 44),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z951,Z4009,Z951,Z951⟩,Z1617,Z2395,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,(R Z4030 u76 76),Z1022,Z1022⟩,(R u1 Z1644 1),(R u44 Z2442 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3644,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1184,Z4099,Z1184,Z1184⟩,Z1860,Z2704⟩,⟨⟨(R Z628 u69 69),Z3874,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,(R u57 Z2067 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3961,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,(R u125 Z2305 125),(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3508,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1063 6),(R Z4047 u63 63),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z422,Z3733,Z422,Z422⟩,⟨(R u57 Z1223 57),Z4116,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1920 6),Z2764⟩,⟨⟨(R u70 Z674 70),Z3908,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1410,(R Z2142 u58 58),Z2902⟩,⟨⟨Z875,(R Z3979 u76 76),Z875,Z875⟩,(R Z1558 u63 63),Z2346,Z3305⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3566,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1102 70),Z4064,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,Z2579⟩,⟨⟨Z474,Z3786,Z474,Z474⟩,⟨(R Z1294 u58 58),Z4135,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1968 7),Z2791⟩,⟨⟨(R u71 Z720 71),Z3924,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u61 61),(R u44 Z2224 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u51 Z907 51),Z3995,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1582,Z2371,Z3325⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3611,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1146 71),Z4081,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1800,Z2685⟩,⟨⟨Z529,Z3833,Z529,Z529⟩,⟨Z1365,Z4158,Z1365,Z1365⟩,Z2019,(R u51 Z2818 51)⟩,⟨⟨Z758,Z3945,Z758,Z758⟩,Z1499,(R u44 Z2240 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z975 u52 52),(R Z4013 u63 63),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1621,Z2412,Z3382⟩⟩⟩,⟨⟨⟨⟨Z35,Z3456,Z35,Z35⟩,⟨Z1032,Z4034,Z1032,Z1032⟩,(R u65 Z1670 65),Z2464⟩,⟨⟨(R u1 Z377 1),Z3663,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1193,Z4103,Z1193,Z1193⟩,(R Z1875 u5 5),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3878,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,(R u57 Z2076 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z846,Z3965,Z846,Z846⟩,Z1530,(R Z2324 u105 105),Z3293⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3515,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1074 6),Z4051,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z428,Z3746,Z428,Z428⟩,⟨(R u57 Z1231 57),Z4121,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1926,Z2768⟩,⟨⟨Z682,Z3912,Z682,Z682⟩,Z1419,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2909⟩,⟨⟨Z882,Z3983,Z882,Z882⟩,Z1563,Z2357,Z3309⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3572,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1113 7),Z4068,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u51 Z1758 51),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z481,Z3801,Z481,Z481⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4139 u63 63),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1991 71),Z2796⟩,⟨⟨(R u71 Z727 71),Z3930,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1483,(R u44 Z2228 44),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z925,Z3999,Z925,Z925⟩,Z1587,Z2379,Z3333⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3615,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1153 71),Z4086,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1806,Z2689⟩,⟨⟨Z548,Z3840,Z548,Z548⟩,⟨(R Z1373 u123 123),Z4162,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2033,Z2836⟩,⟨⟨Z781,Z3949,Z781,Z781⟩,Z1508,Z2276,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z986,(R Z4017 u76 76),Z986,Z986⟩,Z1626,Z2416,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3413,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1000,(R Z4022 u76 76),Z1000,Z1000⟩,Z1634,Z2425⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3620,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1168,Z4091,Z1168,Z1168⟩,Z1837,(R Z2694 u115 115)⟩,⟨⟨Z596,Z3860,Z596,Z596⟩,⟨Z1378,(R Z4167 u63 63),Z1378,Z1378⟩,Z2049,(R Z2853 u115 115)⟩,⟨⟨(R u1 Z798 1),Z3954,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2291,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3472,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1051 u69 69),Z4039,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,Z2476⟩,⟨⟨(R u1 Z386 1),Z3691,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1204,Z4109,Z1204,Z1204⟩,(R Z1901 u69 69),Z2756⟩,⟨⟨Z656,Z3901,Z656,Z656⟩,Z1394,Z2117,Z2890⟩,⟨⟨Z858,Z3972,Z858,Z858⟩,Z1536,Z2333,Z3298⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3531,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u70 Z1089 70),Z4056,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,Z2541⟩,⟨⟨Z443,Z3775,Z443,Z443⟩,⟨Z1271,Z4127,Z1271,Z1271⟩,(R u70 Z1947 70),Z2781⟩,⟨⟨(R u7 Z697 7),Z3917,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1430,Z2185,(R u57 Z2928 57)⟩,⟨⟨Z894,Z3988,Z894,Z894⟩,Z1569,Z2362,Z3314⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3589,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1124 7),Z4074,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,(R u51 Z2610 51)⟩,⟨⟨Z500,Z3823,Z500,Z500⟩,⟨Z1322,Z4145,Z1322,Z1322⟩,(R u71 Z2000 71),Z2803⟩,⟨⟨Z739,Z3935,Z739,Z739⟩,Z1490,(R u44 Z2233 44),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R Z948 u115 115),Z4006,(R Z948 u115 115),(R Z948 u115 115)⟩,(R Z1613 u64 64),Z2384,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3425,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R Z4027 u76 76),Z1004,Z1004⟩,Z1638,Z2434⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3639,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1176,Z4095,Z1176,Z1176⟩,(R Z1849 u108 108),(R Z2698 u115 115)⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,Z1382,Z2060,(R Z2858 u115 115)⟩,⟨⟨(R u1 Z811 1),Z3958,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1520,(R Z2300 u61 61),(R u125 Z3240 125)⟩⟩,⟨⟨⟨Z88,Z3491,Z88,Z88⟩,⟨(R Z1056 u69 69),Z4044,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1707,Z2485⟩,⟨⟨(R u65 Z405 65),Z3710,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1213,Z4113,Z1213,Z1213⟩,(R u6 Z1914 6),Z2760⟩,⟨⟨(R u70 Z668 70),Z3905,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1405,(R u44 Z2128 44),Z2897⟩,⟨⟨Z868,Z3976,Z868,Z868⟩,Z1545,Z2341,Z3302⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3550,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1097 70),Z4061,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1743,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z468 u76 76),Z3782,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R Z1291 u58 58),(R Z4131 u63 63),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1952,Z2785⟩,⟨⟨Z709,Z3921,Z709,Z709⟩,(R Z1450 u61 61),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3096⟩,⟨⟨Z898,Z3992,Z898,Z898⟩,Z1578,Z2367,Z3320⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3602,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1139 71),Z4078,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1796 u115 115),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R Z521 u76 76),Z3829,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R Z1347 u59 59),Z4150,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2005,(R u51 Z2807 51)⟩,⟨⟨Z749,Z3941,Z749,Z749⟩,Z1494,(R u44 Z2237 44),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z956,Z4010,Z956,Z956⟩,Z1618,Z2409,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1025 u5 5),(R (R Z4031 u63 63) u76 76),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1647 1),Z2444⟩,⟨⟨(R u1 Z370 1),Z3645,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1186,Z4100,Z1186,Z1186⟩,Z1866,Z2707⟩,⟨⟨(R Z630 u69 69),Z3875,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1386,(R u57 Z2070 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3962,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,(R u125 Z2310 125),Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3509,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1067 6),Z4048,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1720,(R u57 Z2493 57)⟩,⟨⟨Z424,Z3735,Z424,Z424⟩,⟨(R u57 Z1225 57),Z4118,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1923 6),Z2765⟩,⟨⟨(R u70 Z676 70),Z3909,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,Z2161,Z2904⟩,⟨⟨Z876,(R Z3980 u76 76),Z876,Z876⟩,(R Z1559 u63 63),Z2348,Z3306⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3568,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1103 70),Z4065,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u51 Z1749 51),Z2580⟩,⟨⟨Z477,Z3787,Z477,Z477⟩,⟨(R Z1295 u58 58),Z4136,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1977 7),Z2792⟩,⟨⟨(R u71 Z721 71),Z3925,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1475 u89 89),(R u44 Z2225 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u51 Z913 51),Z3996,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1583,Z2372,Z3327⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3612,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1148 71),Z4082,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1801 44),Z2686⟩,⟨⟨(R u44 Z540 44),Z3835,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4159,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2023,(R u51 Z2819 51)⟩,⟨⟨Z761,Z3946,Z761,Z761⟩,Z1500,(R u44 Z2241 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z976 u52 52),(R Z4014 u63 63),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1623,Z2413,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3458,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1035,Z4035,Z1035,Z1035⟩,(R u65 Z1673 65),Z2465⟩,⟨⟨(R u1 Z379 1),Z3670,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1196,Z4104,Z1196,Z1196⟩,Z1879,(R Z2749 u113 113)⟩,⟨⟨(R u6 Z648 6),Z3879,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R u57 Z2078 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z847,Z3966,Z847,Z847⟩,Z1531,Z2329,Z3294⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3517,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1076 6),Z4052,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z431,Z3756,Z431,Z431⟩,⟨(R u57 Z1232 57),(R Z4122 u63 63),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1935 70),Z2770⟩,⟨⟨Z686,Z3913,Z686,Z686⟩,(R Z1422 u76 76),(R (R Z2168 u105 105) u122 122),Z2910⟩,⟨⟨Z884,Z3984,Z884,Z884⟩,Z1564,Z2358,Z3310⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3574,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1116 7),Z4069,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u51 Z1760 51),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z484,Z3803,Z484,Z484⟩,⟨(R (R Z1318 u89 89) u122 122),Z4140,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1993 71),Z2797⟩,⟨⟨(R u71 Z729 71),Z3931,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1485,(R u44 Z2229 44),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z926,Z4000,Z926,Z926⟩,(R Z1609 u64 64),Z2380,Z3335⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3616,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1155 71),Z4087,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,Z2690⟩,⟨⟨Z580,Z3841,Z580,Z580⟩,⟨(R (R Z1374 u89 89) u123 123),Z4163,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2039,Z2840⟩,⟨⟨(R Z786 u76 76),Z3950,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1509,Z2278,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z991,(R Z4018 u76 76),Z991,Z991⟩,Z1627,Z2418,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466140 ok2466140)
