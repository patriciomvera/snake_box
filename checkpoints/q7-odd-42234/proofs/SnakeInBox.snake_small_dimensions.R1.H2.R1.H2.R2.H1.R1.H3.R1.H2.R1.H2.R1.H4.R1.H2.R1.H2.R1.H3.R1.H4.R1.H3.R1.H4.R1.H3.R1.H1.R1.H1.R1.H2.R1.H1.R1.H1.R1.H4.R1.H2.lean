import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3522851) (lf 155655) (lf 155655)) (node (lf 89462576903014139050622984) (lf 16912449560) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042021443) (lf 6913024035)) (node (node (lf 1433759) (lf 3391829) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 125358553464916) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 129758144315562)) (node (node (lf 84626873552489231146975240) (lf 3416479) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339772813337) (lf 48933972369429) (lf 1144046262788145326)) (node (node (lf 2214846489) (lf 14227767303) (lf 2214846489) (lf 2214846489)) (lf 103916399665309) (lf 12765570287405265141786) (lf 140203773386943))) (node (node (node (lf 873787397950718084) (lf 3211569) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994520702001000833058) (lf 100067638165556) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412670172895966150788) (lf 6913024071)) (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (node (lf 7583703087) (lf 14630568026) (lf 7583703087) (lf 7583703087)) (lf 14832771277) (lf 68727060930605)) (node (node (lf 120407194837147) (lf 1089553) (lf 120407194837147) (lf 120407194837147)) (lf 8120639513) (lf 48934106587159) (lf 9445818464107209818288)) (node (node (lf 6644129827) (lf 16912449543) (lf 6644129827) (lf 6644129827)) (lf 4228309039) (lf 139103053717661) (lf 3293443))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 1053944578930204834) (lf 117659958689846) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 48933166964805) (lf 8121016361)) (node (node (lf 46732801155093) (lf 3359083) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691405347) (lf 17046683750) (lf 3691405347) (lf 3691405347)) (lf 7449862223) (lf 132507057823917)) (node (node (lf 2214830101) (lf 14630469637) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051498) (lf 48934106603545) (lf 17249018073)) (node (node (lf 99517145063587) (lf 14228267092) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 52232909938767) (lf 3260685))) (node (node (node (lf 1417373) (lf 3162439) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 131953878499386) (lf 12684992683) (lf 12684992683)) (lf 58829979623499) (lf 59930565173323)) (node (node (lf 47830836387863) (lf 3424627) (lf 47830836387863) (lf 47830836387863)) (lf 103915996881045) (lf 101553901283135817486237712) (lf 69826572574767)) (node (node (lf 2080595991) (lf 139271) (lf 2080595991) (lf 2080595991)) (lf 4094124061) (lf 103972048106303450790821912) (lf 140754468831420)) (node (node (lf 30239724199971) (lf 16912621692) (lf 30239724199971) (lf 30239724199971)) (lf 4765294659) (lf 1144036915530023070) (lf 3211543)))) (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 828759099802173604) (lf 102265856147496) (lf 828759099802173604) (lf 828759099802173604)) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 1187857) (lf 3359063) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 136353669906516) (lf 12819243183) (lf 12819243183)) (lf 5436448843) (lf 68727060930667)) (node (node (lf 84628054252200188107194376) (lf 3539325) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 8120639543) (lf 1531270608053633044) (lf 62129856716849)) (node (node (lf 270365) (lf 14630469639) (lf 270365) (lf 270365)) (lf 139100905971885) (lf 122610245001371) (lf 141304358969585))) (node (node (node (lf 303109) (lf 3227955) (lf 303109) (lf 303109)) (node (lf 102816082665643) (lf 117659824472116) (lf 102816082665643) (lf 102816082665643)) (lf 47834058006599) (lf 61029808365639)) (node (node (lf 5570224147) (lf 3440993) (lf 5570224147) (lf 5570224147)) (node (lf 7583703081) (lf 138553095848026) (lf 7583703081) (lf 7583703081)) (lf 15906611405) (lf 110016824881924623227781164)) (node (node (lf 102815008776339) (lf 11275378728) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297257) (lf 52232641372183) (lf 811059)) (node (node (lf 11476983971) (lf 196625) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 1135028616763637916) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020251173) (lf 128655075131446) (lf 3020251173) (lf 3020251173)) (lf 119311039013061) (lf 7584129065)) (node (node (lf 83418980840616371454885892) (lf 3539307) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 92484965266054652776169490) (lf 139653681234026) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14966972619) (lf 139104127590573)) (node (node (lf 10537361557) (lf 835589) (lf 10537361557) (lf 10537361557)) (lf 11584834533905444192282) (lf 66526426882121) (lf 140754200232120)) (node (node (lf 125906229436579) (lf 14630920282) (lf 125906229436579) (lf 125906229436579)) (lf 1144019321196298398) (lf 69825364451359) (lf 3211535))) (node (node (node (lf 385041) (lf 3162443) (lf 385041) (lf 385041)) (node (lf 12684992677) (lf 116561655005256) (lf 12684992677) (lf 12684992677)) (lf 12175328513094859710530) (lf 13355938164705535475786)) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366241058964) (lf 1080978823360118928) (lf 69826438324303)) (node (node (lf 6375596055) (lf 196615) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 136903762026697) (lf 69826438225983)) (node (node (lf 88859811084653856798556166) (lf 12080021528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5033746499) (lf 193520355442768) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 828759099802157192) (lf 119858042454056) (lf 828759099802157192) (lf 828759099802157192)) (lf 125907840311491) (lf 13134568224772871192612)) (node (node (lf 663569) (lf 3490135) (lf 663569) (lf 663569)) (node (lf 16040452267) (lf 125358687682646) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 59930565189709)) (node (node (lf 50031738724379) (lf 3441023) (lf 50031738724379) (lf 50031738724379)) (lf 3825639465) (lf 119311307415701) (lf 141303419363565)) (node (node (lf 1335331) (lf 835591) (lf 1335331) (lf 1335331)) (lf 1135011022429913244) (lf 120960977551514) (lf 141304291852528))) (node (node (node (lf 1351813) (lf 3473717) (lf 1351813) (lf 1351813)) (node (lf 129205167038635) (lf 128654940913716) (lf 129205167038635) (lf 129205167038635)) (lf 98530627489893313900199942) (lf 7584145509)) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 131956697071716) (lf 132503030833321) (lf 132503030833321)) (lf 5436465223) (lf 132507057873069)) (node (node (lf 837756402579759250) (lf 12214902838) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858475176) (lf 12617996333166656798742) (lf 2040023)) (node (node (lf 29140078338083) (lf 12080021521) (lf 29140078338083) (lf 29140078338083)) (lf 69823216705583) (lf 6376087631) (lf 3383707))) (node (node (node (lf 900799099506311300) (lf 3440961) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4094042157) (lf 139650191573046) (lf 4094042157) (lf 4094042157)) (lf 972891882211819716) (lf 8121098313)) (node (node (lf 117110136348821) (lf 3342701) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538661720085) (lf 138555109113976) (lf 33538661720085) (lf 33538661720085)) (lf 16040845519) (lf 9298240007367613317292)) (node (node (lf 14832345237) (lf 16107044869) (lf 14832345237) (lf 14832345237)) (lf 104466222637226) (lf 8120901717) (lf 25502392380)) (node (node (lf 125906229502117) (lf 1187942) (lf 125906229502117) (lf 125906229502117)) (lf 4094107681) (lf 122610245099727) (lf 3326223))) (node (node (node (lf 647215) (lf 3342667) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 13422608456) (lf 1433647) (lf 1433647)) (lf 120410282221763) (lf 13355938164155175485482)) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (lf 11437233557518980268054) (lf 5704933395) (lf 110620845065368920025317422)) (node (node (lf 10671579287) (lf 12080021511) (lf 10671579287) (lf 10671579287)) (lf 4094074909) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 100617059360931) (lf 14227767320) (lf 100617059360931) (lf 100617059360931)) (lf 97322144410151951708749891) (lf 1585318751787155488) (lf 3162395)))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 131952670539816) (lf 58827831877675) (lf 58827831877675)) (lf 125908377215173) (lf 15369535652)) (node (node (lf 1712273) (lf 3391835) (lf 1712273) (lf 1712273)) (node (lf 8781505959783715651750) (lf 136353804124246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758980293) (lf 68727060930661)) (node (node (lf 10404368998033204142098) (lf 57349) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 118761551593620) (lf 132507057660081)) (node (node (lf 2886000675) (lf 16107044871) (lf 2886000675) (lf 2886000675)) (lf 4228341815) (lf 121510733455517) (lf 3195139))) (node (node (node (lf 188423) (lf 3408183) (lf 188423) (lf 188423)) (node (lf 129205167022243) (lf 139650057355316) (lf 129205167022243) (lf 129205167022243)) (lf 963883583378350214) (lf 8121098343)) (node (node (lf 46730922074131) (lf 3424615) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959857203) (lf 15704342630) (lf 3959857203) (lf 3959857203)) (lf 6375989323) (lf 139104127639757)) (node (node (lf 1286173) (lf 14227767301) (lf 1286173) (lf 1286173)) (lf 33539064422427) (lf 1777753) (lf 1761463)) (node (node (lf 55528894308389) (lf 12482723857) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 8523604055) (lf 3293449))) (node (node (node (lf 9887797121271134814212) (lf 3490115) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315365933) (lf 119859250413626) (lf 7315365933) (lf 7315365933)) (lf 972891882211819656) (lf 13282196221107966115880)) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 7583965263) (lf 62129856929871)) (node (node (lf 2214846491) (lf 16912449541) (lf 2214846491) (lf 2214846491)) (lf 104466155389082) (lf 8120901705) (lf 141304224653501)) (node (node (lf 1368103) (lf 16107315312) (lf 1368103) (lf 1368103)) (lf 1441185969645944864) (lf 140202699612319) (lf 3277077))) (node (node (node (lf 1695889) (lf 3244369) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 138551887888456) (lf 7449485359) (lf 7449485359)) (lf 129206509461699) (lf 131407411765419)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552431766) (lf 6107586627) (lf 140203907735759)) (node (node (lf 14966579351) (lf 12482723847) (lf 14966579351) (lf 14966579351)) (lf 68723570810925) (lf 12765570287405265141786) (lf 17249067199)) (node (node (lf 26940786663461) (lf 835608) (lf 26940786663461) (lf 26940786663461)) (lf 111063963566275) (lf 6778806339) (lf 3522845))))) (node (node (node (node (node (lf 286727) (lf 3178789) (lf 286727) (lf 286727)) (node (lf 101716168335497) (lf 17046683672) (lf 101716168335497) (lf 101716168335497)) (lf 55531042054213) (lf 7181459523)) (node (node (lf 1695903) (lf 3424597) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 14227914836) (lf 7449600047) (lf 7449600047)) (lf 1053962173398221003) (lf 130857655943338)) (node (node (lf 84628054252200188107210772) (lf 3441021) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136309) (lf 1531272257522516036) (lf 1144045712696787118)) (node (node (lf 270367) (lf 14228185172) (lf 270367) (lf 270367)) (lf 139100906021045) (lf 122610379350219) (lf 1153061708313116862))) (node (node (node (lf 1089541) (lf 3244337) (lf 1089541) (lf 1089541)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412670172896167501956) (lf 6913024039)) (node (node (lf 5570207763) (lf 3342687) (lf 5570207763) (lf 5570207763)) (node (lf 3288703017) (lf 128657491050586) (lf 3288703017) (lf 3288703017)) (lf 15906513101) (lf 68726792429645)) (node (node (lf 102814874558611) (lf 196613) (lf 102814874558611) (lf 102814874558611)) (lf 66524279021593) (lf 52232641470535) (lf 1153054011731607728)) (node (node (lf 87650737709102135901454371) (lf 16912539772) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228309023) (lf 1135028616763703500) (lf 3326211))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 1053944579064422562) (lf 119858981978166) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5436416069) (lf 6912811049)) (node (node (lf 46732801187861) (lf 3391851) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405331) (lf 131957099724906) (lf 3691405331) (lf 3691405331)) (lf 14027448523) (lf 139104396091597)) (node (node (lf 4093911069) (lf 14630821978) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051482) (lf 5973401673) (lf 17249018041)) (node (node (lf 125905424130211) (lf 14362001425) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833775) (lf 69825364451415) (lf 3293453))) (node (node (node (lf 1679517) (lf 3211591) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 136351925076026) (lf 15906218155) (lf 15906218155)) (lf 58829979639883) (lf 59930564976683)) (node (node (lf 47832447000599) (lf 3473779) (lf 47832447000599) (lf 47832447000599)) (lf 103366442524836) (lf 132505178595529) (lf 69826438324327)) (node (node (lf 4228112411) (lf 1187847) (lf 4228112411) (lf 4228112411)) (lf 8389107771) (lf 119311441764553) (lf 140754468700348)) (node (node (lf 56628540137507) (lf 17046683665) (lf 56628540137507) (lf 56628540137507)) (lf 5033730115) (lf 1144036915261587614) (lf 3227927)))) (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 792726454291169416) (lf 109962437656616) (lf 792726454291169416) (lf 792726454291169416)) (lf 117111478853827) (lf 59930162520133)) (node (node (lf 139273) (lf 3408215) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 138552693194836) (lf 16040468655) (lf 16040468655)) (lf 5167996997) (lf 62129722712141)) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (lf 31339772715033) (lf 1531272257522401300) (lf 7584194609)) (node (node (lf 270361) (lf 14630838362) (lf 270361) (lf 270361)) (lf 139100905971869) (lf 122060556427466) (lf 141304224751857))) (node (node (node (lf 565253) (lf 3375413) (lf 565253) (lf 565253)) (node (lf 129204361732267) (lf 119858847760436) (lf 129204361732267) (lf 129204361732267)) (lf 56630687899719) (lf 61029808365607)) (node (node (lf 3422773267) (lf 3490145) (lf 3422773267) (lf 3422773267)) (node (lf 91882494582086001678942224) (lf 139652607492186) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8707854109071898132676) (lf 132507057873125)) (node (node (lf 120407194820755) (lf 12080021509) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280873) (lf 12617996333166656897094) (lf 679987)) (node (node (lf 93469629776035) (lf 1187864) (lf 93469629776035) (lf 93469629776035)) (lf 34638576148527) (lf 1135028616360984732) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094009387) (lf 131953610063926) (lf 4094009387) (lf 4094009387)) (lf 114912455598217) (lf 8121000009)) (node (node (lf 99516339626131) (lf 3178861) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (lf 16040714443) (lf 8855504637150434525356)) (node (node (lf 12684861595) (lf 1089638) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 48934106505241) (lf 2072701)) (node (node (lf 99517413531813) (lf 15301640209) (lf 99517413531813) (lf 99517413531813)) (lf 1144019320927797406) (lf 69825364418639) (lf 3244303))) (node (node (node (lf 647175) (lf 3195211) (lf 647175) (lf 647175)) (node (lf 15906218149) (lf 117661166649416) (lf 15906218149) (lf 15906218149)) (lf 113813212455107) (lf 13355938164705535475754)) (node (node (lf 84023517438318590189256710) (lf 3375481) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1499191) (lf 5839167571) (lf 69826438324271)) (node (node (lf 6375858207) (lf 1105944) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 119311374647496) (lf 210015244632158)) (node (node (lf 96218610196643) (lf 12214255640) (lf 96218610196643) (lf 96218610196643)) (lf 5570617411) (lf 1585318751787155488) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 125355600674856) (lf 1400875) (lf 1400875)) (lf 125908377182403) (lf 130307497435301)) (node (node (lf 1187977) (lf 3539287) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 14362132566) (lf 12819226791) (lf 12819226791)) (lf 7315497029) (lf 59930565189677)) (node (node (lf 50031738740763) (lf 3473791) (lf 50031738740763) (lf 50031738740763)) (lf 3825639449) (lf 121510330671253) (lf 141303419363537)) (node (node (lf 2617548835) (lf 1106022) (lf 2617548835) (lf 2617548835)) (lf 1135011022429847708) (lf 122060489179290) (lf 141304157634800))) (node (node (node (lf 1613957) (lf 3506485) (lf 1613957) (lf 1613957)) (node (lf 102816082649251) (lf 131953475846196) (lf 102816082649251) (lf 102816082649251)) (lf 98531217785703672605851654) (lf 8121016421)) (node (node (lf 84672462880915) (lf 3424613) (lf 84672462880915) (lf 84672462880915)) (node (lf 797232803100295312) (lf 136354743648356) (lf 797232803100295312) (lf 797232803100295312)) (lf 6376005711) (lf 139104127639781)) (node (node (lf 981871590655615122) (lf 12482723845) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 12617996332616565440534) (lf 2039991)) (node (node (lf 55528894275619) (lf 12080783412) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705567) (lf 8523604059) (lf 3178761))) (node (node (node (lf 368669) (lf 3522881) (lf 368669) (lf 368669)) (node (lf 7315267629) (lf 109963645616186) (lf 7315267629) (lf 7315267629)) (lf 7969930299079227113608) (lf 8121098281)) (node (node (lf 810733704834072708) (lf 3285391) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11363464596172608782372) (lf 139654620758136) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 14832607389) (lf 16107217008) (lf 14832607389) (lf 14832607389)) (lf 104466222637210) (lf 5973385241) (lf 208915598770236)) (node (node (lf 6641602578041397330052) (lf 15704342545) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4094042145) (lf 140202699612375) (lf 3178773))) (node (node (node (lf 9961593105864873607174) (lf 3391821) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719403) (lf 128656283091016) (lf 3288719403) (lf 3288719403)) (lf 129206375243971) (lf 131407546245323)) (node (node (lf 118209782145171) (lf 3473785) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579666835849238) (lf 6107619411) (lf 140203907735787)) (node (node (lf 12819095707) (lf 12080701492) (lf 12819095707) (lf 12819095707)) (lf 8389107765) (lf 52232909905947) (lf 1720444884026638398)) (node (node (lf 819750800968704134) (lf 14362001432) (lf 819750800968704134) (lf 819750800968704134)) (lf 13356277955) (lf 193519952724000) (lf 3195163)))) (node (node (node (node (lf 1335443) (lf 3440941) (lf 1335443) (lf 1335443)) (node (lf 58827026554915) (lf 136350717116456) (lf 58827026554915) (lf 58827026554915)) (lf 125908377247941) (lf 129757741613220)) (node (node (lf 1204243) (lf 3440987) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 138552827412566) (lf 1450033) (lf 1450033)) (lf 14832738507) (lf 62129722662989)) (node (node (lf 10404369013426501148690) (lf 1105925) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 66524279119897) (lf 120960574849172) (lf 1153054011731837136)) (node (node (lf 3422871587) (lf 16107233392) (lf 3422871587) (lf 3422871587)) (lf 4228341807) (lf 139103053766861) (lf 3219847))) (node (node (node (lf 319495) (lf 3424567) (lf 319495) (lf 319495)) (node (lf 837765199746654370) (lf 102266795671606) (lf 837765199746654370) (lf 837765199746654370)) (lf 963883583311200390) (lf 7584145481)) (node (node (lf 46732801122323) (lf 3457383) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187619) (lf 16107044966) (lf 3557187619) (lf 3557187619)) (lf 7449731147) (lf 139104127639725)) (node (node (lf 2214830107) (lf 14228168788) (lf 2214830107) (lf 2214830107)) (lf 34638576115739) (lf 5973401685) (lf 139654621479094)) (node (node (lf 55528894341157) (lf 12483436602) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 6376054815) (lf 3178765))) (node (node (node (lf 1286289) (lf 3178821) (lf 1286289) (lf 1286289)) (node (lf 90673421238059478307651620) (lf 125356808634426) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 972891882211803272) (lf 13282196226605524254760)) (node (node (lf 30238247673875) (lf 3482023) (lf 30238247673875) (lf 30238247673875)) (lf 11363464596172608667668) (lf 5436448841) (lf 62129856929839)) (node (node (lf 2214846487) (lf 16912523388) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 5973286937) (lf 141304224522429)) (node (node (lf 30239321546787) (lf 16643981329) (lf 30239321546787) (lf 30239321546787)) (lf 1441185969377509408) (lf 1144036915530088654) (lf 3293461))) (node (node (node (lf 1302663) (lf 3342673) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 139651399532616) (lf 3154468903) (lf 3154468903)) (lf 129207314800843) (lf 130857723322570)) (node (node (lf 48929945346069) (lf 3219847) (lf 48929945346069) (lf 48929945346069)) (lf 1515577) (lf 6107586579) (lf 140203907735727)) (node (node (lf 14966841503) (lf 12483354682) (lf 14966841503) (lf 14966841503)) (lf 68723570810909) (lf 1558297154224275482) (lf 141304358756543)) (node (node (lf 3288670247) (lf 15704342552) (lf 3288670247) (lf 3288670247)) (lf 1613893) (lf 6778806307) (lf 3408159))))) (node (node (node (node (node (lf 548871) (lf 3227941) (lf 548871) (lf 548871)) (node (lf 97318121808009) (lf 98967321215016) (lf 97318121808009) (lf 97318121808009)) (lf 55531042086981) (lf 7181459491)) (node (node (lf 1695919) (lf 3490133) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 128657088397396) (lf 11879702699) (lf 11879702699)) (lf 1053962173263995074) (lf 1941613)) (node (node (lf 84628054252196339615170568) (lf 3473789) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3825655849) (lf 1531272257522515988) (lf 1974385)) (node (node (lf 2214830105) (lf 14362001415) (lf 2214830105) (lf 2214830105)) (lf 139100906021037) (lf 122610379350171) (lf 141304359002361))) (node (node (node (lf 73733) (lf 3260721) (lf 73733) (lf 73733)) (node (lf 10994736881380318609451) (lf 109963242962996) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1630279) (lf 7449927751)) (node (node (lf 1812127763) (lf 3375457) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 131956025983066) (lf 62125695672361) (lf 62125695672361)) (lf 14832738501) (lf 68726792429613)) (node (node (lf 120407060603027) (lf 1089560) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974313) (lf 52232641470487) (lf 1153054011597390000)) (node (node (lf 11208532131) (lf 17046683655) (lf 11208532131) (lf 11208532131)) (lf 8523341879) (lf 995415378645057692) (lf 3350935))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 125356540198966) (lf 1417261) (lf 1417261)) (lf 110514274869385) (lf 8121098341)) (node (node (lf 83417800140907063963435012) (lf 3441003) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840803) (lf 136355146301546) (lf 3959840803) (lf 3959840803)) (lf 16040730831) (lf 139104396091565)) (node (node (lf 4093878293) (lf 15301640197) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 8120901719) (lf 16711884985)) (node (node (lf 99517413499043) (lf 14362484822) (lf 99517413499043) (lf 99517413499043)) (lf 860289795624386718) (lf 52232909938719) (lf 3326221))) (node (node (node (lf 1679533) (lf 3227975) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 138550948364346) (lf 11879686309) (lf 11879686309)) (lf 58829979607107) (lf 61030076801067)) (node (node (lf 47832446984211) (lf 3506547) (lf 47832446984211) (lf 47832446984211)) (lf 103366442524820) (lf 132505178579145) (lf 61030076833871)) (node (node (lf 6375596059) (lf 1105937) (lf 6375596059) (lf 6375596059)) (lf 33539064504365) (lf 136903762043093) (lf 139104060407996)) (node (node (lf 56628540203047) (lf 17046839422) (lf 56628540203047) (lf 56628540203047)) (lf 5570601027) (lf 6376071201) (lf 3277079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828755251310133384) (lf 116559507521576) (lf 828755251310133384) (lf 828755251310133384)) (lf 125907571876035) (lf 7315693637)) (node (node (lf 270353) (lf 3424599) (lf 270353) (lf 270353)) (node (lf 11745452199) (lf 139652204838996) (lf 11745452199) (lf 11745452199)) (lf 7315497035) (lf 62129722712109)) (node (node (lf 32437673631771) (lf 3383707) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136297) (lf 121510599237829) (lf 7583965233)) (node (node (lf 10805821584) (lf 15301640199) (lf 10805821584) (lf 10805821584)) (lf 851282596235411612) (lf 122060556427418) (lf 141304291885304))) (node (node (node (lf 1122437) (lf 3391797) (lf 1122437) (lf 1122437)) (node (lf 102815948431523) (lf 125356405981236) (lf 102815948431523) (lf 102815948431523)) (lf 56630687883331) (lf 56631493189671)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 15301656676) (lf 132503030849709) (lf 132503030849709)) (lf 1695823) (lf 139104396091627)) (node (node (lf 120409073901723) (lf 12080685108) (lf 120409073901723) (lf 120409073901723)) (lf 101717040857256) (lf 12617996333166656897046) (lf 203416228479026)) (node (node (lf 1351717) (lf 11274616849) (lf 1351717) (lf 1351717)) (lf 34638576148511) (lf 1826911) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234859) (lf 136351656640566) (lf 7315234859) (lf 7315234859)) (lf 119310502109321) (lf 8120999977)) (node (node (lf 117108525670547) (lf 3195245) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538661834773) (lf 138554572243056) (lf 33538661834773) (lf 33538661834773)) (lf 14966972615) (lf 9298240007368015970476)) (node (node (lf 14832345243) (lf 15704342533) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 66526426882073) (lf 25502392428)) (node (node (lf 125905692598437) (lf 15302008932) (lf 125905692598437) (lf 125905692598437)) (lf 4228358177) (lf 69825364418591) (lf 3260687))) (node (node (node (lf 385055) (lf 3244363) (lf 385055) (lf 385055)) (node (lf 15906349229) (lf 119860189937736) (lf 15906349229) (lf 15906349229)) (lf 120410416455883) (lf 13355938164705535279146)) (node (node (lf 84023517546408279781031942) (lf 3408249) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437260579666835947558) (lf 6107603027) (lf 69826438291535)) (node (node (lf 86441664369572614550798358) (lf 11274616839) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860061) (lf 136354006221012) (lf 210015244632126)) (node (node (lf 100616656707747) (lf 12482723864) (lf 100616656707747) (lf 100616656707747)) (lf 6644359235) (lf 193520355442720) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 32438747504683) (lf 11275124776) (lf 32438747504683) (lf 32438747504683)) (lf 117111747322053) (lf 15839568068)) (node (node (lf 1319057) (lf 3227993) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 128657222615126) (lf 16040452263) (lf 16040452263)) (lf 12249124497688531386436) (lf 68726792478797)) (node (node (lf 50031738707987) (lf 3506559) (lf 50031738707987) (lf 50031738707987)) (lf 8120639541) (lf 120960776315076) (lf 141303419347153)) (node (node (lf 2885984291) (lf 15704342535) (lf 2885984291) (lf 2885984291)) (lf 1135011022027194524) (lf 121510733455565) (lf 3162371))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 129204361715875) (lf 136351522422836) (lf 129204361715875) (lf 129204361715875)) (lf 113812943986883) (lf 6913040457)) (node (node (lf 1220629) (lf 3457381) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 138553766936676) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7449747535) (lf 130307900350669)) (node (node (lf 981886983952629915) (lf 12483338298) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638710399027) (lf 14967054551) (lf 2089175)) (node (node (lf 29140078370853) (lf 12214255633) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672815) (lf 6376087583) (lf 3211529))) (node (node (node (lf 630813) (lf 3547567) (lf 630813) (lf 630813)) (node (lf 4094009381) (lf 116560715481146) (lf 4094009381) (lf 4094009381)) (lf 936859236700815496) (lf 7583899689)) (node (node (lf 954848892909928580) (lf 3309935) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363464596172608782356) (lf 139654889193596) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1712209) (lf 62129856929895)) (node (node (lf 8117414157133615939732) (lf 16643981317) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 66526426865737) (lf 208915598770236)) (node (node (lf 8412490009117514285188) (lf 15704662122) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441185969646010416) (lf 122610245099679) (lf 3195157))) (node (node (node (lf 1302673) (lf 3178833) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 131954818023496) (lf 3288719399) (lf 3288719399)) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 963870385950048390) (lf 3506553) (lf 963870385950048390) (lf 963870385950048390)) (lf 11437260579116744491030) (lf 5839151171) (lf 132507192090831)) (node (node (lf 14966579355) (lf 12214255623) (lf 14966579355) (lf 14966579355)) (lf 8389107757) (lf 50033349713947) (lf 1720444884026638398)) (node (node (lf 819750800901554310) (lf 14630469656) (lf 819750800901554310) (lf 819750800901554310)) (lf 13624713411) (lf 6913040483) (lf 3244315)))) (node (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 138549740404776) (lf 58827831894059) (lf 58827831894059)) (lf 7822338331541218279556) (lf 129757741613220)) (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (node (lf 3288719405) (lf 139652339056726) (lf 3288719405) (lf 3288719405)) (lf 15906480331) (lf 62129722662957)) (node (node (lf 87421711769747) (lf 1089543) (lf 87421711769747) (lf 87421711769747)) (lf 3825541145) (lf 990910679573102740) (lf 1153054011731837104)) (node (node (lf 6644097059) (lf 16643981319) (lf 6644097059) (lf 6644097059)) (lf 4228341791) (lf 139103053766813) (lf 3227907))) (node (node (node (lf 581639) (lf 3506487) (lf 581639) (lf 581639)) (node (lf 1053937981860438178) (lf 109963377180726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 7584145449)) (node (node (lf 29139004497941) (lf 3211625) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187603) (lf 16643981414) (lf 3557187603) (lf 3557187603)) (lf 6375989319) (lf 139104396091621)) (node (node (lf 1946378261) (lf 14362001413) (lf 1946378261) (lf 1946378261)) (lf 32439015923739) (lf 48934106603593) (lf 2039929)) (node (node (lf 88255274378863047984037892) (lf 13422960712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866551) (lf 8523604047) (lf 3195149))) (node (node (node (lf 1417361) (lf 3195205) (lf 1417361) (lf 1417361)) (node (lf 11879686315) (lf 12483084346) (lf 11879686315) (lf 11879686315)) (lf 1663051) (lf 1925227)) (node (node (lf 47830433718291) (lf 3359091) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447573) (lf 7583965261) (lf 69826572574823)) (node (node (lf 4228128799) (lf 17046683653) (lf 4228128799) (lf 4228128799)) (lf 4094124085) (lf 8120901657) (lf 139104127525053)) (node (node (lf 30239724216359) (lf 16644186232) (lf 30239724216359) (lf 30239724216359)) (lf 1441184869865881632) (lf 1004422578034032798) (lf 3326229))) (node (node (node (lf 1433735) (lf 3227987) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 117661971955796) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 130857723322538)) (node (node (lf 31338296188951) (lf 3375485) (lf 31338296188951) (lf 31338296188951)) (lf 3825655861) (lf 102157552558725185994768402) (lf 140203773485263)) (node (node (lf 8191210140627843104918) (lf 13422362631) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 95509714816837451367415836) (lf 1558297154224209946) (lf 17114718431)) (node (node (lf 3288670245) (lf 16107044888) (lf 3288670245) (lf 3288670245)) (lf 46734143692867) (lf 7181492323) (lf 3522847))))) (node (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 6789194545579406164104) (lf 100066832859176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926090784102505085681668) (lf 106993846205060452603936802)) (node (node (lf 927837191354318982) (lf 3539285) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 131955623329876) (lf 11879702695) (lf 11879702695)) (lf 1679437) (lf 62129722712165)) (node (node (lf 84628054252200188107210760) (lf 3506557) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825655833) (lf 12544182333624451366932) (lf 7584211025)) (node (node (lf 2214830105) (lf 14362402902) (lf 2214830105) (lf 2214830105)) (lf 139100906021021) (lf 121510733373595) (lf 141304359002353))) (node (node (node (lf 172037) (lf 3309873) (lf 172037) (lf 172037)) (node (lf 96218878664867) (lf 116560312827956) (lf 96218878664867) (lf 96218878664867)) (lf 47833655337027) (lf 6912794663)) (node (node (lf 3422740499) (lf 3408225) (lf 3422740499) (lf 3422740499)) (node (lf 7583703085) (lf 136354072559706) (lf 7583703085) (lf 7583703085)) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 120409073885339) (lf 11274616837) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297269) (lf 47834326425623) (lf 811091)) (node (node (lf 11476967587) (lf 17046757502) (lf 11476967587) (lf 11476967587)) (lf 8523341871) (lf 1135028616763703452) (lf 3416479))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 3288703019) (lf 12214648886) (lf 3288703019) (lf 3288703019)) (lf 119310502125705) (lf 7584129097)) (node (node (lf 83418980732527781374738436) (lf 3457387) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840787) (lf 138554169589866) (lf 3959840787) (lf 3959840787)) (lf 13893198023) (lf 139104127590605)) (node (node (lf 10478020867438799962132) (lf 15301910628) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 11584825526706189451290) (lf 5973401625) (lf 141303956054201)) (node (node (lf 125905692565667) (lf 14630469649) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196298414) (lf 69825364451407) (lf 3162383))) (node (node (node (lf 918828892453732484) (lf 3342663) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12685025453) (lf 139650460008506) (lf 12685025453) (lf 12685025453)) (lf 12175256455500821782594) (lf 58830516477995)) (node (node (lf 47832447049751) (lf 3539315) (lf 47832447049751) (lf 47832447049751)) (lf 101167217803412) (lf 941365585509941392) (lf 61030076833839)) (node (node (lf 4228112407) (lf 1187975) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 136903762043081) (lf 2089087)) (node (node (lf 88858040197222780681601030) (lf 11274616856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6644342851) (lf 6376005665) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 117659019165736) (lf 828759099802173576) (lf 828759099802173576)) (lf 117111747289283) (lf 7315693605)) (node (node (lf 401425) (lf 3473751) (lf 401425) (lf 401425)) (node (lf 12819226795) (lf 119861129461846) (lf 12819226795) (lf 12819226795)) (lf 5436448837) (lf 68726792478821)) (node (node (lf 50029859676187) (lf 3408255) (lf 50029859676187) (lf 50029859676187)) (lf 66524279136281) (lf 121510599237781) (lf 13577312605488510795824)) (node (node (lf 10805805200) (lf 15301927012) (lf 10805805200) (lf 10805805200)) (lf 1135011022429913260) (lf 999920078253801626) (lf 141304291885296))) (node (node (node (lf 1220741) (lf 3424565) (lf 1220741) (lf 1220741)) (node (lf 129204227498147) (lf 12080431156) (lf 129204227498147) (lf 129204227498147)) (lf 56630687948871) (lf 13208364209366475784230)) (node (node (lf 10403094675) (lf 3309923) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849705) (lf 128658162139236) (lf 132503030849705) (lf 132503030849705)) (lf 5436465227) (lf 132507057873101)) (node (node (lf 120409073868947) (lf 12214255621) (lf 120409073868947) (lf 120409073868947)) (lf 136351858475188) (lf 12617969311018801217558) (lf 2089209)) (node (node (lf 29139809902627) (lf 11275477032) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705591) (lf 6376087639) (lf 3547567))) (node (node (node (lf 756683911430455428) (lf 3408193) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288703013) (lf 138550679928886) (lf 3288703013) (lf 3288703013)) (lf 119311039013001) (lf 6778593321)) (node (node (lf 117110136283283) (lf 3309933) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140480991253) (lf 139654083887216) (lf 29140480991253) (lf 29140480991253)) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 12684861589) (lf 15704563818) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 5973385289) (lf 208915598770236)) (node (node (lf 125906229469349) (lf 835601) (lf 125906229469349) (lf 125906229469349)) (lf 4228325409) (lf 105785658223678075989245982) (lf 3293455))) (node (node (node (lf 647199) (lf 3260747) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 125357748158536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509478091) (lf 13355929156955920744490)) (node (node (lf 100615985488019) (lf 3424633) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579666835947542) (lf 5704933443) (lf 69826438291503)) (node (node (lf 12819112095) (lf 11275395112) (lf 12819112095) (lf 12819112095)) (lf 4094074925) (lf 136354006221000) (lf 210015244501054)) (node (node (lf 100617059377319) (lf 13422362648) (lf 100617059377319) (lf 100617059377319)) (lf 6644392003) (lf 193520355377184) (lf 3522841)))) (node (node (node (node (lf 1335431) (lf 3260715) (lf 1335431) (lf 1335431)) (node (lf 58827026571307) (lf 128654135607336) (lf 58827026571307) (lf 58827026571307)) (lf 125907840344261) (lf 15839568036)) (node (node (lf 1450129) (lf 3359067) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 131955757547606) (lf 16040583343) (lf 16040583343)) (lf 14027432139) (lf 68726792478765)) (node (node (lf 10404224882845128286226) (lf 3539327) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 120960776315028) (lf 141303419347121)) (node (node (lf 6644080675) (lf 15704580202) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 139103053766869) (lf 3187075))) (node (node (node (lf 73735) (lf 3359031) (lf 73735) (lf 73735)) (node (lf 129205167055019) (lf 138550545711156) (lf 129205167055019) (lf 129205167055019)) (lf 118210990497987) (lf 6913040425)) (node (node (lf 29138736029715) (lf 3408231) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691421747) (lf 139653278580836) (lf 3691421747) (lf 3691421747)) (lf 5302214727) (lf 130307900350637)) (node (node (lf 981886983818403986) (lf 13422862408) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064487963) (lf 999917878962077846) (lf 2089143)) (node (node (lf 55528357437477) (lf 12215001142) (lf 55528357437477) (lf 55528357437477)) (lf 69823216672799) (lf 6376054863) (lf 3227913))) (node (node (node (lf 630829) (lf 3457347) (lf 630829) (lf 630829)) (node (lf 7315234853) (lf 117660227125306) (lf 7315234853) (lf 7315234853)) (lf 972888033719779464) (lf 8120770601)) (node (node (lf 954862087519248516) (lf 3342703) (lf 954862087519248516) (lf 954862087519248516)) (lf 11363446580124630417428) (lf 5436465225) (lf 69826572574827)) (node (node (lf 1302559) (lf 16644087928) (lf 1302559) (lf 1302559)) (lf 103366643761306) (lf 66526426865689) (lf 141304224653533)) (node (node (lf 8412526040113556504708) (lf 16107044881) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441185969646010400) (lf 140202699612367) (lf 3227925))) (node (node (node (lf 1433745) (lf 3211601) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 136352864600136) (lf 4228259887) (lf 4228259887)) (lf 120410416439491) (lf 130307900137643)) (node (node (lf 963870386419851398) (lf 3539321) (lf 963870386419851398) (lf 963870386419851398)) (lf 12819308727) (lf 5839151123) (lf 132507192090799)) (node (node (lf 12819095703) (lf 12214919222) (lf 12819095703) (lf 12819095703)) (lf 8389107741) (lf 1558297154224275530) (lf 17249067231)) (node (node (lf 1384489) (lf 15301640216) (lf 1384489) (lf 1384489)) (lf 13624729795) (lf 7181475939) (lf 3277083)))) (node (node (node (node (lf 1597603) (lf 3178801) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 139649252048936) (lf 58827831861283) (lf 58827831861283)) (lf 8412634141899923931268) (lf 7449927779)) (node (node (lf 1812111379) (lf 3277151) (lf 1812111379) (lf 1812111379)) (node (lf 3288719401) (lf 125358956118106) (lf 3288719401) (lf 3288719401)) (lf 14027432133) (lf 68727060930637)) (node (node (lf 102815008792731) (lf 1187845) (lf 102815008792731) (lf 102815008792731)) (lf 8120639529) (lf 1761367) (lf 1085498367919390896)) (node (node (lf 3422904355) (lf 16644104312) (lf 3422904355) (lf 3422904355)) (lf 8523341883) (lf 139103053717709) (lf 3260675))) (node (node (node (lf 1122439) (lf 3522871) (lf 1122439) (lf 1122439)) (node (lf 1053944579064430763) (lf 116560447045686) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120453701) (lf 8121016393)) (node (node (lf 46731190542357) (lf 3309929) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 16912449638) (lf 3959873587) (lf 3959873587)) (lf 7449731143) (lf 132507057823949)) (node (node (lf 4093878299) (lf 14362386518) (lf 4093878299) (lf 4093878299)) (lf 94902964506261946789871642) (lf 66526426882133) (lf 206716306915384)) (node (node (lf 95119098552483) (lf 14227767313) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866543) (lf 8523603999) (lf 3244301))) (node (node (node (lf 1679505) (lf 3342661) (lf 1679505) (lf 1679505)) (node (lf 11611234469) (lf 128655343566906) (lf 11611234469) (lf 11611234469)) (lf 43435877294147) (lf 61030211084363)) (node (node (lf 30238650343447) (lf 3391859) (lf 30238650343447) (lf 30238650343447)) (lf 101716973625493) (lf 7583965257) (lf 69826572574799)) (node (node (lf 6375612447) (lf 17046741118) (lf 6375612447) (lf 6375612447)) (lf 4094124077) (lf 66526426767385) (lf 140754468831452)) (node (node (lf 56628540153895) (lf 16912449553) (lf 56628540153895) (lf 56628540153895)) (lf 1597507) (lf 1144036915530088606) (lf 3162391))) (node (node (node (lf 1695879) (lf 3375445) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 1071986469458493610)) (node (node (lf 48932092846103) (lf 3391869) (lf 48932092846103) (lf 48932092846103)) (lf 31339772813353) (lf 1744981) (lf 140203773485231)) (node (node (lf 2214846489) (lf 13422878792) (lf 2214846489) (lf 2214846489)) (lf 103916399665325) (lf 1558295504352788506) (lf 17114718399)) (node (node (lf 2751766537) (lf 16643981336) (lf 2751766537) (lf 2751766537)) (lf 46734412128323) (lf 6913024067) (lf 3424547))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13d43cb4caf81c632b61cc82ee9957041c654c837121a1f9a653c68f0e9d329615f872c965b061405e81028f3323ec3cc479b8f3610045964ca383122c8659080729943038c2974c9f84aa093c1ee4c9d856e0bba64dc6710cd612342334c998d1e2c1a61bc6e3186d325e0c183a307b532561958210992702f416a4bb181822ec2648c18b0be1323e1ae83d6991b0c54645c2b906ba0b4a3ddc7bb00b1322663c89dc990f0dcc18a8c858ea22e9c39f4afd95fa23ba641cc6f13b932064e289ab18ff13ac63ec0c10a0931ee4e68c798c66274263bc31b0e7d2c7663789bc8f2f1e5c58e4c7593a231ce215852a98e31a3c3a64c6f8c7e2742636c0c105a931ae03986f10f9e228446a4c698432087c2bd857702220454232846116311dc61cf877090d323e4434439187ea1264210438f872201841c74c678ec61d842d08be698cb17d455e4c638ea223f43d8890b16113186251849f0c29317e5a6847e98bb129420e4c5b894a1082626cc4d18b6282c3248a6e98b719543238a1298b32a443188a9298af315c50c8a0b0c76285262bcc570caa190c55d4c5794ea18f45384c558c862742367c05d00be02643678724989b31345584c53862e31460248108989f2a742b28a8c989b29d43278a189897312c538864f1429312e31a8637141531262d98aa6965316745944c47862a1cfa622c53f176d310e135806698831e9c45385ec987f1a1430a4c3d929a1a3c4a24c3b970623b261cc26900cd30de1d2876c986b1eb44914c338f6222242954c318e9a30be5be88fc985b1ec44858bf2985716e46134c2986e61d42613c3a50edd30962dc8bf318472dcc2954c2191e2223260fcb330a5530764868888982f0e2c1c48c16972700a401382b71725306e0e78c198d56185a25ac4b30969305e36180668fa300ac013850a8f4b01cc3d287d0982b0da41a14c1389be17c2608c90b181f1ec445285ec981b13cc2d7857a97d72fac2854c0b910224044534c098f4e22042854c078b5a1dba602c18b0211300e1c1876498031afc0334bc9979225225ffc6ed0ed52fe657d875097cb2fa416d47ad83161eb42a38bf917ca25525fec6bd17f7106430a4be78d862f9a57dcafb105d2fe63d680e30e6624ba5fbcafb11052fd61de835297e716e43b74be58642009c0128be497e31dac5f7cb7d11491eb63d6873912792fb6149808697d7220c2f987a98f5222a2595cb2b12152fa6416884e896b12d43b5482d920220b2458c90111612f9e362806697cb1cfc0848be391ea1fb645687ec97c3106430c4bdf86b60d4a5eec6e30c5d2f6e1eb8ba1109d2f6620a851497af20dc5eac90d10992f2631989448f5b24f45e487ac97a71ea44774bd1903e1fc647c87f0979f23bc4788850979315745e447ad925e0c1c0c58027004a1eb40844bcd82f60f2a5e5c76f09821db23d6c7ed0f5a23d439f8bc98e6225525e3c07302321f243f9c8fb0fe52f165de882a978716e45e0c73f16fe1dba5dfc52b097e1daa5dec7b112161dba5ddc38306a52ee6170861a976f00ac0138bb0976b073c30b4bb38836019a5d8c4eb0a0d2ebe1b18750975b174423d85929757103c28a4ba98d92019a5d3c8ed174b240447f4ba391da2e863d388ff0ea12dae015802716d52e7e58a882a973b16cc3b74b9b97220b4a5ccc8eb0e7d2e5e23e8592906b1ebc41a4b8f971e22025cac6bd0e492e4e16b8b91905a2e3e3d388ed0e7d2e365bf873e97171eb44424b8985ae2e1e4428b85915a20ca5c1c90111012e063b68b7f91d62df6486890a901723a440548418f6221025bdc2b916f300a401382d696ef106422d4b758d661d825b9c88d11e224425b8c7cb10cb23a44324b6f8bfa1cb22e0c4f30b822db6217852a96d713b42834b49969220b25b4c7f7102f234c40b4b6785720da41694b65894a019a5a6c49b16992d8e15b890b12221ec43d4882b109a20ec16a83d701f20bba5b0c3e30916119c2048b5f90d223e442d4b5d8c32185c25386c100cd2d6e11c868296b317dc347866896af17dc3478b070cd22d5647e88c1921a23025a9c5f70ce12d4624e826300cd2d3e24e8590969b12743af4b4b84520d525a4c90111d92d1e07380e5160522ee46d88ba968b02d42824b4387f618525a0c0b505ad2cfe0a98352967b0d4c59dc17b0b192ce6097858c916b109426947ab8f5622d259bc0e305dd2cd60ef82ec96672cac4444b31895219ea597c7a7105a0b52596c79900192cae3d8887e962f00340dd8b169653166c0334b27870e2c3a592c387070a019a591c67d0d0609b424e806696431f2458fc0590f361ef258ec79500192c6e23e86809633003458bc0590f2a23e43dd4b15921a20da588cb110f8d2c4e4348b1191f221d2587c6bb0d72019a586c47b1617175c2c54b09875e1db2583c3730e9d2c1621a847707f12c0e0f181e516030034039879911f61f2257fc7c900e52bf63a68afb8f52240a57cc3f50cf52bde184873e95eb18e45234af3839e1862578ca2f0c7228ca577cae315ca0c240e78aed863e281a575ca830c722a1a574c53915b2145420c8ae78a8a15645354ae585f60b8c571c309062a2882570cadd15bf2acc55e863115952b7656e8aad0c722ac256ec6330c8a2aea56dc54515212b6656c85510a8a29f256cca890a762a6256bc02f015e0524098807500cd) (q (ReplayFast.packedGroup 6 0xadc51d4d5b8aca145a6abc99f010d35063978d198e6a2a62679c5f50bee2ae2652c14b0b2131066528c4119b91f1e47c87c699b30fd42404cbb805e053c5f34c178e5a31042954967928e305c516490b805e00cc28d48ab80e603a43e688d30fc9223615c82d291071cbc04489d111562c742cb89c113ca259c2dc89d90dba1dac275853b1222242c478890d11062234452852d0bda26ac07c8cce92cf1cbc455878b1a3122ae04489670a7226ac39789e50b72062c2f688ab115a24546138cd892cf353c6a089d9011233cc6ab89d10a3e259c4de854313c2026404b85b91ab61c7c3698cbd121624344528cba9ab71a1435589d50dc630c465e4d578a3e355c4e64d598d0a1d326abc9d10c6a355a6a0ccf30112147c6a089d10c76355e4b389bc9a833504679491f923e27426aac5691a99354e3a68d0d97ee140a676c8f1110531ee2a38ce2916723c44594963984214aa48fc63b13b11fae47887ea811302244ee88ef8e62271241bc2b718520bf441b4089938a022463d4837920620ec1774089938a33b44f28d0d13b22c7403b80750b2e27042a8873913a226dc184873f11da23bc475890111e2243442188df122220dc1e583a5186e27543568d190eb60224177876d056e0afc36989b3137619ec2c38bba81132c744b18089123e1db436986ed0cf619f42c3821306a626ec15f83490ede0bb40b280a50c562c0c277872c907f215441f4ced9a1a27646768c7b80b6017c2d589d10c6618fc4e689bd0ac62e1258ecb1d18f5259e04c809312ce01e422c845b081610ea6a8cb7f0ed52c7658e8d4f8e5e279258ecb1d1aa227643b38d531a9e346604c80970e4a01dc03c86ad0e063462681c5431a05354e6a7878b13b22c746a8ccbf1399353e02d805f0b5131ee4ee8c7b163b016c02f8b1d0b512e1631f8b849a8b1b4c3b64b859a9a26f258ecb85163a3512689c4f318e52c7658e8d129a9b02640498b7691b3236c46c4b1d9982276458e80990126016c02f89d10b4a353c22d8d4c9a9f10646a6c63b1379352e1fa8614970b01dc03c8b851a96277439787009a97352c4e84c3b9876140a6a5cb851729352623f8680970b016c02f86bd13a233044ee8b850b49330635e8099012e33025c2c63f0c2a10644de4885910a2e1416a4d47873e1db26a2cd1913b1350e071830719ba0e9467882ee9a230c4c63ac35d05720b525cac63913b12d1e1778b4705d91f2e3e58072963b272402d805f0b4a16a429c8b1d13ba15a42b289bd138a13cc2d78b9518ea14e44e8842b0a56224445689151a3234444f24c758b5e13cc4ec84df0bd222a4478888d18e92e562b489bd0f0a2e544ec8d418ad226f431d89d0972b026404b89d10c6a2e52666c6bd19892c764d5850d0a722c742b189c509e616bc66688f11a8133b63c38099012e33b26a0c8a919c5333604c8093111a333269fc5b319c534f645688aa9a771a243a64d398e7e2772664c01d025e332269bc1ad0c312d565aa866a9a632e9c3aa4d2f8826185265dccbb0bd9152669785491a571cbc4ee4ce989e6337265bccb705dd315634286168f4f0da43a845498a921b3e68689d88a9334bc2d685490f1227743d489aa8a9334bc2a48737136d178662a89ae8a9333a42f089c51a5e34c404c80970e5e277439186f313c20c2404c809701261c9436786850e9a23fc3d388ed0e7e14e42a48d2a9a6b30744524d338f4e23fc3a64d318bc233a403c80750b2e1772697c5e100f201d42f14d2d8dba1daa695cb77137934761b98d288f63242441a82d28bc31ce439a8d1d0b5a01e403a85e10b0a27844db89e500ee01d41e58c2712161ec447e875106b60d8c1a989ba9a5330bc3a84d278e9a3496617876a9a4715744d54d218bda1d4468fcba5114d3476674807900ea165c2f04d15856e0b4a685c0cf05d11ea62ae87a899d3017c02d8ce91a16174c2d24d0b99e633a44e085ad13ca342c4ec8d150d5a026404b80931a321b4c39289d10f1627742a8876b12161ec4475873f0c66190417d8315139a26bc4d98d1b839e084268cc099012e1c8c3ab871e9a2b345468bc73113b9345663d8099012e01e403b86bd0e061c7a689cd0d13b93446369876a9a1727944e085ad1a15343e380867a9a1b18e44e84b7196e201ca685c9d10dba1dac48587b1114a26ac684c55319c5341e10589ab035a341606082d69a07137c2f44d01874a309c67fc2ed19fb244441dc8f1107533ee48888b991e222e267cc9151716140a67bc641135d2e565ca89cc971f2e3c2824cf58aae0c8439f4cf380be016c2d54cf1912222b441e4c419116240446f488198822202677c4eb0856100c2958b330a0533b639286bd18f533a64e089c519d227742d6853f13561ea6190818b0e7e17b43d488ee99d70d6c3a84c1f983e333a674c07900ea1cbc2f14ce781c6062c672c52d181f303c4444ce3831617b2670c0c11355337e60e88ea99bb038c2964cdb8806140a66cc733136d335e275850299ab16bc2f44cd38dae1daa668c5970b15333e2758504999b14ac21284549997062c6094cc98902164a663c39f173933163c3876099871e1c3af4cc18f161c92429c91707ae1ebe3d78852997f18c44e84cbd8b721daa3a9c4eb0a0a2fdc3a94cbb831626aa65cc18b020532de07189aa996b0afc1774cb3812e024c19482109963) (ReplayFast.packedGroup 6 0x27d40718a42932f25dc2d4851492ef14640a885148a9315242ca89769327097433e498f8a8a15744f9498b8a8a23924b9c01b12e5261e54c854713fd260e5148545146925fe29382f091f7069c47d497b83722d9a4bbc5830b3224340334973819e25be17382e504d207524b5c47d08ea160c20f851492cb0ae418881b905a5256e1cc830507a924d6209891b88fa0fe2486c67b04c61a0a480c18b063a0f7247dc25f03a523e615f8399060a077c1768bd707a923c657c841b08fe19ea3a9c53b0ea523a629e8cee8043254c01048e5927e2392471c93b11c5238649888e091bb256c46e48db92ae236a469c95f11a523364a788cc915f24dc45748ad925a22b2450c925114122764a5889c9133251c44c48979252225a44ac935112922464a1889090fb248443e403f805a00fa01ac91d0069212e011884a91cf00c46d84087850a35d2027c02d009d014601680508097022c025404d81160132025c0370095013601b804c803300640434017802e021a00ac015010d00864cd802091cb261c01048e393060082470c977004123764d1802091b7267c01048d3934e0082466c997004122be4bf8020915b25cc01048a192d6008244ec993004122664c78020912f25bc010489592f60082448c98b004121f64b2802080fb01f4010407b80f60082022c0450041010e0218020807f00fc0104035806a0082425c91b004101fe03f802080830104010405990960162006c84b00191f7642587dc80e7228403947a191421e823dcc8a10f711f6e45087da8f83234c3e047a391a61e8a3cfc8d30f3d21be469886e904b234c41244fd91d213f2164c8e905911e76474879c90e723a444a480591d220123f1c8e90fc51f5e47487d68f6f23a43db486b91f6233242cc8fb10d5204e47d88128fab23ec3ea481191f220423efc8f90fbd1ffe47887fe834723c40d14857920235b224ac9010929215648088989087240442147fd921a1ff2423c90d112d1f3642a87cc82db21540b6414790aa051a414c855108d1fbe42a87ee8ff322b43fc481d915a227240dc8ad11210fc646d83f084b7236c12d472d91ce1cb2400c8e50e591ffe470872c8ffb237439647fb91c61cb2303c8af0c0d13f643e84fc892b21cc24a43f190ae0fc23fcc85907e10b2641482c884b7207412d47cf9036096a0d1c7ff03451f3640081a282db1ff40b647c58ff605b20a3c7f9028d01ce3e780728f831f3403940598f8a01623dfc7bf00b11e8e3e08058801b1e8c00647a18f4200323cfc79f00191e763ce800c96c70c045b14b0380762c0a574c73d15d11e56014879492cf1af44b34b2d86262cb25eec5fd17b92e4e1818b92988f151462340eb807203aa155c08f0555031e01380c68193009c06441bd805206f2076c03901d903a601c80e883d300ec0f441e78076079a218c03d086110ce01e8432881300ac2044b6180562d82203c02b080d012e012804a89c30244270404d804a0132062c027018936c612f8db09aeb025c6f34c5d813235d262dc03318b913a60198c5a8877011421d4439808a10e2273c09909cd0ace04c84e881a700bc06940d5805e03520c6c0970565025604a818c809f00fc027418f812a063a028c03f00a103de02080f681eb010407a41f3808607ca20ec0330839035e01780d6856b025c15a41f5808607d2210c0330841107e019841e884700cc21141d78062075a0eac03103a9074e01881d299b3126466c439180660e423cac5f50bfe180400681bd0f2a23e44014de784ba0ad26f2c6b50c2d378e0c5831307ad37860a985ab1bbf01941ca4bc18b662f025b7c47b0b15237e48088df16dd377623d867a898b1c7426287249bb718cc5414dd986022cda463c8db118d34c6698873e9baf2f4c39f4dd5971a32f26e9c6770b2120be478882e9187240446147c994d218fc54147bd86f61ba403987c911f61ef43a686970d2a01626e8c4170c39373e35a867b093218526e6caeb1511372e0ba83529b931abc35880669b8f08c41a847c78f8e01ca6e2c26304790dee1bd875085030a0c14082ec9b870edc6e0c5bf0edd36fe05e837b05a9368e6d1861c8f87016445087c29b7b170c279852a9b771a243a74db9974a222a6dbccd3185e34ea3ccc7990019364e6c985f09b6b09dc13a82ec9b671cac66e485d90ee23ec42e4db1834e075a6d7c23d06a136b607189f09b572dcc66e48ff920223fc3a74da98dc61daa6d3c4e116232c440394da584720d426d1c1ad05a5368620686149b3f2f8c0834d9d84260d626cdc35b0e9d36663188a869b2f2a1c3188a809b2b13cc53f4d9389aa11626c8c4170c29363e1ac835102962c8a600c6c11801218647c88609b1b1b745414d8b857e0ebc1a14d8980c601843654bd58b2e1d8c1e4c58d0b1609b40a58b4d00cd0f1e1e48081078d2226183818b19ba0f5c5ea88889b0f240c4548751028617b26c2c5cd0edd360e071854b0a5d36062d0859f00cd35fe2d987a89afb16dc2f884b10a5535ee0318065071935e629d8cd69aef0d8c52f4d758946139a6b9c3051ae30afc6b7c39905d935b646f872c8883110421f85e89ad7070c30b4c4b98962ab4537864314252fb60218bec9ad30abc37d87229acf00bc01985189acb29545298a5919b7153c2768cda9ac7030444285029ac31d7c39281531abf099c1c64d5d8572))) (q (ReplayFast.packedGroup 6 0xfe2733c2b91cce286c508854509e6305c42b890f0ed6189450a4e678572395442b84f3154e39062a283191c5121867128861145a2adc6f989170f5e0e7c1ae8de313ed30b655785fd15592dc655786e315592186199886116e230b47208a98985b30b47334e8187660ec45904e7f943618cc50a4e1b8dc62af2616ce25185a2b4c50f89651692311a616cbc5143638ac70d839f185a23aa5b8ce2516e22a745078bc514512dc65b88aab14222f145154e57818e1e7c3ec4b7196e2395c73ec54713d1395e27982b90a8e395c5e28a029cf7287c31b8ac096e32dc451c8e79873e2fcc73bc9151a7a338c4f44e758ed6393e3718a2e9c73045458c4b7189e60ae472b82b909e62dc47278ad517e6244471c87fe9c9f0ae42798e4f09e617dc73a85a1110638e43b7895f159236044b28b0f10561d8442382610aee11743404e398bf617e42fa84f31222243c61088550a5614b42bd8577186a045471c4e758bee39d4564896506220d74416875f109e1ab41ea82a9159d39d62fd85f903720ae42798bf31222243c4178c21108614ac296803d186a1d8c1ad82d9111a0d0c04e82ff062e044c3cc87e101d12dc615c84f316e2393a726c7d70f7d2dc672684f3111614b429588a71ce6059c48785f90bea193c560803d07621dac25f8b71086539ce048808d0be139c642a857b1cbe15da737ca910b5e2a7a736c9c90032005400b88909cd734f42958e6990b617a2733ca050c9a28d2732c64d1429398e15488f89c971024006885e90b70fb425885050a0602ec21f848f10b5382e06089f29acb17d451748619c161cbc712886114aa299c49989791372296c5118a5914ae13b429d8e4b170621546b28503199e15ec2bb843d0802030c05d8e5f1036307448a88a50ede1dac2f6815d09760a0c730ce35022d397e295852d1cb2058442b8117057639763ce87f49c97295429d8a5909da26e44bc888b114e243c295852d0bd217b43b7876b0962056c14187a50f82219c43d87f71cba15ec44d8ced1aca140c725843d080a1b742704e5d82b6029409d81169c97295452c84ed1aca140c21e84010865218671288611472289c5028a2d125625c44d88a2b145213b429d8e5517062154281857b0aee100c2008113022a392c295881b122a1dbc3b583b1067612ec57f88570bf61e62725ce5910ae0b1431b8e4a9cb317d42fd8e4a90c338944308a8d15022f145064e398c9e392a430c2b91c4a38e44a2898d13962adc5488a9f09e614ec72a8b8310aa215c2818ccf0af615dc1f380c10176044c2458e5b0a56396425b885b8812216c43087970c0210ca72dc81b122a37ca72cc52b0a5a12dc21f85e9114a2df43b78de9076222aa721c7e30f9538e615c8e251c8613b471c8e57943e395442b85f5142939564878df29c7338e429d8e538aa627ca728cde91c8f215c4874e399c4a38e47234e49969a0fe425384a50ebd38e62768e4d1116229c295852d0bd230d41888091096200f40dc84ed1ca217e42fd8e4910fe221c42388350af615dc4468111022a122471c4e498bf617e42fa803d0a06333c20180bb1c91394627682b91c9f1cb441a89649c9b20b44b24e4b807a12dc724c433001a219a723cbc51539390e7128aab178a284271fc2b9170620b442b82d7111a17e42fd80c301760d943cb87bb1c6710142814e0b9c1638b650d8e27956618dc55e4e0b9c162b647168e371c4e2a045068a7f14fa289c18c84f305721cfc47688570bea2a0a713ce271c662812713ce3f1c8613b415c8e27128a284c4c683190e7e23b447588f5155a2e0c42a8857183a34f430085fd0bfe333c28185770b8217a405d848f1c8b11a43ce886c9c4f0ae432687371c4e1cfc50a88ed0bea215a721ca911c8319345074e2d9c7638b452c85af14ad38b67168e3c9c7f2a7c3268a109c7b28ac2d78a289c5b0ae471688ed1c56386a71dca7f0b5e29f2716ce2d09da215c71d85af152138ee2fa85af152538b654f8a8f09d6215c2fa8aa09c1738947058e2d14362acc5318bc5146938b671b8e0b1c4a2b647164e0b9c162b4a71cc36516312f161cf8bc512c938de504864d14b538d63f98afe9c6719345164e3195fe1f540624e2f89e614b2716ce291c570c7c18a8a049c531cfc4758b7d1be5389e713830d06322882713ca050606281a4b2c35d12c9389671285b30b722a3a712ca9d0b5e2aaa711c2bf05d93886115867e9c3f0e641b183d49c3b08e46c74e1b8e7e2b6c3268545141d386626e84d91641385e3198a929c2b112438f4e1391b6226447088cd15ee2e9c6534e1181c614c2576caed061e0c344f34e0f94921a3c5224e0d8ab2282a705cab70c9a287a704cc0100ce381e20d861a9c0b0a4414a81aa9c0708e46e4867c9c03372433d4dff810a1324341890d0475133626684c907f137f64fe89f90c7627ba6fdc17901ed37e60c585ee9bef133421d4deb9be637aa6faca1713f6062c18e83d69be70e7c3b74df195921a3c55b4def8daa19a26f6c175026137ae6138a3a9347268c561868f156137a61d7876e9bcf297452382bf075e0d026d8c4d10e0235d604085e28bbf00c401782e68bb7177c04185da9adb01fc03d85e299df33bc2ac855d13dd33be4ff855b14ed261e4c78986934f269c503830713cd269e18e830513d5268e3448699155d267e2ae89f69337) (q (ReplayFast.packedGroup 6 0x28e45028a37144e0a945138a2b0b6606dc5168e77145616cc73a8e5b0ed50a962a989e884b7077c68041b78b6626c44b8892b1c5237cc16382c509da24444878913122a33b442a8d3d0a0615ec2bb85e908021014201833d02220cdc257879710ea1eec27081b70d3a0a9412d4e298b6625c44958df309da2444487891519da1ffc42a8d3d0a0617e42fd85f70af615dc2f48405022a12bc7224df58dd61db2303c829122d065e4a18607032e25744d289e3143e2a3455584ed0e622b4c18c85510e7e23b45c1882d0a0637d455b8c8d07f634da6fac1b91c7d065e15c89430c0e395c76583191c5216cc2df85bd14fe25044c489c7155219342a88a9f0e7e23b44758b83105a2df46fa87cb1d9e215c281850507ce02ec3ce81971919317e15c8c5e9d9f29fc4c4894109de13c43ce81af191938a672b83191d9e15447144ecf9cae3b363208a829d973aa46f985b30e622a9a6fac3b10eda1b4c3758df515452e7e5cf8964971303045c48c7c9d9312bc2344ec789de13c43cb4ea9922e1ebc488882f1d513b1626f855b0bd1395e50e8a110b662834276896d124e26b415c8e57142e3b0443f884716fa1ff42bd85770ede1dac08a811307de0ec436984bb1bea1f2c50985fb0f393b064f38c7d8aa631f273fc39f06ba1dbc48b87af1bc6279a72bc2b91cad389e27d879c9287250c3038e2714261cc473f4e279286181c76087311c4d3b0e4e7899116413b063268ebb8c822ab2706c65714dd24064808a02928738344a18ebb0b66284475fcaa71d7b19045504ebb92863ad275cc6031d6f13e442b4e0d9286383475acad31d67287c758c64115813abe1ae82d49c1b250c7068ead943a2b44755c641157d38367068e9f940a28d43208a2e9c1b3a7c6f98911122e20bc5e987af1c1a286c754c39f06ba0c44753c3d503fa2232752c64314ed383675185391ace383420c8d4d0a2a3604364861d04d21d82706c6411c193a8e715873e9d43136c2f44e9f873e1dbc4888917105e1ebc1ae8abd142a0c546468e9d83fa0f5274dc1ad0c393a5e35e871a98c331842734c5f86ca06d416949438e62181a430c6b310c236043af48618d921d8413482610c3619f434084130996317a303ce2510c218243038943151628dc4d0895915362b5415c8df31cd714ec2758911122a33b46108e6b0ffd3a4618c873e986730cc4754e679a7a17a272dca310da637d6359867b0ebe1d845a68e5a928738944a18a9d151a28e429d84eb05723a5c5648ac10bfa215c3fe888b114e21fc29685ed0a0a03e450149439c4a250c53e8a8f145213b415c8e971d222a524a1c6091c4a3a5c4a18a31144e28ac275853b1be62444487891519da308442a8d3d0a0a140c295852d0aee15ec2f485ed013a0f842308111087e03e420480c50fba217a4a1ce971c4a0ae44a1853b14fe2a0c54284f31ca9250e74b8e2512860ae453f8aa309d6399a4a1c2b91d2e389427989431caa0e7c1ae8bf3188637d274bc6b30ebe1d8430a84a51cb7054c2d249439c4a396c27986090a5614b461a803d05722a0c4a18df29d2b14ec2a18a689cd32dcc3b549439222245467687ff1a7a39a2303c8610c0e250c51b8a9b15aa39f61cf835d140239e65f98de318871ebc48b49439c4a250c4af89e5143e2a745558a391cf214e42a18c4314f539e615c84f313ca257c1ae83111582390456485fd182e1ff4215882b14f60b542b48419016a1462720c6b30c2e1d7c3b082691b01272626b8b20928738944a18a291cfa39e24a1c2b91c4a39044a18a0f1be6244448b882f10761ebc1cf835d06220f5444681f91d29250e29c85430a8e3a5c4a189c914da310e20c86190c2a25dc3638c429d2f0ae427f84f3073e0d745f98911121e245c417883b0ffe210c3d783410686068408881151d2e1d2417d83d505aa09cc12380c70fb2205c2fe82229d330aa418883d49d2f0d7415c874905f61ccc1ea888d142a291c0fc82ec9c8338947208df3122e1ebc1cf835d1bc627ca74ac2ed1d271ccc5204e919caa2a4a720c2b909fe3904508839f06220d745f98e8f9222243c48b882f10861ebc746c2d50686378c1eb813b013e0564745c119018e1f5c3fa4e89875e0bba733ce551541390615c84ff09e63904493896d073e0d745f98911121e245c4178c210ffe210c3d7852b0a5a0d041a18de307da06840898111022a1e5c3cf87d30fca031c07482fd05a9395e50a8e558bfa1b8c42b890f0ed5390627982b909fe0e7c188835d17e624444878917105e30843ff88430f5e223416a852b0a5a0d0c6f18029035e027401e83ed0222395a5e1ccdd1495260e20c86b30c29181e4308e250c0e28dc5688a9b143a390456a46078c0e28e451a8983145238ac1cf8bc28c0f182471282b91caa2b4c4ae89a5143e2a7455583190a8a13cc39f88ed11d620b442b8c1d0a5614b41f6835d191a0b540d681af013a1e847338ac90c0e1acc215861b1d0f106453d4e678bfa2b0272ace551532283c3208a929cab389473387271caa286c2a28df3122230842958621142939567128e671be624445e98e551d0e2a9a72ac91117a63954743c3190a8a1cfa72ac9170f5e3954421882d057213fc4aa899d073e0c441ae8de305aa0d0c1a0888d07aa044408a8195036a0a7c06387d310221e5c30182229d0b17f455e4e838826) (ReplayFast.packedGroup 6 0x172c5df4ee3897e14aa611c5cb18462ffa4b3c73313d5253e4d489690d351d7618b89fe8d373b5c0cbc5bd0d35016e199819700b628e450289b3146e1d745138597036e1d8c3af8a350c9a194c4b38a328ebb28dc502894f146a0e7c3ae8a2d0c6e28ba3aec3330eba358618e89e88ebb26cc4968edf06b61d743b78915122e34f43d783d5055228cc35e8d6109aa1cc42f4853b14511d764d9892d1dbe0d6c2d683c916521d7413389e903160f5c4268b7d0eda1b4c38e8ee194661b745174edf8ec61d843648b28929f28dc5028551073e19344d9892d140a38ac39f88eb11ee2df43d7876d0ede1b4c2d6894f0ec21d7c1ad8b2907aa099c154871d14653b762fd85f90f31017e2dc880480b70ae402f805b143a2b545008317073e3b4a76dcc7d1db313bc27887989daf1f1c3e5879d07fe1eea753cea71919016e02f805b032d3b560d68eb18d66185a02dc05b143e0c447584ed386ba39da768c4eb15393ac6758855314053b2e1cc8a509d63287c7588ad305721cc454e8a0301820d7402ec885199d016e02d805d1d9638ac50d4ecf8636279a765c31100b93a2e2a8873f11da2e0c7454ea78aa21cfc4758b7d0ede16f42df876d11da20b472d8843170606bc01482b916d23a9c277850307cf0f9c42b4ea78f3e1e743fb87cb023209f41a44e9d8f8e1eec202850a9d171f1c3e587bb07fe1e745b4c4f101762e3a1ffc4ef07fe140a152cbd31089017602d805d16d216fc2de839f054a3a2c3b64e4385de0a0472180ea9d170ae41cf835d1cee3a2c747c55113fd3a2e15c839f06ba39dc745883511ee1cfc4ff4e8b85720e7c1ae8e770ae2396c16a80bb191727fc4d489690e7e23b44218343178e0d025b4c2a51be51a6e25a85e886cb154439f42a5922220bc48b87af073e0d7475341b98fea1fdc3ce88171d1a088a02ec2b90ae226b44b68a1b0aa20e7c1ae83650e7e1db43b788ed0b7e16f441688431cb60b541a1834101762f1a02dce8b06223a2c152805d05720ccc02d81b90b5a1da45b48c8b108a214434d876306b60d0c085858c8d37253c2ce835d0c6e1a6c4a58be696d30ccc36987610ebe0d6c2ce888d071a20b41338e8e8d37378c1ea82a913f906e6745805d191624446f9405d8d3606e41998df30b5a016c2df894f16d1016e02d805d11060e343b1494f929e3a743648b2907913a764a783c90b3a2f9c74e4b6986661d843af859d071a1d84133835b0ed21b4c5b4882d1d1f213c6f183d505521c744fe4b698ec2099c1ad81b5035e1b4c15c85711cb60b5405d80c10e3a27f415486d70dc20f54427884306860d044a9c11916d2088a34dce8f07661a6a4a7c9470d661af44a786d712a53a765878ab10dae2aba747c5711d1d0a961528d471222322e4178c8a854b351c7458ecb0b7a16fc1cf8911105e396c0dc85711d3a245c3d7835d07ae0f5404682a9054a263435e89989d3b1d841ad89170f5e3a72765c76b122e1ebc76583b309293b2e2b88e8b0ed63a3e488890f1086245c3d7882f1cb60ae45bc839f06ba378c1ea888d05aa0d0c1a0829f054606bc05d81190fea1fdc40b82231d1a25a43ce4e8d89de180c3ff4e8b9cfe16e473ec731141d39de0608de317d32fa416a445f845e19f21b2c9170f5e243c4218911105e0d741cf896d124e26b42b8888d092a0d9422f480589d614b234dc9170f5e12561ae818307ad0d961b282b904920e7c1a0445f922220bc72d89170f5e243c42182b9073e0d7415283d506860d0444682d500e2027c0ca81190fea1fdc402879d104a1e8c0de84010556117c34d84dd092939d627587fe9cb70ae41b38e4581860b52152c9170f5e243c4218911105e0ae41cf835d06860d0416a83d5013e04641398e3480bf065c152805f1d59010e00c8015008538fe16a813d068538a6335848d0ce134063f9881304460d1c04f811897ab1adc30d49438dc62afa09dc8ed11ee20b442187af0275017e199805f12be279450f8a8d15a6165c3b1875f079209b43268ab70d66250c1c6405f80be2a2456bcecd141904ee15c839f06ba04ea02fcd01062234042cb87630ebe09b448583331c5237cc2d68bd50b1a162c02f807913ba2b5c326851b139a1acc66c4e298ae224ea680c5970ec60d6c15c8a1b1c5224447158d009c53165c48589af079216b46f94d01905e2f4c16a873f016a14e428b42a5832e0a9456a87311cfa2a6a49dc9170f5e243c4218911105e0ae41cf835d1d190a9619982a513ca06dc54642a5857215c415289c1127628344df89811c5216b42df85bd07922ca471f8d0115021b241cf835d1cb639143b68851109e20bc42182d506860d0404f813d178f09f45e34e5b86ba0ae4488890f122e20bc42187af02770b541a183d51bc60f5c04f813b053e395e06387d70f9538fe18b89f09a03270449d8e290b5a0f242ce8e3f10a239145f38d009c8b1d841ad839f1bc627c21e4c76307921d7a71fc82f12c938a615c8571073e0d741888e8f0edd37b604f8e8a9a0319245434ca5961e1d82152c333054a06de2cb87630ebe09b44858bd5036e1acc36380671287052c0a785910a361a762648cd8854b165c3b1875f04da0ccc02d838c836f165c3b1875f04da242c5ea81b7029e019c5a68591015e37b20dbc26d0b2e242c28b851b0ad2129c20f806707ea32920cbc943032e)))) (q (q (ReplayFast.packedGroup 6 0x26744aa8a1b06d20ae47898aa718921e9c1d983b1120623f4483882f108e2df469e8b6705aa317c4bd81af156627fc05a8f289d7b3af418c8ece8d3709f434d4ebd82763c5c09d8f0302763c0475e8ecc9e033c041b24ebd827637cc2d98ebd1e270e7c71f84ff073e3c4a754c4dd0bd104ee09d8f511d52286a7abcac50bee2aca7aac39f1ea70d746f14f51827624445e98f111e9f279c32089f892770c4449d413b827637ca7a6c1750b213aae3208aba96d3052405780d282772da42d685b302762b4455385970b1a042c1cf89ff1d230ae41ae8de30686242e421884e82773aac485831b0aba1cfc47688430b6616b45b482b9027628442cb858d02160e7c753413b92160c6c2ae873f11da16f42df85b316d213fc1cf8e911312271c09d4e91908616b415c85970b1a042c753490b96d23a444858eab9d562872485c5390b66279c2d683190c820e7c55082b90666165c485858d1056042c4208ea786ba0d0a485c5971216145428b858d0b1602d40a480af02620fd424c82d5010601d41ad8481161e1d92748cb6913ce26a44b483191d2216f42df84ff02752f1e15c82d506860d0405d8165178d2da65b48ea71be536366c6876a9d4f16cc4c489c7142229fc553839f1d4d3d1635987649d4f0c642a88e9111da20b47534b6996d237cc15c8f45143628347a5c31b0aa231dc06088ed105a3aba7a4c63914293d162de85bf062e3d144df89811512157409d8c769e8f18e4541436785720d9c6494f45862e3d0e1cf8ed385723b4a797c091011a022c2f981090fd622a25b4c9e716d237ca747c6dd1579322e109867c96d33b34747839f0eda3cbc2de85bf0ae20ae44ff831916d20d746454f2f93fe0c6439f8b491cb50bfe1b5874f049a0d0202dc2ff00b63cbc51c4e89857e3a227a0c39f1e453cfe2ae873e9e7b03340aa4f3b89222c8279cc341068a0b1c08c4f37944a18fc5174f35921e3cce5d28bae9e5f28146b0cd611e5d3cc624b84e69e5f0e7c5d789090f5e27a4791c3631e33062c1eb4e7d9366005400c801711590bfe02d82ff1e3239f2743c0f90bd939f650f8eeb143e39f43d3890318422aac7438ad31e5a280c3998a511e5e151c7914f2f8e6233a454e4f1985fe016c79783111e313cbe508839f18913cb63988e2492c7244421589629e330bfc02d839f1892271c4c48e3f13ea3c2c78c4f299e1a02dc794853919de3cae20c85189e5316cc0cb85e915fe2c7c3cc848909f215da793c55d13e931262d98f1892c31e9c48188fd17a62df41b284fd98921dba006c46910e201644b0800c85ff13f450f8eeb05fd3c960b080a502313c7e41a89090f4d0bfe17f84fd143e0ae402d83691d0e2b4c3d38903105e0b544bd8f1f156d3c8e3988a9c9e3f02d45468f230ad23c7a791c51908323c7a790c16b0b6e2bfa78fca7b0c862b02743ca8d05720da43268ab70f4e240c4178bd305aa1cfc05a85390ab23a1c28c4f1b8fe604624d6c82f108913f617f857100b60e7c27e89ad1e363c6278ec017112d3c6e2dc8a0f1d9e1cc450d49ad935a3c663b78f179dfe243a4d6ce3f12da26b415c83690b7e16f43d3890311fa20bc4208b7d05aa0d0c1a0876d013e2f1a27ec31109f93c5604f80c6902f005c46d44fd8ae20ae41b48e3f0f4e240c47e882f10822df44468c5f05aa0d0c1a08bf30eda1dbc0d7809f04fa16fc08c87f50fee1f5c40b80c704461b8c33287ff09fa00144e78f0a9c7f0ae41b48e3e9e2715c415c83690f4e240c47e882f17a621045be888d18be0b541a1834117e61db43b781af013e09f42df81190fea1fdc3eb8817018e088c33287ff09fa001478589db1e23157463b4b93972624ba71fc37b120623f441788411c7d3c3e49d876e9e1b0dec57d8dbe9e1716f42df82b906d21e9c48188fd105e21045be82d506860d043b68f09816e2f1a783ce4d018d3b367668a889e0b241c69e85ec9e07279c2ae873f1e0323b477fcba50f4d3bf604e84f70a59386e70d8ac49df7135c2f84ef98aca27ca77bc027004a1eb40824ef58aba27e2779c4190c393bc641987ed02093bbe20c85149ddb13dc052852c85ff016c17f8a1f1cfb39f4775c317140539f63d38903105e0ae41b482d5129f030450142ff80b60e7c17f41a18572240c47e882f0ffe21041a18341034219941118053036a046405d82d88a031fc43dd42ff85720da43d388fd10822df41a183410eda1dbc5f9827d0b7e1a6c4a785531cfa240c2b883690a020bfc4b3450184fa20bc15c888d18be0b5477381af0a021fdc3ff88171dcb1994111494f8f4e23f45be876f0b7a16fc3b68369057221041a0827d0686241c69e8903105e33b42b887d1177e253c4d6896d0f822bfc3fb811901860b6428281951db1253e6768bbf0ede16f42df876d04fa20bc2b882b9129e0c5c4d489691dc93ba606182d89dcb1f0457f87f71dc9253e6768bbf0ede16fc3b6827d105e0ae44468e5b18be0b540d780c1129d1a6e2de85bf0f4e240c5e9869b14363b3c1b2469b8ae21a6c2a8855313fd3b9e15c8e5b05aa02ec08c469b8f4e240c4178ced05720da43e8869b063226744ed8aff0fe62efc772c11901860b6428281af1db12efe27880bb0a091a6e3d3890319da1f444838d3d11fa2df45e9882f05720da41b2888d1cb6317c16a899d13b606bc05d869a8b97) (q (ReplayFast.packedGroup 6 0x4160828f989f1f319c597c631159d0416560873314a21cc454e87430e8a0bec15b82cb13ca257c50180e31f1e2cbc5338f9d0fd220e417783971f2a2a342a0810502060f3416a4f9d94063e3c16589e512be2e0c41682d506b61d843b18f9d151a3e7e2a08c7e9f3b14646c08b6904c60d5a597c2b707320d741778b2f10713e663a28a031f1e1cc454e873314a2038c15b82cb15820bec56a8f991056041458a8a8d05de14644bb839716d23e6c1cc8a669f370d4c1ac826107293e663998a51056e0bec7cbc37305a904162a084eb105620cc60e87ed0a5e0414212842b008e115c53d4f958a3214545b48d811f270d4c13083589f2318c45604f8f816a030428c8a8c9cc70d8c7314f8d84f606641104dc586a60d5c1478dc49f170ddc0c283dc9f130bbc7bc83a30f8d3e1e39482d2880f122c2034f85839e1adc35a82e305ce053c0334f838bf60aec3ff4b1783662c5a7c0c3790d4a1d3a7bfc5fb0576215a7bec2d5170e14127bdc16b15fd3de6177827f05e1109e27a84270a5d3dde05b82bd05a92ece28b851902a62eca7bac41516813dce00b801900813dc62e38bfe9edf171c3b54f6d8b862a427b5c4ed0af53da67b183409ecf155c0608c7716920b527b2c53f10093d8e0ca824904453d8629f84eb0a5a337c39f4ef1984214ba056c0ad01a52de60138025186a2de477889229ebf1fbc4494f5d91fa211c2bb4829905224227adc1150222031a7accb8b10013d4615083d498db0c4c6364ba98d8e2ea26c6cb7d1b193d3601e80390a5d3a3e02c887a9ac33a3c3b5465598861dba02dc655147228146b0805a9e6b0e7c79a876e9e871a7c3a6436d86da1d4274fc6a10e9d3a1e488891519da308469e8ccf1d0e201202dc65500b628dc74f878b1e5f28cc502863d145d3ca618e8f1f83160f6a787c1df1c453c361fa8499083d3a7e32a8e9e9dd72da428d4901873e3c6232ac13b0caa287c77589009e1718ec5604f099a3e17ba480cf1f12012d9e0e3861692032d9c1b48a1f0f4e24243d781fd12013bfe0c58eb59e0a1e9a32ac13b00b62b5475a8a1f0f162b3c32a8649156d38fe3db87be8cab287c3c58acf05520d7477f8655151a287c1ae82b91c7e280a480c901143d3c0e0c580c68cab287c3c58acf05520d7432a8eff905a213c4804655943e1954188835d111a06b430b465586ba0ae450f831105aa02d43c58acf0eae146c20c865514f53ba627685029dcf180c3ce4eb582763ad2769c4271d853b3e0c485ec9bdb10645a04c49816a146a5a0c5630a2924ee04e80ea862f06b45a041a18b2e145a09dc1a102760e7c4f383131e463bfc42742d9974a20e20d0c13b06d20ae449d839f18920b6418b87a711fa21045be83430ede2f2c3b6816503410c5e4f882d986d20ae47678317189237b478741a192d226a415c88fd10820d0413e8343120620bc16c80730f822bfc40c87f7034213c476c8119035e3ba2767cf1f1c7d37b618b8ded05723c3462489811e1538fe18b8c6c95f72bec16a4ded937e03042a98f2e927704ec1b482b909fe24ec2d985bf073e3b3c1888e3f0f4e240c47e882f10820b546f683429d9f1e9c18b8ecd92121ebc791493b89fe0e7c624893b0edd3b0e27a852a85b3009c01482d89d231e9c68f85e89c33024470c4e7f8e66291a680c6dd13f1317e2a18a7083732524761413b83720e7c09d8a0d13ce0d9e1898ed2827704ec0dc8a1d06ce16b42d985b91422283c2cb875c86cf39fc0dcc13b00b60d9c0dc8a8b073e0c447698a00978b13ac29541b985721e2c0dc8bc5073e0d7418882a907aa2144427884d105e210c5be82d5111a317c1a1876f0eda2f2c09e81af02ca16cc37086d71312271c6808afe978b0ae45438aa5133225444eb8ecf0b6613b41cf835d121e2f14421885515620d04634857704262b0c22e86b30d0106e62b88e911d9a2444487891710861ebc74c882f05722a1c4cc8951073e0d74188849507aa0b5444683430682317c14f809f035e06e47734ecd8ae20ae44fe8df30b7e0e7c1ae831105521db41ea86e10dae2144427882f1086317c16a888d06860d0404f813d035e254a748c3171d9a3a4418b839f0eda1b747698a829d9b3d0c5434367857213fc76683671342256455485b3073e0d74188876f1222243c48b882f10861ebc44682d518be0d041a18f5507aa06bc0888115053e3c0a77cc84711490d9e27f813b00b61e2c1b38ef91222243c48b882f0f5e3c2474cc39f06ba3a62789c5f50ffd3c2642182b9154a26644a8839f06ba0c441eb83d505aa22341a1834118be062414f809f035e3c0e06387d310221e5c75c82229df30d9c1cf876f0b6627d2767ccc715490d9e02d813b06ce3a4648b87af1ea90d9e18b878b073e0ae43b7876d179616cc2df8989138e2a941ae8f551d221b8442887c1105e1fdc1b382d5016e0462766c4ff0ae20e7c766893b14021dbc2df8bcb0eda277c4d0857105720c5c1ae8f551d222144427882f10860d9c16a8f0906813b361cf813b0ae213fc766893b0b2e1dbc5f985ad1df216345b485169d9b165c2b884ff12763a443b7810b0b5a163275ec5691ddd1d766ad8b690b191a6e7a6858a82773af450d813b0eba1a6a4bdc41912c31aac30a469b86d20ae44bd839f151225843d388fd10822df41a183410eda1a6c3b7497b93b6) (ReplayFast.packedGroup 6 0x359e2008502805b008c4968931005e004c008800f006200b41cc889505d20d6c1c188dd0ea224c401683a512be255e4818bd31ace1cbc4ab402d8bbe00b24a5c54119b9177e011892d05f6177a016c023125a00bc0098011001e00c4016883b10a20ba41ad8f19114100b60098011001e00b44288bd31296236c6b3c925002600440078cf51acd252e49882ed0046252c496402d92620bb4011892d005e00c4174835b00593fce2768504929700bc0098011001e00c4173832b1295008e01189249fe30efc1a84fe986de0b4c127c24f07a93f862a2837103122f3a016c02d07a93cee11b83589acf359c4714e45909e36fe5d28c2899cb0a5c1e54c8f846e0efc1ac4c7f86e60f52494c2b705fa0e8c07382ee83f70dc4722402d85360764016803103f6082c4944bcf8e7e2f3c1eb493785fa0e6464749218dae1db248ec4010f39227e31c8020840f2e9c57b402380260044007893711b624c4165832f056e0bf401680310aba062c63b88eb11ee2c543d7802305da0f6c0ec829b040d008e00780110026008c46e893711b624c41d2895f0f52227c4718fe9112216bc39a88e4913f24c41d08921123a0e8c0098011001e24dc46d87a90aba062c63b88f51a7a17cc25987c1113e0e944768b8318fe31f427685ce8047004c008800f126e236c2ae893118ee23dc3d788f51a7a23b44168ba503160adc17e83731b7e0b4c6f18c9f07420e8c0c5855d1242247401187a90eaa17cc2598f3a926f24c415b82fd002600440078ce511ba24fc49b88e2927f0dcc0608fee926f24c47f883a30742003c008801319ca23741b982fd1ace3f8429c8569127e24dc7f98fec9df716dc77d4ff381c60adc490891d004620bc41d8c211eee0b4c178842703261e647908aff085238427f8c00f0022004c67288dd06e6062c49882b705fa39dc1eb88e310a23f8441d8b37127d33960098011001e339439888e499cb062c49880130022003c2a380e318fe238c7f4889109e616bc6724c7f9262038c2a3818b05fa030408187e9170631fa442c0c10a82221463f4fef85aa20bc7f6c90318512bee57d874e876f1ba43e34169876e0bbc0b4876e9fd7027c08b4e9f86f23a7a66fc73f19be14ba7f4c033005e3f9e2cb851a9fcb16cc3b7857b072e042c1a94fe38a7e1cfa7f0c5651acd081e103894a9e030c0c7804fdf87c6119a7eecba706c93f6e67583529fb3039c2964fd799d60ba27eac7fd11d512561ce849487670ecc6e04f6786363d9a7e9c53f199d3f462478cd69f9f3f341eb8141199d3f360a28cce8dbf1b7c2de876a9a0716bc681494b9296225a7e5c1bb1f930dbc1694fc7876a0a043b64fc5846e19f27e1c3a505d9182e5d2874d1706215c30585029297077c4a545f98bf217ec3cb4fc19f7a00827dfc2a912b53ef6318889c9f7715046a14fb98d5a19ea7dbc53b0316220463f4fb583163ece1b985f31a3e1d527d8c40508022c627d7cc2911593eb63fe88fc9f5714ec2758cdd166631f27d4c4c90b213e9e2dc8dea9f4b1a941ba87549f471adc35a80669f1f0d6c1744c39885a10bc5804b6587120e2c0334b258ec21d7c1c4838b16c904060808a0287e31d843af861702a630e2082c64314f50406080810515821ccc5288731153a1d0c17d80e307f60adc5928f8f151a13ac2a080c107e2141c43f8887162a1fbc17783cd02053e3e55b85f513ca257c7208aab09e63e945338f8f070a0e1c7d14fa587321eac1774fa39b02019c253875e9c8306dc2cb87630ebe0e141c384a700cd2c9607183fb056e27944af8fa3151a390420c841b159229ec2fe842b0a963e942798aab036e2c9476f4fa58a5e215c4454fa381c60adc4f2895f09d6150406083f10a0e0d6c1ae887f0ec21d8c5338b1517520534177839706a520c62768c7c820304143998ac10e622a743a28ad502022adc41886850c2e280c0d683fb14a20adc16582fb13ca257c1968373038607341f882d3151a20ac20c841b0826307453d806711a610ac6c180cd09e6145c2cc8aaa9f4318f450f4f89824e1642418cad50e6629445608731153a0bec4188a7b08560adc4f189a512ba280c071854b11fe20e444582f11ef20bbc29784271c22078c27b87991e4123fe1b988fe9ac7190c50f48318e622a740828101156e10645468ad507f61ccc52882b705f60dcc1f88a028ff31ffc481874e87e313ac2a08d6282032b5408283fb0e66294415b8ac10e622a7417d89e3134a39ec501837301c60fc43fc82d510562c5460e82f10c6a189c53d81010f663e647c441019cf607dc21e804d02010fce1f9843a82031ccc52882fb0e622a7450180e3056e0dcc16a88330fda04023fcc1bb03660dcc15b80bd016e1fe4483860f0ea91fe607189e3134a257440d87f90eaa240c41d82f105de189c1d18f9910613e7655584f30ffd3e662a385b71c2120c640d80e3160613d42a3852e8ff3206c2fa86a30f7e1eec3ce84f5085a14cc3fc84b91f121eae42b883887e32a740718ad506e607dc56085f507f60adc17d89e3134a25741698831105620cc41687ab162a30743f6884f0c220bc47bc82ef0d321a9435186350c4e078c1d18f99009a3e7458f87bb15fe3e8405b879709ea0fc425c85329f430bec080c18b02013e7605e818502013e661b987b50f6e2c7c411818505560f727cac637143d))) (q (ReplayFast.packedGroup 6 0x27046408d17034a2704695c55121052e161b48afa834b2e144ee90ab135601dc04b80931a562794857820f034a1ccc0fa4d2b970a34aa85acdbf111542be03c807700ea325473e8329136e42bc1b983a516c6309a64ac317139a025c0498c94970b01dc03a8079170a39f485989aa97ff16f45ff4b85862e27344e88b851356157418b89cd2156073c85a851105ce0ba417d835b1a6142d618b89cd15e642aa859c74d12062f4c7884c95839e3252858c3690e9d42ae4d790ab13a142be2dc88eea15b0e9481450ab862e2734320864313ba35544de497f92fe3372854c5451261429e0d381d4a0ef08e433e4cb5873232d27ccc42f1f31353e1eb83dd04ee0aaa18bc9d120ee0c5c6a744218842116a852c2b705e1428e42a85769bb30adc6ec50a19a521db2644c73913890c5e18b8733191142462dc84eb212214aa129c25304b20f7284fc4910be5341e12882aa997f027416a4cb786263fe202fc53b00bd31e64888c2110090c5e18b89af0c6e274218bc9b70132025c0498077197e276468386d318f22774391871f0f161a144f08317196d4276618909a862f0e9418b8903160d069604b809304220694107509b8b66309a683cc89136e0e94683876c9ab71ab43af4d07936e0e9404b809300ee244418b8cb793660cac108820f038207d218bc83b105e220c04b809305fa0adc8148d07196e07644e089c504160c5c6ad4cb785fa0adc65b4d07907620bc04b809305fa0adc81481d91a0d426661089111855425e1b982b705a9425627985c318e5424e3b7816782ce14b2848cd331115423e1bb87509d870a84761460b8c161022846c7330795422e06082da9dc7130477145cb983a2df42e5508983920ba2843c3a70dde1db2842c911121e33b45d28503187f1d341fd8c3ea1072bf439f508186c61d3a83fc0d505d141f61d28b36a0f711f42c5507984a60f5258ec597163941de31989dca0eb04bc1ab4d1b9a3626ba747ce8f09c141ce43b84e09aa71a246a9507183163042837c12f0b2141b60fa820aa0d713cc7238946a0d30ed43708772a0cf11641f9845aa0cb1ad4208867b099e0fe2831c363147541861c1835092ff1cac4bf505f922e1ebc1ea505d803a03524adc399057e256c82dc90b0681416611c8680a0a30b9c171814f20a1415e171905586fe0e04033505385ce0b8c30b8619029e129c828c26d00cd3e164e88f850c2d413e2dc876b0a5612fc219504d86a60d640a9826100cd412e195804ea09315ac0278454a08f3dac822c81d1229410e2b28514a08312a40a980669c4f13e47134edd90aa15dc7b5876f0976058c04f813d05061f043e58aff0fee1e7476e8117058a215a81fc3850ec140f63b1875f070e2f9a81dcb0f07161d8a81cc51b0c260ba281bcea10bd217b426b8143164140d64db8017002a006447050338ea2240c4848bd30f5e1cfc2f283d6a0631db45e5803304f22bfa817c02f05821e72816c05911a21a9a815c0cf01a204ca7d4cfa90b19302e29d80c31d9e302c667486f88d221bc3fb48a19356005c00c8015114140a615b82fd05d9409e26e900aa04b053c0694f0f95263c3c52b4ec3854e2c82592c3e11d85003e0078b249c83003c7204b65801e2d927b9c00f1ee52ea60078ba89f47003c7d14ca5801e32927c2c00f1f090fc600783f09767003c5d943c9801e0f2276fc00f1dbd010e00780429c13003c7044861801e2182701c00f1c0538760078e1c80fb003c03e4d6d801e35b2700c00f1c011526007854880f7003c03d4041801e010203fc00f00fd011600780449b03003c6c04c01801e30026c7c00f1b1d37260078dc898cf003c6334be7801e2f9a594c00f16512d460078b5096bb003c5ae4067801e019a591c00f16452c3e0078b0e964f003c5934edb8182062c80181091db61ed40265023894e107a810c5c30ed5407e24c847e856b099c15a501d8642062c5e7501b9bae214280cc14b0261405e2fe87fea02b097c11d50138d8a1d82808c14d02653dee3268898896712cc7bd4fbd8d5a00843598fbd1131403e17282e906560752806c4eb1a85402e2dc85e8962f10142008b16a01314bc25e852c82bf0384296815f0205401e15b90058e6e2382801c1b305760b5a800c0e302053ffe21584f30b5e14aa7fec3970edd0046279801080631b8c3b6402389aa0a6c38f401389aa1152008c5c30a59003e00780110026008c0184ffb8da619f2011c73300453fe649f872b18f93fde2f68d1f18513e3e1d48b20928f170c3b7493189e616bc296403191b600c44a38633113924b6275852e924b162c2efc4d10cf500ce0ae815f0edd00c601980310c3109fe5d2884e84eb0c94173402d84fe00b20cdc19b03260b4a016c27507a9008e0098011001e3fdc46d8931005a14e42ef873f11ee1ebc0118924805f0b0c27888568047008c496802f00623e3a7fac5f309661382498c023125a00bc0188f8f002600440078ff711b624c40168539004624b41cc88951fea23745d18af69fef00b4011892d005e00c44afc74505cd255e0c58bda805b003c0088013004624b4498802d057e22547fa88dd0bbe00bc018895712be0e94174835b0ea224243d7892587ae062c4924957801e00440098023125a24c401682bf112a3fd44ab88dc9feb00bc0188fd787060ba24abc957004624b401780311fad) (q (ReplayFast.packedGroup 6 0x42ae3198a2ea0fb03c403d506582ee02ca817c5b911d214ec2758911121e24546768c21174a34f466b8ccf0a561d343a8900b080a051421786a51d1d3cc62618f30a02b1d346178c269ff302ac08b4f73842619aa77dcd471ce330bc8404e5f875e396642b890f0ee934966928c709baf375c5174e4f947237fe7278a309baf18dc5024d55a10230bc6f94d4d96fa211c3b7876b0aee0a0c25d8c6a989331245164d3994460afc5104d238936120266ac53b19a932b617e8cac9a3713ac68bcfad0e9933de5308a5b0c622972670c5930b1605340984cb980c216aa058c0b1026132ce51089e91446325618383991e45322631a863114e9320e5198a2f18df18ec5124c49946618c45174c3980ea00547b94bed945e32dc4fc4b899b322a0a58bcb17155a2ac458ec63b14dd2c5e4f28abb0c6a29d24f2c6310c8e29c24f0c4c3092e0aca1c8c3910b26162c0a684a50b5522062a9818b110231f24eec0c1062632e24ecc4eb0a76305c396842f085a20fc5a349d5956a273655f86311599271603a80170032005446e49c18c6e28724dec367140126de54889af8c6e283a4d5c4b313e5010e03a80428c93192450a48ef9e9a23ba42dc72710b51e260fb878882770b2c09d493f860e41f22d3c0750292019a2d1c5a300c6169a477ceed1cbd22262798e7091071ca481747898ece016a367c547111100a60148b168bc300f461c413b8ece04ea235c46b20c912ce189893e880f150c77d431787de39620ffc4d11bfd069604884b282030f8c20340998e5e040204bc1a72029022603a8017002a006444e407980ea2fb2021c017008501de5458ad500be2a6a03ac07900ee01d43c48e7d1a2e0222049c5b91f6d022604489dd0e66024a044c09300f201dc03a87891cfa02244e08c6f1906271485b90af188e27644ea88eb16fa42ec39b89e4811301e403b80750f1239f40ff85510e7e23b4475882d16fa025c4ec808919c20b6a04bc093034a278404c8097216e1c9438f87870da627943b585b91911022638281a513c20d6c2a8873d01261cdc39f879111061d8c342808883ff024c18b89cd0bc226f40d68619083227041fd81ff0d9e27720ffc07900ee01d43c48e7d035a32cc4d589af0aa6062c0608c090fd207fc08446cf862e27342f089bd035a186420c89c10c2e024c34285510e7e1b3c644409381262e244e0409380f201dc03a87891cfa26dc17e88ef13ba024c29c873f11da20b415b81a513c217844de8317139a106458e8619035a312416b4b898f1223bc4d5807900ee01d473e89b705fa277404985390e7e23b441682b7062e27340608d05035a18641fd8c08812723bc18b89cd0bc226f46a680990126116c1fd807900ee01d43c48e7d136e0bf44ee89c10aa21cfc64a88ec91df26ac18b89cd136e23bc0d6861907f633dc03c807700ea1e2473e85e1137a35544e082fd0182062c5c48567138a13ac0718507020634563f7888697130c5c4e689b711de06b430c85e1137a01e404c809308b21cc41f948ef862e273403c807700ea1e2473e85e1137a35544e082b705fa26ac5c484eb11dd33de18b89cd0bc234544de41a5834a1a1464189c1062e273430b81ad135601e403b80750f1239f41b9831301820b6c5c38ff8992b33846044c838bc226f418b8bfb139902263678088972b16dc29549d18832146a3c4c9d1192a26bc3c48733060a26da4e8c9dd062e27344e88b95176a33da5cad0b7172931be28f80890bc226f418b8ded139926ee1d78e228f13348c4dd891117a634e44e88d230e6626dc64a89af1376244441d8ced062e273431e878913b20fec85b86148f130c5c4e685e1137a35544e0863d03be276485b90bf0f122794281872b1f8526ee63789b71a36277464189c51a460c5c4e6873f11d62c5439a89e513a230dc4ea90af176a26bc6eb89e1190602244e28c6f136e1cd43b289e513a20e0c1d281df1c4626ea6ebcc83138a31bc4db8d1b13ba348c18b89cd0bc226f40d2873f0d0a23b44758b83162a2ed430a89af07f610644e085030e6a1cac4f289d103be3f0a641cd1b13ba348c85589c10e7e23b45c18dd7062e320c4e650ab9a36277418b89cd0bc226f420c8c829baf0fec6bc4d238bc226f418b89cd1a46277468acd5521562702637cc6f062e27342f089bd08321cdc39c89e5138a375c85b90af13b242ec4ea4c6f98de3222641c6190c2a073c85b89af0ca62762637c7330a3e17844de8099012601e42b6906693670dcc48fc2fd1a29178648f85e1121d247e63789dd123e42dc85f878913ca025c04c871f0da632f43b689c5074a1ce44db45e198de277464189e1174a30a44d98c950bc1330605a850a99070c5c4e6891f1982320a441c7650ec2220c3c84ca38306328a85fc099012e1c9285ec695164142ee2dc8cd2a15f0c5c4e686850d6642ba85cc01b01a542de18b89cd0d0a1af4857c1a513c11b3e0d289e111da2e0c6bc83fb062e27346eb86bd0d9d375e18b8615139932062a88dd6834b06944e08c810e9a240c5e990af06ca2772857c74d11fa2df468dc72f0e661cc44f289b718562712640cc8105f60c5c4e68097012642bc4ee831f1a3542be64a89af063a26aa640c07700ea01e473e8c811a2f0c4c4d54c819a2e06944e08c812157154c4d54d1799da240c3a64c8180f201dc03a8e7d034a) (ReplayFast.packedGroup 6 0x28d415c8342a383032c0594ef79dee248a8dfcac90d122b3a753c2b91d4d2dee5bd8932a37b1b8c3ba51bb99b20fd403f494392862b1a8dcc01500413f067e08898a36f0c5417e8a4ca32f02bc8cb517995b22a245688a9909d645e28dacab714f618d4560455594e6155454251b394ca28dc4b28a1ca363018c03283929cf739ec55b51af95962af48d6c63b14ed46ae53c863f157d46a634490b0a343268c8d08ab4a34f0a4c8d2c2330355468e1df83c1002d468656386871599467e5408a830c6e28328cec76f0eda45fc36e9180a3370a5c147867ca333281c79489ea8b1f05ec0b9858ea32f05240984ae795ce29dc2a18a98982b0ae460a519583561cdc0f9519394ba28bc7a989f8a3232984519836713f9463e54384eb152d463654285fd1505462e52b84eb14a94626195912aa2f729e48bd8acca30f0cac17149c1956a270455f518595aa16e454d51838b722a428c0c5b915253e467c88ab6a2ff2b3c2dc8a96a2fb2b045498a15157227e485d8c431e5145ee31d8abe9e172aec2158a7499e729ec7858ace985b33cc616517995962b146a98a88a2ef16e454c4adb95b62aca8bac7910ebd394e729853b0a8e27c2729ce5314f9435e1c38066a15f049c0a78356878b018c00c8015029a05440a990af21ae23b45d283c5175e413444a50d78e7e0bec1728e7d18ee2282456d0b70e7d0f160a98151078a0bdc1728c291cf90f1685788ad078942be2ae88a0915b006400a903502a2054c456873f11da2e945c1814d00c204e4031803510fa212c8268357072e08f48ba914d0e6a239486b859911c635e439f88ed17063f4c27588eb183a2c545d287510e9a30a41ba84930f7e1eec3eb90af00120f84650cca10189435e23f8d5921ad45d60308153029a0d5c11e8063209a0e5c4758b7d11da2e9400c874d0eda1dbc34286d30b5a19ec23f876700c6049c2c683cb209945ce58182ec915b0bec18182e5115945c603384751c01431e33e86af1b920eb682a90c687570eac1d68afea29b005c8a650138712404a4bfc88b107225fa8b7cfa919b216428b6c51b0a2a02d429c8b9105a945ae2cb8edf0ebe1acc5d4814b029e45a67d4859119b2146a8b3ccd70a0613b4547516589e616bc2a2852aa2c7211c4754e39822238e28b0c7872265457e0ba83591b96098411e515d86d242c4414c8290685456e3dd91598fe2045a8abc51912ee034a8aac36713f1454e23e867aa2a30dcc1eb514fa29605ec2688297229b005400c88d2a29713440bd8297002d452623e90e0a28f0d6c17251458032005400b88e4a287027407651418ca6285289fc41b0a2944f637b913b855e1c7a89ccbf10bdd0ede37583b6a25f16342c5812708ea019a315c3a50c5644ba5a3c83b0ffe17fc5a34dc7870a371a89bc321061227aa89ac32113f544ce633912722631d843af859f16c944be68e876ca25b070c30c4c8b99160d02794c2a91e5144ae0e082e2a2531d8c3af91278d862d9234cc6990e993c3e5208f0f141d449631c8a96846b08d400b5123952e448631c8a92a23f0d5c0b98132a23b00c4549511b8eca44661c3838500cd445e3b1875f070e2ea288ac4611641381e5d48e06a2270e146c051118f0e40f2887c33105c52d562fb8ca70d1e2d525f0c1c317c131ae3b68bcb18d541e612c9078849f095412741db860a0b040ed8fc2a21b210c6c5510b8266019c0b98385045a0d42884cb7f1a8d3aee37a86f7002939967328ebb142539963198e64a0832ad43268a1c80eb01d4820504b80ea412a826c0752099414603a9050a0af01d482b504980ea412281ec0752079414e03a9052801f01d40074e4180ea39025b2c07516c92ea603a8ba89f4701d47d14ca580ea32921f8c07507e12ece03a8bb2879301d41e44edf80ea3b7a0dbc075036d382603a8e0890c301d44304e0380ea380a70ec0751c39380603a8e00802f01d400b401580ea005200cc0750031360603a8d80980301d46004d8f80ea363a6e4c0751b9132ee03a8cba98cf01d46334be780ea2f9a594c07516512d4603a8b5096bb01d45ae404f80ea013a028c07500a1019e03a8066964701d45914b0f80ea2c3a593c075164d40461ab835102e640427eac4eb1faa3f8a883c4ef09e22c0a882c0750b321654033410d8f7e04343e54f7786263dda881c07516ca1d84880c26b05d1205e03a8019102d355e03a85d70bb2355a87fc075039e2ed430c84a720a143f631c8ac0a1f70e9456750f9874a0bba82ac07520a943de0a98392a1eb17a47678e8ea1e742dc57b50f180ea2c3c33e4f1d80ea006478e50ef8a7218e439f90ed864227e2875ca47149a43a631c8a4a9b9705ec6e550e791061efa872c54318e5438e1d28772a1c31a0433d82910475437e3188a5aa1bb190450450db80ea005c00a80191129436631c8aa0a1af1dfc33d50d587320c245a350d380ea166c2ce8b65194940ee03a903b0ebd43460a882e4a19f01d435e8d9107e1433603a84191dde185430c8977095209ac03350cb898e0fdc23f4e05803e11e411e417183863812078c0d901e203bc5148a2100be2dcc58440b182e202c2864c17b02e61632863c12706ad43163198a2ca18718c451650aba15628b2860c375054e0f5285fc639145d42de79988eca15f220c17682ef10ae02740ce87969fd715fc2bb81651fd5))))) (q (q (q (ReplayFast.packedGroup 6 0x44147c44e819be6288a167c2cf0a0d0dae1b58e80a66f1a8c3a653238d624c8a99ac37f244d0dae352836b0e9d4cce9659333002d452600f9148a6671bdc11a533188fa2432997cbaf14b94cb65d78a52a0b311d482c532b88ea4ca60a88066a0cb4b348328014a64f0eb423a8680a64b049c2c943ad875a019a991c37f056208c40e5826ea6433b3c2f48b1f09624c7643b931ca2a738748a988da8a470e9c291531f87760ee440b531d95fe13840c185eea637441489753198aba26a298bd055260d4c56357847509ca10542ca84aaa627023404783daa623005478e530f89ca12aa86bd3071b8e435a986cb650ec93a061b68e80a61721d427053099ce615444df530786a60d440939300a60b13842f953038b7a16fc57f908f163d4c061188066a14f23b45d2908e9f9b2ca48974f8f84be429a291d08f1f1d12f67e68750897312e47ef43eb897a148c1f58430a5ff2e946384c99945e326455652fd88e201f297dc31f0642279a97cca5d0dc6297a97bc0cf0a35438687081d116523d12870c2690d6607245b2847521c14bd65948764a5e7351c52a4913918e244a978c6dd148d437686e8a5ca5df05342c952eda5c6441477552d181a24b427fdc84512220d043b682131ff54bae10c87baa5d31dbc3b590fb0dba4a22973d1fd0ed94b961318350a54f4a9c56952e3a20a1632970c12707294ade13491f1256e3d128f6d1ed0ebd4b7e1c28b28a3f30eec1dc8016977b2df45de9181006247e296ec359053204b400b52db9806074459452d9a0aa0d4a96bc47d07f219ec2679278a5ab416411c81ab08f619f414a8700a5a730c43b652d1a20a146a967c58d0b16049c2388066a59b04bc59c8f9306a6164c8828153093616aa582cb0500fd205e00a88169f8b1bdc7e252cb88f61bd433d52c98ade1452963cf93220932e60328cb8a58b0d4c1ab828f04794b0e1348394a58300640968592a57f0dcc51a52bd873e3b2a95dcad324d6298a95cd05520fd4aa68eb825f25512be63798af8a56f47ec2c38f92a56b15645394537808a010429b4b4b870a2d2a959c22d06b14ac6539864f142d4abe3b586e3253d484e80c9212a55b0e6452d5203a4061daa2aac55514e54aae07190a4a55341541a84cd38ede4a7c66990faa54f0e9452652a5984e2912951c1ef053115565428ab9152a1554950c4eb18e54a7e6138a48a53b1a6c492923b00314a6e2ec812f191e473a94cc1eb05314a5e2758e54a52b47f43b552938b16163424c812700cd4a461d28a48a51f08b40d5528d9f2a2ada8becac115764a248be528b958204160828a1e9f433e845674ee79dce1f2a87dd0fb14954a261d28a46a50f29c461b8a3ca50b2aec941c3731b754a069238a40a4ff062c4fc527d84720d628d2d1a5002d49ee82c807f24f319ec91d8700a4934924526527780be2a4a6bac0851ae9398e7318ad4a4eb04ec516430b827628cc5178a0513d228840ef86dd06160ebc67f8b08a4e7485c8b78cd924e3020c8cb4d0fa47624946874e6394ce2b045678a1f1cc62942937cd7305b22eba74ac399148d153e74a8a6b0a9e29f2936cb8319ad258e53b8ad315ce2a648bb896317e549ae5d78c2f1a8d49a636e8d469ae7077c6b952678ea20d8c6148a22a4cb0d8c1b98a22a4c745ec3a8874d1aee1a245d78a60a4c3038c74452038ede480c371925ca4bf298409d8a32a46b460491a4ecb9d96299a92ec39f14b945de8bb8ad29da33b445465237a46e1daa8f4cd4723d1249623d89248bbf11ec2ef525b873e49662dc8a56a4af0c5451c5255864a0b8a929c58d0b22175c66c4347868e0d040b18118a4a32a4c66e89f8a49f2a5466e89faa49b0054092924b8456019a924ca3d0c7e291a923ca3d18e6291a922c3991495490e1cc8a3ea4830afc526523f83ca03942f0523d866225ba5c4cb89150148ee33d82910d0148e6181831b13d548de91a86dd149637a4530523594ba37a4523523383d606aa918c0150112005c3198898a45f06fc0d5522d94ca351c56a422b8dfe08ac33e522b956a48a63198abea44f072c1715225948a18c4525522389963362910c26105d1487e0718a4ea43b0e9451d521b8c0e0d0290cc369068d08d611a867ca42b0484095921500cd485e2c581750b21485622f807aa427465c174521195362afc6398a789a73357469c520f952a480c5f9520d988624020bac175232d482e4ff8553151148261cf8a5aa40f3c3420f84a50b1548161cf8a64a4070e7c52f52018b2e13a28ffd1db0ea231c46bb51fda3fa1b7436b8ab8a3fb2aec3718ac2a3bb0fd4340919b15f20d3c2c9817b23b947ee1188680a3f316e454a51d9879605ec8ec51f7806246028faca9b146e293c6ec8a00a3e7038c41b51f1a33608c433e868108f61c028f7c34f0b2530e60bb8c38a3db2ca41c28edea3d7160c33d84d10e0147a665e8a56a3cf298c3d38a34a3cb2a3451c88811405478e54584eb153547865428a8d00622a0a8efc15102a60ba28eec4d10031476e5d78a5aa3b3020c0b98cd90b25475e82a82e8a3ab3e445674b6f96de00528e9ca45061e27da67dccfb0061474659c91bb0b15473e00a84c920dd46a65318ac515a22b2c8d48a34a39b29ec31f8ac0a3972b3c8e4ca1f0c7a2b028aec2b922b9107624c83f50839471e55f8ad1238b18e456651c394c6) (q (ReplayFast.packedGroup 6 0x2a3451389f1073e3d5491acc4317e546c61fd8d0c9d0f0c9c8d88e869a1b34349334e879d0e1632916c15502de025287bcbd7195d434631b8a18995f0afc1838caea187316454b4ecda7ce29aa71fc04d06be38fa743c5931972126c87b90d10b55365e8618a328d331cbc9f286991d9a365c5328a8b15aa4814a08832b1381365e86f8d9724ea0ca4a018e758c6250026cbc2fb064e0cac93746998d324f9439987311b2e29945458ab527ea293c9168a9b0bea0afc6ccce751221365e9f2878f0e621ccc3a4853921be4fa46cc8e871b2d1a669f28abf0d3223f45be873115821ccc91a53f38c622ada743d3f3152227dc8c18e87197950ae65b8a02a4df50ac528926f143d50ae5d78903121220ec3d78f4113d635cc4f354298ffe3fb29dcc731152546c6a1182e505ce46c49dc542789c2509603882aaa83b507453d5423815e052406a53e5a7ca1cc4a0b4ecd85f63b329f2c73127c94a369468ab6968b1cac5a282e4a7cb1c1439993e4a843508456a8a0314720ae42595421a83e0ae44d59414a83f28a4a0c8a36a837506c52a4bf797ee32da4decad5240a26f2a0aca9b230a3edc50049aba4ce240c3ff84eb13553b3652e8abf158249744fc8ecd265d50465008367146d4f96a088e5327c9024e04989eca82324cc4dc8a57282a29529f2d41728224f94a0d541195aa2adc5288ed128214f969f28a4f15364614806ca01057e40329f2d3e5073e507c79a8baf0b7224244f987af060e3c8aa0fc92f136a29048178fa6a83b17d420193fea8372a2c5468a7d283316e479a541794ba2afc56091811e6950565338a6514b628eca09d02f185550465d785f5057e3eb2a06c4a92819503e6e485ab281b1284392540b94ae29f41b389f2a32346445435409803a4f342c954078b362ca45b2826b0ec1501676f93d516c9500e54390fb2321500652d8a2d156e2a044fb839f06cd4ffe7ac8502a7fb1e2c8098b292251449e8938762a7f714945a353f98366254a886c10b22194fde00a8898a51b18d453d5275a7ee437c93a928ca7ef497c56752758c6249d29facacd0dba2b529f9cab10dba2ada9d2d3a514014fc625486d0910b2a3454e888514054d7e022807f26bd4fbe8fe86d5159146e600b91b8a7db03dc05953eb8c7629ea9cac01527294fa65978ab6a7c7286452593a9107235ca86fd0df14c136663b3934f1b3218c44a889d722fe4f8c52553e78c9e283a9f2d1831e6930962158c24a7c740bc6f453e1a41e1b8c8f453df953a1b8c54a53dd94e61b8c53d53db96e22ada9ecca850dc62a329ebc59707914f56363859b0ebd3bc60be890301b23bc2014c0c3005120a615f836321020e6441453d39cea2a629e8cb290eae4f3e0e8861aa79b132c2404bb98a364b445d48bb90ec94f2e55d93c9949635cc50c53c7957229246b98a16a78b2ea43b2861b04d20e329e1c18b13f54f060e78274a77f0c2452453bd9476295c9c389ec88ef020c00e84770262164a9ddc32113d14ee613493b78296019a280c5011e494ed605a8b8e92a70f541eb827302b2254a9d9ca3f144231f44f54d659aca28b29d8c39920694ebe594875b275b072c92a53ab94ba18fc5294ddd8dfa3772926cd3b157108d611a924d00f937be2fe8deea1ab16648828fa317aa097c33e490d88f62432591c2bf21a90e4e591826107251a6655d869915594ea68c7939714952cc623a8b309aef2e94461874f1aee19a436a908114c14e9e5328a8b1536293c27582bf0ff94e965458a9b1f3e28da9ccd39915794e8e1e092cd00f54e863608c01024e4b8a9cfc1d1220a4b22787c49b0b250c367878a0f061a290294dce7d06d2436a46dcd570df60efc46d92c725354bbe23d939b25de2c329aec47b26b94e063569380a73b13dc2dd8b02a737372496553999ae629329cbc2bf10ad439e21690e6a72b005c00c8898a58f16149635393952229149c389f6a723293c54d938714014e269c48a94a71f31c46148a2ca71b297452b8a53231631ca9c5c68f21014e264fd8a49270f062c80043c5802e0f129c2c3bf1c3a01f27bdc8ed174a42044768ba5160e288a78ec0151ef63c729c1c58d232e146a5e8c11917a20aaa9bdc01500324dea9c0d3811652330a94ec47d25394e0603086f321e2098466252d180c24b429bfcb1505e54df654d8baf14ad4dee46e8baf11294de61e091a300320054471532da65a29e2014c0bb00514dde2cb87630ebe0e0c5b284a7093a485c28d485390a600c29bac72b03f54dce587859d164f2c9c3b153718a2e14549b7cb6922dd4db62ae89e8a6d708c483a41a9851a06a40fa5369874e38629b3c5b921c54d9618a8a2ea6c70e7c1ae82b91ff5374e0938dd3075911c6236847108754d8605a9102a6bf0acc22950d3a1a640ea9aec90d26354d6e2a28a92a6b315745005357860632729aac239035549a6566926914c94d4e4f69351975e28029a7c631152d4d3605180c6a69713c406253498d5e41629a3c1d5034e4c9a9a2c82d123d4c163dd8b1f0f8e21dc0c19304a687001c1628195068d0a3e1478352a6830ae43fe533f84520d428b4c59718ce356c3af8be71976052c8b44e219b921bdc7104c09981223b299ecf8d19354cee83788e2a673062c062515382163a9a7c4c35d062a0f52048c091011a17ca46dce1d22a6236c3588dc908fa) (ReplayFast.packedGroup 6 0x3f8618a8fe09c430184710453d8a7a4a8295ec6ff2709486615c9218a39f473c59c4fff8a863ffa8a7c333257912e62cb85148917122c25c4e05810a38127efc48b1fbd1e063c0914ea03f0fd480f407584da01d25e7c39d03062f3a046c08d011e0f72a3ac64715122a6451a947380ba27faa2dc5bb28af060c2f653e98c7a286a9f1c63914c149461d386ef0ee542ee5608633156d39d62dc8da89c170aac1ec4bc38d564b2a5d8cdbf11d91a667d692668c8f1cc434c8bc31c164f8c5d88dab1cea191c705869917864f8c5d88dab163a39d62a790bb1575191e538864715592c766448b1c9b571acc30a93e90c2d2ec634c8bc3176238fc21e93e30e5e382c7298e750e66494452e8a57231627b451d86dd0b7236ac87152519ca64af4a05919d15062a4c8c08a47122213ac6109250a817316436e8d47122220eca2b8caf22ab18c45224e759ca629844a8899915762a1c8c78a9713fa45fc55885f5031637cc488891519da30843ff8d3d1c6614ac16282c70be235f4216879920e52ec69f1872f0d322f0c7058e7501e3516c0788bb124de3b8436e839f22a903c652a8a57231603c25d8c6b30c2a185c0d683fb0e6649bc7298d47257a2444a058ced105e3084a358bb113d651c61ae891e9ceb4f8c3978e0b1cea29745418a9328df28bca36c05d13f139d673a945ba32229829f1c72f1786382c34c8ac1159e4f8c9f98e3f8d66438430b483d8316278c4ae8a671d962944657830701c620e441e883b17061fb44288e33020e3f3c1eb8f291c7d4f8e39793e2a17729848c78a9714ea0e7c6124607873e351c3038ea6a0e330b442b4d99a752243a5e1c7310e66382c3978bc32176299a5e1c72f20e2382c95e945b233a244448b8c210f5e2f0c6cc89f32816519c794835b141e3aee0e791869b331cbc70586991d764af4a2d919d122230845e1883b28ca245c3d78e5320e213ac6cc946d057e32bca1989f8a8db27ac79485b9140e491c0e7832b05c61d663ac8dd116c9366695e945b233a244441d946509d6245c3d78c2123fa34e48c9946b1b3250cc2fe8dd9149151ae4f48a2101c6017a5e1ce53231e2a5c4fe917f1785516e54e8ac114062b247688a510bfa516a85dce5314ae462c53089ed1476297c2dc8dab217551a69288a46a8cf29044f983071201519653e89f1195e28faa30ca9d14ce280c7688a5128b70afca2cc7ab195d36669f18d3928b249bc95e8d98a86b1274365540783a2185a838ce0b0e5e1cc48ea8cf723fa394c8388c591a8e245469e85b90bda062ca2b507193fa45fc8388d46a7c72a349008a66a6c30ae41cf8d999a8e3664a055191873e4642900ca9d1406017451c50df965e2b027fdc1cd0c2d3aee399869907921a642cd859d1d762ea41f84ebb8d322ca42cd8e0b0e5e3aeca038b65230e1cc4729917d21be467c61693e327de50d427593f31a8e244467693610a093aee616872f1c161cc469c8e5328b249bc95e940b09d6215c3fe890f10fe46742828a03018228e2705c72f0d321e2ca2d944f110b1ccc06b40f1944627b42dc888081af1e2c6ad86ad0ec22ca41308b1b24024ff469c94610e62099c262843b04d20d6c2ce80d728b24af4340858700b61c7436987251636519417d874508ae080c0d5803f1d7602cc06c9453110a03c451c4885910a3fec7058ced10761c9c17793b2a8cb1d242278210a8b71ccca2d54638f16513aa30c59b0b3a2ca45f3876128bf099ca2e545b8e62516aa2ec725098a139aa2dc69927fa34e4397878b28b24af4a2793fd0f16516c02d86cf8d9e49baa2dc78b07911b3e616859d16522f9c15887610e3a13141ad82690da61c0c14a820905f6382c51489e9144228e427585b90d9d382e442876d122220bc3ff82d509d6382aa2cca5514ae462c53389ed147616e47dd545793f2515631889f6a8a7514c51f540ba81628a2a29ca7d144e27c4a28cf5317ae3762a27d3d50d7a0fc2958d2b1155d51363f881189b5b36b453e4f41975e09fc7a0544b949e35cc50e46998e621a62a24c21f1935511e31d8a52a88b2e949335443839e4952658c4f71961414e0e49052a88318b417a543f8c7a2832a1ed3eb158150cea1989faa87718ec51e54398c7a2872a1bcf9f140550d65498a970c7a283aa19c5b91ca950c631e8a06a85f073c1959052a85b06b448f4e8785fa0c1c4f446998d3229945458a9b09d61cbc56a91851d0e50bc5274e879d0e50b2a17c2bf1f762802a16c69914ca28dc54594219536280402ec35d057214ec060831300b9506631d8a78a823291c65789f8a02f50445d78a411206405c41d86ab1ae62ed45075411975e240c80b8ced0d562d0c66b5403883a18529fdc83b0ffe17f49e353e9883a4f9e91d93e1812e1a027d3c2fd0572499c7488837120616dc9fd46998d321cbc9f393e91f4e299c7438a570b7214ec8c590851bd53e9e9f38e870e5e49d45d788fd12122df43d78c9514823e9c528501791fa405c5be82bf27c229429f4ca8d14fa29541cf8bf3122a34f42dc8e5319c627c29f3c72f012649bc399927524ce508448189090e4e33b43d78c7d1965024e52a8a5714ce024c51153e59f6e27b280bc90311fa2df49f08ed1202e2b228d8ce5324de4f94a1086ab0e4e46c430a53e5a4ce508447e85fd16fa483c564527593e65064501526f94fa))) (q (ReplayFast.packedGroup 6 0x2a422b6c2bf1ca10d165c18ba5187e35e210ac637143503c662089fe812703c40498a3514c62af454c8a891c6245dc10a85f50bfa36645598ac51c7e2b4210aca3515322b4c8bb8abd151213ac56c839f12c637cc4878911184214ac7dd842500be245469e8ecf122e1ebc676857126c22b4410a94050f221af41a28ad913fe15b4027818b1b250d16a0293af039e1d643b24215885a210c54484eb133a276c4aa8ab31c66215c16382c50f2e1e743dd87f506be3c941a28247042a0f640c185e09f772a2452682bf1f7627fa7e8c1cf20a63162718c0f1012628d455e8a991c6217d42fe8ab3158a38fc39b8abd0bea2acc5318a8915a22ebc4818ced107635e49cc83fb15e6286a718c0f115121cdc7184ea596521632718ca63149a0afc54c84eb28b227fa62cc211041a0a1c0fa4b4783160c1c6578ca920012c763c390131652449c66146478e6e29322fdcea514350ad60c58189018903c632385ad012615c458e872701e226445418949139e2a4c52e8a2f0a762d1c55d8c59158237cc488890f122a245c41d8c21108634f43d7805f0a56409c76783ed0e66291c07285fb155a0ad450a81db1f7e1e741af87be8bf717ec2fc879d0f761fd41af8f251b15316651785ad0bae176404482711fa214ec4e78991157e4cbc481890719da308469e8ccf100a3b3ca2d85e90bda027426c818b1c612d1e9fe872f282d20f625890f481e3316458e85fd0bea1ca439386470b5a024c5a3872f01e2403441e8e3f1592480c4888733056a4fea41eca8115222ac455b9209184a29bc399883ca01b191c2d6941b201a1ccc3948d9915aa293c7dd8a0081e328e49378d6501e228c27e8c78521a650146164d998a7618042ff85f50e4e0d8c3a88903120e33b46108d3d1af22edc667853d1e9a20142f4809d1fa2392a5a3c6470b5a1cbc6cc93fd283640343998b46a01b51ec54d4b478bea40342fe87290e4e46645da914f0a76405c4ac89df13422b545278a1d1be6308c1828b471221466634286ab158e3554564500d956a3cd455b4d99a4de518c6b24b1d8c8e16b458e8a8315262974275872f158237cc4878733272e291a58ecb1d18b31ccc51d8a5714aa14ec8c586470b5a339c4f64b1d8e66024c90092750e5e191c2d68b1d14522a7454b8a4125d2244441d8d73141e0ad462c4b1d9b32024c323920124ea1cbca1084eb201a453c2d685710a762c7471f93c923924d7c9748c231222243c48a8917107630844618d3d0f5e4f1c02f8f4d0a5639cc8138c35085a4bac4d3917323314bae16382c50f3a1e5c4368ecf25d6326a9e4cacf279233f49744d998126191c90092750e5e508458e82b58656191c6ba81cf20a607d410482b505c52c760498647240249d439785ad1b322c7441ec53b09d610f4a058a03107a2ada6cccacf1b324ba2a10c4eb0b5a28e469c8e471d014036397900d0c8d507e4fb8a4519e333746788caea8032e0c5d2885719d62d129b0c53b09d62ebc481890719da30843ff8d3d176e35e46678f4d164a0b1c1628ecf0bda1e5c0c587d301894c865d78f0583163c1293ac6470b5a1cbc93a93fd147228a474084eb12221ccc69c87fea4eb1ccc806c5ad1ca649d454d8ad5201a293a93ace5324ea51ec2758c411e6a2942937d41f1471276615f89d8a403191c2d6872f151a37cc4888733107651928d8cb15183a24a4814852b03c61782049c09315122a64a398a629a1b2adc3598ac88c5718ac7e149bd94d618d45484885809e419a06bc0990e91024e99080d701264d8242dc6dd13f9024e39782cb01261cbc6ba85fd0bea16b44428db110b651ec5488a9515361acc75880970cf9216e39782cb110a1c9c68685f50e52216c1659201280203c402e943290b70b2c68685f50b5a216ca1048858e5e17d44de9463110a30b24dec2cb1a1a0b2ca0091b1137934369378a5490b71c9c165853b24ce34347488903005633b4610885b0a554f963918c5d0e39035e06b936195262974a368a82a323280c66e8a508d9f005400c86ce81af4c849f280d728a61cbc165920123221b749b05467802a006400b88aea8c318dc50349ab862627aa367c01711c5035e99085ad01ae27b452a8fb714ad035e9909453135616b439782b9059626f4a31805b0f161ccc8a780d70d9e51843b18deb06b6244448b87ff0f5e13aca33545385961ccc921945293574f944d59478a8fb128c15954798b5a394ca3c53e594ae29542d693e4a8f73cd454e49ab85720b2c4d554799dfe27c2a3bc4f5085a305a316d0a50c5a14baa3ac6dd1df54fbe1ce8ea6a7a3030c28253218c8e298c1659474a55300f49904edd89da3b7287ac02721e91ef637587bc979f15145e7519d8ece467209bc01b026d2ee69548bb8a2bf05ec8af538589da15fa9afc70527dd21868b58860a2e70bbc07380e522e53b6e1898edaa64339cc9904edd804e3b725e3c4c1178d43d673990f4a06f39cc81b504f8a8a413a832c0192461374e6e9806699a71d9c6695031825e4192047c08f206139de1898e7690b700f442d4c258a863092885c03f26bd04de88581369f0b073c7c24c23885e308a80ec54520393eee2758fbaa2bf02048af510380ca440a813c53b204d1e261658788a5df175c97752a9a7a25012950c065255149ce289927293bb154c4ee4b8585722e12656c2b71959) (q (ReplayFast.packedGroup 6 0x11ac2c9812f24f52fb629d84eb0b724d9c673890f068a280259dca4f147e2944275853b0b72421497449b1a10a30aa493c6b507591ee6a0283831dbe1e6c3dc89270eae167459492db20fe04bc83a8bbb0452476430e49278706300c5d486c70d92049c1d68bbb1b8a08cc59d83ca8f731e6c1c1832720a60b8c96d8ba9024e37123cdc6b325b6185a045c72f011629f4514879b202e2a6a3cdc08b153a1e6c53e8a29152626144e1893d0e7a024c1999463124e1ee41d282b705fa26c454a85fd006224444878917105e20ec74688c3005e1ebc0fd90291fd207940f1879d102a1efc1108e2893631acc4d891ed0eb62ca411891fb23e2161c1aa49b18d663d1494e905922311ee60458e9283c317b40c589f281171e6c39e80931362022c51781e11dbe2afc1b98bed0ea1078629d84eb0e7a024c56081e10f722afc61488fd16fa172c5f98283170d1ee6369946323fa1acc33d867d08ea08c43dc41e1958207849e38abe83c32b04a318abb1cfe16e4605853b139e26444a484eb26ce0e9415b82fd1222245448b8ced105e20ec6108d3d0f5e24a481482ef0a56409c7f480e50f7e34740f0879d07c235e268ec949132238642f44d0d8576392a045c72f0115259e7d687508ddb1cdc525415f86de3862045c9b10a761cf4049879b0116249c4b3815f0a7613ac2dc86ed0dde2e1c8428c271a392e1e2dc853b09d630a47db890311fa241c6768c2116fa34f45df8f4d00be309ca2d8e731155259e39e80930f36022c49389b109d628dc56a91850e66293c15b8d431401057e51c900d1206057a493c6d328c63b7c4b38acf23fa1acc49349679dbe518c36986090daa1b749af8d0d124f249ca01867a924f1acc76f8eb10c2a105c95b87b9a2324bd2386cf930479022e3978fb31222022c65e8a3881173ecc0458911120632f40afcc2915a9022e0458fb3122226c43cd815f0a7622a4428863d143e249c4b689e70b721c32045c72f01150a861d082a107b5022e0458fb3122228e42dc8773074a3472045c79b1f66244448188a91362022c39787b8917f0dcc30b88bf0c291ee631d815f0f7122fe1fd81ad1af22e1c48f47b989d622fc8728b330f7122fe61491848f7314ec6bc84430bd1057ea318acf22fe50543b9408b8e5e3ecc48888a910a226c43cd8967100a062c18980c103ee14ec27586090e7a3e7c43f8887183a1fbc7a68d7d02be0424045804d0f661ee43e388bf0cb60a841ed83a70e662942402c18b0626030429d84eb01c6400440287e7162a307429786270a524292871cad5230a438a4b3ca030b721dcc1d289669f6730844d8872f1f6628e4399946a9f6726c47d9863b0c7a1cbc67690f51f3e259a87ac4eb184214ec7a682b705fa49bc4f190f5140549be610883b0b723f0c313852aa47f34f4805521f940201dc399921ea1eb062c29d8c2110761fac2758e8701c6252c2979009020e16ec313804d05e61ecc1d087c69f6726c4275879b0e5e3ecc5198a390a76518c51b908519793ece39789b11f661e6c4d88ced21ea518c9e450f599da4e927d9cced1f6518ae15b82fd0c5643d27d9ccb7278e280a4d8c79b150626c47d986dd0e5e2a327d9c73d01261e6c54189b11f66394c546923f122e1ebc48a8d3d0b72289c4c0893913e21c36189818b0be21c341ee83db06de0dc41d49368a47f16e4a094fb39362289c76f8a8b247e394c4f88313031649bc3868fb2a4df0dcc1ee88ff109d347e26e85e91a3e2c1a91fca8b0d0a1a245428c8f1bba4c749d786ce9dbf1e14624cedf27aa44624d8ca27150e518c5458fed150e1cbca318a8b06e620bc4d893d90d56185c0d6891f281526c6543872f151a518c9e38a8a8f371e6c624872f247e49bc55b918313622a42937c79b25d649ba82cc47520b241bc47252eba47e1cbc9fb8ac10b724baa9fbc63127ed201629d89dd1ebe20129fbc79b15764fdc86854158e6643ea9fbc79b0e5e48fc8bf853b15764fdc454879b0e5e45fc67189fca7ef07dc29d899912a213ac61090e527ee27f28b9c2b7074a0bf48b95413a1c6502e3998a3ea7f718f450953f799da1fac4178edaa7933e7c4fe52df8ebe4b7c3b053c7985230bc65e539787824eba95ed397275e4e54647d2bd025e323a9d7c12d24fa4de29cbc3bf23460f0400c93f697db240c6768beca6f302042ec93a3264b11f496052bd8dfe08dc95e847d0d054c761df9378a5d73edc4fc527596c237ba937d34f152548fe5c4879b8e7a024c3cd878b240340f42cd859d22322f9c3b049b19f6e27da3cdc72f0e0a1e6c4d8892b145e28a45138a2d146e28e48178c2b1a3b1ccc510479b8e5e1e6c68e519985fa20ec610892920520bbc91f852a9a3b5054545479b9a3a1e6c80bcc29120633b465b89f28f373474397901709d61e6c8c1888113ed1e6e27587050a7630a448188fd19da3e0c5be85cb1af22efc5f98403074e1e6a893c76f0ed60e5c3698e1ca1eb0adca144d1d8e5e1ccc68e5017951a30a4481900d99da50aa7ddc47b264a4e6a728c2b71a2d26de4db8a928f3716e429d84eb1852240c4838ced184234f47198d79176e3d34739879b263926f64de8a929133271400a80890d9e006400b9145206a2264425887d282538c623e823900f5347653e8a8b147e2a3468e8c2a9b2728ec4a589ec987f412c8334963a69e) (ReplayFast.packedGroup 6 0x40bc94f496f8a762adc5229183201a27da164c65501160e449fe81f30e5e0b245418a81151a4f645428a8b0b723492164c7330caa022c1c893fd03e60b245568ac11572291c55f848ba3021a3c80a42c981160e449fe81f30e660cac32a87050e7a024c199857109d630b429d896f05922e2468d94010e9a222c453890f120624147a68ced118e2edc7198d79199e100405089d513c62b24528945b05821e74436848b16b21b9437387ca8917119c2458b6c971314ec275895915aa46144d08ac7149e30ac4a18c231caa24444878ced1842230c719852b0cd210b4233888310d90b2629d896f09d630b41648b891be21a3c2dc8edf253d2e2629d84eb12b22b548c289df13422b1c6158e550d261a44488890f122a308469e852b1d9e439a4ead0910c4a32f2164c96f09d630b416582c91be21a3c35186a50b7225344e9940111d240bc44588a724a24aa429542c989d6256456a918513be2b1c4a18c230ed6395434986911222243c48a8c21118634f402f852b1d9e029c21687bf0f760b24434819f193525be2758c2d156e2ad49ed8edf197919264ea896f0c922ab24b7c96f13ab2ac48688aba92df18c49fd8aac87231cbc1c8491b85861e721c8c1f30caa022c4ea83910caa1cf4049808b070646246d8896f1236437a4b7c01b0b3a2ca40e2907e923719541c8808b0e7a024c1c191890e6616e40f9919f0a7636c400f801b1806362483f81c5034e0eb4a1a9061094e128c1cb858f079625bc04289110876308448d904908a10e460f9865501160e444ead1a113aa1ccc4e0874d11fa2df44f291ca93ab2e24616873313aa47544f2c5b925d1275619584eb0a7624444878c212802487a4b7c5b913a9246e275852b13ca3c2a1c8c73d0126022c1c181f3072204bc83a92c51b8a097c842876087231cf4049808b070607cc32a8391233e246c093907f1f1e0754830826b072e1d8429d874312de02d46b685b9239245fa6d8caad27f62ac26b6cccf10fe2df473d89d5a3fa1dca48dd2c506ae01940308f8f25710e4639e80930706461c0e58b291f5a4b1460184a7093a04b42c590d31ad907ce39e8093011607cc44c872f0721226611c8b5b218e1bd400b812d06ae4d2482a4701983a51a21c8c08b03e64ff432a873d01261ccc5ad8db1113204bc48d83910106234c06589d50e861c049b58353031a503c86449d596b6246c04188d3019602d4729905705c601941ad91710da627548cf4c1f89d6307a6d8c73d0126022c0f98b5b0e664ff419593231132246c041834b1ca6234c8c380b5029e0d6c8b886d313aa2a3451f8a8b1a5230aa4eacccf10fe33b45be890313a9246e09783cb002a473c1a9807525950d2e04188d305c241d46e5834a91a704bc0598dfb2061226639e8093011607cc5ad873327fa1954382889908fa234c48d808309d63b449608a3f1516372c615835b1a512d6e37b8237218d246e23e808b03e64ff439e809311a6020c34d92c10b5a372c1ad905516621294369891b084a394c295888b18422e9448889d58ea227525a7c18b140527568718a4e91a700641e5939b00c64c5a44cc8d300fa01fc03d889883e71cbc0f94753991e005c8d193ae8e0304bc82a82dd08ea02cc6fd859287233e3c0ea826920e90a4e1c1901726d6371c03e807b211907ce32a873d0126022c1c882390da21c0496a81ab0ea61ccc0f98293052a363a3a9cb890d0a461c195835b05ce02d43a989d48e031cf4049808b0caa0e443688239038207149a383ad27e212745ad8db1225d1b4611c801b070641848c48357024e2c3c83f91f1268d0e4639e809301161ccc82c8b4f0da20ba4a11835706a608c411b83cb0722020c03d90c90e02032c7e0cb3100cd1b4682a837f08ea0e447e0812f0da2164c2ef9278969f1cf40498b4f03aa3e3c135826923e20d425a7c73d01260cac0e583911f8204bc36893270696177c2f192791b9611d482a46d18da24fc45a7434b825e44bc9668593069611d499482e4872311f41c886d127e2129c83d869b21a713342f1439188fa343c96b923b23d60e4282cc38321a64164842c74305c5416682c81d504d647c46e350598396405e5948c030d72374a32ac72f0ca92cee35f8d9093632cec541485b80c6018436646558e7a024c04587b90caa216c39989b0a01b13ac67349b19f6626c400f81c916ba018c8ef8381024e0eb41a982330796020c240858e93633ecc4d88fac9f6701840e88b5c9f5b41540338127258926c635f86151f5a3ecc35f89b09f67126420884a526753eb624c8411094a41bc4694edfa802243a68ec643147926c6275861509321044252841720de153c47089b111b92fb682b86bf1ba1216e32a873d0126022c3dc8733285e45f47d0885b167750fc543485ba3fa2fb459d46558e7a024c04587b90e6619545e189610d563f1430b81c903a2216c98b905500ce47741e58dcb00f6032c818485b882e11d420884a520de238c47088d3115e227427583a518491956045873d012650bc3dc87331676347498b83971dbe0bec42d8a87151a28344f885b90caa3ca242dc4eb0a76216c56089f90b72339a42dc53b09d63eb42dc8bed19ce216a7d6cacf1406287c07181df1e522f5c1794edfa0aa4c5c82b82e503a2508c1d68067046e054406583cb1c62164268ec6b508ea48ec93c8d0f23d6)))) (q (q (ReplayFast.packedGroup 6 0x512e158821104d61c7aa1fc0170466468c1a854178c662ad2a0ac72f0ba6500ca0a91050b2e505c8649273235e2b9c9318af70e7e492462b8315039a09d46415439862a2bc2931c8ed174a498aa0bd4150b0a44142eb941723464acaa0bc5d30bae10e4a0194150b063a0c2ec889d27aa0052a0ac72f0ba6505ca0a9437a4e650d62b78516a1e743cc55f5433945e0da455f542b8c722ae2a14cabb284318fc53a541b8c7219445385417a80617642eb940b282a1a74209841b22de41bc0938067113a071c00b82332346185c1a886cd12dd50562e994138e5e4b22a07c5d90bae4ff69fe8088a817500c8b5c77722d5500e3978ae0a8030ae41ae831522d94ff631f9466825704ac64e53fb905229329fbd1370e7d272654d8caf149d136e47688f5174a34f499691ff1ce625644d08a9b0bda17a4a2d818909b627228d9c82d174a47fc8d98ab49c6f420471b53f18f0e45a29eecea714c94f6606793a4a7ab0efc96353cb89ce1c7a9e4cac515661a3c56853c78c9619345055325a20a16542c28229055a139c99283549c27271473e83731c254ec61b787a2a75f06241eb53a5a3ae0dfc12f8356a747062c4fb5379803a04bc9d180f71672143c05940f5878204b407a5377897214548ab92c725990fce1f9849ea6e70c444f3535d8bae176400c509186e642427d3c5d70dfa4d727cbc015003200fa010c01500320082659d3b121b5179e1b1908112123e5c3d78027011a3c8c1eb8cb3232627ac4f989690bce17947d3536ba42e145a4bfc903174a30844bf8e1085b30b6465750f7a1ee32529a3cd391206242441787af268e32ca9b4ca65149e280451b945115353e5e69c8903121220bc3d78f9719654d9e1959334a69f0bbc5eb9150a69327dc5228a5b168e2a429a3c37305a539062cb93770ec63904812851aa4a7494c28d533ba5a2019a6c9ca5714aa462c6c944778b26162c0a68476a65f04b4994c3c101021c32992c0750e3d4bd641d8b5aa5d72d348374d299a521daa972c3a5149d1c363868358a5c328b496fca91148a37644fb52dd953a28e45288dd914054b6e5469437153925d61d283a912ea01ca96bc2310d6219f2664c12f19922ce26efc0631bbd3c3e116835699933c3c66452d5851e40c2489c66912261db207ac0f5031e05f2967ca2d056e291295cc58d024e2ea430a8765082e446295bce8713554aa69ee8a70a50b131c228527ba5ba0d441ac826725c149be027845a8d9b415497286cca4772aec8fd8ac2a43f18f450b51fb8bfa19aa8f8c019002e005401092831199391e15b8e46a3db10ec228494b89d6252a8f5ca2f250a2ae28eecd6b160a103403f51d984260a628e7c35b185f1dbc617874ea30f0e94707517da09a163204cc099147143d63558fc4a1cf2ce41198229259e01f2871d0c90c2a127403350df93f2434ea2a89fca1a300cc1eb50c98c3209ac30a50c7a44a291a848c2b705fa3fba846d059025a4b3493e807aa0b302040419324a0934f645415017929a26544e98b20915f25144c689cb1641227644e80210c7622ba682c3011a0940369978abe9fa3512c5324d6d9ada37aa147c28f06ad3e56392871b051606327acc635156d31662ce8be683af075c62c4bf797ee30a2785c87b09c13b7e31a89f69db74abc749d2890edd382e060810889670adc259449f88b2115c24f82b29b634f2c5304d89944624044f44d6da88a243a691c32b1fa133fe5ad8a26993b164c691858c991332245588aaf13ee29bc0c584df13a931e62a98eda97130bf41828a0496db1d94255911896b70bf464e49d58be22fbc6d449af8b3a2ca45d48ffa81171cc4045496f84da0e5248ec74d11fa2df49744423894e108a472d37325bd1046208861491a733fc3b647b99eb231f239ec2b71cd51b462dc929486970d2c55f46558b721dbc245cb2b199d0e4623d8590869750e456642c998f236a20f9c593024e16aa0d1c75326f24512045c72f03e62a4c54e81a3152a4f7c1648a9b01162a4463888fd16fa1db41d28e92811707cc53e82c915362a740d18a95152617f44c289c3127a022c165873314820e940188911121e33b441d88b9174a00bc3a68751211e1a5434b835b0f7e1eec3eb8ebb141e077c0ed8bdd0f3a3b1c1f085090a06154c06242c983e61cf4049808b27fa1ee486141a383e62a74549808b0e7a024c1648a9b06962a449a788990e6626bc52083a515262a442fa8a7d0cba26144e1893d066607dc195932303461d3480a890311fa16fc2de883b16fa1db437787cb0fc60e44729822487230e9439584f1220e0bd47e1830701d5089667687ff0a060b0c160891c834718c42fa86a30d4a0e44488890f19da2e940178751211e0d6c3df87bb201e0b8c40880b5035a068c28487ff0802220a0d1c7e310760e9439584ef0f3a078c17a8fc303460c1c112806d01d50e461d2876d1796370c61386ef26062bfc0398909163e209c3d7818906ee382a1a5c1f30e7a024c04582c90e6650bc507839117862584355889916b63ecc30b9145091623941a582df11a5122e20891dd262d0e46549863d152d0b269fe879b20b21e6c9fe86d083e71954164919f0e5e0b2432a808b07224ff438281f30e6627044b78aad15822ae42458a4692df27044b789d50e9a23f45be8f950b7239d494f49d58d1e37c44a689d30b72) (q (ReplayFast.packedGroup 6 0x1cbc23b824323e21bcc9648599220a16546e492ef0ef6205a964c24301364cb496453439f4608aa996c4770136090c397931b191e3e9c35d90f3a72e205a57cc639157d11de04d82430efa1bcc8799343244211dc3558bc312c23ecc6e786170cfa2be49718235012d488604192150b3244142ca8dc908be139c38f825d04ce099458d8d0b00f511de9a1877d21e6090c379809b259216648828dc9265a117c042847b08ee01fc33f80cf012e4882996c77d0486026c87992c90b323724882932d20c9485683d858b0b1a11d40908dc924294d0e121877d0de643cc92986ab1786318430b867d0e3e025c15788faa65b08ac12152c9a0f6481c9c150f38486026c7d7c6f31f0b4b5c98d4f7b83a22f5262eca5d21e6291a35dc5970d760e143b24ae78bfe51da04dc72f0486175c8f886f30136355c55e8a770c8618d450d8ab3055e1aac630871e8137090c8f8809b15ce29be537863f0c821aac5da8a0a95cf026c39785d315ce090c5388c5d0e7e195c32582fb142a3e145564c5da3e24fc455f82430e5e174c2eb86f325923ebc52e85d90112317404d88ed174a4204342933300fa033ca1a4c5d848647c42eb86f3259211f494e935d0d06317414289cf8eee1c8a414cabf14ba20a452349358e6e40d204dc2430bae47c4379872f25924fc42e98ae7087217642d68faf126a026c31f8a6b144a311c4768ba52659026e2b889491322273c5388a93145e2afc52e943301123dec623868511da23ac47a8bd31b0e4ccc4168843183a34f403e8c8d1da63a8404d82570f761fc49a18796926b4a7449a868514de3dee5498a2f157e3dec62352c98b3244142ca85831b92139c931c67f04ba1c7a90cca2f280229728f8c72f235f1df48d751ab94ba43cc39b8a469f5f17642eb8c8f27f9242e4858a709e43072c1054e578c725082715c639158537f61d18b029217194455d42438e6a090a44ec1d10d82187213aca352386242c6f142438e5e22746fe91af14ee2af454c8ad11c56298c12194130b324414a2c8c0103a218749398e5710a23c8413a8a4c9e4332544ff4e5794c62af441d84db04eb09d43218a1a89b7293465789fe84871cbc44e8e2b1bfa46bc54c8ae7158a2b4455e85fd14ee136c1c78f210b32441472b810b0b2618d45598c0116ce190c50d82b1039a18741378cd9010a090a790c72f1c564f7272bca63146a0ae41b189db133a25548f3869911fa241c27a84f7108234f490c91c328b6087410f87991e422bfc26b85e89c5722743978dfd235e2af453b8e2b0b32441439b8a4d1cae18d47d98ab29caf2b4451a92bf1852240c417891f035a18d45ae8ab29c57227439791af09b6162c2c6812727964b226fec89d09b61cbc9eb8787235d227639a8e2b113a1cbc573940f0b2e44142cc8dfd1cae3ebc4818bd30e7e0bec02890751cca30040e8861d24e60b9a83ac2b1039608427d7d1051f6647fa72bd40f0b2e46aa6fecae724c61cfc1908dfc9c57503c2cb889d0e5e2b9c62ad1ab24ce240c5e9873f26ca18fc18a8a24913b503c2ca91050e5e395c289889d077b415495091d705ca0ef40e58330913b503c72b872f15ce165c2ca910509b6227462a8397077a2b8ca2a873f2742104c47688eb16ce2e9458a91f51f5e04bc66494090b26130c38f825d04ce41d262ac4db259a1cdc57194550e7e4e8420988ed174a2d9c9c7489da81e165c39784ff113a0e5c1df83c1077a38aa44ed40f0b2e1cbc72b8ae7220a136c966873715c61cfc47691f1174a104c8bd8c83113a2c1c0e38c549caf1cbc573940f0b2e165488284db1cae50dc1de942928f64e849cf861ca8f72b9c9fb88ed174a48ac5379479957231c4556545595c647c439f54378e5e1cdca14905506a208a412f825d045a0144836910ea8532b8c39f90c923e14e3e7d788dca3e323b45d291f119324e3c5398635155d47c65378abe9caf1cbca07910521922b82715cae715c638ac924873f007623b447588f7174a20b458a87af22f6320c98991eb06e6454415b8b5b23e2079416a8de30282060c04e84ad1cad503e39a940f28271cbc9eed43728250a965278a3714ca0e6454d93dd054a311aa0aca3728022992a07c77d09b616342c5812728264f2e78691d1252630045b34a6f8c6629ba709c0171c254c96775858c9c57492439f88eb162a40a4641477da83650a23bdc2ad2795136e2eb877d0b2a139c8828599282a1cbc2ec84db102e29dc55e86fb055a1c7c600945489b7505439785d70efa16542739105048a16649f885d315ce16b4a0782710df60ab471593e50e3e1dec60082630532136c73281ef27ed38ae2eb86fb077e4c923bec77d282a4fc42ec85d70ba61cbc715881715a2298ca2c92c922de106c08584e728f21a1439b93fa9c575054397877d27e2174c5739253259249cc8b78413083617642eb93fd0bae139ca3c86851802184c092807d1c56052c1744e2ba3563dec39f82fb1c5607ac1578208a8f31bec3bb871aa8e718cc9ca546d8c662aba929d25328c551ae3198ab8a8c72ab4537c63f14dd494e319864b14e11df639792530efa516653b8abd28ab18d45595253a8aa1df63be8777282a175c630871b0d7e3004093945124a55156a0a85d70eee1df49f285d918960abc9fe4c9999322ae2a29c633011151462eb8127029e1644147935d0901) (ReplayFast.packedGroup 6 0x11542728067113a175c2ec80890e5e51cc6ab424381a64b440c0809b048630045fd42438ba61cbc4c385ad03024fc412193d512ff1cdc42dc85b05b3298c5688a99149a27fc16c91fe90b73a0c9fb42438a3602d42e9872f130e16b40c093f10486136e39b83c3a6922d1c9fb913711da23d45d287ed27124e449c593bc848702d41df8c2d0e6e090c5628ad115324f2452689ff157a40043f38d9b183a18947084243a7ee44dc119c8f50fda4e4c319824281a717642eb809b0e5e034c20c8233053341946ab42338136034c20584190e5e06049f885d30df601f411991050b0a0ab411381f10532261c19782a5236620e447693f714c6136c54c42a5855a07ac0df820885330efc95941f1878607c414c423381a645bc085809b081601f40c084190e5e4fc42e9898704661cdc152877b94c62b449e493fa854b0a949fb88ed11d62e9458a8c990c662f52119c72f0ba6261c0c086fb013610642ec85d70b5a4fc41df943f04660d6c93d81d903e207ac4d389c11cca2b145598a99149a27fc4bf8ca687ef399471640d38bb2175c2e985ad01361cbc0698d5726ba005c73e898b008a3e5c22a84d5114231dc120ce6711e9034e2eb81810136034c8668bfb0c322cec86485390d0a3004882851b16d21644240801f03a6175c882851b16d21644240801f016a1cbc0c093f10ba65144120877b1a72216c1fb94148ef71bec1e18fe687ef2b8c9fb8d3111ea0d8c3f693bc81a70604069872f0ba644149f885ad1fe20fdc51a8a6315a2261c77f89fe87ef0ab437d87371cca261c19793f707ee23b40ec8ba50ef647fc1cb93689fe34f5406943f7a7ee23b44758b1517aa2e941fb88e78c6632623bdc20911ce0a62069c1810bae174c9f8809b0e5e034c3bd851b00c202d481281490b22120400f828f04823fc451a8a6315a24f244ff831317093fc637d8fa7078639947f3c2af25453e9e90c85150a7218cc9a44f7b83820cc26bbc26d04d6342a5ead1f114590606397809b1fe206022a4c5d90bae005c37f8548939327245324afb80ea44024f0cfa7272e00520c0c181220a4324a0143f79536280451b8a4f06364aaa101c32f041106061fb818101361cbc586907b0b16163423a89e115f64b4497b85151682146c0338539016a35dc5f1938300f60714117843b0e6e2f548ca81ab08aa080c828930d26922d1c3198c5c97c71cbc0968be3102d35de0408c8f02612bee99283f783023f9c1fb8583280644142cc90d51f462f5437f93e092cb46dc5718a3487ef3f9c0c083f725a2146c90b847500ce3deca0143f79fce2bec2ec85d70e5e0fdc6ab89c521b639f4450929b057235da1fbc5d31fce146c90b83f713c2060423a847d0136500c4b280cd2686019a4b2c07d225a25927f3cafb0bb2175c0c0872f191e1d4c6ab935d002a43ba57dc1810e5e165c7f38afb242e11d488592d1161e4c32885cae1278a053c7a24b4794c6293454c8b4713fd2bee3bb88e490b728d456892bf236e2bea0c0c72f01363fc442d818128064b4487190c9220a162a7f8c41915c1216e04d885b0832500a42dc1812806216c9924eb58392186a5dcc3bf267d2d7e8738ff096a3026c2b1801b26f12ba61e0812d1f25061e2c3812d2582005c4c541818136500c20c8b5f0302061c42dd0c92209061e04d841925a22d4428d41818e5e2ba45af8a631aae09c4565899d12aa500c2e985ad146a061c8828597048a2b444c389ff1d22060475a41878e5e2b14565809b0832175c28d921708ba216c00e8481030e2b448d48abd0d1224144638dee90b7026c8b5885a96bf1cbc2e98ae915322b2c6ab8ac50136500c20c83bf2216261c5af89ff0a362ee405a8ad1157a1cdc34485fd0daa29346cd900183160c1c8004d9b8fd22e94461866b0426366c1a8510b8e5e2ba46ab83bf258e4e7a877c89f01112d7e2c28595220a026c9d293d906fe0a3c2878b5e9d0723b45d287a926a52d7e2ec85d726ba005c8854ae995d2500c882809b08324322574c09b2806106428d8b5f25a22ba45a8d0e3242d2ba6a018b5f0ba62ba45dc809b08324bdc968851b016a17642eb85ad17c60efc741858906a60d641708b510c352f8e8a288a1126a0c3c0c58af717c64002741c737226e1cfc74188f50fda4e22741d13727ee23b447588f5174a30743f693911d062a5c4fe938714953a0e6dd835b287e01f474184250c722a4c4fc8e11148d2ee604d841917712d7ea01809b0832146c7778b690b221174a05939f16bd35de18d916c980b50cc52e485b8832034c42d8bfa96bf505490c8b5f180a1a2487785fd1aee23b29cfd4030136106428d8b690b224f2ca05939ea79717642eb809b26ba00543bd8480a73f026c20c851b16d20efc9c7c353029e3e6a602ca312802297a5afca33280229820c3c6c7180906060c381811c3104060808b5f1fbd4cb682a943ea5df4c345b2910087ef0fdc6fb52df891e17a2964ca65268228da910cac70bee2ad28f8ca45255a4b7a71bcba51c6d30166bd876492cb013c22a477b80c61054069c0d30a3511de60289ea848727e45499387148d026e12191f10de64cb404d86ab1786318433e86170e3e0a1404b409b8e5e11dc121809b23e24e0456886f3265a298c559877b010648549108599220a165451a91e71b92139c481871f105e0ac44b28a1a8ef7))) (q (ReplayFast.packedGroup 6 0x61c5318abd149a23e450d418795da34c207acdc900ce0ab470a409581a6060407a8095026344142c18e2081eb026c07a840b08321cbc2ec85d72462355a04ac18101a61bcc04d93150e5e1ddc14c873727e2061c1c780f5081610642ec85d3130e0254197813100fa4ccc34282411ad20abc0f5844b041d09061208e2c8533372403382ad0e3909d638b82850cf9061e04d80f5083217642eb872f0302034c9f888db191e514c95e40f58bb2175c397818101a61bcc07a81870b3244142a490d50b0637249988e210cfe355c0218f97012e09741058f1c830f060407a85d30e5e034c39b898712c2061c28d42339b92492a0c3c0b51f4e2d1a098c1251e7903d62ec85d70ba616b4397809b0302034c9f888db191e1d4c4f0935d126a3e5c4c5804506121cfc22a88f509aa34f464888a081a71cdc07a8131220a165404d80d30a2608b4397818127e210640c3422d8e5e0ef2069c131220a166407a818101a630049e740d38e6e1cbc0c093f101a6061e39a898705320b62069c09b01ea04c42ca910501a61cbc0c093f120aa1cdc5748bb9089e1cd44c38233030e1be41164233a7424f3a116c98720aa2ee40c384e3045a475c57d82650e3d08b64c380b50a1e116c027922705620bec38f8685045a4fdc119422d91da23d45d287ed0e9a4e420c3d32d126a006440b89c5272a233457b8ba718e104c607a80d30136162c2c68187045a49cc28b844d24e63364041809b082a10640c0872f0e6e04c419882e512e64062098ccd9010a020c098812523760704909413180ce04c40e582b1003641b2116c72f01ea026c06981870e6a261c0c093f1083210548e892930e6e41540e282e905c602d4116418781ea026c069858d0b161cbc0c093f125a2145428d8b410a7202d40c386fb0df22f8c13a418781ea146c05a85150a72026c5a092d101a6162c397818127e2061c13ac73721c60f0a0c3c0f525a2034c2c590e301a61cdc07a851b016a145429c809b16824b442c5872f03024fc40c384e308da131c22a806720aa013c913822d85f608b4119cac515662b4454c89ff149a400497f87e8845b08cc39f41878b1a04b43978187077e08b20c3c58d025a026c5a092f70b160604397822d16be061c82a804f09ca11c422a422da72a07c6a298816830f439c5af82af25324bf482a40f5830e026c07a841904e9061e04d80f508161064069818127e21cbc0f892230df61be42c58593199214340968737030e384a0f8c09b01ea1064397818127e2034c39b81f10e6a261c11687370e5e0cbc04d84150ef64414205841903024fc49668f930b0e0a942f384e309a61114a2583f6854b0cbc03e82a507ed07c60698737013603d420c872f03024fc42c68735130e2da40f8822d872e08b429b8a34845b4fdc47688eb174a2c5497088e723e907c694991d1045a060404d835104da099c70a851681eb07c488290c901ea09d639b827484ff28d45318ad113fe479c13f8f5284eb06049f8872f0ae234e439a898709b60f0c42d8299013e04f40b28119133a276c5628a3514c62acc5688a99149a1fcc2fb85b707561a642928836844f4afc13a89fe81eb034c07a818101364e845fd40f5844e034c397818127e207c42cc87370e6a261c22784470df203d42f344478e5e026c0c080d303e21cdc22787350b2a089c9f8877b088d113e0c093f101362d442274447930e0cbc88285990bce0fdc8ab84e30562512c38f844712de098c269858706ad14de5688a9913fe47cc526444f999204bc2278592830f006440b8017193a14dc0c3477b825a0f0482645e78032384a227c4e32509089e397818127e2034c04281f10b3244141138737089e007464e810b0e6a261c26d8c010c3a06b40e689a71d5a4d1c93344db85321dea227c22703e2166404080d319c2438c3978181044e1cdc9f88735130e0a6442d8a3514c62b449e48a4d236e0e642f34299a7ee23b44758ba5162a4d4c8ff89c8844f06040f89105055a166437d872f01364fc41df87370e6a43245dc807525861c7c26a8987065e4ddc22782111cca28d456893c91f6a27fa0f8d32501a71cbc04d818101a6175c2ec8015044e1bec34e81f1053210548b7906f26d6049403382ad1aee38520f8c72f0136060406985d70bb2005411381f105331cdc9ea84190ba616b49f889c084872b6c319935a83e306042eb85d901a6005404d8227082a45bc0928067055a07c434e86fb26d611244e74241a7ee410471b88ec844f034c113824125ee033c8828afb279d090639785d301a6089c4c381810bae176400a86fb0b5a4fc414c8599220a4f5460082ad0c3a1c7c0e684d50486090475142998302026c37d801d003607c428d80cd242e3004240861d00ca139489d81d2844f034c2e9822725ee033c2c280b30e6e37ea121ca3514c63a4456842278302175c2ec80d3002a089c9ea85d30b5a4fc4397898712fd089e2eb80d30bb200540f8872f0ba6261c0c093f10a3602d426d41f1803a06049f8812f20de0efc1a98ddf0901034e2ec85d701361cbc12184190532026c12184150816106406985d90bae174c2d6818127e21cbc37d807d265a227488282ad044e07c44e0c98710b522762eb85d901361054205807d265a49cc397916f0e6e40649098f7b05c9090e06985d90bae060404d92d104864d7400b80451f2e) (q (ReplayFast.packedGroup 6 0x1a5c34a87bb0302215c29582c7058a061a0c0c7f10e5613dc658821f068d017604a80f10ba6026c049805d15b21c142d6818109d6090c47688eb174a40340d78a5f14621e9c56341af8bfa499c96440f18ba6025404d809300ba2b6437d82710b5a1e1c58e81af09d61cdc571873f11d603c460e894d13a62ae452f8a3114923d941cc80e5236103c604a85ad00ba1bec2e98ad90136024c3c38b1d035e13ac47688eb11ea34f4984823301e230745e2842d085e13ac7a68b83176e2c5414c8a2316461cdc51042998bfa4d040f5423391da28bc52e82b9289e41c20d7ca83144e311c47a8d3d0c662a04078ce9709aa17a204dc0f1087a174c02e809515b21c1413885ad013608cc4ce89db158a2a6455e8a8915a217f427581af146a0a645598c711206241c6768c211a7a38cc5e285e928b610bc6d341af957a2a644ed89551852240c4838c2127a634f40d78bc48467025402e809b01e2174c56c823315262a6c6438a29053209fe3198a908467025402e809b01e2174c56c85ad04660a6413f82a504e223b447588f5174a307469e8bc5245651e42178ba5170618cc8478d790ea2516c96f8375115d0a96541863315010a662ec85d716763ecc9968fac8467025402e809b0ba62b6438285ad0302090c04a85ad00ba1c142e98ad90136060427580f1087a09c447688eb11ea2e0c60e8d3d178a3d947a693091af217a42f692df096213840ad8b10835f0af415d945b0bc1060649c89bf13022a148c68a83144e2a2c1b98315188e34c447688eb11ee2f4c34b8695105a30743d78d870f461f0c3dd87d9104e06043fe852b057a0aec0c3c42d0f2d060639584f719620b4c16a81af018e062c6a740f1812a01740788b1d0ba62b6413885ad0302061c4aa899d15322af453b8ad10a7a222c6108ba511521d44a2d8375206d061e2e98233030203c404a805d163a174c56c87050b5a061c56c827f8e6e4fda0c3c4eb11da23ac47a8b83174a307469e8555178a48446bc874d0bd2333c96f84410d2e20f20c0c095030103c62e9809515b2061c0498c55030e017437d85d70f0e4f941578737289e03c20c3c05d0ba616b404a81810136061c54c8abd14ee2b4495f853d1b721d420c3c5d3046602540c0818704873f8c116c73715c5061e02e8187012a026c2e9818115b223b44758c1d045908ce549863f14d508b62e985ad09d60d149084187a8b2025402e809b0ba61cdc56c945481370efc04d911083031f24544413191da23ac5d28c1d178a4df2078c095026206042e98ad90b5a34e495880f1156628b47a589f681e3269c2fb8ecd1faa29342758fd501e106065318a5b0c96294a098ca8915021934506405d812a022c02e40f593ce33c4503405d8ba6025402e80f515962af404983bf15c218ec31e8a7714361ddc0e786170c32312420b86cc81eb174c89185d3012a2b642d68aeb09d603d439b84eb14962bdc4758c1d19ba27f207ac6390e6e291c184873f0e0223aa02ec0950ba62b642d691af087a01744aa899d158a2b2c51a8a99157a2a2427585fd0c6203d434492831a36347c6a98903057a0aec6108b251c9503d657085d3012a024c07a8ad080bb174c04a805d231e2a5c5618a331576311c47688df056e1bb202ec5d3224202540988aeb0b5a2b8430484eb15e218e4329894913222ae49b28a5d06ba311c5e782b900ba23b447588f710ae20b460e87af0c0618147c382d51eca02ec3cb879910061f840de80e907323fa2098c5d315c22bc431c8a93188e23b45d291eb157e03d63bb8c4881a70a6c8ec409b965216145a54095845a44140c080d30de616646e4845f266203d49f880950466026c03d83930cfa025c685409b8466025404d818101a61bcc397822d220a16646e4824308be4cc407a93f1102e00544e28f9721b62ebc39a890313162f4c39f82fb063e41d49884095845a44140c080d30de616646e4845f01ea0254397809b27e2061c13f8735026109fe5318737149a0e6413f41318e6e2fec33e81f515c6025c12e813111da2e94197820924ce3ab2121c4e308f6498a116c0d3012a0604379921501ea2c344508b6f002e41ec39788170e6a262c9f883210e7e23b45d2937b0136090c069809503021bcc90a80f516de2c3400b907b0e5e205c39a898b0b1a4c5498d8be3016a08b2121c0d3161a03d404a81810de6485473e8735228a4fc44e2872f102e16340858c4711da210c11990db182a090639b8cb28467034c04a81879f5e060207ac09b0302034c98a80f50b3208ca098c2430e7d03d604a818101a61bcc39b8c8f0102026c98a872f20f616348cb81312706145c07a8125029601f41728f7b05d104c60698c8f010202542c691970136061c09882278ac6145a0c3c0950b1a042c06981810e6e323c9f8872f14c62b445268399044d04c604d81310e5e06049f880950b1a034c83d86f30e6e323c0c341eb8c66296a0c3c4190102465c08593150a2e261c9fb80f511d6049458a807d17aa4ccc3428633105104c60698c8f01024e0c04ac5d90bae174c2d6872f013602546ab935d002a005c6fb898b1142005c7cb80890642062c39f88f51a7a17c426a8455083251ca04ac0d3030204c40698c8f012a174c397809b03024c5437993f1130e1ddc39b829901a24b4428b84490e361c8c6b4868505360cc41728ead06b6) (ReplayFast.packedGroup 6 0x26bc59c858d23ba049c5d4467f8e0a2b82310c12d078245f42cd858c8bcf00f401c892d130917663e3879701ca40222aac5b7178914de52f8399149114069568a4480430f048d18020879302d47eb40f1812a022c07841318c3a073c9f440f1826203c46a0432f8aa2295216ccad9065d04c6098809501e20b6439a83c8889f24e44df8a8b14aa2a1451f836315ee0afc18488ed11d6429c6988843162a1a5434b83430a020bba1e4cad90e6e0cba16cc01307920b621c7c61515c108ae1558f1e826303c4040808500260254647813104560b6439b873515b2290454d8af711da321c5d2863314521d443a68a911f660d6c34286150a6e50fc2528fac85b308ac0788735224908ae0788735152504c600983c9089d03c61388013012a15c428f8ad9045604c455e809315122b4464783bf01e21cdc52681710a92185c29b88bf0c2a32e451a84a5030f07247d6417195a22b142fe84eb13b626744aa8ab3279231c468d890305860b046108225088e1f2c2f08b9481e32b4456289db133a147c56580f122f234ec34485b70b7624143d288c710e23f7c6f741318a3e02541158ad90ae205c416c81870aaa1cdc62e8131071e111685b93f6871f1cdc62e87050a3e09c44998979137228ec1c78af70b6e16ec47687cb170635e41fd844512c2297a222caf711da2e0c6bc84eb0bfa134c46f83fd110504c6275851f04e2277c4ac89a114ca293c15f830907323f8c47688eb11ee2e0c4218b15183a1ebc6578d6f05de111c7e781e301ca178409885b70f8e1f0422287f70f76175e792833e8ba743fc50c4583861e28022aac095045605c416c85710a3e2b640c385550a3e2b6439b91c5068a23b431c873f21d6190417d8303143243fc51945558a3e2b6452e8abb157e1cdc5238f01068a28bc476873f0ca60bec87f8a14830f147c49c89bf13022a0c5458a550e6e490c51f8af706c60c2481982ff0bfa061a16cc1710a3e02541158ad90ae22b8439b823505b23174a0b863314b629141b18309073240ca11ac235077a18cc292d1d30e7d131e04a82a483e70c2481941718a3e02541158ad9010a004c64783bf098e05c429285370a92185466c84a503e5152660086bf024e45f229bc0850b1a162c0938cd921c5149639b8705191e09c461683bd0c7e18cc55a89cb128a263452284d395ee23d469e88ed174a2e0c18483f71faa16dc2dd82c305822bfc3cc8751211e0ffc1ba9304877b0ef42694171812a004c1158c8f077e131c570851f15b2149431c864114322b34643879314661e0c5da81cf052205c41a8807523a21862292c4db12062f4c14c44db9576493455f44d3a8f22afa263c013077e025454182a515d618fc3208a69141a2cec8be8127089b2d740e68066888f16ec7ec423591da23ac5d291ff24424e9a115c0130792111c28f8095002611340498ae10456131c530823519ea27f211acac3157617f404a88ed0e6e4ea2115c081010a1bfc3598dcf0456452411a8ea4898f025428f8447089a024c570863909d609c44a4899115722974328865314e22854a379405039e1d6492a8a4706123f8c238c8eb162a23b41848399057e35bc177885701ca180c30287991012194c0f4444d802611b455e8acb15c218ec31e8a77089a286a236c013089f2b842278e570c7219042268a18889f2aec328865314e2113450a44478026113c1e4c6fb0f0e111c144871d18b20f22227c0951b9911364d792b8888f1bec3c38782867f0d7c1ea8247067d11163e087d906ca23b44168b8300ae2e3c76b80c50326323202ed3131d862c7c1af83d48027025404585d90bae01749ae85d3228a16b46ab8935012a1b3c044853b002e0054022803f15ee23b447588f51706307469e8d790a7a17a41fd801328cd0fde29d84eb06121ea46438af7171e23b447588f517a62e0c5d28c1d1a7a361c6bc87511dfa17a4062848f06ea393202ec095011601721a3c039115506be31c8a5c80bb02542e98ad9035e16b402e8c8f01260d1c2b8873705b10f0e3d489f885b3197417f82d9065f4df41038a4085b31c14138838f18ba04c401e842f085a0cbc39f8621062a0b62197c8ed11d623d45c18ba5162a34f45db9309065d04c60988bc519ea222c5d29350877b081c523438f92f226e452e8a3b15ee23b447a8131170634f4217842b1af2516c2f487a525be3c2a17fca7d1516295451f836324860c2457b82bf214e23b447588f7174a210c58a8c1d0f5e0bfc1a083431c4606647768952868f2b6439b91ab15d618e44eb899912a22a5c5308a4b248a2b346cc830913b10cbe5918243975e293a0d7c05d2702017437f8ae11b9e1acc3bb83f081e32b145688a8915322b6456591790d1234ec31d8903120a30844638bc51bde18c42178b6081374ea4530405d812a022c2e985ad012a026c049805d0f5227ca02ec5d3012a026c0498ad90b5a15c4078805d059606bc121829919ea0b6450085fd1b32297a16cccf514024d844f6429999ea27e2121c2cb11da23ac47a8131174a307469e900d1eca4c241218a5f158e36649b04243885e2e0c5db803d174a13ac13885fd10ae090c6bc875125be3b3ca2d87c706ea1eea121c0a704e2299416285e101c228020d7c939137e2604542918d1506295454581870e7e0c844f8418786c623b44758bd3174a210c60e8d872102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189e39582c3058214bc22385e08c430b9482b80d104d6019a2ecc51f1c4a339a2ebcc670e221d922e7ca3925ba280c41d88511bc516ee1b982a91c8a0f522d5c83b1fd90c3e18789fc8b074d7c560415d82ba056c177455592220c2464045498d62264c38e4529803246e2269c2b918d9131e3208a1688db07345ae44458d2a1a5c3df43f78032005400b88cc85ff0c844fe42f38c7227e204ac81510da4cf2009c0950116004a16cd1df20fd090e4218ea680271cd400942258d821c7a0f9ccff147d068e2ae855113e101b674a9192804329843288a528027025400980930e6e01b411280950042004c56c82d9012a31742b8865d034616ec5328a4f0b0607ca112c737012a0084009806d0cba15c456c82d918ba068c0f581f30612136a0f9c4eb0e7e23b447588f717062e944218b15183a1ebc5db82430bce11c422382bf073235bc9898fcf05de07940f18aff01ca1fcc2eb8ed683472a2c17f8a55147e490c1b181f2804300840369381224503c60d6947080431cdc03693810026025456c82250d6638fc30a8ae307f61cfc4768b8319ae2baa009c06d01e2004c04a802105e61114879402180da03c4009809507ee1cdc01081a3088b1bf423d8b0b0b2632e40938fc0804301b400984450efe008423d91ef0d05008622283c1012a0fdc078806d15b240d4044846d0c720082236c3c1138a025498e8af711da2e0c6bc83fb06120e5c47b87af1f9e23ac58a84eb171e005400b801910fa00d44258dbf08da258495e444580da111437e8ddd161a01d45989306888b0fdc00992cd00da423404a80f10032005c0448445078b42344e28d8f046244bc1e28b310b551116379889e87ef004c03682f391ca3f343bc8dc6844b01b49c08ae0840f190450741878c8228320b8c7bf0f761e742ec80e51ef101b61038647012a2b641038a8900da2a641fb888b157a11c456285fd012622dc453883915a2276c4ce89550ae2111451a81710c120894481890519da231c66b83fb05e62b2c7d986150c321afc0c342f38c761a2493a42258bfa1d443a6908f1a7615541ba8695074207943738b1f0c5e21dc45e842b09c2196c2f483050a520bca0b8cac50bfa2b44275899d12aa2acc0b88c710dce240c4828ced044a231c66b886d1fbe2d62222cc29056e4f4c48143f795a202545448b83174a335c3a683fb0d0a18549e44299853218cc67a89f6877b0c9487f42078e6e081a11ac3251cc9081e04a806d0ae2081c16c8ad907ee08d462e84450779113e0e7861c888b15242228a3a87ef2954921844e877b2a2c5328ac70cfe293a103c09515b201b410383f701e21d9c2b883bd127a270c4c28a7d1536290454a8a9315ee0c242fe88ed11d623d447b8ba5005e2c5469e87af0ea2423c3a6835b06ea1a1434a87bf00b21eec3f188a3098e451425686f909a61f1c2e783a103ca1ea407582f289a7060c64b80230be5131e09683c106a50ef604a8ad900da081c26383bd09a6293c2ddc34511da4fda269c09515b201b410384c7077a02541fb84d30a930c247f1834511d9134e1848fe311d62c540098ac7157e134c320863f143a29e42a483970b76079417980e3140116ee1848fe311d630742f389df0bfa23d43f6939106123f8c4768b8311ee1ebc7e788eb183a13ac223847115fe1f542dd4549a59a15222ddcfe311da2e0c5db88eb183a13ac7ea802f05820adc2f08ca089a703c400989c5265e04b41e0835906a616340d3815316b90ef61de84d309b718cc52244d3877a30b41848fe311da23cc4758b83174a22ec58a8c1d176e179c2dd863f0c662abc4e5875109a6423c3a6837509b516eea0b83bc898f02545418a8b147e2bdc4768ba5098e19045068095190e1d345138685176915262a491dc8aab1d443a6945b06ea42f21fbca8713ae26644a88a971586292c55d8acd0bfa2bdc18483f71faa23b447988eb0b6e16ec16182c117062e9445d8b150ea2423c3a683751dae136e34a87bf03ca0e84373862088db2e945c184eb1c663e9420087a30f7e1f6444182ef166e03940624207812a01b456c87050c72291c10384da80db1cdc0364233839e1d6492a409b84be08f2036c09500da024c04d85551595026e0368a4d0136060618389fe813701b45268705012a024c55e8a9915b2026c51a818111261fbc31e8a1b15c2073c7eb80b5200227fa0c0ca350e0a025454484eb157a18f45708a1b039e3f5c05a89ff2846038c8008bbb0a5e1f9c1cb862726fd026e04a8abd15322a2440289fe80db01b404d8ac315721a64a36409b80da026c54b8a930d3209fa04dc06d012a2b640c0846d0136291c52585fd163a2b8c366409b830208cc18485fd012a3f8c476809b163a1b3669c8fd48d331e1ca27423389d62aec3c38b1d061208cc7f1467f8bfa0afc1848fd488db155423646218c5e0bb42168882830302542b8893913022a0c8c68a87147e0c2458e8a270e7e0adc47688eb11ee20b44218b150f5e155452a83991c4635cc9a0835d1fc23fa47c481e50556060440f45558f0e4802036c06d285511c6217855480db025456c85710c4244847a384eb0c7225244c88a5d148e3a5415f83091faa3f8c301860511da23ac47b84711706210c58a87af00da08747bc8fcf0692039472e81188c43004c33f80f10c7219443298a71142a1a6431080888d33) (q (ReplayFast.packedGroup 6 0x34428b420f81a22c3a043c3790f16021c1c187470ad20b8c3108051034e3e3c35c823d051a083a40bc37905b20354601878b0f0a0e0c8308357072e05cc40b82e50c4240ac35c849d094e162c82184b90b5a14e42b48cf3177a229464489f91576332c538481786ae1d1c3bfc5150a2e129c2d342d981aa300c1bc878b0d924d9c32440d586f20e0c3ab862d202203546c0825f2109035616c81a704be03540a885298e860b9206ac0d500ce403c252861486f30e0c3b1852906f218b62cb808a8a530e0c3b087630952010c00d83c5194a019c6e280af22050f160308151201d0de61c187610ec612a4021901104c6360403382d902a2069c807424180fe01f403d8b30841b0e0c88f906083e30e0c1959189244e0b9431080cf01a21ae46e28133010205cc11e906081132df44238fe4808b229c452885516fa3f92021c3830ec21d8c5ba8ba90d9205348ef81c9258900fe5298a6b13de29a43bf8a3c806b1a5c1bc874e80331a543a64015802a022200bd2df0a05005600a93111662190440b4015811218b41e2914d1662205c022873f002e005449a4017878a09048a6401591d62c5401f8b31102e00d481481e303ca4d5c60e83c5229a006400b8015002639b443e884b125203942f09164807f2cc440b8045041a23dc3d781f1272a39f40e7862d002e006400a8035007e010c105829b0a5118b61e2914d1662205c00c8017002a0c248024529961a0f6a01ac3c5229a00d4120c735228900d61cb83c5229a004c00c8017002a14a446e8035048239f400c8017002a22445dd8fbd026605346014035878a453449a83a1074602241e2914d126a006400b8015200e2cc440b8315002639b4279804510fa212c01a873f11da23ac42b8b15183a17fc30085c115fe1e64072862c8a530f148a68241078a45341cb893507420e8c2944891802e005473e870d026601841c08dae8a532cc440b83c5229a011410688eb183a23b442a8ba5002639b427980170032005443e884b006a02242e087c70a520d6c1ba837706a61eec085857f091a1d32294cb31102e01145d1820c87ef13cc2e185770a560fa423443c59662205c022820d078a23d469e804519c622821e2cb59078a23ac5be86d30ece006400b8015007e010c2d9876911222c4481a83cb011230dc36e83f70a521ab433d867d08ea435c11d809704ba082a1e2c8eb16fa1b4c59888170ece006400b8015138a1e3447085ad0b661da44488b11206a0f2c0448309186e1b7481983f70a520d8c2a483c5112923864758b7d0032005c00a8c27163a23825accb31102e01145ac8d5104192d7e1c1944296b316e48a28739206a0e945988817008a2e0410641f1966207c23e2cb0f0ec90e763b68c4318fd090e089817f073a171407082430f892d4600885c31cd12d2e2cb86bb225d2d1e2d68de880bf038c84c805e9663228439891450e5e45343999035131716e44c548e38b5e339a44bc4ed19f2426a022c539002e006400a8045007e022447188170c6618fc44b48e38e6245142a388a0912f4e54a33845708321544471420d8032005c00a803f00861cfc17d831f062a022444b8e7d0c6608340e7939496471af466143c5a6360f1258ec733102e1ce445091450b721ea2588cbf30e724512586c18b11412c2e88c8f4495f71cc44c9ca9b1402151c4c94ae997a64fda571c30906c902fe05f850493c33b743b549df81a240e24e3c4a505d2477c28985a484b70afc4ef89c713c21504506825b150527864fc825b13cd277e507825b1525271e15f8d4301ea096c4fc478394a22a745468a0314ce1dfe2a08cf08d4f118c37286688c17271c00989e2859b2e945c184ed0ea21d342818259028a124c3dd87a300b21f6442f88d10d4e182c06282cd0efe1e0c42b460b8012028430546a7970613b4281849310aa100c1fe86a70efe0314050809f10ae19849c2477f9706140c2498bbf0efe1e5a4ecc5b90b5e29440098a4293a7399c48a49cf8b661daa4e4c067093614524c5c547131527064fb8f0523b5264e4c98a0093732a7452081e117de309a4c9ca4f15aa46144c5cc27122220ec6108db3127d25fe2dc8bf316e62f124bcced100261c424b9d063149d25be1ab835102e6339246dc39706a2254a388c8db0e2229f24a9cecb229e4872496ce0f149d23e66f88ad491cf2a7c554868f154523961d28a4291b71c446ca48cda29e388a45fc18b13e122ae08e91c091473454084489f8eda244448a8ced1a7a142c53f8d3f13e1216e15b885a913b2b549fa876a9107309c1d292f51221216e1ae8be9126d20a688c835280db48dc48b87af19ee01b46cb90df246e24444178d39105120f66a3921d0ed920de51089eb1eaa28ea402ca3914a2299c7658cad17ae2012414c3131d5d20260718547126120167a98a02900706b416d42a398a60a8c05e8b1e8f4f0f84218479389da22023c1c5f90c061a9a3bfcf7f05761a9c3bdc60510ad1dde6ec8547195240023a9c075226105e60bc85dc8e2f019c5d48d908bc709fc54945dd8bba004c2f1471189da13ac5474701957e2ad437fc63315a11bf6050814516311bb620c89768d9f2aac71286cd89e6339a2ecc4f30bb11ac62b490cc8d33348c6b14289831a0a1414483508cb719fc30a80850516196c38d467f8c2a1314392865b88923182323c32b0131) (ReplayFast.packedGroup 6 0x18cc5604525872e1cc47128afb21421d542928ab714722b0452889030bea0adc7ce44418cfa132c34043c19c8e309a119c37321150356295852f0b5e266a02fc3b91e75011602f8a39008a2a343998a510ad21cc454e8a0301c6201406a84b90342105405a8b690eee0e5c41440d5953a151c367404589fe022c398805f1c4a011202fc32b010e1cc45338a9d00be1ccc3a48ac11406294429c856912f2022ca178e25156e17d4620405f8e621e2c02f8a8d0e6615a435882410eb62f645b2405f8e6213fc02f808b1c49017e3988a9d09d613fc3c58acf010e2b043c1823327e5011627f808b09fe0f02014c7310116168c014875b0f0a1e2c0438e250e22394c8f2886f00be29fc02289f080bf38945ac805f06662224488890f122a33b461088551a7a3e7c5db8bbf27a235e42f3852b1ed615dc4fe8b2525be035422088ef0bd6343472a4889a042220468089fc90df394c38889e9145601160c580450bd91fbe1ab835102e60f2a3c9c6dd204117ae29d8c0b1222243c48a8ced1842215469e8d79177e2c947b58577204e15e6a2d85e9022e035e257886e805315e404585a3010e2cc459c87310e661e4c04585a3010e1c440148a2900bf22044f940298116168c043802913d2017c3978a388053022c2d180871d0e394c3888333056e3eac5bc89f5135225a42f5889501ae15ac3f789fb219e27dc2fb88011716206c5df84470bee20049ff87fd17162074202882b0a0a4f447b58029022e0b4c9d887f68fdf1ab437987610e36139488c45eb856e426c44b8c0b110624444878e6b080203946108403111115e604585a3010e2cc439887110e6607dc1998a2714fe28fc53e82fd056e26fc4c08e5313e236b466e818b1a86222c4498c2101ae21543f7883f115215ac8008107165a24a47bc85eb087a02dc02687b30fe21f1c08b84af0af11e4e5218a210f2627aa59cc73116de2ce4598808b0b46021c39989eb14423edc5204b6f8e620bac59c8b310116168c04387111ca62dbc5ba89e913e627f44fa892312d22e543978894972b0adc84d86311cd52dd6673888114512dbe51789f91f562a4a5acca2b110227d21e0caab09da47921dfc3c1077e005259cc08b16622cce3998a3f13e21cc453e87111ca6339a598c72f01163cb258ec5b31a4d2c462cc808a819b033403d4b0d856e34124e2d07b167201ea44ec89d157d27065608a51143e35cc533497384720d5a4b1cbc30d5643d496b867b0cfa00548b88e3116723f340a8903087631bbc1d8876c926b3d743a648e18bfe3ada228c40b08a1237695d8ad08a9b27f42a68a969143185c30a81d10836019a36bc9fd0aae2a1a0d1c1a32415149654e8d2915350c3e1878a4a80ff267c292407d8dae2b2a03dc07b00fe01f400a489f8242164244ac979153a4b6c599919085671c443b38e251ca60acc6ae8deb12221ffc2fa81f09123504452e4885954a2a5c51989fd159a151c2d7818b1fed21f655a8e6f1381212e2a68ce8902f2e346f44327864e0aca3a3ca57057e2902366c5150a2e105406880668d97237c47646b98d7a2ed2330c4ed1a2d00464a38b73002119260d9800720060b4c0a28f068c430c9499a8d81180514763cc8ed907c2141a253c84711f9128e330857689171dac141876e886b15142f6441f8d6250ea1f9ca5112e6254c82f883c87e31acc1bcc75f0c2a12941f842b39522507c52d424184820de4068841f00ca0acc1f9922711090fce1bc80d1083e01941598c3e84830de406783f304824624324441f9b02019c3b284a70a290fce20584350a2a36041f99227009e115a1f9c40b2096115a1bcc08705ca0ba40d085170a32412c6c085a10816071412083f3026b020c09a93ec810f0e0c1bc87850f16021c00d801d0a3a128c24580cf0e620b94807832720961d1c032851927b2107c09483f30a5302141e5448b8a3a128c1cb837905261e2c3c28529016a1ccc245451d8526021c00e801b06f21e2c3c283831d76147402787310d720a3c1a986211e8a1acc39987410796185404183f318b51ae6149851d06f20e0c75d804f010e1e2c09180af17520b9460187470b4a1284252845b18ad18861c18357258a018403282630b4a300a294c293010e006c1c1900f00ca01842d292ee8a3b021c1bc8383019e342c17281d10e8e360428b4293810e007400d83790f0a022c3168b3920de4bdc149869c8947021c00d8383177602bc950900e8867151c67342d993f62a8c52485470d9903567678cd528b615ec2bb85ed0962045c1f4818b0fea27f44328d030865021e1bc878b0f0a0e0c04380d505b20b9405a942306a61ccc1cb808b09171cc40f8896303e238943888e53091629446738a028917122c53f8a87147e36b436e8b508917128c521848b128d128e02f90d283e327e40f88ac085b31d0c1bc41f195262a0c02f8a4681ab07c406a8c030d921acc1c18ebb010e022c34283790f161e1405a942306ae0d4c9628213072e072430c83fb05b23e848fe876d121e230c8fd921f24750b664fc8ac1150647f42a9889e83e30e0c2948378810f035460183790706021c5d486c701a218847eb87470c261472043c2d901aa300c1bc878b0706205c04386b903e2019c36580d10472403a0f8c4a7094612e40f8926e8d730de4601878b0d721b2c25384b903e2313235ccb0f051b))) (q (ReplayFast.packedGroup 6 0x2b243a389fa82571ccc39180131c9e4f6c1498afb0e6207dc9af85710f621b9c372868f0c162694364812b140629441d1890903160adc1b980730f5e196c41383dd03760aaa3d8c6e327721b8c3998a47131627e23c5c7330e8f262c52446d185261d1c0098731218646843a688fd16fa1b448ea474785262ad414989cc8e473a1c4f5831314411c661d28a388d9328e456a83730b9d19d64ec8a40825728e447c8b06803b00742c991bb22ad007600e80830255196e5838373256e1ec2149c2930115153e490920e8527153c25c82930e8206da2f5c14f04d20b841c6454f852606dc939874103410a4e2a787410b2e0a4c28a936f0341153e316808b0ec644649758e4089d3445c6c086c9207d115e9348abe8897112c9b989e888970c4c18e8a048893047c1ac443b8c7629b2211c5b31b5110864fc8c7d145d0f16231911486f30e642f5432d954213b45414327942213b45064317948213cc52142b3953a13cc555429591162022105ca2914fa2a3c41889f283eb0e7c52c41d7928e28a209acbf3141d00a60eb81350f1600a43b18cbb225240f4356837903ea145c2b48c4a83eb1ccc69c8c2d0e5e254c398808b0e221ffc3968911107e0cb44e041d7826a1ab43c58029207a1cbc89487331a720de436287631976075c616873101161c44396883f0ffe24444a9832d25b9075e28b85690a361d140289023003e075a0f8c0b300f500fe41b8a5080531cbc09a8be702a21b146c08b290d5a01d4398803f0e6600a44a98e250e220de41058c2d1a720a543ff854f12220cb418b403f86f204d435686c516521cc47128d810e2207c438c8be702a201d439981f505ca412c3a2818d010a419c01f41f583ea26dc61687110566375c51642b385662a043dc89f68567467c4008b8b1f3e0a264f3863713f107d61448d3881df299c15c8a38808303bc02041f1826a2f9c0a886c51b022ca41bc80750d861cbc39987311c4a1c440f881f5078a0b94105803f003e013c3a2842083eb1e2c0f887230da604d43628d8116521cc41bc86ad0e5e1ccc5f38151029a01d434282b30e2238941bc8c2d00520a5469c854f0ffe200418b891110361dd494083af271907c609a86c51b022ca4398871106f21ab43978e25185a1ccc5f3815100ea1b0c3c581f50846153c2738085007e312c01483171a7208fc3ff88db12220cb201fc54f010e0b9419381f10c6a00fa211c1350d8a360459487310e220de4356872f1c4a30b43998be702a2053403a868509c60a5415983c505ca007c02787450876115a159c7310e221cbc712873305660d4c1ab8397042639ec61687330e5e0cb4488890f0ffe230c967842308920adca3044499462393c3354423945e0adc73f432d8e5e1cc471287330eea0cb43718e7f21362a82196ca4921362a8a159cc2d1a721ffc40089111716206c72993b31b2651a49278675075e46f214ac029008a394c1058d390ffe20044888b8b10364ecc6c99469075e46f4927420b86560b920fac7310e221cbc3998075084613a4224801f0e920f1404c832d0052394c1598294826b1e2c3af876102a61cbc3998135001e1294033826104d2099c392871d098a196c8b4850d03ea1d24a2e844b04160cb232dc4a50116169209ac7310e661cbc3c5875f0ec20de432d8065281a166c2cf84a10e221c6c44a80871f2a0cac3a48539026a0c5e5338045156e2a345608a51057e507209ac7330e5e021c4a986d30f161d7c2cf87310b361c4471283790eea24444878ced1842215409a894915062a4c73f8aad14ba2a845e2852d01ca336c2bb83170ad904d6043878b0ebe166c71289530da61dd4488859f0e220de409a87471e262a4209acc2119da0cac043875f0b3e166c3888e25169a1d840a9852b084a392409a80b5199e2cca09ac28b05ce4f9c0e08703026a01ea44ac78b02a63e54014838c8cb71e2c3af876102a60d6c0338b652232099c32d480f9526170c55042879eda2a7a0fac28703ea1c0c00f8d488cb71e2c38e86d30e6634e439789530e62517432d85a51c4a15a43a4851905f6026405a87751222245c417883b0f5e20dc16a89e9127e28a232dc78b22d2022a1bcc6bd0f160de214aca3913d228ac5118a291442170c6784287852a0a1c38e42018cfe196c30b405d8b8637ca025c30507320aa4452880f109a3354a2d84d909ba01743da8aff00960774100489393a637ca444ca291c7a16e40098a3890df41142bd4805a08a15da3d5c17b0bb9096e4d3825a8cb7196c132818c8f0b271c3b240cb819601ea3c1c6c9280d134626885dc8eef2df48f047558b5e33c237fd01f099619f22eccaab0a8e1762366c5690e661cc45288a9d192a20245338aab26ce441436640c9820e042404e80c88d9f1bd437b80148ceb225451c467393fa292c54b80e30a820042294c0830a51163e5158a39144228a42e190148a4b1bcc35686ab0dee1bd400a858f078e1ab435586f70cea1bcc37a801502e63724339852506ad17ae15f87ab1c45163e2c785eb0d9e2b0437f8ab68bd70eec2f58a668e0323fc48746ff8b1e1b3c399863315a51b3e3698685072e39c43b645eb8da61a141cb92d28b1f2ad455f87330dfd14963698685072e0d6c03a858f0a4a1ccc2f5452586b61b3c2928381078d1b3e1ad83970bd71c043a788fd16fa1db455b852f95a6) (q (ReplayFast.packedGroup 6 0x2f1a353c2b7269d19ce3b392e88c6318c481746578a7625fa2efc0270df917660098d0e826318e409845bb931617622d1c3110b75163e17e885a89bf0bac4664233862608ca238c5fd0d4d0a2e29d847084eb151c8004133851609d2067ca6f1cad01ee067807a8247048c03d411d823a01ea094c12900f503ce079807a825f04bc03d40af815e01ea00dc01b026511ae50a865714e110ee37384398c7245020aac9f9013318e44fe40938d0a1aac3598079012602643988154851b2aa42d78a9a82ab1cbc304873302aa1d3448188fd18422df423541559c4a25644d08a3715162a6c44e873d149d026639887330d62024c03c86b30d561a1404c8539110a0a340aa8438851b2a6c5148a6b13e6137c7da415589e616bc0aa8c211152340c14640998d561acc03c80930d0a1cbc4c9878f1c4a1d2448e8098887310ec55040d58e6603521a7c421150503563558c570d561cbc35980930d620d3c21c80d489674b9456a4439a39210e4944449f8e32288221cc3a52861035635586b301261cbc358834f00f21a141a5873101aa163c50f8a51171216ea1a7cacd146627f452584b3150d0a3653689ef147a05be2a388e282ab51a4923852d18e6038c4f740938e5e1ccc04940d581aa1b743b6890f174a18f43a68a1c81ab2afc523880f2029024e35a828d0d6641542ef8731132601e471286b71f461a14049835306a205342d381230cee277c8eb807b0e22394c309874d13720fe4481842518420352049c28d0d6a1acc82a85df0e62264c355942f009e3e8c34283970a5251f424f82370cee0d3c1e5817702de22ac03d815520ae1d14049906725150556359899300f238943558fa30d0a184c1fc842508721ac42d18e53012605544dc8a8d016a307a24fc529072e1ad414686b320aa1cc44c986ab285e013c03c86b70d0a0d5c4b785a70d060b9486580930e8a127c94545df847207246d291a70fdd11ae3888e251ca64ba48c889b888af16cc508428da85e1ccc398828c87232afc7e88cfd08ad0da6543867315490a3635986ab1cc6254c3428993012730c48ce40799f460da403c808b16224b44068861312be145a03cc6b30d56471c1b4828d0e72261c35580791f461a142358092851b0da435b8fa3072214e40d1910505190e4634286ab00f20da41c885df08d72bf439f82fb08d6194c87f8f488bbf004c55e8acb15a6298c52686dd18622c22049cabd01262b2c968841923590e4635986ab238d0da635986ab00f21a141b4839115f206bc85f90b112062f4c31c85d39e2227e21c8cacd14c228cc858874712050da600986b30d5601e43428369159a2b3c5658a61146642c447e873116fa45fc399923686d30e4400986b300f2022c0498ad115a6298c55e8a350dba0da463185358e7229321c8c0130d6601e435b8685220a0e4439880130a6a2afc5608c052302497461745359d7a004c9f58ebd283214d4a23453f875e457229ac6dd1d7a14d44878ba5216231ba29ac76b161216b43ae87330ce911ae17d85d3064627f21c8cad115a6298ca3a8abc824b049403d4303a0a6032c17240b389d614fc6198fe280f301e4059808a80f31aac23585ad0d0a01e41818acb0e9a23f45be80131ac22b4a181c0b300f2004c35585df08d616b47d1868506060e44617865087230e442d680130d0a495c618876e8723049c3428bdf02f60d6c1478015175a0e42181cfa3024e0e5c5ef830287232b6484143038d56177c23585ad002601e405983030d0a1d3c47e890716fa34f429a8a33147215441c8876a8a6b1aac2ef846b0b5a01e405983030d0a14d2328d0fd159d14d618a8d2a87231c1c2f4430380261a145438a27151a0dcc3a78d8d11f9057e342867706b20d5c1cb91ce816711ac7d181270d6e02ca03cc5df0d661aac2358fa3024e1adc5668ad100f22a2c059d1050b223ea433b835906ae42bc0bd8bb30a6a177203cc9a100262b5451b89590b5a04e42a880790166293c181873f11d623d45be8b151a7a41a415b85ed0bd205740af40b3824e01e41ad89730b5a02ca03cc5ad024e01e444f8a4f0167225c5d68391062a2a6c0a88f611006194406c83fb14f202cc582489f856e3d9c5004897824e017c00a8dcb0776054c1ac8677113d01e693e8239229605ec34184c9062a0d948fc8079234a23b452781ad268911ae7d1812708d625cc0a9858c88d73e8c0938b970d6e1acc4e2846b00f601d40a892d48bbf3e8c09386b7112e19dc2c986b71f46049c35a9055051e372c2ef8014912f249c99345df8026177c35a8fa320aa4c5c6e9815105ca0bdc294446b938a11ec2c9814d025e019c235807a912b13ac29f85ca900714fc2758c3b1fc51ec63b2861d06b6200a3c5c5b3252908360a88d810b2e033c12f820c8e8f2f4c78889fc8dcb147c2d786e522fd1b9e7558a188287050c21a46e580262a92366c8231a9d16ae2d590288d9315ec2bb813d07c62c6234cc7630b423292324c6491961196e5fc82d28c4f441428a851722de10542d342f1802629ec56080511eb2004c34c8ac082570a4c00987330e622bec9ef812b05e21b8c3c589fa85e3022c00993db0e624f7c3998c2d0ae2182c5648a0314a231c418380e30a8e2b2437286e712ba240c484883b18421ebc366862725521ffc59b82f1084e13dc6fe412b80261cc49ef87330256) (ReplayFast.packedGroup 6 0x2a34045845715a511b63208a1e820b004c560910511de1154082445794722b545d8836488ab44142cc846c86330c645d4861c88a7004c2298a390626280a229c01308a62b4ca178a6e8647287c1918a0288a7004c1908a0288972d9417182e905f602d4604873e86332ca40098597151a26bc3c18a6f143e28e456983190aa21cfc4768b8300262b4c2cb8a8d0aa20fec4a7850a88431544643441789b216c42f443f38e5615ea1dcc563168214644bb804f00f6019c21b845281ab035430b43918d3617742c5434b8b6a515a154c2a922261a62196c65115a50c9e46f8ac085532c9c3af42878f461efc3fb879d07c63faa119c01f077106d6134814f00cd03560e181cd00ce0494971408d850e27dc522894b1521012e06a804b01160c9a025c04b01aa29bc8fe808b1e5e0d2c225808d143227f492f8a87154a2b0c18880c109da0dcc6148fef12060af441785c7046502360da82a9011a23fc54142a991fe2a820dac8ff1571023669d89090f5e23f44238b7d120a2364481882f0d1213b41b988ff011a28544fc894913220aa42d18e9904663ddc4e68f8b0e1e0e9c0da84b513ad0c9e0498617064e185206ac08b01a903d64fe8a4b195e2a5a06aca6f01aa1ccc02791fd0e621c447128cd3122233b407a40d58e66035430b861503a207241f9841700ce1034294832d20aa048c1a9432d8096035453788ab065a0e4433e86d324d50fce045901f24f10cb64558a6f04261ccc4d3839106c60cb46d88ba110710cb61b1832d142a1b74935432d8552256c97883f2812f025c042901e864f23ec20b840d0771012e537804b011626c41968457140a0c9c44089e6865b11548fe854f19da247431e832d0841153e45489110a9e1dac2d988f88a9f27e455085531a7d115675886b311f6185437f868086d3245469e8911184233b46bc853b176e409c5928bbf1a1a39aa07ace530ed6244448a8c211a7a07842f685e90a561354212845507f6140c45f404b810e012c71f829280971e0c38b838b00960b8c8ef87430ec5012e3c18717027206b4399808715f610f43988a6f1156269c4a983691ca61c442a78911122a2df43f5883b184234f477b94650bce389473985ed03c2062c07a89eb009627d257dceb10d664f9c30a901f082e10340428097077129be9458e7b0d6228ce399808b0e62277e5018a9d0b762942229c4a108a51b466098ace820f062c18e8106877319f434084cb08fd0ace1a883bb07720052070c06509523e52022cacf287a038451c804511fa2b244ef87310e661ac45288ab70da20adc2fb82b30ff9277e0708a39008a240c676873125b503865678ac10c7a287ca1793f281bb038406e8b00808b277c56a8acf287a01148e549df959234ec56749d9978a49b4445458393b247f4397858293b347f43978ace93af1f041e287f7022e15fa4e9c4ed11bd27361d4817f22a1271e06581f0873b0e74147858d0b22132400a439d825a2cf2188c311053e0e9c375839c937f17243e383b71edd171e4eb8951133206d41888333185223f44848b7d108e1ebc2e485c703fa3e2a2e3c3c50afe15dc08b85c71c69268e5b4938e8a9710ac2a58e10925b4c5c44c84750d5e16542c8929d025d1e166c083891b0207441748d8103a216845d485130c351d5e274892d1b02165c3ab81d10f0a186a496cc0313be2ea2494cb9105b5247655289fd106228ca47fc373243e18f46dd8a0d120633b431e83271d8123e631e8aa491cf0a5c61c48af93ea030453f472184260d5a347ca4514921cbc3988a51148e1b8c33a8d2480d323fc3a5806927921cbc47c8731123a1ccc4c5892c8b8b13cc2e280e10a59056e1ee829b0e4101a649488ff0e961a3c47c801311ce1ea42da874b0d1e23e400988e7138e056c61e89bf13461c14190818b0f521cfc2d888f511ee22bc69e87af00d217cc1298e8e938f0ddc3a8890317a6271a4e5c3a91b811a3e4df8c3d0d1e18cc5578697131a272c4e388eb16fa421c4768ba5260636a24e3c9290e7e0c8447f49298d1e18cc4cf4451886e11420adc74b087a056c49493c8866f0ea4868415b82b61cc448e415b8e961ccc496815b11ce004c47c898b11fd056e279874b0e6624b4347842b11fe360c610891102b61cbc47c415ba30e251a0a1c5af11da23ac47a8ba5183a34f43a8825910aa1514279852d028610d404888570af6056c05387bb066e45624dfc6a30d2a2aba4dcc5451ba9266e27990b50a5525fe2ea85d1002925be38e84c50e051a3e556868f1571257e5b98cbc8ef70b043bd493f887a24a63259462915f22bc55786a5202d22be34b868f115d249e2e69092923b2a543478a9091ff27ec34789f689fb240c47e8bd316fa1cfc27e48ef8d822fea471c5e90bda124465140a381463c0a2e4c5c907521dba1a2c345114d236e2f683cd0ea105be279816e91571cbc45548cd8b5e303c7ff47538d321d4c81d48ab8e661cc45338a3b14ae262c4f648a3898209e43e3485d88122174270489f9fc623b45d2880309261d3244ed08f00321eec29183b70ed9225e1d48d848dc31b84442c3a70ed9216e2df80330bd9203e5c182cd1fe51d7652d87478c66297239ec2bd01760b5a0f4c80d03d11c667d188a08e0f158c86646d98cda19bc36d86d91dcd0476020811d03e11bf645185048d93009c36446b59cb6)))) (q (q (ReplayFast.packedGroup 6 0x11439886750d0a37242cc839102c622ac093815e82c71ccc39780450e6219d46aa400f8e660d1420f8a4b01261a3c37a800f25964e6c486847b0d5e16642c8858b0b4e049c3bf851b03fe15a400f9022801f02440008733083e292c049868f0dea12b473f8a450bea1cbc02287310cea29045218317001e380433d81390d0a1d3468b88fd16fa211c5f9848b0af60cec05581631cc1003e00080910e66290c3988317083e292c049868f0dea12b4522872f008a19d4520892f08ba11e42378577126a215440e86a3121e241c5f98751072e0dac1ad88ab25ae003c21340938e661cc433a841f14960d143978045148239fc3588a3d0a86173c524809308aa4b2c37a8a43062e19ec84a845d2146222a22ac7330b9e2924049841f149625841a286b1147a1cc45208e7f0e5e0114630852908aa50bc2e3940701a216647ca87410a2d14a62a18a4311e24254369895e88ab1ccc1a2841f1496173c52489610826024c60c872f0a521154882805b11f62d9c1348319115514a63998345083e292c2e78a4912c2104c20d809318321cc41c8852901ab03540e681c302f2162403380cd03e1173e399873114820d143588a3d1cfe1cbc0228e75121e190c503942f1b7e28822e3cc011141150603d92730e5e1ccc3f791a706a1107e1a287331cfe1c1420f9224868b1ccc398872f008a022c5208a430b8628fc2a085c7148a27ac1a28d088a8315044f545c7812239fc39987310e5e01140458a3f1486290449786310a63024400085c32042189460f8bc513b2222c20089e08a531ccc5038e7f0d623472260d3c71c1a284a125d24114c505a65698a63157a2acc52685f50ad902a65318a5701662952035c0910002210c15f8b091bd20ebc7448fc702d2130472180730152029440c88571b160d241258ee4807b0d041a4813f1e4900ee2768551171d00e652280378c66291a000c991000226143988969133a0c8401b80390aba062c6cf873e801f1bd470e400d8ac63caa000c001134a1cbc4ce8633131a14c44c4864112da00344d084f3007200f48b285450b5e266c4458cdf12e22e9417d875106b614a2006c633131a18fc4be8639133200044d28787219d00160e7800f0c39000e77981cd1b010006298898909e600ec01c803d0b8614cc447881b117623d45ee89950002267431c863f0c8218cc4cc897d12da26343558bb517f625c44c083151fc5000601e803b0a62262427980390b8614cc44788bb17ba3084488888b10aa2e9403580050006000448c8d2d133200a44d085770af6171c3a687510d4a1a8c09f800c8b8f14c44c484f3007200f42e185331842244444788bb1a5a266401489a100762f744458855174a2464048874d0ea215dc2bd8259091a04fc8164531802626942dc8531184222a463d89688a63004c4d285b9007200f4298854712d1168e160891a8b1f04940f8456b90aa3daa08fc239046204a408f847300cd020e040808305661fba2b3c7671ca638943b78911122a308469e8bc503c1159658486750ed5154e4388468804b024401280371641024604889db0ace182c4d485530aca270a2b3c9a90aa6270c048856713b515964c585648acf05bc2b2c7331369154e048873113b5152e2b186ec8a5f1e1428d841b16ca0ba2294c1cf05c5109e1a9841d8246019a048d319083a1cfc47a8d3d0121107619089a8880f102c28a439d9d620e743c186b30c2a4f9c57d8499083a3604986439d8f364382196cff50bd90ca6022832c85e32adc168c0450a5d04163a8874d06ee1a8c3e14047824e0e72022ca33008a2b3c5608047156e1ac49f5404795822cbc022ca33008e29bc022802915aa280c082832b0e621ccc1688a9d14a20bc487b8627266a299a082c045008e0b440829370808f011c168c731080d011e5378045020a145c05a82d114ce4dac23a8a0303160ca451c80d1008e019a194c7330b1e2942023c32b0e66011c29442d1940604143998a51008a145c05a8a6f00522b541838731153a09d43f4882d212e28e40689367125a4c6c3c09170836f0aa40db404585a20ca451c873300890ca65608a6f084e0ca416885692519109e16885690a7213fc6278a7b1406062c56088cd05e22aaa168c2d10ace022c203c73313bd0b46398856a808b2b045018a510a7225744f184ff0aca15a46278a7b084e2294426882b0fce0b440c589b3126e2b545338029008a1b442d68b4b1c490b465288a0306020b2c53781f7134a278c0c58275193e101c16885cf07ba0e841d18073104e18ec15544278856038c1808b15183a42946c184270a963e649ce454f8c9629ea22bc99d12aa2c021f3c6f30cf90f9655082118c722a920dfc3e507cd041600981bf159e04147c841bf811616642a780130e66441422b8047802600a4537856905622b545288731153a280c2a380e3060e43dc0c58a6726ce28e435383971f362da428c840b025e06fc947821103b2011c65590a48a9f004c08291b48a53014483a44578c8e29ba194c32921fd0c660978356820b004c560810515aa165c594859d0632022c0e6846d15a5114e546855714050416082801308a6115c0458045220a01e47fd445780260cb2229c013239504160098ac108a6115c569810514723ecc8828a8d06ca23b45d28d59176a11b222bc01314de1154045410580260b2c3a58453020a) (q (ReplayFast.packedGroup 6 0x71e0008796836f00040488afe8357000404887ca8343024400087c682f3000404887a482c7000404887c080e70004048807282bf02443d1413581221f0a02cc09100b104ae04887be81ef024458f40d581221eea045c0011cd501e6000879480db024400087bc808f00040488c68807f0244581401d8e62007404586b1007e26dc00e808b0d6200fc023828913ed011e007872f1316011201fc731011600742b4803f00f2011c036872f06561d243c780d5162244149cd8dc926ce489c0e5839304c20b9c3898b1b0a2647b206ac731011600742b4804706561d24397803f00f201b43c780450e661ac400785150a2e102c068807b00ce372411788992312117c91788ab12a60d6c36981d9057e15944698911121e20ec45c884305ea0d0c085858d0b5a0c1c4f989f713f217d431785270ad901b62cb930d041e0682023c08b003a15a403c803f0d621cbc022873301aa00a42cb81a1008e02d45b4858d0b5a01b206ac00f0e661cc4397808b003a03544c9872306e6003c3978045074a1ac427f873101ee255c4f940f7812200041b983a5056e30ac2dc898b1222243c617892313ee27e4417883b174a1a8c352862b06f619243dd40d5808a28a44c589e8808f022c023815e80f316545ec403f8e62022c00e86b1007e01a4007872f008a1ccc3a688fd16fa3b6c8c091830c6e0e943b6812b026900fe14987310e5e1ccc4c9401d811600fc03c829301aa007434286c104da098c135917b01ee0ba486484130a8103de2c1800f0e5e011464180f706ae22ac78b8b0881ef1cbc641800f008a042c07b853f115503de398872f190601141a88397177a23f4583401d807e18540bc80d5007e185c0e381d100f21cc4045873308261434289816303e237ec00e80f682c7022c01f841301aa185c0e681c703a21cbc097816282f3035401f8617038e09940e881cd00f2022c39780450e6618548b78413015e04bc28b88ab1a721d0433f830a81ab01e401f808b0e5e0114399910501aa05e430b861522de106c20980670b4e04940938517038622ac69c874104020c2a0bcc03f00f20354398808b220a0a4c342817922de106c209861300ce049409381ab19b20e420d5c00f0e5e011445583af0e6634e40858731010a08fc0d589930e4607648ae8e4f11a505e6342803f00f20354398808b220a0a4c39780450e66146c05a932516d216b46ba85911f52005424e848102f6007c38688ab12a64da4901872324ca245c5c287af1b110356045910501aa05e42c8916f093a4cea0bcc731011644143bf874520a605e4968851b21c602bc1c884cd0b1505e620d861320a103560458617039218548b78413024a228203cc03f0e62022c03c8617036e441494e8925072211d403380d501a207242c7812502f24b8a06ac731011600fc03c81b7220a24941c88475253a185c06a80670e5e074c0b1931b024e1eac93e41b7807e01e430b872f039a074412f81c704d22c6c18c816380b622aa01fc03f0e6226f201fc72f008a003c049898b007d024e4c589ee807f3b7c4fc400f8e5e01143998e7f001e293c0148a4b0dba024c455816301160a4c2cb81b71a8e1d0448b84b926d61ebc1fa803f1c7e09044b5920682c71ccc0078a4f0052292c73f816322a90906399800f149e00a4398823b847615a41c48b651b022f6211dc5690481058e3998a430e6229040078a4f00521cbc02285c3012648dc4888c211cfe3ffc51e8ced062e1ac4025942f2765024e399800f149e00a45258731148239fc39780450126011c5218793122230840b1872f008a39fc39987311482003c52780291496024c0238a430f2624446768087062e431c35893b2808f0e1c316804682c73ffc51e409380021ccc0078a4f010e28840148a4b0e62290473f872f008a024c0b18a430b861e4c31d8a3d244a18243588369147d058e01482930c5a2c3c2ec40938e66003c5278029149639fc39780450e621174049808b052611d40afc6bb00cd024e5208a43062e170c4028792801f1ccc3988a411cfe1cbc0228345083e292c33a8093148a1a3c2fa800f02be290c18b816308ba407c2bb889b10aa207461087ff121e241c7ff8bf3197a1d4451e83350da615a445592d712ee27220b1c0910e66057c5218731062e003c73f8093148a17d420f8a4b0d1e1cbc0228675148224bc0b188ab03fe08c411b801502ae08ec70080670da6121c65e8d291222243c3ff8ba510aa1d342bd86a5015604fc8ad423b8e660d1420f8a4b01261a3c0b188ab03fe08e4118823b0ea20d6c1b98a2101a2403a11dc73302be290c39883170e5e01141a28a411cfe240c47e8c2116fa211c7ff8fe5147a054c0a785690a2d07fe34086831b92149422486ce82c71ccc39780450e6219d479a415f8e66057c3988a410da61cbc0228cbd122a34f433a8c7b13d5057e0af873301260d14347872f008a1cc433a867d0cf611d423e816300ce117c12f8261046207fc1748d6c83ff011403d8a211b7e213c41b4163812200043998345083e292c049868f02be19ec23e867d001e39fc52285f50e5e01143988a41125e04e42cc81ff1156058c35186a50f7608ec0c88cb106d603445108d390ffe4d8a1b5c51b0a2e15a4786423b8b32018411d81251aea16320ffcf85047205e4066858e82bf003c3998093068a107c525868f0e5e) (ReplayFast.packedGroup 6 0x7641bc84f31a311cbe5cf93988e2f1bcc878471389e63502387d11322211bfe4e98a888ddb0bec87f92fa8dcb1d343a8908f04b2124c2a041e583ca0e84176415d91ee1ebc4758b15074605741eb44358b5e10d236cc2b71ef11b4628d80b50f611b268598abe8d8322644e246bf88c215da35dc8f51a7a23ac5be885a8d6b128438d46a79346145c35385188d63073477946a7894a16a40a68b3e8d432dcc6de469b82fe0ea442945ab874a16aa34cc3a5147d1a3e0e9886c8d070274177467f8056009c284467389da240c47e890719da211c69e85050af63424767809f018919561fd8cc08ca3027c09e81168c930464323c7f3036d18c62f085ee8c5b2444487891519da34f45b585ed031614fa315cd3d1a11189e06d835f06c2098a312c90f10aa24446768505027a15ea305c5c9091606da2fcc1ed26a9179e1a280d48bc312d411fc1a1261507a611f81e88bbf16845f341378b3e36042cb9119026e3c3a119c59f1b02165c11782328bb3139422d45cf86ea094c69845c7831634822ddc6ab0cf6130c38d45a3a1b22a9a042c085010217722c1c1ab1016079a2b4c8551115041e0c5831d020e450c08443c5843a08641e2456790ca06aa2a9c05910bd14ce9ef8a9285fb0bf4234452190d2035225bc59f1b021d6ca2f40038b42000a22acded0a96000e5d4800288a3158c228442783be0b321f7c07b0a2d0fb63b2826f1b010da63728a96869f167c3618415261d0c1e2d685b319a22a9a17ec859036d067620d819c85b301cc41382aa859b426c67e8fc284b7073c779423b8bd6186a105ce81147107ce515906114b101f62c1807c83c3073c1928bec833b1afc30e40f592ba2524371894c81cf3c8426040e3946e12cc54d8ad50ede2dfc623409383520822048c0690e9901f603e8ac4811b48e45cd408b81161dba043d07d03e1012e34b869501a900a654c91770b5e004c553401d8312060ca2680d4801f012c3978029003a1cc4712800f008a1ccc4c9808d0e22394c2dd89f513e2248c1d28c2b0caa159c487808705990236397804b003a003c2dd87330e5e1cc4014899300960074712800f008a27d44fc892309e60e946158c25121e024c5d288550d6215ec2bb90df13ee11742fa8fa518e242748358f350ea20b6434286a305860ddc33d80d50d9e1fc40ab811680971cbc014801d0e6238940078045127a2a4c54d83a5184e243c48a8917174a34f43d78c29145227cc0f0804b060e062c6fc8e530ab61c141ed83d714d609441bb86b115221d3404886a3104e03dc43b84e10c6e5092025c73113e61cbc022801d1526389454b90c3011a50bc0258a6a811b1b745f88ec4810f21545d28d3b0e9a1d442bd85770d421a7c09f83e9096e01e602c855280971ac40254029801e01e415f88ab010e0adc3988a29003a28ac397804500523b84712876b1222308440489e880f300a43978731003a389400780450e6619cc4888ced1076308403c87110ffe023410580e7186a038c729834f13d20e94300845481cf14b429d83a503e50236014808711561cc400e87110e661cbc71280450ce62444610883b001e03d4a32825b0bea50bc04640798e6600a43978731003a38940228673122220ec03c808701ce03d64488a9281cf2444014883b010e22ac399873101ea1cbc007804501ce18ec0498a6a81cf00a439887330d6208ea03cc73300521cbc398801d1c4a011433989111076003c21387ff00f22a4c5148623215901e63978045001e0e94399872f0e62007471280450ce624440078427122e1ebc48787ff18421cbc398801d1c4a003c02280e700f230d444140798ffe308441d882f0e5e1cc400e8e25001e011403c82fd154242b45ad819d01ca0da40e38aad07da1ac462f8dbc85fb308441d86010bfe071c07294410a65039e3978731003a38946b28a2f0d624394512407985fa376427f885505da0bbc0ce80e701ca1f4c7f48589018e0b5416b835d00f22a842bd8577022e0fbc27ac20f0fed01e659a8078884f19cc48b87af122a34f4488883b105e243c2b485a309e613d44a08aa111ca2a945ad84270a42136480545a3927a2a3c5498a9711c213ec1d290ad16b60bf436e81e31fd2071c10787e50b12035426e91391bf2060c075458986e24eba2b4ca2909e628aa2b2c1c701a904160d080d4800300042d140918122041222bc09108ad1506048902c850f000404882868a7f0004048880e81bb000404880dc8a53000404888e28a4f000404889be8a4b024400086d8878b024400083c48a47024400088a28a3b000404886c88a1b0004048889c8973000428e44ad800202442ef42cd8122000416642a381220a8a24ec00101223ec20b8c001012205c2222c0910889117e0488974868f02441a3445581224662224c0011c95109e0489172883f00040488ec287eb000463c43b78002024429143ab812200049814393812200046354391812200041d5436b8002024471c4369800217e21a2c00101220eda086c0910002043219ac0910c610cae0489106863300040488d4c862f0004713408f8002023a0d2c00103490c2e04885e085cf000476c429380023b1a144c09100021ad2135c00101223a2a132c09100023a72131c00101223b5a12fc0011c31090600080911c8508fe00087a0841f00043cf420180021e620e9c0010f39))) (q (ReplayFast.packedGroup 6 0x459a3a4c4970986352c23f4569801e29dc22e8013005a2a6401484f3157a43942b487428e8b1aac37987870e351d0e0078013005a2a6427980290aed04ce099871e87cf1aac1f347118556074c411470f933e18cc77a4709801e261a350c67d023e19ea347c17911ad1a0e9988fc082f705ec0bb8593265607c2309c97f1f75173e007895514c62b1408a811107a5173639f8565862a4eea2a1c7850ec514be1b5857c878b0f1429789f2878b150c1e245478b663cd2297c55b14d513f6009802c878b151c4f741a78cd60f14334409b834e026a254c515132e12a424d867a872b054c1ca44f78fe2035222ac6a1128d107693b8a82880f3dc430543ef9156298a022c04515a50f4e23284610ac90e2e6c0828886fb0c547e5426f856209ba0a0cccd02820d6c6d142518a3614bc20d86132619056607b9072805b0564515802d09ee2aa20fec6ab17f607ce33d8f310e35042618582bd03f900b60078aa7154218cc0078aa7005a0564515825111d62df44e58aa1210e2ffc0d087b303e623d43f68315153e27d40c586410c7e18e4536804d154a2ff4457810883cf079c0cc800b19350b666e7911884bf13842f441f3801e2a9c2ac8a6d0aa229fc4c7878103e509460078aa7062a0d94623873f14fe2a3c2ac878114da07ce50884550e8505660078aa713ea15741908b9913ea062c0078aa706421574016894116fa09441d3815915521cfc47688f511ee2e9469e87af0b9e097c2f64159805a2df412883970596056452c81f317760b643b586d3154236a436e8aa3154a449c20e42d996fa094401688e50ece1ce47124251805a272c4fa81590ede1db45e582d904a22aa216cc18b001e2a9c190855d005a250439f903309fa23d447b83751a7a1ebc1ed827904bf0eac84f874c84a3062c0078aa706421574165874b0e7e23d447b87ed1a7a1ebc1ed83d704f2148c128881f109221d41be8055028a17cc38484e105b20aaa0fcc0a10d0505660078aa70efe003c5538f27001e2a9c0ac8aa9005a1cfc47588f511ee1aec5be8d3d0f5e351c3a481f913e9023e1cf808f07a61fcc07b82471e7107e6369839f1282062c48083db0be60d7c1b0829b04f2135412f8aa50d7a1c7a003cbcb057e01ac003824082b300b41cf800f154e05641b190331e6900b65558737005905762ae901b192900b65218aab0e6a2a3c1c588f50fda101c0168a2b0e8a2a7c0fc8aa9071623b45d28ceb05d2073c0ae43e58e6a1c421c5c00f154e3c9c1f741f9805a28ac3a28a9f07ca29640fc8b650d8e121c1c5835b1556003c553894113ea0c84387868f0b991c3e0078aa706ca228453f468f857e0e6447688eb11ee210c58a87af196a0d041a183d707aa091c052801c83f32aac66681f887cb00b45158745153e2aac0078aa700861e1c1f24255970622c4281850b0e4e13c406287d902be095412c8610805b00b455045b78eca0d6c8b6402d89ee2aa4555802d0e1d08463478466805b00b415b85cc805b17f40078aa7005a296418a8211001e2a9c39a8a8f0b6e128e3c384a28e1f13dc554800f154e00b452c8aab1546168410846498eca17961a882311b01168e5a6867a8b431bcc3c386ad198a44641c38b4d1c01160e15e81d289ef003c5538bb10f25107608f8fb887df003c1f78aa6880f02d413a89f4826f168409b43ef82b21cfa0cdc6370b0505861cc835d056e23b4475882d10862c540fd8cad1ae20b540cd83430176058408c88570fea13bc0e942d98abe3142144c4070e1d08de5dd94231fad034e15f83631ae2387c1a081d901a507f627b8856823f08dc118811f002a11bc702841c83f3168c55241f597560fba0aec78114210566007877f154d05063c386bd198a40f4252911880670e8c0db402d8b460d7415c8333001e2a9c18a802d155607d404e8d471be62f2c07c83d707aa00cc29187d3028223b4416884305aa0a24753818903163c520a0c00f154e00b4555833303ea02746a3835d062a37cc5e580f90bca0f5a07cc35d05722144427882f10860b541a08ea704fa059404f813d0c9102761ae82b9062a24444878917105e210c3d78c8d05aa0d0475383d71fd20f540fe814104e6056404f8bd0805b2a941ae82b90666003c55383150f2e1cdc52183990f0623b447588f705b205744168b150f5e323416a8d71196a3fa41ea802d03f2027407c878e8f07003c55383150bcb1cfc2f287828f2f003c553879311ee1ebc49b85cd8e6e290a2dbcfd514fd168e00785a285b3296447688f70f5e23ac58a882d06ba003c553831505721c143c185cd0e6e290c550839902ba079432085b71fd20b641ea4795903e0aaa2e6c00f154e0c5452c82b906ba23b441682d511ee1ebc4758b7d10862aac0fa85cd07aa0f5c7538141011e027c78d47939e2227d23a1c743153d1e3e07582ab104a1f923c1c00f154e1ea44fa4781801e3afa3bfc32113e91d2654f8745801e2a9c3a1c63315411d06560801315411cce5458c8715111cc62d692ed1c491c3e28a8517082a0334033461b8a5e144430d426784ce158c387471795ea292a387c00f149a19d43d489ea89471c3c633437991da21545d2874d0946050a133c00f2491080e899870f14c635ec2d085df1b02099c1308269157a1c5c56285fd0e6e44cca2e8ef312ca29340098aa7146a2acc3978a1b0406) (q (ReplayFast.packedGroup 6 0x4d641e847bf972614fa187c30f08f11ef62cf8f748d6f1adca0346d78dae11e2197c32f07dd1eee9b6828c8f674efc29847b1a56a14c23d5d1350a611e964cf817a8f472bac19a47a195e20a323cfcc450a7d164e2c9802c8f3b18ec1e3479b88f2068c31e856e8f332b3457c83d08f2f034429547938e7e18cc2e9936c8f230d7490d400f801e386a397c00f0e5d080e00782028f1f003c74246ff801e1bfa399c00f0e6500a60078028860f003c183478d801e48f22fdc00f0bf5092e007824a88af003c22b4169801e05a2054c00f01510e3e007838e8f07003c7ab4131801e04c23a2c00f11b91d0e00793c88e77003c98f46f3801e4e62372c00f27a51b3600792a68d83003c95f4683801e2b6a339c00f15bd195e00791c28c5b003c7564613801e443a2e3c00f22e917060078cee8b1f003c6324331801e0cc22b7c00f143514fe00789548a6b003c3c84531801e2b12253c00f149911e60078aca887f003c3c643d1801e2b421e3c00f14ed0eb6007856e872b003c54c4335801e2a22146c00f1469095600789fe842b003c39d41a3801e2af20bdc00f1565034e0078ae08197070491940978612205a03ac00f0346003c04b8ad100f2011410a85ad0b6600b403a86d30d9e2374846812d072e164c2c690a108ea19e465c83ad257d01d6007807915a22a2404b8215008a16cc01685bf0b7a16b44aa8255120623f44848ced107621043d7807514c623741cf836302f6034c08585930b1a032c23a8cb90322019c09c828d036e1bbc55e428d8fe60b9c08c809f0a09034e0078a6306861ce412540cb801e0114531839f15a22eb42c98b970b1a11d465c80670196163c83e80f3002a293408f83c701a505ee0078ad1146a32dc4ff4075866a01d44e2828d02f632e41ca835280eb41dc701823925ae049c1ab8075225d05ee4e2828d19720e540bd43358d82226465c828d0b2611d498b905502f50a360938683025d05ee5d6828f172e05ec00a4255801e01e402285b3005a16b404b8ad112aa30a45d78751146a0fbc1ba86c11132258c65c8ab3266e0eac1388613002a4234096905902f508560078079008a08546138534842b003c544878112aa1974382890f122a2e9469e8c290e9a1d4468485e906ea12442a0860d04a9025e0078ad1151201e402289550cba1c1456c8a99005213ac3c08f3507de025c016826106ea085424380d5157a308c13f8911121e0cd46768ba50dca35e213fc9cb09160682130c4eb0ea2348448188fd0316060c6768c2116fa172c282852d1dfa309c2458346842b003c4aa92bf06ea4c5c1cb876f0cae244448a8ced1a7a35e496f85e9087e12c40ac409789d601e4022865d0e0a18b44e5876f012e0c6447e88a511b5025e0078079008a3cd41f787050c5a1dbc1cb90210da6449c24584eb1846101c2988b870faa2acc33986ab0ea21a845ef40798cba025c1308735042a01e43b38979002600b43828bc92456003c56c82a5051a321c3d4853f114e23b42f685e90e7e0f443a8890311fa19cc67688470fa6459c2bb886925be0f8c7644079801e2b643b38979002600b4382895515a22acc55e8a9900522a24244878111d209fc8b38401071a22a44538c21174a21542e08fa500f21d0a1c6c00f0e8909fe43f8b8319da307445389030b8217a47d2815882cb15dc2bf81651ff1085639a838d04c2025c37982150cf6117413f898f002600b42538633152616bc23c44a7931e004c0168e6f152211e627987370aee458c01c427f801e19ec23c845d003e2b443a184a7103a1a841df89071fb5085610a8013005a025c1308735078609fc007898715a200a495f85c713fd0c5618a8a2c842b004c01686f304c2025c1c6873507860854366827f84fe16bc3d485a28d9b003c3848ad1153200a44ff86cd02de062c83b8a4d1a4201ec1929146842b003c009802d0786399410a8ab28f030ddc0c48d2089131a8c6998935114e12242f4477f9c5e13cc0538eed100220742bd43c3801e2af454985af07851de62d089f88e9316844fb47459a1227fa27bc4f7022d129e0078ad114c61d0c2538bae871b0e343428261012e004c39a86cd2456003c36689870e9a240c43e8bd30e2716842b446cd801e261c5688a6313fe00a499046a793f2168e31989f68b430c8479f45798f5227b22b4c63313f114ae28b851b0ac6408a254c00f03450e3639a838d131e1a1413080970e6e48ac57e803995ee00e21c6c00f012e2acc2548c65071912a6009871300590f9e0c583170d990e3639a800f04c22b4434280131a2e00b43a689071a7a23f4423890318420ccc6e481390cba2a6401487430af602ac55e87090bd214ac244842d0af109863568cc50f0e356c1f385a10de6054c1c6826121e10f9e35687870de61d842d18b64851b39bc2d78e168303003c9ad8abc823f003c89b81811499025e04b85a10ad21cd44c786f30d5619ec22e8609002600b43b3865d0e0a1cdc89b811f12f24fdc47688f517062e9442a87ed0aee3bdc1468e3b0dca140a08fc00f07ce1bcc355809720ee19ec08f85a10e6a004c5fd81fd0ade1de425483530d4e126482a40978de61aac33d83e70026185c04b89608ad31cd437986ab0cf6004c3a4800f130e255437986ab0cf6117430480130cba1c143a28ad10e8615a444d881d17f633b44838a890dca) (ReplayFast.packedGroup 6 0x20ec46180df023e0bb206fc0450b7a13bc278800f034614c429f81e30526074c06a88151f1a2d4c25781892271025627784f10bee0c2c349853f033616fc3ba890f1186037c0f181d30129037e2df8775122220ec17a80df04a9066e185853f065633ec27584ef0d2217dc5ee86350c1e10c4431886710b20b9c0bc846704362d4c3e688c88333028402281a302ae01bc29886930bee1ffc4888031008a14c40d1800f1caa16f42df85b90bee215c45b87ff118a0c2c1d283a7036e06ac4098865033608840cc800b17ba18d4218419b836e21642fb8b531936002c1f4819b17b90c2e2d984ed1ca90c1e2f3876a82e7272c1a2876c82af01bc29880a10d261a440b980450b7a16fc2d981570a6217dc29f839f0346003c0188911121e1ffc7468843118613c4183821d043e115a183c34119360d8429042f98baa174400a42dd894e0ebc19987911bd505ce29880a100de05cc0d141d986ce09520b9c0451b52245469e838c82af011400783330496351c48a8d3d071a04fe39c802881630ae4146872b0a7e1d845b2875f0b3616cc6f980b9121d02161258e5e80df18243a183350a620284022866f0d0a01bc2cb876506b604fc1f7839f034600c448788430046146c28b8307005a042c32b8b65082a05b2011c04507de0e7c29881a30062243c4618843122222e4007835b0bee05d422e84990ce2145410e821f0162163426480230ac618d41e340238b5a14e4022839f0a62068c01889170f5e0214381825503160f6401189d48163053c1f7835b0a7e042c8cb80b11b160d0c32b815702e6129c16382dd05f2076439c8bdd06160e520bac58b02ea00b224cc69d19b249c42c643078d3a126478692230b1a4c3470a814b1abd04fe2cb876506b6300c88c8255008a04fc1cb830680e3165c29881a300e236a21f9c531072a39d40d143078b2e0c1c1f9839489af1c34042858c87e714c42fb81a3001e39d431a890f078e230c1a7841508ba146c3388b691b390c1e3de816d878e18d40d1413f851a0c4c0c58531008a043e42981a280e316b4183858d09323baa037c5310142011434986910d0e14fc2d9853b00de01c41d387731222243c48a89171076215469e87af04aa062c6fc85ed0ab61c240ac8739094e047c1eb83db027e0fcc6da406f8a7618243a183350a5e028402285310d261a442fb810f0a6216cc3b5890f10aa118c03783ef0a7e15dc2be816d09f6062427b416d8a62118c2d9876b2272243c26b885511860f1c2bb857d0ce213cc0858213072a1ef488c8356821f14ec05080450b6614c434986910d0e14fc0d18da9121e245448b88551a7a14a433191390c6a0564270887510f20684439810f0af613cc2b0865f075205b406f84a68cbf14fc32f86638312060c082465f8b6636a448788550a7e44e431a815909c221d40d0810f0af613cc2e7c739072914ee050800f008914be05080450a760284022853f0a621a44349852f10aa16cc32f452f9186215405080450b6614c434986910bee14fc29780a10a621a4c2fb8663008a16cc1cf88430d6a2154199857b0b9e396235ac72b0aea0d22297c6710aee087c27c852e8cbf1ba4375865f0afa044c08881048a77243c66340a18c1219bc3a186850f0e028419a8c670406330a050c6090e8619bc29d80a11a8114ee27e84ff0f0e1a146618cc502a61ad42d240a18a761824298866f0d261a442fb851f00521bec37c801501421dfa28ec6370add028627e84f30a6214fc5c1885510ae02e466785031ed60fbc050851d02160644994477f8c1219bc37d86f9002a13f429d84f30a621a4c2fb851f005214fc44588a70efe183466b93ff10fe211c2bb8f6b0216173c99481911d9e0f4a2e7c3ef058a173a05cc85501721eee23285768173215442b8f6b058a0daa015c0b900551a863ad8b448cdf14c423c868702f51116298868908f10cf646188550e561ca4337833d0afd05961468a2f218a1e840b284fd088a1af46668b231af6054c03385a504d23bcc25b4445851a159451b944511da1a820b2ca2f0f4201e4518828d125613f419987cb146e4eec39b87c714421a5434b87bb15ee23b447588f5174a2c5469e875106ee012c22280f70fe20594395831703ca078c17683a3079a06dc2d885ec82cb21543bd88df05860f4c0b247cb8e0a182414684a30aca1cd43dd8a271452222439f80b3085e10ac40188f5085a34f435f85e88f8f0a3451b93bb0e9a240c3e1cbd30d431eec39f437989e623b41bc86951a65176e276896682cb1cac0b245bb8dea16ea2d4d0770d4115c62b885a88b4b15c42d2401b8ae2006a242c5710909120e2b8848288ff15c423f45918ae2176a016c5910059162e2c5802c8b1b1634016412f825e00b2092c125005916562ca802c8b331664016459d8b3a00b22c3c58700590486090802c8b0b16140164127824e00b2096c12d0059165e2cb802c8b37166c01645d58baa00b223dc47b005917462e8802c88fb11f4016447588ea00b23d6c70501a50a1e01382868c4b16bc4cd4477823e11da213c4ed0c490c16182842680ff01fc0bd4757854a0cd21f2cc5d034506060c09468861b0c341ca42518f0a0942009c01307c91afe247885c894313b435f40dd8f5a0372070c4a101c1174e1c18756893b174c0d1402b80561272224c02b0891117e1d3845e8f83))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc46185fd0332324c0504199890e0bd4714412b81620f44298801b02f6041c0c5853f0d0a069409f84910b2e16cc0079138821f04141f780b107a20b2c342884d16fa01c629881a30846165c038911a820b14c4189818b0209041e189818b0ece1c1429a84e907de04161cf835d021d03ce382853f01e6096405040f3873e05ec29f870501920284480824d20b502c612a85310d2a1a5c00d817b004a1a140588049034603643218bb50add03665fd83c68193047c18e83bd0add02f66d481a28093062c29f828d0d820c4c6908bdb1fde16fc2de83a7017a0412012c01b02f614c434282550336011406c856f004a03cc02480b197f61702024c18b0e5605ec29f80c9073e0e941d383a907de174c05883d10d121a5c0958049114e2e943a883ab06ee0c1a024c18b025617cc2f681970bc216e41d581ab0092240c3f187eb020d04ae4878915174a34f41d585ec81930b2c27f831d03161cac0bd853f03320fbc2e980b107a21a2434b8bdb06ee04ac06a80590fae05cc43d8911122a1fac69e80c900920cb20ccc18b0a7e020c48a89171a7a1ebc84f831d0316094c7948f2307ae0d84050413f86b60dcc3b283d081e714c439582550316066c022802501b2016c1f780b1051a0adc253804f0ade006c0bd853f01e6135409f83d109d214d40d18705034a066429c8b770b8106961b783710141066618e818b10a61a6c1d38199114a21342f68253034a21ac354419996fa190c2f0413f851a0c740c5853f0d121b041888c2917b6240c47e890907521fac5be87af096a17841ee81b70ab60a8a079c25503160114007813f227102c634284870922123434a83d122321d942cb85b30bde3be42bb402584aa03642b7831d0336062c00d8531066a12a4058828d00b6030407980250922124c5f540f384ae09645f28252804b01145fb82bd0e5600940cc40b1866a066c0228729003605ec298868501e6111423c853507a21a3434580b081e71c14254833504aa03642b7831d033601140c5872b003614c429f81a301e6214c01882591222243c48a891719da2e9469e87af213e0f6c14f81c3017e02820e1c3ab1a1103ce0cd8045001e068c00d817b0386074425483350e5614c429f8685072e0e7c1f783b707a22d0c07943b798062eec085814d00de10c20e1c01b02f612a40cd872b0a62068c19a80450a7e1a1430e83fb01e60f440e18cf90061070e0228397073e08dc1f740f38d2e1a5407940d98336011412a872b003605ec298853f0d0a148434b869501b20cd42548bf7051a073c0d1861d07f603ce281887f170633b45be88a71206065c1db803081b3006c0bd8685176a006c0bd852108ce07dc12a872b0a621a1414686c1056e0aec15e8313094e185c0e181cd01b2019c20d861481b31a5434b868904aa062c29f8139009604d40e3882707be353c066812310a207c461080d901e60e5401487090a59119e1f78467049514860cd801b02f61a141e885210ac20fbc12582b9051a073c3c292550c3644fc5b24561808a174c30b8255051a0c4c29881cd1b021d9488c841b0da2068c4158b7d084601c2290c01b07a2066c022825503161cac0bd853f0d0a0cd42548521051a0ae418980c107de185c0d681cd0ac2171c3b2870506b6446416d8487106620b45c5884f27a2094c0504561910216cc29dc59d086114be097802c8a4312a419a801b07a2066c022872b02f614c40e781a3001e14841f7824b1a8e4f0448880b519da1412290c04507063f5c92a80b50d9a1414595803089ef174c1c1821a88cf0ae41de828c83371cd40cd43b98ac610645a08eb512ee1e141dc80650ae1066e12a839509fa05bc0cd43679cea2dcc87242f5842644641a840b1808602c41f7419987a20114395853f0d0a0ae415d82bd03321c1404180a1122233b49e8419987de011423c85350b8e24843b08911121e446467688550332166a16fc643078d0a1e15b819b8e6e129a0ccd3d10a0a0a1c28141578d1a1a2c06a411b96fa172c13f40a180b2234435440958a7212a477785c080df1cac2d9886f0ed5006e04a872b02ae01bc29880a1008a18243a186930d22046c00d8083122233b463e825480371a1429886910d2618243a180a100de055c04a811b07de0114343828d18060bd400d8fd7016a1cac0cd8911010502063b686eb0331006e17d83ef051a0e0c27f860905be020404d801b05ee037a00dc01b029a042c02284a706ce019c2cd85b3208e426a1b3c0452542072c1e5827106cd006e0a6801b038a10c62cd806686cf129c16182c10ade0534395860909fe14fc0ea80650b4a161c09783df0002080443c812b033206244888915122e33b469e87af0c9e0f5c1e3832d095a394c284843707f60fe217ac15707de18243a1838300de13fc10dc2e305ca508c04dc357051e026a0cdcced0c1a14220ccc9cb179606da041c03103450206040809b0105046e022811b0d99051e2b786370345046e1cb84ff0e560fbc30482550952037c14682bd004b0ea41d38881004a16cc2de864702350096060831303160ea41d3888118fa1bf42de8887004a0dc40a340df870641845dd942305ca0ba41928f8e812b01bc050819909d60e5404a87390d99025604a84a700de066427585ce812b01bc0cc80a1008a003c0d181570a621a4c34882eb012a16f43ba8911121e) (q (ReplayFast.packedGroup 6 0x4607e8011082a0c1a07ec11f004632ec069401187060fbc2f5835b05f6047c12a831d0ade008c00881491b0203f407f8737008a0c1c1cf87bd072a00a45f98915122e34f43d785f107b2135414d84ab0ebe14d4104871f03de07b4265807b08e61c0a183c11f02d6008e12a831d0ade4f040e7944301a2381c5b24011802215bc18e8254802305ac0bd811f05f605246c08301008a1ce417a839501a2019c3848011060e14d4361834f0eca188423a8022860f1d8c5a6838302e90c068b080d285eb0b9428d841516c90b5e8b08b1682930e249d6401196a200441cb839f07de0e0c1a982e505c6052410687c5001d05ae0b6817a82cf05ac0b34185830a107a157c5b5036d00ce1d08032855b019c6c08517029e1d92042c4a7010a0fba05cc39f0eea02e44878219118647ea151c423008909b62cb87670b5a14d4136429f973a165c3b38535180e09b63af876304da162c2c68b4d276d0a5e23d858a8523077c0d1427ba25601ea13ac4750d0109c609382671c0604ba133c47d0cf50976886802c84af3c241bd42538b5a162a126c67b25ae11d4033424388ea162a11ec6d321e108a6093802c844b13cc2a290210916249c8278ee30acd069e31e86390add04e63cd809988321c1c04c80030e1214544e880b517f62bcc30c868517521b1c5b481ad036a04e411282290a62068c23c828d04aa0e5401485fd0daa14fc11684fd09e6069c1f78bf504ce33747af8274834f0d7412182db034e2304415422d8a6a1d8a114c22517c2026400189d117f62ea406683df083218640d690c915e602d438381f70f421c2421e873f11da23ac47a882d16fa1fb416b8ef7056e0aec15e82010f6a013423b8737049a0ca2112c41915e650e420c8af303860a3204cd0cd0452089438384190a720ca411e822d0d62094c04c873e84a70ca44758b7d049b1cc494a40998f42026424e422d865208f4342822d0b9908f6298847907a200a46db422d865223b44758ba516fa1d348c2929484531064579422589fa1c1c0b28799045208b411284f3224908b655c8abb13f21a243644225845208943838165045a1cdc874422d856e38ac46f863911da153439f42298e0e05943cc84fd0a6200240d183950bfa13cc39b8e51094d08960b2822d04aa0c0439b89aa81330c6c04c42038e6e293a095c12b09a5070e1898254834b04bc2c64183828e05ea05cc4ed073e1dd44878855094202e209ec10b06ad04c622c84cf20cd036612e82ad0fdd01661da81a0804b17ec0d1401b8c2e05ea004c685003605ec00480d90306002a00ec63b034500260d1818308f200243ce400b834618ec23c4009887a0074022801b004a13f429881a3030611e4346868b066a1a1437f88b7095217f427687ff118a200440e87fd10fe1b5429f93ff0a0a066c2da85b100b20024005846507c215fc338862f027a09ec131405987f605ec29f840910be016406181310519066e27685771ed61194204813d0aa5060e29881a30bfa007402284fd004a006c0bd868500e2022c1e88183072a00a427987fd100223f440d881d175e1d447ff857b07de0d6c1e3810b01363bca0c1c01d0e6a0112083c5771df217b2082c2e505d2073c198408b8f0e2c8c1018ccc80e31c1429881a30bfa007402284fd004a006c39a833509da068c1ca80290dca394c0388ae71152305c66a842b085e1afa038ce5327fd012629f83950052022a00ec071066a1d9c012801b02f614c429f86850346003c0828107003a032408683d1087e111434b8695009209c41578725030613541ad8d290ea216f448386631a7a12a42f94049866a1d9c0078531034603240bd8107021a0f440d2843f12de0ac411e819b06b642841cb86cd0e1a09542549423278201220d2cd6b02f5066e3b3819b21420e5c1a8419b82f61b040e792550fdd060e4b7871d052e0a441a8410d8bfa1d9c07985351ad601542d682f91b520abc48788c3014204342ce859b0eb6019c0e6822904dd04363b2802d2232117424b86710e3e084c14b83588143161409787650822446202acd6b00aa049c0978d4b0c2a1134252858a80ab16342c9859d0b36352c24093cd00ce130c1588224803b006c0128071020a041c00781a3066a14c40c183ef094e07dc2fe876702f614fc34287451a8e1d2c488890f122e3a343ff8843118600bc3d7801d06b60d7412c83610eca1d84146859d0b3614d40e780670e0a09bc05082131c5100761d78d8b0682015410e824d043e1a2c0e9801d021a16f426c913883070fbc00d817b004a01c4082810703ee14c40d185fd001e1d9c19a853f1a8e0e7c488890f122e3a343ff88430f5e13c43a2874b02560d041a18055049a1a2c00e870b07b104ae1ad835d28860a3202ac4f106820d0c10e824d043e0a4c0e9881f11961fd415586a907b201540c18118821f05e422b88712891041e29881a306160cd2082c00f034601c419a8531004a032439c80b18ade1d9c25386cd016103ce88b87610b364462064c39500524a5a058c1df094e269c46940958c8615ba038c25501620f4400d817b0ece0094298868500e20a342e9878522620fbc04a8535034605ec064839f0316214c0188361122a03cc69e909e80e3062c05883d10a62009400d817b0a7e1a141658313020e04141f7810f04a604ac6f1839700e2244448781a3001e) (ReplayFast.packedGroup 6 0x442b2898f04161cfc4758b7d1ffa08342cb801101fe44641c384150a362da485c84d681ff165c07f812706a508362cb82a90a6a1ab43b281c52231082e2cb80110b5a163409380ff070a446420a873083df2ba448841ed8b2e36041c280110aca2e345ce83970bc9075e239867a838b11d4016819184e204b4367416ba4a605aa0c2cc27148105f651485c3041502b63b2838722322da428880ad00be2db42378015077605f209bc49f03ad0186359838e80bb145c5b4805d029e0e1485c838a80bb1f144b98061071500965b481a8803f2da42c64011804a00448b08b650b3e07b40694011832200945b281370f7a1c2421e859f03da121c1c1835b003e004439f88ed11d623d40f7885516fa307469e805d038a19743a981850a6a299c54e870507362f3c2798083031635f411f85f0838b2df43de81c5156e299c54e8ac9065217dc279834f01061ff422e833b0b0106460128b65026e1ef420a859f03da0e0c1ad801f0022146c0ba84750e121cfc475819116fa07d455b86330e8107d61cf92592405064647588f716fa1ebc1eb93c3169e05a68fb9202826f04dc39c85c1004a2d942cf848707060d6c00f8011075a07d40c881690e7e089c32e88eb183a2df447688550b8207bc02e820d030b273c1cf8185097e36f452b422791d630745be81910b8207bc02e81c5041b299c53d8a9d073616bc8b290a91da610a406e41ef91d623dc5be87af1e3201720b4c59f00a205a428b405d93e627b402e8a02830b0ea41d3839f036e295c42c83f682ff0f541eb817f030904de0128b650b3e07b41c1835b003e00440f79161026e1ef41138709046608349fb423393fa407454b4137804a2d940f79161026d089e2808645044d083647b87af0419089e9228a60841b0f5c32293a283df00941c1895316ca0d6c00f801103de1ef4384873f11d623dc5be87af041a280c80e8a9c841b2fcc78c89f283df007c0128b650b3e07b4929405180a2145a09bc59f03da2c5a012c01f026e1e14106802482db27b44048a56804b04dc3c28301004a04dc3a987850b2e007c00885350466254c0b687a517822ada0b6c2d10c6635fc4fc4137804a1d943568f4501a500960b6802480c70e5c8308952804b04dc03180251b0207bc39c80e6804b04dc012822703df04dc031801f042a08d417241a9805a1a742c64137803e009403180d103521ef403381ef004a018c0d4823b0b2e094400f813705e208b44888bd304a71c4c03f41378a26165c3de813700f610dc22884e309060fe2128c06301a508ee06880ff8ec603fc3b241a9803e018c0d48215041b36040f7d3ad1cc906a6068801f03522b720e2d20324b62e720d4cbe70ec9052614f832881b30524601405182ea126428a4025804a1e1416b80251b021e1400f8051275a1302028c0250f0a165c00f801100a203640f740e785d2071411d40d98f0a167c6c0813704a10146008801f004a165c3c281ef004a007c3c28b170bbe01446c080d9041a0fb40d480e6847708ec1744251a3ae08ee0e5878c810716bc2d98a9c804b00947a287650d5a2c5a012c08322c20092116c5b32405020e04187390eca1d8c29a8be701a20eb428b41ef8b821cfc4758b7d028e153c55b414792a62e72041c01f00c6170400887630eca14d40418be71e1a42ec0a389530e7e23ac5be9203173a094a0a3c2290b662e3476d40638a86018c29a40838a36034407f401f8022020c00f8753028e1d6c0f6816b0e6e2d9412a87bd072a0e0c1f7835b008a0e7c9068bf2828f020c39b8083003e1d4c29a86ad00c61d940bd81471b01007e041801f1b020e243c2817b028f4eb40a341ed96ca0e0c363841b03ab08ec28d401f8022095400f81ed070607540f741ed803e05b411641d587de0d6c03e8901109a2df43b885b304d900960f68b16803f09540089161008a009400f835b07062d941f787bd073e240491a8394803f018c8b0804504aa062c04187650d8a2f9c36180d105d20b9419281d51f1e007c295839500521c2414883ef207a175c38a8250852330446f9425185660d5c8308127072e12142c888b508a900960b58083077a00920b4c47502e9020e0b480830ea614d427e84a704aa05bc6a042098e6a09541ca870909e600a46784169a2c21b3402280830d5a1c140f684a70a7e004412a818b0412165c6c0909b0b660914488890f122e20ec3d783db034608cc1258169059a23846da830509f6078c38842338d5a08cc3a9875b1b024c8c309820d0f1908262538c03261a1d9412583ef06b62404427884d10862df41a1909b021611d40164083810607be022816da2c207b4069408383da19cc25380830b2e426c48b87af121e230c6c085df074a07b40bd801104aa062c1ed829b071214c400481a3001e47ec31b82130ade072c1f64083894e07bc0f68011094e0e94298816d010507be1ca898b04a905b689489170f5e05ec12a818b07ae0d6c3b28be70e2a1e5c228816c83db1e1412885d301a22ea49868765083608ea032c2910add018e35e8785261a09443b2806300ca0b8470441498ec603fe5f385348023047c00892fb01fb0ef4011c3210d4d004608f82fb04aa0c742b7814900222d9403380d105c9004617d811f04aa0c742b781491b02004417a83068023047c12a831d0ade05246c0802300221d940318be701a5))) (q (ReplayFast.packedGroup 6 0x14d429881a3078e1af40288423122a34f42d982550b82338a02ec0450846245c3d78911107620bc29f86cd094e40a42c482b703c63fa41e94051803e00840d1800f00a214c4086809480a314c42fe8009072a00a473a8367121e13cc46185970c8619a42b7845d1a5e35ac29740218042007c028841900ba018400f802100a2017405ec0bd013210e205ec0990dcd01765918ccd0d7a36041348ef280a3506c0108735002200842b2801f131e1cfc4758c1d00ba29d40288a9680bb2c8c66686bd096d014627e8fff1215008600f80210d7a2fec028805d239a00442b280bd11d6044205ec5b316fa331c2bc405d8022159408891cd002201442cb801f00421af43b2805d1af61d7c4758b7d017a16b42ea82f90ba2480c36784e7026502f66bd858d0296019c1348b5c80bb15944c7873f11da23ac4218b7d00ba37cc9d54051803e008435e8bfb00a2473205bc0b701b6040a028c011003e159401080c7022223ac5be86bd0b661dac05e80508223170439f405180a2031c2d9876b0c7e4aa2028c0c70b66004400f85650042014409b8a710ab21cfc4758b7d0e72044209bc6bd131e020c39f88eb16fa307409b813d027e1af40a4c9cf017b02f436982d8827b04dc4c7873f11d630745be808309d22b044a48a711526272c4e780bd09e63b8c769848b22321d6c0d5841b024216da09bc98f0e7e23ac60e8b7d010604dc09e8423027f29ec7ff8a9c827b2a546898a72826f263c39f88f51a7a23ac60e8b7d01062b044a48ab914e22a4c4e589cf0dd23a840128ed3091606e40d5824506de36043b29119083645b4090c2bb0b0504467498ac0818f014400f80210d7a00442b285970eca0d6c88c841b0a36145405a8539125206b40ce4051803e008400886bd145e18fc5fd8a248043004400f83290a6a008443084e901321e8409d81af24bd00860088565003e182427f83290a6a13a4010839f00a20ae41ae8789029224444878917105e2f4c42187af191a0b547f485a11d4e0d042c48195037a027c40387db018d01460088565144a15645c68148803f007c39b805080ff044c9f7405180fe007c02884a707de082427e40a387363d4203fc01f0212007c39b801f09fe004427e816500a215940518c2d14b62ab44a28501022223b403f411186ba0ae4416884311c2215c64682d51d4e0d0427d8573022206543d4820f0fb24d32051c0110aca014400f810902ca30b43c988ed105a2dec3a3816506ba193415c84fd09fe20b442b837d191a0b5427d84f903660c5c10787d901461e4c411835d11ea23dc69e87af092a353c1eb839b035613642d885ee81470624051410980f2034a07fc6630be502be2f685e9082e13743314051803e128c0694025831210d200fc2f1004a004400f828d07de0e7c02885b30ede245c3d78f5504a901460b580ff0ac6004400f828d004a0fbc1cf85970a2e02d402885ad0ede24444178d1104a901462cb8b410816158c28b80510f7a16340859197015e169c0908607045e08f207fc011003e0a3401283ef01eb0d741cf83951cf2095200fc011004a007c855856509fe03d4488890f122e20bc5e988430f5e2dec2d0875d05720e7c1ae8c8d1d4e3e2416a8341032a04541398f5b0fa620440e38eb91ec503d6012801f0b6603d200fc01f02d603fc2b185970a2e00940848911105e00442b280b5004a42ac63a875c821316b439c8dea803f05ac07f85970ac6145c008801e81ff00442b2802502d610f44c7873f11da23ac4168b7d183a03fc0be8b9d139e2dec90482830ed221546f985c914ae45942798f7f044e082c11240ff802215944c7873f11da00944758b7d1086165c02e80f58ede02b6904863324b901762d6888924b216341cf9152804b0bc40b5801100ba05ec05687bd0ac6446401282a9041a14d42d986ad03460ab405e8911122e20ec3d78739048a17d438285b3051a14fc39186cd094e0adc85683c103ca18dc0f18317104608ac12a40bd8ede0e5c324402582d602b402e80110a621e0c01285b3017a244448b882f10761ebc39c85b30a620024146853f0e461b342538589056e42b41e08fe909f6068c00781e307a6244a012c5630022165c01240ad80ba05ec008828d0a7e05ac1ca802901ea0aa410685350b2213cc35680ad1222243c48b8c211f0621543d781a30bea03fc09f82550e1217146f18dbd074e042207fc2a91b021d6c2bd8231027902b615485350d5a00443b79127072e1b343248dc722320e1c3ad80ad071503d602e83f3122a34f401482550e12338a02ec0110aca01744888bd30e7e157400885650f2627da02ec0ff0b6605ac07a87bd2232158c0088b9d072e04dc2f2805c826f1ce476d40f581fe00442b2816b087a263c2c8873f11d62df45ce89cf026e03d415481ed0a6a0174356876522320e1c056c41509ca063c056851a81eb1cfc4758c1d16fa23b442a81850a660a0c3b48c1d16fa21542798dbd02ce172c0d58865044e413c3148b7101ea3dfc084422787d215da0c2c769145228c473a8226826f00442b2898f0e7e23ac5be8b9d139e0a0c3b48c1d11da21540b5843d026e1efc952818509e636f40b38f7f0b9601cc46a82330cba0aa429a870504161bc2119d2af253e089e27987bb0449082e2fa810881ff05ac0088597041a03fc2b180259682009428b40ff82d6) (q (ReplayFast.packedGroup 6 0x2c5447685bf0b7a0e941848c37005e1db40b9808112921bac40f80bf0e560b9c12081db0316025205fc6eb129223b4017830911ee1ebc47a8d3d170616fc2de877b10ae080415f92f9180616742cd8b8f0a060ffc03383fd028a09140dc408b811607bc76d408b8cea46045718b7f186d01360268003151a4124045876b015724445e985a113e1022e2dc873914f901360018a8d147e0e94184873f0eee23aa015c003095201340018335005601140bd800500e21c1427685b30a6214fc0d1800f0846395431a806f1222243c48a8427015633b44618d3d1c66140c23891fb069617a42008159033e085c22b402b800612a402680450a62000c00781a3066a00ac39580c902f61ce40018335008a001438286cd029218dc488891710761ebc253872b0a7e095408f818b11a6079404a81e305ce2082015c04d008a003c0d1817b0f0614c4002800300e20cd4105851f01160a3405f82eb04aa14fc073802b1b5224444878ced0fd620bc09e863701b1039e06088570ffa1fa443f882b0c6e141c06cc40307e900ae2df85bd0b5a0c4c0c582bb01b20e9c018891310a6244422e837119da00ac2c540d985760af40d584570fc61004076813d0fd2277205fc045094e391c0a4408b809a095402680450a62001400180710f06003c19a817b0346082c045890f118619a422e89110ffe47ec0cf821319da38cc06c853f0e0a062c05f802b0b1616b42e889d5095e039c1f782190c6a0562073c383056500ae2ce859b0a06141403382450055022e0228d470eda022c1f740d9808a000c0a48911121e1ffc461824b23f60e0c1098357024e508c06c80e70861082e29f8395005203241648e751846029c488890f19da30844618e33178a47ec334842d033e08420a2c189028a0cb41ee83d710ea09dc0d0404d809a42ea104c4ed035e07b6488890f122a33b442a8d3d0a0607562bb85e907c6118c22186be835f13b43b5876f0b9237cc37483cf0c1617b43f988a9114e33b40cac8550a0a19447b540df91ea34f44768b830aa2336c12f404d80060a9414c804d11d62df406f8aaf1b522ab206fc003009a0a9406f946a82fb272c42b85e1014e17c40c5834681bf23ac5be8da901be27e20a7cae31489052e95285551489037e31588f4809b16fc2de800301be1594152855106ca23ac47a8b7d0fda052c5568a2d210e06ac3db893f0c8201344fb93a31c15052e00180050e0a037c2b285bd0b7e0a94616814f28d60d944758b7d0eda18cc1d381ab072e0d9447688c3105a2e0c2a8894924ba28bc0788199029606e20a7c5650b7e1da4a3586e30dd60d140a74167986e291206fc0050e0a000c152816702fa06543a488eb16fa351c3b68a5b072e037a0cac003054a0014382816702fa06541cb839f01be1d1a0cac76d0c6624445e9877882fb05f40c2c3a509b64a220bec17d148a15543b6417d970205ae3198ae3148d059e2df93db0ed251ac37186eb068a43b40a7c81f06ca23dc3d7864d24fe02520a5c37d0d261cac0908401027904ae89490130a75043e2cd8242800b001429a83f101a503c69ba93d0810b1efc495407d95c6431a021c79f1279001629a83290006001423c83350a6201f40d180d3029e2444676882f0c7a15bc021863b078e03c41468255025620c40a54043800a068c0048479065201f429a853101a6053c48788c31bde47ec48a8d3d1222000c19a85fd0a7e129c017810f00860fbc042821f04320a4c254805d9d9e3aa406a4043808603cc146872300b9043e2d985bd0b7e03cc1f7824b043a3a34087414f8546351c0a5c0f307dd0526366876c800b000c0a480d302961df43d186390ca62b8c1b28a47142a00142b2414b8b4227f20a4c8eb16fa034c19491fd0a6a351c0a4878b01e606ba0a4cac31576298421180f2827f0e0c3b040f3a22e03cc2ce8ba881b30e0c06c40b98a6217f4004853f017104f64588b8310ae0b3c308413985720d747b48c8c826f000c152413385361c92088ca55144e41241cf809d25e5040e7e3839281eb119422b40f1800a069a074c7a30aae0bcc36b4005a782073ca21814f0eb22ea400240db80061e8a063c6f30add02c6533839d1d6203c451c409587b6341c1eb408b80060e5c06f86cc80c31f7c0d083a101d101461848d70804313b4719401f8612291a008c68f0de1002e0e883c88007000c010801f0116002c4c181388017000c01083c7003e022c0054003803e01444c18021003e01440d1804500220a340048531001e17f403083ef05720e7c3038d471226244402d87ff08ba000c4e8857502e9018600f805109d22ff429a405180420114008828d003e0144359806107de0ae41ae839f012a331c48788430682084c34084411a5e185420d847e812b0044010828d00c20fbc1ae82b9003e014443085350d6601142cb8f451af607542098095018e1ce42b781a3073e1bcc05888390da6210c64540c78d6611347588d6b024a4f9c2c68f31227a0be204ac04507de03d41464061803e01443598021008a004414681a3041a018439c84a7056e0c142b78eb10c2a073420d8d8116150186010804500a208342d9801f03461acc1e383951ffe3084488814880a300840228011051a0024298805107de0ae41cf81a3001e351c2fe8607122624443ff810b08ba15d42cb802c80a30084022801f09d2) (ReplayFast.packedGroup 6 0x19c1228007148a24bc0b588f70f5e18dc50381cb15ca09140fb81cb012a112c2028662800f16fc2de90870342207c2dc830915c6190447588f705562c543d783db0316001a000c72b1ace0002024caad148e29740b58309057e205c47585bf16fa2c54081401b8d5a06441c18c0306ae16742cd93008017000c254800b0a6200140018071066a011429f801b0b6613b4024828d0346003c21180b91caa243c48a808b1a7a0d2a024c33509da01142d985310346003c2fe842301723954037890f07de042c46183830e4219aa015c1d90519006e00d800b0a620114002800300e20cd401586090346003c39c85fd072a00a473a84eb1222243c1b38c2319da230c3348b611af1006e005800500561af4304804d122220bc02483ef04960154146872306ba0b4c0d6801a80ab002c026891100920fbc015800510761af45da80c6809300ac002800b094e01140268911107620bc3668003066a018c14690ad00ca0adc30480550091018e01580050016013448a8d3d00060cd412a84f71a120cc42d680d8809b002c022800f0291002e00184a9009a002c015800300c602ac5468ac9016633d450140b389da23b45c18505016a2b0446f80ef278211b2055c0630016001401587050006029c055873f0c121eac2d98208815723ac5be822c814f29540558cc680c701340158063014e1cfc2b28b5f0645029e0318ac10016000c546804d005623b45c180b3147220c4501408b90aa13b42bb809708ca04843fa40638666002c002802b0d7a1824382806309da022c55c80a1122233b45e985030e7e19041fd8565089e285a050c5b3173a101c2e487f3012e229c47685ed079e1cfa04bc4ed17060652045c5b309da07b42d9876b09161ba42e481af036e1cfc01d87f311da19442b54063801601340158005000616cc8248a830ed6190431f8911141a29a45e981e10b99013600184a9001600140158003009a018c5468ac914a2299c2768ae3057e0c9c476406392a618243828063028e2444487891517a6215469e873f0f6613b42d981d500d713b467c8b9c80c728fc52a85b3012d013600593f711d62df40268ac921362922026c02b27ee23b442a8b830016001435e8609000601345468a5109da0c243bd8ac10a062e3c2fe88df07f602d401782b714720e0c601844f1fae026c0a68a1f021616942bf848708ca190c224404d80164fdc4758b7d0b663b6a021d09b147d002e00184a900861ce40058ac9152a16e43d489fa8087002c0018a8515920014382929114921ecc57188ed11d623dc5be8b150f5e2fcc0218a5f107a2f2c4e582bf0502001c0d080110c82062c40f80948087002c0028ac900062a149488a4915c623ac5be8bf3152a23b4416802b1572010c5188055098d010e00580051592000c542929114922b8c4758b7d17e62a5401586bd017e039c17c400b80161ce402680430bfa00ac00287051582297492e80f3122202745e98a2f0dda1cfa026c00b0e72010c2fe8ac1008617f4005894915260bac30186050e5201348c080c90aca28bc39f8f61181623b4475882d16fa225444b848b01ba09ac1a3836f197d002e02185fd1582002c03180430bfa0134015806b0aca1cfc47688eb10862df441e8665145e379c1ae8a5c80d7254c28f86050bfa1ca400286bd176a269c39f88ed11d62e0c4218b7d162a20f45e586eb0cca291c4a48de714ba272c035862721f1002e02185fd158200ac00286bd009a010c393800b0aca1cfc47b87af11d62c545be88ed105a021430285fd0e523b6c5238a2f2512272c2de8fc70b123fa41354063808617f4560808b0099002e1c18c0315de16742cd800b171d010e0318739008601340158005153a2b04050846d0d72029a050c043009a018c5608a9d000a00ac05985650e7e23ac60e80ed0a7a29ec23686bd1ad603648af80a10bba134427184c90e3e00b4158853a81672d7c236400b8016019a053c0ef0aca3f52021c0630e72018c175804d00560014001810d0aca1cfc4758b7d01e61cfc4768b83008623ac60e8b7d0256122c6d4876b13962a4c20e8a2f0dd23f5405980a7068e06dc15d80c1097104ae2d6918101b216e4103410d80c600ac02680c9000a03cc4888bd319ea1cfc08684eb13e5043617d8ced02561ffc35092fb0d7a4f04227849902e903ce0fa816881930134002802b0d7a000c5af8c030b3a166c03392fb03a21cfc7eb823711da23ac05a839717062df47e9911c80c70134015800500c62574528830915c6032451c821501e6058453340f39582294457188ed105a11b402ac0f30d7a01546b582f901420a3c1ad875b123e06a474d40ed8b5a11b406cc6bd00a903265288ae311d62c54015821501b2001435e82f90192039e1c18c030b0a0a3a06cca5115c623ac58a800500561af405f80c9976a270205fc00500561af41c18c0300aa16742cd806703a2184a031c0630aca1cfc4758b7d1db616fc2de808500560134045851f000a1af40408a470dc620f40868641140d020639f88f70f5e23ac58a8b7d11da20b45c183a5005e30dc3b68a2f0dd60adc81485891fd2090413181931619018e9fb88eb16fa3b6c9fb85bd00560134045851f000a1af430487050e9623b44618081148e1b8c018883d072e117c0318c030332233c109859d0b3619ac03382450d51020647b87af11d6)))) (q (q (ReplayFast.packedGroup 6 0x29f2005c00509fa000c005894515622a045578a4500fa13b418488ed11d623d447b8b8f10862154461877b162a34f43d7834b082e00442808a5b0092388c0fc82bf11be3ae40038201038e0d7c0db815707a61b6c10e866c802313f418484ed171e02d41c18fd70136042c60687351521002e165800509fa000c3228951150e2b0c525830f15c613b42fb803b11da23d4325800197061dec01788571a7a00842818001080221e4107832d0fb20ad2003c2bf01463efc1a1811503d100160018007002200140228335051a16cc276888104a9001600184a900221594003800500161ab4001873f11da2e0c0218a8d09da140c1fd861505e1010e00180110aca1cfc4758b7d000e001400586ad0cba1c1402185b3173a1dac1cb86d31b9e019403180a680cb16a441440438aca1cfc4758b7d198e1c1432e80430549004600184a900160044032839c802300440bd80070006004419a84ed008a16cc165800b0cba01941f78cc7112624444878915084e33b442a8d3d0a0a140c7198f6b0aee3424200809f095e11a406287dd10e10196003800300220cd427680450b660e0c04488a5071900460058005002201941918c1b21750196003800300222a342768453000a002c356836511da2e0c28183fb0c2a004417840638b6613b447688eb11ea1aec5c1885516fa0c6469e80170a0615dc2458f7107c60bf2008c0030952018c18f80070016197400287050006019427685b300220e7c663889300d6243c247844310aa15dc1f184af08d22c4c27040118b6613b40088911121e245467688551a7a005c28285030aee3dac1a585e907c6035c32840118b6613b42e48b9d09161dac05083cf002212ec08340438b6613b447586bb16fa010a032ca0d18360a92031c0030952001c002800b0cba1c14001873f11d62df42e480630b661ea44f8406389da16cc18c8cc70141010e0508318807b2b8c3ab402b8e7e23ac5be8043254a13b431986bb0631001e00580050006001c015806f073a018c02d803d07dd018e39c806f0d5a35ac6d58eb10c2a2cec9f381cd081a113423d859d024a1d9403281b500ab04742ee403d800600140058007005601bc1ce85650e72263c39f88f51a7a23ac60e8b7d11da20b45c18a671446496452b945b14ba494452a80f114ba24cc8c58a570152005c145842d036e06ac0908eb101ee06b47e4402b8016001c00286ad000600f41ce802b051a1c8c02284a707de0d7409d8d6b1b563ac430a8b3b035a0734206844d111a0494415806516fa2d1a015c003000a002c3568007007a0e74015805b1d6235ac0e68dab0c2a103459d844d024a01942d6895300aa294422980b116924fda02ac5650e0a37cc488809d0f8500ae2b28d3912a60014382800314ce28ec197893314aa2b8c4758b7d162a3f0c1778bf314ba19040f28c2700372b8c47b87af0b7a16fc1958054800f002c0028003000e011419a801b00de0fbc1cf802b000e05ec002800b0036018c0038045000a002c00d806f07de0e7c3b789151a7a000c1c6833480c7068c35680ad16ca4c342ce8067275a147200dc00702f6000c19a80450016197436684a700360a3439182b7012600f41f7835d0ede0b74488890f122e20bc42187af0b1e247c0fd8fe91b1600bc9fc403d800a002c3568095001600143568191007a018c8cd8bcc80c744641aa823100c61d92049c007094e006c14682b70e461b340bd8003066a011429f800b000a1c142d685bd0b7e02b40d185f5007a0fbc397835d01562114428891106820f546a3827d048e148c3ca403d8d5a064488c806504620d5a00dc007094e1b34022800500161ab400d83ef007a0bec4d380930b3611d43b2835b015a1dbc12e890e815b16b408740938d5a2d94986859d00ce0ac40e5809304dd00f600184a9000e0114002800b00360fbc0bd81a30bea092c25386cd00060cd429f865d015a1dbc2b68911121e245448b84ef09e220ec4218d3d0f5e137c74481e51d9e078c0e987f5102a00f4792833f044502b60038045000a002c00d83ef02f6068c2fa824b0596129c3668003066a14fc356865d0b5a16f42df810f261a167403382450156211442888a9122201241d885f5034206dc3e987f31026035420293ff09e20cac08c89bb069220e47b188b1170618441329339213d02ae41d87ff0656137a003c2f1000a002c003806f015a02ac09b800701660c842d140b38aa21cfc4758b7d17e618cc39c8a90815704dc2a880050016001c037870514ba43b432e873f11d623dc5be87af1a8e2f2c1d9801104f249fc1ed406f8d5a064403780958b360712037c05f22320d4c1ab83bb04620054033847b0b3a08a2032c10f0b1a018e2ce8066809b154451f4007800e15440018756800f001c178404983120d841eb40078016197400287050006001c02689530eae159469c873f11d62c545be88ed108620b4042883d13962f2c02486ef036e07ac409861f0272215c510832b05d901562de85bf02c601cc3f28827012a062c49d8b8e809b002c00280070aca1cfc4758b7d030a1ab43b6876f0da616b41339077034a16741264007800a002c00d80030e0a1d5c4a9865d0092013447688eb16fa001c6f5404d8c66053a003c003000a1c14005801b0eae254c32e804903d620f435685ad210e16f42df81a1103e043c5b2930d0b3a) (q (ReplayFast.packedGroup 6 0x4a0b40bf8002403205cc0010f8102de00087328167000407140b1800212ca057c001271d02b600091e2815700041f240a980024d4a053c001230902960008942814700043164077800201da04fc0011bc102760008958812f00045634095800210fa049c001149d023e00083d08117000451b40898002280203fc001151501f60008acc80e3000455f406f80022b52035c00114f101960008a9a80c3000450e405d80022992029c7a51a610136341873e808f011c0268a2c80a3263c643404d809a23b43d2873e809b00046df8ab4808f18cc5178047000236fc55f40498b2a1abc0e2404791da1e4a021c00111da215c15b8202807f2ec439f403d80022564532920505720d7404e8d471be62f2c07c8f89066e0f5c13c8523103e0aac02980571fd226b4047403b8cfa152438e8285031900de2e48527068a2212012ce530049002e000800b07a200be14683351852240c6768cb704a90096000804507a200a413083948017002c18a800b21560c6c2b4400b854a0004855800b08422ad2005c5510e7e23b45d290ab1852002a010c55713f1007e0938dc90321002e0009228800f162c23e81a4800b0be4001c2970b1a04b400a4001800e00140008165003e008400584a7056e13f403c8531004a33341ad86bd00060cd401f81a28043001439b80050002059427e8003003e0cd427684a7056e1c8c0108f7d01820952010c02100021c8c00f84a708f200bc41c888b114e007c0028003066a0094000816506de00dc5df8887106a3b5439e4037803e001427e8003066a0094000816509da0adc01b86090e6a105c1a584ed0a7e0e5401484331262340c66a805d015e018426e81e505da03dc0ee88bd0cb100be0128005003e008435984fd00060cd42768b830a060fec1c74021800a00040b284fd0006007c19a84ed094e0adc391803708f214fc298802107de0d741cc8f7d1cee02ec0178839109e229c24a80a307aa105c0d581a1054e1f8c02e85af01d632b2017c35d09da2e0c421885500fe0d0410c821f043a011c2d882628043007c002800102ca13f40018335094e1c8c23c8025066614c4304878f056e13b429880211efa02ec004853f0ff61ffc396802f118e214445488350696105c48f8fe9049206c41d080f50a49008627682b7006e14fc1b7802f0c06181401d851f00861fa441c884f114e0d2c20b8021007a2efc43f8887108e20d439e804909ba11842f9857f079a0294177404981ee04d401981b7100e0bb40ee81bc808713b45c18855177e14140e983d30fea3faa01dc4ed056e00dc29f8395005200ec1a58d35088d00ee15b84ed007620e444588a702e2137466a403b9706025c5df84f4805f13b415b80370a7e1ffc400872d27fe1ee444d88a9171620fc1a58417177e141401d851f005e1fcc07b84611fd500ee27685050a7e0e540148d03002e066a00fc03b001600940028ccd1646054c35e8079000205942b284fd0ece000c2d2873f010a35ec47688f506661cd44168d3d003e0d2c0a082b7149219d4045401f950a007c51f403f89da17f49ff872d07f620d4a16861c807b0804017403b800a00040b284fd0aca1cfc47680db170620c40aa402f8fc206dc07586d88043062c05b82a103a608040d5802109b217c2012c0050006009439a8e52804b00bc0bd8003066a0014000816509fa034c382807900e214c401d8839114e002c39181a309da18d42fa853f094e0adc0f287fb0e5a00dc9ff88c7106a1014238802502b203fa01dc02f000a034c03c85310002059427e80030e6e068c25382b70dfd00de06183711ef900be00580050212001427e8003005e13b43ab402f800a00040b28003005e013415b8c2d10ae23b401e402f800a000c3b3800102ca00bc4bc85650e7e23b46168857259e0adc01b402f8e6a0012012c1bb06de247a000c0050e6a0002010c5b1055d0046198821a8003001439b8001072a001427e8003066a13b4253802908660952000c001000f000c2544001800a1cdc0008007004a0e72003d3f7004a001427e801109da000447688eb11ea23dc5c18b151a7a1ebc28183fb000e1e1c6668b230d7a113c0708b64800f13b45c185050a062dac0038ac314921ecc52f853715720d2c20b8d71057e07e40df803e800f13b45c18b6b0e2e0c240108abb14ba3a540288049000d009600284fd002213b4000838315de2e3c05a81048043237c15f93e28023000c51f83090e7e23ac60e8010800f0afc75c88c310aa210c3bd8857000e0d7c010811502260dac19c83d30d161492010c57f0cce0d2200fc3090e7e23dc3d788f51a7a23ac60e88ed10aa2f4c49c897914fa1dec2d7844722ca42a40128c0d0bd215dc07284b108ca0f4c100820f036e00cc83c824f042e1fdc14e87cf06be045a000c00502120004005c7370009000600284fd0006002c3c3803b0002296c5408a4509da0afc0108ae2800300140058787007613f40018001150a292452f801f09da0afc010d07111d90006165802f000a13f427687050002007c4768b8300421834281401f8e7e18cc00f402189fa13b45c1867f0bee215c163850308020b140e98879067a118c15f802101be1cd433a400189da192c2fb893314762b8c18488ed11ea00045c7403ba2520e0c09f8be723be053404d402f8006376a008c003000a13f439a89f11012) (ReplayFast.packedGroup 6 0x1643918047011e14fc36081a3094e0adc00183351852176c48190910bfe180441d8c210176030410087e10c460bb485283a300660a2c0754003808e068c0018479007e034c31d83c70e0e01b2023c04b0102000c02180590e46011c01f816506e6016c02f8a47056e506c20c90cd0a7234dc046405f8c72016e01f816500b21c8c023800300be321a02cc737007d01461fd8618807f000c194803f011e0a34360847903461b7402884a70d9a1db45b1825480a3000c194803f03461ce400184790dba023c36080291a5100fe2b2805b00960144254803e80a3000c194856500a2016c03b898f00c61cfc4758b7d13c9014600183290e72263c2b2873f11d62df4028800300e5014639c805100b1020600187a10952159401f40778006159402387070ef9018e0018063152d01ce7708cbd1451018e2b2898f0e7e23b45d28e9f11d62df449e837b0dc2272c031406d872a13f40478bfb04aa1cdc34284a71a660a52031c6df036e3d0c07b405f8a7227f436b855f219a29d202dc00315e1016600180c48097000c021c071001b18e403e4003801a0a340e18002801b1594001c00d011e1b040018079001214c40b2828709fa068c2fe804b072a13cc3fc400d8006059403c804b131e1cfc64384fd00ca025c03884f30bfa010a000c563001a10646f6815108b61394000404b8e6a000a01ec5fd0bb6061a017cc011ba2019a016c01908d500962d783788037124c1ba85408033190431f8a0a802f009419a400b80961d32001c0030016016c00b808f051a01140d183ef0d8201d461485310012003c48285fd25a62c7469488c7072e16b48fd8669042611741a8809f0b15005e00180170006002c56b80590aa200f2005c003001600bc047400b8006002c00bc06f1472114c643400b8e0a000c00c833303ee12a439f88ed11e623ac47a8b83118622ec5be8c1d1a7a00b401e809d00e22ffc0509087139606dc039817910b2203443380170a3e002c04b80a50bfa02046d481e717ba18fc3d383eb0a05002e382873f11da23ac5be8c1d11ea34f484380170666028404a81f70016007c2dd801a802f2ffc5c18065014e02b403b8c2b178a14f43b580170c5205f200dc73f11d62df484383330142022c04e8b150a3e017c05880930ede0adc176801b16b5017e02f8005002a027c1dd8352807b1cfc47a8d3d11d62df44768ba51706002c30487051a561f4435d8751032e09645d88a2f211e421c28681a10a821f4c249909f0a06142c0c5934a805b02dc513401983ee006401e873f11da23ac5d28b7d018e08b4016403d8aa20cbc03f8547022100660fb865d09521cfc4768ba5018e0064031802da4ce00f200ccdbf00fd000e0058003011e0a3402281a3003215bc02d83ef012a01b42538739072a02141ca828d011e1aac5fd81fd078e0f1437a86f708561cec312801f24fa00b2036c1df0b5500660d18045011e025406483ef00320e5403680858a6200243808e7480db1aac5fd80cd0429006604a8045011e1c1c00c8009001e2c1c47e8b7d0e72052200cc6ab12c234bc20d8086800701b4759806d00b6002c86e8019131e1cfc4758b7d131e000c05780d7190e28ba001c09500050066036805b21ba002c00c873f0aba3d3a00cc09511d62df40018707003201c404b8c370e72024a00cc8eb16fa23b45d28bd30e72036404280db250e18fc00c8a2e81b73fb451840d98f621564943400383fa1b4c37b876b0eda16b42d983970006012400f904c81af190450b8e75141d02ce2cc806680b301c401ac64100c100661bd8ab9148e00d400c805901a901b6005809500da02cc51c8a2913721b4c0fe8dfe816701b44c7873f11da2e940598c2900dd02ce036898f0e7e23ac5be80950016035c06c80a7015e033405940d980da0142066c6ab12c2185c0f98d6b1a5e106c0e686cf00ce033408e40d780da263c39f88eb16fa23b4005841912c236fc057c071014e36a404b406d812a002c03680af1e6d031e933808a815f002c04a806d015e015c03840878d5607cc2268d6b0d9e048c0668086815f002c04a806d0b82321a036c4190ac637b42a58c010d623bcc03385d9040a503202bc63f00d5015609481f08017034c023808f001605ec03c8783012224243d784fd011e01e4004828d050e345c382853f034618dc360865b037606cc1f382548017011c3398095008e01140bd800b0e0a023c360828d0a7e13fc0d1863700ae24444878917105e2e943d78f81266e0dec3a7806d02be183c41087d905a60b6c6a782bd1e0500b6024801f015e3e4c1a9806702a6000c016847d08f6015202bc9cb03462ffc31b86350bea023c360828d09fe03240638b07120622cc02b8531001e108c0188b5716aa0e9c08081b70c22204c0dd81b30441015e14680c907de15bc38280570b5a16cc024801f0b1a16646e480671f260ac41cb8d450e39015e146808f160e24243d789071a7a272c360848b04fe207c12a818b1a9e015c31840c781920fbc047853f0012183c06385ad0b66012400f858d0b26166423d865b00ce0adc7c9873b094d03260478dbf073e213c7a98254818f1a8c352868513962ffc928876b04fe198c0db86d301aa01b412b890909aa1ebc0ad406d9f024cdc1bd80f680b3370c036876b0eda16f402c4001800215c2062c0010f3101d600080748187))) (q (q (ReplayFast.packedGroup 6 0x6600080a30d56007c01e8b3b1b423f1404a809f00ce063401d8019098a239a021cceb017d0106011806d008100be000806300ba00ba020c0370952008c05c804f27ee23b44758b83174a2df4063875106b601cc32a8618807f02ac039812f00b64b1201bc023004a00dc05e877c806f0094011800101824bec01687070832263c01a88f50fda3bdc015801101061ea4025402b81023004026402580460004050805d010202fc036843b12f600b2011c0d3007e008c387802500f2011a012c70f004600fc39f88f50fda3bdc4768ba5170600dc15287ad012232143a6865d004a09642f1889f19ae12f43068540804b42ec01f8037054a1eb492980d3012a1ce40158024806f034c01b80790e6e01a457e8252806f00dc0118041131e011a020c0370e72094c47688eb174a2df4056863312922b0455c8edb010e4cdc7d283aa806f494c73280d300ee00dc020898f27ee0f0c475863316fa031455b404181a601dc7329253006e178c2798001012e00e40218095131e1644020808d00ca020403d8dc900ce102c0eb847309ca12ac392850f040a04c2020c001010a017420a86af09ca063c38d86cf077602ec03d804100a902ee000808506b611cc1fc8681084a0d347788750806f000404b8739006e08e405d81ff0fde021420a849b168100de2b18001051200dc0428067029a25dc147835308160f2c0bb8018806f158c20a84e50a32114403d401b823e4bec04e80010186017482e942321da006c31c82fe8037030c02e8c0101720322005c00b00362a12005c0370015032e944863921f5006e3a8874d00363ba2064c0a900b2316c0d440c7951a1a648f040c1809e00c40ce8c010102022a008c0110a35021e1d38df480ef00040638049003e02141ab83531f1e021c17b8076800b012400f8085051e0d5c0028231016502b655680c9156d001e01c8043015a019400380810182372c033840f099a1772064c167155d031e00080970092007c042806706a602042cc922c818b2a442e192a4802316542cc808b00b6019a001c0110005030ea218002818309ec00140bf820a000a05dc0cb000502e660d8002816f1bb400140af95e6000a056d3ad000502ae84480028153078400140a78606000a051c6b70005028638c800280f701ec001409fa5b2000a04ed3c10005025e991800281274cd4001408da4aa000a045d1d70005021e3098002810b4154001408181a2000a03bc2e3000501ce174800280cb0b94001406386fe000a02ec3810005016e0e8800280af0724001404f839e000a01cc325000500ae01585b3029500ae3198551148e00e42d983090cba00aa023c73f174e024201ec003003e00f2021c003038217e201cc09112062f4c01c40258006000400f803d0002007c0128357051e0d4c5e683cb0b2605dc33c847d0cee0064126403d847225cc82a86af04e90096001800106b641542728001003e1abc23a871b0b261b4c2d68d288033271c00140018002047c00c92fb0001006600180fd0001003627186f50e3d000600080430006006400684a90e7e23b45d2874d0d0a2ed4039800d80021df40068019006a23b439b8024806b1cfc383898e804b000c00684fd00022e9442a874d0ea21a1412c825b0772263c39f88eb11ea2c5460e87ed1a7a011c77b836d004a1a7c20b80f7006a13cc2d79165181a050c2bb818107d218041b5403594820e44186402586d22a5c525884b13f900660698001800201c401a800100e2003405c801900ae022403c809700ba13f40368093057e0094383806509e61d52012c07f0b4213b43654019807e000600093ab0b8222b2000c00d00f20004027801909fa1c1c012803d00c5013e00684fd131e1cfc47688eb174a30745d78046804b1c1c254873f11da2e0c5d280a90e9a1a1402d40018006006400083bd0059000600c800d00f213f4036804f00e600044c7873f11da23d45d287ed017e3bdc3208a17004a283a039c4a900c61cfc32088ed1e662822036c3bd0005018e5418fdd017d00f63208a09142e281c1b182bf0079016e00184fd0e6e113c1fd805b1dd2057451f405b9dd22952029d0ff0005012e4fd802513e5011e0b68a3a8033003403c8069003218cc52e83631dea34c200cca5b06c6014a006c01900e2003400c805d0096011c0378071006a000c60d84a9014a016a023c003003201bc02e80710096011c04980a318360294044883d122218fc41d806b24c21c1c0324047800601c41de80348033006419480190096011c03180ab0a721df4866802080c70064023863914c2292c0ae89fc808f011c00c804b0006190431c83bd1431017e320855713cd016e884873e8033006402d8a6700be2a3202dc019008e190402d8a0d1412017e1b185511909016e02584a90e7e23b45d2874d0d0a00c65da80028033012c00c8ac114ce00c4528815d140500c600183bd08d9006602580470032254c02d87070832263c4b0873f11d62df4018920e80b7000c023863f14a6033c1b192a921410066001804b077a025400c898f0e7e23ac5be91e90da61b8c0fe920e8033012c383801880b3113c001404d9142000a025c03f2176012c02c804d11da2e948ed40598c66011e0238a5c80430084541404b807e1ce43ae804b0c66011c560404b948a05744fb40479e8227e201fc0c300e1000e01f84fd02ca) (ReplayFast.packedGroup 5 0x52008c0010032001c0d180c10ade0b7c20c802b002100660018001000a0fbc1b1801700020fbc00381a30032007e00086ab01722fec2fd401b8d9a4b4a00ac0030e9a4b4c4828397118e3dcc1a840078002006c00381a3000205ec00080450e0a0004001800b072a170c27987090912308c3c08015074e1bbc92890a1184a24541ba8159247d005600184f31846170c24480151a66222c453890f1ffe516c2f0900a802b000c00586a50a52035408d88a4800f00040d1804502f6006c003800d0a6200240078001072a0cd427585f51ca6082a006c00100e9001e00081a302f614740008045002a006c1ca825502f600a44c584a70072024c0068049016601240428006803700040c180010006002c12a818b02f6011438281f7000a16cc39c84a7023e1b3484d909d17b6245448b86a50d460ddc69e87af01ee17b46fc83db104221dc2ad9426800b000400a87390d9a006c00280748037000400180450012003c96940198002000c0228009001e3bea00ac00100060fbc0228095073e0d8c12a818b002a1ce41ca80290e122fcc6aa8915122e1a1469e87af0be20f6426a8132802b0004001825507de047c7a0400d8002000c0228531001e3492005c0010a7d000e04780018002008c00180710c72190431f807d00c201ac060801f00fd000e000800b001a10ec03c873700360054001801927ed006e006800b08761cdc576802d004600ac05f803500330d6c5d1400d801613f4011804f001a00843d180e909da006c48187370ea2047c1ad801880431df401180250131003600584fd001a13b401180010e6e047c06084a900362e3c48180b50085007e00584fd09da008c0008737023e0304254804f005e00669da8072801b000400580790e6e008c06084a9009e1f2451f802f15ee01cc4769423174a0d4c1df86f909c61d343428d6b0e3e0ac4962400b80460004005808900e201bc31c86410c7e01f4030806b018202e4054807f014a02c45c08cf48017008c01b800b08761e8c02780e9001a13b400c801b120624443a8874d06b646fc06180cb25cd006e6768bd31fe64fdc05a809c803300046f280b7276a022a006c023001610ec02780370f4612a400d873f190a34ac476835b0d0a2e0c039865500b1002e01b80230c121c1402092fb005a2b5c00c84ed001a3acc00a873f171e321447688eb004e0ddc5c18ba516fa002a00acad700be0082006c00101461aac59d8da11f8a185c0c6808500ce015c0068123014e00541a983bb066100660208037005a4bec011801900022b5c016802309520d944768b83174a1d443a6835b0d0a368401f8001016a508c285809b00a1)) (q (ReplayFast.packedGroup 3 0x400381a3034e000c000800d001e0cd400484a7009e014c01882fb015e3794342825507f6004427e80130e9a240c676883b1dd2142405a80fb011632d41f74011800e000c00080090346011436686dd25a5003e00080070346069c006800f00020f1c000801d000d003e20c80ae801b00140694009800200140038673034601b40d34007800a000423c40058002001427e8007094e00241ca816f04a9002639a8004800f1cdc002c0010006001c002804500ea0022003c003000200140228007001300240078b1c800f0004003801f0345001600080050032004400685310012011400781a30bfa0004022801706b6) (ReplayFast.packedGroup 2 0x400381a30f3a00140008003000e002c0078335001a182400484a7034610f400884450a6217f412a811f002613f427686610e9a0b0c1608903120a242467688c70f5e11c46f7846508c2080422480330a124304256817e8027001400380030002068c29886d5088a002400d80448023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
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
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h46 h48 h52 h58 h59 h61 h64 h76 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3486,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z972,(R Z4030 u76 76),Z972,Z972⟩,Z1701,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z311 71),Z3708,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),Z4116,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z548,Z3875,Z548,Z548⟩,Z1378,Z2121,(R Z2857 u115 115)⟩,⟨⟨(R u48 Z746 48),Z3957,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1513,(R Z2302 u61 61),Z3257⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3546,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1025 u5 5),Z4048,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1744,(R u52 Z2597 52)⟩,⟨⟨(R u1 Z376 1),Z3756,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u32 Z1172 32),(R Z4134 u115 115),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1946 70),Z2768⟩,⟨⟨Z610,Z3901,Z610,Z610⟩,(R u32 Z1394 32),Z2174,Z2909⟩,⟨⟨(R u1 Z811 1),Z3975,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1539 32),Z2374,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1055 u69 69),Z4067,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1801,(R u52 Z2656 52)⟩,⟨⟨Z437,Z3801,Z437,Z437⟩,⟨(R u57 Z1231 57),(R Z4157 u115 115),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1978 7),Z2792⟩,⟨⟨(R u6 Z644 6),Z3921,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1450 u61 61),Z2227,(R u123 Z3084 123)⟩,⟨⟨Z873,Z3994,Z873,Z873⟩,Z1576,Z2393,Z3376⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3642,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z4086,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1860,Z2706⟩,⟨⟨Z481,Z3837,Z481,Z481⟩,Z1312,Z2034,Z2815⟩,⟨⟨(R u7 Z697 7),Z3939,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1484 32),Z2247,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z909,Z4012,Z909,Z909⟩,(R u1 Z1644 1),(R Z2432 u112 112),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z999 u116 116),Z4034,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1716,Z2541⟩,⟨⟨Z315,Z3716,Z315,Z315⟩,⟨(R u71 Z1144 71),Z4120,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1909 6),Z2755⟩,⟨⟨Z553,Z3879,Z553,Z553⟩,(R u32 Z1382 32),(R (R Z2142 u46 46) u58 58),Z2869⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3961,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1525,Z2317,Z3295⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3557,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1032,Z4053,Z1032,Z1032⟩,Z1751,Z2606⟩,⟨⟨(R u1 Z383 1),Z3760,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u32 Z1181 32),Z4138,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1951 70),Z2779⟩,⟨⟨Z618,Z3906,Z618,Z618⟩,Z1410,Z2188,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z830 65),(R Z3979 u76 76),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1544 32),(R Z2379 u112 112),Z3333⟩⟩,⟨⟨⟨Z161,Z3598,Z161,Z161⟩,⟨(R u6 Z1063 6),Z4072,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1836,(R u52 Z2660 52)⟩,⟨⟨Z446,Z3809,Z446,Z446⟩,⟨Z1237,Z4161,Z1237,Z1237⟩,(R u71 Z1999 71),Z2797⟩,⟨⟨(R u70 Z664 70),(R Z3927 u115 115),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1454 u61 61),Z2231,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z880,Z3998,Z880,Z880⟩,(R Z1583 u96 96),Z2398,Z3384⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3661,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1100 70),Z4102,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1875 u5 5),(R Z2721 u61 61)⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,(R (R Z1320 u89 89) u122 122),(R Z2061 u112 112),Z2820⟩,⟨⟨(R u7 Z704 7),(R Z3943 u76 76),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1488,Z2263,Z3231⟩,⟨⟨Z921,(R Z4016 u76 76),Z921,Z921⟩,(R u1 Z1653 1),(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1003 u116 116),Z4039,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1725,(R Z2566 u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3722,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1152 71),Z4125,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),Z2759⟩,⟨⟨Z590,Z3883,Z590,Z590⟩,(R u32 Z1386 32),Z2158,Z2887⟩,⟨⟨Z792,(R Z3967 u115 115),Z792,Z792⟩,(R Z1530 u96 96),(R (R Z2327 u105 105) u125 125),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3568,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1039,Z4058,Z1039,Z1039⟩,Z1768,(R u52 Z2648 52)⟩,⟨⟨(R u65 Z405 65),Z3776,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1202,Z4149,Z1202,Z1202⟩,(R u7 Z1965 7),Z2783⟩,⟨⟨(R Z627 u69 69),Z3910,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1426 u76 76) u96 96),(R Z2195 u59 59),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z850,Z3983,Z850,Z850⟩,Z1549,(R u48 Z2384 48),Z3341⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3616,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u6 Z1071 6),Z4076,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1846 u116 116),(R u52 Z2664 52)⟩,⟨⟨Z466,Z3817,Z466,Z466⟩,⟨Z1286,Z4165,Z1286,Z1286⟩,(R u71 Z2004 71),Z2805⟩,⟨⟨(R u70 Z677 70),Z3931,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1476 u89 89) u125 125),(R u48 Z2235 48),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z889,(R Z4004 u115 115),Z889,Z889⟩,(R u32 Z1599 32),Z2419,Z3390⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3670,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1110,(R Z4107 u115 115),Z1110,Z1110⟩,Z1883,(R Z2726 u61 61)⟩,⟨⟨Z513,Z3861,Z513,Z513⟩,(R Z1346 u59 59),(R u57 Z2074 57),Z2829⟩,⟨⟨(R u71 Z723 71),Z3947,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1493 32),Z2276,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z935,(R Z4021 u76 76),Z935,Z935⟩,Z1661,(R (R u48 Z2460 48) u64 64),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1013,Z4044,Z1013,Z1013⟩,Z1733,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3735,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1158,Z4129,Z1158,Z1158⟩,(R u70 Z1938 70),Z2764⟩,⟨⟨(R Z602 u5 5),Z3895,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,(R (R Z2167 u105 105) u122 122),Z2901⟩,⟨⟨(R u1 Z804 1),Z3971,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1535 32),Z2362,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3574,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1048,Z4062,Z1048,Z1048⟩,(R Z1797 u115 115),(R u52 Z2652 52)⟩,⟨⟨Z425,Z3787,Z425,Z425⟩,⟨(R u57 Z1223 57),(R Z4153 u115 115),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1973 7),Z2787⟩,⟨⟨Z633,Z3917,Z633,Z633⟩,Z1436,Z2223,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z860,Z3987,Z860,Z860⟩,Z1571,(R u48 Z2388 48),Z3357⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3629,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1077 6),Z4081,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1850 u116 116),(R u52 Z2671 52)⟩,⟨⟨Z474,Z3829,Z474,Z474⟩,(R Z1294 u58 58),(R u48 Z2019 48),Z2809⟩,⟨⟨(R u7 Z688 7),Z3935,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1480 u89 89) u125 125),(R u48 Z2240 48),Z3199⟩,⟨⟨Z898,Z4008,Z898,Z898⟩,(R (R u32 Z1611 32) u64 64),Z2424,Z3417⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3691,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1120 7),Z4111,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1890,Z2742⟩,⟨⟨Z528,Z3866,Z528,Z528⟩,(R Z1369 u89 89),(R u57 Z2081 57),Z2840⟩,⟨⟨(R u71 Z730 71),Z3951,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1499,(R Z2298 u46 46),(R u123 Z3244 123)⟩,⟨⟨Z952,(R (R Z4026 u76 76) u115 115),Z952,Z952⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2496 57),Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3488,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z985,(R Z4031 u76 76),Z985,Z985⟩,Z1707,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z312 71),Z3710,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),(R Z4117 u115 115),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1902 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z550,Z3876,Z550,Z550⟩,Z1379,(R (R Z2138 u46 46) u58 58),(R Z2858 u115 115)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3958,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1514,Z2304,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z35,Z3547,Z35,Z35⟩,⟨(R Z1027 u5 5),Z4049,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1745,(R u52 Z2598 52)⟩,⟨⟨(R u1 Z377 1),Z3757,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u32 Z1174 32),Z4135,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1947 70),Z2770⟩,⟨⟨Z612,(R Z3903 u76 76),Z612,Z612⟩,Z1395,Z2181,(R Z2910 u116 116)⟩,⟨⟨Z814,Z3976,Z814,Z814⟩,(R u32 Z1540 32),(R Z2376 u112 112),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1056 u69 69),Z4068,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u52 Z1811 52),(R u52 Z2657 52)⟩,⟨⟨Z440,Z3803,Z440,Z440⟩,⟨(R u57 Z1232 57),Z4158,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1988 71),Z2793⟩,⟨⟨(R u6 Z647 6),Z3922,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1451 u61 61),(R u48 Z2228 48),(R u123 Z3085 123)⟩,⟨⟨Z875,Z3995,Z875,Z875⟩,Z1578,Z2394,Z3378⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3644,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),Z4087,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1866,Z2710⟩,⟨⟨Z484,Z3839,Z484,Z484⟩,(R (R Z1317 u89 89) u122 122),Z2043,Z2817⟩,⟨⟨(R u7 Z700 7),Z3940,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1485 32),Z2251,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z913,Z4013,Z913,Z913⟩,(R u1 Z1647 1),(R Z2433 u112 112),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1000 u116 116),Z4036,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1721,Z2547⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3718,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),Z4121,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1912 6),Z2756⟩,⟨⟨Z580,Z3880,Z580,Z580⟩,Z1383,(R (R Z2143 u46 46) u58 58),(R u52 Z2872 52)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3962,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1526,(R (R Z2323 u105 105) u125 125),Z3301⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3563,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1034,Z4054,Z1034,Z1034⟩,Z1754,Z2607⟩,⟨⟨(R u1 Z385 1),Z3762,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1186,Z4139,Z1186,Z1186⟩,Z1952,Z2780⟩,⟨⟨Z619,Z3907,Z619,Z619⟩,Z1416,(R Z2191 u59 59),(R u57 Z2928 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3980 u76 76),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1545,(R Z2381 u112 112),Z3335⟩⟩,⟨⟨⟨Z163,Z3613,Z163,Z163⟩,⟨(R u6 Z1065 6),Z4073,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1838,(R u52 Z2661 52)⟩,⟨⟨Z453,Z3810,Z453,Z453⟩,⟨Z1269,Z4162,Z1269,Z1269⟩,(R u71 Z2000 71),Z2802⟩,⟨⟨(R u70 Z667 70),(R Z3928 u115 115),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,Z2232,Z3158⟩,⟨⟨Z882,Z4001,Z882,Z882⟩,(R Z1585 u96 96),Z2399,Z3385⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3663,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1102 70),Z4103,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1879,(R Z2722 u61 61)⟩,⟨⟨Z496,Z3858,Z496,Z496⟩,Z1322,(R u57 Z2067 57),Z2821⟩,⟨⟨(R u7 Z706 7),(R Z3944 u76 76),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,(R (R Z2271 u76 76) u112 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z925,(R Z4017 u76 76),Z925,Z925⟩,(R u1 Z1655 1),(R u48 (R Z2457 u46 46) 48),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z4041,Z1004,Z1004⟩,Z1727,Z2586⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3724,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1153 71),(R Z4126 u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1924 6),Z2760⟩,⟨⟨Z596,Z3884,Z596,Z596⟩,(R u32 Z1387 32),Z2161,Z2893⟩,⟨⟨(R u1 Z795 1),(R Z3968 u115 115),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1531 u96 96),(R (R Z2328 u105 105) u125 125),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3569,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1041,Z4059,Z1041,Z1041⟩,Z1769,(R u52 Z2649 52)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3778,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1210 u96 96),Z4150,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1967 7),Z2784⟩,⟨⟨(R Z628 u69 69),Z3911,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,(R Z2196 u59 59),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z854,Z3984,Z854,Z854⟩,Z1550,(R u48 Z2385 48),Z3351⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3619,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1073 6),Z4078,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1847,(R u52 Z2665 52)⟩,⟨⟨(R Z468 u76 76),Z3823,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R Z1291 u58 58),Z4166,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2005,Z2806⟩,⟨⟨(R u70 Z679 70),Z3932,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2236 48),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z892,Z4005,Z892,Z892⟩,(R u32 Z1601 32),Z2420,Z3412⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3672,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1113 7),Z4108,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1884,Z2729⟩,⟨⟨Z516,Z3862,Z516,Z516⟩,(R Z1347 u59 59),(R u57 Z2076 57),Z2834⟩,⟨⟨(R u71 Z726 71),Z3948,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1494 32),Z2289,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z949 u115 115),(R Z4022 u76 76),(R Z949 u115 115),(R Z949 u115 115)⟩,(R u65 Z1670 65),(R (R u48 (R Z2461 u46 46) 48) u64 64),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3530,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,Z4045,Z1017,Z1017⟩,Z1736,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z368,Z3737,Z368,Z368⟩,⟨Z1163,Z4130,Z1163,Z1163⟩,(R u70 Z1940 70),Z2765⟩,⟨⟨(R Z606 u5 5),Z3896,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1391,(R (R Z2168 u105 105) u122 122),(R Z2906 u116 116)⟩,⟨⟨(R u1 Z806 1),Z3972,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1536 32),Z2363,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3575,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1051 u69 69),Z4063,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1798 u115 115),(R u52 Z2653 52)⟩,⟨⟨Z431,Z3789,Z431,Z431⟩,⟨(R u57 Z1225 57),(R Z4154 u115 115),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1974 7),Z2788⟩,⟨⟨(R u6 Z635 6),Z3918,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1440,(R u48 Z2224 48),(R u123 (R Z3050 u115 115) 123)⟩,⟨⟨Z863,Z3988,Z863,Z863⟩,Z1572,(R u48 Z2389 48),Z3372⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3632,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1079,Z4083,Z1079,Z1079⟩,(R Z1851 u116 116),(R u52 Z2673 52)⟩,⟨⟨Z477,Z3830,Z477,Z477⟩,(R Z1295 u58 58),(R u48 Z2022 48),Z2810⟩,⟨⟨(R u7 Z691 7),Z3936,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R u48 Z2241 48),Z3200⟩,⟨⟨Z900,Z4009,Z900,Z900⟩,(R (R u32 Z1612 32) u64 64),(R Z2429 u112 112),Z3418⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3696,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),Z4112,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1892,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z531,Z3868,Z531,Z531⟩,Z1375,(R u57 Z2083 57),Z2841⟩,⟨⟨(R u71 Z732 71),Z3952,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1500,(R (R Z2299 u46 46) u61 61),Z3247⟩,⟨⟨(R u52 Z958 52),(R Z4027 u76 76),(R u52 Z958 52),(R u52 Z958 52)⟩,Z1693,(R u57 Z2497 57),Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z989,Z4032,Z989,Z989⟩,Z1710,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z313 71),Z3713,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),Z4118,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1903 u69 69),Z2753⟩,⟨⟨Z551,Z3877,Z551,Z551⟩,(R u32 Z1380 32),(R (R Z2140 u46 46) u58 58),Z2859⟩,⟨⟨(R u32 Z751 32),Z3959,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1516,Z2306,Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3548,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1028 u5 5),Z4051,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1746,(R u52 Z2600 52)⟩,⟨⟨(R u1 Z379 1),Z3758,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1176,Z4136,Z1176,Z1176⟩,(R u70 Z1949 70),Z2771⟩,⟨⟨Z613,(R Z3904 u76 76),Z613,Z613⟩,Z1403,Z2183,(R Z2911 u116 116)⟩,⟨⟨(R u65 Z821 65),Z3977,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1541 32),(R Z2377 u112 112),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1057,Z4070,Z1057,Z1057⟩,Z1829,(R u52 Z2658 52)⟩,⟨⟨Z442,Z3805,Z442,Z442⟩,⟨(R u57 Z1234 57),Z4159,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1994 71),Z2794⟩,⟨⟨(R u6 Z650 6),Z3925,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),(R u48 Z2229 48),(R u123 Z3088 123)⟩,⟨⟨Z876,Z3996,Z876,Z876⟩,(R Z1581 u96 96),Z2395,Z3380⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3645,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),Z4088,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1869,Z2713⟩,⟨⟨Z490,Z3840,Z490,Z490⟩,(R (R Z1318 u89 89) u122 122),Z2049,Z2818⟩,⟨⟨(R u7 Z701 7),Z3941,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1486,Z2252,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z916,Z4014,Z916,Z916⟩,(R u1 Z1649 1),(R u48 Z2442 48),Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3505,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1001 u116 116),Z4037,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1722,(R u52 Z2553 52)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3719,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1148 71),Z4122,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1915 6),Z2757⟩,⟨⟨Z583,Z3881,Z583,Z583⟩,Z1384,Z2154,(R u52 Z2878 52)⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z3965,(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,(R Z1528 u96 96),(R (R Z2325 u105 105) u125 125),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3564,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1035,Z4056,Z1035,Z1035⟩,Z1760,Z2610⟩,⟨⟨(R u65 Z396 65),Z3763,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1193,(R Z4147 u115 115),Z1193,Z1193⟩,Z1958,Z2781⟩,⟨⟨Z622,Z3908,Z622,Z622⟩,(R (R Z1422 u76 76) u96 96),(R Z2193 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z845,Z3981,Z845,Z845⟩,Z1546,Z2382,Z3337⟩⟩,⟨⟨⟨Z164,Z3614,Z164,Z164⟩,⟨(R u6 Z1067 6),Z4074,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1840,(R u52 Z2662 52)⟩,⟨⟨Z454,Z3811,Z454,Z454⟩,⟨Z1275,Z4163,Z1275,Z1275⟩,(R u71 Z2002 71),Z2803⟩,⟨⟨(R u70 Z668 70),Z3929,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,Z2233,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z884,Z4002,Z884,Z884⟩,(R u32 Z1590 32),Z2401,Z3386⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3665,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1103 70),Z4104,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1880,(R Z2724 u61 61)⟩,⟨⟨Z500,Z3859,Z500,Z500⟩,(R Z1344 u59 59),(R u57 Z2070 57),Z2823⟩,⟨⟨Z709,Z3945,Z709,Z709⟩,Z1491,(R (R Z2272 u76 76) u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z926,(R Z4018 u76 76),Z926,Z926⟩,(R u1 Z1656 1),(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,(R Z4042 u115 115),Z1006,Z1006⟩,Z1730,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3727,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1155 71),Z4127,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1926 u46 46),Z2761⟩,⟨⟨Z599,Z3885,Z599,Z599⟩,(R u32 Z1388 32),(R (R Z2164 u105 105) u122 122),Z2899⟩,⟨⟨(R u1 Z798 1),Z3969,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1533 u96 96),Z2360,Z3317⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨Z1043,Z4060,Z1043,Z1043⟩,Z1773,(R u52 Z2650 52)⟩,⟨⟨Z421,Z3780,Z421,Z421⟩,⟨(R Z1213 u96 96),Z4151,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1968 7),Z2785⟩,⟨⟨(R Z630 u69 69),Z3912,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1429,(R u123 Z2202 123),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z856,Z3985,Z856,Z856⟩,Z1552,(R u48 Z2386 48),Z3352⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3620,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1074 6),Z4079,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1848 u116 116),(R u52 Z2666 52)⟩,⟨⟨(R Z469 u76 76),Z3824,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R Z1292 u58 58),Z4167,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2011,Z2807⟩,⟨⟨Z682,Z3933,Z682,Z682⟩,(R Z1478 u125 125),Z2237,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z894,Z4006,Z894,Z894⟩,(R (R u32 Z1609 32) u64 64),Z2421,Z3413⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3689,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1116 7),Z4109,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1886,Z2730⟩,⟨⟨(R Z524 u76 76),Z3863,(R Z524 u76 76),(R Z524 u76 76)⟩,(R Z1348 u59 59),(R u57 Z2078 57),Z2835⟩,⟨⟨(R u71 Z727 71),Z3949,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1496 32),Z2294,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z950 u115 115),(R Z4023 u76 76),(R Z950 u115 115),(R Z950 u115 115)⟩,(R u65 Z1673 65),(R u57 Z2490 57),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,Z4046,Z1019,Z1019⟩,Z1741,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3739,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u32 Z1165 32),Z4131,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R u70 Z1941 70),Z2766⟩,⟨⟨Z607,Z3897,Z607,Z607⟩,(R u32 Z1392 32),(R Z2169 u122 122),(R Z2907 u116 116)⟩,⟨⟨(R u1 Z808 1),Z3973,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1537 32),Z2365,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3578,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1053 u69 69),Z4065,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1799,(R u52 Z2654 52)⟩,⟨⟨Z433,Z3794,Z433,Z433⟩,⟨(R u57 Z1226 57),(R Z4155 u115 115),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1976 7),Z2790⟩,⟨⟨(R u6 Z638 6),Z3919,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1445,Z2225,Z3052⟩,⟨⟨Z868,Z3992,Z868,Z868⟩,Z1573,(R u48 Z2390 48),Z3373⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3633,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1086 70),(R Z4084 u115 115),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1852,Z2700⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,Z1307,(R u48 Z2025 48),Z2811⟩,⟨⟨(R u7 Z694 7),Z3937,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1482 32),(R u48 Z2242 48),Z3204⟩,⟨⟨Z903,Z4010,Z903,Z903⟩,(R (R u32 Z1613 32) u64 64),(R Z2430 u112 112),Z3420⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3701,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1126 7),Z4113,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z533,Z3873,Z533,Z533⟩,(R u32 Z1376 32),Z2086,Z2846⟩,⟨⟨Z735,Z3955,Z735,Z735⟩,Z1506,(R (R Z2300 u46 46) u61 61),(R u123 Z3254 123)⟩,⟨⟨(R u52 Z964 52),(R Z4028 u76 76),(R u52 Z964 52),(R u52 Z964 52)⟩,Z1695,(R u57 Z2499 57),Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z998,Z4033,Z998,Z998⟩,Z1715,Z2511⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3715,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1142 71),Z4119,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1905,Z2754⟩,⟨⟨Z552,Z3878,Z552,Z552⟩,(R u32 Z1381 32),(R Z2141 u58 58),(R u52 Z2865 52)⟩,⟨⟨(R u48 Z752 48),Z3960,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1517,Z2311,Z3292⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3550,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1031,Z4052,Z1031,Z1031⟩,Z1748,(R u52 Z2604 52)⟩,⟨⟨(R u1 Z382 1),Z3759,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u32 Z1178 32),Z4137,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1950 70),Z2776⟩,⟨⟨Z616,Z3905,Z616,Z616⟩,Z1405,Z2185,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z824 65),Z3978,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1543 32),(R Z2378 u112 112),Z3331⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨(R u6 Z1060 6),(R Z4071 u115 115),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1834,(R u52 Z2659 52)⟩,⟨⟨Z443,Z3806,Z443,Z443⟩,⟨(R u57 Z1235 57),Z4160,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1997 71),Z2796⟩,⟨⟨(R Z656 u46 46),Z3926,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1453 u61 61),(R u48 Z2230 48),Z3097⟩,⟨⟨Z878,Z3997,Z878,Z878⟩,(R Z1582 u96 96),Z2396,Z3382⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3651,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1097 70),Z4089,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1874 u5 5),Z2719⟩,⟨⟨Z493,Z3841,Z493,Z493⟩,(R (R Z1319 u89 89) u122 122),(R Z2059 u112 112),Z2819⟩,⟨⟨(R u7 Z703 7),Z3942,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,Z2257,Z3211⟩,⟨⟨Z919,(R Z4015 u76 76),Z919,Z919⟩,(R u1 Z1650 1),(R u48 Z2444 48),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1002 u116 116),Z4038,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1724,(R u52 Z2554 52)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3721,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1150 71),Z4123,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1918 6),Z2758⟩,⟨⟨Z584,Z3882,Z584,Z584⟩,Z1385,Z2156,(R Z2883 u64 64)⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z3966,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,(R Z1529 u96 96),(R Z2326 u125 125),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3566,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1037,(R Z4057 u115 115),Z1037,Z1037⟩,Z1763,(R Z2620 u59 59)⟩,⟨⟨(R u65 Z399 65),Z3773,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1196,Z4148,Z1196,Z1196⟩,(R u7 Z1962 7),Z2782⟩,⟨⟨Z625,Z3909,Z625,Z625⟩,(R (R Z1424 u76 76) u96 96),(R Z2194 u59 59),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z847,Z3982,Z847,Z847⟩,Z1547,(R u48 Z2383 48),Z3339⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3615,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u6 Z1069 6),Z4075,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1843,(R u52 Z2663 52)⟩,⟨⟨Z457,Z3816,Z457,Z457⟩,⟨Z1277,Z4164,Z1277,Z1277⟩,(R u71 Z2003 71),Z2804⟩,⟨⟨(R u70 Z676 70),Z3930,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,(R u48 Z2234 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z886,(R Z4003 u115 115),Z886,Z886⟩,(R u32 Z1593 32),Z2408,Z3388⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3666,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1105,Z4106,Z1105,Z1105⟩,Z1881,(R Z2725 u61 61)⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,(R Z1345 u59 59),(R u57 Z2072 57),Z2824⟩,⟨⟨(R u71 Z720 71),Z3946,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1492 32),(R (R Z2274 u76 76) u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z929,(R Z4020 u76 76),Z929,Z929⟩,(R u1 Z1659 1),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3522,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1008,Z4043,Z1008,Z1008⟩,Z1731,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3733,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1156 71),Z4128,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1935 70),Z2762⟩,⟨⟨(R Z601 u5 5),Z3886,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,(R (R Z2166 u105 105) u122 122),Z2900⟩,⟨⟨(R u1 Z802 1),Z3970,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,Z2361,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3572,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1045,Z4061,Z1045,Z1045⟩,Z1774,(R u52 Z2651 52)⟩,⟨⟨Z424,Z3786,Z424,Z424⟩,⟨(R u57 Z1220 57),Z4152,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1971 7),Z2786⟩,⟨⟨(R Z631 u69 69),Z3916,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1434,(R Z2218 u105 105),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z858,Z3986,Z858,Z858⟩,Z1553,(R u48 Z2387 48),Z3353⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3627,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1076 6),Z4080,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1849 u116 116),(R u52 Z2667 52)⟩,⟨⟨(R Z473 u76 76),Z3825,(R Z473 u76 76),(R Z473 u76 76)⟩,(R Z1293 u58 58),(R u48 Z2016 48),Z2808⟩,⟨⟨Z686,Z3934,Z686,Z686⟩,(R (R Z1479 u89 89) u125 125),Z2239,Z3198⟩,⟨⟨Z896,Z4007,Z896,Z896⟩,(R (R u32 Z1610 32) u64 64),Z2422,Z3415⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3690,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1118 7),Z4110,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1889,Z2736⟩,⟨⟨(R Z525 u76 76),Z3864,(R Z525 u76 76),(R Z525 u76 76)⟩,(R u123 Z1355 123),(R u57 Z2080 57),Z2836⟩,⟨⟨(R u71 Z729 71),Z3950,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1497 32),(R (R Z2297 u46 46) u61 61),(R u123 Z3243 123)⟩,⟨⟨Z951,(R Z4025 u76 76),Z951,Z951⟩,(R u65 Z1679 65),(R u57 Z2493 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3545,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1022,Z4047,Z1022,Z1022⟩,Z1742,(R u52 Z2595 52)⟩,⟨⟨(R u1 Z373 1),Z3754,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u32 Z1168 32),Z4133,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1944 70),Z2767⟩,⟨⟨Z609,Z3900,Z609,Z609⟩,(R u32 Z1393 32),Z2170,(R Z2908 u116 116)⟩,⟨⟨(R u1 Z809 1),Z3974,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1538 32),Z2372,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3579,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1054 u69 69),Z4066,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1800,(R u52 Z2655 52)⟩,⟨⟨Z434,Z3799,Z434,Z434⟩,⟨(R u57 Z1229 57),(R Z4156 u115 115),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1977 7),Z2791⟩,⟨⟨(R u6 Z641 6),Z3920,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1449,Z2226,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z872,Z3993,Z872,Z872⟩,Z1575,(R u48 Z2392 48),Z3375⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3641,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1089 70),Z4085,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1853,Z2703⟩,⟨⟨Z480,Z3835,Z480,Z480⟩,Z1309,(R u48 Z2028 48),Z2814⟩,⟨⟨(R u7 Z695 7),Z3938,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1483 32),Z2243,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z907,Z4011,Z907,Z907⟩,Z1640,(R Z2431 u112 112),Z3422⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3707,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1127 7),Z4114,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z537,Z3874,Z537,Z537⟩,Z1377,Z2117,Z2847⟩,⟨⟨(R u32 Z745 32),Z3956,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1512,(R (R Z2301 u46 46) u61 61),(R u123 Z3255 123)⟩,⟨⟨(R u52 Z967 52),(R Z4029 u76 76),(R u52 Z967 52),(R u52 Z967 52)⟩,Z1698,(R u57 Z2502 57),Z3481⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
