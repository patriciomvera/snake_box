import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16711876792) (lf 286725) (lf 286725)) (node (lf 3422855203) (lf 12214902838) (lf 3422855203) (lf 3422855203)) (lf 17248526497) (lf 51133398278219)) (node (node (lf 647215) (lf 3293453) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 12482723857) (lf 102816082665643) (lf 102816082665643)) (lf 127008023060679) (lf 123710025195735)) (node (node (lf 47830836387863) (lf 3359035) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638579221) (lf 116560715481146) (lf 31339638579221) (lf 31339638579221)) (lf 7315497029) (lf 15839568068)) (node (node (lf 120407194820755) (lf 3375457) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (lf 51132995624981) (lf 132507057873069))) (node (node (node (lf 1597603) (lf 1711436585126035516) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 15436128358) (lf 12148056227) (lf 12148056227)) (lf 6644359235) (lf 53332555816989)) (node (node (lf 1187977) (lf 3293463) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 15704342545) (lf 11611234469) (lf 11611234469)) (lf 57729259970569) (lf 1585320401457348640)) (node (node (lf 118209782210711) (lf 3227973) (lf 118209782210711) (lf 118209782210711)) (node (lf 103366442524820) (lf 128656283091016) (lf 103366442524820) (lf 103366442524820)) (lf 7449747535) (lf 13208337187768711561254)) (node (node (lf 10805813403) (lf 3178857) (lf 10805813403) (lf 10805813403)) (lf 68723570860085) (lf 990910679573102740) (lf 9298240007368015970476))) (node (node (node (lf 1122439) (lf 141304224686305) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 12080701492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 55531042086981) (lf 123709890977997)) (node (node (lf 10403094675) (lf 3506467) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 125354526933016) (lf 11879702699) (lf 11879702699)) (lf 972888033719779464) (lf 123709622460577)) (node (node (lf 10330428900450345598984) (lf 3244363) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105015642742935) (lf 126458199326806) (lf 105015642742935) (lf 105015642742935)) (lf 8781650092566125297862) (lf 1925227)) (node (node (lf 4228112411) (lf 3506547) (lf 4228112411) (lf 4228112411)) (lf 16980091053) (lf 118761685827734) (lf 131407411994831))) (node (node (node (lf 9887797121271134814212) (lf 3326211) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12416589989) (lf 15435874311) (lf 12416589989) (lf 12416589989)) (lf 8412670172896167501956) (lf 9298167940976408625308)) (node (node (lf 117108257235091) (lf 3391797) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450157) (lf 16107601972) (lf 1450157) (lf 1450157)) (lf 129207314784459) (lf 1876069)) (node (node (lf 7969822186296669536392) (lf 3539285) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107974297) (lf 136354475212896) (lf 101717107974297) (lf 101717107974297)) (lf 8855378520966094717072) (lf 15906726059)) (node (node (lf 1318945) (lf 3473789) (lf 1318945) (lf 1318945)) (lf 12819292335) (lf 136903762026697) (lf 1153054011731607728)))) (node (node (node (node (lf 286739) (lf 2072795) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 13422862408) (lf 6644129827) (lf 6644129827)) (lf 1153025970829459632) (lf 50033349713947)) (node (node (lf 1695889) (lf 3244303) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 14227767313) (lf 129205167022243) (lf 129205167022243)) (lf 127008023109831) (lf 123710025162911)) (node (node (lf 84022336846697872777953286) (lf 3522875) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538930286629) (lf 125356808634426) (lf 33538930286629) (lf 33538930286629)) (lf 14832738507) (lf 129757741613220)) (node (node (lf 981871590655615122) (lf 3514795) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576115755) (lf 1531274456545771540) (lf 139104127639757))) (node (node (node (lf 172037) (lf 141304224653533) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 1966213) (lf 125906229436579) (lf 125906229436579)) (lf 13624713411) (lf 68725718605901)) (node (node (lf 1204243) (lf 3490073) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 16643981329) (lf 15906250925) (lf 15906250925)) (lf 12101532526851584983048) (lf 123710025212113)) (node (node (lf 1253401) (lf 3211591) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 117661971955796) (lf 1499191) (lf 1499191)) (lf 6375989319) (lf 15973802182)) (node (node (lf 10805813397) (lf 3457387) (lf 10805813397) (lf 10805813397)) (lf 68723570810909) (lf 47834326425623) (lf 7449960551))) (node (node (node (lf 1122313) (lf 17249018097) (lf 1122313) (lf 1122313)) (node (lf 12282355879) (lf 12483354682) (lf 12282355879) (lf 12282355879)) (lf 112713432342723) (lf 139103053766869)) (node (node (lf 29138736029715) (lf 3227941) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 136349643374616) (lf 11745452199) (lf 11745452199)) (lf 58829174317131) (lf 9445746397716005126304)) (node (node (lf 101715094462613) (lf 3244369) (lf 101715094462613) (lf 101715094462613)) (node (lf 855785096552431766) (lf 138552827412566) (lf 855785096552431766) (lf 855785096552431766)) (lf 12396576851988690042896) (lf 59930565173323)) (node (node (lf 6375858207) (lf 3408249) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 119311441764553) (lf 141303419363565))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (node (lf 101166882275492) (lf 1966087) (lf 101166882275492) (lf 101166882275492)) (lf 47834058006599) (lf 53332690001999)) (node (node (lf 99516339658901) (lf 3522869) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 109963377180726) (lf 3691421747) (lf 3691421747)) (lf 981897982156300482) (lf 59930162520101)) (node (node (lf 32437673631771) (lf 3473751) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622839) (lf 16107995236) (lf 16711622839) (lf 16711622839)) (lf 5839167571) (lf 68726792478821)) (node (node (lf 10625756950164884652048) (lf 57349) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 860289795624386718) (lf 123709622395033) (lf 679987)))) (node (node (node (node (lf 1204357) (lf 1794235) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 14362386518) (lf 11476983971) (lf 11476983971)) (lf 1153024871049330848) (lf 12765561280206010400794)) (node (node (lf 1433759) (lf 3358995) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 14630469649) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1646665) (lf 1008928926440472734)) (node (node (lf 100615582834835) (lf 3162431) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464596172608782372) (lf 136351925076026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906513101) (lf 61029942616135)) (node (node (lf 4093878299) (lf 3457381) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051482) (lf 121510599237829) (lf 132507057823917))) (node (node (node (lf 1220741) (lf 901214) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 16912523388) (lf 125906229502117) (lf 125906229502117)) (lf 46734143692867) (lf 53332555767837)) (node (node (lf 5570207763) (lf 3244315) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 98966247473176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119310502125765) (lf 141302345490649)) (node (node (lf 18143619768329) (lf 3375433) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307680295) (lf 126458065109076) (lf 34638307680295) (lf 34638307680295)) (lf 14027448519) (lf 130857387475110)) (node (node (lf 14832345237) (lf 3211631) (lf 14832345237) (lf 14832345237)) (lf 12685107373) (lf 1540278906820018198) (lf 7449927759))) (node (node (node (lf 7379382255801213173892) (lf 3162371) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427555) (lf 14228185172) (lf 127005338427555) (lf 127005338427555)) (lf 125908377182403) (lf 123709890928797)) (node (node (lf 46731190542357) (lf 3227943) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 109963242962996) (lf 16040452263) (lf 16040452263)) (lf 12175256455500821782594) (lf 7181475939)) (node (node (lf 101715631349909) (lf 3227987) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279136309) (lf 128657491050586) (lf 66524279136309) (lf 66524279136309)) (lf 123709085573321) (lf 61030076801067)) (node (node (lf 14966595743) (lf 3506553) (lf 14966595743) (lf 14966595743)) (lf 4228341807) (lf 136904298930391) (lf 132507191877809))) (node (node (node (lf 253969) (lf 3178761) (lf 253969) (lf 253969)) (node (lf 101166882259080) (lf 16912449543) (lf 101166882259080) (lf 101166882259080)) (lf 56630687948871) (lf 6510338079)) (node (node (lf 6641530511650192507012) (lf 3473719) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959873587) (lf 123157516910646) (lf 3959873587) (lf 3959873587)) (lf 5436448843) (lf 57731139018789)) (node (node (lf 10404224882845128286226) (lf 3391835) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416622745) (lf 16108011622) (lf 12416622745) (lf 12416622745)) (lf 6107619411) (lf 68726792478765)) (node (node (lf 15100813471) (lf 1187845) (lf 15100813471) (lf 15100813471)) (lf 12819308705) (lf 8265118743802991411352) (lf 206716307046456)))) (node (node (node (node (lf 1335431) (lf 208915598770268) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 15033475168) (lf 55528894341157) (lf 55528894341157)) (lf 5570601027) (lf 1810525)) (node (node (lf 1187857) (lf 3277077) (lf 1187857) (lf 1187857)) (node (lf 7315234859) (lf 15301640209) (lf 7315234859) (lf 7315234859)) (lf 57729796874311) (lf 53332690051105)) (node (node (lf 118209782161559) (lf 3547567) (lf 118209782161559) (lf 118209782161559)) (node (lf 11363464596172608667668) (lf 119860189937736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8707854109071898132676) (lf 61029808136231)) (node (node (lf 6241394717) (lf 3424615) (lf 6241394717) (lf 6241394717)) (lf 855787295844155546) (lf 120960776315076) (lf 139104127590573))) (node (node (node (lf 73735) (lf 7382745150) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 1187975) (lf 56628540137507) (lf 56628540137507)) (lf 55531042021443) (lf 68725718556701)) (node (node (lf 3422773267) (lf 3277089) (lf 3422773267) (lf 3422773267)) (node (lf 7449468971) (lf 116558433779736) (lf 7449468971) (lf 7449468971)) (lf 119311039013061) (lf 123709890961617)) (node (node (lf 31338296188949) (lf 3490121) (lf 31338296188949) (lf 31338296188949)) (node (lf 11437260579666835947558) (lf 138552693194836) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040714443) (lf 66527500755017)) (node (node (lf 2214846487) (lf 3359091) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 119311441649815) (lf 132507192090831))) (node (node (node (lf 237573) (lf 3227907) (lf 237573) (lf 237573)) (node (lf 11879637157) (lf 14630838362) (lf 11879637157) (lf 11879637157)) (lf 125908377247941) (lf 139103053717661)) (node (node (lf 83418980732527781374738436) (lf 3244331) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 123157382692916) (lf 132503030849709) (lf 132503030849709)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 119307817394313) (lf 3391829) (lf 119307817394313) (lf 119307817394313)) (node (lf 1405189058262908952) (lf 125359358771296) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 132505178579145) (lf 13355929156955920744490)) (node (node (lf 12819095703) (lf 3375485) (lf 12819095703) (lf 12819095703)) (lf 11732412989545260630046) (lf 136903762043033) (lf 1153054011731837136))) (node (node (node (lf 385031) (lf 3178765) (lf 385031) (lf 385031)) (node (lf 58827831861283) (lf 12080021521) (lf 58827831861283) (lf 58827831861283)) (lf 118210990497987) (lf 6376087583)) (node (node (lf 1237015) (lf 3211577) (lf 1237015) (lf 1237015)) (node (lf 3959840787) (lf 16107618358) (lf 3959840787) (lf 3959840787)) (lf 5436448837) (lf 13134550210374361710628)) (node (node (lf 102814874558611) (lf 3342685) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515673) (lf 136355146301546) (lf 1515673) (lf 1515673)) (lf 6107586579) (lf 13429788191944845393964)) (node (node (lf 8264866511433774596240) (lf 10201636888) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685090977) (lf 9150593986187708924056) (lf 141303956054201))))) (node (node (node (node (node (lf 155655) (lf 140754200232120) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 12482723845) (lf 6644080675) (lf 6644080675)) (lf 12416589985) (lf 51133398278171)) (node (node (lf 9961593105864873607174) (lf 3326221) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 12483436602) (lf 102816082649251) (lf 102816082649251)) (lf 118211393151171) (lf 123710025195727)) (node (node (lf 47832447000599) (lf 3391803) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538661834789) (lf 117660227125306) (lf 33538661834789) (lf 33538661834789)) (lf 7315628109) (lf 15839568036)) (node (node (lf 120409073901723) (lf 3408225) (lf 120409073901723) (lf 120409073901723)) (lf 34638710399027) (lf 46734814781461) (lf 139104127639781))) (node (node (node (lf 873787397950718084) (lf 17249050861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281699) (lf 15704342533) (lf 15369281699) (lf 15369281699)) (lf 6644392003) (lf 51133398294605)) (node (node (lf 1319057) (lf 3375385) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 15704662122) (lf 15906218155) (lf 15906218155)) (lf 12101532530700077023300) (lf 12986944728738600452128)) (node (node (lf 6715326495144419672198) (lf 3260741) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101167217803412) (lf 16107765832) (lf 101167217803412) (lf 101167217803412)) (lf 5302214727) (lf 13208364209916567142438)) (node (node (lf 10537361557) (lf 3359083) (lf 10537361557) (lf 10537361557)) (lf 68723570860077) (lf 1761367) (lf 9298226494919463764140))) (node (node (node (lf 1237127) (lf 17249050865) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 12214255623) (lf 11745419427) (lf 11745419427)) (lf 97926090784102505085681668) (lf 139103322218715)) (node (node (lf 10403111059) (lf 3522851) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 126454038577176) (lf 11879702695) (lf 11879702695)) (lf 972891882211819656) (lf 9445746397716005191888)) (node (node (lf 10330428900450345582600) (lf 3342667) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 104465954168998) (lf 128657222615126) (lf 104465954168998) (lf 104465954168998)) (lf 1712209) (lf 61030211084387)) (node (node (lf 6375596059) (lf 3539315) (lf 6375596059) (lf 6375596059)) (lf 16980091037) (lf 999917878962077846) (lf 131407411994799))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 11879620745) (lf 15436144742) (lf 11879620745) (lf 11879620745)) (lf 1630279) (lf 1826911)) (node (node (lf 99516339626131) (lf 3424565) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686381) (lf 136351522422836) (lf 16174686381) (lf 16174686381)) (lf 120410416439491) (lf 59930430972003)) (node (node (lf 7969822190145161576584) (lf 3359063) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136901614297269) (lf 138553498501216) (lf 136901614297269) (lf 136901614297269)) (lf 8855446076609906966672) (lf 131407411765419)) (node (node (lf 53328528793625) (lf 3506557) (lf 53328528793625) (lf 53328528793625)) (lf 12819292319) (lf 119311307448473) (lf 1153054011597390000)))) (node (node (node (node (lf 548883) (lf 2072763) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 14227767301) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1153025970829459616) (lf 12765570287955625001034)) (node (node (lf 1302663) (lf 3260687) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 14228267092) (lf 837765199746654370) (lf 837765199746654370)) (lf 7896134315035445444742) (lf 122610245099727)) (node (node (lf 84023517438318590189256710) (lf 3178813) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538930286613) (lf 126456320278586) (lf 33538930286613) (lf 33538930286613)) (lf 15906480331) (lf 1892455)) (node (node (lf 1286173) (lf 3375461) (lf 1286173) (lf 1286173)) (lf 34638576115739) (lf 1531270608053633044) (lf 139104127639725))) (node (node (node (lf 303109) (lf 139104127525053) (lf 303109) (lf 303109)) (node (lf 12148121765) (lf 16643981317) (lf 12148121765) (lf 12148121765)) (lf 13624729795) (lf 68725718605853)) (node (node (lf 1543675923) (lf 3522841) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 16644186232) (lf 12684992677) (lf 12684992677)) (lf 12101532530700077023240) (lf 141302345490653)) (node (node (lf 18143619768341) (lf 3227975) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638441930791) (lf 119860995244116) (lf 34638441930791) (lf 34638441930791)) (lf 7449731143) (lf 15973802150)) (node (node (lf 12684894365) (lf 3178861) (lf 12684894365) (lf 12684894365)) (lf 11658617006051033448476) (lf 52232641372183) (lf 61030076833839))) (node (node (node (lf 9739988966106397196292) (lf 17249018081) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 13422362631) (lf 15503581351) (lf 15503581351)) (lf 117111478853827) (lf 121510733455517)) (node (node (lf 46730922074131) (lf 3309861) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 138548666662936) (lf 12819226795) (lf 12819226795)) (lf 58829979623499) (lf 9445746397715736690848)) (node (node (lf 119307280507029) (lf 3293521) (lf 119307280507029) (lf 119307280507029)) (node (lf 104465886920854) (lf 123159932829786) (lf 104465886920854) (lf 104465886920854)) (lf 12396644407632502292496) (lf 59930565173291)) (node (node (lf 10805829787) (lf 3424633) (lf 10805829787) (lf 10805829787)) (lf 34638576148527) (lf 136903762043093) (lf 132507192107217))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (node (lf 96768164659336) (lf 1966215) (lf 96768164659336) (lf 96768164659336)) (lf 56630151028807) (lf 6510338135)) (node (node (lf 117108525703317) (lf 3359031) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 116560447045686) (lf 3959857203) (lf 3959857203)) (lf 1053955576194228418) (lf 55531981545509)) (node (node (lf 50031738724379) (lf 3490135) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639129) (lf 136354743648356) (lf 12416639129) (lf 12416639129)) (lf 6107603027) (lf 59930565189709)) (node (node (lf 10805829789) (lf 1105925) (lf 10805829789) (lf 10805829789)) (lf 12819341489) (lf 136904298930329) (lf 203416228479026)))) (node (node (node (node (lf 1335429) (lf 138554170359994) (lf 1335429) (lf 1335429)) (node (lf 93469629776035) (lf 14630469637) (lf 93469629776035) (lf 93469629776035)) (lf 1597507) (lf 12765570287405265141786)) (node (node (lf 1695903) (lf 3178773) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 14630920282) (lf 1417261) (lf 1417261)) (lf 44535120453701) (lf 1004422578034032798)) (node (node (lf 118207768879251) (lf 3277119) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363464596172608782356) (lf 138550948364346) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738501) (lf 61029942616103)) (node (node (lf 6241361947) (lf 3506533) (lf 6241361947) (lf 6241361947)) (lf 11584825526706189451290) (lf 121510599237781) (lf 139104396091597))) (node (node (node (lf 1351813) (lf 901182) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 139271) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530236715075) (lf 68725987057741)) (node (node (lf 1812127763) (lf 3277083) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 100065759117336) (lf 1433647) (lf 1433647)) (lf 119311039013063) (lf 123710025179297)) (node (node (lf 31338296188951) (lf 3408201) (lf 31338296188951) (lf 31338296188951)) (node (lf 34638307680279) (lf 128657088397396) (lf 34638307680279) (lf 34638307680279)) (lf 14966989007) (lf 130857387475110)) (node (node (lf 14832607389) (lf 3285391) (lf 14832607389) (lf 14832607389)) (lf 12685107357) (lf 1540282755446259734) (lf 7449927727))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 14362001415) (lf 127005875298467) (lf 127005875298467)) (lf 117111747322053) (lf 139103322218701)) (node (node (lf 46732801155093) (lf 3309863) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 116560312827956) (lf 16040583343) (lf 16040583343)) (lf 12175328513094859710530) (lf 6778806339)) (node (node (lf 119307817394325) (lf 3277139) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524279136281) (lf 16107913306) (lf 66524279136281) (lf 66524279136281)) (lf 132505178595529) (lf 13355938164705535475786)) (node (node (lf 10671579287) (lf 3539321) (lf 10671579287) (lf 10671579287)) (lf 4228341791) (lf 123709622509721) (lf 141303419347153))) (node (node (node (lf 385041) (lf 3211529) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 16912539772) (lf 1400875) (lf 1400875)) (lf 98530627489893313900199942) (lf 6376087639)) (node (node (lf 7822122132367603810436) (lf 3506487) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405347) (lf 125356540198966) (lf 3691405347) (lf 3691405347)) (lf 5167996997) (lf 59930162274341)) (node (node (lf 10404368998033204142098) (lf 3440987) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622837) (lf 136354877866086) (lf 16711622837) (lf 16711622837)) (lf 5839151171) (lf 68726792429645)) (node (node (lf 10805813401) (lf 1089553) (lf 10805813401) (lf 10805813401)) (lf 12819243169) (lf 9150593986187843240088) (lf 25233924152)))) (node (node (node (node (lf 1597575) (lf 208915598770236) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 15301640197) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 6644342851) (lf 53332555817045)) (node (node (lf 139273) (lf 3211543) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 15302008932) (lf 4094009381) (lf 4094009381)) (lf 44535120453641) (lf 53332689952801)) (node (node (lf 100615985488019) (lf 3457347) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447573) (lf 123158724870216) (lf 103916265447573) (lf 103916265447573)) (lf 1695823) (lf 13208364209916567371846)) (node (node (lf 4093878293) (lf 3457383) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 120960776315028) (lf 9298240007368016167116))) (node (node (node (lf 188423) (lf 141304224751857) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 10200743943) (lf 56628540203047) (lf 56628540203047)) (lf 46734412161093) (lf 105180088500219139439820828)) (node (node (lf 5570256915) (lf 3293473) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 117657945423896) (lf 4228243495) (lf 4228243495)) (lf 972891882211819716) (lf 141302345474265)) (node (node (lf 10330320810210796666888) (lf 3539273) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11437260579666835947542) (lf 119861129461846) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14966972615) (lf 66527500738633)) (node (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (lf 12685058221) (lf 122609976533143) (lf 132507192090799))) (node (node (node (lf 630789) (lf 3260675) (lf 630789) (lf 630789)) (node (lf 12416508069) (lf 15033171975) (lf 12416508069) (lf 12416508069)) (lf 7822338331541218279556) (lf 8265136760400524181660)) (node (node (lf 83418980840616371454885892) (lf 3309867) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450159) (lf 125356405981236) (lf 1450159) (lf 1450159)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 6789122479188201341064) (lf 3424597) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1405189058262892568) (lf 126458870415456) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 132506252353741) (lf 13355938164155175485482)) (node (node (lf 14966579351) (lf 3391869) (lf 14966579351) (lf 14966579351)) (lf 12819325111) (lf 123709622493385) (lf 1153054011731837104))) (node (node (node (lf 647175) (lf 3195149) (lf 647175) (lf 647175)) (node (lf 10994520702001000833058) (lf 12080783412) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007083520195) (lf 6376054863)) (node (node (lf 30238247673875) (lf 3227961) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 136351656640566) (lf 1482805) (lf 1482805)) (lf 6241787981) (lf 13134568224772871192612)) (node (node (lf 120407060603027) (lf 3162463) (lf 120407060603027) (lf 120407060603027)) (node (lf 2039993) (lf 138554169589866) (lf 2039993) (lf 2039993)) (lf 102157552558725185994768402) (lf 132507057873125)) (node (node (lf 1335331) (lf 12080021509) (lf 1335331) (lf 1335331)) (lf 17248526521) (lf 1794139) (lf 17181909208))))) (node (node (node (node (node (lf 286727) (lf 140754200232120) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 12483338298) (lf 2886000675) (lf 2886000675)) (lf 17248428193) (lf 52232909905995)) (node (node (lf 1302673) (lf 3162383) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 13422362641) (lf 129204361715875) (lf 129204361715875)) (lf 127007486173379) (lf 123710025195679)) (node (node (lf 47832446984211) (lf 3440955) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538661834773) (lf 119859250413626) (lf 33538661834773) (lf 33538661834773)) (lf 14027432139) (lf 15369535652)) (node (node (lf 120409073868947) (lf 3440993) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399003) (lf 51132995510293) (lf 130307900350669))) (node (node (node (lf 1089541) (lf 16980484317) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 15704563818) (lf 99517413499043) (lf 99517413499043)) (lf 97322144410151951708749891) (lf 68725718605909)) (node (node (lf 1450129) (lf 3408153) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 1966097) (lf 11879686309) (lf 11879686309)) (lf 12101424440460528091144) (lf 1585320401457250336)) (node (node (lf 7895918115861830975622) (lf 3342661) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103366241058964) (lf 136352864600136) (lf 103366241058964) (lf 103366241058964)) (lf 6375989323) (lf 13208364209366475784230)) (node (node (lf 12684861595) (lf 3391851) (lf 12684861595) (lf 12684861595)) (lf 68723570860061) (lf 52232641470535) (lf 9298240007367613317292))) (node (node (node (lf 1368199) (lf 17249050849) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 12214919222) (lf 12282290339) (lf 12282290339)) (lf 97926681079912863791333380) (lf 123709890977949)) (node (node (lf 84672462880915) (lf 3178789) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819243183) (lf 128653061865496) (lf 12819243183) (lf 12819243183)) (lf 972891882211803272) (lf 8302034753247350751392)) (node (node (lf 88520954929301) (lf 3178833) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465954168982) (lf 16107880534) (lf 104465954168982) (lf 104465954168982)) (lf 53331750412361) (lf 61030211084363)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (lf 139100905971885) (lf 122060220711062) (lf 1080995317913600174))) (node (node (node (lf 1417361) (lf 3416479) (lf 1417361) (lf 1417361)) (node (lf 12416491657) (lf 15704342535) (lf 12416491657) (lf 12416491657)) (lf 47833655337027) (lf 53332690034775)) (node (node (lf 117108525670547) (lf 3473717) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686381) (lf 138550545711156) (lf 16174686381) (lf 16174686381)) (lf 129206509461699) (lf 57731139264549)) (node (node (lf 7969822190145161560200) (lf 3408215) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515703) (lf 126459138850916) (lf 1515703) (lf 1515703)) (lf 8855446076609906933904) (lf 1071986469458493610)) (node (node (lf 53328528777241) (lf 3539325) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309487) (lf 136903762026649) (lf 811091)))) (node (node (node (node (lf 548899) (lf 1925339) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 14228168788) (lf 11208532131) (lf 11208532131)) (lf 1153025970829394080) (lf 12765570287955625000986)) (node (node (lf 1433735) (lf 3293455) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 14362001425) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486430125394151096454) (lf 122610245099679)) (node (node (lf 84023517546408279781031942) (lf 3277117) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339638464533) (lf 128655343566906) (lf 31339638464533) (lf 31339638464533)) (lf 14027432133) (lf 61029942616163)) (node (node (lf 2214830107) (lf 3391845) (lf 2214830107) (lf 2214830107)) (lf 34638576050203) (lf 12544200348022960848916) (lf 139104396091621))) (node (node (node (lf 565253) (lf 1153060608667254972) (lf 565253) (lf 565253)) (node (lf 15369347237) (lf 16644087928) (lf 15369347237) (lf 15369347237)) (lf 111063963566275) (lf 53332555767885)) (node (node (lf 1812111379) (lf 3162395) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 16912449553) (lf 15906218149) (lf 15906218149)) (lf 12101532530700077006856) (lf 123710025212065)) (node (node (lf 13745439023113) (lf 3260743) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638441930775) (lf 123159530176596) (lf 34638441930775) (lf 34638441930775)) (lf 7449862223) (lf 130857387475110)) (node (node (lf 14832378013) (lf 3342701) (lf 14832378013) (lf 14832378013)) (lf 11658900734477227884572) (lf 1540282755446358086) (lf 7449960527))) (node (node (node (lf 9740205138888510980100) (lf 17248952545) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 13422878792) (lf 15503646887) (lf 15503646887)) (lf 125907571876035) (lf 123709890928845)) (node (node (lf 46732801122323) (lf 3162407) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 100067638165556) (lf 16040452267) (lf 16040452267)) (lf 58829979639883) (lf 9445746396616225063072)) (node (node (lf 119307817394327) (lf 3342673) (lf 119307817394327) (lf 119307817394327)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (lf 114912858317001) (lf 59930564976683)) (node (node (lf 10805829783) (lf 3449251) (lf 10805829783) (lf 10805829783)) (lf 34638576148511) (lf 119311441764505) (lf 132507192107185))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 101166211170440) (lf 16643981319) (lf 101166211170440) (lf 101166211170440)) (lf 56630687899719) (lf 53332690001951)) (node (node (lf 117110136316053) (lf 3408183) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187619) (lf 117659958689846) (lf 3557187619) (lf 3557187619)) (lf 1053962173398221003) (lf 59930430971973)) (node (node (lf 50031738740763) (lf 3539287) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 138553766936676) (lf 16711622839) (lf 16711622839)) (lf 5704933443) (lf 59930565189677)) (node (node (lf 10805829785) (lf 1089543) (lf 10805829785) (lf 10805829785)) (lf 12819341473) (lf 136903761928345) (lf 2039929)))) (node (node (node (node (lf 1597573) (lf 2072701) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 14630821978) (lf 1351717) (lf 1351717)) (lf 4765294659) (lf 14967087323)) (node (node (lf 1695919) (lf 3195157) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 15033171985) (lf 3020251173) (lf 3020251173)) (lf 57729259987013) (lf 1843297)) (node (node (lf 100615985504407) (lf 3309887) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363446580124630417428) (lf 116561655005256) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480325) (lf 61029808365639)) (node (node (lf 2214830101) (lf 3359079) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 119311307415701) (lf 139104396091565))) (node (node (node (lf 1613957) (lf 770110) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 1187847) (lf 1368103) (lf 1368103)) (lf 46734412128323) (lf 68725987057693)) (node (node (lf 3422740499) (lf 3178785) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 102264782405656) (lf 3154468903) (lf 3154468903)) (lf 114912455614601) (lf 123710025113761)) (node (node (lf 31337759301641) (lf 3424585) (lf 31337759301641) (lf 31337759301641)) (node (lf 30239992635415) (lf 16107864148) (lf 30239992635415) (lf 30239992635415)) (lf 16040730831) (lf 66527500755045)) (node (node (lf 8117414157133615939732) (lf 3309935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16980091067) (lf 12617996332616565440534) (lf 13503516619794991923246))) (node (node (node (lf 368657) (lf 3195139) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 14362402902) (lf 127005875364007) (lf 127005875364007)) (lf 125907840344261) (lf 139103322218653)) (node (node (lf 46732801187861) (lf 3162411) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328519692063703115) (lf 6778806307)) (node (node (lf 119307280490633) (lf 3342675) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279119897) (lf 136354072559706) (lf 66524279119897) (lf 66524279119897)) (lf 132506252353743) (lf 13355938164705535475754)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (lf 4228309039) (lf 136903762043081) (lf 141303419347121))) (node (node (node (lf 647185) (lf 3227913) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 10200743953) (lf 58827831877675) (lf 58827831877675)) (lf 98531217785703672605851654) (lf 52232909938719)) (node (node (lf 7822230220957683957892) (lf 3522871) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691405331) (lf 126456051843126) (lf 3691405331) (lf 3691405331)) (lf 6241755211) (lf 13134568226422340206660)) (node (node (lf 87421711769747) (lf 3490139) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622745) (lf 138553901154406) (lf 12416622745) (lf 12416622745)) (lf 5839151123) (lf 68726792429613)) (node (node (lf 15100813469) (lf 1187973) (lf 15100813469) (lf 15100813469)) (lf 17248542897) (lf 9150562459341049888920) (lf 206716307046456)))) (node (node (node (node (lf 1335443) (lf 208915598639164) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 15301910628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5033746499) (lf 53332555817037)) (node (node (lf 270353) (lf 3227927) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 15435874321) (lf 7315234853) (lf 7315234853)) (lf 57729796874309) (lf 53332555735073)) (node (node (lf 118208171532435) (lf 3178821) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996881045) (lf 125357748158536) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 13208364209916567371814)) (node (node (lf 6241361941) (lf 3506535) (lf 6241361941) (lf 6241361941)) (lf 33539064504365) (lf 118761551593620) (lf 9298240007368016167084))) (node (node (node (lf 319495) (lf 141304224751841) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 10201653272) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 55530505183301) (lf 105181121531399715726917660)) (node (node (lf 82814444134824463330082835) (lf 3424547) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 119856968712216) (lf 7449468967) (lf 7449468967)) (lf 7969930299079227113608) (lf 123709890961569)) (node (node (lf 10330428900450345598996) (lf 3162443) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11437233557518980268054) (lf 123159664394326) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040714439) (lf 1621353597059760200)) (node (node (lf 6375612447) (lf 3424627) (lf 6375612447) (lf 6375612447)) (lf 12685058205) (lf 122060287959238) (lf 132507192058063))) (node (node (node (lf 630813) (lf 3293443) (lf 630813) (lf 630813)) (node (lf 11208532105) (lf 15033491552) (lf 11208532105) (lf 11208532105)) (lf 8412634141899923931268) (lf 9298167940976811278492)) (node (node (lf 86321931657363) (lf 3326251) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686383) (lf 126455917625396) (lf 16174686383) (lf 16174686383)) (lf 120410282221763) (lf 7181459523)) (node (node (lf 7969714099905612644488) (lf 3473749) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416639157) (lf 128657893703776) (lf 12416639157) (lf 12416639157)) (lf 132506252353737) (lf 16040960235)) (node (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (lf 12819325103) (lf 136904298930389) (lf 1085498367919390896))) (node (node (node (lf 385055) (lf 3244301) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 12214255633) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393167559) (lf 6376054815)) (node (node (lf 47830433718291) (lf 3277113) (lf 47830433718291) (lf 47830433718291)) (node (lf 33538930286643) (lf 138550679928886) (lf 33538930286643) (lf 33538930286643)) (lf 7315529805) (lf 13134568226422339960868)) (node (node (lf 120409073885339) (lf 3318163) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622809) (lf 16644964472) (lf 16711622809) (lf 16711622809)) (lf 1744981) (lf 139104396091627)) (node (node (lf 2617548835) (lf 12080685108) (lf 2617548835) (lf 2617548835)) (lf 12685025441) (lf 52233044189259) (lf 17181909176))))) (node (node (node (node (node (lf 548871) (lf 2072811) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 13422362629) (lf 3422871587) (lf 3422871587)) (lf 855787295642878112) (lf 52232909905947)) (node (node (lf 1433745) (lf 3211535) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 13422960712) (lf 129205167055019) (lf 129205167055019)) (lf 127008023044291) (lf 123710025162959)) (node (node (lf 47832447049751) (lf 3506491) (lf 47832447049751) (lf 47832447049751)) (node (lf 29140480991253) (lf 123157785346106) (lf 29140480991253) (lf 29140480991253)) (lf 13758980293) (lf 129757741613220)) (node (node (lf 837756402579759250) (lf 3490145) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487963) (lf 1531274456545771588) (lf 130307900350637))) (node (node (node (lf 73733) (lf 16980353213) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 1966085) (lf 125905692565667) (lf 125905692565667)) (lf 13356277955) (lf 51133398294557)) (node (node (lf 1712273) (lf 3424537) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 1966225) (lf 12685025453) (lf 12685025453)) (lf 99135754491495030974873608) (lf 1585320401323032608)) (node (node (lf 7896026205551422750854) (lf 3162439) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846777897163456660) (lf 138551887888456) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 131407143297191)) (node (node (lf 14832345243) (lf 3441003) (lf 14832345243) (lf 14832345243)) (lf 68723570810925) (lf 52232641470487) (lf 1957999))) (node (node (node (lf 1630343) (lf 141303956250849) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 12482723847) (lf 15503515811) (lf 15503515811)) (lf 97926681115943859833552900) (lf 121510733455565)) (node (node (lf 1220629) (lf 3195173) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 16107372568) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 9445746397716005191840)) (node (node (lf 84122774184073) (lf 3211601) (lf 84122774184073) (lf 84122774184073)) (node (lf 101167352037526) (lf 136353804124246) (lf 101167352037526) (lf 101167352037526)) (lf 53331750395977) (lf 61030211084331)) (node (node (lf 6375596055) (lf 3375481) (lf 6375596055) (lf 6375596055)) (lf 9298010295745849426076) (lf 123709622509781) (lf 1076488969238724782))) (node (node (node (lf 1679505) (lf 3449251) (lf 1679505) (lf 1679505)) (node (lf 828759099600830600) (lf 15704580202) (lf 828759099600830600) (lf 828759099600830600)) (lf 56629748359235) (lf 6510338139)) (node (node (lf 117110136283283) (lf 3506485) (lf 117110136283283) (lf 117110136283283)) (node (lf 1974449) (lf 102266795671606) (lf 1974449) (lf 1974449)) (lf 129207314800843) (lf 59930162520133)) (node (node (lf 1269787) (lf 3424599) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 128658162139236) (lf 12416639129) (lf 12416639129)) (lf 8855446076609772716176) (lf 1941613)) (node (node (lf 10625473221738958618640) (lf 3383707) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911309471) (lf 136904298930377) (lf 811059)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925307) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 14362001413) (lf 11476967587) (lf 11476967587)) (lf 1153025970560958624) (lf 12765570287955624935450)) (node (node (lf 1695879) (lf 3326223) (lf 1695879) (lf 1695879)) (node (lf 1053944578930204834) (lf 14362484822) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8486466157489704943750) (lf 1008928926708908190)) (node (node (lf 87421443301523) (lf 3309885) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538661720085) (lf 16107651130) (lf 33538661720085) (lf 33538661720085)) (lf 14832771277) (lf 57731273482279)) (node (node (lf 1946378261) (lf 3424613) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051498) (lf 1531274456545656852) (lf 132507057823949))) (node (node (node (lf 1122437) (lf 7449862207) (lf 1122437) (lf 1122437)) (node (lf 15369412773) (lf 16912449541) (lf 15369412773) (lf 15369412773)) (lf 1613893) (lf 68725987057749)) (node (node (lf 3422724115) (lf 3195163) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 16912621692) (lf 15906349229) (lf 15906349229)) (lf 114912455614661) (lf 123710025179345)) (node (node (lf 31337759301653) (lf 3342663) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772698647) (lf 125358553464916) (lf 31339772698647) (lf 31339772698647)) (lf 14027448523) (lf 15503769766)) (node (node (lf 12684861589) (lf 3162479) (lf 12684861589) (lf 12684861589)) (lf 12685107381) (lf 1540282755446358038) (lf 7449960495))) (node (node (node (lf 13490135177) (lf 1157563659344281824) (lf 13490135177) (lf 13490135177)) (node (lf 100617059360931) (lf 14227767303) (lf 100617059360931) (lf 100617059360931)) (lf 117111747289283) (lf 139103322218709)) (node (node (lf 29139004497941) (lf 3211559) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 102266661453876) (lf 12819226791) (lf 12819226791)) (lf 58829979607107) (lf 6913040483)) (node (node (lf 88520954912905) (lf 3162451) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772813337) (lf 126458467762266) (lf 31339772813337) (lf 31339772813337)) (lf 132505178595533) (lf 61030076801099)) (node (node (lf 12819112095) (lf 3473785) (lf 12819112095) (lf 12819112095)) (lf 4228341815) (lf 123709622509769) (lf 141303419363537))) (node (node (node (lf 918828892453732484) (lf 3383707) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101166882275464) (lf 16644104312) (lf 101166882275464) (lf 101166882275464)) (lf 56630687883331) (lf 6510338127)) (node (node (lf 117110136348821) (lf 3424567) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 119858981978166) (lf 3557187603) (lf 3557187603)) (lf 1679437) (lf 59930430971941)) (node (node (lf 50031738707987) (lf 3359067) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515701) (lf 128658296356966) (lf 1515701) (lf 1515701)) (lf 5704933395) (lf 68726792478797)) (node (node (lf 123705863954585) (lf 139269) (lf 123705863954585) (lf 123705863954585)) (lf 17248542909) (lf 9150593986187843240136) (lf 25233924200)))) (node (node (node (node (lf 1204359) (lf 68726792364093) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 15033171973) (lf 55528894275619) (lf 55528894275619)) (lf 5033730115) (lf 999920078253801626)) (node (node (lf 927837191354318982) (lf 3227925) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 15033573472) (lf 4094009387) (lf 4094009387)) (lf 40136939708425) (lf 53332690051153)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464594523139899412) (lf 117661166649416) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906611405) (lf 61029808365607)) (node (node (lf 4093911069) (lf 3408231) (lf 4093911069) (lf 4093911069)) (lf 12819341499) (lf 121510330671253) (lf 139104127590605))) (node (node (node (lf 1105927) (lf 7382745150) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 1105937) (lf 56628003266595) (lf 56628003266595)) (lf 55530505150531) (lf 68725718556749)) (node (node (lf 5570224147) (lf 3244321) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 109961363914776) (lf 4228243499) (lf 4228243499)) (lf 119310502125705) (lf 141302345490593)) (node (node (lf 18143619751945) (lf 3457353) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 136353669906516) (lf 34638307581975) (lf 34638307581975)) (lf 13893198023) (lf 57731273498697)) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 122610110881991) (lf 132507192090855))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 14630469639) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125908377215173) (lf 139103053717709)) (node (node (lf 83417800140907063963435012) (lf 3195179) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 119858847760436) (lf 11879702701) (lf 11879702701)) (lf 113813212455107) (lf 7181492323)) (node (node (lf 119309428007061) (lf 3375445) (lf 119309428007061) (lf 119309428007061)) (node (lf 1405154423445291032) (lf 138553095848026) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 123709085556937) (lf 13355938164705535279146)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (lf 4228309023) (lf 119311441666201) (lf 132507057660081))) (node (node (node (lf 253959) (lf 3326217) (lf 253959) (lf 253959)) (node (lf 58827831894059) (lf 10201735192) (lf 58827831894059) (lf 58827831894059)) (lf 113812943986883) (lf 6376087631)) (node (node (lf 7822230220957885309060) (lf 3178809) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959840803) (lf 128655075131446) (lf 3959840803) (lf 3959840803)) (lf 7315497035) (lf 13134568226422340206628)) (node (node (lf 120407194837147) (lf 3277149) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 16108044394) (lf 16711622837) (lf 16711622837)) (lf 6107586627) (lf 13429720636300764741676)) (node (node (lf 15100813465) (lf 10200743941) (lf 15100813465) (lf 15100813465)) (lf 17248542881) (lf 9150593986187843141784) (lf 206716307046456)))) (node (node (node (node (lf 1597587) (lf 1711436585126035516) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 15435874309) (lf 11611185315) (lf 11611185315)) (lf 5570617411) (lf 68725987057755)) (node (node (lf 663569) (lf 3277079) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 15436226662) (lf 7315365933) (lf 7315365933)) (lf 44535120437257) (lf 1585320401457348688)) (node (node (lf 118209782145171) (lf 3195205) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366442524836) (lf 126457259802696) (lf 103366442524836) (lf 103366442524836)) (lf 6376005711) (lf 108202919607636519910162470)) (node (node (lf 6241624093) (lf 3539303) (lf 6241624093) (lf 6241624093)) (lf 33539064504349) (lf 120960574849172) (lf 8855504637150434525356))) (node (node (node (lf 581639) (lf 17249050873) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 12080021511) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55531042054213) (lf 123709890978005)) (node (node (lf 10134659219) (lf 3457315) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 123155503644696) (lf 7449600047) (lf 7449600047)) (lf 936859236700815496) (lf 123709890896033)) (node (node (lf 10330428896601853558792) (lf 3195211) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11437260579116744491030) (lf 125358687682646) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040845519) (lf 1621361843598311496)) (node (node (lf 2080595991) (lf 3473779) (lf 2080595991) (lf 2080595991)) (lf 16980091061) (lf 122060287959190) (lf 132507192058031))) (node (node (node (lf 630829) (lf 3318163) (lf 630829) (lf 630829)) (node (lf 12416508041) (lf 15301640199) (lf 12416508041) (lf 12416508041)) (lf 8412670172895966150788) (lf 9298154428528259072156)) (node (node (lf 99516071190675) (lf 3375413) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686383) (lf 128654940913716) (lf 16174686383) (lf 16174686383)) (lf 129206375243971) (lf 7181459491)) (node (node (lf 7969822190145161576596) (lf 3490133) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639157) (lf 16107962464) (lf 12416639157) (lf 12416639157)) (lf 8265082710607389065360) (lf 131407546245323)) (node (node (lf 8191210140627843104918) (lf 3441021) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819325087) (lf 123709622493337) (lf 9445818464107209818288))) (node (node (node (lf 647199) (lf 3260685) (lf 647199) (lf 647199)) (node (lf 10994736881380318609451) (lf 12215001142) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127007486189767) (lf 105784551419033653416149022)) (node (node (lf 30238650343447) (lf 3309881) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579237) (lf 109963645616186) (lf 31339638579237) (lf 31339638579237)) (lf 6241755205) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 3342687) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622809) (lf 16913399932) (lf 16711622809) (lf 16711622809)) (lf 51132995625029) (lf 132507057873101)) (node (node (lf 2885984291) (lf 12214255621) (lf 2885984291) (lf 2885984291)) (lf 17248526513) (lf 52233044189211) (lf 140754200232120))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6a34dc0f9181228ac34d8c2f13fe0d5462a88e119a730445018cc186ca33b2617cc0914560d54015802905d20c54470886513923024660469b981228ac34d89ff01f227ec63689f113d60f8c1f0809706ba0d1c1e4824d143e30bc654ccfd0fde2724432898d1066307c3d48a1b144e288c1178ca38ef61c0a617c3ef19c61fbc4e48865131a307c6174c6b8a3e334a474c8e9079231b2632c36f193d1a6e4fd8ca30d3525ee1b78c648d37009c0148c0914560d4c50780f901fe335c0a181e100b227bc3f989c9139e21944348959126e32a441988350a5a1a6c50b81e9116a214c4bd867f17fa31aa654c3c9079e280c1d7836f0815328e5078ca3195228ba68cc2db080d324601680291921345e1d7831e994727ec65180270052302451583530fe6274443588a9028607844e78869126e27244328959102a03e434a884f0d3620d41e483cf14060ebc673c36f05ce101a34dc02d0052009c331869b0d32163c50585bf0b8a17242318ce692ff25fc68ac08310c6223a689c3a1072134464ca89e712613026604810313fe301c60a4d098ae219943064cdf995e0d12604cc09180e337a66ec95913ba260a659c259063d304e66e89349813283c07c8c071a2a17442e58a17141632cc1e48d0912be21ac4738c0913fe0da46768c951826280a684c02d00523442604c7fd18120dcc17489fa9967174450b85cb14161754503802d0052009c6898cb30b1e25644328933106a198c34d8d090949344e0168029004e344a68acc071985344e0a188a510ca2564688c58f196718bc30d8cb3145d343e213848c9a1b1ec44184d0b85d20c52684c4630b89341e3c7806e9a0b33dc40e4d03988e2faa60fc02d0056307a680c4570e0133fe3c987e299fb27c401287390e6a338c5038a2714360eec1de83eb0aa601bc67dc78f0fc533163c98cc499f320d43358ca299ef2e4c4714cf59726256a679c6cf0e3533c62368cef8d9e1c82676c3db068933ae126872a99d31ecc4194ce7894a281a672c4810e51338e39a8c2e99c30b3c04b4cdf869a1ff266ec8671309336e4af881d10d6278a66cc6770f5a20e266bc8a910d627443f94cd58cde1a94669c521106133461b987fe999f27744704ccd8b9e16fa604c02b00523022665c7390fe9332634085be998f27744c64cc58f2a01ba661c37b0ffd33063f98a2a997f26244544ca39946285a65ec4270b3132ee3d487249973114c2cc4cb790ce272a456c9d5115932d641a852d106532ce4048a129963020c0b98887115f275c4574caf879232b633588349957135c2164ca99086289a653c3c9106932962d6852b1061328e4268a2699430efc1ae840a993f0b9c2074c9d805a00a464b4c9b849a287a64cc45900dd325e2b4858a992b0d8c1a24c93889e16623ccc79900dd3246317858e991f0dec3fe4c8d841e0a32645c66310613226173840c990f2074642c9c9190727744ed4c8190ca276c40e4c7f8ba231f642587fa98f7172c4004c79849a0d1a5fec02d00522ff263bc6890b7d31d62e587fa98e70dcc3fe4c718cce20d2637c6630b7d31b61ae834491d327bc4f48835106614b44744c6b9416171c634c5bf18cf198c41a4c19983223aa632c2e70821318e3d3872a98c3315c18848e98f66020a436c86d11d1317e1bd8c5d85ce09ba62dc7a71065316618a8c5791c231564328c5393921fca628c3c100dd313e1af8346989b162c625c86b12bd312637c8c478b1631164c889b712b9310e18a8c4192be30fe4c488e6987b27744ac4c3b86ee200261ccbbd11c930de36b87a90e3530d61b7822f04d130ce1b78c31875e30b2617cc2d1435309e3678c26985b08bc18f4c2b8e3630a65f689c6984f00b401586f9184b2f3c3fa4c238c3e2072610c46b0e35307e36786f8983b24dc4db89ce98370f241a54c1990de271c3f948d1938a234260bc83f182b0da43fe4c0998121ff2609cc1113f52406437890098230bac607c02b00520c52606c48117f5302e22b84c498130dcc18a89fa980f2124513493990d624e2602c373180721243fe4c0189021cba495c9c512552ffe36b87ea97e70d745f94bfd8ad6162a5fdc5c90b812fe649b8869139e1fd25fbc86f17eb271c3fa4bcd979a23825f9c3bf08212fc642387fa97df0bac1d0831097db279c4ca4beb887e1be25f4c6cf0ded2f9e1dd806e97cb15ac3f54be38b9616fa5f0c93d13aa24725efc7050e0614543c8806e97bb1c14381851508b52f4e29e8bd297b7091c3974bd98f7a025a5ebc6d10ed21d4a5eac9e713452f4e169809697a31b443ad4bcf931a2f364ee89c89797041c0828bc497932afc0698ad8978f26dc4cd4bc5847208ec5cccb99001d2f0e06385889783031c18a4bbf88721bd25dec86913212eee081833a977310fc2c34bb5976a258a5dbc86511c20c4a5dac86f12ad2eae007821917552ece2eb85c09763221c42bc06110ae21ea5d7c24b05a92146428800e975b003c5d5c06110a2275443c4ba9938e2e9e4f388ea974b22144ea894497471c845ad478b90c625323c4c78b0f1201ba5d0c3cf10652e7e24085bc973b10fc58d4b9b89c610b25ccc08310aa275c4434b97910e020a5cac8191727219c4ef4b919372279c4e34b8f86d6058a5c6c1190b812e2e2408b89849a1cba5c3c22106452e16117870497072df45b4873516e1) (ReplayFast.packedGroup 6 0x164e42f80a70146022404285fb1bea164c2e386930d9137d62fd80c71bd22aac37080a701460284044808500ce018c4fa8a8b01e615ac00f8c4708be2a1c2e78a8f0d2619cc36486190b12255c43789630b5a118c25f4de98ba237a45474df390822a9a4cacaa3132a2a9a62bcc570631311e6c7843f188d36f63b38dbc9be32a9c3ee8def8f4e37b633588309bd715a43178de30b1137a62f385dd150e2a2c2b4843f1bcf311c37d4de399ea207a24bc49715560dec6f14de590922a9a6f1c2151b652e4e5c9898e9baf0294050836d04e1125e24b88651392375a6f0c7350fdd377e23687209bbb0294050824d04cd376e1da8a829bb30d742084dd7842a02940508271069a1fca6eac43d0de9374e2b988509ba320243494dcf952e373631788189b9721044164dc98ed2206a6e3c5d70b9a2a1c6c78a8a9b8b15b42b78bac9b871b443b584410de9370647589e7114536f66de8aa69b7f28d44f88099019603445d64dbd814e029441d87e29b770bc43f54497842a0294050849715560dec1384db98baa172c543843f1515217e4048a92892f125c54f8215014a028442f826b046a09341388aa3069a29fc3f989c710de23ac47880f9131a2a9c368837914ee040c54789950dea1cec54384811b6f17143318dad90622ec63d38728932b029c05287670ed21f8c4218aae91e30d34478485f90be2a9a42ac9d710a923765d8808290bf085424b8a9f085e1bc405380a5014209ac1388235049a0d3453f87f7138e21bc475896310be2a5c4ca843f150e17a42e784bf14ee2a3c231856910c7040c2d8485f95461bcc4d286d1014e029442f88630f4e1f7441187e090c71d543a9883110662e8414a81ff056e09ec20b84f30cde199c46e84d110c6250a42fcaa30de6276c4d286d10dc227c405380a50132019c0328aaf0f46206440d86350fba13fc14d87a700c21d544198ba1110207fc15b827b10be236a4caca8b069a177c2e38a77151e040c478c33d05d236b224bc497154d1fe6174833a892f256410a8aa30da223c424b8db30ff22aac3f789c710de26543d480a501421c7411a826a9b6b1d6c3aa84f709a136ce05280a104e136c6437899510d536a61bb8270892f1c2c4ac80a7014a022404388f1092e1d9c3e387de992f033c18948f1842a029405087350e6e1bc41388aab150e0ddc2f085d50bda29ec5458a8f14ee1c7e0698c96892f263410a8aa30da2029405086f5085e36a4543843f15161c7c5558497069a099c11a88f10e3a265443789c70fdd23c63d48aa2892f2a8c3688215085e36a4543843f15161c7c55580a501421fd44e3886f132a125c133823510d71ea438e449795461b4410a842f1b522a1c21f8a8b0e3e2aac3fa89d110d622a44e3886f132a23ac21987a90e361c74236849708d62a3c2e68a7711e20d9453f4daf81f21712478cdab11e236b61b78a7a9b5728d44f8809901f603fc5e248f185d228d44f880990676050409f81bb01922f1238fc0a7014a02842e585e5151e29dc3f0826b04e211b43d38235069a0db41bb871f14fe29ec4cd82e9020621a4478833c9b531c2c05380a5014202240438a390fc209ac25f82710f4e08d4231834d0e3e265443789c70fea2aac1b685d504ae00842474da78fbe2a9a6d2c24d0695368e43c80609b431bc42c54d9f90862a9a6cec0a501460d341a8840707b629fa6cdc3550fe536663ee8aa69b2f360440e4b95972a272a6cac26f049a29fa6c9c5691b23034c2c44d8f8e7610fc37a4d8d909a2a9a6c5cc470de9214642988509b130f246c3c39b0819361623685ac9b07274462585889b03277c43389cb0fe535fe21f86f5188a161a6bec0830f6a22344be89b49af709d413c860d0c1605ac0b784cf09962eb25d9c119176535e66a68728927b275449e4d778852141c22f4d758d9e1b445b987b716f135ce18a8317069a0e6c2084cfb8ab633ea6b8c3651adf09341374c51878631426b6c5110a1a1c02128c7bf04a21caa6b5c365068535a60fa86550d8d34c62448d309acf145c03786550f4535963df87e09ac720243338b549ac316fc25985c49abf07340ec840c9abb14e429787e09ab7207c4ec886f134626e43a986050fd535661bc81f702c5355e2f486ca9aab0efc1904d5388fe1ca2654cca9062935462e685c09a9f1a1c3614d4d8f7e2f626a5c4810b81352632685989a8f2ff45054d4585ce10226a1cbcf0fdd35064e487ee9a7f088469ec24304d934ee12283469a7332dc3f74d37936e24da69ac6871a6711f42e14d318f7a1ca2697c02b005231661748c589a5b1d9c3804d2b81f231e2694c3cf1959349e51187691435349661e89c89a47257c690c7f110d6274268fc4631a3b08d43984d1b88ae167267ec95f0df621ac4c94cf9987a163a671c86f12c616b2603ca2b180e01644fb8cd386fe1ff2603cc07145532a617489fe993727344b34c55976a16b260fc9e712c530265f6898a8d37307c50f405981f23024515869b020627fc02c835513f60d3462a4c1f983e286a62ac9f113d6313c6368249049a0f241f18097143e33e4654491381060f6444589b3122523a6117870280b31a6c08189ff181228ac08080f90052009c3f989c913a2219443588e11152050c02c8cd313f5016602c89ef18da0d741e48347195a07a445a8853110a23a464d4c2f88da)) (q (ReplayFast.packedGroup 6 0x20cc1e4840c9c533a3c53f8615014e028c03180671c520d4c3308a770ba61b2a74bc0a7014a3a563b387e29d1f29fc5578e8f0fe6197430c89c913ba276c40c8e8d0ece2a9c05380a51d27350c5d04e4987923922748c1970d413a3e553806300ce38a442686609d1b20445414e8b901a2a8a744c0e706413a1e404865c91eb246447a4e858e6a1ce454d8a870b9239a2741c22f04cd3a06069858e9cff0d942084e7d803e121c09185c4905708d46b5482986f2101a32ec615014e028c03180671056197432d865f1be61b2a32ecaa70cba193c54b8a930cce20c43d388289cf711b473cc5ad0e3639de5e389689ceb029c0508a390112130c262844b091d259e40c89df139a259c2d64e7382ba29da738c0a7014a1d9c3b487dd0f6e2a8a735c2470e55197630a882b00c6019c735865c9cdf32143f84e698e7239a2736c39b190d39ae0538e6a9c0b38a47028a7e9cd7028c6c686ca9cd3302c5434e67908e2a9a732c22f14f5302e05380a11815398e0b28a769cbf1fbc72ecd250b0d38ce71a85ac987f199c418482b80c6019c41586bb1c662a3c2e3865f1cbe39724afc95f187e0c4a730c42f0b0d397e05380a5010e022440388250fc61f1272ec0a7014a20946d34e5b9c020cea719ca930ce638ca72cc6d10ded22264448082972b2e543f74e5788da16c2615cc2b0fdd38ce41586bb1c652fce1a9835514fe2fcc53d482b9526018c033882b0cb9395624c869e9ca715c43328dc6905720ac54b4e518106222c4d988b903cd20ae333882a9c9f1e9c3ef482b9b3e20aa726c3c9080d2fde5fb88ea930f26244c34e4b897a2a1a724c0f90675391e2b88dc69c8b38d43504e4387362072720c3a1103938fe6b88a9e9c7b03e40624e3b8e721fba432c8651c73276c40c4e379b02206271acc1f1301185630a86631c6738bc5534e3190321e9c3b387de9c5f029c0528cfc8293021451c8149017e048a30ac089010a1852716c3c91c570e6c2034e29814602841a6835106a629ec53b85cd01da0592713c7f31555185635586149bf3029c050873b1bf138962e583689c470f6c54146158c2a1a3a710c6a1103a387e641898286d30da44004e1d8dae1c6a70cc0c71c31386e08c8d509c3310bc2ce4e17845e09c2414c0a7014a1f8441487dc9c2b17544004e1381a60c52477c9cd11dd26664e689989c231df4553482b814e02940518aa70fc61f8441587a7081a383e1e488389c1b04645c74e0b81a6360c3fa4e05814602841a683551c0938264058a829c0f02940518087010a2fcc1f4840c9c0b29dc08c816297e702940518bf29c0706543504e0192d626244794dff92ca27744dd4dfd8ad211b421f85ad176a161a62acc551b7137e62628a869be3307c4e34de98f1a2a9a6e3c1030b5d3486690896a9b7b255c081886f90de258c2d7486990d20c4a6a1c7a70fb933f63f08c478f4e20c24d1c39b062126562b4858693230294050836d1add21a660f88de90bf2a9c429c37b1805164e24b8aa30da2031c2c98a7710be2abc4ca8a8b10a617642f68a8f150e15a421f858b12ba21a44c88dbd0df5214e55184970b2629dc4ca8a8b018e1b445558853152e174c2f48a8f150e15a439d843f1a05214e5558aa3092e164c53b899515161b444298a8f0bae2a1c4acc73b1a862faa429c69515562a8c24b859314ee26542d185ef09222a8c24b859314ee26545458569018e055c37080a7014a028451c806513ea214c39a8db3153e09bc106824d046629fc33580df004611ec25f842f0b16255c4ac886f10ca258c4e485af195a0cb43f94853951615a43688a3513e202643f789c7139221bc432896312b226346dc858b0dee370c31884390eda018443c8853124e19ac41885ad0f5a1ea423a4995818e217c55786d1014e02942f285cd0bbe178c5558a8f152e2a1c39d87ef139221944c686f70ece2a9c33588310f4e219e42187de90bf1b443b4885f151617942f18aab150e1cec6fa485f90be2aac4338a970ba617a45478a870ad2311a433c62f1032277c433895b131e36e46e38a8e90bf37a442f85ed152e2a3c543862f087e33f46dc4593818e125c370806700ca26542c98aaf0f46268c5558aa30da2125c42f8a8f1bd22a5c05380a51be136e62b4858890bf37a454b85cb1b722a2c37d862f10bd37de0f186a493472abc03380650dc21e8c55186d11bea1b444f880a7014a026439a8aa7153e1f743d38d950fe6271c4e4886f10ca268c4c689db17ae1d5441886fb1b92206420b84f3052e17f4292819f00c2134449e88789b2b0294050834d06a636526facd430ded2e463f58b910fe9164e04c80a5014e27c451a8aa3092e031c4ca8d9f154e1b440948593152e2024549866710162a0c6fa8a8b0b2a022403384ed1bf2262c4c6886f10ca258c4dc89c91bfa2a3c2e58df70fde2aaa6feca3913ea15c42d687eb1b76118c1758a7f085a29ec0738023014e029404480870fc21f1c6fdc2530e5d37e604c80a5014e27c451a8aa3092e2a5c333880b150637d454586d10112021c37b87e10f4e1f1c6fb8a8f0ae237e443789a313721d543f58389107137e66fb8129138e37e46478aaa9bf3029c05280a10fda17dc3f984bf069a1c9c1374df78b961724555873b150d37d6368856b0c3616244ab886f12de268c6bd87550f4e1f8242fcc450b1d) (ReplayFast.packedGroup 6 0x276c4708f231e4f3bd42044f2584721b6c38e4f23951628341cd83b507660ec41888b3900de085422a881b0ece1c225e0c5570d89200e6ae8aeb16522a2c5068bc115723c7c4018b3706a61fc459a89c905ce277420489db1e430e6c1da83b307622ce403785591d2a206a401c5d510053c7e59a884d1e3b2cb478cc811101e2cac5998f178cce36c63d48830974b15245d2808297832cbc5e08b29141a013c78b85d7009e058c0f6816103523574575870b14a210142008801166e09bc1388235041a095c10a82c91b620d4456980df073220440c44db18d9e1fc476789c908c62774260898d085e1be25e0cd5d15d62ca407c8db118622b4c1748e15166e2f041a887f11392271c4ee89e711c223ac19e82351dea10241348f1587363c4e10a83109783385459b8d5d15d630c456982e901f22f0455c834f0fe227244e389d113ba279c4c488e111d622a419e82351de62cd4173826f080e01240f08140978330c456985d7009e200459b83510fe20ba44e489c713ba279c47088eb067a08d4137826d080a08545e081649de70e6c1ff8f129b6335745758a8b165e1b3c7798b371b623c6455c83530fe227244ee89db10162ce459a82e71e2a10240e6839b0766206c0fc87671e3715743f14f199b6228340278f17966a0b9c204827104de0ebc1d8820d046536c66ae8aeb165e3bcc59b86cf01f229445458a0d1b622ae41a987f113a226244548b3505ce213478a81e1039a10040fc8141024601a40d48049003a0c8411982709e2b0b9c6ae8aeb0fe2273c4db899b1392277447089db1df2101c3d3839b075e1c744198ad3046a0cc4789c311042a09a2788c6630b7936c65978d5d0d9e1c2c5948a51141a175c0278113166a0b9c138826f042a08d4106802304ae11e416482d10982130c2178d770fa61be43b2898b1b622cca787c23504cd3bce7798b289e1b15740fa8ef69e17072c0d081f89e1307843524f039e061c6a6aec3651aba2cdc783ceeb0ff93c061cd881a9deb0b9c59a4ef38baa3bac4014e39890616f26aec365068609345988d5d162a1ce43f789cf136e266c1b28343046a09345988f010e3a1b5c77e4d5d9de62ca45288a8b06ca0d0c1248ced0242025c5068245023e008c2418119157209345988f07166a1cd41738553165e3bd42268ad3085a12ec6cd85391aba138c2e789c90fba210c5958b2d13ba1d9c59c861f1c713c1e1b28343049a2cc45068a51048a3bcc5948a8b049233b40908097023e008c2418f07046a1fbc4e789b713363c0438e4f078d9e1b5c5978b33089a1396272842c9e030d9478083429e0b15c45954f038fca16c2779c36506863bcc780c24d1dff2cc43d48efd901e2cca77dc84d0aba1f8277cca8b141a103c203884307360ecc1d88b39103601bc3b385590fb93bde3ce87e29deb0d946184ef3906219cc778c81116553bbe22a87009ddb08d407c83489a0f0d341a88ad3075e101a3cec7911a0d1e6e3cd806d0f39249e4ea89269dd7212459a4ee9849a0d0a773c2f1079e0e42772c25306953b8e03580690f3d3b8639c846d0fde37c42d94e9193be261431a8e9110393b7e1eb867d10693b7624585311db714f43ee4ed987ce2f4a76bc399101e0b341464ed5979a0c42769c6590cae01ba768c6530caa01ba767c7350fe230a43904ecd86460c7c0d780f29d970f8c08a834497bb2f7401a87049d9314442af4d7f8d9e35fa763c9bb0fd53b16249869e9d8710fc58c4ec184461c0a670c04519c13afe01880350b393af62b58bb89d5b10fc7564ebb85d60ba45734eb98b96166a5f2c43f17ca1bd45de89be9d6f07642e24dff8d9e1b445b74dbb9b7637fc6e34eb593aa2212759c42909d53aa638d8c090de937e63f58dff0b59256e01880350b3d019e54f8e87155e37945558a9b1c52197430c8067152e18fc54585691d521cec5538a871ce220644ef89cd12b6272c2c387f3085e36546fc85e914ed3aa63f789c913ba276c40c8e71154d019e7438aaf1bca2aac54f8a9b1c52168c04c806313e2019c30c86950cd6198475487ef1392272c4ee89cd13b6261440e88190d3e1a846f68cad032e0a7c3b4877318d60afc03087b510f226be4ea89ae9d532abc55580a5014602840428a390e762a9c5438e711032277c6b889cd14fe272c3f9834d06a629dc2f18ea89d57118c7554eb18106042444589b3113d3abe17583109d5b161c62286f89d5703e42d84ea982c6059405f81269d4f1ea46f64ea58ed22062751c76710313a8611a87209c97029c050846308da392a74ec5e118153a6e4e6895a9c5f311437a4de59d3637947438e2f154d263e4e6898e9c5f1ff45578e290cba186474b8e2f152e18fc2f58a8b14ee15a440c89df139a256c2c480d306e629ea717ce290cd638ba714c65d101238a2453c9cd114d38a674e8e2915562a3c03180670b9617443304e9d9c522aac74dcaa71d0b21243fd4935939a24d2714ca8f014a028403180671d0e38a474d87ef1d3a19847428e3e9d3f17245cf4e9d8c2a029c05280a30142363436585cf150e1ce471f4e9b955e38a430c89c913ba276c40e839b10321d9c55380a7014a028c74d8a831c8229ec1ae84070792350c4194e9b90221972747c80d0f8d38a65578aa70c323a3c71487f31d33029c05280a3139227744ed8819103a1d9c1cd87df0f4e))) (q (q (ReplayFast.packedGroup 6 0xb9c204840f07360ebc1da83b3076207845698b3900de0ba41a8812d0622206c277829d1ea63d6c4198cd51e99387675a8082926f0a8c146491f88da3c0a43cc46d1c391c666ae8aeb0f162cdc3988b15166a0b9c421884d16722cb448f834d06f20dbc55c8ad30d3b1a74290c7ef139227744ed8f5b05d2272c4e68f53138e279c4758985139e26dc49b88e11512282c5278521106620c41ea866f0106221c4eb887b118e3d747af881d074e018427e85010d4e12b40988137067a0c540fe821c8a430ba43f789cb139a3d4c4e389e711d626144e789b7126e27244ee88e113b62cd409687190cde1484295869f0956205c09b83128e330ba47aa87a70ece3d6c59a8a891416293c0418887111a275c4be887b136a3d7c40e83a70fba01842a185010ede1a7c25187b5105e1c6419c469d8fde3d4c4e489dd13b62a245058a4f1eae21e44ea88850d3a20cc41883d50cde020a34eca0b15121fbc4e489dd13b63d5c43c89d5110a20641748f53138e279c47589cf136e24dc52787a7025a3d5434e80830f6214ac59884ab02623ca4395491f966a2134596891f1e813d7e319881700c23bc614e8310923f3574575878b166e2cd44268b2d10862ce43988b150fde3d4c4e389e711d6273c4db89371392277447089db05ce2a245058a4f1de22b4c17483511eaa3d6c09681e1080e0e6c40d881d06260c44319869d053a018443c887f13aa26cc44288b90106079c2958137095504b63f789c913ba276c7ad89c713ce23ac17483511eaa1e9c4e589cd1ea626144e789b7126e23845448a0b149e33540418887110a275c4ea887b123e21c47ab87671eba1f742a186a50d4e20bc3198817088e0cec189812d0095111e25584ad082a111a7aec7730eea01827adc6351eb30ea440e4f57903620641d483a70c6601827aac2bf057a0ce27a9c3d71ea319c441a4ef198622cbc77887691df93bc659688190c3e3bc27a7c0cf07520c4a7a6c3d511b93c4e78987089e9706741894f498fd20cf2440c06112fa22027a3c6731e8b15c42d64f438fca1bd279fc61f16553cf63ed85110fc13c7e6188ad297b30ba4081834f067a38042d94963990625923c5c37b1e0d1cc66ae8aeb1512282c52784910f160d341bd837906de2cdc55c8ad305d21cc408187f5138e27444f3898911d6258c454833b07aa0f5c4c68dc70ae23bc24c6c66b0cf6020c44588851366275445c8871009a04fc0a080cf03d11cc63c5834d06f62cdc3988b29131a3c7c5988b3505ce294454587f1139227744ed8f21081a2f64791cf4116592f662ae8efb03e235945ec4f1f965226346ae8aeb0f160d341bd8b3706f20dbc5698731166a0b9c55c82e909221fd44e789b713363c944e889891152271c4f388eb139227744dd89db1512282c5278f21081a078440788331e3e2ccc19b86d717fe3c8c20f871a9e432a2c5068f209e7707d4206498d9aba2bac3c5837b166e0dbc569873105d21e9c79e87a709222a2450587a916662cd41738efb0fb62cb43b3877b0efa2cbc3f78b390d9e27244ee898d13b626ec79d87ea9e47050409e804d019221cc42ac855001d3c7e19e872301f2118c79147318f160d341bd8b371aba2bac1b78ad30fe2271c4f3896311d60ba41bc8ab91e7e040c19e833b0e623c7c4268b348e6308d408187a7105e16cc23187190e613cfe5948b35109a2cb479f8f41987e3bc279fc7a71e323cf66728b309e77206c40c86f507520e9c319841900c2110c43e8921938a2482798c39b018e0c4a78ac4091e2a09c2787c9d7123d200e2f688048f173bd46ae8aeb10063cec55c81030f161024207839b075e078456982e9069e1ff459b87f51392271c4e889dd13ce262447088eb11520c4419e8f31042a3c3a79dcef5009e1e2c6ae8aeb08120e6c1d78ad305d23cac59b83510fde27244ee88e1062208541384f398f4e20bc2d984630e593cde10782329e6b013c0ad478b9dea1e2a799c4630e513bce30f88188e631cc4598478b9aba2bac401878b07360ebc2008ad305d23bac59b8d070fde27244e389dd13ce238447583111de6085411a8271067a013c0818ab8911f085411a82688f173574575880309222a24527840703c23bac59b87ef139627344c28b351086213459c8b2d1bda19ac66a8edf195a0afc35286a1010618cc447878b0a913cc6024804f1572040c1a981409e5f013c2624f2d93ba276c40d4f2b8bda200278fcded1659200e6ae8aeb1652200c59884811e3e30c470a872f0e522b4c59b82350f4e0ba41a887f1138e279c475833d01f23c8e64585c49e3f2ca44018b3109022a2c7918f1f0b8217142eb85cf1dea102420783b303a207e278fcb291e462a2c5288803166235745068ef5090210242078f1f075e0ecc1d881cd024607e400e85cf046616f413486870496025a791cef51e453ca611a833c9e472cbc5948803166235745758a5115163c7c55c8f231c2a2cdc1a9880b0fe22ce44e489dd13b62cd46bc839b0802372477c87b7166535e624084071af207442e24f2395162944594880316623c7c55c8d5d15d6120470a8b3706a6202c3f88b39139227744ed8b351e463be420387b7073637245994f23839a35e278fc4810bae013c13784c3049617042de81170a66025a401cb291aba2bac4018c311c2a2b4c59b82e906a23c7c3f889c913ba) (ReplayFast.packedGroup 6 0x23ac3f04eeb89121cca5ffc6c90d8607dc2fa49bb93ba26ec5ff4e3383ea10426aec12d07923bfc4194d3983e61042618c53f0a661f824edc7db0a6a1f8a4d2c12d166a213459689a5151629441ef83dd012e0f246988cad1651272e39d8d3891c327344e58de0910f013c2614731869e2eea096cef502591c66213872e825b1c6458a8eeb1662221c0968d5d15d629445458a0d13b63bdc59b873b166a2cbc3de8d4d18621cc41b78ad305d21fcc4e489dd11c238cc1cd83b307620c443ce806f042a1f8c28687089c672a2c506840d03d607c43ce87e31ada157a398c8870e322c547758b311dee2cd45458a511a9a276c398840f03e207440e681ed1c6617e42df4ef793b6323a775c12d0e7226a659a8853166d1c6677a8718915326dc4d4471991520ebc56987191aba2bac6478b3706a22cd46c08f209a0f12042e784ba931b14843f948a99dea3bdc38c8c8f131a0dbc569837915720d3444387311aba2bac2068b3514a22a2c6a68d5f03a222a424085c4931b3c9c38ccef7110e35745758a8b141a1c641cd83b5076610041d883ff167201bc7758b371a0e26345978455166a1f243804d7984ba12fa4c6cb37166a1edc5998d811b911c6677b870b0922221c398812d1aba2bac7758b37166a210c42687b716722cb4599898d106620c41ea866f0e3126365458a511dee221c6a682e70e62101c0e68d791c6522a659b84911512282c5278b2902061fcc4e88831131219f4454898d1dfb0f544194ef9809e059277bc12d151628345988ef91dfa0ecc1d8806f191e2cdc59a873505ce156477b8b2e9dfb3be4598812d1516283477e8b37166a1cd41738b2f081a3c3478e4efd86f63c9a77ccd5d15d62cc4443812d151628347758b37166a1cd43e48b2f18623be41cd83af07660ec4569806f05d21154384821518c13be6598812d1dd62cdc39a8b2f110e2cd43e48a51151628343808703089a11541168223004601bc0bc8ed6975f08b413848878e6204b45458a0d13b6221c58a8baf1662323c59b873b166a2cbc17387db0fc21e741d9840d03ea38cc6988ec8975f04b45458a0d0e721cdc59a8b37165e0b9c3ed837b0f3a0ecc204488793b61cc40968a8b141a20445958c8f166e221c1d983b100de2ebc6728b291d6b19cc4184baf966a0b9c5d748879dea357457588111656276c204837906de2ae45698eb519ca1cac3948b29046a118c4434eb596622cd477d8f1c9c672cb46f68b2898630d341a88f1e91c727344714baf951628345988b350e6a1564597879d0fb9276e3988b35109a3c8a4d2cb35109a2cb478c8b30910b27744d247319dea1cc43d38a8b141a22141d983b100de3cf459a48858e621e9c0968a8b141a1024206837b166e221458a87390e762cc459a8b2f1e7a1f6c3f0879d03ea157c475c5310e512216398840906de2b4c1bc8ab906f62cdc3d3812d1aba2bac44288110e561ca4595823508c6120459488878ce62f62442c7a716622cd43d487350fb62ccc3bd8b2e8e631e9c0968d5d15d62a2c5068b3505ce212459b873107360ebc1d983fb08020ec45698d0700de0ba44428b150e762cbc3f9879d13921f744ee850d11c23c4a442cb370f4e360477c4731966a210c59c8849166e3574575884d165a2a245058a4f0e620d341b787f315a627244e382e913ba279c4ed88eb1ea63d5477e887b9eb61eb4041888713ae21ec4428f568e6304b459a8849166e1cc439d8b2f109a2cb439c88431672357457582e71512282c52784071862078456982e906a21fcc4e489cb138e27744e689e713b626144758f5b1ea633547aa8083110e22344eb897d10f626d47ab87b5110b1dc43b780608e6335745758b35109a2cb44218b3910922cdc17387a7025a2c54408880f16562ccc333861f0f521ebc3d68b310e321ca420384630902078459486a10ae238ca38cca891416293c1a6836f15a61fcc4e489dd13b63d4c0418887110a275c4ea887b13423d5c3b4873c8d3b1134216460588aa1c22290cf2d13910fe62b88b28825b14840968b3505ce1e2c59b8731162a3ad41bc8ab906de2b4c6ae8aeb1b3627244ee89db069a1c645458a0d1062198c34e8b2d0c0a0e6c1d983f90762207403786191337156c36446059aba2bac3988b150f162cdc75a834d06f22ae41b78ad3166a0b9c096869d165a366c41983d7106227444c488a9139e26dc4cd89c913ba26ec4d282e90e3229445458a0d081a07840fa81f11e522ebc3ed8b310f3a3c54597881116662f5c595860517fd3ca61748a511512282c5278a8b1e522ccc6a68b310dae2ffc38e871b083e0cdc2358bc5019204f2794c7bb0f72025a34ec69d166904b6096852190162ce2096c7a7166a0b9c3c58b370e622c5475a837915720dbc5698d5d15d6366c4e489dd13b60d3438c8a8b141a04b41cd83b30762206c03787670a421f7c2ad8b2c825b1e9c59a82e71d6a0dbc56987190f162cdc3988b151aba2bac5288a8b141a10340f0812d165a07d40f88eff175f1f8479e87db0aaa01bc04b82a3175d3c563bf878100dd3ad638c8d5d15d61e2c59b873114a22a2c5068eb5165a2cd41738409081e0ebc0fb8ad300a20ba41a887f1139227744708f149e07067440e4eb58f162cdc38c8d5d15d61cc458a8a891416293c5458a0d0fde27244e589dd139a276c4708985166a)) (q (ReplayFast.packedGroup 6 0x15b421a85869e330cec7aa8f1902153f46635869e9f9f124c3524fcd887e1bf27e5c6d116853f2621f858e9f3f28447cf89f89f8f1e345344fc58ada1b7448d4fc38ad216ba7e0c56912353efe175839f01aa0c4a0e8c1d108193ef600d801700893eee3aa84f70eb53d7e36887af1ebd32c615c8cb0976712045d94fb9887e2b427dbc9450a913ed63d38c8a9f67360c3f94fb18db21b6c5cc4faf8f5e20ca7d6c6231dfd3eae3db87289f5310bc2c54fa78c6218b442b4fa5862a160e3f285830df130e661c83149887034c6218d909f4715b42b788509f4318b42a34f9f8bb21ffa7cec56b0c362ee27cdc11902bd3e662bc88589f2f1de403089ac9f2b0f4c41a4f93953a298446e4e19998e333c37c8e1906293e462e68f8f823216fa7c6c6dd1f1715dc4b54f898b9a16627c3c61d0a8f151c34f4f85842a1c0a7c1ce9f181a339429f81db0d1d3e066b6855e9eff0d9c7bec11906893dee2bc857702da2e627bcc39b1059338e67189c69eef24144b98d7b071d3dd62c583151ee710bc10a87049ee3034c30d85889edf11b45914f6d879e0cea7b5c53d09153da66e38af89ecf201c5bb4f6581d616827b1c45108593d86298855e9ebf1bdc5cb876b10ad3d761e983d111b93d5e368896a9e9b036442d88989e8305bc5d64f37912e21f2796c52b1af93ca64da87b49e4f027c04e86a495272a4c00d8017003225d2791c445001e249278ec4210a3a16242c380cd092613e478e4f2185d625aa3ffc37d0ffd3c7e48c8bd51af61d5277bcef702e13c76222891d124e214436d84749e3322744444f1383ce218445c4523807e148c23a800f125d3c364038b509e1718b477fc4410b0d3bde4578b969d9315c42d74ec7984e2d2c6b1c6731679309e333866b167529ce6b18b6094df0bc419c4a6b96c2187c5aa4a678a6614ec26144b989721f72531cc851b91297607783bd0641296608185b294ab2bdc3b48af294a30224042868e949b07440fc4a49859a0b441094a45808e010c2e0486b8dae21aa520cb5d0c3e2d4251eca2515f1164e2c98a9a947337fc3b486f4946f1b4437a4a3196ee1da45b44a25879e20d2510c0910d21285601980310645282655e810315dd27d62ce81b10b3127ae08f834493cf011c02287328b5316a419e49dd8bc220024ebc735184d008e514802293ab28444ea49cd941a27324e2ca011389270e51889c2938328644e049bf945a26fa4deca25137926e650489b8936f27f44db49b393f226ca4c4ca21131125f6502897c92eb28544ba497193ea25c24b7c9f312dd01060178040806f27b401b4917804a245a04bc0331d91014601780508097026c025404d81360132025c0390095013601c804c8037006c04b40198032025a00bc017012d008e535802293ab295401149cd94a2008a4e2ca450045270e53980229383297401149bf94de008a4deca67004526e65268022936f290401149b3947a008a4c4ca63004525f6524802292eb296401149719472008a4b7ca370045023604680228117022c0114047808e008a022c045004501060208022806f00dc011491793d6008a047c08f0045010e021802280c3245c030400f922e003a43bc91710ed020e4be808290bb25f442e494b92fa252a45dc97d117522864be88a090ff26cc43f48619366218242dc9b310b524b64d9892c924726cc4914891938a224242cc9c510b123ee4e288fa91932714464489d938a227244bc9c5112d21d64e28874927f275c49f48d793ae235a463c9d7118d22564eb8894917f275445f491193aa244246ac9d511a923364ea88cc9237273448d488b939a222a4b5c9dd1d8d25564ee89709207277448148c393ce230a05ec9e7017924664f3896e91072464441490992322422455c9191155254e4c4897492a326244b54425936e1092446c9b711191fae4e187ea929f27043f5491b937a1faa461c9b90fd523064df87ea8af7254c2bd48bf929e15ea45ec9550af522464a8857a884b246c212420b9182082a446c8bf0415222e45e820a9107230c10540bd912202f2041c88d010521fe445808280c3220c030487d90fa0182430c87f00c1003e430800e90bb2174007485b90b6003a42cc859001d3bd63688be49d531b3c7544d7f8e6e35fa5e5c03b17952f1601e8bc49dbb011c76e4e0b86aa382a73ec01b1cf93b3e3678ece9c0f0efc7034cbb8dae32ea401c37f10053b660238ed89d970d9c7654d69908a35a2697c3511a5d042e01d810a83cf02740f341e9813a07a206cc02901b1036e01480da843700ac10d421d80560872086c03b0219042601d8108847f00f411f423d807a08f2120c03d048111ce01f847288eb00fc23a4445805a1112221c02d0885012e013804a8a97027c2a54549813e1522026c0270099035e01480d69d930a8479b4eb3814e3b22687c0471a1d15960538564891f011c247448b808e122a246c0470919159e05385668abf029c2af4563814e158a2b0c0a70ac103c601880f081e700c407940f5806203d2028c04100a107e605181f897a7011c5e941238086048a092c0430249049e021812688b700d422d40f7806203da12bc04504ad117e01a845e88bb00d422e4461806a1182119c033046535de0518f0a9abb141c7594d4d806a35da4d2c04f02c504b60968a5115160f741ef8097134a357459a82e71a9a) (ReplayFast.packedGroup 6 0x43da8b5c6951b0245aa7ffc66d1ffd45b608385aea2d7286400a8013002240b472089cd0c32256a8b4c7f5138e2e9c19e516790c224341d5516585ce09aa87bc0d321ed457e018803322bd458e46189c6a2c300c401983bf064928561a68351142a27f28afc37306453d461e98f50a2bb15ac2c4515b89f213ec4ca5159833e066c6dc515784960b6c16a5155874226328a9c24907c20d228a8c857229f2e5c8a6c3d51eaa20ca8a5c9f3002a004c01280110f4e1edc419883113120f5487d873519e5452600a801300221864317895b1399450e64191431031451e2c28314a28b1edc6725143987a25ac3738586a2830c54379858ea27f15240f286a6a27b00bc019913b85ce09c2668c84b19a144e67d19137918a086a89ac0150026004401151338da61b54428513192be163a897c7e50b1544b6173802290d315a406988691b8d337666e86a0a257110421c8baca25321240115127918627625dac5691b8e2ed46c85125802a004c0088103067623cc4a88dc70ae2448e4048974a243171c2cd4e59843239623c3c7870f0a01ba88fc0ed0641447603580690f4539de73b87209a233444255511b88de11c45cc511991ea1faa88bc56b1ee144562b480d312be162a889c427091d19a63348a58a2230cec887cbb711d9443615a820504f5442e4c788e30dee44263f38310a20f13cc22147998f321bd2882c22f0f0e1e1418f8323035e01ba4e0ca970032005c4e0510385da246a5d5c217175544061d38775103543fe36a82ed12d543f61b18342a1f700fc42b90f0a1f32e9c461833b06721b6407d80ff178943de1d0862521eb0c4c6208588a1e7074c09150f18a5207245cb50ef86760aec19e44658ae611942d850ed849a0db413650eb81920bbc18950e99092305264cc59b0b3a06cc64c4be794ba2f9a873c04f098143962299078a1c7006400d8042a1c307dc0b250df8cee343286ec80d16a9436e3db872a9a9f15546a750d98a7a343a86bc42f0b31435622c8700a1a7027c04d84ad1509434633b8830a19f156c36650cd8ad61832865c0bf01e1432617287dea18f034c6cd8bcd979a0c4a862c1ff052a09f2861c203043943062b485af217f37c43f950bb81a604fa603c9052175239e0148027180e303c47389f6a17b1b6448d50bb871e1d1c4194f9b83ee3e6a85cc6191c8142de4ec89190c1542d648489e49f370d9c7cd50b38b1642c6625894ea15f07dc36350aba1562e5a856c63f0b3525fe0cc81e88cff25fc33f50ab9fda230a854c6c70d9a14cc2b050a78dbe2162852c6890d0e3ef23cccbbd11811e5e3cb8798a14710ec25150a19fda25aa30ad0a10146029c30a86cca143028c05386caa13f193c2cd509d807e00ec2d8509b80c225327fdc2eb073e3fea84cc80916a5425e3279008a12b176c31f9008973f173c5cf50938e361f942d650918c6a423e1d2881ca11b261474885471b45422e64d8e9b1f8604ac6dc5089853a206a843c3a310354216214850708b9387e70f86a6a03f407c72050838c32166a840c87510f941fe2b58586a0fb11948384f4da0363d3283dc45720f317242cc50778b9a166a807c6490b350826104900e99ef33dc720507599ee0c4a839c62f166941c62b985aca0df3e44546506d9c82387c34f506b874239047ad881b0c661dd46d150698ad216b2833c5d5173d419648c8980a0c7199c5a950618a6e13aa82fc77b0e0140b6317902ca0b7188482d505d96f21b445b5505b82d6183282cc60d09ea184a82bc6a509f61a8282ac0f9027d414e1278342a0a3068c06080f0a09b41343f9504f8b9216fa825c2eb209532c6175831307220e3c06681c3196141364e889871e4d412e1cf8f4aa093210c57c4c9785d60e7c64b5047908629a2822c3a310360a641c7504387a60f445cb50418a8a11a4255503f98d614ac2554f6d85e23db281ec83507a20f4c40e88190d3e3f441d184fd11b940ee1e78fe0a07303e42df50378a0a157a81aca7b002e006c00c89b6a067320c7204f3f8c5e3cfa818c9c912060e442ff8834a05f134c4a180611466003a278c4f10d3d108e2938423173106fe0df80b302e540b66c08e40a05707140dd8140a053151423484a4a04f07243348b96a04b22bc0b949778c7621844bb5023803226fa809cafb20262b22697cd2f13fd40863f98a6c9e6f3cdc06c501f93c6261c35045478c66151a80ec5b30b5a02dc084501b815615d42d7501190ae40445cb501985ca1f8a80bc7a916e540562a286a4a027198c3358f91168d40463378fd118d618cc78986a4a01f1d2c13e500d8052009c02c813ea017115c38448e791ce32fc09f500988ae1662803c575016616ba802c4510b31400e004800d0af540063378c6b03ce1a927ffc1bb0d413ff63a8827c9ff7035418b4ff98ade03342c44ff7978e2302652c67b19493fd629585ac9fe719ec6864fd18cde3f4221ace1d086a2e5a7f8c6d115bd3fbe21f84a8886b368c21a88549fdb1b5436988549fd719ac7e14fe98f522d727f3c56d0ade21527f2c729090e2f727f1c21105153f86476833b106a31be07c8c6e9fbf257c6dc4fdd9186262c37b4fdb861a2faa6a5c5d71a953f6612984891f793f563f989c9187a3f5220dc41b12d53f5e70e8b971b463e9c220858e9fab38744448b971b463e9c21a88591fa715bc0668fb2886b)))) (q (q (q (ReplayFast.packedGroup 6 0xabc0374f2d857e19ac7f58569038a3cb42d651e58cd620c42d6852b08e9424e5f68c1f212505f61d9817d0369478e16983e901261f127ccc517036601ba0e5c5771f31068630b8811039606840c351e18f7a1a1c2a051df94fe12042e7855d23be130c6728d310e5e1efc8e786890b8604741238040a3bf008439485bd0e5e1efc85251dd92aa182c86688350a4e0704056818f057e21fc4448b97116621647f6817105ee25aa5d2c6670fde27244e88c3f1cbe25544c38441087e433441a8fd10d3e070415f8ba49def184c30581c103263bda8edc56b17214766416859f0dfe0c928ebc98f11c6442437c51d58aba176c36151d38b8e16f28e8c24b0e5537563b98dd492230e841d383d91222368a2a2c5470d3e1a842a2819711b9473e53f8019002e006c4e251cd9d3e30340ed8122a397210c8e4c2e70fc5471e2ae884d0d994716016802b0df9470e03089ad0eed47063749108a37f0f3c5d0833920e31e9c68e49b394ee006400d80171365362e21f8d8a97cf1054838401180222f9a852c0112149438e00890e28f2f00443cb478780221e1a882c011220932660088c989fb300447ec4fbd80223ef2046c0110119022e008808a80870044021408f8022023a022c011008929160088a44808f004402349e78022279a769c0111da51e76008879c9da300447684f1580223c52766c0111d99359e0088d66998b00446624c51802231425efc01117bd01be008806e8f1300443c451bd8a2a11728ddc50709d146e60d28186a35b46b401151af85420a2a1f8c3bf07e246ba8dbc1a9081946d640583e8a36706b40fc51ad86de46b28d8c667144946b6008808b008a010c04682e710860efc40591ad081146be0d48320a35b0d1c1f44ed586a20ba476a87f09d070dbc74151ab86ee0c828d4c395234f081411f51a58cd61a7a5d5c44108722eaa8d1c7b70e5946862d885290b5d108e1b28422a33f085c1768314a33b0d941a4519b820604f28ccc7f51a4b34942c5519782420d1267bccf717dd46560e98124a3271f2c36451918f6e33aa8c7c5e70ff54636236918b8ae219942d651898ae219cc6c240258c562072008c01106ca00928c3c679106946061d480cf0631108e1ed8ee8802b189472f40138ae24602008c0150026004421151858f5220ca8c1c4330da61be28c0c6730b5d45fe2aa87d8a2fb21c4025517b81f20f241a251798ae219942d751778c5e26528bac83f0ff945ce4db8022a2d718bc40e51658ad216c28b0c1bb037a20d28afc36722a30464676514b8232174c664514981f233b289ec619103144d61af8322a25f0bd42b7896aa253086c37c51258a3a152a28fc6a70a3e15225d6c4311759448e21f912f1b1d43860818fc29f3f189440e4ebf8ad618942c44dbd8c5e39026a2c5cd0b3931f6464821c988714a438d4a2d91a208fa514c6731069287602584a8943319ec23485ac942b37c46c24a11906a32d433f495f81a6257c6c949fd8ad6364c3398dbc806304fc6e0833c804b00940188a2c884744f40114033a0ea206a018ca2906f644f2012c423006200cc01289fd075e0c92506c7ad1c3928061eb833b038e20d24adc4ff10310096012861912b628440128423002a004c0088a0d0c4a20444ba49f387ae03fc19d49ed887a13ec25140358fe600be6f885b0804b28445008035005e00540098011006644d417380251432213462189b90aba09ac77d84bf05a21c9c12b402586a20ba44f989ed004a1fcc4e489c713a2320c5d38987103a20647ad8f531fa20e9c3b38a15143a1dcc8a84c43806a00cc62187051439310e1a880150026004439d87f11392273c6418bc7103a206488083a90ece1dcc3b489bd22961f6a50ac03500661c22508c423002a004c008880b138528164a787eb12d6312c43689c90b160c5437887f493f30eb4430890c937f11fc25f49b790863512211ca01140a108c4db89f914520de489e49b78022004c00a89bf06a60f3c1788c19067244d411a802f00664592211c0110026005450a89c3140a28048b089b7142228647cf90e1069e31f44ea8423139a172c75f4423869e199c1e782f113e627b4012861b0ad636446218957174e246446188390676182c1018f5501fe03ec21150e18022004c00a8a15138620fc66989f89f3f00440098015142a448c4e14c7d940a0f3c178866b224928460098011002a45844db8f9f18fa28448914c7d907e330a508ca05079e0bc400a8013002217442f58a11136619cc8924a15940a28545008c7d13fa00c40198cb186de0c8a63ec695002a004c0088f9f18fa26fc1d083cf05e227cc4f68025131a1fcc4e48c83199e240c72090451066289465a90312096140c658897698fb3e7c1d083cf05e20054009801118fa17442ee85eb142228344d9810301a644427cfc031005e0d341a7835113f228b42f590e0942b281450083cf05e227cc4f680150026004450c915f136e31c41d091491c822e844ef89d911c623bc4808f53195a32d41c8838f05722e5c4578a15145a45ac1a791291f3d45ae189833b031e06fa50aca1522d5457e5028a01079e0bc44f989ed006200540098025002200cc8af8323064a26fc1a6839b0fe627244e38c8312062e9c40e9091208a0e3c7a98cb5067218cc6d182b51c3945c61a8902ca2df105c2684e5b8206396c6e350f78ad6) (ReplayFast.packedGroup 6 0x164c55780a7014a028c6f98a871b7e1d9c6cc4df39c522a3c05185cf238e2a9a6f4ca8f0b262abc51a8099010e02144f880891bd2198c3408a930c4a15ac3f98fb3139230f42c38831087247726f4ce29151e164c55780a70146021c04280890d8a173c543873b087e1fdc4e48cc7187a320c6df8de91526189483f4de98b262abc3b48e8a9b7f10fc39d8d8f2246206c40c86fd0da61b5431b829b1b7d3746117870697e72fcc71480a7014a028c6cccd8d0d92198c6cc4bf394ee1d9c5f9839b0b262abc05280a1131a0d341aa8e1714f52fce3b38e29151e164c55780a70146021c042808917e6363436486811526189471b4da790222a4a5f9ca77069a0d546168a7a90df08bc19245939be6485405380a30142185436486631b4e1d9c42f8aab1ba20d345f98a770ba617a42ef8a8f150e2a2c2b48aa70f1a1df454d84970b2610fc39d815b0dfa03e4437898a9ba3217c5558da70ece18546f48a9b1ba22a3c2e385cf15162a1c21f873b0fea27246638e109ba3029c05192150d92022404285a31ba1384637e8e11092d37a66f48da7a42a029c05186c90cc6029441887a71b4d4856321865c9d9b0c8c05f8ecca427078c35052118fde2f3c37c520f814e028422b84bea41b1da437b5209814a028c0508087069a056c0888a7f04ae0d447418a7a9e07333c64183a91e060c6250aca150fdd39be7378818a137426c2a45203928e15228fdc1390d4147e631791f5887e1bd48f9cbbd13c22062807c0c70285398e2e886149c972f3c6c74e2392d623b45dd4e0992ca371a65ec2e905d6388c53f4649814a0284126836b04dd019e7318a871c962a7c32480f923e61fcc4e38c1f139230f42d180891c122a6c03391fb201e2a2c41887a70e5232f4245500f81f2028c0508569087e16b42c58463018e057453b8103171229fa704ce631c962a7c32480f923e61fcc4e38c1f1c1247ec41887a7201e2a2c2b48f330b59403e80285a3011239ce24587289c1338245578e4b153e192407c91f30fe6272464180a7014a186440c87671ce6366641887a71b3139ce7048aaf1c962a7c32480f923e61fcc4e389c91906186440c87670cba307c33585ab152e18fc54591f5085e1c02704cde91c962a7c32480f923e61fcc4e48ccf187a021c04280890e021c0c217821511d240d47398a8b201e031c18a82eb1c1139ce05180a10ad2162c06380d31ce5403e2cd900f0cb947ce05180a123e519267258a9f0b46029405180a1010a47e49048649151615a47258087010a02244e48831187a320c339866b240548263248a8b1c962a7c2d180a3014202143d392090fe60d346ca8a7719d6482e0b28163017e049a904c569010e021404489c9138e30f46418c1f0b5e004c7f59203a3f62a4c54b861900ce190c2c38aaf1c5710bc69688188c93029c0528e2b0c32197431f8649152e2abc553866b240627244188c830f4e2064903c7670fb938ae7258a9f23f638ac2d9920588c636b2901ce4b153e168c05280a3014202148fcc7f3069a36548fc826f14ee007c126812702c538ae7318a87014e0294051896512a2320c4e887ef0e762a6c5538831106a1e9c1e487dd0ece1e3455787f310360d347154e639c96398c03391fb153e168c05380a109861314231842723f21fcc4e38c1f0b6603e441a83c9240629dc52c8da514fd480e05180a106f2058a8fdc0a70146198c33586c5152d47e605280a3014202141a68d9514ee058c0b280bf024e25c4129826e9cc7392c54f80a70146028460584c3098a2a2c231842f0ad247d44b28951187a27442c587f3018e0d346ca8e62a3eb15a47258a9f014e028c05085ad0b62198c33580f9152e1b1430c8587187a27243f991f3869a058c6ca8a769c97168c05380a123f2392c8fd89c7183e47cc8fa8a8724062a2c2b485ad08c6130a8fac0a7014a11b484987a70f522a9c551877b0fb947ce54d91f323fe18647438a9723ea2aba901c70b0b4639d28fdc5a323f21fba725c5a323f21fbc72589c6a3f31c2c05380a101121ce48898a869c972fb43358a97010a021c04486731526028c33180a70d8a18fc54585690c862abc30c867b0cfa28d404c89f10fde397c4e4842f187a320c7258589103220740cd8501053e215c5cb87b30e460aec41951f3a3fe2a5c3358a9b23fe2a5c6f089c7183e273c5e389c9187a331c39a91fb14ee47e436790d70df247cc54b86cf0e16168c10b920308da39d45435203983e28d404c89f10b5a16cc39090930aea15cc15e87b1195a2164900c1c5111147fe6c68614a3f72a6c6f089c7183e272461e8a9723f2435c6f089d1130e27246638cb70e6a1b3c51a8099010e02144f880890dea1be414e91fb152620245578ded1d221dcc7f98cad0f66018442b894d172e07148b08ee123fb152435251fb9bc2271c60f89c90d9e28d404c89f10ae228a40098c3f12d616b415f810101fa080488d51f9810e02140448a8b0ad216b4725842f0b0e18bc30d8aaf23ef202454951f58cd628d404c89f11bc227244e88cb71906261c74888191bda3fcc65687750ee61ecc7ff88dca3e729ec8f8c0ed0b3547be37c87e70629444e2619113098932361ed835d00d247b40d181a90732101c40782c1191a0c7a8f6c35d064147ae17387da8b531fa42d451e9803e03ca8f3c323063e1c0c38281af0a2a)) (q (ReplayFast.packedGroup 6 0xd4405e8615151e197470389c7174e272466780a501460284702821504ce08d419c833d079203e42038f3102b5019630a8a8f15461b8405280a30142019403183670232056c07a801d046609c232eccbd05d23dfc53f46159516381c4e38c1f0112021c0428aa3206a164c54b866b0ad23f0c6568831194a197419981c5057e0bac30a465d8ad2164c54b866b1c0e271c60f89c9146a0264656883112d61b3c3688f2c817b381c4e38c1f139e2f1c0448087010a2a8c81a885f1556164c54b86e1014a0284032865d0b9a178c5478a870cd641f47248e2d069a0d4453f80bd1bb607ec36a82331bba099c54f82351bbd02f660f85752036401c6c280bd1a562a7a6edce2d069a164c54b865d0b9a2a3c3358e07138e307c2f18a8720fa04a44e78d37146a27c4428885510e2012c8208e6d155e32b451a80a5014602641e490431bb6101a736ce071392320c65b8089010e021455190350b262a5c04c89f122024232716c593152e02240438085154640d470389c70cba1734547866b183e178c543907d1c9215f409483791c5939262c98a970cd6307c51a809913e21fa417782ed195a20c465285af10b20afc9004e2d8b262a5c3358e07138e307c4e48ccf15461b846d98089010e021481a8a3500ca27c410a823306220c540fd819b1e99381617480a50146028476a83150736031c2038e4902b5197670389c7174e27246678089010e0214551903510be2aac05180a100ce2a3c7068e0514fe0ba41bc80a5014602840b1816501f21974716833a9c0f02240438085154640d442f8aab1b3629dc6ebcaa30dc201941bc922d1b652a8e42f8aab014602846eb8a8b1546272490d87f31bc22a1c1a68a9f1b2a29dc07685e302c92a8e7038aaf0b262a5c0438085011239b430f8a93154629fc71f880d1d0d38fe42f8aab014a028439a8e3e9547021404380891c0e2abc2c98a971cda187c5498c8301460ca4408880d07d22a8c6e4839b19ce2a9a743ce07155e2a8c3b486d11bae2a2c7368619198e217c5558df50dea125c86b4e6d9906381c5578593152e206440e8ea50ee61dd41cd8aa31cda271c4e88ba7130e3f44743834d06ba29fc74b91ff15053a5e2c98a971ea628d404c89f121222e841788da31eaa3872743c593152e02940518087010a022420383c91d2e20d2736caa710be2aac6f08e71153d375e42f8aab1c0e2abc05280a31bae0ebc7368407069a1fcc4e48c8323fd39b62c98a97010e021404483c9106a199c6d34dd78b26381c5578a970c5e217c55580a501462a0c7438a7f06ba48cc3d38ded10662a3c1e48dd7080e39b43f752338b262a5c51a8099010e02144f88089246627244e88c83130e3a948488aa3207a3a5e3338e96a467217c5558de119d62a7a743c593152e217c5558a831ea218bc05280a3010e02141948ba11a5228941f487a7151e19bc743834d080e0e6c40e89df196e486c6f08a8719ca2a7a743c3cf05e2164c54b862f10be2aac51a809913e21fcc4e489c71906240c5d38819212241147aa877311b9381e1df8e871016208c7034e879d0e367c416473185d21cc2918c01f01e148be41f8c8e92cf19ac2b4862f12cd48ae2208e5ea453140c27e86a6a02b19bc80a4dd78dc20194914922b15560db46eb922d9b1a08ca915c7350e762a7c5c58a86a4530294050922915561cd454f835f1add48a61b188010baa2a1c39b8991153d489e367871ca44b47fc55752238ed21b446e486f70736085418f51ff8b262a5c04380850112203c4088aa315263c0630f8ea49d2f20345494d8d814a0284138820d04dd2fce138826f041a08ca358c42b09191976063831301da29ea2c9cd8d0b25185651a80991225164e32e86b11516164c55780a7014a028c30a86c90bba176c3318aab150e2a9c90d89c9190620c441a87a707921f7c20687671e0119763588a8b0c7e1972358c6b117e6029c0518087010a02242b4856b151e38a454985d30d021b12358cbf323fe17ac2f48aab150e486c4e48c3d0d62186474b8aa6a44320d490fc1c50b5d3a5e2c98aaf17e647fc2f58aab0bd2174c2be80a7014a028c4268bff0cc620d41e4840d081e3a5c90ec39b069a263290dc0a50142021c04280890fde1fcc39c873b069a2a7c54d8e999ae209c453f822f06a240d2358cbf323fe17ac55585e9150e174c5478593155e029405180a1010e021404486b10ce62a4c553884d1d321fbc90d87f2a4330f2441946b18b0e1ac48ff8aa717e617ac55585e9150e174c2c98aaf0afa029c05280a30142021c042884d24322ffc3f787f30cba486e39c834d153e103c6b8881107d11ac65f991ff0bd62aac2f48a870ba62a3c2c98aaf014e029433186b124321fbc24a8aa70fc616b43b3886512c9486605280a31392320c40e8d891069485e2b48e5ea42b18e440e4ff58c6e10ec2c34e6781460284031816502c602fc07a4cfda28611125f9cd8d014e02940518aa717e61b243318cfc97e736346f28aa70b262abc733857d1b1a18545f985a30bea2aac55380a501461fcc1a6840f1df63a2e1e48c5a9ccf186474c4dbf9b7e161a731c1010cfa16ba708c3651dd137ce2968ff4994b307c6524de984520c925f9ca8f17e62aac7338e629b7f10bc6964d9999ea3afa5f9ca7717e62a6c6f48d99139237846ca8a9e9b33320c61e8cc71c52) (ReplayFast.packedGroup 6 0x40d464d8a9f00c62a2c2c98a970c5e2a3c4ca856900ca28d44f88811184e20644b38be713b2278c72488c3130e3c748d24a9f97c62a0c0448087010a40d40318a8b153e034c75f8da6953f2a7c555806314ee17641be8e6697c72a7c5558089010e021481a80631516164c54b862f014602841d082eb103e277c74d88e30626031c0698a7717c615a454785d906fe05925f1cbef042a164c54b862f00ca2a6c2c3842f0e092a7e0318a8b0b262a5c4b8c62f1c6d19261d0803280cf034c1a7831280c7164c54b8065153619245558e9d150e0224043808514f640d46f28067153e018c75c8a8f08da167c228866b06f636344b88c0b01f216cc5f1896480c719245558e6d0c922aac53d806301e202fc1bd8c0b803a164c54b80870c922aac03380a50142200413785cb04ae337c5474be3990620645288c0b150529ee0328a9b014a028453d46498b262a5c043808501122f8c81a864914ee366c4e48c831de62a4c5288e8c9b5b19bc686464986f2019454d86491b5a088c4b8806701c2482410a8089010e02145f19035153e028c050816502b6178c08887f3150e29fc4e489c70e72333c5d38e049b5b0de46d94da981da36761ba832297c7019454d822f17c6019c54f8e690fde2724641881b073602625f1c065153608bc5f18595064648741924c59873626325f1c065170a2a6a324c0651536018c00f84510c92168c71485990b3e17346d6464980ca2a6c2288b8500ca2a6c22886490b3e031c2cc8a8f003e019c54f8087010a018c044903501e2178c0ab8a870e7211b43f789c9139e320c6678bc700ce2a7c0328a9b014a0284382826f042a08d439087e71036294418a899187363674541464980ca2a6c228806713221c1473a85e314ee399489e864913bd264630c8067153e2a1c39c8b948c9332dc6cd406780ce2a0c3248aab132229fc71f8a2494f708bc6d44a518742206a324c065153602940508087010a0224324834d1d3119260328a9b131a45541cd8a7b029308bc04cc36f063d019e2c9809900ca2a6c05280a30142021c042808917c605245478a511556019c2fb864914fe049c1bc827102b6085411780c7206a0d4462c4a5180ca2a6c0448de514a2167c228897109162f6a528c0651536018c52885e50b2a36b65c280f094a3018c4008c3b06fe03c20a4c099150e164c54b8087010a02242d18e2910222a4c528861f1ce22aac4c8814897c7164c54b8099150e021c04280891b5a168c71488111526294430f8be3155639c640c89df196e486a5f1ceb9017e2f8a6d6c01f0b262a5c04c8089151e122c3358dac9cdb17946cac37f1001302e2c98a97010e0214044861f1b4d02660328a9b0b262a5c04c8087010a27c40448e9d1816115c90784811556178c3828b8508c62a3c53b8215206a36546cd89c9138e320c7818c1f0cd620646f68cad131a16cc52c8633057e07144884e3f9bca164c54b86630cd62a3c0a4ceb90b9620040a48be29c5b29fc5d08e8c9c0f16a46e34ddf846a318a6eeccbf0285376e42487fe9baf1b3c8fc4dab8bc6166a6cfc0c7064d34ae1cd85218a421fba551c9df1035127e61e8cc7093d23c6122834290bf007407a465d86ea178c0768ef8893f3d0c2c3449785d20cf205ec6d503fa1bda032c0a50146021c042808910be2aac55190351c0e27244e38c83199e2e9c03287350e7638fc6eb8a9f150e2a9c53f8a771b2a0ba405e83111c260e6c545849706760f241e7840d1506210c912449781f2040c6068a8e817b01946eb8a771c7e29fc42f8aab154e1cec5438735153e381c4e38ba7014e029405082151b6609ac11a88f102062a3c67284810f6e125c26140659c0e273c5e389c9190602240438085154640d42c98a97146a02644f880bd1ea2127c32e806514fe34ac557906b197a3872695c365014a028c69588350792367c2074d2b8b262a5c04380850112199c8fb406590be2aac05e8e07139202240438085154640d4175865d0d9e25ac2c98a97138e127c0328a77199e0d5464b8f51174e240c51a8099079e28945d0833b14de199c7aa87a91b562e5c20c88af11ae48440df90c5072919762c98a9710be2aac70389c7017a127c0328a771392333c0448087010a2a8c81a8355192e3d441758ba7120628d404c8a9f0c2a29fc1e78a2517420cec53786671eaa2e5c44488af11a206fc8d44615814a02846b8449f8b262a5c05280a10cde34345128a9f1ae229fa05ec089010e0214551903510be2aac0328a7706aa164c54b8e0713a2261c4e38c1f174e273c69b89c919060294051809913e22a0c4058aaf1eb6440405e807f010219bc65a8cd51fa2343441883c90c662a7c3d3852b11022a9c48a83d91ce229644c68a8f07363394203872b150e08d481f813111e102f642f8aab0112021c0428aa3206a164c54b806514ee0d5470389c91906202c55791011eb627444c38cbf138e2e9c4e78bc7199e28d404c89f10cba1dcc030888110ae2534469861514fe0d941ed80bd1dd20e6c54f91c1197a2e5c0f186710d4a20d42a4902b093e126c9088721042e08f265ec7b310660aec913461586aa28d404c86148cbb164c54b8f5b06aa28d404c89f1131a20641cd8633017a215c53f861585d227cc8a740bd814a028c1b283db080d019605e806514fe0de442f8aab0112021c0428aa3206a))) (q (q (ReplayFast.packedGroup 6 0x4b0602785e902c94afe2ed9200a57b0be446152bb84462f7295cc42f17094ade2e691f0a56b08ac19352b381da35127a0c16b1e814ac66a684bea55f0d0439952ad8742294485a8390a55704642e985bea55322b40b852a782320d9c1a452a58b9246a2078c59d13ea03c2951c11506914a862438046a53f04841f1834aa51712241f183e125154a7636686870ac14a6e1b28c78a53309341b292979cb2384294ac2c50fbd4a4e0d481f8a5231f7c3b38d8ea51f047c2e2528d87c629ec1ae83e11d3a0d1a945c01925014a263e187c11d394a1e3de87bf1d394a16464887ca5070d7c7745281890e122400b804693ab006c00b801913a949fe1af8c78a4fb005c00c8022a4f709547ec85c4a4f3135c2a0850d085949de0d880f2a24b12a489284aca4eb0d7c73a527380de11642cc527180d606a42b086c4a4df320c779526d8e560954543526b8a62122a934c5df241e166a933c37903ee057a434cbb51c2621a431786310c5a08644fc52658e6a0d443fa515b8ad237e2506c7af1419428e8ad90a29b671ea436b8db2805f15a401787eea4c703a419052618c4a184292fc3bd077601ba92ec56b0c363eca92dc0eb00dd496612a8342a4af088c382525584ea3d72929c6511e294946110831e9ed71cac7b5872ea063272464183a105d640c47204285850a0062927c3b3076201ba926c4cb11b9492e1ed83429cf719cc73d4d7d906632d46be4f9996c2186c5aa406380c63e628f3c06323cd429603190a48f2f018c3cb478780c61e1a882c063220932660318c989fb3018c7ec401980c6006200bc063002d006e031801a9da7018c769479d80c61e7276cc0631db13b460318ed09e2b018c78a4d6780c6359a662c063198931460318c5097bf018c5ef405180c601425e9c06317a501be031806e8f13018c3c45249853e459a923c56922c61fca922c56d0ade2f12921c73504322fa414f8310a4831ef423f872ca47f1b3c39a86f4a47b018c325864700dd00461b0801082d321f40b48888a41b1b44906523b855608ca811c0630036408a91cc0631da61e8291bc063045e479a008c0630022447a91ac7ef13a2261c4e48c830cd615a43178ded1eb61a847058fd1106a458415f8d8ca46718bc75251938f92464a72cc063068e1cbc72c872aa45b16fc912c0bf0245487600f801d08be01b4119521b8b36167c2ed845ca41f018c326865100dd482644a889aa403018c22b90090e021c144fa8517055a01ba8ffc37b100147e629b842b09d147de08f834a9493088c52451f5803e04925d2c7350c3615ac5d24eab83a63aaa8f0c6c70fa61b128e0c4890aaa47828dfc625103146be39a8adca35311f42de51958f522b7a8a9c2e71df5453e1a98acca27b21348f5511b8472086a887c1f70d95441e1728410a1ef077436450f380c61f6c3ec82e50ab63b44628882c823b047404550f18ece150c3ec50e386fe3be281bc52f206d435e1e782f1067d4356087808aa18f018c35a81f51e2a1f7a835c2491ad53f9605c81709fc7091c1364fbd823a06040624f2d887e3cb27c9c2550e553d361e788389e8714ec53d4f3f8cfa20d40e285b49d0b246441a88310c160afc2938d7c8bcf179c7424f31887e11b4796c7371d513c7656782f115993c0e2b48eb9a24e2062755c0c3030d3a76031801721c53a6679f8b2d0c4a2d2a74bcb5f166a375c5914e8f8a1e1982746c52f0a0a158a743c1170b7d39d612483429ce3443c5dd4e6980c6006400d80171385399e2478e658982130c286845e9cb307645e94e51809e09c2724c04f04dd38fe1688a769c5b04842df4a7780c629da714c2f1237d379639b8de49baf1cdc6eb4e2786aa431a434c2e910d128e63a08a389c0b1db472c4911875224426f2c6cf23e92eae0158baa9b9f00fc88d4db38e7239ea6d3c2eb21ed21a61a788689b1b02747284ce199ca3f9266fca1f1f25309e3c790d48a4710742914c0b8f7e47425f3c03f21e12f8e1b29152955f171c84f4aab882e441a104c29904112a9e1648fe28d6314dc3584a9b841e46ba54bc0c321e52a3e21784ba9517130429884c49313018c00c801700362622543cd5313cd2a0e061919493cf018c00b801b0032279a53fc24d16e529ee0318ce094ef00647de4a35990e1fda4f8cb391fd62d2230ac8ab12c1164e10a842f0e11029e1e78a6e814b0e6c044c0c70641021e8488f5c80cb199c30f869e80c7018c0328aa7155e029c05288430fc5021661e899480c72a9c2c98a9700c61d9c05380a5010e021404487dd0f4e30fc5498e8f0c2a38b2032c065154d264608c8361068d208600e80f080cb019454d87670f1a018c55740a3803e061a050c5d70989018e0508a8313be32dc7138a7b00c50286031834d00ca2a6c05280a11c2d018e4f880631516164c54b862f1032278c4c389df1d36028c1a68089010e021481a80631516164c54b862f146a29fc1a78a771cce17b42ec8a87151e26543358ec512cd028e1a68089010e021481a80631516164c54b862f014e028c0508aab06aa29dc733882113be3a6c64d8cb724362a1c2eb8a8f0ad236e44ca80c7085e056c75584be9043164c54b8063151618bc7208991104127c64f880631516164c54b862f153f3a6c4ef881893e327c44ef8a8380c62a2c2c98dce946b43a455349f197c62a0c0448087010a) (ReplayFast.packedGroup 6 0x37162c7858701aa37121dbc3b7271151ae56f83a11619421e3ba9086a8d321cc4a3804b2249519e8808da29b3f08546cf5465909a25eaa31c04b095951861bc81f70821517e42681f112f54c7e98f8958a8bb08ac158545ba2c21a8a6fbc06110ae25346fb54598f6211c438d4df7972e15246fb545786ba0d0aa2ac77308822e4c6e654538f760b7c1ee90c7081944fe4a2913ea8a31524353544f81f204f2a26c1970d4d4dee1ae847d08f24a344f5937aa897140c37a495b9906331c3b9895b247d512601f803d0e4148561d49214a88f18cc3b98818a88b18e48ac881c888311043b986f4a88714948b74fbb9f76107423984d1127e24a2a20cd412447331c64192228b4b14a42d2841f08e550fe4088a80a87b21346abc1f71aad50ee1da882ca87315742e786c2a86f0ba44b551fd929a47f2a1ac5c70b3150ce07c8140a86311e4023542f846a2dc44358b76a85b4a341a2542b96161ea4586542987924c5aa13c0e70b3d441611791050e0d50960888042a84703a4193542195a20d44574541f95a60d44575541b9a2a2534a0d41bd838e06f2a0ec3a105d60e3a0dec1bd0281506e25484ab09f2152aa0cc67d1071505e277806e9ddb0f2477654159906504e40d8b7ea82322143a9540f962a18bc58d540d964e11b45a4540b8d861004362526386e2498a811c017204550262b48e56a6bf19049af54078ba6443a9f8c3dd27e150162cc859f01da17daa01c7a91cf150066528cdea7ff1b3c61753fd8dae1c829fdc0470086170a9fccb9324194fde97892eca373061c8dc91aaa7eb14fc3e253f395e218bc57553d3a7a62d729f8c2df08194fbe5508976a7db0b9c1b28406a7d72cdc2b48b46a7d3040c24b53e78f6a26bc84642d584920b529f2c5691b094f8e299853f0fbd4db69ec8818a6834d049b64bff909a2ffa9f0c3af25fd055e1928157063d4f4e3178b32a6832df49a087ef0da2272461e93d2a6db4db45b6531ba6360062510c09514414f7e1e78af8a7bb4e6459853dba74a2d229eccb3525cf4b9c5bf5399a7322dd29ebc1031ed94f562ef91f0a7a72dec5a18b5d22ee2cca9e8c53b09194f3e1a88ae0a79b0d5456353cb8186010a9e4cb13160e18bc58053c7a6d24f1657c93c397422c3a9e0c1db03a6185a9dfc06f277b03ac93453bb808601148ce53b9960e19ac58153b7854e0f1a9dac71510614ece5a08dc715854ec61c98391056e09f29d7cc0f13f54eb65748d8515e94eae1788df8a36f06bc8db53a981a64c329d3cf2715294e9659e862f16514e8e4778904a7434a1410d539fa2c61fba9cec2f115f52f365e687f0a66f4cdc573539b817e010a9ccc62f16b54e5e1a8835515654e565848ba115e54e4e57c8a25161d4e465858a2515e94e3e57c8ae106a20c4a9c6cb4916722b9438f8acaa71706040455341a6324d029c4c22b063d4e1e5288ad8a6832df49a087ef1392331c5bf86f525c54e1629c8d5ca70707c48e3538187420e4a9bfc5c1017e29129becb4916ea36145934f1d9d763c729bdc3450686010c1278e9ca6f30f3c57553779622289457d5375879e2bda9b9cb13079e2bf29b8c7a917414dbe5798af714aa28da9b6cb6b165e2cfc9719216a6d72dc45918b4510f22dda9b4cb710f522dda9b3caf306a22b6a7e5cfcb167d4d965a48ae515fa1cc4565536383b23a729b0cb111c822b8a643cc870fdd4d7e322806ea6bb2ce42b48b48a6ab4d54599535b959a46545d0535986e20c7a9abc6d705d642c29aad18516614d160499344a6a72c0c9a8c10315694d3e92f886ea69b2b847208b0ea697348c4ca534986c20c8a9a3d25f06414a561699294a68b02541f4534196fa350498c9340a6870b944335341990620645bf533f95e60d4c5605073a0e62072956c2eb25594cf6283842908b54cee5888ae305d60e4299cd00d13ed4cde9818b031b8e2ad2608cc1114054cd62e39330a32b465456e53338f5220e2998c5bf0b7a4cbe74e811f0906011a996c6d116194cae587864915c14ca6213848aa64f2dec3d48b74a64b0dd419053238a1a157a990c2eb08da456a98fc21504cd061e06081869a27344c48487eaa63b28c440d531b8506084a98cca3116fd4c5e5b8918516ed4c569788834a62721343ef531183ba075430b41878346061a987c2eb1a254c3669287eea6171b5c38e51718ad22cf45a38aed22e22b52984cb350ad22d12983d25f260b0d7418f5303960615a458052e3a5c62cba980cb67167e2d9458e846d186d4bfe1b8911ea02f405c5bc52fd96ce1ea45b252fb9b622d9a97cc37724a14bde1bb831ea5eb2d243358b62a5cb4b9459f52f396b619ac5a052f1968a19ac5af52ef8e462c842368b42a5db2dc4975cdb116ed3dbe7b78b709bff37fc5b386d716c94ba65a3866b16c14b9e3178b5ea5cb19ac5ac52e38c5e2d62970c31f064a0dd407952df8da2484296ec2e9067143e6286845a9f6343e446183d51f614b6e5e28338a5b3074c0618126a5af11b42b484a31272253a96ac06b00da0f1a887c84d221d0f3639a922718521fc21e5c3cb079a2e5a969c3551995433e42690cea5a3143428986cca59f0b6c966c3e1081d4b2e204840d06ce07e2703c96511da381a964c9950b0e15ac59d52c7889212fc282842ca4c701bc92f9262a58b08847f152c3874a207a6abc55d1aad)) (q (ReplayFast.packedGroup 6 0xab4380557986f638523ffc8110ffd55de58783a115c155d60698316aa970b7c1f0954aa9c3538459855739446299455088dcaae3286c52f8a9911b955be02380430b8955b65728afd05d22b9457e8acb2ad70d3c709556984ae09baab3c2dd2acb0924137555d96ea2db4367955caac71da456f556182423a72aafc81d1036530c3b492e2aabb1cdc5f5555b85ba09baaaccb930df5555e0698142aaab08d410a826aaaa71e743804563898613042868562aaa306c407b554f8792461273ac3e51ce9553611687088063034c0184d3b823234ea230c51508c1552e2078409035607e283ad075103955268588d90aa8f169465d486985d215a46e38965199e21a2aa2c7a723d537ae6f58b7e98ab15a462a55438f1e3bbaaa0c06b00d21e82a9fc06904622f7a43bc04d10ee1112a9ec105092d54ee21784a8aa730ba448d553783ca1a82a9acf15262554ce3318a2515d554c6406931c9c5718bc61e8c831c5645da5e1cc3d19062f0c4b5552f845e3b32a96c84d05be1dec3dd87da9d671f8475987daaa57289457649b9802e006c00c89b8a9773fe4a5d55298a22158aa93c57308de37e2a92c2e1045a3942a91c8a91181221e2f4855d110d33fe2ac8cfeaa4303543188588a7ff03542c451dd8ad64772813c7e5204d21ee3d7887a9ce30ba473852618e6e4ffa646c56b24c10ee61dc8c8ca5b70cec083810525b540f6793903ca3bb00a48ee4df79e4e37da434c34f10d1151679385449ebf1eb47af550b86ba542a89cc02b227149c60d89270a18f1cd465e46b78d6e431a95dc021257543ce42690f28c930bac32454b18bbe52c2a48c2e129214d0e3ca9342a7030bac9c052cf86ca4b3aa8fc7350fe93e6e2e98f9aa473145c91c4fd984aa3f62a4cc8432931510e2799442aa3b0d746aa516f89e645ba8ddc4292375018e1578062aa370bac31791271c8139461bc8e50aa331e0c38155178d9e458c6f055158f5608ec9855513815a4ec2a88c0d31f653da664d9309168a2b1c9788f68a7674ecc57a550f845a1c0aa86c7e313b6157a3ffc8090ffd53fe189949d11bd1ffea7f8c7f06f61ffaa85c22f260a54261ff8270aa0f479c1178f7384e209b416d82568fff1ffc91b87fd10922dfca7f87ff0ffa212440085d91e0e2d7c587862f15c24d341d082eb13be3a6c4718ac701a60c5c7b9858eaa0b09e46da4e43909631ca5e1ce431785540e11793049ba715d46e951e78452479a547c463151d53fea7f90e9168a53fc60a884b21d220349b48ded16bd53fea7f95019096323a738c0d3069e39c2a7fc853168a214ca7ecb5f0cd64e4a871c5ed21c544562378cbaa1e308bc1bb91e69e5708541934e9781be0c826cec22f1b3920161bf8f2a834715a436781a28fff3a5c63f90f116d243c44028b708bd7212c2f587fe90c70bc41d0834f2229201674b884b182a1b3c74b884b21e253f4a7f880506fa218aa7fc6cf0bd6218aa7ece97295f212c8c752d788c6150c25d50f186f643c27fbc7e30fc21e043e341a39fee068a878ce97108e1ff274bc37b10a62d7c4298b7121e2214c40085d51d2d43c64298b450cd652ba0d1c5690d9e23045de843f0e6e4ffc96b86f50f4e43c2060c0c1034603ca6cac5d91b292f0e3f48bc3064153ee0108232a9f31b3c21f94f4a9ef145c28787e2a9eb42c42c354f3855a0c7aa78cff7185d53be21f8b229d2f203498c8b7f1d2e2da2a76c2cf04ad5326a648aca9a23344438d4863961e2d149848f6f158e2be443194cd12c937ae5a28b351bd62d7aa75c951129d340e21f8321063e031c10a8d02a9d3083402254e7a4662e4c51b5379a6f22c02a72c7a91685538e3d48b20a9c31ea459954df854a0aac2064d239a4636e2a6ec55b24bd444608280cd22213c0e3178f029f833f045a354db8a7213aaa6cc22f2269535e0d2806ea89713fca2554d595b61b3c56e54d38a7a14e4216808e8ec71d8c10950278db21b6c42a8dcf204e16b2a68c36f2209058e0e781d902c54db64ef936ca99f041c3fc534786de4d1aa66d309298e2be2a65c2e1080d49f600d927ca9932ce45a48d9315c9531e178896aa98b2a74a3d8a84866b1c8419a88c2a9874f4c5bd54c183ea1b22a5fc379081d52f60898042a9771b3c5f48bab0de921de43b8924a97318b42c754b7959e0d5455a54b58592084412b54b38fd21622153c2ab054e099aa58c0eb215918f603089790c7952be40692ec8ff30d443fc42898512084aa56c1a903560c82a55c0b101b141ae1f0906aa95337c43f754a7908620b420881f319895296037822b260d528e0fa9464a57b3e8c95e885099f310fc67c54a188c633baa4fc235079907460ee81d0a93b0bac46150c785be1eec863549b8ad22baaa4cc795292f0f0441649c180362702a4ad24f07ba10327d2ccc7199e3e944b55493803a03ca67cd2d301a633e44e4549186de08ac133548f91ae24fc8868db4a8c721cca31548d818e2f32a45c307261952061e483cf29022beaa44c36513d723c44f593baa90f2c1c1758ad8a90b2c5c3358b1aa907027c04e86a6a90331441b289b6a8ff1be42808778a8fb0a6c40d547b813e026c546846d095551e62368a58a8ef085c9d854759baa1f947fa5473860e162a043d087010d423e31c908ea8e30b9c1b7884d24be1022a37ce0517264402a36c7a71741) (q (ReplayFast.packedGroup 6 0x22ab3bc14b005e0de402792c5029a0c9c95a8e9d021e0764045840708f659d612c872ea2d711fc6a6c54d097d030e0a5802f269e0de402792c5029a175c2f185e90bda112428a85130086598408880c31aaa0c846a6839b075e45ac137824b07d2103c4279287097145ae07c82e705b645ac74e95b70c2d4d3e9a78455170945ae5bf916b13be326c9a0cb5316be45e45a2516b9d322072017c04f06f2052cb3985d70bc617a42f680f9005e4d04193839b077e45aab39d4d92a0d45ae5c18b3516be2df43f789c9138e320c60f916b13e14d0607c85ed0bd2178c2eb802f045e59ba017c14d06f2013c1738e491ca20834b35925f044208bc2eb85e3029617a42f680f92682010c224802f2cdd59c61bc8d54805f013c2ac802f097d4d0611785d70bc6052c2f485ed01f20de402781112cde15640179340acdf2e0c5a28b3516fa15a43f789c7183e4bc42d75341844208bc25f842f0a2a35549a082e70fba09bc1688256a6832e0c5a28b3516be2df49a09217101a59b674c861b16ad59ae95a826f080e0d0412b52b5812a024416d826f14f6101a871c379009e3be426184c103e6143469fd25f256a01ba017c379009e00bc089847d08f2045c0218d3f1d3900be1bc804f005e09bc728820d091e3b2c08882491d3a11dcb34448f84ae0254048848e805f118c07c966b080a438c017566b81f231cc017c2e72baa2e0c5be8b45005e2cd497f83fd0cb959a602181272ccf0884122826caccb2df459a802f1689123e247801f024d598e0ec83e8acc3043c0f68f34acbf11ec963565d9dd2093472c565b86aa0bbc0648314acb3331c90682171c0a320c3688ea51b92512c18183a912d621f40e58976acaf14d429f86caacab115c4fa559d8b7e045cace5653855a01bab28cbab0b15593e5738a5115995936588864915c5592e34585b72b3106ee0dd81b9067559261a987f2ac8f09ec3ac54cf87ae533ab09d613166d591615482af0819590e0b993b0ac832ad40338aceac7f1dbc3b8887c937b006c00b8019137958f61788b0ea97f07b4a5f563b81f20cfab1cc9510b6158de3c887dcac6b2dd47208adcab3b005cace563382e607fc1c9551785e2545ab18c35d0111589672892e7841a095a853cb35161e15a45bf8b7115f253349738b5f16ee1b5c17890a71d7253d43b39624972b4c645c18b94ac5f2bb41a88ad4a14f2ddc85393cfa79e2be2853c62f0ad21fcc7d989c9138e27440148c83183e261c570881922ca520c57c82e91fa603543b78771248e21f436e90a6ac5b1b44b10c3512c41587e43e8da310b2587c08290eeac57214442c8da3116209d41ce962982e60e4a084c1090b61589e5ad8de116b158962178dd0a99b37fc5c194cd1a81588e150828ca6b308bc9ac562185d2491a8b2c03f00764594529561f9c3a214408291a0ac3b00fc01d802f14a5586e1239590ac3310fc986561796fa58565b4873b1645584e592843f16d52e765968b9d16b14ac65ef916d845a01ba336c66d22d93a3674692b0ac231b446fc560f80763ac228ec62f0ad227244e389d1196e30f460f89871d2236e48348fc3213a1a7c350851d2c1d06ae204840f249e497c15781ab078d5336a668b0eac1f06e40958d8cac1b2d6c39c8b1aac17577458f96098e762d92b03cdbb15914eae5a393ab15f55816368949cab6b2c8c76295b4ac07578c5b85601828229d20a8c40d02a21022affd1b3081957f66f08d9b158157ee2f190e685b30b64121821f04d157e61b5804f2acd0b5616e82d4abef2db46798b74a7d32d245658ae515fa0d549f4514fa72e453c55855f5845a09a24d2c379134955deabb8b7eaba7574c5854be195562f848b755f389fe13e434f55f196f61b445b655ef88f610b2af6c3fb0802482a160c2c1153533c65938b4919e22db2af5caff1612498458155e98de6128aaf3cb3d24c22d62a93c6d92a4d57963b38764a15f177c85755e38e722c8a5d7c2e1175d5786171822b04e1350e2a18d42abbf01441354227844e1c0aaeec7350e722c72aedc0ed064d57666f08bcf247d575e1718271055a1f72aeac375246d307660e84acaba72b741d08b74a76f102c9db840eaba30b84203825b05614e1e9c38b0685af0ec416b8406905307b441455cf96f22dac3b48b80ab9b092c39655cb88561ca2841c0c721054d46581935115cd381e4ef8c831936381c52c47c38f864742ae4c48b2b25571e126836d252d20f641e87faab8b14dc2159592ab871d9c3809318ab832c3c5378af8ab7f2d0ca618c54ab7b094400c55bb8d6a5252adccaed293616b2adbc53b0a7e1ca2adacb45261216b2ad9c2c705861caaad8c2c9059a1caa7e6cb69241a3f32ad7c7270fb956b63688d03164556aeac98a7b17a61caaad4c2d30f89569e02280470e5d2e6e2428b9aab4b0dec12582db04d1568e6c88ad4ab43019c55f559f96662d745a1896716f5567600d80192add3f367e68b20ab372b6c1748af2ab331cbc39482d10f89565e125872eab2b2cbc59f92e520d1564e3978e3f0e51563e2458bdb2b1d14de29c85370e515646395853d0e5d563e24580450e5d56361bf8e48a9c7538c58f558b869e2b1aac4c6d70ea9561e26e8518ab0b3cec3ce5583855a08caac0c2d7292955fe0288270aafb55ec380850b00dd526ea4d8aec80cf0ba4033557b8e0a) (ReplayFast.packedGroup 6 0x27444c392f10d4133763678df48d33112400d84771a99158e19081a1018e123c12c802f06f23cd47418d3f021e175c2f483af07da1004636880305a23cf429ad4fd1689123e01783791e6a0c9c1fe8e5083430de491b802f009e0de40d081e102b6037c08785e30bda175c2f4848f08c63374741837905ce39240228e51004253a2247c1a1021e175c2f185e90bda0de42b18235091e0b9c724448f97062cd45be8b4516be15a43f789c9138e30f460f85890d3241a20d0c10f0bae178c2f485ed06f2013c0d08463091e59cc29a82e71c9208d42b1c563168e2d047328b3e8ac7158c59b8b8116c24ba43178c548ac7158c5978b311ccb1cd4699cde1185233ba2b1c5690ac634ccb1385691cca259461e858927ba18bc39a8b6c9ccb19ac8344d339392271c61e8c1f0b12565439a93dc8ac71fbc4e489cf138e30f45e38c1f0b12565467793dc8a6b2e0c59a8b7d168a2d7c3f785691392271c61e8c1f0b1241a431792f4891f043c0d084b108c6175c2f185e90bda0de402780df02a614d45c28d3304420c740238477003634f413782e7091e213c5be8b4508160f7c1f185629a7b096469e82569a6717b42eb85e30bd20de4027826d1ca208d41738b8316fa1fbc5b889cf138e2f1c60f8cef2b290686aea810f1d1a054c06f8e831cca068404a85d70bc617a42f68379009e34cc13788031ca2083418e8045109e3762746ce831cca068404a810f0bae178c2f485ed005e0de402796731e6a34cc4018c6d07da0c82741c02f06f203a40f98f349ccb0de491b802f009e0de40f6815b0122043c2eb85e30bd217b46998e5110060c7469ec3e3105134ce1738cdd97062cd45be8b450fde15a44e48c3d27b21622401c379009e589413741a1821e175c2f185e90bda00bc1bc804f0342037c00b96731a7e0b6c5f1826f1c7e200c2ac87dd0a2a12fa401c48f10222df45a28563901a429a0d0c04f06f234f40d0804524fa14d6017804f06f2056c16d92b5063a3942022c379009e5784022806e8343013c1bc8d3d021e175c2f185e90bda054cb398d3f0342011424741a18bd2175c34885e3009e011474680230892068428784be808b0de402782e70ab2392425f84490089043e0178379009e05846ac8e9d134a037c0f68e830a6a34f4401810f0ac6043c29a802f134a07b4027837902c203b4aea967b003639922b1d1130982158c28695e100dd043e01789a5009e0de40b080df1ab23a74076810f1d0614d40f68d3d1006011c23d842b19ba006c5f182db08c6031c8898f7304de08ac71f82c900de14442ac87651d8e2cd45b88db12b7d33760d08e8f2225200e2e1847927f514d6741802f1a66200c741804f06f200bc0b080df134a3a7429a8cdd05c201bc2a684d9098a144c0d04cdd805e013c1bc816101be3a741378e51041a01141158477258e01ba401ce9d009e11fc261854d25c114d604a802f134a07b41bc804f0a6a0da440195ed080a4be4ab44535821e00bc4d281e1009e0de40b080df01da031c6ac85352baa123a29ac379009e0b9c2a9826f1ca2130c10684770089123e5af8b8319ba14d43f789c9138e438c61e8c1f091e2ca459585ab2315337659b8b55168e3e64247866519b93a0e0278a671d05438e4e489d1187a261c24786a11d322ce2741c02f134a07b4027837902c2037c6ac86911a7a50c4027802f134a07b46ac8e829a7b088469e80189d071704348410f809e0de4017816101be03b474e814b235a0efc4d281ed21c611dc00d82db1012043c72482cf136d043e017804f06f2058406f80ed1d3a052c8d689a503da11dc00d8be305b611e423d810f14f60f74741958d100e0546a668b7c821f00bc4d2804f06f2058406f80ed1d3a052c8d681ed08ee006c5f182db08f211ec23183bf1ab2202c0a8883f1d8e043c11788071bfe2cd4a66814d27562c42087c04f06f200bc0b080df01da3a7408750e3809e0de4017816101be03b474e814b235a438c970c06f23cf08ac1708e50a1c711242604e9d86f203a4733c1f31df11976a48806e8a6b2d7c29a8b29166e2caca5491788a6b2d7c29a8b55168e3e643328e4522f114d63f789c7183e4d02247c14d2cda16220a6c56b0ad22cea0a5c221021f0efc970402f821e00bc1bc804f0296024c08b811503da541c32e814d0042399a0a6c14b005e0de40f68ef9009e043c0748093022e444c08a8f73045601bc0ec831d0aae339c32e950701f230ecb37414b821e00bc07c8379009e052c77c90e32ce607dc0f98c3b029a3a7423e84770a6259a4262801d02223dcc12b822b04de01bc17384532cdd053601790e3021e0de402782db1ca209bc1108249091e044c23c85bb2add052e087802f06f2013c07680df01d205140a6939b0296130423b84791d3a049c16d9564829b008411091e71a7a0064b34847d1cc9052e9cd844924be01bc170966a821f00bc1bc804f2cf6043c74e847f21c6130c06f853519d63394093410f86f2013c962802f021e07640f6808b1df211ec07484c309821434061d25f299601ba017c379009e00bc96280c3012659dcb3c925e8187013c1bc802f2cf6052c0a685d70bc617a42f68e9d08fe030c92f934f2cea0c9a9a7d25f2cf63a7423f934f1ae2049c00f8d5508be104425f8553109d030e017804f018645aab3dc24b05b609bab3cc10f2cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c62468d0f003e03c264fc103177638040094c77846a1caa62fc56b29e92fd62e98c7694ef15ac75c4a4592a2004a4fcc2170012467c188819b1e6d279e42a8fe7082a162a4eacceb149209345c48bd303b20d1a4e6c03b007a125c52149c590620afc41a49c386f2327a4e0c57129e126f62b58e7a936719cca0149899d6a2bb241ec5d1107925f628a859892eb10fc55b496f8ee20e9c40d47178c6e011e3b7881880830c54188819b053e27e201bd5f30b0d006e68687b10a521c8a00cd49d0e762fd200bc0170036006401b836f2b5d00de62f90230036006400b9035006e0d444c489c4806f40d402089c118be408c00d8019002e1fcc4e489c719062e9c02389751312473c174871713e600da48bc7a70ec900de00d8019002e25bc48b8037101220444068e6912fa26f443d8ba08e2f40d402089c118be408c3f989c71312473c17480170032006c0238975174e20445008717079e25f24c4c0411382006c00c801727760f24ac6471798be408c3f989c7174e0ce419d89c90036006400b896f006e20cc6568cb50f4e3c644f380b713121c5c4b540478082270462f90230fe6271c5d3801b0032005c01b85fb0cce31c4347883107920afc9dd91cf05d22804512897d008e26cc1bc89cd13860ed48b949cd8cce27444c389c91906187c7ad89b99fa2247e6c686a0808f317c81187f3138e307c00c801b002e394cab74041923e275402389b918be408cadf89890e7249f4173801b0032005c0208a7704de0d343fa89c9199e56f44e685c714892a4e96980d31a49011e00c801b002e011c02085cf00461574261491f923e006400d801714ee2a4cadf804100460b9c426855d04de09ac7fb836f04652a4e48f912d152619cc41887a722a649f2896cc5f204656cc4e48ccf0036006400b9095225a273248fc91f2b7f006400d8017008e29dc397491f937226242368c5f20461ce400d8019002e010453b95b3139e271c5e38ba7183e49f4173826f06de0d941bc9035239e26cc52c81030e6220bc48f512da25a56f600d8019002e010453b826f04d60d341b7836506f2085481a91cf13660ba47094c5f8032005c00d80230032006c00b804114ee317aad9c7f3069a006c00c80172b5f010453b8c5d24f9425e2ed9096a143041419990a0ab4f15cc36e896aab1b006c00c8017106a32b4331956faade2752ab4c80f16f54b9e9738270aacb173c24085c2aa6f143428986c8a9fb177c8024bc18c9a2f02a74d16b20fe2d5a943c4870b7e044e08b81132b7a010a2ddc5bb03b6564a8fbd5b72b26076c2e051dd81a21622885d1dd1061352e6028b5299fb352c6728117250d32363f48355062529265c48487049a564467591f72b4e3b9452495608ac715ac30d87f323f616221dbc36f076d12fe6418c3d0ad63e7c40c8587053e066c2808da310c2018444c8925135a323467e80d7060a12fc2b1896a99fb002c0578cfc991b30f42b585870a02255421f84310eee12fc06b80af015a25ac3a48c8c897f30f42c385011ff212fc4284aa3a2162a8aa66c277071d50c64078b00a52f2c4c4088b56810b02144b2425384a64a5a739d5cb0a6e39ca9fdd3f315f94f760108f6aa757203c562534f901a557a9a0c80f16b94be659e856916594b863b3881a9e0b3c140a68b2894ab295457e521d969a2d5c3b48b50a3cf282459d51ad9d7e162c8b5cb27087e2db2782c14d1e09438ead98d64a14f206440e84f71f3306449244e978b8216f40ed8e969ee71a845af4e9da71201ba74bd2250246166c00f865708b93a3e39d87ee9d1b08c40374e83841a3daa6a6c78d1a0134f6233846b17311f3e31095368d33105423945ed9d322d5c5b1861b167116161a882e90e76476a2b1d1330dba1dda25fd0ff05da1ddc259c6df12d512c64058b0e891f12c422d848b0b2a448223ac42b089314dc27542a19a2a24bc2b48fc30b5a3ac4005847482af09bc13682e1046505466758b8907c62f4a0a5c47b089a12fa087c06f0f2e3bba022c04f06f259ec01782e718ba394453b81ed008a01a415682a1055608b4ae8841102c607642f1815b01ea487408787270966575a087c4bf0f9e1ca2022c04f005e0b9c1bc8c5d1ca2091c02281ed00de08cc08794e908f6113425f814b297e10440ec81af02b5052e3e98700821f0de406e9660808b01ac0368559046611543ce95af097d00be1bc804f005e3a0c087967b258a479c037814b05ce3174728815114ee07b40ad80df008a11eca7441518ab245ac3de85150fb9052e087804f06f259ec0a580df2cc22a1c0a883af021e00bc93f87a7278905461bc8e970297043c1bc804f258a008c74191e700de013cb2f810f8342123c1df8e83021e175c2f185ed005e0de4027856305c20b6c037967101be052c8d684490d322e140ab825902a20f8c1a44151900e202c0a8456383420de46aa8e831ca208ac037822106f2013c13781a1077e043c06f815329d24ad469e8698891f0efc741810f0bc617a41bc82e710123314a5391cb0a1e196a0d0c3790342031c24782e70ac63922247c1a1018e0de4017810f0bda17a42f185d7009e59cc79a81e1091e08545c18d4d16ea2db45c08b3916c61fbc36789d124224bd44c385850d41353602783790342031cb39810f0bda2e0c2f4802f1e6a07842f185d7166a2df45af87ef0c5e) (ReplayFast.packedGroup 6 0x253a73bc46d1cee361235ec6bd220d5ace3298c50ad630b7c43356af80da01a432d94989d2f16f42e08e9703b648942ce56ad887e2c7ab55c80b1e395aa65de8bea907720ec6475641812602443e340c5818a022a7f8cae72c822c0208dcff115b5010e08d8042a6670f3c99942c385a20b0c3ed56a78baa1204833853f2b255a960fb884d0821552e048954aad47145c1568f150f3a1e8ab50c4510e0d0fae41683eb27c54b3616f92ccad3f230c4c589572d3b2fac186858aa20f209c8838ed0ad3707dc2f486cca8471b6c4b582070e4125d64ba8ab89b97193c6e5437586ea508ab47c3952d1e1842b4cc3bf2d2f211441656958cd62b52b49c0e906c20c82071c0e3011543e625790f8ad230304190568f92a6241ab1cd639129d5a361af965ca5470dac9514bf18bba2fc28ddc5e12401036e0a081430156036a160c7d90fb615548dd82c10ec91eee3dc87bb002d42de85b8818ad1728a45a251198c4a2d4a21bc855086e215a775c619298129be178911914dd1f063e08eeaad13077400b41b381d606cc2cd568790223b1aa74c3bf1a0502964c289831d36320c8d680a51f3d418e1bd8e1520c630cc5705063901620441c08b2320c62d4c7cc8fa1274e289c5bf96851d36277c748881924923e7a7ccc56b130a260c74d8c8312aa53a475e8bfd1fea20647cf860d15323e62b42cb231d7a2da2a5dccc7187a52eab41d11715c10396072808aaad70ba4ab55681901e4bb26cccd99237d59fea5681f8975b15ac75f85871fea03440658bacacfb1ecc1e88832acf3187c85b8ef2a9832134a605677901a47e43b24f8b8db23e2a92bc45724ad59ce23d9671889612eab37c4872cdb16f434395938b8216ec2de5273a41e49ca6a5c7030e0208c422c806e977303bc328859a8f4b56dcac94099901e02644068c7310961e2404687672356571c06387a5165628265808b2d23622baa3d2c5ed1a9615ac2c48e9b13be20645898b6323622bf204cc0990f1202343b383bd0f0e203463983ef25060ebc1cd836f1002212c2f687a50baa28247618d4b28262ee43338b2ca827199c58d4ec396b2199c5a64bb99a9610fc2b585871d36277ca094a098bda2dfc40d89df1d362c3c5128aef15e62ba4504856b15d528265dc8b348f4b3b1c3d28b4916c64dcc65647a59036277c64d9337240a3b0a04cc789011a1d9c04c839b075e1e946398d950bd60fbc941880d1d8e28243d3872908c620d49b9881b13be326c5878ec3944a56e2504cec710611e9604c87890f4a1e1c3b38a089bc7471450d4a09873600bc5048b7c890b3afc3128de281330dbc43780df013249440454099a3c621bc063808d005e1e243d28787090e121404c875d101a1f0c395801704b220a41e48ec30bd6585676388349d873c145bf8b3516fa58543f7930d139230f475f8ec2a3c71d743944ec39d862d32437c36f0641208e1ef80168f4b01ac03483bd01d221bc3d247898f12478c4038822a3c70efc1b782e7108633144bd81ad294d208e41191e2acd74a84a69c72929a65662b34cb471d6a2d528f1c36f23c639661268e5925055986037865b2c4f0b84a3051e3a3c657b61df8098a3c70efc1b791e28f130efc1b788232bda355418f80e3017e1e24662929b23c7202c8f1962708120b6c12c965f8e5656443e25627839e4d14ad551e38822102c12c91e30e5557b6411808d077e0dbc4038321246e03cc77194ad12f556ce3688b76aadf1fcca13caf922770d4c56350f78b8a16fc24085f89d6f077475b4213a67e1fca046c36f011e145428585110a2e509c04683bf063e447c110808b2bde10b40288485254259ec00b8213280a1d8641f8c72842721140f890f70815023604785150a2e509c5c2836f011a091c11082131d3a1d843cd4e9d85ce09a2046c08d075e0e6c0478515170a142c1b7808b2bde10b4ab78485254203b418e8051282a542489d87670f36203474e550986de54246395415a51a4a0a74ed5b3141358543f79415139102361b78321063e039c1108a090117022c0464a0986de0c7c110832101ce447c0478515170a145c28587672bde10b42cc805108c61214950967b002e3a743cd8a090bba571c407880d1d8e2d14af6962595e2289458355edabda15c42d68c9b13be20d47799372abdb2bbcae8cd29160928260478515170a0dbc88f850b2bde145c2cc832101ce0c7c110842d25420144b3d8485002e3a742fb81f1141156fe45a81e8a143271c60f89c9144e2a945b48b5315f229a48508b4494131e6c407965d101a1d74ad9872b046a096420383c9141256f6b0a87ee9413271c5d38a0916893a76602945f0bed023e1b78a5d24be3a72046c08f011a005a504ca2914122bbc86b8b04ab672d5457d8b11168e56be3398a24aadf0dbc190934700c614542cf51a3846a468a282c7b700da1dfc3ee85052add4e8e9d1838eaadf203cab78764ab1b493c1ef840caadf2a9c86d541983ee17a44d252e78bca305402892e704dd500e3df87bd002d4eee36486c70aba17d2943d04328322e5a850cedf0ae219cc5148013138a42845cb51cfab9a005a8b9cb0305e22bb2896c3611ef940d62cc859b08a603bc03750238bb640227fbcc0b002d3cde69892870b7939ee4e285449cd31d9c47445a7974e28942d38f6c9a4b0bcc17a8859099e3bda637cc6f1ed9)) (q (ReplayFast.packedGroup 6 0x32be17884b0921f1f9440c857f0de90aa628b840b081206b4154806e8223044457c85a31de21a549788a250961044648785e3166a04444e38c1f1fd603e44e48ef10b464c2434a802f15c24bc46579069233a09345b884b1276a3c827f4c0e92a393ef630d90988223243c4028b7d009e168c34a8ef125e21fcc7de8af9069a1fbc7f481150222419c80050ed85d612c2833c24d2cf6564493e500196e22e0c6d88b772a321e0c1118701089a022a7f4cc7916e236c47b34ef18d2a243c2f193d916fe168c9848b35092220145be8129154a29a4978851d0fde1fcc7de8fe912ae27642c4881d06163bc27f4cc1f194a37b441a89c520d23fac0e2871105413ef64028b7d06a23bc60178ae08a3b271428e4eb1853e3c4a487c8050d2a168c2f78bcb121e2be4701ccaf1c21243e6948ef10652168c34a92f1179615f44028b7d161e4f84570835105d23ac44e489c713a2333c5d38c1f130e533c4028b7d15c204a45528a69138a380c9c7831505363da41d6890b121e387445d90009ed3065c0cf86a09c07271480d8f69033a380a7b4c0d91126225c70e88b720013bc62d1869525e22f2c591880516fa04a45528a69144e3ac44e489d1196e333c4c38e911dbe2714512854720222c3c9f08ae106a20ba41d38ef113193ac65be87ef0fe6585c1a88ae1011a23a25e5cb231ede20145be8b710e721a542d18129154a29a451387ef138e307c97887390d2a168c6c2907d0b661f942ba8d0d0fde273c5e38721262a27145e581c51d613b968c48b449d1311b44d9c5710dae26ca73ec0ed269139ee3338ca69c7b20345a94deb8c662062669c80f26d120167368d950bd64bc45af8805187a260c4ab8e9b19a62d140948a69166a4c246f5883f16fd37ae60f8feb1d2218bc65689c5194a1a840e28d8c900b39b4402407f80fa01fc3da480599a620fc5bf8d9510962d7c5a28b3522ee37ac5b4843f100a2c8a6f5ccd3107e212c9ec8b351b2a4bc45af8b7f168a20147158965130656d2682c66b0c5e45dc61e8e9b1306277c41a89c50a8e20747ff8910923f19ac4ab8c3d1d3632944c18e911dbe271448f4cc99a0a0c42659c80f16ed323e243959297b70ef42034b9b83ba56aa5c3cd95170d15964068564970f0dec17d8b350d2a2b1c069917516fe4f64abc8b2300a22e1c5a987ff10222c3cabb934d05d6277c83a88e3069e55d457c821521d92e1e5348a270cce445c61e8e9b1306277c3508f9f03c60e9c73d479b9fd22d6a07bc15701ee1ea43cd8b5b11cf17748ff479b82ae1e9c2b280f70d2a0dec8ff884905ce178497380951d6515961bd80f702ae15941facb5f080a0fd45a2456581ee177440044058b9647fa1fac66b25d9055e07b88091cda47fc2e585e10bba01440ab8c0518e60ddc962879b2cf60dfc1fa8271080a0ebc29a44059d1208ac0458321247a03bc2ca806f17361594ac343f587fe32ccb2f437f9ade0fd4941415781ee39b48ff85e100a2172c1bd8157049a03dc8ff85cb0bc239b4028837b02ae08d4404885316fe2b84202837e8fdb2afc1a78af0880b562c57c437f8bba2d7c2e585dd0fda2be456382e911ce0dfc24b810316890dfe4768c831ea629a45528b7725e221ec4184157a7ba055a16dd4030e590b1e418812395e219ac57640f781ee36540914181ad4e3392091c0f710a617ac3ff88091022048c07b837f2cb9048e5bf8b69263256ccb1e8b35168a3c0c5af40f790a6048c3ff837b0302540416d82c701ee09c4ad28051002e1a3483340f786f600745c387ff046601a407b8e1500a259ec7de801685b70dec3ff88112cba14d2163c1230ffe1a2c244928f058d06061bd82db191e212c20283f502461ffc40895c70a6a2004b2582c72b32005c2dc818103bd0b1e57c87ff1022122439487a72785048e3ff812317b654041634bdb80424a84ae295970e5e093473e42c782461ffc40882c708f617c41b48534858f1cbc126853482471ffc408808b2c36091c5ed872b0f8a0b1cad480910246332424081251dca14d2664c7ff2c36091c39587c5058e01441bd826e82471ffc04582471bd617446008cc900a2048c1b6826e9bd71ffc045961b295e563a5c3c7ff180a30ec1bb8deb1c862e1cadb964b2b3217c425b847b258a022a5c3cdeb1c7a1ffc6028e4306ee20447b4861724ee2e1c010965d268e144cb3585349c7b1ffc60294db1c7a01ac0798b869ed337ac0608f69170f2e1c0454f699bd6390c3ff8377180a2044010965d2372024c29a92a12b3138f626e94da9bd731cc42587ff1bd646ac05f927f018e2024602931906ee204471e8e151ed2277c9c992f5166a37345af4e3d90124c645bf936d10122dfc5af8e9b16d22cd431794ef0b1d37ae40487ff180a31cc6f5931906ee20441cd831d07fe0fbc94185351c2a01445bf826f103608d44ef89d911de240457c8b0f1dce435c0b38e3c9bd731cc4048c0526320ddc97b83230736031c425950900a238546f556bb882210240e791b2ac7b58f457c55cb95f24bc45124b8786ee2e1aa6dd4db2b961122ae2c4870e51536e29c87c529b60244ae24691ab6e1a42b5bd6b716b95a1630d9684ad6f5adc599529da53a1b1ab5cc2051b695ade5628b51222e2b7a7b8cac3169e2d6c7b88adca7eb091c6004e7da7ea1f140498e7ca49b133492656b585d6) (ReplayFast.packedGroup 6 0x91ca5e53a7a9ba1f8a8acd4030fb9410608c8c7893971244aee8b6516ce1dbc3b88a991436297cb2588152cd6082c31a88351062368c1e48a0d1dbe3ba452a420bacd6592c518876710621e9c105869f0a86090617387dc8417592cb358831139620d41e489c520820d3424889851306261c74d8c9b196e320c3f78e8f103a57745b38a5f14362a645b287470e86082c8488f5b22b22c24164812d1dd24f84109420b8ede0a7cb5e963f1b463d748b383d7244223446e9830905fa090410549cb8f5a3f445b389cb13094106b35964b0fe6274465b8987274e3a442a390411fa24f9ab25d64b16b14106b3587f30a0627444c393a7138e20c460f89cf1a6e18d49f387ad19aa11a45118b670b661dd439d8861208222e4098936ca7cf1fcc41889c5106a32dc40a96bd1ea20f5c0e28a551dc24f9c5b2842316114f9e3b4877514464f9ab5ed6a716ce1dd4ab956a78ee21da4ab8566b8b4619ac972964b8ed22d72b0dc5e9238d56d63b48775154223745b752218cfa4882ad9cb430ed22cfaad4cb330ed22cbaab1cb210ed22c729e5c3e107c6005a946d28d22590b26ab18ada84232b143b48ac083a7213492f840b081207d4172806e8313154c3ec401d875e0ee41ae83db19da0d0c00e839905920844b118d16803b06240e9801c83134f2c0e98188ab4b171c24485bca8c7047c2df4c438a26117227dcd0d0f62310a02fc05f0a0613ec21b9462ab4710fc39d87e52422363c10c82171f4621c46d1850309fa163c25680d30095565e8b081e8ab271fbc6429214ab1f0d441748a0098431ec46104f4b85d20d441d48f4b1469562e17391eb0fba213481b558783ee21344e1488d84fe2232ac0d4db16220d441a98acf005e2ad28a3c6eb228d54660e28834aa13076409254ef9fb20d2a38ccbdd0e321c1230ac58b0c2a04fa6edc5e51bb5391630f86651c8a4632a6dc853161d534e23185bd299f198c6d852f7842e4bdc87f54cd83ee0d9c207522ba89648aaa40c5d518754f766d88b0ca7870b9c2ae91530fc61df43c68795198a359ca6081f50a7e074420682d3002d4ed667d878d18a21c0c416822d1da14ece5ef83bd06e92f3e39d8e8f179e28da960c37925814eb631c80d11f654e2606380c4995f1fcc4e48c830c6e32bc280881891bb256c86388dca6db45840f353498ce2458435052138ce2484a25fcc3d097e3afa9a3c2ef019a0c5297bc7e50fd23e92973c8d3047d10de7f686f70dea085c21b52c58386072499d50b594a242d4a0e52a18b9248023d0c5150f414a7622695eea51f07c436443cb85e2216442a88890796533293ec4810b9e59b293bd09f0c9e03ac8028797239b49cc11380e0991f323c08e51bb808605d406251b98bbe44462cd900501c115862b085310d0e16f2355c64d241e1aac35695809cef1b3c73b50638d2a418a6c2c5a31b090616174911081cf20eca404099980a0262045c0e7011505e60bc808a82eb05d4045417f82fe022a08fc11f0115037606e808a81c3038404540df81be022a07ac185011502a6054808a803f007c07a4189803e062200ec01d0311049600e8124824f007409351ab95722af47cf8acaa33b26ec5bb5067844609a27b9c56b0c4610ec72f4ee58ca244840d4929c97b70dbc5ed4b8f809e2e3a63fc80d0f0e1e143c1877b0ece43c47728c7f1ee62dfc40294af20ce212c60a5067966a212c833919d16762aec6cc80d315a946761e48f0506f607d4205839b249e206c4ef88e319363fc46c283cf0ce62bba7b9d1190bda3c145bf8819166a3b1c4ef8f731d36422cad14c7f8f061dec5bf8783101a3b9463f90f10ef61d9c2f68d951032277c74d8b35158e2d4c75f80d315c142a6ab68b389dcb10148dd87870f0a1dec854877b16be1dec3c1880d16fe1d9c5a98ef313be326c8dd877b16e23b945915119900a2b1a7b9c9e3130e3dca7b8cf71166143b631289fca153212c32885dd03ea42a26c2d3b3275a16bc6c28103156d42863128b34a133446459a5067ad162d4a6c8c62f1b2141667f58b449f7b366c561417b82f6022a778c5bf0b8a173c2464ce38ad2338c3f94e5d835a10326a5c569194932be2b48e5d0fe530262f485d716be3bc45a246c583ee17a436240bf8b9e34d2011cb7d0fce43b45708d55077e0c7c10a8c09004621144039699195e1d9c1568af9045e02fc5b4879f0a2a16642ed96171be9008e8768ae11aaa031c5af8023166a352c4e48c3d1f7a52ca6a5cb7d21da2b841df831f0fde08bc5be9617170600bcb2e956e804743b457083bf063e35545be80e7100e352c3f78221045e023c01196171706114c23d94d29a972d7c8768ae1077e4bfc6aa80ef100e2ddc073906710122d4c3338c7110624bb41e487ad20b21e5c6a55059ac2e41648e690a0a0cf42644e4895516be2df48768ae1077e201c5bb831f042a1fa43f3866718e230fc83386130e8a37d41178b68a0cf0e2c2584c09a1da2b841df906718124e247694c09966a43b45708d550c32031c5be8b5f296630f44e487ef21da2b841df831f10162c3c1788af9181208bc82ccee9170530261e48c71213103ce309905909a502fe59a831f055a2ddc3f487e716d23b8c3cf8511017e03ccb4d8b232c2e340a05fcb690ece085405f8c79189e2dc45c1823510d630245f45067877e400618f822b1da1))) (q (q (ReplayFast.packedGroup 6 0x297c40a84912c96349cb6e963f1b46248497d813903c6387498889df25514c4674d94b30b1e3f1422252fb89225b7469392071ed21cd45b387711532215c4a385491b460b0c971820b25fa297c40a964b10621a9c33889831c3a320c954d55f2cfa492284dcd772366185c78b921c9c1b175c02795f91c1a07b47c78a67002d3da63f784910586592c903820b1bfe349cb6e89c9139e274465b8c83178e261ca248dad1ed22d9c54c87711b6221ac8c28c370ce20aec87d8d15212224bc48985a506630cc44b54f698586592c9038dad1906124469396dd0ed21dd45508f6922c2237431a819710393da68638dad1ed219c446e8e1d0c6a2514a284f699d223da2332c4910586592c903820b1bfe349cb6e966b0cca1fbc4e789d1196e2f1c4c38e9128b227146f68f272d7a4bf48b087751ed3426c3524665858659ac903873525f50e1e10981a126cd06e6332861f1392271c4e88c83183e261c40e829f12aa15c42d78f690d42520c4b5860d037202d46d1838725513e663b38ec3909a0b9c78d4e958ee236c48c290fb186d355e90791d485873b0c51882e71aae0844426876705860d341aa8409274e0b22161cf9903ea07c451882e7102a355c4268695240e082c6ff8d272dba3a542ad855d0aaa01bca38956300a2005c14982c92c121fdc15989c9139e271c6418bc7174e512427d931116ce0b0c1cd83a9081256d41b2958f14a90b0e40a8a3105ce1d9c161826b04de08541b28ed514a94c463b48db10f52461461b8a99185e072487d867f1eb318ac7ac520784165b2a74aca3105ce213474a4f9994620b9c4268767102a3b0c206840f18ca0d341b282c914aa3e648e450318c3228d27cccd5704220e6c1748e270d2a082c69396dd1462156c2ae924f2ac65b8cb0487f7079e40c451a8ed5179a32dc603829d033a4fba761c3c9146221343b38db7aa8a20ca6abca31109a082c40a81f71b6e56a42ef8f991aae2e44857910f2ac601b417286190aaa58244e1946127960e6c92f8a551d8628d27ccca31109a07dc3318ca713853b0e1a882c89b6f3b0c33181291f3236dc51888310f4e454a7ccc663146221343b386850d06005c16f8c470fb53b0e0fb8a31109a082c3b388151aae3b0c03682e52d9a1f6ca4a87a705a65b8ca668ba114a93b0e0948db72ac6082cb0487ef138e307c4e78bc71392349c518935f0d921b1c2ad85d300de56ccb0e9301031615a46a592212b6936deab18815041658243f789c9190630f46ff8d27243a3e7c312856b1d7e4e7c72f819b015e0c1421f80d716ce2a6444b963e9723483c85749cb8ae22e42105c81504161f46b6495ce84171f44b2588151462082c3d38f9901264a6452a8db70fe6272c1a99563008a08426dbc815240e48745d096e493972054518820b1f324a6452a8e8f0fe61fbc9b389cb069a0d4cad98db71d861c9cb5f47d1902a28c41058f99253229543b3884d03e21f4417387e30ab61fcc1a683510822497c16447d183e228c442687a7036e5b743b38815139230f46418ba1106220ccb71866307aa12fc36487e30c320b9440e920f26be56a490e8ebf0cee066cb5e44bf83e221343e8855b2b19082e5188767041644f4b25420b8d2a3e6494c8a310ece205425f921d0416186431795a910225b8cb7095b30d1a571474f958b2dae185a105c815097e487434a820b10225b7a105cf990126205494c8a5514621d9c1a982e704221f740f68045206e157cab1850f04164f0498895b30d1a57140ef96d79cd64e2a25fc6951f32024c40a929914aa28c43b3861f240e1fcc1a9835105ce084416487dd008a150c2af956300ca14341058e8f130656cc52f8a1b15324acc25f95a8a40f199c30f89d1196e261c7488fd12dad3e665188767102a500c8bf964b2dda487430f8f99002e5bbcad9820b2ac6154c90356ef9f32005c6988a309f3328c4a01876722fe592c40a96ef2dc65bb490e86670c3e4a6452a82df0fba150c0328985196e1fcc1a6835306a2092c10882c91c924f84ab18f992b515bbe40a929914aa1d9c518917f2c965bb48d8921caddb1d9c518917f25322044b7196e12b6628c4b75d4030e5212247fb56df902a4a6452a96e305e20f3cb25870b0fe627244e38c83174e4534b6f56e98fba5b9e2a98016adc32054b258d2914a95b5eb6e8f532dad00562b5843f00295b7e65a88352dba19c4b5e805321225b84b6f56e590225b8e58696e18ed22c22b6fca651af95b763b9876f16cd5b6e3438689002d5b66126872cadaf2714b5e4d538f7a354a162c24d24823ba463c81d9002e500c16295672b9a12d43ee56d580a23172a2fc3c91c21272e51887670fe60d349b389cb05ce517c42693a694471da43b98a651542288c0438b0cac135774b04520794620b9c90356d3811e41ac1b28c6d11e2048408f80170906113c65556d18d1a1a2c00b56cf8f8e14f434585c4ad9b1f6c4ed87c6ad972d943b48b6ead93214c51856c78c4a12fab62c7450c155b06172920ea2ff2134a01917f2d815b0e42686870d125b06a01801705be1f6a259c2f309655afe1108e9ca0830dac82054dd8b8216f408b87a4a7cf143c2af4ec3946208440898487102a0d348208a551b2a573c9b380df03da03140af938b02fe174c5848ec31449044e2438489022536de1088a311b6e045ca0195c50e5a) (ReplayFast.packedGroup 6 0x15f43ff85d52b8e29f27d4c625152218bc54a8ccf07420bac7138a751f5215a42c08a8d0626452c1a88a7c9f530bac1d08625190629443b38ccf187a25acae580cd062e08543748a991f521c22ae5c2eb12d6320c528807300e2014c48195cb116223640b982092701572e175896b146627bc02a8ccf07422324ada8eaf06a229f4ae588590db6570aae5c6d92b874a6454e55b58dd2430aad9c4570bb6167220dc419083556a63158a34aaef0b7c42681f72d4a103c0319294aac7112c918859caa2701445d7548f860a52caa40c39f276151466419214a3b320b48ec80ef0f2d512636a93ef85ee230a9e0c8cb04394e9e1268268a6c7065c0cd81429d2b1dbc74a535f855606bc037532b86fe20c28f9c77323e6110296bc80f27254aa69038b5ea163203ca6d4e438aae11542624c079d36481a5c3c995085e1a7c96b906892c703b464c483d83e25632080c10101fa2e622e8c1cf07e207e2042c08520d112c60698d8a86ff446407b8b7f10122d4c81f8af906fe2d1408186730ae216bc4b688f522ea0d347b684b086ff03dc5bf883d16be10145c3876115c103de1bf8b35223203dc57080d316ee40fc57c82e90ba220445a9856b1b323afc3a190b08ba344641a782e901a62054a6d9577265617541e788e3180d03de87880f682af277c17883cf11de0ce207bd119207e2be407b8b4502060dfc59a88152632055c4088b530026258c8df4157a9b6390cae540f796ee2da4368903f05f60dfc59a9481164610fc07b837710022d4c2e881570ad62d7ca7a90632c7940fe9549368900b031c6c5437f900a40fc9b4840511ce0dcc9af8c9b26c62be44ee837ea6c744645a292f126d21e9c7998a58a6bf40fc1b9880111ce2d7c20292f1102a277c9af9393075e0c84408859516a6570c779535fa6d240fc1b989dd100a0dfe028837f18e54c46587881116a540fe9b48a69144e2a9488c8b7711ce2d7c2028b4525e22b8481f92a915f140fe3d38a41069e040c4778c9b092e347c2d94ce188c63d1a668c5dd19a117561d080668b974f2c92c801682af172c2e885d51d322044a6d87ff0c32571c9f9903f101a055c95d8d311f0251b44068157181634c400b96d10e565714670938b04b2185c3ee878f089140fe40a93d89ab30e9c844910897970d9c5e58b4518f3386c7c8853b27963df25e5cc7916be380c5e54c79964620145be8aa514d20d9c34a85df25f603e46ac804918f21fbc4e78d371062271441a903f079207141a4941b049a3dba63cc80516fa578c63c8b70a5f72c8c5be8ee116e220c4954c7a719d52856af18a14854f4f2c00b94cb04920a9a90ec4912b793266191823119320c821e2c0d90012544a192ced3078a3b4c11883251da608c432c87970b2e1c1a903cb532d06446289fd23110424dfa88dc06f241e1b0c28685989f770b4c9b14f698ae2388a716c1f1002d349e40f86010ea53136367843f189a5ad25d6c6251759295655e80d3165529064ef8f5310f5288e30f85712cf21d3c75c46758ae219d408085ae90ef013cb33855d0bd2221c262842701be50940b047d188f259c2332c68725490e1e3448e2c85931c8415e871a85870d8488f4211902a1f440d0c877070e14b43328211240e0684aee82c32c96558c3f789cf178e27246418c3d04165b7497e90c70ce25af431a8f5b2122207416496e303364f847e495a8870f21dc3328211041637fc90381a12bba0b0cb2595630fde273c5e394491392320cb6e871d0e3611ac1c390c70ce220cc3b487752d7a288c5508f5b21222f9c48982c9118e446c9f089592b5121de90381a12bba558c3f789cf178e082c6ff8c21240e0684aee82c32c96558c3f78cb71d220e1c1058dff139e2f1ca2489c91a4e21dcada4a3185ce1f7a43bc6650422481c0d088150586592cab188351ea60f240e28a551dc20d9c7be95b28ccb082c6ff920703425774161964b2ac61fbc4e78bc7289227444c389c9190632dc69386650ed221dc5188e91106a56d4511921310222902518d20703425774161964b2ac61fbc4e78bc70cca431c4e889870ed221dc550820b1bfe512465f89c91906349c51887670ce256d431a81e521222074353819b0a863da43d382409ed3512438d88330936244c1a9814290ef481c1058dff1841199690381a12bba0b0cb259563070f2d9c3b88a990fde273c5e389c9110a320c903820b1bfe349cb6e8c2125fa21ac61b8db1230a30fc15d846721f62f9c848948e83430b0cb259207041637fc24886651ed21cd45b38a5f15324bf41c389c9139e27444428bc7130e36b46d891850cce19c40d0821110ee0aec15b8cbb1f761d6a43bd6dd2d7a387431a913e83430b0cb258815240e3da439a8b67070e271c6d886711b5a2e9c4e48c8304161994ad996dd1462068470682c926ce566c52a8f5b229a5a9a1c3c20b240e3da439a881510ee0e1c3f9509b81c20582453c479089657ea43bc6652b66481c51883650fe63834afe82c910ee4f2ca1692752ac121de1648211240e3da439a8b671462082c17386652b66205424882c32c965b743b38093012a146c2a987dd0a7e14e495295a925c6426c95481e501a24bec74d88a71d7e52cc2c7921d1f8a21dcb6780f902754bee9038a31102a277caaf918507360f2467352a98586481c7b4873525c656a45b387711532)) (q (ReplayFast.packedGroup 6 0xbac1d083171206320c5288299072602b40b3904503820f243b88209103a06743b38a15018e3abc40a889506a20d5406c8893115a05cc2fd8c23182643765789587272d304e6098ab90bda42b61738cc3909a5332609c3810e061c041118451018a50940218abf158a1eec42682c0912b333c17583a1062e240c6418a5105320e4c0569045103a067475785dd166e0f3c60980d9112a23e41ac4c13942a320c5288767041217743b88b791a020bac4819045079e2bec1e88ccf07420c5c14c8393015a059c0e083c5018e3abc1a685eb0252014485c919104461c04ab38b7308a225ac36d86d91732031428d8043002d0f161048ccf05d60e8418b8c83103a06745288a151d5e17742f589030b0202c41e28771053241141c981c10c0605cc458889701b20d5486e8b78878b02c42c086e1033a18642818767018e00a41a68861238622643a080d902520d541a78b3715f60b9c2cf859b08a2116422b80512532559c13896cd045a088c426806f14d617dc0bd811f0189082666782eb07420c5c641881d033a18645288503142a031c0148eaf0bba17ac48182110412160405883c501b20d541a78a6d16d62cdc57d910123222dcc42d83911eba1ec460985fb14d64484b344c139b5a25da604c9990e49216e30190dc878b320c1d0881d14a2140c2f5890305d6224c44c88ad10c20a64822839307a6180c0b94209999e0bac1d08317190620740ce8a510a0600a475785dd0bd625ac1048355019229b45b5913328cd0826175896b190629441088741199e0e8418b881d033a140c50a80291d5e17742f5890305f60f145b58a5f23864d9c14c904523220e4c5b280ad0db61b6442d885d1166226446d820917373e7c06c43c599060e8440e819d14a2140c01485eb12060bac88090ff10c22204459889911b60f149d886252159285666782eb07420c5c0148eaf0bba17ac4818c8316fa29a4528881d06aa140c0ce8a1504222da45cd874110c222046d1889911b60f142c080cd182528561d08ccf1d5e17745be8355158e0d4457c82eb062e320c40a881d033a18640638029069a4bac9ec8b3503ee3e6c2c08b45142a302477c4a158742320c2ee8cc314a21d9c3808b7d16464cf492a92fb142a03e45b88be3049a2034b2f525599060e8440e861914a2140c53485eb12060bac331867b0c2e059c4068391270249545bb52eb8b36178c2e685df25e22f2a856cc83242a0e8440e8a5112060bac2c080cd12d605cc0e090ac84130f441e982092c5142b6a0e930f215a0822783cc83074220743158a510a0617ac48182eb1e0d38f6862941c99872d4c7cf8b34981f320c528857d0ee20e846e4881d0a061a542f58ccf05d6303c5f7904b12ee58fc4648cc3000a0872661c5030bd6240c1d082eb198638f44b54cc38dbe1dc4661528588124b540d551ff8ba63a1a5ccca6d14562e628e6c4570b3d452e4dd8b72a1730b9c1b282709e0f38f43f6896a9987240c7c6874b198538f630181cb03fe4e02661cf410725304e899896a973744045b447ed853a4a14ada45e5ab6e2e6a2eec5e51096304c2ee8cc28bcb304c66783a11c7a3c1c42485e51d5e30546ed87ec9e0f320c52887671e0e3e1471e8f0719060e8440e861914a21d9c6098ccf05d63abc18b80c7069a27742cf845910923ea6173950c9e0f320c1d0881d14a2140c7ad8e3d0bd6240c17582110e823c1c50d8849238641141e78c1515e53c1e6418a5104221d041d0881d0a063d6c6118e3d182617ac8808dab14262204430884911b622642f2857d1206333c1d082eb1d5e0c5c1e2834f1f5138f664183a11e0e1b8498e8b5f184638f2856c07d02e53c1e5af8f0718260e846418c2316a62dc420292f1101a4baa783cc8307422d7c6118f072a622d32783c3a1190629443b38ccf0e06085475791192b8e0d3c57c4c13999e320c1d09501182636f45af884921d21ff4578837d2b41304ea808c1319060e8440a8f070dc24d3a783cc83074229443b38ccf165e1c0c10a8eaf069a3c1a609cc832a02304a7d4cc1515dd304e40a85ed1c8117ae2f58a8918262aa46678aa51f522fbc2f2c21523fe0dec17385e50bc255fa7d4c849182a47fc53e85e5069e29d2609cccf07420bac7d480c700ae014c039807500aa01c46099571062e085c51989ef1206320c528881d1b920844374896b101a2a4430181cb206723649d84fa980ae014c039807500aa01c4609957119060e841758fa91522308c54a903306a20d5453e8a751f362a342b8896b0d9e1b4454e8aa123222a92819c3a119063ea45488c23152a333c02b805300e601d402a8071182655c42f58a8905d62fbc819896b0ae242e454650338dd229427d4cc131b57320c528880d0421304e2f58a89199e320c1d082eb14a220743b3861920662a548568fa90b3601d4039807100ae0274029809f00aa0d441aa8a7d14ea36ac2e68a85151a4a643358cdf0d4a1ce4609947aa15b031c7c28316a067320c1d09033103a186452887670bd62a24548914b06aa29d42ef94fd29624734856514b990629443b3914aa17342e489055cb8ece2942819cc8314a21d9c819861f152a572c55255fb939e34dc86955cba2960d441aa8a7d14ea0b9c42694cd13b64f2a8a5cccf1f533e145f745eb99063904667862f0c4a2a545488fa91552452c2f58a74a297) (ReplayFast.packedGroup 6 0x2a941739153150a01446a491058e7235c454e4d49954a1e9c8a98a85013601d4039807100ae014c04f80550fde273c69b90d3095610bc23196d919be53143d48aa1220a55c421f8a890b8e352404753a7909a0b9c92a83bf045637649d2ced103ea3314b4c534f954a0d34975c2e7109a561c50a93ca90ef36a443b92eb25f748dc54c487790ee2a92975ca89150a4a2639d87ef087e57ea6d4c0ed1b5208ac9345285901a2a8292ac3bf2609486e07c9600814b15ac05251f9889616626c1c7ef0c3615ac6c151ab950220445484a6394c61fba71ece3d1529452e0818140a1bb1dec82f8f078f6e20343b2850723f23eaa71ec7ef13a2261ca41861f101a2a42399c73325120d1a5fcc09b013e2fe42554dab94ae3ad45294d17a64e57da661c9c91bc1147e28f86a0997307c435f8c238f764c4a609c3712d49303e3f68d4097370dbc68b4b3780de483c65c4a6b8f3a1e449de494b8ca22f7a47ecec300c623262ed91c6916318fc857485b8bbe174c9f547ed82e6216c104890319060e8440e88b1119250740ff8c8314a20e8440e850304120a7401585eb10fa177453682eb0fda3c1c607896a919308240158c8314a20e8440e8503053a17ac42d81731162218447e88990252333c17583cf0fda0d64189896b0b0252aa458c5dd16fa240c66783a1102a0bac17d8381031618d40c9904b16c20e441a6884d03ee0f249db417390b6082410a8903199e320c1d082eb14a220743b3829d0a0622c40b986350326412c1c89381069a0f240ff82e7115a330c52d8f7d04e2394447d8b3d00922c6cb068a6b0fde2d6410e89cf0e12232c69b842f129644920b9cc8314a20e8440e850304120a7401585eb12060bac430887d110222cc46488db166e1fb44b58b9b1826303c00481ff071e0e4c1e98172981f08246418a51053a0e8440e85030bd600ac44088db10fa232443088b312060bac10e8dc9276202ec0b9807d038238f25cdc00300ee001452d821d18463724b214b37841200ac6418a5107422074281829d0bd621844598da31162216c48182eb0d2a21340fb87ed12d6270c1e4941d261e07fc05d860312ee05cc03b8fa294d70a7401589031906372437493b112d6236c2ba857310b922c65348c1316a6320c52883a1041222c4370953091631d9c10a870316d1216e104802b0bba17ac4818ccf19060e84175885b16fa29a45638a51103a304c1aa8e271e9e43ac14e850310c221f4535897690b7320c1d088b110b62e6c59b8c2314b6304a59bcc830742205440e85ed0afa29442818209053a00ac2f58903199e0bac55e8b4b06aa3d3c875886110fa29ae53588b31192372459b4b9b990629443b38209042a1c0c6d54b37843a3d44b194a6b990629441d0881d0a06082414e802b0bd6240c66782eb06aa3d3c430888112ee470c45988db042e4ec47a8817290b7320c2ee8815116229441d0881d0a06082414e8767005608542f5890305d629ac5b085fb1b7a3d6c59b888111b61fb4173896b17362bec1b2827100a2402c5b595cf042e372442d93b0973708240158c8314a20e8440e8503053a17ac43088b30bba240c17d83811dce02ec0b992c5144923ee1b293a6916317746078ac91736205417d838111f62bec1a788b091f721341b288fa9163303c2ee8ac9199e0e84175831301a643ac7a78a6d17361a54104802b0bd6240c6418afb1dce0f3ca0e81ff052a437440f88b110fa25dc46488590c060874369896a9163320c1d082eb0bd617741048b9b181e333c5648f4f21d60c4c0698b3712062bec77383cf283a07fc14a90dd103e186406382e7042a0bec1c084ef0c52452c45888d902e606dc03e92c5002e431441c93330f4e2dcc77d824b2bbd452e536802b1192216410e84130dc2486a86ec2e714da213410a876723d63b0c028826b1c7e06dc86e87730e062daa86ec02b10c221f43f688b310b225ac2bb8172981f2e6c6678c83074220541c0881d21ba412c60750dd909a0bec1a688fb272d303e17585eb041200ac64183a1103a294428187ed12d60a7444088db0d2a240c66783130b0225dc6098603000a293c60793b0982708246418a51053a0e8440e8503005617ac3158f0710f92e6e4268c8314a21d9c17389da942b07dc1e296a491f70b9c9e5840f250a07c47618017112b0144ab343c58aaa276c3f08c3100c6464a104cccf05d60e8418b80291d5e17ac4818c8314a22074281819d04121b841e2889510c2470c459889911f60d544b5874b071e0e4c0e080ad173605ca47dc5eb19060e8440e8a510a06333c175831700520824370819d112a470c1e285dd1206285457d896b079e23ea50ac2eb0bba0f142f58c83074220745288503199e0c5c01482090dc2067444a91c322961c2c3b38a151d5e0d346098ac901a62cdc53f8d012da9304e094832919060e8440e8a510a06333c1758317005206742f5889510ae23e41ac8eae91f71d2ca0e4895999e0bac1d08317190620740ce8a511d5e240c14c90450726070405688950c4a55d40b988b111f6304c1e783589827333c17583a1062e320c40e819d1206294414c8393015a41140e088950c4a05cc45795750c5e15f41e48771142a3abc2f58815115a304c562880d2355304e1e490ad0c5e15f41e4881516ba296c8c8904327323dfc7f993a4915b0d4486e4895999e)))) (q (q (q (ReplayFast.packedGroup 6 0x2336038807300aa01d4029805702e622ac496929919be0d944668aa505ce213467d8ec3124606aa496c5eb151a0d945428051125a2a741268c5d154922ae2f58a8d02e621dc542892d153a0544455492d86ea1ce42368bf890ef07dc1b285e92832013c77c9525022a390c03781af03624ad400b855114ce1b122f5c36501b629e41ba809b013a21dc55685eb0fe62a044e88ced22a232fc90d4877925a2a541ba88770fe517ae1ba85eb18a524b6038807300aa01d4029805702e60d944ea8cdf124623c406d8a7906ea026c04e834506863dfc07c811f024209248528a75002e05042418cbf0b7a27442e792d31509248e0b983c927962a948c282e7109a276c3bd8aa0919b05cc39c8aa5150a1e3476148aba15a2a920b9c05500ae01c4039807500a655c41ba81730fea547c39d8a9d154a2a1420ac24d1c2249049e5417380aa015c038807300ea014cab88415152a036c53c8375013602744e489cf138e274469b8c1f197e05cc1ed8a810fda2ab44558a9d253603e40a08a7502322a34009906e9157036c53c83db15021fb4556884506ca1c2c39a8aa505ce22ac3c98cc518a238ca455d3cb0aaa0b9c1f18ec326264f8c54294c517a630742de85c7151105ce4e4836501b629e44558aad02e6213455248ab954a0d944db8c510ab61e4c8e5417386ea05cc5528a8105ce1024207839b249e07c44c6855b0ece308c108441586ca0dd420a951f2cba2a7220ac415155a21de4e88987013a027c88286a4882b0d9406d8a7906ea026c04e841514ea366c4e489d10bd632fc5409149028110561ba809d013e1fcc4e889870d4a520c7f4862f1511036e04d807500e601c402b8053013e01541af80db10ee2a540178a85269e273c69b8415095a10bc4559571183a2a2488f80ed0b3e0e6c1df86191c3e2ab2455c35f01b621dc54a822f260a39f492a839b15122ab43178e1e882b036c0178a850e72570a06dc35f25f629d417d832906ea026c038809d00a6105454288ab0e7630742d187f513a232fc0a1814101b602ac904810c882b29d41af832906ea026c03a807300e2015c04e805300aa1244496892319be547c39a88cd1392273c4e88a8d198e2f1c65f8143028202ac20a4923849a4a0c93f81d91c9e490455248cd85f60dd404d807300ae0274029951f0e6a1b3c4e489cf13a2331c5e38cbf0286036c063889311320c8c4668923042a1be4221800d08de08f4677492d9a922a5453a8375013601d4039807100ae02740298055269e27244e789d1198e2f1c65f89870286050406580f924fe337c39a8415151a19ac793441580e201cc02a807500a6015c07c927f19be0bec1948a3313de168c0868c4f1136227c11a88c71fda24b46778473001a1054894534f86ea1fca60ec3750136027c21f873b183a1fd26a4c35f1a914a4e1af9236915729d41ba809b00ea01cc0388057013a014c02a8a8511564a0c93f81d901f247d40928141273632fca6c89d12ae224ee39d87f491572a141ba809b00ea01cc0388057013a014c02a8cdf0e72531449d8d371156273c0a1951f018e536454c4e4f802e4f2c93a437586ea2a92450c22f24a90dd67278a9506ea29e41aa8a7506a229f44508aad10864414173834d00ea01cc0388057013a014c04f80550d4a261465b9293150a013cafc8d6f19be378454c88070f1a5b32949c84305ce12447478a990f1a472c944cd6d2a194416333906f90122a42450c37514f20d4453e835514ea393c54a834d114219ac7f48a8d151245443178a810742387a450ce4f152a0dd453c809d013e1a941a88a7d06aa29d41a6807500e601c402b805300aa26144c18c9b196e05cc54088351062108c8a883d919be2a3448a88a10fde1c4480e4fe98cc619ac8374e1f813a027c70f881c86eb0b9c1a6837514ea0d4c53e8fe9153a0934a0a8d6f248201427f4c34d1c9e0dd453a835314fa3fa45568a9500ea01cc038805700a60154882861f152248dcab887351bc227249119284a20b393c54a834d290626144c18cb71906378440e8a99073630b27f4c2e72a3a0efc42189b708220f8c94943759c9e2a54173834d06ea29f48828aad24aa0efc7f48843136e08ac66293cb24c6153c3f15105805e2a14882806b269e4a243f783c9139e44b49418d37298944160178a8524be023c544862f2906261465b87ef2d264d3a1bace4f152a4414540802f150a0d3419483cf274e497c9de8aad25121cec9a78a99045e0dd29dec2e7108626dc208934503e607b42af8017198a4a529d3ce4f152a441454083cf065200bc54282e7069a01ac9a79289155a0efc421879308121044a53934503da143c94a8016a69f1cec54c879d11d14a2604e809f0fde273c4e88d37130e434c65686a7085e2a3431792b3151144160178a8500ea01cc038805700a6015461993e12ae24a245444e4fa20a29f41a8835314f229d40fb8aa505ce2134ac38c130792497c2ad8e4f18ce1b22727c5171c9e20ca882c34d269e29d41aa8a791a932a946a4807500e601c402b805300aa0b9c42693a7155a441497087ef276e337c39a8a99045e33ec98353b78f7a5052970c84d05ce27246418833079231940e9840903e20e6c3dd881b19f60842882c84d274e2ab41738d4922a62a1402891050fde272464188330792074c204855b07364b843ef4d498f4e) (ReplayFast.packedGroup 6 0xfc01e8a7914ae15c401d86730b6a25a45e38cbb12ca2554641807b000e001400189e90582296c534883b14e2187c305860d094e3bcc40e87750ee6064481744a794f2295c2b8803b007e19cc2da8969178e0b0452d8a69107629c401e8cbb12ca255464189e915090b0601f803d14f2295c2b8803b0ce616d44b48bc70582129c39242c1807e00f453c8a570ae200ec33985b512d22f1c65d8a65070a1c2c3d38a69108e0b0452f8737231e292a160c84718fe417c651880f0581129e53c83850b461c346d5438594f2295c2b8870b007a00e401d89e9007e0e145368a8114e219cc2da896512d2320c4aa8d37178e33bc390872314be1b5c3d38a6518fe1c042178a69150a296c42387d90a8615742538a4a950b014c30f8ef3103a182c306829f09ee06448e14a81870a29b441d8a6894fb201c538438594f2295c2b8838494f329e45408a6d0b4600f401f8a8914962a145278a7d22c92a2601e803b007e1ce43f789cf138e2f1c60f87210fca395a542ca8114da00f401f90951cca297a540c70b14f229a45f887fe94f300f401f8a7914fb25a45e38cbb101a299253cca5b14eb19ac01d803f0b650e16a54909c86eb18341c288348667014c60f8fc3020a352c41a89c5066642aa163d69515b105ce75985310fc1027e5d082c6813b39041d089df11c655d204dc3ff00eb09bc1388247247501ce09195b880e31c142138bdc80af214c5af40558c6e3bfa013c053004e4204026405380a62aa44298aa480a705cc02a805700e201cc03a805314ea55c404d8aa50e6a2a7439d8a8506ea027455682e7109a454c76187a728061d9c0f88aa10fe5027602a805700e201cc03a805314ea55c404d8aa510821cec4f78a848137015402b807100e601d40298a752ae20dd404d809d0fe227244e389d1198e320c5d38cbf154a2a04ab986d1013e0b9c408880b15222ab478082111b923a9454a86f5237e0e6c30c884d28c210bc5fc8a8881b7213420687e103e230d204fc09f046a036c53e837514f12a061ba87f1138e2e9c04f823501b629f44078a79814e2a0253acaa502e629d4544884d05ce33ec5468aad013e08d406d8a7d06ea2a643b3879d03ea1fcc4c689c707362e9ca32840d14f20f2496e4aa19392320c40d8d8910652a6642682e7013e036c53e91eb13b61f8c3d38e3f097e2e845404a8d8f1a31446e54a7586ea1fcc0b9809f046a036c53e8375013602744e389d1174e32fc173884d19f6029c5408c33249e29e4a30955714e905ce54a809f046a036c53e83750fe605cc4e38667174e2a44053943e919b1724b2a48ab8ab6472a355c55518621b0a2f5d5f51721027e04f8a75154222ac6768a94813f2a842f58a8506ea026c04e809f0d562a2460e87f28d5717ac5428aa1119a2a344558a9501b629f41ba809b013a027c2e38a99139e274469b8cbf0286050406380f90b8231a42df846309121a241e784a5002e2a0421786ab0b412a661ba8d9b0fee29e439d808d11d22a6260ecc1d139e274454c8d37197e1cbc0a1846301a6129495c8a78986b155400b4bd38c9a433a550c07100e6015403a805300ae337c55285eb150a1ce41ba87f7139e34dc4e88cbf119a22ac54a807500e601c402b805300aa213461a83c9230a2a8463388330f4e47ac3bd8bd32ae130d62f583750fee273c69b90d3085e2a1404f809b0956118c4e88cbf119a2a344558a9501b629f404e958705ce213453a8051028609ac13780c7042a0dbc53c8ed501a60e6c544840d0b8e16f435685a0919b17ac54288ab152a0dd404d809f0fe6273c4e88d37197e233453a8c3509561ce454e8ced954a1cac3d38833189f0f24ac34c3588c611b43978a9c9847177c93b48ab915617ac54280db14fa0dd404d809f0fe605cc4e78d371846118c2558739153a1cac3d38ba10cce46aa611c5eb150a05cc33183750fe6273c69b89d1197e027c04e89870d4e186403a807300e2015c02980550e5e337c39c90d3085e308c544861b0c5e2a444048aac98472a341ba809b013a16f42e68bf98b3e403c53a4bd3951a17ac54283750136027404f873b183a12ac54484630b7a173490d85c48bd717ac54e8bd3152a22ac6008a8c97a72a942f58a9d06ea026c04e91530f4e248c53a87f313a232fc41888cd0282198c54680f92ac917ae5528bd3150217ac1ba87f3124629d43858375013602744e88cbf130e2fe453c9433124629d404e809f18462a5435286a7119a198c3178a8d209e2a22611d1530aba1e9c53a8375013602744668143151a034c2e78d3515121f4441886631de1248e173892297f3272466382e717a62a0403a807300e2015c029805518660dbcab882690e6a08545f4876703423b0c71e4bd381b629f404e809f17a62ab4552934f13a22fe44c3884d152a1a941e78667230a4a145484bf985ce036c53e807500e601c402b805300aa272466387ed14f20dbc61a82692ae2085439a8be90ece51b48f54bd381b629f403a807300e2015c0298055100e4dc4ab94a678fda314a519c04f06f207dca0c920b03b607645c882e1297d27be76193c3125b1e4c628492386f23922466c0db14fa0dd404d809d229517ae4058aac81b717ac54680db152a22ae335817386ea413206dc17301b629e41ba809b013a22ac53a892d119a1fd44e88cbf0286031c06995b31511)) (q (ReplayFast.packedGroup 6 0x307c53a4007800e01dc38084510e06309c1048077044608b403781eb02e9082603b8703042a309c01e8a71006229b492f924f147e291c10489c90fe6366c16044a78006298400380770e0211443818215184e00f4538803114da45fc0f8822d00de088c072817524d2497c9278a3b147e291c6cd8209139105d607281750369001e03b87010b2e164425386190e06085401e8a71000e291c67b88e9147d001e03b87010b2e16442538703184e493c2ec884d045a296c91e800714ad129e03b803114da0d3464c8a3f06aa0b062538a3a800f199c0188a6d000629843f988350582271c1e48a53174e23a452480068bb318640018a6100ee1c0c10a8c27007a29c42ec917f241e07c4172953f0822563451f834d19ee291a2ecc07706d3309c7d4403d80ee00f41b485d91a0229a44218c2718a21816a86882d05ca3b4a2eccfc7007916d603b92a114a50da601e8077108a193c1b48fc710590da601e807718a2309c534403d807a0da452d884514be00c4536873b14d227bc525403d9016291c2da8a3f05d6000c5308605006229b401e803b06a245a22dac07706d2296c327800314c20234b4c436986d200c4536800314c216d451d85d9147e18561a88605a532290a2dac03114da000c530835306aa290cb468a3e86d3297c0188a6d0b6a28fc2ee89cd11e623d44a889d306d2366c51d4369806229b40018a6114ea1fd4529873b06d11776001929914c116d60188a6d007200ec2ec8a3b0bba16d40638cd7027d16d601e803b2a3a290c19e82f10b6917760188c1914d917661df92ff00ed0da603c8a4a858315c40188a6d217e427203bca69006229b41608a3b000629841b48a5f00ee366c3f98e8f147e0d4c5258a43049a4904a0a4077800629841b485d914b6297c527803d007627244e789c7190634dc5d38c1f00ee4594525914514ca48cc53892991486435c2da4369949e000c53085dd138e2e9c60f836922ca17c61b289d48bbb00c453682c11476366c3f98a3f069a48da2ecc03114da0b0451d800314c2297c2ec8d9b0fde1fcc51f873b06a6292c52193b722a51766527800314c2273c4e38d37183e01dc8b28a4b0a8f2e7c8a98689280513e617393b485830b0452789cf1a6e000c53089c7183e459403c8a4b00ee297c5d3837913aa0da203bc03114da00e401f807686d300ec01e8a4321ae291c1b48c33000d0b06534803114da0b0452587f30fde1cec52f84a7800629840188a6d02a2290c1a88a3f070b08bc9d94151849a33ac0a892a328050da60188a6d007a00ec86b835115090b060018a61006229b402787f3005e0b9c51f8d71108d01eea01926c80f312042eb94dc80ef1cec7f7403180f6296c03b8c1f006229d4529407780f2292ca5782c10062294c52d866b007e0da4527906912da23d403b9175182e0d344e6407780a6293c4ab803114a615a4a90866b1302276403b89e9007e29c4317917712ce36448d2881d0d4213e475843698062294c52d866b00f2292c01e803f0bc239b41b48a3b17b2290a03dc0791496179c534407980a600c452984a7000629a45f88a5b107629c403d8079007a01dc01d89e9007e19ac2d98cad12ca326c64189850a8e376c6f68a3b070a297c6028e91147e44045ec8857122226c46e487b4870b014c641883b14e200c45298079007a01dc4f4803f21e228fc2ee8bd929b624441c2881c894f129c51d837d0bb1129e24880310252129c1a688010ffa212c2f845d9980629a2253c03114a6293c2ec8a5f094e15a401c803b01a604fc4518c1f213917660188a53149e15a401c803b087e185406982c18bb228fa018c2c1006117666028a68894f43c451f40038006294c30284a7006331d4527803d007200ec3fe87fb069a176451d8c1518e6290c51f82e9006118165368a690c0a290c3918a3b06a62a2452f803d007600fc53c8a651976267c47a90d7092e2a165238c33147d29e63bd88e914f11c8e3028a43007a00fc3918351147e00bc5408a4b14be57746778c291d1d1c8e01f803d1d9e297c3028a430076306424b8a848c0b18145258739094e00f401c803f0fde273c69b8bc7095632ec67787230a8629a45328a5f0f4e1dec3ec4a9586d634ea302c6050006294c548c5d7171a11f49e58f7e951300fc01e8ece8c0b28ec3028a79947e0d5401e8039007600fc7678d9b14be273c4e88d37178e32fc65d813f14d22994069877b149e3404525905f0e7254ea302c6051bc229a45408a5e8c0b00f401f89cf178e29a45408a78894f18141608a6d007a00fc2538d3314bd129e53484a7150b28fc540c36f185a29f611783bd17bd18162538a3f058229b439c873514d2292c52f822f06de30b492f878f0c0929e652f873519dd211e1a88a42894f0b04536800314a6129c1aa83511476290c4238a6914f21ce47068a4a94f30b043f78a6c908f0b0453684a706a2290c1a6800314a60d5451d9151148e27243f6904714e1129e01e803f14d2210c53888471392273c3f68bc7094e291a423c2c1204116d64058a46894f32ec4078a64870b187c4088a56858321245344007939a28fa002d00b045a3b4a001c38514f2295c2b8803d007600fc33985b512ca25a461e8c83178e32ec532800314da1ce439a8a691496297c3bd88e91a0228fc5278a7d0ae200ec01f8625006a3afc185881c8007) (ReplayFast.packedGroup 6 0x4c4c2aa855b107a005a424c635173120fe3318e208f43214c5a9409986e63854424883f045e3654028950b04e2541c1708b8511d202643d04fa7901e2d427d1c87b11a208f219ac7e917da307c19a4f97a6164bba302cd4d0c093a0e74187029ef7534422c808e9eef25544b24f63a0b641943e74f5f98a25a5a2ddcce51d3e30343de85ba8c0b1e344218c2718a22a343024f5d84ee09d46994f43839a101a7a0c6630c2e3b1a793c92b10f53c8e29d922c84af024c048848d0042095a141c01707ca414479180e5035e0a0c1cc4f23a27e432ca77848c9e3f07747a14f198c6a1a8274ace9509a53c4e49e8722800b19643cb80049dff21847db4ef78116166a778c0950122572276ac59f08b2497a758c3bf0f1220b432b808e9d2b24fc43e4e8d890e3d8a6cec0ed1b393a1e2df9271219530ee0349637054a2f7a1bbc22f18760ddc5c2859506453a1674693069cdb03e47b64e6590162c12727cb490b8e2d8a724cad114a22bfa721c37f16f9346604a83652796346210fc21f05c209a271ec221173538d614d8e33833e25b2109cde10425387e5bc8adf06a22bda70ec2111031097e0af825f02b937de707834498c34e5c6304ddb8412230a6e9c7710ede1c8a6e7d05b1a653716309860f039618843fe45b1a97a16fa19ac3350b6100fe4c2803e9b57271443d4da390b221ea18dc31d063609c2639c97313be18343058a2518e5363642887229b132c8c41d8b269afb10fc5f586f5053a30725ccc8610e450cce92784088007000c199405380a62e626bdc053238535260298f129a7b000c02995a280bf000c029805e9a77000c02996c68203000c02981009a6b014c74a4a118006014c5084a418006014c52043cb8006014c1e54d3380a6000c926443780a6000c21b49138006014c48948dd80a6000c46e491f8006247a682c0531a09279e00189e69a4b014c0018d249a2b000c02994ba93f3014c4fc4ced80a6000c9434cd78006014c69e4bad8006014c5d64c998006014c88542a18006014c1504c7f8006014c8954c7580a6000cb284c7380a6429a62ac05300065962020c053008130a602980032c55307602993a09833000c029961e90d3014c4344bf980a64b6a5f8c0532c1d2f9e0018dd297bb000c7914bd980a63e5a5e2c0032579021e0298003010d18f6029863c9757014c8b34ba580a6000c8134b97800644e2556c0031bed19fe02980030cfd2aa6029800328352a9602980031b892a7602980031af92a6600180531e812a260019132941b000c0298a0c950b000c0298fb082d3014c001816894f3014c9244a7580a64912538c00300a63a12536c003246929a602980031749299600180531ded298600180531e3d072e00181ca9223014c48845458006151252fc00300a62eaa52dc05317cd295e029908c94a7014c6e74a4f80a643ea525c0031fcd291e0018fa29487014c7d34a3f80a6000c7af4a3b80063fb24f4c00300a63f524e6c05300063f5a4dcc00300a6410a4bbc05300063d724b6c05312ed23f60018053202122c60018d8c886b000c02984349147000c81e48898006014c78c485d80062172007c003001d215600188549103014c0018f7690ff000c0298f7a90b3000c42c48518006214243ec00300a62e5a43dc00300a62222430c0530006387242bc00300a63452425c00300a621fa041c00300a6020a423c05310c12006029888080c3014c03047fd80a621f23fdc05310ad1c8e0298da28c2b014c001887a8bbb000c0298d7a8bb3014c5e245b5a44238d47ff459788da3152255d20d0955082e6638c830956082c40c44ab96da2ce4af8916b0df10d0e1a395090685129e90785db20690906907912084134e7458841a186de48da01cc1f70bae00e48e3417583da045c0af413ba97a057a059c0530006240c1788ba1144a0f3c7b6914d140214b478c8083016e02cc46d896b1dce0e5414b8ffc80ef0774743403f8006271474889b8807b0e3c1ca8191037d00e62ae910f2aee5b6a018c013065a28a2003c1f72c35000e0188a6d000e00e400185dd14860d4c0178a3a800700e41a6803114da000c5308a3f06a259745214039807e00e400385b514a600f4538803114da000c53081a1228a29a201cc07700062984003803f14a63a7c3318481007a29c401c8a5b041227246418ef314ae5b4441887a72b9900fe01c8a5b041205d44e3403994d2001c03b85db00062984173884d0aba454ca0181f111fa074436540078006298400380770072023451f4039807a29c40018a61007e00e409d42098062408209dc03114da1fcc01fc00314c200c430a8a6c807707cc20340399392271c3f68ba7148e108c4e6400794d2292c003820914b621340188a6d14be1cec03b8039007600fc1208a530fde273c4e389d11a6e307c65f84ab095216c42d98543085e15c43318a570c7e167c45886c9018e28ec0f0813a8483292c003820914b6213403b800314c2171c12081f10d121b1c5e985bf0b7a483c328811703b2121c172840d08ba047492f88210b390b0634395a48483000c5308a4b000e08248bf8a5a8413297c0188a6d1d1e1cec01c803f139e34dc25585431392320c120803d14e2000c53087a70f6e20c453286971d49001e525800314c200e401f8701085e129c52d8007280609042a18f81094a34c44988a5302eb))) (q (q (ReplayFast.packedGroup 6 0x31d6173884d16560f6c1b290ad08122af452a839b249e43ac18c8c7519f62d3284cc0d306aa333c61e85890b160c0c4b5914721853e161d38c7d98fa1ff2725c885199e284c59587a116aa034c7c28b4d06aa1f943f4856d0ade32347a78315074e2d4c84c8c3d0f422d541aa8e4b0fe5426610a8a13085e10ec38487fd00c21d9c3bd885912862d440ff87550eb2149c8b74e4b938e2e9c66787a116aa0d5459580d3102a284c2c5858f0fd215b42b78c8d0c3217b431b8639062a0e6c1d387fd10b207f484c8ccf01a61e845aa8355062a08545098f85169a12440948051109a42e41738aef19f609ac19c8e4b079215542068fa103e238fa7c2c3550e7610fc3fa89c9187a3e142c5465d8aaa156c426947124be25ec0e781f514f619727c2cfc90c721cec1aa87f51392273c6638d371a79392e17380d30fda2c146678c3d198e1e845aa884d1c963e145a6843f2246162c40b8c8c9f0b0b9c42687e30f3a07d4a60958d292a30c400b4e4b8f422d541aa80d3110a333c61e8a131f92163c7fc8589169a10ec21887e50fd232347a78315074e1f8c3f087fd0ece1dec3d3885916a207fc3aa46bf85ce2af41aa8a551656157458c85550ab621346288e4b1ebe186435f840d27962bbc89c82e91f0a272289cc355109a1fd439d84f916993e1658c8b2b187a333c7e48e131f0a2d32725c7670efa1e345a88b4d0e761b4472587f4a2673c543dd87d89bf7173c2408dfb2cde047c2e0512b93e62842894cec32b0e17d2877c2e921dd4466116910b8bb6483c8045105854a57e400b51038996188c3054d3986f234e287dc9d1130e4d22878c35d0ab615549e581d2904b43c4412936910865512878d36910861e9c1738379294e3cf462850d3a6863b4285fcc5121630b9ca3050ab83ee193c2ef8bd32932496c2cd47d5880e1f54205456392e6255474d8cb71306158a831c43f179d3e8642682e72b0a47aa7b8cdad0f5a2dba782c22d2015011e31980469d7b44043914e1595be034c5624dbf90b2250264ac0ab067530560d886cc980f005c2aa8687280d301600f94bc8133540404c4c03923243321bed2af0b890266429809886db203c8ca40a58cce246441a89c51b5a18340e089128133015c04c9021014a0df49768ae1180615f43ff836c980736f4858436d980e277a1b1ceb5168903deb3d8016814b03dcb4680f706c648dc04c8057168a15f43ff8f050f42408407b862f262a0f2464a80f91fd632645b4409981ee015c40a857d0c5e0db417d836306fa1ffc3d0866720c63854a6d809916462dc46d68835014a0f441e986a11f422184513911916d2079439187751bc9026604c8c1486fb571c07b437595a2034c55b436d81ee015c317836d1c2a0dd440c881d053e571c59180570afa1ffc3d086670c5e289c5b89119240e30f474d898314ae36b44e2921310c10dd64ef8e9b0afa571c3ff920681ef214c07b87a1101a204485f40f780ae199c2b585fb1d7a15f4317837501ee161c2178dbf20be3014601837d1ee236c4b5b4dbfa5ae4bb207bc05701ee3af41ba86670ad615f431788310f4e1ca4395846300e208346df90aa9cc3398438050ab8cce271441888350ad618bc779967912ce277c4ec8527123218340e0887d115e42ac5128589015a063c0b850ab8f4e1c2c333856b13fe2ba457695c50b0e2be453880a9086230143a7885522062b321bac6670ad618bc4ab8e9b1232277c40c881d053e18340c8860b09ee20d441889c506ea07043a2852729b6203cab94ebd81ee015c31790ab0f4215ac33390d31d7a27fc5748af315ea43c46f289571d363a4468687730eea24643fd8835138a18340e0887c9d7b015c333862f144a536c75e8e9b13be28f275ec0570cce2894a6d88310c5e203ca718ebd25f9434e02b90ab0f4203dc42990d2a1e32ba475e8af2a1a71c2c333856b0c5e4cac3a0968515f2255c7a98a70a15720448558c05101a42fe1bf93c4a1572044a6d90ab10a62be402b8dbd13be238c2ea9118a157214c57050a7915e21f2852c0d31a7542764c1909b990628f64078e1c8303203c10840f78afa03dc3ff881129b606048108853147903de02b87a10cce214c41880f7101e199c51e94da985b30b45c2845524bd42561d28976a11b48c48de50818ce620e26e0c33b1b8204fa837c571168941963a98755099a133c265827704f209d483788c312ae41943fd862723b941964dc9064a0df0be41c4885520cb20e433c887ca09f2f5446187530eaa0bdc26784cb04ea36327bac95711be3dd2826c855137220e2823c56b096132664b28c3d132a162421c8c98a087406c544503d967217b475e4eff941a1c8a635cc6b1dfd40d629d8347205f077453d502790a62dfa214c4290e01408642992f0a023235c43e500f819a03546c64fffa06e1d927fec85d25cd05ce17381730e513fbea8a8a529fdb0dc4aed4fe99636579c5ad4fe7838a244a62bd14f18ad139624184e49faf0384a5e81609ccf03ac73347a59d3e120434687a49fab19646624fc7998e1be2733c3791ccd3ede44e887a88ff11fc2a984c29f633c9c2394b8f809e0dac1528017049209b40378453098a143c2cc4a8b822a2e3a152c04f06d63ec40378a8b089609b41229425213509b613682a504dd3ec6229854d09893ea61b58ef89b2b1e843f78b54907b) (ReplayFast.packedGroup 6 0x513446e44df8b0e163c0638f2b0b050b163d0878316aa0b1458c84df15de0d4c55e8d9d01da2d3474789c919062e14516881c970b4f845828b4b0c324adc6948b3a945b0e6c99244df96a60d343c182c516321e845aa9293169a1cec74789c924462d44516875e858b1e0c3d0834d16aa00bc55e835315de4a4c0478b4d00da2d4c173855909be085411082c5169e1b3c39a8df5145a1d9c58287dd075e0f6c76b8d7727d90b1604682c4945b1e0c3d08b4b069a2d5450987ef1392273c6419223178e42448438b511ea246445a78a218d9e13ec46e44df8f422d543c1802f157a0d4c577808f16a61564173845325262d341a68cb1063e09a447d839b048a2d3c04587351bc2298c4e48b5119061dfc26f881d0c3214623c1c34d0f422d5456b835106aa2af43c18a2115de2b5c51685e31cce2a2c5c28b52971f178c7338a8b171d2e162f19104951707b45454a2d95de2e145168b4e970b2d2c3d08b5516322bbc39c87ef13921fb4582915116763b1c6568dad1dc227147f343098dee0c2440d4a2d82a22d4a3c1c7a116aa0d5455e835115de0d343c19151160a1fb44e48a2c950f5b6c9554a2d8f422d543f79041169e1ce45a98e0d16311e0e3d08b5506a22bbc59d8a2116961e0c7018b4e94431e845aa8355157a0d44577834d25d62d4a3c3c2e72d491e0e59d8b2b102a2d2c2f687831d4e2d423c1c7a116962d5459d87831d3632dc8bb8de1085e2d3482f8b528f07277c720875f901e2c12387ca2d10f514a605e82f3067107fe0ff827a861f066c5d5420389fa1fea0a6c9c90fda2c1464192150afa0e6c181830f07b6053474c86371f0a21cc1018abd06ce07dc2058435909a2d4a101ca130f422d544e48c83242a2004465830f13a232fc84c87ed160a15f4725804d20aa33020a6c9c90fda2c143d08b55190648546678c3d0afa284c40c8fd3029a16242c791410ada14048af87fd157a2484725844482132bbc10189c90fda2c146678c3d0afa4d1c0848817029a457c52a94b3062905363d08b551392320c90a8c3d138e284c59d814d259232bc6dc87fd060a230c20d83378db62162084c9c9199e4d1c5778203190648544e38c1f0afa284c40e831906223a6431b8f85018e16040698a5505da226c7cd900f167611bc9108108840727243f68b05190648546678c3d0afa0e9c40d881d16a60a7474c83190b0231d200dcb4f1392333c64182e900360e9c844831080371e845aa89c7174e0ba48a6958f1392320c90a8c3d0afa284c00d8239040621f47c28fd30869080e00d833714261e845aa89cf178e13ec6d68cb50fca2d2c1e482030ebe2af219bc239046a284c3d08b55138e2e9cac782e91392320c90a89d1197e15f439c87130e1e2d4c58c88331186248c19b8a75148e295455e813d1b5a56fa00dca130f422d544e38ba705d24534ac789c9190648544e78bc7187a125c3c18d0d0f62006c6d68529079a1ce45a58cbb169a2d4c58c884d16a20b9c3bd8f1a8f0715f4430887d10961c8c7c2889f195e20647e985011d02042a3afd58716a517963d087f316a9178639a8b4c8a6f1fcc4e38ca5195e2e62130c2e90fe6271c5d3914d1392333c641896b1ab2485419d8203157632bc01a8a4f2181080e3f989c905d2034c1018fb282b70de406e815a835b478c381414b9a024a8495f925702961e1c13080e5239a06b41e48d78835b0984680814b0f0e486c3bd878308ae48042f092bf0e0a213c0d642619a02052c3bd84572bde1d7c91a41ada4ae03948e681ad04c1052e92b8457170a48042f185e1257e4a8438282152af634043b38a872472473406390510a6e052c072939b2afa043c7a085e51b4a14bc1cd8a211702315c5724a219062390c8a7898c8a5f14bc1cc45e5a402115c5c2957b1a022a1c91c91cd24ae052c072957d257e4a842f190511e82329a0a5c457150e1c1423d814b04ba1cba29bcd0108ae55ec5439239239a495c29b8a210bca48042f18457170a3404abd8a8724724734828957d021e185c409523588ae1c1423d814b04ba1cb2510cd0108ae55ec5439239239a495c510853780d6550407288090a6e57ba510d2010bc6115c5c28d012af62a1c91c91cd20a2178495f92a10e0a55f408783c7144148b63f9964c84c3102c130840c9443204c427861714422934b2f825b081535e63259614950f34043ce921b08ae1e3461392572af614bc6058a87245a35e423d80e5239a192c4094d7988ae1c1468087290e5e1f2c6bc522d902214dcaf780e502f203140ec8398950f500c54345378a6e13b290dc1af00c64732904d4030e5514bead8828c82974afc22b8d01029657bc29795289fc7088c7f14ee580d6171c77252078f6e1f7280ac5990b36114c072806e922b27444c390fb1fa2244a1ecc3d91226245480a88bb26d9477665b90fb007d05f63b3879d10323bccb2780eb03e618640be8aeea3870b9c282808ea3570b9c204897b23d6073ca014135826a2aa28c7c73910f145d636889caa2d31b3c67782c91f45459e21986f4a2cb214c57c514b95ea084c5408af8914726144ef8e910d3e206440e88a309fa29e28a4cb8115fa592456550c98f3a432289cc48324f1430e13b8b989103246c4404f859f0a18a43128a0b0ff53e165098b2b0c6e1fea101c6390c6e333c61e858b062a0c4c8a382031f09)) (q (ReplayFast.packedGroup 6 0x1cce244873299130afc64445e5858a17927e9c7a116aa1cd41818b4b14260b1441a87f10ce219bc4e489cf19062f1c8488f489f0b201c5ab4f4999063a6684388dc8ebf1d7c17883cf058a1e845aa8303169628943f98671138e33e65d38c13a29a2a72554cb4d16a2084451b4a2d95361c0a4b1d19116a124b623687cd90c245f455446bf8bbe0d844b146b5a3f2405221ad1f91ded0c0e1818b5287d715d44b54303886a1e845aa8a2d15ae1a54509884d07d61d9c3e5865516ae0b1435f86190f9a1b24a6081f10d6a3c543ce94030fe22d445a68dff131a37d45a789c912b651bcaec8e33060615fc9cf47cd8cc6311c21a46558f961f344268793198a314432a81f5081a1b2416981dd0a7e005a35fc2c507d61d9c3d08e3716a91ad61f584350f422d540fa81f10f3a500c74c43eb87d63b0c58c43eb8d6a1afc5ab83eb169a3d245a786cf0f422d5439d884d086a1e9c5168ad7125a20b41cd83b5160a304c1759587157a4b4c4e489cf199e2f1c1898c2f018e29545578b3a98271ad435f8b57109a2d347a48b4f125a20b41da843505a63e14609899b03ba0fa2496ca2d15ae1e845aa86190c9e24b45958cf91579304e21a86b50d7e2d5c1f58b4d109a28b456b81f107da1eec4168c1316a13e1635a86bf16ae0fac5a6884d086a28b456b93cb0f7214fc5a88c13105a0fb44cd43eb909a28b456b87a116aa0d441aa8aef157a42b40fb892d27960fac4cd4f49886a28b456b87a116aa500c7a4835106aa2bbc55e83e321593d2621a87b716a21ad435f8b57169a28b456b8c13115722ac7af4c138f422d5439d8a130c32193c7688b2b052610fc3fa89c9198e30f497b8dc31549266e426899b1ebd1afe3d08b55169a1cec21a87a70d2a0b143f88831139e2f1c35f8b4f0f6e304a35fc83303921cec3679261218e13ec33f46b5909a10d43d08b55145a2b5c35a8739169e0b9c27c94030fc62d5c25f82c50d7d1ad635a87d716ad3cae1738cfa9e270fb43644e4b9eda27cc07d85d88faf213427c46b58d6a2d4442684350f422d545168ad7058a1f5c5a7917f0fe227243f68b05097e472243cc2e922991f5e16287a116aa1fd436b84350f4e1a544e78bc710f24c2c38d846b106220cc0e482bb0cfd1ad621a87a116aa28b456b88070f6e2d5c5a782c50e7239043f84435886a2d4c3eb8fa10d6938d62ae87d899130adc28846b58d6a2d5c34a8b4d191238d458c8e4b1827304c5a84e4b945a2b5c35a8b57169a32245188e4193921fb43af4e35a2a62d4a644cb530f422d5439d9153163128c616287a10fea2d523ebca2d15ae1ad45ab8b530fae156c9278b050fda272421a87a116aa561c6cd8abc8faf0e6c3eb87670d6a2d5c16287a1131a2d523ebcb53109a28c235ac43516a61e0c4268e35191243cc35a87d70819322671a8b53109a10d4869882d198a07d46444e3596a62134628855b0f2628c23c1c84d0f063144329855b0f261b241fe87de8f0721343ab90f3198a1f5c79d4757909a434c41694c1198914463aa87570dba13d42928f1309a110d63d08b55145a2b5c21a878306a20d545ab8aef157a4f2c2888b52925b211432786551da2194c1e096608a2321141738555262624b48584435945a2b5c3d08b550a222d5c21a8b530aaa208c35fca67160910d621a8b531c961f82288ce4b108a14443f08b528a230f2471a93cb15de208c582851118a2156c5a94511945a2b5c17488450f422d54509851116a6157435f8b190afa201c54690ab1b962d445a68abd0ece3314368873b03161fd44e489c7198e3c845d38a371c0a1fe45dd843d0866018407d88bc8a23194c288882c8d7f28b456b88450f422d5485886be90470f744114e358aaa2d4a6d2cb3b15de2af48f38f491b8d304e36887a116aa0b143f889c9198e2d346ea8c8314262d441088e1d1b9238d49064a2d96a621346d282c50f422d547208aef21e2304c3f882e7145a1f8276bd4450a6d304e5a987a116aa0b9c60993b70bc32d3c54085e09d332d3439a8b4e9c832d4c4268e410f4e20cc5d083c9160a0ebc740c2e706de102272cc1790a5d28b61b78a2c9c970b9c5a94e438ee61fea720cb5305ce304e5a9884d0fc23cf477d925f1826014432e4e359b1e38d2701c83d03ea3c520ddc1bb03d136e61b78c2c9b4b2d5caf68b5716a60efca32822b274935e6b6d91a8803b203c00e4c938aae5a6a5c2c08f0c9a43c442690cf0d862e141f688f118eb324c77b4b99863a166a5c2c08f05ce10249e5897d27c529f60fb85df17a6497c97f42c5858a1e0c3d08b5517322bbc1a98abd005e07dc58c8b5328ca29f492f8b4d0ab61cec5c24b998f062e645a68c5795022d4a5ccc2c50f061e845aa8b53109a0b9c8788b850e6a1f849db8b4e970b0b9c162884d0f060d343d08b550fde1f84516c7a725c11b9e3fd9468858b1e843c18b55058a2d343738aef06a62af411793b316a51b9e3c182c5169a08bc9828a7d16a50b163c1834d0f422d54162873b0e6a2c645a786e71cb22bba373c7a116aa0d4c0178abc89bf253428f42c58f420b145aa87ef1392320c40a85ed10322d4c3b9877516961e841628b2b16aa1fbc4e48c8324662d444e88987139e2f1c61e8cc7102a17b43c1834d142620741cd84df0dce10fc58c802f157a0d4c5779191169e431c27d90fb18d6) (q (ReplayFast.packedGroup 6 0x271c5d389c9199e006c5a78a130da212a457782e9229a25ac43e8a4b042e467c4ac8a5500f22c62254c7a116aa007456b87f3139e34dc4e48ccf187a331c00d8b4f14261b442118b8b160a2c647df8d3d1e41080e5a887a116aa007456b801b169e1fcc4e38ba71392240c1e488330f4e1ebc43e887b115e2344101848909525b6457744a9938e2e9c6d787f884070f2400d87a116aa007456b93cb10462bbc78e8b050ff20ce4098d1a70079042612687c12796384200dc01b16ae202c00d8b57160a04c408441378e6a272466389cf1a6e333c61e843f026e012c1aa93a9192e34f209bc7350d9e27246638beb042e08646c789cf1a6e30f421f84ad095213f42338aa5201e18c469e858a821304245a8801b1f0904263d08b5506062d2c0848b4d0e6a007456b8b0505d6080a084c10900362d5c3858303026e2c644038b5310861e3417396af23d65b3467f82d318a201bc72e882c84071ea436b939f185636c4b3e8f511b5a3c9c2d24137960a006c0988b5682132c1400d8b5702122c64098c80716a21e845aa830316961ce43f789cf178e272444286d718421ea44358c37230a59f47a889b917423e8c1028467127e36d2084c01b16ae35345a9401b803a2b5c00d8b050fda27242f2401b8f420c0c1628b55003a2b5c5a58a130bca27244e789d119062f1c65f89871eb636b400d8b4d288e440446e87fb0ce23d4c8b08947106a2bbc1e481c50d4a15247708b3b22be2af40a0849b10563b3a00dc7a106062d2c00d8b2b021217946d689cf178e2d4c1c08b5502622c6439c81370ce2080c4078b51230a21ac336c2bb1225080e1818b4b026e19c42f28dad003a2b5c4e48c831eb6284c1d5887d101e2d44023896f0ff504de6d88fa682630c0c22b905f20f22d447638db0821317941818b4b0c320424337867100362cac3d082c516aa007456b8a131392273c4e389d11906333c69b8bc7174e261c7ad8819103a1d9c1d388dd169a080c57782e9075621f442588c70ff622e427e85011a022c6439c84ad24524db409b8131062a125c0fe821c8407006c59583030c3204244e48c83103a0e6c763866316a60f6c7c893ed198207348d9410987020c0c00e8ad7169604242f28835029b271448a410986062d2c7a987a106060b145a58b5514261fcc4e489d1196e320c4c38e91103220746d689c50d3e0e9c101887c80371e845aa83031696007456b82c50fe627243178c830e16206440e83a7003604240a68aee82131e845aa82c50fe61c2c00e8ad7003604222e8c0fb15090eae1ea8ce8870b0a7c485894513560eac02e819b032e1d7c3bb401d8cda2d3c00e8aef070a2d441818b4b101e2c147a98dad0ba22d4a2f6c3af10dd17463368b4f0ba22d5c3d08b55058a1fcc4e78bc71392320c1818b4b142642442f6475f8b1e10fc28f466d870a2d4438585d116ae00743af8aee803b2d4c00e838512c500765a985d116ae40545188b4f06062d2c6d689cf178e272464187a116aa284c00e8b0521223d442f6cf491fcd17461c28f0c815702ac42a43858bda0c0c2e88b3b16960e144058b050cda34a4577466dad1a40521c2c5ed202a0c0c2e88b3b16960e1465683c925050e162e885ed202a2d4c1c291e70f422d541818b57058a1fcc4e38c1f174e2cec5a58ec7195a37b479c82351b4917b63d08b550606174459d874105f62d2c5098c57169a1fbc4e489c7198e320c5d38c1f19422d5c1628e1d1b92483461687f70bda18d41cd82151fda2eac98291e715de0bc4ad3833d03fa19b2650c7a116aa315c5a683030ba21fbc4e889870da22cec5a583bf1aaa495410a8b531bea210c3b3882d1d8e186465686a1079207846504d5595de0c0c2e88b3b1696202cae8466da122178439182f117ce19b484885e1183130b63b8829b13192aa63368e6f131a18d414d8c188fef18cc3b78e6e8bc31dc41d1898c8ba32d4c54085e10ba23f4a399ca0d174117465a9873306521d046aa83031016210c1df836f136e25ec1e493451d6e17444198017181620922f0c5e10e662d4c3a083030f422d540178abd06a61fdc1b789c9198e320c5408aa916ae0efc42189b70ba225ea554c81506062aa470e842f0c3241e42f645e196a61ccc1c28e170e8235542f0905116ae1e841818b55058a1fcc4e48c8306de30b470e85bb0bd9385e3d08b551632014439d8b4d06de0b9c70b43858f422d540178b190e760e145a6505190162c14a3687290bc13f4e7e98b189aab118c39987a116aa3554240802f169e405455e835320a21fda6aacb53150235545a790151632118c3d08b55169a3a3c828c9cf178e30da7e9c36f20a135567e98d5506de088474e8b529aab121c58c836f246e2d3482886d11aa941463d08b5516ae0b143f989c9169a1cec9114fd38f422d547e9848709022c641b78247246e2d3439d86d11d1e27246aa922316ad35563d08b55077e355418f808b042a25645954fd3846a118c3998b4f202a4ff45e389cf14622d5c9b88e648e673f4c3994d9586ba44b46368407024259fa399cb4f0e6608d48288d95139e2f1c43550519fa640562f08b529fa71ccc1268aee8bc31e842f08b548e672bbc1ae945727960f241a388330f4e1ccc5a89185169e1224957473395de515c1e4835d24962c145a993cb253e1ccc5a7880716ae3f4c7f3ca811699) (ReplayFast.packedGroup 6 0x28aa803c65721c93fb634491fe9fcf1244b044fe5998a5a8a7e9d60d16c13f06b178b469f6f52dc3e04fa7a8422c927c2d36716a93d76a0f89a893af275c5154f49884e43e2786c44d21cd3bdea018cea9c4b3dfc8178e248c2f185c00d4ec998e22b5a763c7391c7611b44e38c1f212640743d887b31f6d39de95596db1ccb09247124e5d9c762b42720cd0108ae178c4fa879c9ac317142988d610919389608c836b068d387e16f87dc9c2f2bf49f9881881bb52f406e421384261fcc8a583531585015e02b90169bd7015c8944ddb80ae45226e4c0572459371602b8e1e9b5f015c9744da580ae376a104c0570411362602b90f680a7015c029485b80ae216a6bac05726ed355602b905c9a9b015c962402380ae008a668c0572775328602b9616992b015cb264c7b80ae599262bc0572c252e5602b8b949887015cae74c2d80ae3f0260cc05728092ffe02b8bfe982f015c99d4b8380ae4d825c0c05722e129fe02b8a7e96fb015c8094a7380ae29ca5bcc0571ae917be02b85ee96c3015c5b04a2b80ae28aa2f9c0570be52dce02b8b7895f7015c57d484f80ae213a5b5c05717012c9602b8b248bef015c2fb4b4780ae2d1a2fac0570be917e602b85f895c7015c5714ac980ae2b225abc05716e52d5602b8b6a96a7015c5c14b51998e16645a7c42f247d2d36135837900a12d2e3338ad6967727145f84b2b901e1f0258cc02d1436287c5058a0f0e6a485a308c60b0c22070c7f24b1195ca187c56c44f18ee649bcb3c898309e102d67648571016a401c4a789530c1927760458ef7188616724a3ce8f15d1239e2b88eb8915f166c2cf85c92379214e39d843f1cbd20465ba8afd2a2e2db2406c6d30daa30623c5c04f0bd2444a3b0c05715f62d1cb038b108973143425c855e8bcf015c5be45e581a649721fac2ef0995037606e80c487cb015c5c08b4925ea16b46f88de0850f0a1c1f282d486ff161c2c480d118fd0dee388883086ef178c90043738e6a1ce456d85e515a1015e02b916510220dfc1fa4057ab8e015c4298b7081330efc19291d880af0dcc4298057013233441bf837b0bce2d7c1bb80570132006c4ee88350acb0f24b69437780ae026442983770ac90dee02b809906ee214c2b8856500350dce02b837301320dec63d85e790a62d121bfc057013233441b98c7b20410dee02b809919a22044a6d85a306fe0f241e7916521fa08d4810837b0bce1cdc73b45e78e16214c02b809916d23dec976437f90a60dfa04cc0570f1602643b09026880b0e6c3ff4057a45e214c457840500ae571c47385e722c91ffeb5d882c8bcf408440883f5944a536a02bc85300ae203402b87ff07ea239c3ff40578bce1e2c02b801b1022536c4a38c171656409c874805700362dc41bd881129b62d148c68b1915c12cae71280570036277640894db128f46c48b2483b8fda2b8202bd50100ad179e04c9027100e0264813883b2a0215f400d856b1022536c5b8894715c24d5c5bb437b86f6179c58a80991b11179e1bd85e710a6305c45745e786f655e48b2922f204e02644ee85e7166927761bd809916522044a6d8d2916590dee429837b13ba2c8a58cc7ed12c92c1623685711bf12bbe54c861c95af203400d461d9b8a187430748099012006a55ec7551eba1d4a1bfc37f1452006a1bfc80d06fe20ca485ca411bd9204648588531021083e107962282a7054cb3f4a85a02209ea52ad26f13d1242e202890a946330fc56c4a139c8e2cf2408c811101e0dfc1b1801a93d3204400d49ab94522ca24bec51712f9258e2b894eb0b5d141e283859e928f4aa459a490b9016409c04c812c915f409c04c8b3490df036418b47c1a9b62c42265c4cf0996363235aced30d690ac617182b08f431fec90143eb94a60bbc1f5400d847a08140068db48ebf48a46f540af815e3252375ccb505e202cc00488888bcb178c68d45498fca1bac98644a984fa00f206bcc3d198e161c2c787e50ade035c44c884705360a7c37d4303801e22f2162d5f30885080e6df84d08263085c42c401d85de216200dc13116ae007456b87a116aa0b1400d8b4f0fe627243f68b05138e2e9c181887904050c0e1818b4b0f4204c45ab8b55058a006c5a787f31392320c00e8ad70a923d6c5098b51008e25bc3fd87ed160a12a427e866f10f9152600e8ad702622d5c3d08b55058a39043f9407f8ce201fc41844fd9392320c30a883089533d4c101c42315dd04c6098801b25322d3a098c13115de289473241318606198c763813100362d3c00e8ad70f422d541a8835515de2af41268119254e4a2c2e241318606006c5a786631d8e080c74f813115de3e44028801b169e0d941268c5d16a504c63d08b55003a2b5c00d87f3138e2e9c4e4890306062d2c337867105d2202c58283cf014e3db48a6887d10f622bc46881308407006c5a7866306063b1c5a5866f0ce2201c5a8820309522d3427e8a4915dd13f659587a116aa007456b87f3138e2e9c4e48ccf187a0c0c5a5866f0ce2284c174914d10fa21ec44e84fd0fca1b7c36e952113d22154066934705360c4a27ec93f003a2b5c1748b2b110a333c1818b4b0cde19c43358663142644bc4b5856d149613f4094810b0676125c41796b889fb2cac00d8b4f003a2b5c18187a1157a43dcab580f903fa125a254cb2b0f422d5400e8ad70fe6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d406248a19c363e4429d8e248c27187c4f4432585d63daa008c7e90fce0e345aa8b6116e628ac4508129002226a476a87c104120be41788f7716d61dc43b7862f0c262cec5a38daf17be25944c1832522f12cee5b082eb15c639ec896461396d626a45b0862f05d62b8c1b382f105f204a43f487e7178625944c18f510c263f4459d912d059e1a344c88ecb079249ec7fdd18516ad2cee3f48b471b5e2cec2d74f778f820bac57183bf26b13b5676a8afb05d2416c5714ed593d2202c5b080111352186c450915f1b5e2d1c19481290fd21f9c5158b6b1a7625944c180b51f860c964e28fd124422fc2008c8a10fd20e345aa8b6116e628ac3b380111daa0c949f08ae305d20bb41778afb22be2d1c6d7880b16d61dc430f8f769dab00441c68b55114227a4192c7c104120bac1b38ae3223e03b476a401191420c9432389e90f82082400882eb15c50c961c68b551ff61f041758ae3064a204a7fdc61911421fa41c68b5516e628ac3b393e115c60ba417682ef15f6457c5a38daf10162dac3b88f779a023fec5928dd3099621443058f7720f922864508afb05d22b8c104905b871a30cc5aa4e698cce228a450c8a120b639a4571505b96e62dac3b88ac90fd22d8451582eb05da0bbc3e089e90c3e199c7fd84cb0c1625544a9898313c620c490986149ff72dac3f48f5913b220c448c96c49cd30e347348b5491430e345aa880b0f820bac4508ae29807300c4ab438d8dc2310c1c68f6a9da732d443e4a43941a20ca415c8432875196642183b51b9e472c41687bd27cd0e363708c4314e60e322c6c8e314861fec2c68ffb042e292a1c6c76716e61b8462185e7071a1964415468d8d1a1a2c00b458d81aa3a6c471858d0de63fea6e7c84323d520ae3b686d116c220ac3a28b97123625cc404861b0c152e5e2b5880890572d84515882b10112bbe3778f25172d20ae2b5861b123620e44b983d107a6373c3054659870208241758ae30cb2015c1df835d14e61d3641c83c9136d184e07c81190c2519661758ae310860efc51946139fd62d1a1c6c6e10bce310c1c6880b0f8229cc42187672a8a20e41e78609a5322bea1c6c6e11886179c4d4880b0f8220245398b730eda1b445b08a2b0ece2d5c02b865907360efc6288ae305d64ccc57d883907920f441e986092d6a246c4a989a720b634cc3ad838d0c2518263b6876b0da228ac2b88b47200e2c9439b8609132e20ac913460992aa22143a686090c062bba3a6c95512060e4c3a682790c39196602b8843105a3b4c172865901225b3232cc843105a3b4c172865914e642b404a90e721d20d943ff50e986ce383c20450e7a36a1034204837903f142b6421882d1da60b9432c880b0f8229cc8568f4d15f542b69e592caa1332dcc7538b56a017072c3fe4f6b90161f0241bc667106d2bbe3ad860b04f215dc5774bdf92aa2f7c267860a810b11bc21c808497bf25544b590cd05ee2a623c8c0cb18fd0b8e4298b68859b2d245b58ce316710ac630d8852844f0b8c11387db059a08b415842cd859a0a42397d11922161e448054719820a2152132c36505ce41ac716840e84bf561c8a7425b85f60d547db87ed159506c62b591271f3d058e5a38afb0f8235542b88a6e82bb073c0ec89a52baa05740b141ad86f210440d7815e82c701dc0488093035a058c397872b26521c043ae965e835b01c40d6959882bb07640e7815d00ee07540ee8093079209940d8816384b609740b141b18e061c14651807117be357439481b10f4e097a132c3c91ed61cbc395842b003e4ca43d387010362097e8c98f41107105760af815d04be099438c503594f648225c6c119171a40d47c7509585d653fa849c73b2c313a0e2e796db2352005a167c991059e44b2406c67d2a323b8202fc7e51019016e02d805e99330bc464c49f98ce627e2255c7410955000617680008c231fa430843358fce0cd228ec66b0a3934963f391468d2715ac8d645fb8bf61a4a409c5fb10251a3e2fd868e8cbf17ec32f465b8bf6196a276c5fb09d913a62fd84e880374e2c00d40f581ea006a0bdc17b0035138e271801a8c8f191c00d464b8c96006a0bbc1770035060e0c1801a89bb137400d468d8d1a006a342c68500351a0e341801a8d031a0400d46458c8a006a321c64300351906320801a8c7f18fc00d44e789ce006a345c68b0035136626c801a89c3138400d480d8fce203202fc4ff00bd32663f48d2498530bac61444f18c6613c24fcc571193112ae37084aa800300044fc4b95902a2e52408c81116d521e61a8887894670dbc8d5402180423a0a1fdc5e31465026e1fd809a886f471421b4c7b96a631ea844c8152abd021ea238086a07b4e3c2f34f838bf640f25c2c3a3212928561b78b848f4b1e947c142a58bc60a9204ec2eb0139159e4268a14854f0d9415345618ac2159a82ec5cd1e6d415615794f2891f109c24750518ed2539a817d3e916d52c6658c8a2a966f176c59b50278ad6440a66ec73519b9403e014900e820301640804fbd9f7a2d5a35ec6bb0d794086422910681870dbc0614c7f805a31fa60ec02b18392f760168bdca02f1fbc5b55015adb64cd2733c5e31ccd1f462e487d0a0270d74a1641898f7a062269fc35f2ccd0aa603182a893df21144f74bc18bb62f021eec36f1a7d0b5e1ee82d6a02337ec8ef4d2f9a5e) (ReplayFast.packedGroup 6 0x47aca76914783da500a894d3cf15f5449e57d8af9223f453c12f943d110e3c7c491511990860b9c8e58793198a314469c511395f20d441a98ae11e4f00bc5634df38ae23ad44e2922123ca37cc793510b8c7e408a883c7f3279a2b82882cb4706aa2aea7a4c0110bcd300e2e38f48929321644a4475b8c4e05ac6018586850718648ae8642849f49643ad42298d021a1cb6d86890e5e171c8908599200a343c524937f049e204c98d82290505440e8c489e8a1fb42045a350f9a3122d1a879c67327c943a65b98db116ad41869f78bc49f2301b4034865e8463123468796a10b3a08c49184f499d122d1a696c17703bd2f0e320864500dd2a360288baf00dd27f676180512ace5b323add197002d1d2e0f894028a7f41acb6d41918aaa14fc3ec40118ece0644008884d25320b9c3a4d06b2d990e4616f82d10fbd06460c8839113d11d162aa86830d911c1e571884d15f60d3c1738ac913b6208cac3439183220e445e1459187aa21821c8c391168e179c1088591032200443b3870705ba34c400b8733909a0b9c0f88cfb2b191c1e2f38211032200443b3884d05ce3b0c67d96cd249e4fc487b81f522d90e462f382110b2226a457d80110ece19cc1c8870711d22b8a383c6730c4a27f456485d5989e20e21c8c59113521894108856b16e62bec3b387430e8a23a43058ae32a7225ca0c8cb73151a2dac3b7877104121f042c889a915f628ac1e781910c4a1d241c883a51742289465a8dd30f5e19e44304191951a2dac2f382090f822bec0088b730ece1754383917f03221d0c5d04191836e28ac3f589090e960f3c1ca838f03221ccc6e947078f822bec1e78ffb16e517565468b6b188600442f3884d0b2226a457d87670ad22d1c34087070eb634b47a48e35270a17527a4c6810eb62bec99e85d49813497c2ad94068bab1a043e083cf109a26a43818c0903ee4ac43208cfb0c2e0ff420180c10baa0c845714c09909a54dc03782e529be1f6c16996cc8eb72134380917f03e254dc9584707802216444d48569168e1a043f28a8d16d6310c2f3884d04121f045b98a2b0ece062c0fa86452982374c363855d148e174c383870122fe4cf40bb86168e0f2dcc13c8afb079e2d5c02b82390e0e185c0b38a97072a1714482846318111c1e263933d0eb61c1c4d38215111530ee2e28c3b0b793cae1a78ac89877174c07c8ac9069e0cea215c42b20c117563e081671d564c3c2df89050ba6238c2ea8ac8951b1d9c00885e7151a30ec3e04a8d8f4e43ca3a5c74717411d262b58fc512361b7c3a5874915325a3a1c8c90507220e3c0b6816b0e8e09dc39188390cee2182522c6810b7d16462f387671e92164438046c18dae11b4b1c45eb909a3caa2c8cf4915f600443b38459151a2dac2f585c70bbe2d1c5648591249e497c3e08ae30fda0d3c47693d68b23177c56485c7168e164457d82e7020621344ed87db0fc6357435786c1081a104441182d3069a1f0400b93d703aa23cc52286168bd73d2400887670bd63e4487450f7909a42c417391eb00a25b34168826aa1d3116442682e723d64ac4b6682d31e753e4622c8f9121cf19449584f91a2fe07c442686c705ce07422f5c0111e921d9c2f584590c7e166c9af87028bd711645468b6b24be2b8c92787c10fda23b457d8a250cc619cc5a3903915c6213457d90d71eda08d41a6834f05ce17ac5644f499e922bec0088767188635542f3864f1b96202c40487c104120f3c8558f5f077e2b242ad8ae3069e3da45a385c71d2e1664a05853b2db6343c3df96b09e9300443b385db1e92310c2f388410c9e372c2ae859b035e406459b4f4980221cbc2f34ed58c3615acaa44b059b5e2c945828b4686d334041b44a499c364f447c8438d885e53d2107c8c30e8620c2008c0110bcd056e0f9815a80230e345aa8ed50ece083c4d4801116e63d245248b471b5e15a45aa876716c21c0421790e916d618bc87394f4a1d3311c6e750e78e8637b2524c3c916c2292457d83cf0f821c048739543089a493c0bf50e79a620b9c4f48f810cce311c3ee50ad987e27a25a6c2e7169a3a727a4cf491ed736bc41a4f4985ce2d543b38d3110661e9c3ee8ce51f010b763df824b05ba1cb43ee8f490e013b5676a89e91ed5416e11c90d69ed71f041c68b55041e3b545b98b570dae015c4d48b6110122dac2f3862f15022b8c5c1951b13c215bc2b68831106622a4338866f1de30f4476ec85700a6250ca824ed59ed62dca107c38d16aa2dcc3b38ed516d6179c3b8876f041e1f040728b610e0211645ab8a2b2562062c3fd91851b5a26e2072c7c116c2052c6138f7705ce4ac476080e51de22d1c76e8d2917122bea778cec11a62302c7c080170fba46ec3d38c3b97422bea107ced516d6179c1c68b5500222d843b3905b184e493c7bb80211a62208c0bfd50f25623b0472c40219eee309c927814b16e628ac5a3802115f630cca8782e725623b045718edd02f20394485852f018a23bc1e483df01f20b6c11a833e8043493c38183db1de20084107839902fe05e4a0195c900de1ca42988c3aa0b72dcc7b589e8846f1b5c4358f2528b208dc0064a85856e2a127b5cf6b16ad3dde22887009dab0e3476a8b549ed73c5c5b04ed58c0a179a765ca29168d38964f487c097bf199c4f44bc390162daa59dc7c104120bac9498ae281eb)) (q (ReplayFast.packedGroup 6 0x1d9c203840f2b0e0ecc3e488350f82198c6d790b5055e09cc419801722ae015a718c8230811387e08b8e178bae2692157c1ed1052045c15794d703bd028602780a09a5b0b8415794609a231224ac895b7046a58ec2e248ad915a4f3c45685e698b71224a6e49bf878634e2456c76702fa0d34173878d0f3a1e3c3bd845b115a2b8c5b0834f0ace2b22456c2e702fa0d348a783510ace2b6222dcdc503160b9c04a817d08b6453c1a8835315ca26fc6988803115a3e9a4dfc1f302fa0d34498cad511d732b469483c9159e493c20348ad93f62b748ca87391c7627244e789d1190622145e38987008e206cac495151ea60a5c47e445b869a2b8c1a78ac903e60f641e08d311ff50f661e483cf080e493c3e043c18d2a3daa0bec3c115f20b9c4df88ad0d2a05f41ec87a70fba23ac57a845b1f0123ae45689bf07b23e9c57d893115fa2b341aa8e3b0f52219c2dbcad71b89116e0be8af905ce0f643d383fe87b305f44df8fa715f622b449883c115f2453c1a683d92432116a1ffc8eb0fb90f664198afb229e07b40be89bf1f4e22b434a893115fa2be41e08acd06aa0ffc00b82b305ba2bd471d89c913a2320c3f689871eb60f64338883085bb005ca0182dd1c3e309c2af43ff915a2be41ff8af51a6237b47e043ff937e3e9c57d88ad12622bf45668e3b187e0ffa22dc69515f62bf41738acd080e20c4091866708b634c457a8e3b07ff0ffc4e4445b87361a5457d8afd159a198c0918667034a2bd471d89c919061fb440e8ae70c324fcc92784591f1106966058017022e077c2df85c5030605dc2e6848725aa01bc22d954c82fb22b457d893107822be44df8fa7229e1e740f9817d13be32dc71d8af518b63f046988c0b002e045c0d28833187e0f243468d2c834b2be41e08afb12622bf44df8fa7115a453c0be89df196e38ec57a8c5b1f8234c43bd8dc50f3a07cc0c5876705ce0d340d284070792208c2db4c5b95f6453c1e08af9115a1e740f982e7069a37b465681a51c9905f63b3869515fa05f470b45b78f5e1eb45668f1d15ce593c63890b5255a276441a87510386230c43e80bb204906961a68afb229e26fc57c83c1126222b434a879d0f1e1e9c607877b1b8a1ea457a87af0f5a07cc0c5876715fa2b341aa839b07de06bc0d283b310362b9c4ef89e3193632dc4c387ef1ea222c443d889d18b634c439491d10226005c0af85b703bd316e4df8fa715f622b434a8acd06aa3f0409186a509324072607c2e7035634e475983b3268922b657d893115fa0f0457c82e7159a453c1a68af1115a07dc42696a50bd60f249278f351e3a2b9c41a88330cc61e9c36390af23d6174c3b3877b2936593c85a8dc513be30163a8891a92630f0457c82e7137e2bec566914f069a41243c6911913b624c457888ad03ee0ff4b5249318d2a3e02120d27301d60902309c3b1076649ca1fbc5d32cdd0f0657d93cf15f62b341aa914f069a0f0417396a515e226fc7d38f851d1e0fdca538afd0c26219e333861f23b9184e7c28afb137e3e9c8a7834d07820b9c74789c9159a0fdca538afd07ff1fb44f48ae687ef3e1457d89bf1f4e453c1a683c105ce5a945788e8f13a2261c4e48c830c320ffc0f081ed0d4e150c1fb89b715fa206470e8767095b1eec3ee43f795f6453c0f9861905ce0f241fb84ad198a316c43344ad95fa38c441943ff9f0a2bec4df8fa7069a0f041738e8f1392320c566841110862bf43f68e1d101e2b9a1fec84d18a20f0c1da8cc52d66156c9a292952d12266a1e0cafb279e3e141fe8af50d9e26fc7d38afb0e76453c1a682e707fe412488c8c510782150c286850f1e7a2fcc3d380491a2211b47e08f891eba10fc25689331262331c5f68beb111e1c721ffc2e7137e3e9c57d873b159a453c57e83ff15e222b40fb884d078a208c6078ae687ff2bf41cd8afb159a37844e48c830fda20743098ae687fb2bec8a7834d07fe07b40f9840107da0ff4894940323d63cf466281aa87ff3e1457d914f180a0ffc89489c307920b9c1cd89bf1f4e2bec74789c919064524a868c510ece206c57e514985ce316c79e43ff937e3e9c57d8e8f13920ffc9e741558b3e05542cc43ff87fe0e6c4df8fa715f61cec566884315fa1fb45318ae71b8a14149274c0595f63014836912784be4f3a836c091012a56aa602cafb180a21349e74c05980a01244df8fa715f63e1439d8acd229e44a412f82e7078a0f24411801715ce077479a86c9215e150c2ad8f5d18a210fc57e84ad0fda24ca79ac06318b61f6a602cafb069a01d45c0c2e7279d043e1e1810e90bf217c60249bf95f64f3c57d914f224e013c566834d05ce248c138820d229241b43ce86ff03e62e043ea8d3929da1f4c4df804497032bec8a7912722923904566834d20da1e343b38e1713be326c3ce81f315fa3d740d783b31df23cd457385d701f22e047e081230b5d41b6720952522a2248c02782e704e2083457891eb0fba210c2a185530ab22bf49fd804500de53b40f98407035e0ecc77c8ae70bae048c836514995f6453c8a8834d1246013c1738271041a2b347c28bf32476560c8a4515192460b9c16888030f7a01128a4d149009e0b9c13882152bae154c0228af515f61cd457e8cdd0fde08444e4880f0fda2b9a8a5c2e7012a154c8ac8802a293248c02782e704e2083482489b70822) (ReplayFast.packedGroup 6 0x5f41a8815b15b20b9c0938309069a18bc40e89e3130e0f0416381a51f4e33f48a8880323d602542008164834b05f41a889df196e2054093830909223a3c71d8f8515ba097c20083ef1a6206921e0c8311a861a7a0d2c6630cce069212fc2e71b6e47ac1e494bf2805056e093825f109a0f246db4127861205f41a6876702b63e1415782e70f1e217c0938fa706a21cec57283c115b234acb5243c1824e05f41a88309055e217c57289fb02b63e141a682e70f1e3e9c39d876702523a3c4e48867198e320c40c881b288e373430c86351eba04c4217843307823c546e2920d053630745d587fd001212cc6948890878303ac2cf41318dea1bf436a829b1839049e0938b6102620c24157885f16d6056c5718f850ece0f0424e8f5c87830c24157812716c20d34173817d07821dfc78a81f307b23b221e0c309055e217c09383c116c204c45b5834d02b60b9c3c78b2515c628ac7c28767025205f46e28d55094a1abc4c98bbd131e261c4f08a412202511c7ad88330ea30f541eb88fc8d5f28dc37d8737042a2d5c13494dd048e092c243928101c205d2252cb61164a0ba4515834d168e36bc25243c1824e2d840988309055e217c5b5834d02b60b9c3c78b2502fa2b8c1748a2b1f0a1d9c24e89a90b9a2d1c6d783c11b8a3554252c90b1236263c49a85730aea1bec10a821704e220d442a804907aa0f5c814887c87830d343bf8f1503e60f641e0449d8c5e37344ef898f1d36161c2c787e5061a1bea249c7c123622b5a0d1c06d17e5049e0988309055e217c5b5817d15c60ba41a6815b05ce3e1442681f72b0e5a94696806309263d74093885b03463c541e38d55104653d4312874483470c241a6815b1f0a0abc0be8ae305d204c4173878f10be5a944268d2d09263d7409385d3168e018c0fb8b6b164a44741d9875d0f821fb4499849d0d92150c5f981a300922d5c79984a4893b1abc3f0412785ce5a94031884d1a5a561c0fb878f164a1d9c86791e10d9a01bc92781dd0aaa06b41f48a7b04d248ec093906d0d022d5c2b586cf0e6e1e62249c1f70bbe2f4c9df4131869a0c240ad82af05ce1e3c2178c57026221340fb96a50bbe34b45e980631eca01ba0a3c8e7168d04c61a6830902b60abc0be8ae305ce1e3c62b8b61164a3e1421e842f10be2dac515812902621734498814710de3c546e2849d28de1d442498ec51ea61a9431a8d48893b173439b849d16ae0194605868d1e6d21be03581f307b220d20a3c15b069a0c2415782e70f1e315c09885cd10de1f4c3e48b61085e2c947c286630cce3cdc5ab8737028e118c56b8750828f17342e189f512fa351403781472bad24c60ad834d06120abc173878f18ae04c42e6817d15c62d845928f85087a10bc42f8b6b14561d9c4c18c83110a440440c8f5b1de63d4c0308619128616840758f151b8a355430a883128861d4a098c34d0612056c157817d15c60b9c3c78b61164a3e1421e885f16d628ac5a38daf026226144c18c9b19063d4c8808f5b195a27143fd832d10fa22b623485b2826336bc5a3834d0612056c157817d15c60ba4173878f16c22c947c28433087a217c5b58a2b0ece22b40f081f31e321a9478a849d1b8a3554485946f1236263c3fe857502621bda456c2af069a36bc4568ca70fa922b66d78b4710de0d34184815b055e05f457182e70f1e2d845928f85087a217c5b58a2b0ece04a41cd8401103620d41ec89df13c60cb41ea83d70efe263c64d89870b66371424a8ec51c0a18d447e486f869a0c240ad82af02fa0b9c3c78b6110be2dac592876710de0e6c40d89df13c6326c4c388ad168e36bc65683c9065a270c2d981e11f9d22b61a6830902b60abc173878f18ae018c2178f8890df0d3418482af05ce10442048d3903da0f2478a8dc51ed63fec69895aa90bf0b9c6628843137d20fe5828b568f1f013c5f982ad04e11d4618482af0ea22dac0ad8d551b8a2b8c7c28767069a06cc4cb8c3716ae53746988c0b090e044c00b85bf02ea198c0708831048e318a3a8cfd51f110c260be914f1e562b8a157d3cf0bcd070e6df916e8367331c641830882b7070c42f815a82bb013c77c89a51fc64e6c23d8f0c82b71d440be81c306a2453c456834d15c24654173879d03e606cc0ad815d080e097c1a781af159e057c1e78835058e044ca6e415d82ba40d20adc34d02fa22b40e1914f06a21d4457091950f1a2b940d98f5d0f3a07cc0c580450f1e37143d787ad06a621bc00b81b71162056c7ae817d06a20b9c8a7834d080e097c1cd8ad90bde18bc41f82ae82b7011495d878f0f3a1e3417387a71046076478e8acf12625a942f787292b8a1cac038825d02b524c61e48ae50f4e1d9c1cd83ef1036303c4ef89d90ba6240456a838f0ad23012437c1c302fa0d443a891950f4e47420d9c79d03e61e3c1738a6b15b206cc2e6893083671e7407581f302be06cc4fa87d50dfe076453d8e9c90bf1dec9e747519066070c0be8351069a453c1e483cf159e4f3c1a7c79d03e60ecc3ea41658bae013c70b8e1f02ca005c42f81af2569070e45686e102fa0d3457182e9069e2b242f382e70f1a1e743c7877b16d607cc1ec8dc503162b2451587671c9a208c3e083a114a24ab485a883513be070c13a827904ee20cc65a88e310c221f43a88893118a246c10e8a4b017621ba726c1f305ce))) (q (q (ReplayFast.packedGroup 6 0x4a40b78777120a241c484898f1236254c4f28dd50ad626a4165807d0f6608ea165c5770b4604a430187bf036e19e400b82cb0eca131c842860f0c323e223dfc5d910f6435c44e810a8c0705b40b5860310fa207c3ba87fa8eef2b8c3e087ed132e30844768a2b182e50740b6827304761d943d984e910f6104c44e85d90216435a0b7c57902de344a12bc5d32b0e1e1c17387bb0f723eec34483df02ea170c96a935f04ae09a200fc5d32b0e21340fb81a305ce47ac09d952d0ace1eec7dd96db02ea170c0d6801f09190b7606b815905ba05f2357c7ed1655124ea238b931ba912261ef882885bb124c5b041a385ce1d740adcfab0a0a3d8490341598bc60abc06b812706120d34357875d16c21ddc0ac81a30f4e500c3df8c3f022e0f7c346815a83470d341848127055e178c357877702b21d7432c80d716d62d8400882e70fba150c0d18823080e0e6c40d89e3130e01944f441a389121ca20acc75d05ce07b4a0187dd02b214cc34789e882b3500c3ee87291e6e12247b0815905ba068a3bbc34d0612049c15786af0eba035c00885e302fa1f0441b91eb228e1dda41bc3cf16c20b9c571884316d62e8495691b1106a1e9c0b386630fba562c39486170a1e3d823bbc17d01ae1f041e7834d0612049c15786af0eba2d842f182e723d61f8ca8689c30f4e500c81b850f03ba075441b86168ebb0b9cac3913d0ace500c7dd8bf48d5f035c0be80570d5e2e843e04707915224043a987551a9a149413b867e85c30abc06b812706122dac38381f705c21c6e1fe95868e0f035c3e080d716c22dac6e28b5702fa202433393328db3210c1f6934507d220b49f392948d5f035c02b82af024e42b43838b608bc70abc06b8127061205f41a68039008a2d842498057187e2e847124493901e124a04dc5e31cce01e402781f7013650622d8c84505c25accb4d855718a10eb6318862d075a211c48643ff8bbe4b442cc432b9e4a08ec36c885884773c9438e871b0476335a144c1cb217a21620edc5d311cd060e1118247051105962e996db07ee16c20adc18303bd04ee7bb8ec101c204ea06bd3cf07fe0cac0be835101ae2b3c0ed815b0736049c184834d05ce059441188292806005c16e824b22ae025c74e416583b60b9c0be835107fe05941638ad902b60e6c0938309069a1ef43ee85430a9e1abc20381e103e61a940378985196e1fbca87875c8d5f05f41a883ff02ca0b1c653416582fa0d4406b8acf03b605941ef882309124f3c2dbd4030e510596195817d06a20ffc56c80d7159e059457281db02b60e6c093830902520d345c084091052213ca0185b70fde1d7469882dc8b6f219c4f443ff82b60e6c184834d0f0e4f3a195c1db024e0c2402293ce81af035c9e7415d83ee17a40ae40d786563d740ad817d06a2059457283a503b60e6c4fd8127061204a41a682e72d4a2b6431780451f4e0ffc7c2843f0e763a3c42989c90fca47cc06b43ff83b605f4184815b07360d3417396a5024e01141ff8f811d250ffe3de83fe808b0114049914a865705f41e793cf02b60e6c1a6830905ce5a940ed817d06a220d4331905d058d05969e7817d06a20c240ad839b069a0592170c84528c220b41708ed083b74f3c0be835115ba056c1cd812706120d3417381db0e721cd47d38f85009e4544a928803256a1f740f9855900dd076e0be835115ba0cac6e291950fde273c5e381db26150fee42b89ad10c218bc6e6829f070a1ddc8488373916248a2195c17d06a2056c1cd834d06120b9cb528ad90252201c3f78ae510ce2b5a0edc32b1065056e0be835113f61abc1b9886f1f0a24c456c815b15ba46543d987b1100e1fbc57289c91906256c40d881d1ea61dd4424415ba79e21bc7c2817d06a224c456c8309024e056c357837303b63e9c74789d1130e1e9c17387dd1b9e150c572806514c616da0edc04f0bc622d4570409ba416076c0ec8bc100de0fec04d94ca9263049c35787a7227a4f3a475ce8f1392273c6418bc7103620747a987750c6a2372473d6db2b3921be9e7830902b6049c7bb8ec101c20dcc35787a702fa0d441a682e70fb61f7442688430a862b6457287ef139227446418987103a18642cf907708b22b541638f0911d50dce35787a702b605f41a8812706121d747bb8ec101c20dcc56e814b2a1e49a4380845915c20b9c3ee8f610e511d760be8351024e0c247c28ae10e761cd417387dd1f4e2b742a980448d5f056c0be8351024e0c241a6875d10de1abc7c28ae10e76447c7d346af8bbe07dc7bb8ec101c21abc2cd48b588fe0112437c17d06a22b645d0883117be2b3a3aec75d10660f24893475d82fa0d445d08acf0eba202c572475d82fa0d443f78ba1159e27246418815103a2c444f446afa41e0b849078ba110662b3c1e483b1080d097e61f8808831b45448f5415ba79e3d740be8351024e0c24094834d05ce056cb528ad902ca2b94317881d13be278c65b89871fa20634567825f080e20a40f086a70a861f748a894031f4e38ec56e425f82fa0d44173812706120f2441183df1066452c3d38fa70fba38ec298872915b9063640e89d91ea6278c4c38901079e0bc45d08ee7071e1e9c15c87dd10c2150c45a86a7031a079a0b2c2e72d4a2b64405825e82b705f41a8815b15b2059457283b504bf2b3c1e78835034b199c40441659eba) (ReplayFast.packedGroup 6 0x36dc177886b099623548868bd09b8b2cfc39a8b409b7f2cfc97e8eb49b6f360c5e08dab9c0a1c8a6c1c56b0c4e4ffa6a6cad5232a3ad26a2c6191da20a0c2c382930872403a6a1cb33165e2cc45948b150e6a3a22617cad515ba46546178ad09a7333ac3d38eb49a5b46bc56d4d138da250da655cc3d198e007c8088ae915e62bac57b8acd087e1b4439d856b0b161be418391da994f2bd45a095af16151386574873b15e511562ab845509c113ae27586168cdb07243364c638d0216f2623c5cf16a61204b3640f3961e289c57c95c105e2280453a896a8173294c43e80b9127e03ca612c56910664884b10866c89c3138428c4207840e08f260ec4812b9a5b6c5cf4c1585d64e7a607c4391b4530166638c3d12d651cc5f540ab983e15a483e8fc3212651240554bf58ad2000a5efc685002d2f062b58fac972719f408390c097031f9c17482f3289635f25bcc1c90cfd2aae9b4936a95333314327909f0b3206a48de86cd084e1f2c3944a7f819203ec09e401d85da007253bd1891679298e17581cb15322364a4087fc94832c3cb028b7693cb085c90849c38f421a924e0c00b083a29924dfc52b134b020c794499596b21cec58d49859fce459a4a3c807128d254e56f8ad115aa2b742b886731b651ad603486b481e3155407849479dc6423249ac2f910a924c6368939e8403080460e491f85f20e245e884cf099a368a486ca29157524265b48b0f16ee2b1c57c8b4505e21b447b44907984a1bf2482caab0eb122b675a88310cce2cf2437cb1d167e46345b24709abba0d7cb468709163d2126286856090834a4c650483f98e228a459e483798ea01ba3bbcdcb198a03bc8f645b9868a49d4090801711e2165663a808b0b2a16e46554709acba3f9a32bc5f718ea0d0e12283428ca7137404546039b6229fa2f1c94715e5177633d88ac89f3015c9308b56898f07dc2ef8bd281b3072490f40af815e0362252cac51c2a0d548cc446981263c8a1c5c7e90716183222dc9a90ad61d047a48a2b1182246c41c88a912e60f4c3aa8abd0c4e1772225c16f15f50ffe4d483fd9afe2c921b4c7371de90aae4208b570e823d244f78b2505561864321864f1da25acc4d487950ad635fc5aa880b044d0aae420949906d20ff46628793078607d41928ae3101608246ec90f106ba0b7ca608a5d2db60aaa1fed69910562b8c17587c086d30da43c685eb1ebd0da61fe8369172e26a21b4cb2516aa1cdc1b487a90e823d2436b8809180627042cc8b47085e3aa423185bd0a7e3a5a1fecb2516aa1cdc3d487411e921b5ca788799168e10bca1a8c5686d3210436b90bf215626a40fb88410f26156c32990cf13365a64b4d882b0ba6198c5718b250f824c845a3407587fa2d8403a85e682ab4a645ab40759012199c32b884300d6331441683bf100e0ff41bc82e706d20ffc8e580750a1a05521ffc82510610ff632b884503ee0ffa1f9c44b2bdd0e5e8fb85bc865f3d245b98b5700ae36c436b930b186e13ec3a995890ce20ad420e8fb0861308445b08b5516e64fe46e642e196d6360c5b142dd8c4a2a7c34942ab80de498c19085f51829095e0fa83f32a6905f63208bc324be0b943c08cb90821049e3ac87550f5a134206bd251011500c63128a768043113c17391eb109a1f74ae285590a1e306200fc0d7003e0aac6d78031055e049c1848397065e0082072c1ed05ce1f8ca8689c30a1e07740ea86168043035c59282dd003e0aac6d78b61168e0abc5718a2b024e05f41fe8dc500422d5c02b846d01ca242c5b5880b05c1039664d899904ae16ca010c01116c22d1c1738ae305d2373c5b58f031352116c5aa802101c9116e5a382e916c228ac485891b0aea36bc5928c9b20fa263c252845b0b6611a424a86f7042e21647a98daa88b70cb465643fd80622b5a16ec0d7003e0aac6d78031055e049c18482dd072f01145ab8db115ae2dca16ec2dd065f0aac06b801f1b5e311a16ec2dd01ae0aac5b08031055e0b9c09391eb0fba210c56b87031f0235b4008822d08b601ba16ec03101ae2b5c6aa42cb923e45da155c031003e035c5a382af024e0c241a681f71d861e1cac3839b07fa2dac1658619178618fc1558f5d05ba265474d89df103e2b5c7a442dd885e1c2462b42cb855e049c89e80d7055e0d34184878703ee00c4ac383fd02b2493c9a283c9109a049c76187a705a620e400b866303aa1b1c857861710b6131c99e82cb16f21c045aa42cb8f4e035c157834d06121e1c0fb80312b0e0ff45b58ae302b2493c3e087ed132e049c7618b25003e2d1c0be82e91236269c1658b570f6e37140088752859711b4b1c8257865e1c920acc84d0c824b543a2882280630abc06b812706120d340188b6b108606340ac81f70e361e1a0acc0d7003e0c2409382af006205640be8ae305d220fc06b801f1b5e049c157803116d605f46e786590f4e05be7a687c082b32dac421880705ce35548f587012232276c8a884f9264500c600f817d01ae0c2409481590f82095c5a3816f193600c212bc2af06120d343c383972b0d05be5a3867316c2187c7a9803e82b3035c00f8b472b5e05f200fc5e3055e0b9c0be80d7024e0c241a68159100e2dac0d18b5705ba1e1cac3839b003e3e1412b93130ab615549278ad7164a1cdc3678ae30f821fb44cb8c2111da0f242d182e91456)) (q (ReplayFast.packedGroup 6 0x9b6136824c86974a64126880910162be45a28b0f04da0f3c339835110721e9c394872b08c608d47a38e012b8109b6570878911d10936403824c84ab029c7fe8f6d01f602ca126cb690696093404c8845166a2ddc368825516a616c45708797172e09b23cbc355158e07dc9678a868b632024a8e925506ba15ac0638215004623044a78bbd189616c212acb770da22cd45138695102a0954570879704da15ac34092ab173e2b1c6508b2301a61fd44e48cc7187a333c6e18e051f92129c646479786aa410456342559012547492a835d0ad6031c10a8023118609544c589570b631bdc14187672d31129e0cf863c86970d2c6ff8b5301322cd45b48af916e22ddc2d8801f15c20ba45cb84a68b632be404c8b35077e2024405856b161e3cac4e4951f06de0d4c6818ac7005e2c8a1a5c24d0132289c59a8b6915f22ddc1a5801f15c20ba4253856b0ada1a045cf8ca116461fd421f89c9198e30f466792f71b8638145238aa5201e36ac0cf903c894f2da4368879712110d2e3688099166a0efc404856b10162c3c17888c312ae1e241b7832113665a6212ad27d194109364038255049a026440483f9101637fc5138b69168a2dc45bb891f161d09561268b530132095400f834a84ab09345a980991012095457c839706a63c9a12acb530fea2724663869b138e307c4e78bc726d22cd457c9309168a2dc49b58b77005e2b1c7318f0c849b201c25389a304aa02644228b6915c209341aa96b31da2589c5634363968a19cc59a83631452338c86082bf0a5607144d2426d966a2b844a38b76849b0d344058b3526122b845bb8a4106aa1b444c58957049a2b1c1368ca1164610fcb4e426d908a324c02785b104da1e7a4d1cb69094e095404c89a2976f2b4c2b48ad493472cd49848ae11ece251e36889090f2e0d94011490999422c8c3fa843f180a2722424c7670de6268c41643f98ad60fe2253c4a704aa007c04c8b3516d22be49848ae105d23d9c3cbc6d1140a031c0698ac703ee4b02253c807094d041608280128e132b4c56a86730005190e3f382e90dea3ee456944a78132095400f8ca106971fd44e48ae116d22ddc57c93091a25095694c834b100e00bc12a8643101624221a5c807077e02641a5835d19422cd45b48b77261256b21a5c807077e026412a86431016328459a8b6916ee4c244848b230da20dc468142558f125a6204cc8450c9e095484b80990b8e3b949398797292d026612a90970132202440392992c060e5a12ac099108a193c2538aaf0b8e0e1c12a834b0e12199483580168e13171c2cc8ee510921b0c366868703ee343c89f434b8b8e2abc327969924aa03bc4be965284ab171c1c38aaf0c9e201c16093cb002e0954a2b92a70696401c6068f5f1dc6432a1a5c2c12796171c1c3801704aa4a9ca2b8aaf108a3b94865834a894f201c2538dff013220244058a2716d22ddc5878b4516e215c448f44a7894e0264404880710162da45bb8b0f168a2b8436882eb0ce6258c2b0c0f92535129e04c8809100e2114327969924aa0ab425387091d620e5e5bb8b4516463a245b840998c9e211404c85c70b320e5c84b84591dca1e5c7af43978132308c422864f10163c7400f85c70b3210bc55780c716d20e5c5a98b710fea27246638ccf247e40f4257c7671ef10e5e32785c70b3221144a381f70d9a4b442b084af072d251e57088450c9e202c78e801f0b8e166455780c7193e1a249128c0d1942251c3fa882d13920e6c5db4c9f8582171c74f8e869847193c04c85c72d3225f4047409990122114405809918462024403880b16a637fc64f801f1e3a1fd44e4906f12d5327e403880910160efc97f890995f244ec4844c23901221144058f690133026400f8f1d18462be45878b45158e0f3c64f4f699012202c4038f691e3a007c5b48b7715f22c3c5a286d1079e19cc2b8961114de20e423190709ed32114758490995f22c3c1e789089ecb548c3aa4f5d8826014a79ac8551e693d368ce8b709e6b226c43e810b21dd3cce61e8d8317fa3be219bcf8b066e25aa2a4d00f062a1b942a44f0d8dae3c32795cb7715f21b44a634e958c3600de333856b1392271c4e890fb187a25545388987006e161c30589c521be105c74a4f299bc22cc2791c6cf0e6a1fcc4e48dad25ee4e7c525887c9e33280450840378c5a00da6d0cccf187a384c0698da09df3331c6d58e05187a1b4497b8f18859f3be4167868c9e33291c4b582ef18fe162c18392de8f5711bc529885904ee1eac4a08db49e1b27244b589cf178e271c19a912f09663fba784c69f21f631aa4f3cb5d1b622d6a095c9c5183e30f42b492211fd641a44b58f0b10fa244c17c82f701562fc44f38c6b02561a92198ca7506613be64c88119046a52842e24dab9b8636aa77ac9c9138e2e9c7b686eb01f204a46c44ec9805a00a401591ef13f53b1669789fa993b327450743698ad61b5c39b8369087e35fc37a82f90c4e413c4c54ea9998e30f44b594730df53a4e21d84311c9b41843914e1f9b8638147df8a470e45385e1778c7f28e61be24d9c0c70505247e39a87a90ce626cc238846f123e547c1a68df701f2258c17b82f92099247e4e489c7110a25aca24883907a20f4c48f4db7abf22a1a1b0d12d06c22e325e8c7a90e6a15ac3fa89c9139e331c61e888512d64bdc5e38e051b06) (ReplayFast.packedGroup 6 0x2f1c61b886b08c608d42de82670d7a085437c884917d1179642182e706ca05cc15589ef0d2a0dd483585e5002e1e0c2aa90d31e261d5a2f2c365101615ac4f782ab2c1637fc02882e70f4e19542f282831f6e0bac17c82f715b627ec5688add087e0da43b5876d0c86265c6638c3d1afa189c2c346438ad630dc4358467046a21441338723042a189c75645e58ad60d944f782ab2c1637fc3fa89c9139e271c6638bc70d3617945b28b6715b621aca4e823524962c222f2c2ab0fea273c5e389c9198e15ac4f782e7094a1794303c7f5139230f45e089c70ad64bdca4e8d4517a220ac58544a595be129459043758ad6582c6ff896b118624cc4cb89c91316255c3fa869b05060dd45b28ac115b64b4c58e437586ea17965688add17d6223c4354375978238146c183550ff62adc4ba9468850726cc56f424d81ca008c4f788070556582c6ff8809003e1fd44e489c7198e30f45d3869b06ea15ac141896b0ece566c321824c86eb007c0968b3326f22bac5988ab916023c747c6833919b2392a141cc3d0ad625acacd8f1d105618641418587087e0dd2155c2ab16e505ce0f883e3081d039601182e7108622ac07285bb181634c40b980170f4e06dc2f2905d03ba52fa2f2d299101620243be816f0563007c78e8a990bca0ac451886070c5b30fc5784607987e285c5838995157e0f3c3fa89c9198e333c481888512d6381464b8cd910722af4303876b21860e52158c6d10bc905be4058afb14e605ba072c8ab00460b9c42180e500f2120467f8c5103a2500c3f095cd2dcd07466af81d11b1104fe06982e9129e1facaa48c4b197e21b431686310b1655ac10c8a5f004e03ec09f40e59156008c1738d13003e266c0728b2d025a2bac58087f3144a19c413640e59156266c01182e71a26007c3be88430562217c88c86591b9e40dc78e87a728060394a5f83c9147e2a665ac8af323622c2251fc56b0bca1b444b58839139224eca0945e5987e2d72158c2e71a261df4404801f05622d6456085e515b50ac62b58d6f147e2b641588ad0947f007c51f8af10bca2aca51fc56b05d216141ba8a049337008c1738d13003e22ac3be884316aa2b8c4d48c570022355457d82e91336217c88c86591b9e40dc3e09403079e34442b580e49337008c1738d1315f60ba45b089a915923b5440448ab8046210c4f7899b0c9e171c54c88aa9337008c70c82e713de344c00f877d10862e5c4cd8a0b15a604b45978b3315724de458a8aeb05d22c04368873b0fea27244e38cc7199e2e9c7028c9713e63db405380f9046a2d3410a86f9147e1bdc41c87671092198c8e586b90b7d266e01189ef1c322e5c1738d13003e1df46558a1b15e62d9c560959b15b62c744058b0910120f3c01189ef0ad629bc4cd8c0b2db529be3f58a6f10da340a4cdc02313de3804069856b0b1610c436f8c0b1a6236ac00b81f1133532ae5cb80231c320b9c4f78d130efa32ac4044e1990be0de43ae4e15904610324cdc0d30ad627bc1e78e010b16360c141843b0942266c6e0865501f61cac42882350e46029c1ce8275274538064ab8961174e21b40538d03aad608d46814dab8ad61fd470589c90c4e188c667956b00ce31f614d8c7c9957007c2b58d6f1b5632ac568837515d20ba45024cab8ad6007c39d893b087e27246638c3d195612cc6e18bfd0b0e16143138d7c9b572bdc56f8585164135be08d86d116421cec252c43f09492e5e01182e713de344c3be8b551352315c6aa8b969a270d9482080511add2e5e011877d00222b8c4f7801f15f60ba440587c1079e2e5c688c8c114de2ef411a86fb1a0708545a6477d90861edc3be91ea999b0dbc1df878920025a62011c0230bcd21be4378b5899272d645978c931581327e5ad8b311586324e30d8e0a98d711440bd4c238dbe30a20d2cfd10d3e1a84635805d116104462e681108333066445840239012008c5af81a50cce20c4403903e94830d5485d4a3ba796093a509c87b039619fa055cd4b015626e24d9c3551589268e55c835515a51ad61b285c913d623c435a9562928f031c1ee47bf85e21b3cb3e939f225e15b43df4909a5ca2892088c111168923a63f9857122c5211610b8e18800715a47a980028ceb19d4489481595e2284c55f41a58046202c9c981a516bd1e7e00f87f313a2261c4e489550f3e2d7c333861b138a409c784479f803e1fcc74a8b5e8f2f2d9c5908e15224516c65848b011b1e2bfa257cb0716122c047ce8afe86974ee499b424d849a2baa136c5a3144a2e841e786631de909365798acd15662ba40699122829315d442a409994761bd2011c24d04da02641a58149100e20244058023161d0fde4f581212272005a011d06b06ca4da44228a27166a2ddc5b88ae1004615ac36b88c1129e22a4625895106a22d145438797158e034c8329095050612ba1a8c673002645ec41c434b849a201c13688091016026459a856b0696052400f8f1d161e4da457c8b711e9a0f3c47689c9067620e43fa80f90cc63334af14149877e05221a5c809100e202c136936915f22d1458783cf210105761bc815c84db4a641a5824d1012202c403809924fa09b417d801f1d76289c59a8af916ee2c3c2b592bb06a23dd406380d3158e174c1fb94bd24cd0d461e7870b174e52740538d110dba1b7c11a95992cbe121c05482b31ff9)))) (q (q (q (ReplayFast.packedGroup 6 0x39c01182e700ea0d940b1816f100e4a646ff81550d2a27bcb05880907f2350c1198b6516822c2c58f867329d2254c0e882eb104a0dd2119c16301ce201c011929900ea05544f788091a860fe4b058dff06ca08cc97e88250f52538ca7484a48467058c073880700464a6403a815513de20246a183f92c1637fc0b783650466283c59f8b4316062c5c1b4876704be53a456a425fa93a181c626898b1fb508ce0b180e7100e008c94c807502aa27bc4048d4307f2582c6ff816f137a2c8457f8b1d140e247a0e8cd430d2a0b9c4a982eb0baa0dd20aac0232532058c1b280e705ce210c03a880907f205545b28b5b1662186c4298b1f19fe314473d89b682ab20243858807004605bc1b280e705ce210c03a8155077e3764a568cc50e9105563858154826f04dc525887282df0d941da83db136d058e1b280e700460b9c03a88071016202494c8dff02c627bc32790ab2c1652640e8895302de2d045858ac305d60d544e541d1877e1dda0b7c3432c1637fc4a9823304d208d40b794e50f5250ac14182eb139505be7cb899d178e25444e787f506a244120b1c023100e4a646ff880906ca202c073807503a2055456e8b4116164bcc2b8949d1062271c4128fbc82ab055459e94e5187d05566ff85711d6a4bf4a1591950e6a3052073c023108601d45a3880716aa355407389a90ad2055457d816316ae05bc4f78ccd18ae2b8c174894f18961c7c564824d83ee1c6c858416f82c62d5c57d8075168e26a42b480231456210c5b08daf02de1e9c8f5885f0f122b245718dbb10d1058e03a8023100e2dcc38587a9055636bc405844a82ab039c4d48b5502aa0d9403a8b470046201c5b9801105ce210c38587a91e620aac5928daf19fe31443a640e78046201c6aa8075168e210c40588090f8219cc1268afb04120f3c0738b571d62007c2258ddf02c5039e38580e6849b008c40587c1100e35541b292990556074457182eb01cd07461738843077e4bfc04787930ffd039e011880700ae2d5c1558075168e2024339880b0f820b9c4218839160a33fc07341a9879e396a072cb471592040c17489a901a615a44b587eb1c463d944b2886d01b20f3c8d0919f06260a5c54240778ce6258a03ac02310860b9c03b80750f1a201c8e587d7021e1d5c0728468821f210c3c6928881cb008c03b80750fae1e348e5884305ce276c8f586052806543c7c0810f03a101de42183bf06de3a044bd880b07e2073c6628321105a0c7c1158ed12cfe054c01783610db101d601180e5049a097c03b8074828b0e6c628831109de085c805407785ce210c42f85cd06f21d5c0a28b8d0b9a051403b88091016210c9a2868f0db216f42088d0f104e3e220a2c8430812103c62888271f1241dc28681450fbe43646a8407580ea008c12f88091016210c403824d01ca0b9c0d4906b061a0d9417388430562199c61f88350f4e0f24204840f068a31441e18a4d07ed0ac6b0582e710862d6456c8b5b16ba2c6c55f948725a60d544e489cf198e333c5e3886b046a09a410a8be906221d9c20241a980ea008c12f88091016210c403824d01ca0b9c00f8f1d0352172423487671faa331483c859b031610bc8db83c918e237fc5ac8a1716b62d743cd8abf15e22c1c91f898b17aa2e9c4f98abc835306a43338c3f18e24e446d89375285506a6b05801f0fea271c5d38f1d0f362afc57889f3056101d6011825f1016210c12682e70352217c2e6837900ea1d5c6288411136e07b45c686d8861b1ad49e58c31254906a6011824d04be210c40380e500ae05bc1b28a7305ce37dc090830d0ffe10444db96bb0f2a33140d48341115e53ec134430d878607e4707840e84bf0c94403824d01ca2094186825f16590c36126802310860c9442f87570d7a039440388250c86457c404960b187e0c32321c825101230fc32146bd81ca201c19280231086217c3ab824d00222dcc5b086bd16ad1d5e548818c8d7b26a45aa8b2518ae1cdc51b899318963e74404430d861a2d6232cce950fdd0c362b58ad916b62c6ca438b070d9e31348ed88c1061a5aa2321cb5915b22d6c58d8af10d9e1612192c32510111796579853fa5fa2e82258c2e901a630f46678067062a467c14d86f1148e52e4391446985ce210c67f8c5123d65b34416964105a657fa192c02308d2201c173884319fe3144248824d01ca0c942f280e51bfe0934011856b09620d9440589b7079231c45ac8ad9290e2afc5e48355140912c62b58dff003e12c4696853f16b22b04acd8ed48a7f1cd45ad8af5027e2b0a258c01f0ad637fc3fa89c92d5625aa192c0e5100e37fc1268ae313522d8456483251da911a62348808840737fc5158b5515c62c944d48c5700222dcc5648b5700ae1cdc51b84b101a63cb44c589930ade15b42358bed17aa312c43587550ea63f2410284f5040511a6403824d01ca008c29f880b08d2179659694e1187d14fe6ff8b5515c62c944d4801115922d5c39b904688d311a456c8adb14d22b72234c56b2c16327c6498a69160e2c6c5e48c4c849b0394011884313de1794126864f0b8e2abca4c859908d214fc6b4911a88d33a5c2348d0e8bcb07dc42f83790ba640848678f5e849b2024126853f06ca039401189ef100e0aacb058dff00a20b9c42185e515a604b45978b331662268c580951f05d627244e78cc7199e) (ReplayFast.packedGroup 6 0x16e02f803500b6116e3db87c31cd605921f8c7f3138e307c9108536871b04a41f8405b80b6102c02f8035025246442528ad680b700141c6840b00be00d40948b4916da4d748c88afd05d2116c593916b0e7624ec9a589c9139e331c61e8ccf21fe25ac69b858b0da60354066805b201e0864884829f0df9116e02f84058f6e454a1fbc7b715ae3384394438d800a2b944fd805f006a04a41fb838c80bf00d402f840b080a116c2e98129208253740898a45094b1fcc76284699a76272222dc0050ba62db4af8904100f2537457e8b27022616145224405880a00d4108898d07360de43c34405800a017c5a495f10809102e158801e880b0014b10929915f9017e01a805f071b1fcc0ffd299003d017e0028ae51392331c641805f1c3a2b440b1c619000d00d6002816316d62b8c4d48ac901a600d43db9191003e21348f58767101e325201ac00502c62b244d48f4905622bec571803516d63554174838d01a6007c0ff43c385d2320c667912f12d61c5c8cf856d1b190e3624085cf0aba318c683856b0c4a0e320ffc2dd13d232520b1c00502c6007c1e181ff16720d863f9835193921fb41a84233800a0d820ffc0050786058c0ff823316da2b04acd8e2707420ed64078b08846700d40ff91450786058c00f8233076a27dc55b893b07ef27241f8cd3b15ad08ce002914515962c9c069893b139230f43498ad683ff00141e18163003e08cc50d8b6d16ce2b04579821101a61fcc8aa898d1b3227244e383a70752320c6678885174e387438b956b2b1e21e44008723141a236c41881ff0a2108ce1e18163006a007c1f882111d8a1fcc4c689c9074e0ea46638c3d190638748df86370d021c8c5cf82330f2e2adc39d8ef887e3001434a8a2f15fa2decaf88acb05d2034c0aa856b0d022e7c593873b127627246638c3d199e370c7028fc9094e019a1e1c163003e00d45698acd0fe627244e38cc719062e9c1e190db046a203c0538ace87870014572821100be46fc56882618d022e7a0b1c005006a1a546fd826102c6282c5978ab916722c546cd873b077f272462a87ed28622cca0b1d191000a37ec0b18b6d158208441aa80d322aa0b74126416382c608441df8ac520c62ada1dfc21106aa366c4c689c913a20e9c1d48cc7187a320c65f87970e2e387499c837584661c8a0b1c005145e2dec5658b2706aa034c39d893b02c627245898c3d064b1a4c4f44261806a37ec56d8ad315a21cec3f789c9198e464402fc00515b62b94108811b1b1d00d600282b1003e00d45b58ae313522b245a38afb109a017c3db82e723d6454c3f08f1518ae15540fa80e510c61f02072c3b31c29017e17489a9168e15a45648b551e922dcc6aa80e512d6388c4178e08806b0ac400f870b006a017c55c8b2915d6040c3f989c7183e004c56b405f800a0c94158801f00be286c1308b6c80bf0c9438582b1006a1edc00f83751d8a1fcc4e489c719062e9c60f92152202017c1dac0d30769017e55d8ab3195e2e4c02f9620876b007c3f989c9187a3afc56b4375800a4d740028acb01a600148499153164d0c9638582b1006a007c4fd8adb15a62b545db8acd0fe62e4c4e3870915ad00d6002801f006a0c941b0cb2f16662ce43b4915506a304b45804325803e0c94108801f131a3b143f983a7075227246418e1d0c6e1c8c1a8826195822cfc5798569020609821a8c233158a2aecb168ab284671fcc4e48ccf187a034c8cf8a470b1634941194325800a2bf45b695f115964d741748154806b001400f8ae513f62b6c08d8adf15a62ac456a8bb7159a08440818caf275a26343f99247006a272417882f505e6331c4428bab1b1e0a5c2918758863f203c7a4430d8c7231fa158c84d05ce0d940b98ef68557014412fc2e71ae109364f48b08846705540d4d3ad05da0bbc63f418d8206004a0b1c6d10fea27246638ccf25ee387c790415581a628120a2c823002e07c4205402380462dca087cb4315ee19ac00140e78cde02b63d6883080eb199c3f988310f5a271463889c912aa186c2b5925d122a433430590fb096602b42678da280472d5c02b86d708b5001601180750fae051401180750f1a472c7608843100e0b9c4ed91eb1012043c0b18cff01ce3144276882d08d2001432d955128064a740d38d5f0189051601180750f1a472c42182e713b60d949e584091ada3142073c84310be063203ac80b02aa008c11989ef049a014412f801f00ea201c0738f1d0352283c59f8aed16862c0c7e58ad5162e2aec1e7873b0fea27244e38cc7199e25ac5d38e05192e029c7b689f3046a02dc4048f8d07f233640a28dcb0bb219543958b4084bf210c1df897b1d020fc432e81f1198a4a548da41a9901219cc2b88807004608cc4f7807502aa093407382e710863c7415581a91bf2097c23182350e5a0b6c3d3865503e220e48e583c90ab6314420641a99e3a007c0d4932d161106a615886d115e606a456042b195ee06a4562425f9e3a007c2b8807712d6097c9a842ab9bfe53ac6c2424d9086093212fc8ed1392029c27087f48467202c404815500ea08cc59e8aed23622c0a119c02302aa058c00f80e710122a6478e88070ce6074436888e883a32bdc5128b0c839f19ac9028ce282df2424579416390860efc1b7897b1d020fc440581cf198a1b64173884319fe063462887fe82ab)) (q (ReplayFast.packedGroup 6 0x34c56485e91e5d050e002804915c600d45ab8b5513521b3c5b58a2b02860bb43f4805d242a18e406a86070c9d050e00282ed05de31fc1748afb05d61f043f48491109a3b0c17383db06ca1d9ca6681ab081e3aa456484ef03c222940698027028511062b78a4718fe1c8c2c78c450881196e1d4863901aa41d2303c3a90c72181c2c44655874e0864551464f99ea2a92321c3a90c72035487a460792c23a6c43689df06321bcc40f41a9800a2d1c2b48b570d9e2dac5158ff3077e25944cb9221197a21840d48c2d1186277c4c59101242a110439141a994560ba417681a88bab30dc43591850576294a1dfccc7187a320c97b896b2202485470b4049806a012459780050d2a282c5698b3916621cd41df451180c21c8c4a688510a9610cc23384a2883b43fc8638c832202256c3f689550ce63d64514872311ba2994428841d1e7d0efe1df87ee864b15cc2ba8324833b0ea451a819d17990c960308723124a214422189e485931cd43f789cf178e271c86384fb1392307c9cf90ff24420ba40d4c2ef02b3294c8b4405f8c4a2c640de4049800a00d4024805f14362db40d4960b02b20b2456081bd0ba61a047c7801f0a210b260028b6d2c161fbc4e487ed161230f4069832482b3582c58e8b65167e001450d8b6d0ad23fcc3f789c9139e2f1c236942305922b044e38c1f21e61fb4584884d03ee561c8588159249d0b263f789c9187a15a47fa89c7183e502423689cf178e333c641959306aa4ea407e843110a204043918d59059106a601a804900be2d940d4800516da2b04afe89c90fda2c2461e80d31d7e27a202fc695006a012402f960b0c0e17543f786cf0a46582c4e489cf198e34dc34d838d1906485461e8cc725ee43fc00f83551a7a39dc55b45d5943e2c7c21f87ef0baa27243f286d50da6331c61e8c83212651d4880900e8c0f0014b058695145e2c9c8b58b750d9e1752302c1f7259a2a1a2eac7ef12b227244e782170432331c61e8c051a6e1fa469e8a4700ba21c44a28aa5224a067c713804a8a47582c29185d50d9e582c3f795931392273c6638c3d1a6e1a6c1c690ff0ad234f458b45d59682287c58f8569087e1fbcac988532126272431b80cd190630145448ebc8a4700149ae8b2722d62dd43678c051392405a02fc1a900bd0dd63d39312835350f444389231e3e561a0aac9c925ee0e3202fc491009200d434a805f0352007c0aa83750e6a2b0c50f8af501a60ba46cd8e2713920e9c1d4840b1bfe0f0c5b7437589220dd40aac005145e2b2c5ba8afd01a61cd4367926505d227244e881551f4a331c61e8ccf25ee44bc65f856d191a291c10c885910e201349b187fd14be512c2c741a98b9e06a429187351586034c6cd89c9187a1fb475f858593d22c2a291c55d06ea0d344268ec305ce454c3d3883310620f2433184090552502a1bac7f11392331c34d8374835300140d48aca87ef173c2ae94390d9a1adcb6d41a9800a2dd41aa951f139e2f1c36787350652173c2d1849109f606a41fb8469800a0d54a8f89cf178e1cd44e492f7187a1b3c0698a2f02aa162c177843910aa233c494869919de0b2410341a9800a2dd4a8f89cf178e272439a8d1716f6118c7998c6280bf017c234873515862d041aa87f30ad2272461e8c831b421c7c88081a888d3564c3f789c9139e271c6638c83178e307c34d910106ea0d548828ac30ad23fcc91088dc86eb1fbc4e48c83220230f4ac992f7071a1f943f386cf00aa450c1ba8ac2871b1fbc4e48c832202331cac984410e46291c9cf82ef18fe522c908405f800a28bc565935d16ea2d241aa80d30e6a1b3ca8f81551a4627244e389d105da0bbc61e8c1f197e4e347318439003a215445b8873009a25fc0a14049800a00d457289fb1a5a01243f7805f13920e342344511909a07dc85886c7073640c2234c00515ba2b4469694d515ca1fbc4e78bc71842271c5d389c9187a2b6c21f95d912b20a7402f89fb156211a400f8acd094e1fa44f988dd0c7203447e444a78fde2724663885312d64eb45c0446995a210fcaec876708b7085402dc84d05ce0d940b982690f76092461a931280932b6c01a8d2d15ba016c0248005006a34b4572801f0fe2017c205c84d1d860b9c8a987671e2a1e9c3dd81eb1541012673b8048837b11a43f7404980be0fdc0028ab100be0ca42e7855d15ba34b4a6a8adb15ca01241a6884d05ce454c0b987ba80934e7c3f789cf178e13ec86389d1197e27244ad8cc7275a080421784c5097601242318cef28463e8c0de902b10690806908923f053a080202fc00515b62b745728d2d0fde273c5e390c71392256c64194d513f608448ca8e1d19ba206c4198831185618e414d8a4e80b7001457289fb15aa2edc3f78ff31392273c4e38c3d19062f1c60f9445244223743ba947d19b900d602d89a915c600d402f8cfd18ae410457d82e9000a174c5b594dd08b6044c6aa8a450c4a317a1fbc56b15ad017e002805f00b62d1c4d48b5504662daa1ecc56922b62a3ca7a423395ae0fdc31289f880bf00d402f8151003d017e002805b1aaa3d244d48b470ad22b8c5aa8b6b006a017c62b815115f60ba4a7a8625109a07dc17383792b0e42c40ac83d9249e34443e0405f8bd2013c45a4019800a2db4af88b1300322c9a02dc00500b62ce4569840b04661fcc4e487ed2861) (ReplayFast.packedGroup 6 0x32f460287e91a7a3c8c31890fa803300d403c87f31392320c164801902aa265431792331c3a00dc56b41558fe6272461e8ccf190644041668cc71d920552166c7e705990066002803500f21fcc4e389c9187a0b245938b631f3a006457e8f53063209b494b4319800a2d8c7a98a2f25ea2fd45a44019800a0b9c689919108464d7400c42c9800a2b944fd8ad915a218bc3f989710e7610fc42989c9139e271c4e890fb04221dd43b98a350fd230f45e38ba7130e163c7e8819b11ba1fec56e887d229a46445664079800a01e400f82c915a62cbc59c812d25322c0459887ed19850b260028079003e00d41648b6d16b22b6c17e835525322b045b28e0d061b001459f8b5916da4b9453688310e221c348ad42c9806a01e400f830d25320d5418c8079006a007c186929906aa0b2431782fd06c22a4456189f72bfa1cd436789c9139e43ecac9838d273e331c61e8c83178e085c2c19101218e36b44e6436180f200d4186801f06aa4a6416482fd0c5e2c641b087351bc2564c4e489cf21f634545e387751b5a23721b0c62f05ce2b0c5a092f30a4a15a48a1830193060f0217ec62f06020bf466d94b28593285c55f8b5b1c1a1b3c97c82c916790c66002832916ea2b2c39a86cf1bc238344e489cf138e4bd49ae8b49178e307c6a588351e4232f49108912861b00145728ad90c5e0c6469687ef13920c34432431986322e2c00f4319800a2b64572862f13f6007c1638ad51146326c2b08fea80f301e40028b3906c22b4a03cc005006a0c6403c8b6d25c62d64150d02d0fe62c2484d89c880f300d418c849100f208ce00287f31392274461e8c83199e261c1199101242a0a849d782cd02aa1cd45ad939912e2511c87d8fd122821e840698d490d4d05560aa87f2854300143f989c9190648548808c3d0fce1fa417682ef077e31fc39a93990b0d08ce00287f313a2261c4e78bc71392333c6638a2f16ea2d8c39a86cf25ee32f41198f2312d6490c338916121f6291c82b86310e4508ce0028b631b5a1cd43f482eb05d2181c5898afd0b46457c2348aca80f3001401a83190fe6272461e8c83199e08cc9d780790cb64404166896b054245145c58e1d27e6530c2c083c2859b1f9436a854885430014641924712d64f6c2b58ad71c3901e60028233006a1fcc4e48ccf275e27444c389c7174e1c2c18c849116c60a848a28079171657c45658afd2ada25ac713887913e6085c10c8a4b04da21f41d68fd0854300145b187f3138e307c4e492f526ba2d244f882cd138a43fc4b580031a96488421081010541152636980550a9108ce01a87f31392320c61e83190fce1fa417582e905da0bbc3279101242a31fc2c38ea90b1618bc9f9821117922ecc002823327b5193e0028b1308462bf2303c0050fe6272461e8c9d05d21fa43f389d1130e271c1df92f516c62d24302c8351a9604aa18cc00515ca2b644b887f3061b0014572862f13a2261c7e889c9190620744e78bc7187a2b6c3ba8769042243ec4fd851d15aa45146968add197a2374430909107090c1e426860484070bac17487c122be2bea0b0c2e722a621341b2817304d209246bc8e3e828714947614049909a0f6c761915305ce0d946b582a902e61aac71f403580922d5401a8b570d9e26a45718143164a315c39b8161060e007cb4f85690ad62d1c34092ab15ae080a183c00516ae1cdc3678b6b14561a54183856f0ada0c3418c821710b2181c10c84410c6e1ff2303c3a90c7244c218ccc3917d50c36002869514562dac183856b0ad22d1c340856d0ade1cdc06985811592216c7c78afb1bca042e06980d50eea1dcc3fd900f11364bdc11c88ed092e0ce40e2810a860f1cdc3678c0529f2190c4618799216624cc4cb863713161dd40668c2117d6085c28841618e6e1b3c4d48161060b1fa417f83011891058639b86cf13521fa46028997184224cc1748afb02c2362c624876708b63d220b0c00505de0bb43f487370d9e26a45b58a2b0d2a035418383051d5a475c31b89df220214420a1c03500922d5c4d48ae316aa050c1a6801f061a05842b4856b168e173c1c38c63148a11e423e811f002e0f848294161803e0d344d48ae30632001436788c311be2dac0b090b30de20c5c1cd83a1109a0b9c204857f87b61f020b0c0c701a62b242f4804f110e36dc0b08463168e03e4b1c43198d9e230c4c5896b132e0d343678ec322a60b9c3b387a70dee223c913430d800a26a45b587e905d60bb417782ff06020bf43e0830d0eea1214712430d800a2d5c3678b6b063e0c344ef881f0c7231fc6f3430d931e3a6c37d830d0b11050e002803500922d545ab86cf13522b8c5b5814306321dd41d382190622239446f88e3177a230c4ef86fb0afe207a18cc143009200d418c8b548a4b0b9c1bc878e86332d5c36789a915c60c64303856b000a1a045b5884d1d86454ca1e94390ece1e9c56486191786034c40c88330f0219244ef89e116e6238c454883117ae56248cf81c90a4a2a12303c00513522dac2d5c84d1d861d9c0188eb90d021864a1c4319800a2dac32d849116ae1b3c5158b470ad23fcc4b588c3114a25944cb8957244201543fd802710fa1ecc4e288330cc60aeca1e8725159216ac85d4143800a012401a8b5716aa26a42ae86cf15c62dac0a18775074e086488089df131e238c37d8319085e))) (q (q (ReplayFast.packedGroup 6 0xb3456c863305fe421c0d442cd800a2b943f889c91906206c40c8cc7059a2b6a184c3c91e7506e6570800525322b3456d8ae500320b9c0dc83090e762b441978e3686a3303408e9402865f001430c8b11061b23243a59152861300144fd8ae50e161fc473789c9162218a43158cc71906213440d82ff05260a6c843920d159e2b7c3db85050fc201bc182c55501cb07d407242ff8fe2271c5d389c9198e1fec5d588cf05e20f3c053914d0a5208fa0dcc00505ce4a645668adb13f62b9400c876704221dcc90387b70a8644f456c8b110cce0bfc39d86e315a21e9456a81b90fe50bfe3f88a3513a2261c51286a3032e29e2166c9fb003215f434a810b15ae046a165c00515ca0abe56b8210854f0f3c5008c12835f199c74841a993d22b3a0d1c035141a3ad20aacef313d1042e0cf86f728960a6c4b6407985be005a01acc1f0ae228a475a922114320afc4d240198032179c00c8b3500322da400c810b006a2b8403c8155003e0d545a98b5f158e0bfc3f7851d15222d120aacae116a60552085c019166a00645b481ff021504fe85289c88217001403c8019006a2b840aa87f319421cec4e4810b27b2320c5c5934d0f3e27a201ac019166a00645b481a9027e00d400c852303460abc1aa8e77158d06a600c813f006a06a40d18b688353006409f8b53006a007c1aa8ac70bd207dc5488a8b2832013c7d48b4501f2031c2b48c7b261a118c21784bd0aa2155c00b82a700de06bc68c41a396a6068a09fc01916d204fc01a801903520abc2118ca10fde272409b82038fda2c3a0d4c019027e328401a81a382aa04da09fc01903fe2da401a8019021604dc6238154821700643f989c9199e320c61e810b026e440457c82cd2c422d1209bc00516fd042e00c87f3139201e43f68423161d01e6002801916fd00d65708019800a01e400f832900322dac4d4803516c218bc5718b551456042c5ab86cf027e2c9462b8dd70e6e0c14b4f81370eea1dcc2b7856d03462b241ac915f11f21f045c1858d13bd068e00286cf0e6e36b45b5862f01a63f244ab895d187a2fb45de8983197a2fac909821700a504fe085801916ae00d403c801f06522d844d48ae316aa04dc54885a309222d545ab86cf003e0ca45718ac906a23b5456b813e82af11cc392413f800a2d545ab86cf16d618bc7a48b731c3a015c24e89df13c220c44198999115219c4337832f0eaa1bc415b809d122504de00286cf16d62d843178daf168e15a47f9951b106a27142da8912821707fc03cc005006a00645b089a9027e2c945b5862f15c62d54515813716ae1cdc6eb81a90b46055c57d82e929f215bc2b6810b00f1055e0028b6b16c2375c3ba86cf0e6e51543178a2b02ae196ca7c83610e462b24523915f042e33dc3e0415784060c245644137800a00d400c8b61135204fc62b8b6b0c5e2b8c1508afb05d204dc2d182cb0fca15bc2b6830d02520de41c690db034608d43b3880f1032055c3e0438d800a2d545b58a2b1e9238744ef89e3131e23bc4c386fb1ea63f4410b8f34861b00145928b6b13522d843178b551592034c7e48e9b1c02277c51e87c0859700145b5858729ea3a6c6aa89df101e2e0a09bc00516d62d843178b47026e08ce2b482ca827f00644d48035000a08cc5ab849116d62d843178ae305ce0c3457d813f15924544292804f12460de44018e510fba2fcc12194ed042a48ec2a194cb19ee07843e0909d0d4d04fe0028b6b05d2196c5aa86cf16c218bc51580d3027e41d42b7856d074e01e425888ed130627cc7e88a7506720f5402989cd1882467a03cc00516d62d8431782e920ea0e9c1d0865b16aa1b3c5159455075601e422087230e82085c8cf823911aa2234472430d800a2dac5aa8ae316c208cc5ab86cf0c5e0c341a8836115922a445a385691e061bb4a7a4361800a2dac5b0862f01a63b5483a83a11c490d46002836505ce2dac3178ae316aa1fa417582ed05de1f041a88d910b0e54845648c7f009e0a4c5f943518652255c05289e8861b00145b58b5516c22d5c36781a91c1a2b24184865b1daa2b5c03c4309800a0d943678b6b0c5e1fa417582ed05de0efc3e08983132e0f6c7e89213197a3d744f54233800a1c2c2488b6b16c218bc5718b5514564a6457d82e90cb6011456480d3026e45147a48d551c3a01e475c89df0e7e15bc2b688e31342467c4284137800a2dac5b0862f1b5e2ed45a34045a53214940224079800a2dac5b0862f16aa3d245b98d550612414475c856f14bd0066002807900322b4c5978b39162a0d447474019800a00d403c8019003e04dc5b68b5915b62c7417e835505422b045b28e3b13921fb4186915f161104de01a8019003e01e4119813705420bfeb0583550a461fbcac989c9139e331c61e87ed1a6e1a6c164862f05fa450c69e8aff22be2ada164cabf22be2c1a150c25f02a2014209bc005003200d403c801f04660d545658151000a2dd43678b270e760d545658b6322d628bc74789c9198e148caae915f042e0bfc58981372d3d08ce0028ae513f62b64568862f0e7610fc74790511392273c4e890fb15be30f4641849f178e261c2c7881d0eea3f440cd88dd23222b7200cc005006a00645b692e316b20a8456d4019800a00d403c82c90fe627244e78cc7187a333c69b8bc7003208ccb05843f1d9205545ba8b630d9e) (ReplayFast.packedGroup 6 0x2e9c2488045004e09ec1e1cf5310f223f4430866f106214ac33489e9160509ee0918ab3106a271481589108133026c3f989c919061fb4157881b103244044e38ba7139e34dc4428cc725323b1438580190afa2bc459e8e3310f2563c27a84ff04f6265458d8c55021627b45ae87e508c6468c04c427ba5322bc41748045157e2eec1e18ad716b906e6002811b0082026c00c8b7f16c64a6457e81b90fe627244e38441198e22145d385bb164e1cec43c8f530e1611a456b80052be22dec37b86f51c0a039c10b8433087a21f446b893f04f6049a234c3cf014e32d4294870e88830014020811b013606e494c8afd16c627244e38ba708822c9c39d80051ea6168c517870b252e21e46678cc717420f3c65a8a9d0dd62184702876b192e1c8a220c7a5003106e6002929915fa4bd45129296815b00145a48afd159640bc68f8a58813706e4056809b084327243f6931087871b445eb86fb0eb21eb41dfc2171509026e3f89107013632820dcc0ad003218fc94c884d032a06e434082c10b8e0b2cb378a451e6e1b0c54b855b09d506e631f830d03721cec3f989c919060eb64f48e48837318fc18682e70d2a1c2c2be87f11cde27244e38cc719061fb45d391c52202206c62a839b021638cc3f287e709fe241c10a8b4d046a092c0dc809910f208fe4f4964e83732bb45a183390f6e0f2406d40998fe2272466391c5138e307c5d39221194a2a7443e89132a7a0262056c005003218fc5bf9299061a2bf459381b90e761d9c3f889c9138e331c6678ba7183e21e4ac7823f0d02171c165966f1e6e16fc88e91bd015908fe0028b270e762bf41748a2f0e162d2415f8235017a2d3411f8215119e234c8c1831510aa020c33d901a857f001457e902f189e0ce2152c73b0fe62724641881b1032067c88089c7183e2e9c6678cc71c661c8c3fe866b20fa007415286f720860c52152cded195a0afc10b8be71552488448841158d8642bc36384870ab607d422e80ada1961682020c00500822da45b6811b05ce02b45ac866706c21fca056c00525322bcc5b68019032a045459f85c705962d9c3f9800516da27244e38c83174e3d6440c896f10f2563c31495710cee02b208ac005109a2db40ca929915e619cc3f9898d138e0e6c60f90b11c8e2b02020c0410fe5026e00c83791cce5064027809b2cf604541528016871b1b4442682e717ae1d643d382731e7a455c92780da859759bc3db8fab0f8639ac94096db023a16fa020c0410236272464191011eb227444c389c7174e1fb4165838d144e2c3c5af84230c3e199ca238af9138a1fecac78fd110f90e3616589c919060064173838d0e760eb42dd899502b63bca1d6c2e72532271c60f88ad107e20bc1b08815008a2c6a1c6c2e7059627246418ccf198e1c2c00c857d1d920e342dd815b1de64e1c62a934082b71d9c0ad8210871b271c4e488ad107e20bc1b08c5504aa2cf21b0c9d1130e27246418ef30c3e1d9c1e042cb9392320c88089c7174e1fb4165873b06c22c3c650842315f20ba462389c713922d1419785711ead0d867ac801925320b9c42681951032206c30c862907360c345038e4915d21fec39188792b1e21f428d8677104620c420687a7141a07d489e8f1516410b2e34a89c9190644047ac89c70fda333c66380190afa3b2462a82cb06a332cc587432f8e1609545a242cb80320b9c42681951032206c30c862907360c343fd82cb0582171c19786630cee19e42df887d1abe0acc00b432f85ce20c441a87a7079244f473580db2b06092c5a642cb8e1609545a1880f1605095660f85710ce63ad46529221138a26920cac76704221edc89e40418fe600145bf8019138e307c020873b164e0b2c0029153059a1e9c75a8b48808300144e38ba725322bf408d88792b1e27444c38c1f1392255466382e9008228bc385801904aa2d8c3338c71187e28949b987a7065e2d24ae28e6b01520d445938f87071a0d8431086a1032e06545e6438d800a331c702956886c310dc423872310fa22cc544852702e21bdc10b861c86a300141658b7e865f31c43338c1f0ae2462c1978ca5138237ca12ac005138e2e9c43c958f1392221466382e916fe28bc38581b906a2483c14987812be22dec37b896b1f1a085c2b881cb04aa236443d827b099a1d621a8c00516fe1a544e3870b061a2c9c1978b491c9e59bc8de8598865f45d401a40418082046a166c5db0aba59cc9fa835118390106002876716fe28bc94c82e715fa0ba40dc8b630cce0b3439d86ef164e01145658d9b144a27244e88ccf130e010428183c0859b00145bf876725322bf40dc8b630cce0ba41738a2f0fe230fc4e489c713a21e9c6678ba7183e261c3ee958f144a150c1658b271f0e1a7c020862104323bfc5ec42cb800a2d8c94c8afd003201145658e530b762d220dcc00505ce213489e87e30f4e500c25f8ba11625068e60f85710346036451441a9909a514cb6d414d829a31c208dd299037200145668adb15ca06a439d82cb1c6e00145708ad1008a2ac4572870b003218641868ad90c6618d43f9898d1392271c6638885183e3d4c08d8741228a2b541638a591bda27144df411b95b627ec00c857d15be046c1668a0d123a1c8c14d8297120a1bea166cba10eaa0a5c5d541a9800a2b3456d89fb15ca1c2c3f889c919060b2c40c881b033e)) (q (ReplayFast.packedGroup 6 0x331c66782ef0fd2490c2d189d1197e2214481857d065200343a08351200645a413e8463083e386c2bd8acb016202ec05b90eb027a0e541cd81e107924fb21a8c577092d00360028b7509f621ec468885712862dec9938f17001a21aa177c00516ea1cd43f889c90d9e3c844b58b1305d22bf41b2924b046a0f344079326832f001439a87f1139e2f1c4e38cbd183e27245b18b491d4e2dec0cb857115ad065e367896b21fe0bbc0028a2f16920f949108a5280bb010400c805d032e2b842be869516a61fc44e48cc70d360a1e62a87ed06a1065e22d8735075a017402080190fe22724663869b15ae1cd436787f11392331c64181a9138e273c5e384fb13a232fc60f8ba7099a065c7ac841d11ba06dc8b086792b1e1eec41a83c9038a0a1c40785c72b0e213455a8ae7027a0d9424e80c713d6109c2ce428785ce21345818aed06ca0a1c701840e832f133439a87f1138e1b3c4e78bc709f6274465f8c1f081627245688acf231212c456a8ab1097e065c26a88dc83531dd440d829b0ded065e2e3862b146a0e6c0cd8197035240e409e44d585ce21340db86790f7620d441e83d7050e2b32266c7350fe2273c5e389c909960e94ad444cb9906421c39a86cf09f6256c46e8977230d116e1d687f313922b5c02e804115ba0eb400c845b2c16102c3f9445b8fda2c2c2588ac319063d648808ccf143e1d0434a87f1138e27442058cbf163e00d45a085c7097e116c26588190c52211c39188b91512565cb2d8a7f042a016c57a44cb8ee61ba4391965b1511116e6638a1f1baa116c3fe44bf8b8e3c5432881f5076606a48f0445b998e287c22d896b108a072a22dca1f05d2007457a845b230503c634080bd215e475407886c28963213425844bd999e26ec7a7900a849b171c835824c896342c4263924e875b017410880190962171c1d687351cde1fc430c8b5113910eb625882e7109a017402080190afa287c56e8b6f075a18fc34084bd23aa2724b0587f0875b01045b78add143e006425885c705ce213402e857d075a23b44e487f12c163bec76181430f4e2b0c41888330cc619e41e491d51aae186415482931d4a0d944ef89e115ea238c45482e9229a2f5c7a78d32875b37fc42686951906221462a8e1d2c16186477d86ab0f4e1f1c5eb82b30c020eb2258c05d042201046ff8695003215f425887351cde1fc44e489cf138e331c6418bc7183e1a6c5f4944b10360a6c719873509f6353420e8c55168512c6173805d008200642be8a1f15ba2dbc5a087f3139212f433989c5096112f610886951906221462a91011c3a206cb058e331df613d43d38bd6896337fc2b883ad13921fc475a960b0f4e3bea1d6c211190622143f690ff12d6440470e8f5905de18a41d6449f80320fac1738365093a09a43588215012e57945f4449d8b8e16f4b6d86b7259d125e0028ccf198e1b3c39a8a2f10ae21ec4d6801d12d6490c0e5821728fe2fa211bc55d1d8612ec3b38b4e817b171c631405d800a01045728019000a1a545ba87350d9e1fc44e78bc7197a08dc05e8b7f000a0fac5938ad7000a1d045ba86cf0e6a1fc44e389cf178e13ec65e8ba71392333c663805d17d21be48c187670a02125c0db8078892f0014517885710f626b400e849c80bb00143a08955198e2dd43678735145e085410b849f109621ec24b88b30396017421e944b12d63c8430884f70de9127e00282e7109a563c33c8afd106a0d9402d83c90efe06aa24bc0050432085c6638b750d9e28bc42b887b135a072c3bc896b130a00721f5c84d07ee494c76140bd800a1a545ba87350d9e1fc44e78bc7197a08dc5bf800516921d045ba86cf0e6a1fc44e389cf178e13ec65e8c1f1a6e27246678cc70d2a0fac31f846919e2503459395f7101a215c43d87cd135a234424b8fa3040e085c05e86f90a0212769218778892f307c5d38a59105e1cc2234c5db22a64e0c3dd43eb800a2d243398eb50ae21e9c8a9937c846f00145ba87f1139e2f1c4e48a2f264e2dec68b88311066118c33181c914b624fc11b8b491c9e16f211bc4fb10f623444428eb5046e0faa03cc84d0f761f643ed855500f11076367857112d60bbc20e44418cea28a2212c66323a910862b885730aea18fc42a91d51372319a1e1c7e905f24884529885710fa3d1c4a1885509aa10921d6c72309962354b2342cb846a2d3203bc10300ed09ee581842315d90936b6d85bc847f2e9c1e78c6f106906e611a80b7092d046e4e487ed049902662e382ca80830014020811b003202645b68b6905ce08fc13d85bb02b606e213dc00516d208fc5ac929915e62db450d870b167e4b946f687f3055e27244e389d1196e26346418ba7183e3d4c4c3890b1d220e9c40c8cad10f2269431987510a5619a211fc00516da06540dcd15504990266020811b0372026404dc4210fe5026604d801905ce02642dd815b04f61fcc00c85bb0b464a642be89c9138e331c6418ccf174e4404a238f5b047e0ba47a98879275e1c8c430866f10621e9cae28e6b01522a244b588bf08321bd439d83ac847f320c11f427b932a1fc44e48c8313d24e1a04cd299013600642be87f31d8a27244e389d119061fb45d38c1f130e4404157881b07520264a23872304f60f0c57682a515d109ee3f989c919061fb4157881b07524a64762872313a2261c65f89c7183e) (q (ReplayFast.packedGroup 6 0x40aa8442801f00045b08ae316aa110c51580190afa1f0464a82eb0742294455189df042e263c48d8a370162106494c800f117a46c457d46a7901e1a9a306c91914e2070430646b5931e375437b86f50ffa085c21981cb003a246a353c00100322d541528b5715c6110c3e087ed11da4a6486d86a395f608d4053422985ce056a002c00504510b7600282dc8d3f00147c842e1800a0b82349c0051025197e002865e84b7001412d4675800a2c42334c005102119860028dda8cb700147c14631800a393a310c005281918760028d1689570014255420b800a082a308c0052151181e00286928c0300148b545fd800a4d722dac00527f5168600295d2835700140d5458d800a57c22c2c0052c69160e00293648b030014acf457b800a55722b0c0051885154600294c88a930014a61452b800a4bd2294c00527b1149e00293268a4b001480b4523800a4f22281c005263113fe002937289d700149cc44d5800a4e3225fc005223912a60028a2e893700145bd4497800a213a22dc00515f9110e0028b6a886f00145724427800a2b2a20fc005167110760028b7487cb00145b143c7800a2c9a1dac00516910eb6002866086db00141e34361800a1e8a1a8c00516d90cae0028b12854b00145b08ae316d61c2c1528f4916e6015c61f8e25064b1b3c3f683a11742265c55184fb10d632f47a882171f450a965b0857d0e82203c0c740a58cce20d448c87730eea187c030811b128621f47a981c1064a02920c7c0050d9e2b8c5b58a2b0f820bac3f683a1132e13ec65e8f5110f6020c43e889711b60a94195881b192a2a8c4ef89d9218a246c4809381031e52aa195c3a105d61dd408d8f5b0c6a276483a8cc91202063ca3b42a5800a2dac57187c1074228ac027811b1036325455189df019208644c7843682371dd4721404f87420bac31a80cf20e90006000804f16d102de0028b6d1de62d62027c0010082046c05b8dbf009e00040208b6500320a94aee82ef9d86494c23442a5800a00045b6811b016e2cfc027804116ca1fc44e38c1f2312102c58e40b7800a046c027884d00022db40208b650032171c05b92fd1bfe2d9c108823d2bba3b0c0a1855d0fa246146d883c90cc652248ea8d57272a018c151827d87322a5c2df423d8fe220c473789c90bfa504205bc04f008200045b28019016e0facaee40b7800a00045b68adb0fe202dc4e441c58bb20cac41783388237013c426800100822d9456d80190c7e046caee846923aa533c5b3411b800a2db408d87f08283109441840f18c7e21342e380f0816f1fb41da404f800a00045ac8b6d05ce1fcc027805d8cce0d82027c00100822d643f98adb15ae00145b68b651b5a27246418f5b110a286c97e8b671c3a08444188833008e25bc3388c892ae1009e2e482e7009e0de44918b8f114e0502000c04100022dc4002805d000201045708b7f16a61fc44e78bc71392331c34d8c8316be1fb48808f5b161e288433896808003009c00081c5016d081e3b986331cdd071639a87f113921fb43678cc7190606a4020869b13a2261c4e78bc712aa017400c857d12b613ec863827d1eb628843fe8061108e19c48b08f5311a224ac4a188351b620f240e281c1054a168c10382ef064a400c407823d04223b3c91f841f1f9e11ca192c5770c3e134c30742ef961a2b9c1b289eb0826134c56b861f0c1d081e00c805d0e6a1fc402089c9198e1a6c3678c830352256c4e78bc709f6431c13e8f5b144219c48b08f530ffa23444e8898712d600741038ecf08ce270a163c61f01490a966d8883513a2261c48a86a50c3e1e847708ad7168509f639a87f113921fb42be8c5526822c1a121c7350d9e13ec4ad8ad9198e320c0d482c715aa3a44510819780c2458440691fc816f017456c80010e6a01043f889c9198e1a6c6418027016e424431a8a3d159d02de56c87350d9e1fc44e48cc7190606a44e78bc7144219c47a8883106da2b3a000c0270002314a03fc36507b63c4423c89ea800300642be804100ba2b746419101143e2d6ca238f5b00fe333c3fe82e700021fb42c240018cce072c00083611b3501fe00c857d0082017456e80b716b601fc62941419006090c7eb407f80fe582c2e48a1f1906333c3f694471eb6440458587fd028225ac37186e51032420c18a407f943e1fc44e489c719061fb4a238f5b22022c2c3fd89b100fe27a20a0ca1f05d2007457a841306ca0f6c4f5407f8cce3c0430f807f14e102de50f8b5b25e62d043f989c9138e274465b8cc71906333c4c38e91288e44044e287fd0e46248405b87e50fd215cc5f3821700020c440a0873b155a110c7e888170df505063f487f31392333c65b8e9119064404a23872317ce085c18885710fca20044da89c513a2261c6638325054a483403f88170a8902de60f92212801009e002805d008200645728b75032e0bbc05b89e9000a1cd43f889c9198e333c3f49243139e2f1c65e86cf09f627444c38cbf16c63c5c3338c7106a245847a981c515fa0d948af924b159608d40a087cf20ae1a94767849b004d02de0028b750e6a1fc44e48cc7199e0bbc3f49243139e2f1c4e38cbd0d9e13ec5d3890316c62c4c7a8884b010622cc46d80b715fa4dcc0538f6d230a31c409ec239095102de0028b750e6a1fc436789cf178e13ec65e8b631ea2020c46d884b1392) (ReplayFast.packedGroup 6 0xb0441185c725320b34258966f049a08142df864d0ca21174865859c849b0b9cb6d824d1ac90946000844315c61fb44768019001e171c94c82cd15f63db405380f9046a16fc5a696db2d860944ac1427d85460ec4b2286ad04f909362ad95ba840b353c36386c303ea07c42ad8017249e01bc140827c837309341ed81b9090652220c7c001001e036c5a380190c7e2b8c94c830d15f6389408ac2e905ce110c3f683cf11da0ce419d8bbb046a03e45648b4d0bbe131ca30935f24cd036e00c811501e102661738365279653341348349081205cc092923a806700040198b470132179c00c857d00022b8c515800f0d2a2d542218b7318aa23b410286731d6a1e9c02b818f01b61f02102c00f109a00642be800115c628ac34a8b5508862dcc62a89971e92355431f820504fe389206dc00f109a0004571801909620b9c94c91eb15923cf457d83610e62493c15183c922ae036a13fc84d15c6110c1758a51031e277c4ec8663123647542d382a115f508165b98b5709f236c42128b248133000401985e700022d1c007809915ae19cc0c78b2a83831edc42682e723d61f841828f14831f28941588afa82d31a8c5a6409980022d1c00c800f16aa2b8c3a0884d16ae026459584430caa1b3c51582eb0fda0e8452889971546277c4ec9459197a085c4c7891b1202108437a85730aea2c9421e885911b205a49d8409980022d545ab8741168e110c3ba87730132203c33986cf088628ac3e0827f106218ac51487b112ed02660008b5508862b8c00c800f13d21f043f68997197a1b3ca2c89330ee61dd43b386950afa0b9c7618b2524c211b43d387212626150c04c95e919ed02662218ae30f820e841758a2b12da412c0c988df1202230c9c08c170ae615d410283d300a500ce00080990bce0064000800f16aa2dcc7a48d5502aa006400782c10002063c3e08823022a15f45718a2b0d2a2d542218c5511da19542e384b1059a4a645648b2515f60ba47f08a0107aa07041d480cf0065070669986b5134e0e320c7c019001e171c0008ae3088629444ec823f0c11045642680190b8e18fc340826118c6045452241558afa2b8c515869508862dcc62a89970b8e2d5ca698c36813300042f3818f0032003c0008ae315ae2d545958741088628ac0aa809916ad055636782eb0fda0e8452889971546277c4ec84fb197a086410b898f123624040aa944b0381063e00c800f0002179c04c800108862d5456b87730eea1d045718b570d9e063c407827f95c6110c51587c117060bac67b89df13b2085c48d8901038315dc531418f96aa2d5c22187730eea28ac315811b16561b3c3f6899709f632f44bb918710f905561758eb9039621fc8194101901e2dca027d101288e3d6c3fd400f800200642218b61001e36bc5a38ae3009e04040c787c1063e203c6aa8b7316aa28ac2be8835138a20c43d6815513be27844ec898f11c622a448c81c115f60ba476f891b14460a9443d8857010615cc2ba88931286236c42c8217233e1bec188916f074e0ea43ac94ab221a381a0e0c7c1168e110c1948913038227a430f8d0882ab36bc2218b61031e05543e04101968e2d845aa8b57020205267538b7282032cac39b8b25168e36bc5b0844314560bac3f6841912ca2bec6d68835138a20c45c780870e222b244ef85b32a4e238c080821717dd013e000800f168e36bc5b08ae316aa110c5158019009e063c3e0880f16e6355413f89df13b2263c90689c51062085c3d6929915f60ba476f88c310fa15cc0a4427f8886055618f8154831f2894304404f8afa2d5c027807f901e015c856404f95c6110c3e0818f0ed21ea4192400f8002179c000801916aa003c0278b5716c201fc13f87c1101e35545b98ae3088628ac94c8afb05d216ec59289e90c3e199c7798c3f1d7249bc4ef87af0f5a15e42bb88ed1306238c5008053042e0c441d38544854b283477e886085133d4c30a8831106619bc2c8427f80022b8c22180190fda23b452889df11c62fbc10a929915f6029c2dd82ca80ff110c7a491450451013e5b08ae3088615f438586cf0e6e2c942e48027009e3d245b98057054a30fc1c0807f13be27844c788a92b122f5c6d68db1230a2f8433886fb04320efa03fcb25088628ac88094471eb61fec6d68db1230a19c403f887d07aa2bea027cac90e6e2c943678ae3088628ac3a0804f054a0e0456b86671de630fc93789df0f621ecc38988ed11c620d41e4830315f60ba4500833d10f621f407d828911ae085c4458311052e09fa181c1b92912154c3e842a595920b9c39b8b250d9e2b8c2218a2b0f8232541758a510192277c6d68f5111c6246c5f78215042e106457d836504d2092415286670aee271402942a58b4615f4181868d08260a9220cc7ed11da2e8438980a6854b522495293ca814b20d451283c929122bea027c7410e6e110c51586ef009e2b5c15289df11c6460405242a5888628ac0278f5b014906e6660906b2ac1029608d86670c3e1dcc3ba8dad138a1e84052887d1302516a027c7730eea013c08d8dad1ea225dc674887c801f168c0008b6116aa00641528b570d4e3d245b98d55001e00045718b55088628ac00c86b713be27644c788ef241a28dc10a821725322bec1748a01118610640dc8667187e15e44e287ad00a506e62d1857d0b760c0c0dc8b4c8d6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27a2030c00b001204b409e87f3139230f464e89d1130e273c5e38c8307020ca41ed880f00ee18bc4b8851d103a3f4414f8ad516822d0c1cd83a90066011c9f680610e72078426f413d8012002c096813d101e2d743cd8a1707ca2b645ad89e7106607243f989c9139e27446418bc7197e485438b896f108e1c8c45c81e902862bc417483ab1376293c52382391975050e1c0915f19820b245e4944e827b1fcc09e841d101e053209ec2e7028501164e48c831b9a18bc40e829f13a2261c7e890fb187a32444429451291e04f402286d70f5246144dd813b040a244c2b6893d056e36d2022cc910c5e35ec57b850124520eac2c780d311610026005804500121fcc086819d15a610dc28e8ad4833b1fcc4e38c1f05d6299c20e83b50a56107c83488310e2a491a086cb0106561474581404595b20f945338b068013002c00786e1008a00244fd8ad3086e2b745678adf0fe618bc4b889c9196e228c2f0876f190619bc848804d92ee4612004c04d14ce107424d8527083e1b5c3f989c9139e27446678885178e32fc6d68f512cfa46145d0800d0106212c43d84ff0e72232c44f887500120f1a026cb010a460cac5018b0b161a1fcc87d86d71392273c09d84fd187a320c5e3866f040a20748c28033124e2184a4787390576551c4b5404585ce002c0268437008a1fca026c7410476299c0ce841e8013124402682eb0b460ca470684271c4e2904709839d021a002410e423b8e822c040cec7f31d2a2b5a005c00f00162b8c5ab8b61033a08ec5a38149901e052211dc19d07022d5c5b08a2b088615f42d181c115f6203c5b9801100ae30fc36b82e91b5a3d4c8c282a507aa212c10289df13c2238c48d88a920061d545428295074e0c42102cf5b008e09f209dc9c919063d6c09d419d85ce2d5c5b084430f821fb44c1819d168e01967538ded16e61e9c3bd87dd0a86019456b419d8f82110c7a88b571b5a0e8459d857d0b46063c5b9801100ae1b5c6d88f17230a29445d083c907a2277c57d8b7d10ae238c48d948921d6104c45e418f8ef63ddc5a580a4829b126c78b89e8828f2b5c586413d9eb62dbc57a813b92de011c14487228163199c30f814c80ef10742958db10935002e173800b086e2b6403b8ad51bda1fcc02e8ad7232901de0058add15b210dc1738077159a02c456887391c7601744e489cf138e320c4818885178e2e9c6d683ab1ea6020c42b884b11b6250c459813b07022b5c56f91950dae21ac61b87f708ce13446da87530ee2443209dcacd15ba10dc5678f1d26b60f3c0538f6d0e82411409e40b1a542003a03bcad9086e27ec173800f03822b3c9508ad10e7238ec02e89c9190642446d68f512cfa21f403b80a995ae2b7a03bc5e10fee1fea005c2e7001e01dc20e800b0a561fcc4e78d371b6220c424d87a70ef6417c3ee8d01085e150c1e386210e72128a005c077083a0f94254800f0152116c174813b079e13fc1eb83d525420f1c40787391c76126c29389c9139e1b5c0738c3f199e22145e3871d273e08ec0418857001602c446d89431b6a0c4c14b910c82770f94638918501d72b5c24d40a987ca0b9c1b281c1065602a422884572912292402883c9279642e41378c710d161bfc1a085c51ac23b6a054c329083a417c0ce849b084e1b5c6cd89c9139e22145e38f512cfa003439c82050b920f1a03bc2e7001e01dc0a3824d031e003c03b8147101e094422c924f01d61fcc4e48c831a5e11440a382e701521d9c40c898d074e27a402e813b0c522d6c55f8b5d15e2002417a84bc81530b9c76080a913d204ee4e78bc700ba2d6c3cd89e71fa62d7458d8af10cf21b5c11d40eba56217341bc80eb03e641dc09d87d50c32192c3b383c91cde31c47e94251801e01dc0a382e70fe627246678c83001e1c043828767042a206430c859f018e342c0a18af0833b1734102418f801e01dc0a392a108ae417c173818e828f0b9c0a38a6704a23aec5018b0b160e2b9c5868aff28561ce471d88311b5a06743fb89c90ce2320c152827d92de1c8a128c2e7028e299c1738b0b160e2bfc0228e3a828f3aec22b905f028e34bc3f989c9196e1fb45838ae7161a242c58141479c82172483d88cd028e1e741d08f05160e2ad40378d9b00ba191a03bc2e7001e01dc0e0824d901e063e3f99687031d08164fa955282f30f6c1b2834f1d823ddca1280e1018a1c040bc8459256107061ed836522be27ac73a88f1101e3ddc49b879d07664fb46bb8398831f279c0a1c05d13d101de533814300ed051e68d9009018e186483a414396162c1c39c8aff08ae417ca158ded25422c0a03bc32905ce1fc44e489cf0fda2f1c5858b071b5a00cc586804580ba2b5a019d1851b6219b4435400f8066003c0008ae30032213494c8afb05d201143e081c1096209346aa818f159201dc5a3404580024a6457d800f109a01141288b46813338fc04c40338002110c571803316ae0a0457d84190f820ba4007801916aa1cdc59285db0d9e21348a98ec302861e9c0a38b7313d220c48c28eb50cc60f245a3820504fa355a0a3cec30ece110c4f483eb08d218640a34281801e0064000803316aa2d5c39b8b2504ff176c13f40498bb6012213fc55d109a454c76183650f4e20c4419866307920aa436140458002110c57187ed11da4f5c564800f0032011408a424d8032) (ReplayFast.packedGroup 6 0x1a4004800f00fe110c5158ae316ae26a43e082eb0fda25944cb8143164a06745a3856908da28643218ad716e6004402b86d719763d9446182b504ea255c6768ff50ff506fe42682e702e600ea0cec44315c61f043f688ed07420bac4d48b570d2a003c2d18ad716e6004402b86d7033a20e40df8ac901a60c4c472870711bd06fe340884d03ee174c7c786c715f62f0c05382e5046a0de4afa419d8d02110c1d082eb14560f441e783d315f64aac56480d30626425447288df11c615b42b788a91202277c76e87550ea6207c26482790c7230a20bfc7ed11da0bac1e78163974228047aa8a108287110c1d082eb16ae06741028b4716e600442b486d7185a42544ef80d3103e058c564407f80d2002403f8143001e05fc20e83c70e721fd44e78bc7039e05a20bfc6950fe627244e789c7187a320c4818d37178e307c0bf89fb15a62b745678ad5176e2b44a22967d195e11b47f992211cae1ce4425887d10ae0fc4a1188b3129a0e8c0df854b131a128c14c8431126a0e4a0bfc17f0fe5050e03f806900121a540078143095210dc20e841f0bfa0cac17582050a4e126c36b949d1182255c46f88a91f7e3b0c3b3879d0eaa1d4c3228275000e154427a863c840b21342ae877b00763c6c0f8868505ca08120a1c84d001e15746298c3d1906050c4fd8ad315ba2b3c56a8bb70fe651144e38c1f244259f429b82930bc22f0c56f803b03e21a1436441438fda21349818b0b14062c0c580814315ce0934a1588330bd60b9c7618365079206aa126c84d0aba1dec01d870303e21a141f194df040b2f0c364407f8b46002434a800f15ae067403f8add159e2b448ca8adf0dae1ce4615846b040901fe0078009033a2b5c034807f083a107c1e3832b0a4e126c36b873905d61fd44e489cf199e2f1c38e8235033a213434082e7047607dc2e983790d8e57d45e1423b80a2109c13582151c25081641888332cfa0f4c33f407f801e00240ce8ad700d20024426800f05ce08143b3879d03ea01fc3f9420585ce002442691eb2d9a0b4c168958700a21fcc137826b13920d9410a8ccf003a1fb478e8e1315690676426868128720674322879c839f1dec42682e723d600ec3d381f110660f2427f8365081d0676426868128723c6c1728bc282d310741e383b50a4e463c24d40f194d63b048dc40698012003c07889e902d21f042218ae316ae2d1c3f688ed109a18fc0348ad715f62dcc99993d70cc642bc5644169801e0024078872f02d210741e386210e721fd44e78bc7186e03aa0bfcad702a105a600480f1001e1cbc0348ad70fe627a40a8935b159d05464e489cf0fda2f1c5858aff160650ac8c78b0c80ff4554a158aa080d30b9c2f5863f0e5e0d9402281f703ea2a32022c84d0e8a4f2c207403b8ef601e2004c03b00d226a40228b6115c6002403f842315f60ba4407856b0cce110c5b98011187e00c409fc74f2cf101fe2b586670886187c571870b0f822e0c3f68c712a36276447688310c1a1d0c03f4069807601140078069001104f66758afa80d3052c5b0866715c6110c1508afb23620ba43e08069168e203c5b98011144630fa022c03b008a00242218b61135218bc56b80111b9a277c47789e900ff0b9c57184430f82325467b80d3042a2b2472888fb02d1011601d8009001e052c1508ad715f600440228daf144a3892022c00f184e4ac432584431a62302c346801702ee185c6ae89e90b3e031c64a403b801200ec03f804480c301844e4410590f2563c50690d110c102b66e987230c52206203fca1707ca2b6403f8b2d0c4a15ac3f9813f1f6501fe50b83e515b2003c385814b16360a8457887f305d227244e387ed174e307c58388792b1e01a459e80350ae2329408295a70966368a034cc27249e4ac41738d31101e302c2768823002e3a3403481eb02fe1f24ac6404580760f9456c87f313921fb44f48b068077002402284a9086e01fc333803b083e497430d87f301a600dc2138075070220d40a884fe8077011403f8667001e00243f989c7174e307c63888310f4e0f240a58c2705ce4ac415084ff249e01a40568379007501a661392b100d257144078e6b1cb101fe022800900fe1fcc0ce813c839312cc38c419d883e3d440ce81cf07690676136814da532116a03fc04500121fcc4e38ba7001e052c61392b105422b5c325845b00fe0ed4694813d93d20caa03fcd3118161a3400b81770c2e27a423a8e290655011e30f89d1130e32fc65b866710ce20c44e290fb1fa240344d284fd1145011600487f305ce017456b89e90fe627246418045159e424494c8046808b27246678c1125320112023c7f31392320c7628045159e2b3456f8f51174217840238efe808b27243f68ae702762c32005c6250ad6382c69d4009801600244d48b6100fe2d84221862f16ae2b8c00787c117060bac1d08cf713be278483a8215115203347a88dad19462dcc02b86d71e2e46147e28ef0803b107c3f68b008013002c0048381025a04f43f989c9139e271c61e8c83178e307c64e804516b62b641f28b3d25f248546578d4b101e1e6c5ae86d712de26ec61287fd222a00720a1c7f3138e307c91089c91906485466783ab2c42356429b4061987a18946c98d3a808b002c09e87f3001204b41c082e7001e1b84030814300ee147402e804515a9050e3f987411d2a)) (q (ReplayFast.packedGroup 6 0x213401d822682ef10741e387390fe227246678eaf042a252a03cc039000a1864004817713f62b745678ad10e7239bc066876700f22b7a0bbc039000a00440bb800883b72c2c39c8afe82ef299c007800b0c9a439a034c84d28c100e6002861900220024007855d0e5e00e403484370076028619582eb076a19cc20f841d00fa126c2f486d707b101a600480050c3201a43f940398012003c0028619002200e421b832b0e5e107c2b582eb083a157401d849b0dae52744ab94f50b1210bc06980a1084d00e600480050c32004401c8add001e1cbc569856b109a00ec56f86d70bd60b9c76185ab0cbe018c78e81f51cfd03363f88e6f146a273c1d28bc72cfa34d201cca6700d2366c55a8379007101a64e48c831d463b0a002c01100d200140bb8add15a2033456a417782ee073e20e83b5078e067639c8d21231105de53380f196162c0c57f80cda31237c471d400580d20044004800f0dc2213406689fb086e2b745678ad10e721fc44e489cf19062f1cb3e800515a63dcc8df8f9f07460e9469a8d7a800b171c8908599200a353c687845909d204f49ad80050b79033603480110012003c066841d06560f1c175873901e2107c8ed86d70076126a078c41d078e1ce4175884d0b8e44842cc90051a9e031c687845909d2005c09e82df093603c4028842725a627244e78ccf178e0c54aaa886a819b00240348011019a299c005cb0b14062c0457f8ccb0e72002c4e440cd909a003c2e391210b3240146a780c71a1e116400b84e905660b7c078813d019a19243b387db0f4e0b4c41891b70cc6432c2e140cd96162ad457f92d30e7227244e78c83178e3d64066413d8ef61eec3b2828526fd03365018b0b28562c3436b8d35047901a60348009001e1cbc008803b000e353403ec3f900fa0bac53384a9083a0ed4213841f0a4e126c33980d30dae456c84a891b107211c41cf839d12e6409c4bb407d960650ac75a40698012003c033c5cf0aba21348e386c303ea5b6c3ce82df1e3500464f4806715c6110c007806900121f0417583a1027a06dc0ed8b2500fa186431f864513521e740bb8b471fbe15a406680d508861f041d082eb1456050c0088b73103e277c4ec8e9b1f8a246c4808ff5184505de5e184430fda23b40bb86bb0d72406203ec009027a1a14033806900fa2b240e7822300d2019c03e8ac9001204f40e7800f0d0a050c0ce41cf8d0a110c57187c10fda23b41d082eb001e05dc2e389a901a60c4c46f884d02860ac40f889010d922bec773855b079e059c61d84750c2d05de1c38a451cda2bea03ec067001e00240348ae3027a076c007807d03de073c342809302862ffc2ad817683b7110c3e083a105d609840a58b471352076c30c895f0419076e0a582610d0a076c111c84d03e2334209ec06715c61f0400780690012088c09e86450f3a45fa09ec0692806019c2218ae30fda23b41268ac904a22bec7c9801708862b8c3f688ed1a622d1c9eb813c849b019c034940308862b8c3f688ed001e002403e81cf049a005c7c98afb04a331dc053424d8aaa1a0c5ff4223a806110c3e087ed11da33945a3926d15f64f5c106c1db1591019e4f48066840b092caad4185909a17ac92790b0810318dc3b7881e80cf01a4004806701022b54567800f02862b7c0c28ab10fe6271c5d393d705622b320c2cad5086e27ec00781cf15a62edc3f985e1195e27244e38c3d1906307c6a59445244214dc4bb8fae81031a542d1807d15621fcc4e38ba705622b3c78e8acd079e4534895406780d2019c004407d8ba60812033c695001e050c033807d09520ed41958081083e08341e38185084e0a8422d84ff1c0239c42a884d5073e0e7421d863c830b01f4007806702860cac040841f041a17f4083c3c706560bac007814309360ed4254884d0dc20a84858845b09fe0e6c0c2822311da259415f8f6d143208d40838b4d042a3abc46f8901293a1b7436f83ca84470bac66789032b4e12cc757838f10ba0a549e0420d909a15746a990e3002e07c434286c90c8a2f0c3ce901883b71574426943d000e1a143228bc328064322040c3b5109a003c613814b0c7e020421382a12562116c0fa93d70e8a23cc4a8819d0cc61a1452c9403002e118cae6419d8c7e213461392b103ea1d140a58177a562302c00b81770c2e112473991930851020631f814b109a07dc8578a6b29fa46e43a286850e06122c10682da80fb314c0ce8067001e050c61e8c830fda007464e9215161a4c0c581871712de1c8c1f8807d01020a941588ae6833b314c007863f00ce333c3f68c110fe60ac478e819d15cd073e31f884d215e29ac342917e833b271c5818edf183e2e9c0a58aff02862c34613884d05ce4ac4078818b03ea2ad49a98731067a177411a82a51e72374c5504067801e050c1308681039e0cac158845b00ce237c5d38f6d014e03e411a85c50e5617ac5a6848708ea500c116822300362f0c30b4067801e0ac422d8261109a067420f8d3105ce302c00b81db03e2109c3088067042a0e6c20680711d6d073e0e78c52840b59b40898a44839f003c34a884d033a168c66787ed0fe6271c5d382b115ce563c43c8a11079221342f582e72562561c0fa8d871fe10676340863f215e171c890966f148a1b1c9cd81f51041050e86e877b2a5a28b2034c9e900d101fe2ae878a80d3) (ReplayFast.packedGroup 6 0x46443494039801e002401c8733001e00240088005001600e41588063036e21340a58c272562062c066807d15c5033600587f3138e2e9c03089c919063b1478e800f001200140a1884d002202cc3d391eb0ece593c4c6839b28d63e8450683c9015a24345dd85e1160502ce4c48eb517422c0a031c4b102861a4a030c4ff0b0500e600780050296002c00480110072500c4268c2705420b9c95891eb0fc219440fa87670aaa005c2fd80e50496478478e82db169a123c23182150b3e031c030806280fb1f045a3811515f5018e6e4866080c327244e38ccf183e35cc7a38ad48073500c39480390a7617ea01cc5df03ee21348878b910072155481a94de80772b8c05987c080731c0c4a591e08017003c00280110012002cb758039007626a4564844315c6369c39987c0807700240088005001e5bac034800b0dc200ec4fd843715a22b4c312856b0fe63ecc6cb89c9138e066c61e8c831a76161c7fa881914f20a7c7498bad0dbe35ea01dc00f2dd61ccc00796eb0d1201a40f881b700161b840a1803b09520cac1e3841f093601843ce818b00c6109c15884ff08b6034c2b582eb0d2a29bc70086dd0dbe16242c58dab0c3212848c98dc10e5603ec11a8859014e22dc47981e91bb9018e34480910ba6443c0b287cb1cd5018600796eb00d22134005803b083e15ac19582eb0286126c254870b0072109c069806111da0a848f582e709fe116c3d387f9067229bc700883901f608d436e86df0b1217fc11d8ffd11be09dc480839480c3034c61e8ccf0b16164c709403b94ce1fcc501807d160100e6034809125760592005cd3100723fda002c06116ae2b8c221800500220024007800b168e19cc09e89a90c4a00ec592859701a60614564403b93522b8c066855d168e15c44268b5715c6001ca1e803b07be075c4078b731e92015cb2086d70fb2018c0bb403ba87a001c5a385710ce621345ab803b0bf62dcc7a4805703221b5c3ce8063034e20e41e4817785520e641b3827315f60ba47b2413d800a002400787330e5e0832005c00900c22b8c0028011001e002c4d48185019b2b24050c0d3101e01fe2218ebf12ae2f542b58b5714562dcc7a480570dae12144618753074e0ea417683f48017003c0048011000a002c03f407d83de2722033c12107ce0d12030c00500220024007806715ba01f456a819d00c22b4203ec43715ba27ec1c08009001e002c56887390fe2272464180a107be06b40ef807c814310dc56e800f0012002c56887390fe2272464189fb0702028409e807d95a62ac42b58f9f237e3dcc9d68a7880cf00140048067002201f40bb8005044603340e7422380fa0014004800f041b21342f5880f05ce493c111865103ea525410642238bd61e74037822d21ed083617385eb109a005c9588555186253020bbc0050012003c399817683df30f48528ebe83bf1a240f8884d0ba6045ca0386c703be156c0d3865e835b1a240f8884d0b8e2f4c36396c12b1905de03e8005002200240078177083a0f1c39c807f083e15ac66589c9139e2f1c0c2805105ce00ec24d89bb10d60ba411a845b06ca09ba0bbc07d000a004405080cc827b21340fb8c0705be33eca4a40cd825a18942b587f31f66272401490a481430024007807f8b8e213425882e702ee353c802859b01ca123489f407d8012003c030800480cf1ccc0074061909a17ac76182e722a6493c3ce87a7061220ca005c0670b9e1cbc42685eb05ce454c32f81f52cae0392002c00b0f82110c57187ed12ca2d5c00280110012003c0308b2521f207c44268689007202cc2e99407022e1b1c2ad82e7035a197a01cc68903e2213401c40618f82110c57183a105d6024c007872f00d226a45a3862512be01fc564400b800a0044004800f0dc2002c4fd843715ba2b3c0308ad30c4a01e456a806915a21ce47b98e6f019a28d41d183a51af501a60f8884d0aba01a203cc625195e1fcc5148ff313922e14640406195ba07c4426800f0e5e2b440ce8ad50d1200e62e38038801700140048011001e1b8400582eb00c2299c254841d083e15ac03c83c70e72067466591db076a272436d8c3d1b0601f47f6842680fb332c4e48ccf01a62a4c7098313087631f203cc06114ce07c4426855d00d201e442681f10aba01a400391c70d9201f40ee877b1bd501e630c80a10ef63b0a030c1f1109a1a543978a67083a0f1c0ce83b50c621a2401ccbd321ce1b1a005c1f1109a0cac501803900162c042ae8069160601843f940698d12173c3654039865607c44268093001e1cbc0ed80f10fe21a242e389c90d8e320c30c8651241e20743ce82e5073601a46af82310b85001600287c1001e00240088ae308860e841758b5700f200e2059c9a90886369c5644079801e00240088ae300f22c9422187ed12ca2d5c87c8009109a003c0088ae300f205dc2e3844307420bac5ab91210b3240146a780c708b212342748313027a239446f88e316e63d2402b88a913be1b5c693949c80f3110c1d082eb16ae1cbc01cc9a90c4a00ec5b98f4900ae008c36b8d5a800b0044004800f000a00e403c80b3086d05de90782e50ca21e747bb87e313b61aa424691d2816710741e387390fe2271c60f9189076a2e9c4e4832b05d618640bb801d0ad6476c7058fb30db6109c06380b31f36116a0bbc32b0ca2483c3ce81770736))) (q (q (ReplayFast.packedGroup 6 0x1fc0a887ef1fa6076c3f6896513063d4404e8b41163e4bcc5b78ded138a1eb443d889d203a12648d281990d49027639c8b171d4e2c8204bce4102f20b9c3bd905f1eee1c0c7608459284a038411692b117c60a2c8dd87bb1ffe050a031c00506aa002400f801900c62e3c2138ac3158257f43678735139206cc0c0825a80c7582c3f789cf178e27241aa832900fe018c98082111bfe06ca03fc52b076a107400783c680c71d043f789c713921fb40318b0b16822c7c01a89e880c71fbc4e38c1f065200744f480b114ee2c6a00ecb0327722bfc007c80d1d8d0026004801d15c6001400f834d109a0c1c56482e702e6003c0df85eb02ca025c03180511352559c5d780d32db6005c037807f0aaa2f0ca60400f96ae2d54002801f15c6006404e8b250e6e110c0aa8005069a007c183801903723edc3f68997013a0144007401d8012001400f834d109a0c1c173801d086e2b7405281bf0bd6025c8ca805115a2559c5d787392d9a01bc3f7876703ea2a82052c43713f600141a6801f060e006406d8adb03723edc6f089c9139e320c5e380a1899600961d28024813b171c2ae83eb1d8604fc0b084bb0a2a0ab41b0401d800a0d34004884d003e0c1c173817306aa109c56189f7003a17ac0b280631346025c0288ab72ace2ebc39c96db002e01bc0de85550c8a530204bc55d0b9e3b0c09f81610dfe12ea031c72f112a405200ec0050012007c1a6830706aa2b0c00c8ac103720392007c84d05ce05cc3dd849d08c61ac46778235093e099c5de809713c2572c3b24009800a007c0078ae316ae00740318ac9001202740e080a1025902760078b6116ae007403180090cce110c30f8ae3000a2b247db8b8313be20c474d8057222e063c4d44009800a0d3400f8ae315920b9c0b28b61088627a47db80a5135218bc04e821504d209c412480510d1a04fc2e28121023e005c2718008814b110c7a88dad07420bac56485a30afa063c9508b731e92014436b9185103642e41e483d113be0854a44887b11c6246c18b841301922242031c01d001e2d5c002801f00c604a45b0832922be1f0463883d107a60d646d6886111ed018e1a68e6501b900760078b6116ae110c002801f069a00645aa86cf1142007433380a500c62c9439b8dad092602a49258603020102a633384430c3e2b245718a2b1f6e2e0c63882eb0742407c4ef83d107a6079409c88e310c21c8c10c831680c704fc2e487d117f616f42a98062814b5224052857e803b2b8c0028ac90afa2d8451584430b46007c1948011164a389436787371b5a0bac3f683a1132e32f47a8887d1096235c02789df13b2238c48d8901200645a47d18cd710d6032405d831704324ec2008c13f0b9216f4835868c801f001400f8329003a1b8400882e7001e02a44fd843715b22b7455886750cce01744518e3b1d362b4495089a30ac615ac75f860b0b0e04e406584f3082e2f7435084450db6260448e9061058d02a6007800500220b9c00e8355157e109c56189f70cce187c09e89a300ba07bc71d89830d422714083400f800a0d3400f801d00220b9c0b2815d15ba02a400780510bf2559c34685bd0b7e0484997400f800a007c4f4834d05ce059409f800f02422b5c08f844d0012138c9e580172a960924afa8701051e1f2416a4165848a419a007c00f0d1a1712054c00505ce0d34950805115a209bc39c8e3b046a273c5e3886b01510576002801d002227a41aa8abf158604f44d1800506aa109c31782fd13ee3edc6de89df13c236b4b3e8f511d3622a443d887d1ff224fc0ae8ad7158905763d486d71f8a36d413c885882871dec256413f88f211f49e59488827b00141aa801f2542070455b825b139238ea008c01d000a007c1a68119001e004421b8ad915ba383417380dd00ba3972008c005003e457c08c800f002204a400e834d1c1a037408283e5142e3f4c0de8b2c820b041420e83c7083e1ce461f87a90cb10416002801f0652187c0828b0b0b422cc42c28c710cce20c4175856b03622764306820f027d041630f81050fda272471d967d282604563f68983203e041e8b081a4820b2bfc0588e3a81bb2a5417381190d1a17147be93cb0a7a120c29887dd0f3a05ec06e401d803a04144fd8adb086e2b6456e86750cce23844514105803a001400c801106aa2b0455f8ac30cce03946d893aa81cb096c661406382421a3a00ec005003e0ca400e89fb15b610dca6a8d2d15b22b746f089c9139e331c6418bc7035236b401c8033015100e664190911ea2288200ec019002200141aa8ac1084e2b0c36787352bfa272415781b28023001400f834d18f1003e5f1801e8017187c596400988f21a72002c01d0702018c01c800b000a1c2c0088009001e110c5718ac913522d1c8768afa801f0fe407287f31d8a19cc4e489c712aa307c6528255244228a44e280131e8e270448981c910f9002600e8009030a003a030c96f00773d6408280ac803b018c01c800b000a1c2c008810700763c741fc87f301ca27244e3867304aa320c00e8ba7041e46fc0304107801200140318011001600e4ac383c91d96003c0ae812907f21fcc4e4801d094a041c21b40638072002c002801100c634e4072c3f9168e0ed456a8abb16520336312951080c7018c0028ceb17120dac76c8ee880fb28a41da401d803a2b4a031c0050022) (ReplayFast.packedGroup 6 0x260028137000a2b840028b5f009e003c0028009009e453c3f98ec515f2020609d8cb280c70e9c40d829d18c1013e0028ae1000a00249e68329001200145af8ac71b36299c027404b800a14a497891dc8013001409b800515c200145af8009000a003c031812901320204096801f000215f400296030fe627246418f5b13a2261c4e78d371d8a1b840948b7116462be46d682e91ea60eac43d8861116221d4490804b013a1d7c47e8447074e1a5c6cb40a5800a2be4174801f00021b840578339207a342c11c83a7043902763f98cb70252477452b8619074e523483b4099803e000409485d7240204b4040c01f0c5e365c1d387f313a2261c7e890fb1392320c6e68f5b1d8a0004370800516e22be409d83ab06e635ea007c0050102003c09b4081800a2b82007c005003e299c5874009800a2b84007800922be0014031ccd3009100260318005065204a4004809906ee02045af4099800a580c3f789c90fda00745854081966a2c3c31787ed1b7a25944c189df1fa23d4498a8e9b07a23fe45f8905880132a44002960300121fba032c0b1160d018e002832916be2d4c3f789c9001e1fb4027c0b1262101269788830801f001409b400984062722002c005003e4a64002801f069a003c02782e7109a00240df85eb13fa21343ce81ab03ea4f2c1e284108013003c0318ae3000a013c0048b4716ae110c5aa86cf00922c9439b806516e613e4744899713d21fb47db4065968e2b8c22186af12ca462456b404980322b8c002884d05ce2d1c5158443003e0d3417791531d86176c0248b731f6e0bac1d080650d56186431f82a90ae219cc1e4888080cb00141a6884d003e0b9c0b9809880c7003c002801f069a018c56e804f05ce213404081bf0bd60a0c03291850792103c20481ab03ea0db476195128103003c027884d0012018c56a8ab115ba006456d94d51a5a37844e78d37178e431ca2c80810cc619cc31f91d515ae30ba040c695000a36c456f82ef15a211b440681351dc1013e027800e80c7003c004800506aa013c561800506aa013c55d884d05ce007c1a68063037e17ac14187a900ca096c4cb918f230a2adc1e481ab1d8501961ed833280c700141aa804f00322b042be87351a820d544fb84270d2a096c62a93aa809f21341738005003e561c85881f7078a4f2a007c009001e2b8c5b08b471b5e018c564804f05ce2d845ab844300ca1fb43e0880f1e922952032cb4716c2110c4c18064809f2b8c0028b571456110c00f801916aa020439b846d1bda34343d9809719061fb402787c110fa27a40f18e44812f25944cb85b319de20d407c8235183502065aa857d1456110c04086cf05d61fb41d09527130620d468689b9010e3c3c4ef82c5131e238c48d857510aa085c37d8317019e046a031c0630012003c6d78b4715c6001400f809d164a2d5c5b0909902522d842218097135218bc2cb880f195a3fcc18580d50f820f4c1e888b11c4102760318009001e2d5c5718491025236bc5b0844306ee26a43178db116e6203c3e081150f6620c2031c1290012003c6d78b4716c22d5c5718a2b08862d540318b2508da36b46f687b3013a001400f832906b1027647b88f910c2013c4ef8c9b2a3216ca040c1490f81018e00c8005171e007a007c009000a0d3403189fb15b22b74b4a8ad5001e2ac4173808100a22b44137846d0e7238ec4068ee1046a20d44e789c701fa2f1c60f8721138a2e92040c0050012018c56e800f01022b6c56a8ad9013a115c82f80a4813b2b5456c9695086e27ec5db809d1345003e56a8ad92d2a001400f8329025202a40078ad08153020456d8ad91c822b54b4a843713f62edc569809d8a3a18bc3f788a319360dec2d64081886e27ec6f089c9139e274465b8bc7130e090a031c009000a007c194835500c6020455d8abf158619ac04e800f156d0276002809d014b3a9c141409d892219ac0028355084e1dec68089a30c5e271440781151f6d0206031800506aa002400f80a9010202ec1aa8329014a04b4064809d0a560ed420e83c7093617f46d940c9967a3f4c5ad8b1b16ba1e6c23686d71855027617e809d143e2d0458f92f316de29b468284951bda259c3a1915a813b03744e4809d0fdd02ee002801f010200241aa880f065201fc0318081000a007c0048355015202ec3f78fd3020a2b5a040c005003e002403180c900ee001400f892300c60024064823509220d5405482e7069a02041ed812d069e27a406d898301a61e6c45640dd81b627a2040c00506aa00240408b5b16624bcc58584eb138a0452040c00506aa03744cb80e1142e2cf45838b5d25f22cb47f983a10dae4614a4e89d9242a25bc040897681c336b4070967d1ea221ec49580e50cd63a9c9e9811481cb2d0c59486d7197636c42d2951a81c32c0c7538b0c81bb1fb49dc93dc81931dec1aa80a9019214ac1da83e5083a17f4407841f0e820b9c1958ad70c36196475a83c10e1a3c844c140c98ef61d04248835501521b8417380c916b62d0459892f30c5e29b439e8ded078227144d08981135e352c3da40c9901e032206dcc3d193a07ba064c77b05ce02ec3f780c905d61fb44c18ad7115a034c41f870d0e222cf4596882f22b5034e333861f078103263bd8b03160e4ee458085231c560c0205dc9c90fda043458340a9865205e47208097014b)) (q (ReplayFast.packedGroup 6 0x48400b85530203139c2a040fd80021b3c1af8463027e1c840288b1b046a4c7a072c0290fe227444c389cf178e27246418c3d16162c0458385231612431c6e68dad146a3a941c290fb10c100ee42680010b8e2ee41c3803b27960f843438d4f2662446c3268225260d00ee00090f106ba171c5dc945703a601b44be911b07225b6a013c027007610741a886cf0e6a0cac25486950b461fc44e489cf138e2f1c5d3967d09f6039422d82f1144a029c500896b0472284a072c0010b8e037650a813681b700041158221241e20da064c00105ce0dbc2e394711d0231942ad864d12fa2e640f88d4f262638fc134403b8002009c2e38bb90076582c59b806d011d00ee3f889c9198e1a6c4e38ba701b6009c2e380c90076168c06e80e1803e133486f8af3272a0bc41e780a70dd63e2c72540dd8b8e08fc57a40db8002009c2e380c900762ee41c3835f01b62d4cb058b370aba199411587d1002e44d416c808a81b71fc44e48cc70d36034e00080d3099a28545b440d3800228545b840c980022c3c5858b090e6a1fc41738a151392320c06485990c32483c7378e1d07761d9c65c94648193000439a87f11392331c173836f0d9e10bc91f86f90ece084410a8ec304d2421411a94b5122e0f3201dc001004e171c31f859b0b3200ec06480d30fe2272466385c70c7e16642178ad7042237fc9b786f50a7d0326340838718c6061c30b8ad71aba1364215403b804e171c31f85990d022c3c4268d4f017a475468740278b4600ec013804789521074195835107ca116c27f87350d9e0bc41d587f11392271c4818ba718e220cc65a91851ea2029c7b6808310961bac72588db1166106c01e90c52421009e01d809d0192036c5a9960b004e2a640008735143e011c10940db81b62d648d88af281b71fc44e48cc70d3603562668b5b0cce4e42064c0010192034eb0580cf811e033632390e4819300041b7803b0fe227244e78bc700c32b5c663869b1bfe01842f240bba29a337a057c1931dcd02a600080ed256e192c32383dc813b2c2c5018ae7160e2c2436787350fe227244e78cb7198e320c5e381a909f63d4c46e86351c3a06bc56b403b807610741a883e50d9e1cd43f889cf178e32f404e40a5879a20cc11a83c91ad5027619587f11ea2273c5e389c9110a0ca4006800101372b5c2b28c70810300a45ac80638c3e39a2023c4cd0083011c5ad403b800200ecb0587f11392331c34d89cf178e320c1af832900960194020839b0642035c03182111bfe018405b40638002023c22784e527965b4a025c04b009b0004663869b19060d7c04784ef15ae08446ff806110362d945b383a5074613ec02640618002320c663922316de2d740d48038809700041af8b092446051a020c7f1146a27244e7861f0c562f1c5ad8a1709962d6201dc0010b92023c09f801108a62fec2de81210d1e14cc25d402985f60002002c6410f0a1152000c0050bce001409b804b0001007e1e9918680132d14563818d15f100060028ae1001200043858005144e2d143f98a671392271c5878c83174e108c57c801f00c2095200fc00501350066a2283f0801300241a6801f000200a42f88019058228ea004c09d000a00a45708a2715f20ba40528041158e002459a85c701022c3c3f989c9138e320c5d38063007632ca020c09d0052174c094800515f20294570800100820de462d80a9094a2cd2054c5d303ee090404088e705ae2c3a052c00515c2168c014869502fe4c4204ec0010be20102014c005005204da04ccef310321894596404f9922282a025c01f25320002014c00103fe0014570804f000a0004014804b16be1c2c00287f313a232fc99c89c7183e2e9c57c8ac725e22d14174914d2b1e04ec52c89bf1061012e000804f0fe627243f68098807f2bb428e8aea805300145af804f000a1fcc09489c9199e000402087ed013200a465b8af900962c3c9788b451dbe04ec088803f16ee18640c1911081330ca42118ceb04f637bc583404f800a0004027834d003e108c8208b8b13aa3edc65087ef10762722027c00515c2013c3f9408185d21fb481d404f800201042f889c9199e00a43f6800516be2be40408b0e8003001400081368057173c09f8c62805300a40158ca8801315ac0664001800a2b845b880090002007c1aa8ac7009e21dcb018b230fde27244e387ed183e2c3c8af91031689013e0028ae1144e002434a801916a61fbc5b4857d050e2722000c005144e2b843f989c90fda2c3c04c8005009e2b1c3f989c7183e273c5e38ae113921fb40008b71013a2d147f980a5031a11043d98eb4814b00145878b71001218fc81196031ede30dc659409d800a013c5638ae10fe627243f68b0f13a232fc4e38ba7139e2f1c4aa8ccf190600045138b7100121a540dc85c715f2480417483ab2b1e580c5918f4f00c627a486f8f8b109621ec43e88b311721fec0dd862914fe39bc0e2817109ee183a027c00515c21fcc4e487ed161e289c0278099825a07bc4f4404f8252001457087f313921fb458789c7174e273c5e38d37199e00045b880090d2a177c90096031646013c57c8f4b0756563c04c8b451fe63dbc3e64099800a2b8457c958f0756177c2be837903ee04a44f490df0482184c041884b2996232c44c83c90149013e587832922be2f2c5a2867b006632ca007c67d1f29) (q (ReplayFast.packedGroup 6 0x2b0c070c7f317524f5a05dc05b0c7e1a5402086cf0e6a1fc44e489cf138e2744663895b178e32fc34d84fb022a02ea069c0d515d902ee00093d5004e2c3c5818ae7156a4d4c05d85db1192166c0f080c7233502ee5818c1f174e2bfcaf5947908da1194417833517f1027600085db0869016e0208027013a016c043d2f32721016e01387f3013e27246419087139e2f1c39a89d70f522b5c01c8b5c8083009c0208b6516122cfc50d805b165e1fcc03c85691392320c847967d07e2178456b8b6680b7009c0208b0900b62d9459f819d163a021c2ed8a1b01a5021e0148b3f0ce6286c5ac861f0fe632dc451405b8002009c0208b3f16122d9402d87f31392320cb3e8ff3001e215c4bc80bb16d2021cb0585db142902ee1e48142810f000434a857d06ba0abc0e98e6f103613bc1d2863a80b7009c59f8b591bda2b5c97e404180020d74013805b010e287c5a0804116621fcc657851d0ad227244e38b5b19063294843908f12ee0fc4514883510661ebc5b8866316de2134878817d0d9253040f89132808300041ae8a5d01760384b05808f00da2cdc02087f281c300045a0835d0fe227244e3922304a902ee000835d14ba2d0405d8b532c160b9c047855900da13bc59b87f316b64bcc4e48cb71bda3a4464187a7210e003c4e287dd19be1dfc7b840bb80020d743f889c924462b5c5b740878e6a1fc44e48cc70d36016c39a87f11392320c66386cf0352273c5e3803912b604d200ccb3d165a4be400c405b80020d741948027161e2c2c5018b030d9e1cd43f889c9139e271c4e88cb7198e30f4641895b24462f1c60f898703522c34863945900b6021c98180191601021e000832914fa2ad42208ad680b72c0c5018b07277232b474881971225011e000836f0d0250e476190551785009e043805b004e168c20e832b06a2011c20f845b0d9e1cd434a82f10fe227244e3896b0ad60352043c05b0b46021c34a80bb16ca2c2450d8af30fe627244e38ba701c203561e782f1174e058a05dc0870d2a016c01385a30176287c5858b310fe627244e38c3d1906035484380cb1a7503565858af5079e0bc45d39391229a32d407e40bb810e1a5402d80270b461b3c39a87f11392273c4e38cc712b62f1c5d3869b218e13ec0a484cd02aa02ec9ef80f281771a5439a87f11392331c34d895b099a0444108868101760354028815d80022134108836f05ce19740be928f02750556575937905e23c620a4c029198e1b3c39a8c8303521a6c61e808700b6009c5878b0115ce05440a48e6f103618e45d5415180523e7c1878ebe8293000401482110ece1cd436780bb15fe256406a8ab500a2129c173865d06ea2bba06ac0010d0221340fb83710ba605f436340bb80021a04108884d0b9e157403483f70d9604ec201817c810f00a402d80270fe627244e389d1187a320c5d38987010e2d945ac8b0914362bcc9ca8b2f25c659f47a98dad05e2029c7b687a9103a0fec53a85d0810f1fcc4e88987138e2e9c4e48c8300b6009c06a8a1f16162d6c57a8b31010e421c31790911ea6081c7e882f1017503563f989c7174e273c5e389c91906331c02d80270b461b3c39a89d7218e06a427d80e501aa00e4578962505e203f6500867e814b00a41a8841d0d9e12a401583c70af60a7456b85270c3a489c23381fd178a44da02dc0fd004e107c0528137000210741a887350fe22724663805b0b9e01a49bd823680b710741a886cf0e6a1fc44e48cc7078e15ec6c782150ece00041ae841d05ce016c1348527293d03f60528027028e03f45848b2f16ca2da4000906b0fe227246418a1b06ba21341738173027a005c73791bf1036146c31b8b8502872b5c8c28b6681fb009c052814701fa050a0a3cb532c1641ac0348e828287050c59840cb8ad6189475f944901960dfa0a1c14316e20b9c09e414380521fc44e48c83198e39bc8df881b0c6e18e401596ad026104f600090f1109a0d740b9813b8ece08443dd87de81fb1cd43f889c912b6331c34d80a50d2a009c07e8135899a045615781118e6a1fc44e48cc70d9e320c0d489c71cde206c91f83a51c6610e4391890f20c103f600086cf139e2f1c39a84fb1392331c1ae8329161e2c04019884d21e20b9c586817308161eec9488afe814b009c07e841d06a20f9420f8a69014a2b5c293410780020d7420e83510e6a1b3c20f85a320d60b9c08381110ece1bdc91f8d8f042a1a647508268820f0d4420e86cf0652118c09f872122d20f1c0fe857a81fb000483580fd16a6582c173813f005e1fcc4e88cbf267227246418cb72c162d4c013808716b22cbc971808112e238743468767020e1712043c7f313a2261c4e48c83187a274c39a8b0b16b62cc484389710c5e42447a88fd1288e1fec39186ed0dde1b8c43e80870b0e20cc3f48a4705720af4441411180020b3c34685bd0b8a17e4083c1210f765ba207ec7f11392331c34d8c83004e039407e8b5f166a2dc44b890911ea236b4b3e887d020b046c5b440fd8002009c07287f11392331c34d8c83187a03f45b28b59165e4b8cb3e897121223d446d68a3510fa0e6c1d187fb0a0258c42c740fd804e03943f889c9198e1a6c64180fd16b62cc44b892330422196456b40fd80021fc44e48c83210e0b9c4e78bc720d6029426680390f4e1e6c167868d165a03f42de85c50bf2) (ReplayFast.packedGroup 6 0x271c5d38741000a1c2c0698b0e8263000456b81710ece1dfc78a925f02620004a51804082e3001403d814a806b2c5401a8b2882971edc173913d0a0a1f747b08faa8263001407fd1c30001002e312800a81c310fc09840d395f2027617882a680f7038403d876701fe02743f989c91906428440c409d800201ec046800480f703fc0b8809d0fe6272461e8c8300f62cd42b586251cc2387203dc001013a05c407281111b7203fc3f989c700f6052c34a80d280f70014130807a819f14a470e409d82e21a4c000800501fe05e406785350bb618fc5dc809d166e00041b78247043d033e067800082f300140bbc001282a023c26c84530a9a191c28c417181fe00143858741022203840b887f306c603fc0028481138e2e9c0028177161d05be65b816e82e3044400281710002176c1b7808f14ba1934229855718ea036c28c82470ec639aa0b8c00501fe1e9429a40e181ca001407f87f3138e04440bc869504c2034e0b880d3158e038457c4179800a03fc3f989c7174e2c3c29a848102ef38a457c417181fe2c3a0a5c7f313a232fc99c8b0f029605220b7c06316bd058604a80910bf503fe0008db90002001407f8111005e1fcc4e48c8302c208444c6839b02c5059642681f10d0a33420b1c00122a61d2ca3241618a8e213409187b715ae38d43b38f15103207d430c862519a254cc5804123800202347614111a5320012020c0410fe503fe00080050246105401787f3138e27445d38c1f197e4ce407f8111029236e40a5c7f302c2038401fc03f15e103fe0008123000a105401791451b7201ee3f989c7174e272464180051c3a084429193f31eda052c07f826c808700041ae82531f56354c03d847b0086404a0a5cabf1b9a2ae2091c001000a052c20a802f0b761fcc4e389d1174e307c65f9339022205240b080e1000200140a584150b7600bc3f989d1197e4ce44e38ba7183e04440a489871392320c2488af115e6048c843809f288e42444e28aad0f5a470c0e841618fe6271c5d389c919062cf459f8aed22e6421c7a8944721220f3c8a687fb1da5052655f8ab31a522aea088cab527722b9c58188311b8e29643d384631a3a16a2079c00106be0d0a077c7f1190a4c72072c02f000101e60de8ab880b336a400040419392320c04c401980522c240d48baa800b00140798136800b010402c80f3000a006457c83cf2d150066002814901e60164020801901ca1fcc4e48c3d02862dc45a2807916690396000835d14ba3a1403680e5166e21041cb40e588b21e140aa400581e601040028ad701c9001600080190222000400c804100b203cc0a48e85000a580c3f889cf178e2b5cb018aaa800b190407780050aae4da477787670a16322c00086170d8a030462c91ec81df000434a857d22161afc07788411d0a1fc42778459139227446418cbf267205543b3881910360e8c71941559ba200020a4c0f30fe6274465b8cbf02922d7c433900d00c5052602c80f315ae4fda0a1cc9d1415045657889ff00c503be000863f03ea0ef407781b50b3e37a463540fd90662e844bb85e115ed03ee000884d06ba01ac0fa864503a61d149e540bb8a32194c2cf40598082006402c80f302861fcc4e38af9174e2e84053871316e101662d180410fe227244e38ba70176045400f80f302924e4c33b8af905e20f3c5d0914d1eda03f498b8b3510f6016407d87410ad60cdc4d241498032050e9498000828300041ae8f7f2a5e31b208ac7f1139e2f1c0798115026b2b5c9e3411580022b5c98b83c9285e515a088c3bd2a0503f64e38ba713920f3c3758ba0817702ec00c80dd81ba1a4a031c02900c503ce013801881770064020802701760374072d3df262d03767bd8000817700041b7822f06464c1c7bd8647285216e2020c019161e009e54080008033009c00c841d06560d441da86cf0e6a0104057845a81732fdc9eb40af85e21fc44e489c70b4e25aa020c01906a2107439a86cf004e0ed419584a90082107c2fe87f51392273c4e38cc712d6307c02dd4490e6a1b3c5e3945905f24884915967d0baa303c1e14041800200641a8841d0e6a1b3c01387f11392273c4e38955178e13ec01c8041039e176c06e4041804e00641a8841d0e6a1fc44e389c912aa1b3c4e78bc709f600e409b863f083a1cd43f889cf178e213456b8527028205a201cc3b50656003c20e967d183e0d4439a86cf09520f9429580771d4e2b5c2b88f47273e512423780b880330004013804100322d945848b3f14362bcc0b78b6905ce21340708ac114fa00bca308b2f24be01e451286410ab6198c5ff40198082009c00c8ca70032016c02080270d9e1cd43f889c9139e331c61e8c83178e1a6c0d490c7099a00e200cc05b0082009c00c8b0b15ea2d045988b9305e20f3c3f99247138e1b4467c401980b6010401386cf0e6a1fc44e489cf138e331c61e8c8312062f1c34d81a9218e13ec00c86950072034c00788dd074a423c40e80af15d500e65818ae726062c045c98ed680331cd43f889cf178e431c4e48cc70d9e320c0d4869b187a009c07280390031016e020802700b6329c00080270082016c05d87350fe227244e38cc7183e1a6c2668b0f16062b9c53e86731c8e2ad205dc0290fe632dc456883f105e4e44b1289d70c3e228a02dc0010082009c02d863f27aa02ec5858af51682))))) (q (q (q (ReplayFast.packedGroup 6 0x2c01b8005069a02a410989c9139e2f1c01e960b00c100f62e4803c81031a2c71c404b95ae0272005c001006e0014540800b2c161fbc4e489cf196e331c6418bc70d36012c040802500c602e62658b5a815700042e6808f23e2144c959404b80022a0400280370016582c3f789cf178e2724641906b01aa0b9c1a6868d009601042fc85bd0b7e120c4f5811f068208841344041800241ac34680d50a36264408c82350b8a118c56b8dff013a2e8a005c00120d6035428d8a8105ce0ca41a6813f152202ac057800b008202e45ad8b2d16b2285c6f089c9138e30f46419087019502e605c8dff042238744ec891918e230fc333838b0062538205cc0b9019903560009561202503362a987b90fb902e600087671e2a3bcc1de89e3130e31c433383c90d4207843ea40b195862b045348ab8815f00042e4808f0ab2114c25d40ab80022a4409f8491150241ac1a680110d1a171409080170a36154c021821101561e9c29c80af13b2387440d861907365a4430b40af8b462fb40578b5b16b2279c8638b79106502be6ff809d13be3a6c027800117aa2fb42d18f5110660f241e889b913d6515c43d893f082608d449584730e4a2dbc5988db5071209e452588c28157000402182e70fba150425f850b09c60f74a49939a814f1fa417c82f729663c2c2c381390872252428f409d8422424470e881b0c5e4f4c31983a31ea2282c0b740438f720402020c02915862b0455f83571572378447b862f139e43ec5e390c710c100f600082e7011e03342ac897d0fba1e9c5d0862c806f000401480051616280c583803715ce2a041a9958116122ad457f81db0d9e37846d683ab1392274443388eb198e30f46418987015200647a98b010a4616c43a08861070900de0008a8106522c1c5858b090e6a37844e480b1198e320c56b8018800b010409b80d300820d4419580050e1600f420f8037078e1cec49d89c7174e010c2b5929908b60bc4498809c80870d4420f83c71276271c5d389c90e76180438580430d2a029c22d80d5013a1b4405740a78002213461e835d014e05f430c86410416163c92f8d9e80870d4420f83c71276271c1f28f5100fa010c136845a80fb0f941a884a9076a14ac0558cac8087042408c82aa806f010401e841f065600140218037253213fc2a3807c806f15ac1a883e50cce186c3f98037139231c43688955071625aa021c41f00862b5c130858d076a491c178814c8087107c1a883e50fe627244e389d1130e3d44021845b04da0c62021c3e506a212a419480430b1a2e2c1da852b0c0900f6000804106a20cac00280f7078e1cec3f889c9138e331c5d380b9022200f4093869514fa18fc56b842700a2126c51b842f0b3218c49eb825f08b5049e01483510e761fc465a88331392221466383e51ea22b5c24d858d179e28343d786f7087a10cc46288571286049c13a8279043504466388a2907ca0ed4318803b047e116a05cc3c91c2213fa01ec00100820d4407b83c70e761fc44e3832b000a00f434a8a7d084e4a6422d80b901a900f6020835101ee0f1c39d87f1138e2e9c4e489030656001438583e51ea2044422d84ff05e22e8404e8f6d196a45343a390a7007905be3918977148504265f1868d021103de0008005011a010419580051d860f9407b866702de289422d416f80861a4a07bc17708b628943318e9f0a5501c6a6e822f00e103be4e48c3d166a2ff40b740e782de219c50b40a7814e03da020c04101a70684000407b8c564b0a020c04101a6039c03d8ca10fe227240778cc7042230f4737819f01c300a4650821116d22cd4591947501c10426000835d068e31b42e283e31fb1039e084857d0082034c03d8ca101de1fc44e48cc7190600641d182111bc639bc07386951c6613bc0bac08f0001039e0738041000a2d145af866b195a517c9c940e78082034c108807b194239bc30c857d0fe227246638c830032378c077839b000a2ddc0ba80e716d105d6000929b282a4c148f6808f044216520b8cb090da216c207bc00106ba43c45ff86850d06172a053c0010d0221341ae90f10d9207c4a0180a7049e074c26c91c0814f4a2c1be40418002029c069821100f600141b782e701ee01040b8825f282a159c028417180022134002836f00f631640ba40f7800200141b780a701a6084403d81790fe626344e4839b19064a6470e81710c3205ec426878702ca3a0402880f682f30004173800506de029c069821100f6344c0b887f3131a27241cd8c831c3a05e40bdd2e30e76503a0b8c001000a0dbc05380d3042201ec38587f11392331c641801910360e6c1d283a302e205e642681758f0e5194740805103e203de9a280f682e300a410887f11392320c40d8cc71bc639bc2a485b525c6503c51b843d05fd0426069869281fb0004046836f0b9a1d740768f3702ea56dc34740a79b020004069821110360e6c97f80a681cf0e8c3f889c9198e067c368810b28963d440738723141a03f200cc2111bc6387440d819f161a2c24368944b0031029e000807b00a200141b782e704be31741388235042a1fcc4e489c7198e2e9c069807b021204c405384e082632bfc39d8b08821304240538af7241a2bca084cb0d241a2c2200acaff1602005458440d3826201ec0698ca1000a1fc44e38ad70e820cba069c0050262042403d8ca10fe2) (ReplayFast.packedGroup 6 0x1804367875b1af9011e00083290016107407283c70e7204a41f2852500fe273c4c8912d178e08d41e4886b18e203aa01bc3b50a5604ac656401f8d062f7a005c001006e002c0028a81003e011c02f8127267e1cd40508ec302021d9c02540a18e6a03c43f789c9139e331c6418bc70d360282080c2e7109a15748a985db05de0484a7b86ab0d8605843e3405f8002011c5408037001604a40178a7d2b0e582c1e4883500be19cc59440478002007c54082e700162134002834d0202042408f855d008e049c6f0933e824f2b0c1a98af48243000492f947128ca4d141698e2c823f00040058a8102020424002801f05ce00dc426834d2c1601443f7865d1392273c6638c83178e206c1cd94651d0207c49a283e914f60b4c1348257042a37fc086c6f72601042600082e7109a1d9c76180510cba0574342813a8203000401b800b000a0d340178a7d2b0e1e1c1e4925f0c82156c6338bfe803f00dc005810100022a04173813d21e22134002834d003e012cb058efb008e1e9c0848de11d6a2cfa084ceb51681007e0008a8105ce04f4878884d142a023c2ed84ef2c1603c43f789c9198e320c34d881b00f6007c1cd83a30e46519474083c9106628a43d38a0d04ae2d0a080c00b006e0004002834d15020b9c09e90f1109a0404086960b0fde27246418819103618641cd8bff02123a02086c84d22a63b0c3d3810d24320aa2086c00122a61e9c03c884d021a3a049e5868300c90436173804500f221341f688310cc6019413240479392320c40d839b008d042634193ca82030004002834d15020b9c09e86950afa032c047960b0fde13bc4e48cc719061a6c40c881b1c660e8c14d8b0b19ba2c2203cc00105ce07dc3c380450c82497a023c7e11d16102201bc001001600141a68a81006e011c06080c901ee15ac31281012c16005472f87ef005a27244e7807919062f1c1a9802515ea132c5794101909a454c76187a7106220cc33183c9055250e207bcaeb06a62ae2064c00105ce21342e38bb901b60324134934514f607c45e9808e818300042e981f72b0e1e1c06081dd07d2497c2ad9577219d011e00080371502002c002834d0d02030405e804700a20574000800b00a21974540960b05ce2134002834d0fde27246418819103618641cd86c91d0207c41e4934507d220cc53d82d304d2095c10a8dff29c24bf44ac94e2808f213402340bd8d0221342e3863f017a50e46a78d0f0b3103060008c090f0d02e6000906b01aa5b6c73b803b01f6019430c8641128e3f22032c00101f60b9c022806509b2185c0608eab016347b41f68c6c80cb529400040378002002c01d82e71502051c09e803700971fbc4e489cf198e320c5e3869b103246fc3158109160100de000803b1502051c173813d109a00ac3f789c9198e320c40d839b15ae3a046ff83c910664d5497e8d8f29c5002e000803700162a040258001005e582c3f789cf178e34dc094805d16b62d645789625167a2c6c7f48cbd1dbe14b4496404b800a012c55a835315cd01760008029010e36b44e889871392240c6418cc7000a04a4017960b0d360074848967d1ea2218445888f70ebe0d5c47e82f1079e411200ec00527722c0c00e8aff106a0cb47704037800200a40058329006e2a0403282e7000a0404333861f00ba02e458c88a3021a0fe405880f71d36326c4cc8f63002604cc09786a11d7e260c084cb2f09962cc2080cb5b16b22c1c50b8b3d0d9e378439a85710ce64e7c4e789c7106a3fcca2482f9178e0f4c1e88158817300040478005069a2974005803715020b9c333861f00ba1fbc086960b0ae2156405c8dff0422387475c8c3f13b250ac48c838b107d02e61738f150fba1e9c4564065800200a40028129005e0d5cb0588f90fde27244e789c700ca331c6418bc7183e1a6c012886f0172046c779409da10e288201bc001001600141a68a81013a2d6c5ac8b07142e2cf46f087351392273c6418bc7210e003c510908f165a00dc06b409d80022a040058005069a00f406b80f70202582c04e87ee820300040058a81007a00141a680d70be604040868ad70cd604244ef89e31d36326c4c38ded29c218bc5c34111954e09a2086cb411bc22cfa084c2111c3a373479492e2820300040058a81007a00141a680d701ee027656b89c91906084404e8dcd1b5a2cc207bcb0b021a378458440d78002023c323865701970004047864705ce114c2cf859901960c7418d8269096e091404580cd89ba10b2065c001011e191c229859f01ae1374835842d08ee404c9e58f43002d00f6000802906520014094802f06ae582c47b88f911fe1fbc45d89c913a2331c64189870d3600dc0868f512122079c66a875f10c21fecb3e908716c900de00082c307360abc40d400b8002002c01b80051502012c094802f007a582c3f789c9198e1a6c0de80ab1411012e00082131392273c5e3804b00c32bc41a98abe8097320c8488f5100c20d4c57a89ff00962bca030cf511906424456189f71582012e6d68e98807b0004014803d1502002c01b85a3025200bcb0587ef1392273c4e38cc719062f1c5d3869b00962d6c5968b59173a2c6c57896250d9e13ec4ad908f0f7e08046be83cf038e08e419f404b80022a04005802f2c161fbc4e48c83025200f401b80610cde012a030d1dd144a16d201ec0011502)) (q (ReplayFast.packedGroup 6 0x1bc173800b0fba1434287805b0142562c002834d008a009401a801b0bde0294036828f00d6034c04a80a383da028c039c001014e0844002834d085a118c2c080731c3a05eca2092e280e7277c4c78c9b196e05c4aca80730fde289439d94848147000406f90d502bd025600b824b22ae0b6c1e4926b01463d0441a406f8002002c0698025006a02840538005069a006c2f780a50422011492f806f097e0d841ee83ad045657840638b4d029e092c3ea83e91ce60f240ee81d50c2e0b744d5406f8002497c17387dd0abe02549a2829119ce07cca2e806e814b0004173814b1e2a03a40f98bdb02be1f0cb31401b8002009401a800b014200141a6804505ce023405287dd0f4e006ca0140a789fe14ac41a401b814e000400d844f183202cc323401b800203b486a80c50166006a053c00124be486441440a5800203b405283dd0abe07cc9a28bda814b0004287850d18310286000800b01a600d40128005069a12440178061007217cc05287b701410296002802500c2017c07b862f267e084470e89df13b2278c74d8c9b130e050c1a5810f02921b441a980a71e062bb2050c0a1014a11ec7d540a580020b9c282925f008a1ca486d84b504ba1f7419380e31e29028600082e70a0a497c0698c5d040a578423f8aa7002e01bc0f5897b014211ecb3b845f0fa61312050c4c109861f4c783403980020114173808d011e00042ac84530fba1e9c61f8647017500d6000800b000a0d3406982e7006a00e4426854700a2197410282710fc21f8cb6d87b7280612fc7f2928e80730014012803500be002c069834d008a0b9c01c805102b63174102809b0bf203dc6988017191e17e46c485c10d1a121c94082dd03ae4e2204dc09b000203fc04682e701a6023c02d807d002e1c9c08e844f0d26033204dc00101fe023417380d3011e01f439385c50d261a3203ec00100b657143ee808b13ba143c25c859e80b71ef42a787dc807300d400585bb00020014240834d008a0b9c02d8d530072076408e81cd17b6300406191e9258e0974658405b80b6362202fc45b06a6109a02dc66310621e9c6724039a806473a01ac00b004a00141a680c1006a00e4023c117022616da01cc001005e04a4002834d008a034c01c832b07ca116c27f8351083e0f1c300873b1d1e31c441a89cf15ae198c3388d37093617145d08a0d08c621c450e40458002091cb5f40398002034c173802f02b634c4002834d0072500c00b95c51d661f0c12580df1d3a0c8411583ef051e455a01cc039090e57147da85c48073000401780df018a059c0ea801b105202641cd89df13b23a6c65b8901095e3b9c2f1403581fa02a2012c00b000a0d34b2e401580161c2c00a87ef1392271c61e8c830286009469d8b29162a2cbc01a81a3210e02b2009cd3b00c62cb2006c05b273d002e0008029000a0d3400584a9083a0cac023842706a6116c54083510e6a1b3c00983c7001a00e420f8601008a0ed42fe862100be462433989651bfa456c3ad8cc70c460bdc6be405f800217f41da841f05ce21340b990f1084e0f1c20e8a8106a21b3c39a84a901f6012c24d852702d2017c6d994f1132e1db433182f905ee30f45ff861906fd012e3dd8f150fbd01160008a81083a0f1c01c841f0c020b9c426817321e21a541a886cf084e0cac254906b2db6035428d80450ad6012c24d852706d21db43b5807d19e621ac233823504d208542bd8ead1316189c726407d8ad61b3c4cb899d187a25ac49c860705f20bdc0688510809721343dd87df0ece3c547758d7e808b000420e8039083e2a041a8832b01722b5c4ab895d09362fb45de80a5146d00e600082e7109a05cc878803b011e0ed401b8e8909361eec3bf87de806f0004047864d142a00ec173884d02e60114359803717c6005c26c8617030e02c201bc125150647d49cd85070c2d0036000800b00260f1c20e8005008e109c54083510d9e1cd41a9845b06560f9471d8dad1392273c4e38cc7187a22145e38cbd1ea2215c006892f006e107c32d810700f900de000800b00260f1c0028047084e0d4c22d841d07ca38ec4e78bc7139222144e38a8106a21b3c39a8cbd06563d4400689551b5a026c01c40138002002c20e8005008e109c54083510d9e1cd41a9845b05ce0cac254834d006e21340b98ec322a61d9c3d387bb093609fc20f804b076a17f402f8673015e25944cb80a1002502be442906480bf1b3c057867b0cfa017c4cb8cf3244e08d413482151fba2fa417c82f713162f543d5405f998e2efc02f40af8d9e39e4238846f00be25944cb85af0143489c776883880bf331c442896b0dea1d4c17c82f70385012e8358e82806f0004005841d000a011c2138a8106a21b3c39a835308b60cac25483e50fde27244e789c713a2331c4428bc7130e32f46d68f5110ae0034497804b083e29a4083803680970004005841d07ca0014023842706a6116c54083510e6a1fbc4e38dad1392255401c813f015d011e000800b06561074002834d01ca0f1c023845b09fe2a041a8804b14fa03042fe866880971ce409484a907ca38ec6d68c711392271c41a8ba70a5619ac33880a90f7e107a023c00100161074002834d065603941e38739008e29f473b8079083e0ed42fe8621231219cc4b28969198e30f469b8bc72146508c0008029078e10742548a8106a2) (ReplayFast.packedGroup 6 0x1c6a48800080df3064000406ba8ca0002030d3e10001017692f800080b33b34000404f87720002026ca5d000101266198000808f339c000404192f6000201fc02906b500f6014821a806b0c84000402f875e0002012c3bb000100761b7800080330d7c000401586e20002008d2e30e6a13aa001c001000a0ebc9ac8011000604da009cc3d19060542008c0010052000c0178ca1000a4f8409683812b7a27246638c83001e084470e931d1bc618e431b8bab05363f32001c001000a4f841b883af005e1e1c0018351078e3a3c4e48c3d0021000e0008005075e0dc49f0802f025a000c007821101120b72007c80f0009000e0008005075e0b9c244802f02524f841b88787001e582ca018423008a26540bd812d055e20644ef89d913c63a6c64d8987009e004c00192e5163a3954aca40038e762ba4a428003162d004e00095c5008e037c07a400f8fde272465b800e8023196c006400f987a00346a38012801b27a4002400b96621cd45974005801600140079427000200540088695001604a401780d3001a006409b400d8016003409b401980162c3cade89c9187a050c4e78d371906331c6508b2316d22cd421f9475210e423c373400d800200bc00a800d0022174c0388001002a00bc0058ca10fde27246638c83161e30f40948a27166a34ec8478ad701c24c7200ac015001f4a64006c0d30002007400680110d2a002c0028b0f15f2509c59a802f164604dc0078b53243a2724663869b16e200a490e8019138e28941e789c91906423c5d38cc72cfa2da450886cf12b6071c82d8d7c803b003400ac0110016001402c9426801b0004949801100162c3c5a98015166a1fbc4e489cf138e331c60f869b003a2d142b4800f083a0d44367800c801f2d4c3f789cf178e27246418c3d288a2d4c663869b1906003c5b8809d16d1007683580d501263a0c09b8b350a362d4c3f789c9198e1a6c6418b2300322b5c5ca9317263a18dc5c240198c4a15ac1714015801604dc000800b16a6023c008864d000a0d3452e806d166e2c3c00a80511a7e31d43f789c9198e1a6c4e78bc71906171c5a2857d0d2a2c8c00c93691bfe140c9808b95263a3ad40854019938e307c3a08ad72312095200ac00100520ca4094802f1cee36a41ab8b45166a56f447f89c71a96003c041967d16e1004606980150016001400880251942029c3f789c9198e320c00c803500c2007456b4035802a004401280a7001632843f789c9198e320c00c812901ce2b5a00cc00b16be00645b44025800a005400591128023005400580050022509a00eccb710ce0d4c08a40198016511c650850300324e4c6f19091210e3d44337816f16ed0046005813700160044055801d2b79004600080150022002c002802f00be1e94ab7801d81de272456b8c83019d0056000801100164a0c94d83c9106a20cc3d392f125164aba008c00b000a0054a138001002a002c0089603003a540c92f80250bee00d43f78049026e4da40778ad6806b11644be8154804b000400e950324be53641178015002200141a6906b01aa024c0c380250bf2050476683c918d1009606a80dd0c8e13643468616803b00a400080150022002cb018051161e2d7c3f78d3f139232dc663869b003a2d142fb866b026e228c28e8619166a31d4047401d8002014469f8b5f2c061fbc65b89c9198e1a6c00e89cf178e41ac06a868d004a17e40409462804b013409b401180024a4c0058b5316be1fbc4e48cb7198e1a6c00e8011168a19ac56b92ec8023002c5af8b530fde32dc4e48cc70d3600745878f51190641ac06a851b00222cd45b8967d10fa04dc84881051b9900760318136802b00040058129005e580c00a8025006a36743f78137007e4c5404383cf003900d6005960316be029c02e87ee804b0004005802f2c0600540128d9d0fde04dc0778134804b00042d18015001600bcb018129161e2d7c57c83cf0fde20d463889c9138e19bc33880a9198e2e9c59a869b16e21efc5b440158002002c017960302520ca400a80252a0636741cd87ef00fe2724641907316bd009600080150652002c017960302522d7c3f7807f10ce00f200ac001001600bcb018005069a4a347be8119152a0f2405587ef106a27244e7866319062f1c2e28483026e037c07794d900822c3a005c001006a00940058005069a0b9c00a884d004201ac028865d0fc21f8ca018121011a145c0f885f5219d01ae00081631d86454c091925f0a2e1e9ca0180b302c90086000884d05ce00bc53e95870f0e497c2ad8f3d29ee500c0ee8bfe802b002c0698005069a011401a80250142029c00a933f00c217dc00d80f70c5e008470e88190ece052a010c00513be326c65b834b1d1e05241a98ae88037000406989dd00361e9c61f81750c8e31d200dc001011a00840474015804a00d400580d30142029c1738005069a006c2f780a5002a1e9ca018833079220a41cd908913be32dc3f7809f0261005600580d30142006c002834d004a00d42f780a5008a01bc03584610a16028c037800b01a6028400d8005069a009401a85ef014a01ac285846100e60004037800b01a6028400d8005069a009401a85ef014a029c108806b0a2e142c1738f3d0252011406f80ad01f24b647a08095013200544ef89950262326c8bc952a815b00040af840126490256348861680d7))) (q (q (ReplayFast.packedGroup 6 0x2164835877512820354b3c851b09a500460008003000a2d547ce8e9b00c5002e000800916c2199c0078b571aea00043e0800b0019003e00090e8801b0004001800516c2199c30f8b550d9e2d1c2b880631fe6326c48d8f45016a0bdc2378855137232b2005c1750efe01b400e82e720d603543dc84db0eca2a6c088400993d200043e0800d15f60f3c104800b13522d5c5aa86cf15ae2dcc7a4805700122d1c6168569134e36947b288390ea6262c13a827904ee19ec67688c7127e00f48b786fa80130004001800515ae015c7a48b73003a00341048afb001626a40048b5716aa1b3c0608681001e2c9462b80510e6e3cb40548799147211ac233856f13162fb45ea886b1e4a1d4c11a885900e225045e184d12982505a007c681109a454ca1c864102410036000800b00122d5c56b8f4900ae00044d48b55001a2d1c7988b25001e41ac426801905ce05cc03c801f00ca005a007cec3003202045e1400d800200644d48b550d9e00ac5928c570e6e38bc05c400b93d2000400480bd013a18fc4268b570f82002c57d820915ae2dcc9998001000a2dcc5648b4702062d545ab86630cf619f48ea8b2509f21b044cf85730aea23d42ec90d68017027400c8036801327a400480010f822bec1e78b5715ae46145b94009800600045b0800913521f045aa8b5700162c946eb8ad70ac1002e000800500062d844d4862f16ae2d5436780e51592002c5a38daf0ad200a448d883521160e0c710400b8002000c248801916c22d5c5aa86cf0b4604fc835868d01aa146c2a9804300ae3874418883313be19c41e483d1133227ac6b58857082608d44978156801300045ab8001003205d432380090016035c56b8b732a9e0232005c00116aa2c9439b832916c21b3c09480ab01122df45a3806f042a11b42178fc7012d002600c80ca800b00045154003888600060058137000a0124006800b000a00040178003084e12a4004838106a2193c21180110e760d4c20f83c702c60f9433080751d29002e0098033006a2cd40018001001e0014211956f1392320c0054035806600246508001000a00bc0418093003a023c0ba804d014e2cdc045849708f60fcc96384d704c638c2019c0050092001400e8011025a00bc006800f0422366406380348023016c000c0130001002e10891bf13d100060048b53000a00bc007800b1b8a0044000884d015a0f240028a2913d10046002802f0006013c1ed80ad008e21340fc81cd1981002e0078009003a0014017960b16a6000c0338001109a01a40568823017e489401a40018012017c019800b0006004470e8c850001019e004801d000a00bc5a98003009e0f6c033814703f2011a02fc00906a21cd420e40338012582c5a980050106024c00e8175001e029c026855901162cdc3e88077000a00245a9960b003a01340418093166e000c0ba8559014e022c3e8800f006600044e38c1f1392320c10889e91de601ca019c0050126020c017800307b6011c8358d77051a0e62004c009002701240024009801204dc007803300be0024009841f001a15ac426858d000a00bc1a8801d02c6029401a83c70ece201202fc009001e126c00184270026107c254800507020f9429289d1130e0034170866700ea186c8fd4033800a00bc004841d0122003c24d85270066213402f83db0159017e004841d0122003c24d85270066004c1a8800300be547c4e489cf198e2f1c9138235003a0b9c134821509563e645f4403380120d443678013083e12a4002838107ca14944e489cf178e13ec9138db1230a00cc33883308123002409b40138012004c09b402d812605d432680ae8027016c0068009083a003c2938013109a1a54002802f00060074041808f015a013459b83db01b60f1c02f819d0c61004e0048c3f07c9002600980090fde2724641800f1c3a42840064009805a003c108809101460034009800300121fba051c003000a006494d8e1101e60f9c8fa808b1a5600d2048c00f002600b4002802f003a024c0ba808f006a022c2278487085a59d439484d70a12208c3e280af080e02442e380b08013271c60f80088027028c002812d002627a2051c02d00b7003c002802f0006024c0ba808305ce021c02d80a51046213405d852e80e7000c6b18814805b028c002812d001e37fc108800507021fbc29089c9198e320c442869b1c3a18e431b802c80271fbc4e48c830c4a004c40c402d80e606a414b8b6516ce4bf4ac440138ad6189400283810fde321c72f89c9053e00b428080128147003c6ff8005003a023c10a804d0106028c059800d016e2cdc3f789c9139e331c5e3810c816f1fbc4e48cc719063bcc05b8be916b5028e0078dff018a02cc0018005012605d404782150146509c06189e88147023c1ed80a304b235aa062c0b300060014173809302ea023c10a800f1bfe028c00680c31bea4cfa061ce6f0fe218644e480af198e320c2e386f7016d028e01783db0372028a05dcd77008d02ce00782108003084c00040b182a60002057cc75000102b674080008153197400040a78bda0002052ca33000100a601488a28147365400040a1a1e2000204fca150001027653e8000812b00a463940939c7a0002047cb9b00010236b6980008117022c00040899cfa0002043c08d0001020e1db800081034154000407fabc20002039c0291755) (ReplayFast.packedGroup 5 0x5e000800923221582005c00b002e006400d8051109a0034004801d05ce02a403f87e117860594a01401b8016002456b8019002e00340b191531d860094a018d6702c9006600b800b001200540104017801600242a3801700a21a04426801d05ce02a403f87e30fc22f0ca0181f12325005e340884d002a07dc2e994070d8e156c5e1805d05ca5a92005c0030002005c0058051001a315c5b08b551352002400e82e704522b5c1388dcd1aaa0854aac400b8002000c5b0800d1352005c62b862f00162bec094801904662d1a00cc129000600042d18b61001a26a400b862f00162bec004822915ae37345b98d5513d2277c4f187c1041223bc4c383cf17423ae47a98fd1141a15bc47b803f1111005e0008003000a00344d48b610c5e002c57d80e51592005c5a38daf21c2326c01440178002002c0048afb090227a43e08bb11741004e0008afb1a521f02006c0d30019003e20a8008801b0034009884d005e002404380a4801b0004001800500162bec5b0800f1592005c5a3800d13d2004a00bc003000200140048013001627a44078b731e922bec5b08c3f0f5a1ebc3338f5310f6355477989df106a276448c8c991236072c0fd87a702ea0b9c04387a500f9004e009800905ce4a64043884d227a1f8c2ad81208027003c000800916c20074022803900a2081462e809b0bee006a007c00100162bec03087c1079e02740558f6a80174a64004c02700022d54004800b001e000c000802f109a2d5c407806b216202b45b98f4900ae07d41e48823002626a4312856b0032005c87e401980020ffa00bc687003a213476180bf28723f9402c40138002020c0168b370b8e2c945a387371d11003e00080050006002400789a90ad618943e0800b109a2d5c5aa86cf003a0b9c0098b470ce637f400b8b25027a05cc8a987a70f7602145b9802314c20be417b895713b2216402a881f00f60e8c3fe4013800600044d4856b0c4a21345aa80130412005c331801922a63b0ca1c85170241006600089a929f22c9200bc001000600142b58b550d9e082448d89730c4a1f0422590cd0f4e1ec43d9816b02da454c43e8b2502361cdc5f2401380060004173801d135221345aa813d02e641ac74183fc801f0004004800f168e19cc2b8800b013a2d5c5aa86cf0ec20004173801d109a028404f817304fe0134592804b0e6e300c5b9400f801600ec00e80c8801700040048b610cce003c407800a801b394c64d8062801700040048b610cce003c3a08b570f82002c6ba8001000a000c5b089a900222c942b586670c3e2d5436780e500c613c45648e9b123600347b18ebf20fe0be417b84390f22)) (q (ReplayFast.packedGroup 3 0x15ac5aa8a29002227e493780d907aa43844c181a4802700040018005001a26a400586250012004c2a3801798ae41fc74d89df103e0e6c4268009003a0b9c3c3804100a207c405494030fc1004e0018001000a002c5aa800d13522d840098b251f3a3a6c4ef80988027000c0008b61000a003c57d800d1352002c312856b001245145b98d550062199c61f82f505e642dc3d787ad099e3d4c0294005800600240ca800100060014007856116aa1dcc3ba876915f600344d4800b0c4a15ac004870b16c2199c0088095164a3a6c8a28b47002609541c089d902a1003e0018001001a26a40058625002e003c62b8a9f20fd) (q (ReplayFast.packedGroup 2 0x189400b80010016004c5a386730022003c00689a90ad6002400c8d55000e1d840178162800f000c00080191aaa00442ae80090016004c5a38673109a003c00689a90c4a005400385e90d3e55dc1ec8d670412062401781448033002420280118002000c009800d1b5e2d840078b47000a2bec4d4800b0c4a) (ReplayFast.packedGroup 0 0xc00085e68007034c00180010022001400689a90016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  intro h44 h56 h58 h59 h63 h64 h84 h96 h116 h122 h125 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z800 1),Z3910,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1629 96),Z2281⟩,⟨⟨(R u7 Z297 7),Z3378,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z3987,Z1032,Z1032⟩,Z1780,Z2409⟩,⟨⟨Z481,Z3589,Z481,Z481⟩,⟨Z1272,Z4079,Z1272,Z1272⟩,(R u6 Z1924 6),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z619,Z3758,Z619,Z619⟩,⟨Z1428,Z4165,Z1428,Z1428⟩,Z2124,Z2783⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3184 u58 58) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z873 84),Z3928,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u1 Z1656 1),Z2333⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3428,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z4005,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1815,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z519,Z3635,Z519,Z519⟩,⟨(R (R Z1318 u89 89) u122 122),Z4108,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1968 7),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3793,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1488,(R Z2169 u122 122),Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3304,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z923 u20 20),Z3948,(R Z923 u20 20),(R Z923 u20 20)⟩,Z1710,Z2357⟩,⟨⟨(R u65 Z399 65),Z3485,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),Z4025,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1849 u116 116),Z2479⟩,⟨⟨(R Z552 u44 44),Z3665,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1365,Z4126,Z1365,Z1365⟩,Z2005,Z2700⟩,⟨⟨(R u7 Z700 7),Z3840,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1522 96),(R (R Z2220 u105 105) u123 123),Z2844⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3327,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z988 84),Z3967,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1745,Z2381⟩,⟨⟨Z451,Z3564,Z451,Z451⟩,⟨(R u96 (R u84 Z1200 84) 96),(R Z4059 u56 56),(R u96 (R u84 Z1200 84) 96),(R u96 (R u84 Z1200 84) 96)⟩,Z1886,Z2541⟩,⟨⟨Z577,Z3715,Z577,Z577⟩,⟨Z1404,Z4144,Z1404,Z1404⟩,Z2060,(R u125 Z2735 125)⟩,⟨⟨Z739,Z3877,Z739,Z739⟩,(R u96 Z1565 96),Z2263,(R Z2910 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3916,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1635 96),Z2294⟩,⟨⟨(R u71 Z303 71),Z3385,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z3993,Z1048,Z1048⟩,Z1789,Z2415⟩,⟨⟨Z495,Z3596,Z495,Z495⟩,⟨Z1280,Z4083,Z1280,Z1280⟩,(R u70 Z1940 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3763,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1439,(R (R Z2140 u44 44) u58 58),Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3198,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,(R Z3932 u56 56),Z880,Z880⟩,(R u65 Z1673 65),Z2337⟩,⟨⟨Z368,Z3437,Z368,Z368⟩,⟨(R u70 Z1099 70),Z4009,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1823 u44 44),Z2463⟩,⟨⟨Z527,Z3644,Z527,Z527⟩,⟨Z1322,Z4113,Z1322,Z1322⟩,(R u7 Z1976 7),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3806,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1500,Z2185,(R u63 Z2817 63)⟩⟩,⟨⟨⟨Z141,(R u96 Z3308 96),Z141,Z141⟩,⟨(R u84 Z929 84),Z3952,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1720,Z2361⟩,⟨⟨Z424,Z3491,Z424,Z424⟩,⟨(R u71 Z1148 71),Z4029,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1855,Z2485⟩,⟨⟨Z556,Z3691,Z556,Z556⟩,⟨(R Z1373 u123 123),Z4130,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z2034 u56 56),Z2706⟩,⟨⟨(R u7 Z706 7),Z3859,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1534,Z2251,Z2887⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3335,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R u84 Z999 84) u116 116),(R Z3971 u56 56),(R (R u84 Z999 84) u116 116),(R (R u84 Z999 84) u116 116)⟩,Z1751,Z2387⟩,⟨⟨Z459,Z3570,Z459,Z459⟩,⟨(R u57 Z1220 57),Z4065,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1900 u69 69),Z2548⟩,⟨⟨Z583,Z3721,Z583,Z583⟩,⟨(R u96 Z1408 96),(R Z4149 u56 56),(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u57 Z2067 57),Z2758⟩,⟨⟨(R Z763 u32 32),Z3895,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1586 u127 127),Z2267,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3920,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1639 96),(R Z2301 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3401,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1056 u69 69),Z3997,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1799,(R Z2433 u127 127)⟩,⟨⟨Z503,Z3606,Z503,Z503⟩,⟨(R Z1291 u58 58),Z4087,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1947 70),Z2600⟩,⟨⟨(R u6 Z641 6),Z3780,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1451 u61 61),Z2154,Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3936,Z889,Z889⟩,Z1695,Z2342⟩,⟨⟨(R u1 Z377 1),Z3445,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1105,Z4016,Z1105,Z1105⟩,Z1827,Z2467⟩,⟨⟨Z532,Z3652,Z532,Z532⟩,⟨Z1333,Z4117,Z1333,Z1333⟩,(R u71 Z1991 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3820,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1509 96),(R (R Z2194 u44 44) u59 59),(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z189,Z3317,Z189,Z189⟩,⟨Z937,Z3958,Z937,Z937⟩,Z1727,Z2368⟩,⟨⟨Z434,Z3501,Z434,Z434⟩,⟨(R u71 Z1155 71),Z4051,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1874 u5 5),(R u57 Z2493 57)⟩,⟨⟨Z565,Z3701,Z565,Z565⟩,⟨Z1379,Z4135,Z1379,Z1379⟩,Z2042,Z2713⟩,⟨⟨(R u71 Z721 71),Z3863,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u63 Z1549 63),Z2255,Z2895⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3351,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R u84 Z1003 84) u116 116),Z3975,(R (R u84 Z1003 84) u116 116),(R (R u84 Z1003 84) u116 116)⟩,Z1763,(R u63 Z2392 63)⟩,⟨⟨Z468,Z3577,Z468,Z468⟩,⟨(R u57 Z1229 57),Z4069,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1909 6),Z2557⟩,⟨⟨(R Z601 u5 5),Z3735,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u96 Z1413 96),(R Z4154 u56 56),(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u57 Z2076 57),Z2762⟩,⟨⟨(R u96 Z775 96),Z3900,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1619 96),Z2271,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3924,Z863,Z863⟩,(R u1 Z1649 1),Z2329⟩,⟨⟨Z315,Z3417,Z315,Z315⟩,⟨(R u6 Z1067 6),Z4001,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1805,Z2439⟩,⟨⟨Z510,Z3620,Z510,Z510⟩,⟨(R Z1295 u58 58),Z4104,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1952,Z2613⟩,⟨⟨(R u6 Z648 6),Z3787,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1475 u89 89),(R (R Z2164 u105 105) u122 122),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z3942,Z913,Z913⟩,Z1701,Z2348⟩,⟨⟨(R u1 Z385 1),Z3472,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1126 7),Z4021,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1836,Z2472⟩,⟨⟨Z539,Z3658,Z539,Z539⟩,⟨(R Z1344 u59 59),Z4121,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2000 71),Z2655⟩,⟨⟨(R u7 Z691 7),Z3833,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,Z2205,Z2835⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3321,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z978 84),Z3962,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1736,Z2374⟩,⟨⟨Z443,Z3521,Z443,Z443⟩,⟨Z1193,Z4055,Z1193,Z1193⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨Z571,Z3708,Z571,Z571⟩,⟨(R (R Z1400 u20 20) u32 32),Z4140,(R (R Z1400 u20 20) u32 32),(R (R Z1400 u20 20) u32 32)⟩,Z2049,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3873,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1555 u32 32),Z2259,(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3372,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1022,Z3983,Z1022,Z1022⟩,Z1774,(R u63 Z2398 63)⟩,⟨⟨Z474,Z3582,Z474,Z474⟩,⟨(R u57 Z1235 57),(R Z4073 u56 56),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1918 6),(R Z2565 u58 58)⟩,⟨⟨Z612,Z3749,Z612,Z612⟩,⟨(R u96 (R u84 Z1418 84) 96),Z4159,(R u96 (R u84 Z1418 84) 96),(R u96 (R u84 Z1418 84) 96)⟩,(R u57 Z2083 57),(R Z2777 u56 56)⟩,⟨⟨Z787,Z3904,Z787,Z787⟩,(R u96 Z1625 96),Z2275,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3103 u116 116) u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z3911,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1630 96),Z2283⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3380,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z3988,Z1041,Z1041⟩,Z1783,Z2410⟩,⟨⟨Z484,Z3591,Z484,Z484⟩,⟨Z1274,Z4080,Z1274,Z1274⟩,(R u6 Z1925 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z622,Z3759,Z622,Z622⟩,Z1429,Z2126,Z2784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 Z3186 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z875 84),Z3929,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u1 Z1659 1),Z2334⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3432,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),Z4006,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1820 u44 44),(R Z2459 u64 64)⟩,⟨⟨Z521,Z3637,Z521,Z521⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4109 u56 56),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1971 7),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3801,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1490,Z2170,Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z3305 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z925 84),Z3949,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1715,Z2358⟩,⟨⟨(R u65 Z405 65),Z3486,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z4026,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1850 u116 116),Z2482⟩,⟨⟨(R Z553 u44 44),Z3670,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4127,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2011,Z2701⟩,⟨⟨(R u7 Z701 7),Z3841,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1523 96),(R Z2221 u123 123),Z2845⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3328,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z989 84),Z3968,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1746,Z2382⟩,⟨⟨Z453,Z3566,Z453,Z453⟩,⟨(R u84 Z1202 84),Z4060,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1889,Z2542⟩,⟨⟨Z578,Z3716,Z578,Z578⟩,⟨Z1405,Z4145,Z1405,Z1405⟩,Z2061,Z2742⟩,⟨⟨Z746,Z3878,Z746,Z746⟩,(R u96 Z1566 96),Z2264,(R Z2911 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3917,Z814,Z814⟩,(R u96 Z1636 96),(R Z2297 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3386,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z3994,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1794,Z2419⟩,⟨⟨Z496,Z3598,Z496,Z496⟩,⟨Z1281,Z4084,Z1281,Z1281⟩,(R u70 Z1941 70),Z2594⟩,⟨⟨Z633,Z3775,Z633,Z633⟩,Z1440,(R (R Z2141 u44 44) u58 58),Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3204,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z882 84),Z3933,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u65 Z1679 65),Z2339⟩,⟨⟨(R u1 Z370 1),Z3439,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z4010,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1824 u44 44),Z2464⟩,⟨⟨Z528,Z3645,Z528,Z528⟩,⟨Z1327,Z4114,Z1327,Z1327⟩,(R u7 Z1977 7),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3810,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1502 u32 32),Z2188,Z2819⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u96 Z3309 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z931 84),Z3955,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1721,Z2362⟩,⟨⟨Z425,Z3495,Z425,Z425⟩,⟨(R u71 Z1150 71),Z4030,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1860,Z2486⟩,⟨⟨Z557,Z3694,Z557,Z557⟩,⟨(R (R Z1374 u89 89) u123 123),Z4132,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z2035 u56 56),Z2707⟩,⟨⟨(R u71 Z714 71),Z3860,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1545,Z2252,Z2888⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3337,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R u84 Z1000 84) u116 116),(R Z3972 u56 56),(R (R u84 Z1000 84) u116 116),(R (R u84 Z1000 84) u116 116)⟩,Z1752,(R u63 Z2388 63)⟩,⟨⟨Z460,Z3572,Z460,Z460⟩,⟨(R u57 Z1223 57),Z4066,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1901 u69 69),Z2551⟩,⟨⟨Z590,Z3722,Z590,Z590⟩,⟨(R u84 Z1409 84),Z4150,(R u84 Z1409 84),(R u84 Z1409 84)⟩,(R u57 Z2070 57),Z2759⟩,⟨⟨(R u96 Z768 96),Z3896,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1615 96),Z2268,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u125 Z3155 125) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3921,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1640,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3412,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z3998,Z1057,Z1057⟩,Z1800,(R Z2434 u127 127)⟩,⟨⟨Z504,Z3610,Z504,Z504⟩,⟨(R Z1292 u58 58),Z4088,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1949 70),Z2601⟩,⟨⟨(R u6 Z642 6),Z3782,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1453 u61 61),Z2156,Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3939,Z896,Z896⟩,Z1696,Z2343⟩,⟨⟨(R u1 Z379 1),Z3446,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z4017,Z1110,Z1110⟩,Z1830,Z2468⟩,⟨⟨Z533,Z3653,Z533,Z533⟩,⟨Z1334,Z4118,Z1334,Z1334⟩,(R u71 Z1993 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3823,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1510 96),(R (R Z2195 u44 44) u59 59),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3318,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z3959,Z939,Z939⟩,Z1730,Z2369⟩,⟨⟨Z437,Z3505,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4052,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1875 u5 5),(R u57 Z2496 57)⟩,⟨⟨Z566,Z3703,Z566,Z566⟩,⟨Z1385,(R Z4136 u56 56),Z1385,Z1385⟩,Z2043,(R Z2721 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3864,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u63 Z1550 63),Z2256,Z2899⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3352,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z3976,Z1004,Z1004⟩,Z1768,(R u63 Z2394 63)⟩,⟨⟨Z469,Z3578,Z469,Z469⟩,⟨(R u57 Z1231 57),Z4070,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1912 6),Z2560⟩,⟨⟨(R Z602 u5 5),Z3737,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u96 Z1414 96),Z4155,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u57 Z2078 57),Z2770⟩,⟨⟨(R u96 Z777 96),Z3901,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1621 96),Z2272,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z866 u20 20),Z3925,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u1 Z1650 1),Z2330⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3424,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4002,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1806,Z2444⟩,⟨⟨Z512,Z3627,Z512,Z512⟩,⟨Z1307,Z4105,Z1307,Z1307⟩,Z1958,(R Z2615 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3789,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,(R (R Z2166 u105 105) u122 122),Z2800⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3301,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z3943,Z916,Z916⟩,Z1704,Z2351⟩,⟨⟨(R u1 Z386 1),Z3473,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1127 7),Z4022,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1846 u116 116),Z2473⟩,⟨⟨(R Z549 u44 44),Z3660,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1345 u59 59),Z4123,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2002 71),Z2661⟩,⟨⟨(R u7 Z694 7),Z3835,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1518 96),Z2214,Z2836⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3323,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u84 Z979 84),Z3963,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1741,Z2377⟩,⟨⟨Z446,Z3524,Z446,Z446⟩,⟨(R u96 (R u84 Z1194 84) 96),Z4056,(R u96 (R u84 Z1194 84) 96),(R u96 (R u84 Z1194 84) 96)⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨Z574,Z3710,Z574,Z574⟩,⟨(R (R Z1401 u20 20) u32 32),Z4141,(R (R Z1401 u20 20) u32 32),(R (R Z1401 u20 20) u32 32)⟩,Z2051,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3874,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1561 96),Z2260,(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3373,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1025 u5 5),Z3984,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1775,(R u63 Z2399 63)⟩,⟨⟨Z477,Z3583,Z477,Z477⟩,⟨Z1269,Z4074,Z1269,Z1269⟩,(R u6 Z1920 6),(R Z2566 u58 58)⟩,⟨⟨Z613,Z3750,Z613,Z613⟩,⟨(R u96 (R u84 Z1419 84) 96),Z4160,(R u96 (R u84 Z1419 84) 96),(R u96 (R u84 Z1419 84) 96)⟩,Z2086,Z2780⟩,⟨⟨Z792,Z3907,Z792,Z792⟩,(R u96 Z1626 96),Z2276,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3104 u116 116) u122 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3912,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1633 96),Z2287⟩,⟨⟨(R u71 Z301 71),Z3382,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z3991,Z1043,Z1043⟩,Z1784,Z2412⟩,⟨⟨Z490,Z3593,Z490,Z490⟩,⟨Z1275,Z4081,Z1275,Z1275⟩,(R u70 Z1935 70),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z625,Z3760,Z625,Z625⟩,Z1431,Z2135,Z2785⟩⟩,⟨⟨⟨Z35,(R u125 Z3192 125),Z35,Z35⟩,⟨Z876,Z3930,Z876,Z876⟩,Z1661,Z2335⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3433,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),(R Z4007 u56 56),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1821 u44 44),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z522,Z3641,Z522,Z522⟩,⟨(R (R Z1320 u89 89) u122 122),Z4110,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1973 7),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3803,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1491,Z2181,Z2805⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z3306 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z926 84),Z3950,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1716,Z2359⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3488,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1144 71),Z4027,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1851 u116 116),Z2483⟩,⟨⟨Z554,Z3689,Z554,Z554⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4128 u56 56),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2016,Z2703⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1525,(R (R Z2222 u105 105) u123 123),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3331,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z991 84),Z3969,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1748,Z2383⟩,⟨⟨Z454,Z3568,Z454,Z454⟩,⟨(R u96 Z1204 96),Z4061,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1890,Z2545⟩,⟨⟨Z579,Z3718,Z579,Z579⟩,⟨(R u96 (R u84 Z1406 84) 96),Z4147,(R u96 (R u84 Z1406 84) 96),(R u96 (R u84 Z1406 84) 96)⟩,Z2062,(R Z2749 u113 113)⟩,⟨⟨Z752,Z3879,Z752,Z752⟩,Z1571,Z2265,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3148 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3918,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1637 96),(R Z2299 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3388,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z3995,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1795,Z2421⟩,⟨⟨Z500,Z3602,Z500,Z500⟩,⟨Z1283,Z4085,Z1283,Z1283⟩,(R u70 Z1944 70),Z2595⟩,⟨⟨(R u6 Z635 6),Z3776,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1442,(R Z2142 u58 58),Z2790⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z884 84),Z3934,(R u84 Z884 84),(R u84 Z884 84)⟩,(R (R Z1687 u105 105) u113 113),Z2340⟩,⟨⟨(R u1 Z373 1),Z3441,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z4011,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1825 u44 44),Z2465⟩,⟨⟨Z529,Z3647,Z529,Z529⟩,⟨Z1328,Z4115,Z1328,Z1328⟩,(R u7 Z1978 7),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u70 Z674 70),Z3817,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1505 u32 32),(R (R Z2191 u44 44) u59 59),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u96 Z3310 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z933 84),Z3956,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1722,Z2366⟩,⟨⟨Z431,Z3498,Z431,Z431⟩,⟨(R u71 Z1152 71),Z4048,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1866,Z2487⟩,⟨⟨Z560,Z3696,Z560,Z560⟩,⟨Z1375,Z4133,Z1375,Z1375⟩,Z2038,Z2710⟩,⟨⟨(R u71 Z717 71),Z3861,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1546,Z2253,Z2889⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3339,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R u84 Z1001 84) u116 116),Z3973,(R (R u84 Z1001 84) u116 116),(R (R u84 Z1001 84) u116 116)⟩,Z1754,Z2389⟩,⟨⟨Z463,Z3574,Z463,Z463⟩,⟨(R u57 Z1225 57),Z4067,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1902 u69 69),Z2553⟩,⟨⟨Z596,Z3724,Z596,Z596⟩,⟨(R u84 Z1410 84),Z4151,(R u84 Z1410 84),(R u84 Z1410 84)⟩,(R u57 Z2072 57),Z2760⟩,⟨⟨(R u96 Z771 96),Z3897,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1616 96),Z2269,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3158,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3922,Z845,Z845⟩,(R u1 Z1644 1),(R u125 Z2305 125)⟩,⟨⟨(R u71 Z313 71),Z3413,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z3999,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1802,Z2435⟩,⟨⟨Z506,Z3611,Z506,Z506⟩,⟨(R Z1293 u58 58),Z4102,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1950 70),Z2606⟩,⟨⟨(R u6 Z644 6),Z3784,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),Z2158,Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3940,Z898,Z898⟩,Z1698,Z2345⟩,⟨⟨(R u1 Z382 1),Z3469,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1122 7),Z4018,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1832,Z2470⟩,⟨⟨Z535,Z3654,Z535,Z535⟩,⟨Z1336,(R Z4119 u56 56),Z1336,Z1336⟩,(R u71 Z1994 71),Z2649⟩,⟨⟨Z682,Z3824,Z682,Z682⟩,(R u96 Z1511 96),(R Z2196 u59 59),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3319,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,Z3960,Z942,Z942⟩,Z1731,Z2371⟩,⟨⟨Z440,Z3517,Z440,Z440⟩,⟨Z1158,Z4053,Z1158,Z1158⟩,(R Z1876 u5 5),(R u57 Z2497 57)⟩,⟨⟨Z568,Z3706,Z568,Z568⟩,⟨Z1391,Z4137,Z1391,Z1391⟩,Z2045,(R Z2722 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u63 Z1552 63),Z2257,Z2900⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3353,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1013,Z3979,Z1013,Z1013⟩,Z1769,Z2395⟩,⟨⟨Z472,Z3579,Z472,Z472⟩,⟨(R u57 Z1232 57),Z4071,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1914 6),(R Z2562 u58 58)⟩,⟨⟨Z607,Z3739,Z607,Z607⟩,⟨(R u84 Z1415 84),Z4156,(R u84 Z1415 84),(R u84 Z1415 84)⟩,(R u57 Z2080 57),Z2771⟩,⟨⟨(R u96 Z781 96),Z3902,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1622 96),Z2273,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z868 u20 20),Z3926,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u1 Z1653 1),Z2331⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3425,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z4003,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1811,Z2450⟩,⟨⟨Z513,Z3632,Z513,Z513⟩,⟨Z1312,Z4106,Z1312,Z1312⟩,(R u7 Z1965 7),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3791,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1486,(R (R Z2167 u105 105) u122 122),Z2801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3302,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z919 u20 20),Z3944,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1705,Z2353⟩,⟨⟨Z391,Z3481,Z391,Z391⟩,⟨(R u7 Z1129 7),Z4023,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1847,Z2474⟩,⟨⟨(R Z550 u44 44),Z3661,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1346 u59 59),Z4124,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2003 71),(R (R Z2670 u20 20) u56 56)⟩,⟨⟨(R u7 Z695 7),Z3837,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1519 96),(R (R Z2217 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3325,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z980 84),Z3964,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1742,Z2379⟩,⟨⟨Z448,Z3525,Z448,Z448⟩,⟨(R u84 Z1196 84),Z4057,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1883,(R u57 Z2505 57)⟩,⟨⟨Z575,Z3712,Z575,Z575⟩,⟨(R u96 Z1402 96),Z4142,(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2054,(R u125 Z2728 125)⟩,⟨⟨(R u71 Z732 71),Z3875,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1562 96),Z2261,(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3375,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z3985,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1777,(R u63 Z2401 63)⟩,⟨⟨Z478,Z3585,Z478,Z478⟩,⟨Z1270,Z4075,Z1270,Z1270⟩,(R u6 Z1921 6),(R Z2567 u58 58)⟩,⟨⟨Z616,Z3756,Z616,Z616⟩,⟨(R u96 Z1420 96),(R Z4162 u56 56),(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2117,Z2781⟩,⟨⟨(R u1 Z795 1),Z3908,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1627 96),Z2278,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z806 1),Z3915,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1634 96),Z2289⟩,⟨⟨(R u71 Z302 71),Z3384,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z3992,Z1045,Z1045⟩,Z1786,Z2413⟩,⟨⟨Z493,Z3595,Z493,Z493⟩,⟨Z1277,Z4082,Z1277,Z1277⟩,(R u70 Z1938 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3762,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1434,(R (R Z2138 u44 44) u58 58),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3194 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,(R Z3931 u56 56),Z878,Z878⟩,(R u65 Z1670 65),Z2336⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3434,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),(R Z4008 u56 56),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1822,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z526,Z3642,Z526,Z526⟩,⟨(R Z1321 u122 122),Z4111,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1974 7),Z2639⟩,⟨⟨(R u70 Z668 70),Z3805,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1499,Z2183,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3307,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z928 84),Z3951,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1718,Z2360⟩,⟨⟨Z421,Z3489,Z421,Z421⟩,⟨(R u71 Z1146 71),(R Z4028 u56 56),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,Z2484⟩,⟨⟨Z555,Z3690,Z555,Z555⟩,⟨(R (R Z1372 u89 89) u123 123),Z4129,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2022,Z2704⟩,⟨⟨(R u7 Z704 7),Z3858,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1532,Z2250,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3333,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z998 84),Z3970,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1749,(R u63 Z2385 63)⟩,⟨⟨Z457,Z3569,Z457,Z457⟩,⟨(R u96 (R u84 Z1207 84) 96),Z4063,(R u96 (R u84 Z1207 84) 96),(R u96 (R u84 Z1207 84) 96)⟩,Z1892,Z2547⟩,⟨⟨Z580,Z3719,Z580,Z580⟩,⟨(R u96 Z1407 96),Z4148,(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z2063,Z2753⟩,⟨⟨(R Z760 u32 32),Z3881,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1572,Z2266,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3149 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3919,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1638 96),(R Z2300 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3390,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1055 u69 69),Z3996,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1798,(R Z2432 u127 127)⟩,⟨⟨Z501,Z3603,Z501,Z501⟩,⟨Z1286,(R Z4086 u56 56),Z1286,Z1286⟩,(R u70 Z1946 70),Z2598⟩,⟨⟨(R u6 Z638 6),Z3778,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1450 u61 61),(R (R Z2143 u44 44) u58 58),Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u63 Z3231 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z886 84),Z3935,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1693,Z2341⟩,⟨⟨(R u1 Z376 1),Z3443,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),Z4012,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1826,Z2466⟩,⟨⟨Z530,Z3651,Z530,Z530⟩,⟨Z1330,Z4116,Z1330,Z1330⟩,(R u71 Z1988 71),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3818,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1508 96),(R (R Z2193 u44 44) u59 59),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3311 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z935,Z3957,Z935,Z935⟩,Z1724,Z2367⟩,⟨⟨Z433,Z3500,Z433,Z433⟩,⟨(R u71 Z1153 71),Z4049,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1869,(R u57 Z2490 57)⟩,⟨⟨Z564,Z3697,Z564,Z564⟩,⟨Z1378,Z4134,Z1378,Z1378⟩,Z2040,Z2712⟩,⟨⟨(R u71 Z720 71),Z3862,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u63 Z1547 63),Z2254,Z2893⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3341,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R u84 Z1002 84) u116 116),Z3974,(R (R u84 Z1002 84) u116 116),(R (R u84 Z1002 84) u116 116)⟩,Z1760,(R u63 Z2390 63)⟩,⟨⟨Z466,Z3575,Z466,Z466⟩,⟨(R u57 Z1226 57),Z4068,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1905,Z2554⟩,⟨⟨Z599,Z3733,Z599,Z599⟩,⟨(R u96 (R u84 Z1412 84) 96),Z4153,(R u96 (R u84 Z1412 84) 96),(R u96 (R u84 Z1412 84) 96)⟩,(R u57 Z2074 57),Z2761⟩,⟨⟨Z772,Z3899,Z772,Z772⟩,(R u96 Z1617 96),Z2270,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3178,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3923,Z854,Z854⟩,(R u1 Z1647 1),(R Z2324 u105 105)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3415,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z4000,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1803,Z2437⟩,⟨⟨Z507,Z3613,Z507,Z507⟩,⟨(R Z1294 u58 58),Z4103,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1951 70),Z2607⟩,⟨⟨(R u6 Z647 6),Z3786,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u125 Z1458 125),Z2161,Z2796⟩⟩,⟨⟨⟨Z88,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z88,Z88⟩,⟨Z911,Z3941,Z911,Z911⟩,Z1699,Z2346⟩,⟨⟨(R u1 Z383 1),Z3471,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),Z4020,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1834,Z2471⟩,⟨⟨Z538,Z3656,Z538,Z538⟩,⟨Z1339,Z4120,Z1339,Z1339⟩,(R u71 Z1997 71),Z2650⟩,⟨⟨Z686,Z3830,Z686,Z686⟩,Z1512,Z2201,Z2833⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3320,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,Z3961,Z950,Z950⟩,Z1733,Z2372⟩,⟨⟨Z442,Z3519,Z442,Z442⟩,⟨(R u96 Z1191 96),Z4054,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1879,(R u57 Z2499 57)⟩,⟨⟨Z569,Z3707,Z569,Z569⟩,⟨(R (R Z1396 u20 20) u32 32),Z4138,(R (R Z1396 u20 20) u32 32),(R (R Z1396 u20 20) u32 32)⟩,Z2048,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u63 Z1553 63),Z2258,Z2901⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3359,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1019,Z3980,Z1019,Z1019⟩,Z1773,(R u63 Z2396 63)⟩,⟨⟨Z473,Z3581,Z473,Z473⟩,⟨(R u57 Z1234 57),Z4072,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1915 6),(R Z2563 u58 58)⟩,⟨⟨Z610,Z3746,Z610,Z610⟩,⟨(R u84 Z1416 84),(R Z4158 u56 56),(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R u57 Z2081 57),(R Z2776 u56 56)⟩,⟨⟨(R u96 Z784 96),Z3903,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1623 96),Z2274,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3183 u58 58) u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z872 84),Z3927,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u1 Z1655 1),Z2332⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3427,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),Z4004,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1812,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z516,Z3633,Z516,Z516⟩,⟨(R (R Z1317 u89 89) u122 122),Z4107,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1967 7),Z2617⟩,⟨⟨(R u6 Z653 6),Z3792,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1487,(R (R Z2168 u105 105) u122 122),Z2802⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z3303 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z921 u20 20),Z3947,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1707,Z2356⟩,⟨⟨(R u65 Z396 65),Z3483,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),Z4024,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1848 u116 116),Z2476⟩,⟨⟨(R Z551 u44 44),Z3663,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1348 u59 59),Z4125,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2004 71),(R (R Z2672 u20 20) u56 56)⟩,⟨⟨(R u7 Z697 7),Z3839,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1520 96),(R (R Z2219 u105 105) u123 123),Z2839⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3326,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z985 84),Z3965,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1744,Z2380⟩,⟨⟨Z450,Z3563,Z450,Z450⟩,⟨(R u96 Z1198 96),Z4058,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1884,(R u57 Z2506 57)⟩,⟨⟨Z576,Z3713,Z576,Z576⟩,⟨(R u84 Z1403 84),(R Z4143 u56 56),(R u84 Z1403 84),(R u84 Z1403 84)⟩,Z2059,Z2729⟩,⟨⟨Z735,Z3876,Z735,Z735⟩,(R u96 Z1563 96),Z2262,Z2909⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3376,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1028 u5 5),Z3986,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1778,Z2404⟩,⟨⟨Z480,Z3586,Z480,Z480⟩,⟨Z1271,Z4078,Z1271,Z1271⟩,(R u6 Z1923 6),Z2586⟩,⟨⟨Z618,Z3757,Z618,Z618⟩,⟨(R u84 Z1421 84),(R Z4163 u56 56),(R u84 Z1421 84),(R u84 Z1421 84)⟩,Z2122,Z2782⟩,⟨⟨(R u1 Z798 1),Z3909,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1628 96),Z2280,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
