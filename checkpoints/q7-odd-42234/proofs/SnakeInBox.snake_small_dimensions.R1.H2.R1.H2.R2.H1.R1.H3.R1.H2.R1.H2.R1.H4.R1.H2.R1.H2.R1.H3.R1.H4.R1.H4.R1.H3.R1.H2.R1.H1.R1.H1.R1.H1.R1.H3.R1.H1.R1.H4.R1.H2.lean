import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2463722 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424585) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 16107651184) (lf 100617059360931) (lf 100617059360931)) (lf 5167996997) (lf 136904835916005)) (node (node (lf 1302663) (lf 3539313) (lf 1302663) (lf 1302663)) (lf 15906250925) (lf 51132995625029) (lf 9298226494919463764140)) (node (node (lf 118209782161559) (lf 16912523388) (lf 118209782161559) (lf 118209782161559)) (lf 1116994424628641944) (lf 12765570287405265141786) (lf 1925307)) (node (node (lf 10805829787) (lf 16912449553) (lf 10805829787) (lf 10805829787)) (lf 1630279) (lf 7181459523) (lf 3408153))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 89464347790445215167578120) (lf 125358553464916) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15906611405) (lf 136905372803241)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (lf 7583703081) (lf 990910679573102740) (lf 132507192058031)) (node (node (lf 1261025489527685128) (lf 14228185172) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1135011022429913260) (lf 123709890977997) (lf 909407)) (node (node (lf 1008894837687255184) (lf 138548666662936) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 127007486189767) (lf 130307766132933) (lf 3195173))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (lf 16040730831) (lf 62129722712165)) (node (node (lf 46730922074131) (lf 1089553) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136125476) (lf 999917878962077846) (lf 13577312604388730732592)) (node (node (lf 7969822190145161560200) (lf 16912449543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 13356277955) (lf 52232909938767) (lf 3227907)) (node (node (lf 55528894275619) (lf 12483723316) (lf 55528894275619) (lf 55528894275619)) (lf 99135754491495030974873608) (lf 13208364209366475784230) (lf 3326251))) (node (node (node (lf 9887797121271134814212) (lf 3391851) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288703019) (lf 128658296356966) (lf 3288703019) (lf 3288703019)) (lf 132506252353741) (lf 110016382146554406048989228)) (node (node (lf 117108525703317) (lf 14362386518) (lf 117108525703317) (lf 117108525703317)) (lf 101167352037526) (lf 119311307448473) (lf 203416228479026)) (node (node (lf 2214830101) (lf 14362001425) (lf 2214830101) (lf 2214830101)) (lf 97926681115943859833552900) (lf 15101321437) (lf 3260685)) (node (node (lf 125905692598437) (lf 14631223386) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443753096) (lf 62129454243913) (lf 3473729)))) (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (node (lf 6715398561535624495238) (lf 117661166649416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6241787981) (lf 132506789404873)) (node (node (lf 1695903) (lf 3473779) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 1531274456545771540) (lf 7584211047)) (node (node (lf 118209782210711) (lf 10201653272) (lf 118209782210711) (lf 118209782210711)) (lf 4094074925) (lf 1810525) (lf 68726792364093)) (node (node (lf 14966579355) (lf 12215058456) (lf 14966579355) (lf 14966579355)) (lf 56630151028807) (lf 59930162520133) (lf 3522841))) (node (node (node (lf 565253) (lf 3490135) (lf 565253) (lf 565253)) (node (lf 101716168335525) (lf 136353669906516) (lf 101716168335525) (lf 101716168335525)) (lf 5436465223) (lf 9150634525732254580904)) (node (node (lf 5570207763) (lf 3441021) (lf 5570207763) (lf 5570207763)) (lf 132503030833321) (lf 12617996332616565440534) (lf 1080995317913796782)) (node (node (lf 119307280507029) (lf 14630838362) (lf 119307280507029) (lf 119307280507029)) (lf 499761) (lf 139103053766869) (lf 16980517089)) (node (node (lf 6644080675) (lf 109962437656616) (lf 6644080675) (lf 6644080675)) (lf 127008023044291) (lf 129757943210180) (lf 3227943))) (node (node (node (lf 79791760605864921497911300) (lf 3391845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 138553095848026) (lf 102816082665643) (lf 102816082665643)) (lf 14966972615) (lf 68726792478821)) (node (node (lf 46732801155093) (lf 11274616837) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447589) (lf 136903762043093) (lf 16175194345)) (node (node (lf 87421711769747) (lf 11274616849) (lf 87421711769747) (lf 87421711769747)) (lf 1613893) (lf 1576312102422495310) (lf 3416479)) (node (node (lf 55528894341157) (lf 119858847760436) (lf 55528894341157) (lf 55528894341157)) (lf 114912455614661) (lf 131407143297191) (lf 3309873))) (node (node (node (lf 1286277) (lf 3244397) (lf 1286277) (lf 1286277)) (node (lf 4094042157) (lf 131957099724906) (lf 4094042157) (lf 4094042157)) (lf 8855446076609906966672) (lf 132507057873069)) (node (node (lf 7822122132367603810436) (lf 1835141) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101717107974297) (lf 136904298930329) (lf 3080313)) (node (node (lf 6241624093) (lf 1835025) (lf 6241624093) (lf 6241624093)) (lf 117111747289283) (lf 15101305049) (lf 3211535)) (node (node (lf 8412490009117514285188) (lf 15704965226) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 58829979607107) (lf 57731273269289) (lf 3391811)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 126457259802696) (lf 1384489) (lf 1384489)) (lf 7315628109) (lf 128108608430249)) (node (node (lf 139273) (lf 3375481) (lf 139273) (lf 139273)) (lf 11745452199) (lf 121510599237829) (lf 61030076833871)) (node (node (lf 7896026205551489900678) (lf 12080701492) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8389107741) (lf 68725718605901) (lf 1711436585126035516)) (node (node (lf 2214830105) (lf 117657945423896) (lf 2214830105) (lf 2214830105)) (lf 56630687948871) (lf 59930430971941) (lf 3277083))) (node (node (node (lf 1613957) (lf 3440987) (lf 1613957) (lf 1613957)) (node (lf 128105521160359) (lf 125358687682646) (lf 128105521160359) (lf 128105521160359)) (lf 6375989323) (lf 59930565173323)) (node (node (lf 3422773267) (lf 3359103) (lf 3422773267) (lf 3422773267)) (lf 1080961228892078224) (lf 12617996332616565440534) (lf 62129856946257)) (node (node (lf 101715094446217) (lf 15435874311) (lf 101715094446217) (lf 101715094446217)) (lf 175925887369248) (lf 123709890928797) (lf 16913465568)) (node (node (lf 3422904355) (lf 15033761832) (lf 3422904355) (lf 3422904355)) (lf 8486466154191170060422) (lf 1062977070777794724) (lf 3424553))) (node (node (node (lf 7379454313395251101828) (lf 3539301) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204361715875) (lf 16107962480) (lf 129204361715875) (lf 129204361715875)) (lf 1712209) (lf 68726792478765)) (node (node (lf 83418980840616371454885892) (lf 1490949) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103366442524836) (lf 123709622509721) (lf 16175177961)) (node (node (lf 120407060603027) (lf 1490961) (lf 120407060603027) (lf 120407060603027)) (lf 55530505150531) (lf 123710025162959) (lf 3547567)) (node (node (lf 88255274414894044227608580) (lf 128654940913716) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 119311039013063) (lf 1071984270166769830) (lf 3375413))) (node (node (node (lf 1679517) (lf 3309935) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 138554572243056) (lf 7315365933) (lf 7315365933)) (lf 5704933443) (lf 139104396091621)) (node (node (lf 47830433718291) (lf 15436128358) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297241) (lf 9150593986187708924056) (lf 16712016057)) (node (node (lf 12684861595) (lf 15435874321) (lf 12684861595) (lf 12684861595)) (lf 125907840344261) (lf 8302034753247350751392) (lf 3326223)) (node (node (lf 1324080283297005574) (lf 13423296584) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 120410416455883) (lf 66527500738633) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 138551887888456) (lf 26940786647049) (lf 26940786647049)) (lf 14027432133) (lf 136904835899593)) (node (node (lf 1187977) (lf 3473785) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 990910679573102740) (lf 132507192090855)) (node (node (lf 18143619751945) (lf 1523847) (lf 18143619751945) (lf 18143619751945)) (lf 103916399665309) (lf 12839352759550854397980) (lf 2072797)) (node (node (lf 123705863954585) (lf 126454038577176) (lf 123705863954585) (lf 123705863954585)) (lf 113812943986883) (lf 13134568226422340206628) (lf 3211553))) (node (node (node (lf 581639) (lf 3244381) (lf 581639) (lf 581639)) (node (lf 8560081976655523119240) (lf 136353804124246) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7449862223) (lf 13355938164155175485482)) (node (node (lf 84672462880915) (lf 3473791) (lf 84672462880915) (lf 84672462880915)) (lf 1482805) (lf 122609976533143) (lf 13577312605488510992432)) (node (node (lf 7969714099905612644488) (lf 16107044871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 6644342851) (lf 9298167940976811344028) (lf 3162371)) (node (node (lf 93469629776035) (lf 131952670539816) (lf 93469629776035) (lf 93469629776035)) (lf 57729259987013) (lf 13208364209916567371846) (lf 3162411))) (node (node (node (lf 237573) (lf 3457383) (lf 237573) (lf 237573)) (node (lf 1053944579064430763) (lf 128658162139236) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12396716465226540220432) (lf 68727060930637)) (node (node (lf 99516339626131) (lf 13422862408) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 123709622493385) (lf 8892402629997261095088)) (node (node (lf 981871590655615122) (lf 13422362641) (lf 981871590655615122) (lf 981871590655615122)) (lf 55531042054213) (lf 1008928926708973774) (lf 3227913)) (node (node (lf 99517413499043) (lf 1523894) (lf 99517413499043) (lf 99517413499043)) (lf 7969930299079227113608) (lf 66527500755045) (lf 3506485))) (node (node (node (lf 148439304372230) (lf 3441009) (lf 148439304372230) (lf 148439304372230)) (lf 12684992683) (lf 5839151123) (lf 139104127590573)) (node (node (lf 100615582834835) (lf 16107217008) (lf 100615582834835) (lf 100615582834835)) (lf 136901614182553) (lf 52232909840411) (lf 2072811)) (node (node (lf 12684861589) (lf 16107044881) (lf 12684861589) (lf 12684861589)) (lf 8412634141899923931268) (lf 6778806307) (lf 3277077)) (node (node (lf 127004935774371) (lf 1835194) (lf 127004935774371) (lf 127004935774371)) (lf 1053955576194228418) (lf 66528037642281) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3457353) (lf 548869) (lf 548869)) (node (lf 127005338427555) (lf 16644522104) (lf 127005338427555) (lf 127005338427555)) (lf 6241755211) (lf 128108608659657)) (node (node (lf 1433735) (lf 3359091) (lf 1433735) (lf 1433735)) (lf 12684992677) (lf 46734814781461) (lf 1957999)) (node (node (lf 100615985488019) (lf 1187847) (lf 100615985488019) (lf 100615985488019)) (lf 1116994424494424216) (lf 14967087323) (lf 1794235)) (node (node (lf 10805829783) (lf 16912621692) (lf 10805829783) (lf 10805829783)) (lf 47833655337027) (lf 7181459491) (lf 3424537))) (node (node (node (lf 73733) (lf 3408215) (lf 73733) (lf 73733)) (node (lf 10920940888539839889416) (lf 126458065109076) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 8707854109071898132676) (lf 132506789159081)) (node (node (lf 1543675923) (lf 3375485) (lf 1543675923) (lf 1543675923)) (lf 11216124826914660876304) (lf 1761367) (lf 131407411994831)) (node (node (lf 1261025489527668744) (lf 14362001415) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1135011022429913244) (lf 139103322218715) (lf 25636487262)) (node (node (lf 2617548835) (lf 98967321215016) (lf 2617548835) (lf 2617548835)) (lf 127008023060679) (lf 130307766132901) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 3342687) (lf 40134926082057) (lf 40134926082057)) (node (lf 163830185680930) (lf 128657491050586) (lf 163830185680930) (lf 163830185680930)) (lf 13893198023) (lf 68727060930667)) (node (node (lf 46732801122323) (lf 1187973) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674136125460) (lf 122060220711062) (lf 16175194349)) (node (node (lf 1269787) (lf 16912539772) (lf 1269787) (lf 1269787)) (lf 13624713411) (lf 6376087639) (lf 3260675)) (node (node (lf 29140078370853) (lf 109963242962996) (lf 29140078370853) (lf 29140078370853)) (lf 12101532526851584983048) (lf 131407277777095) (lf 3522861))) (node (node (node (lf 1286289) (lf 3441003) (lf 1286289) (lf 1286289)) (node (lf 3020251173) (lf 131956831289446) (lf 3020251173) (lf 3020251173)) (lf 132506252353737) (lf 110016824881924623630434348)) (node (node (lf 117110136316053) (lf 14630469637) (lf 117110136316053) (lf 117110136316053)) (lf 101167352037526) (lf 136903762026649) (lf 2039929)) (node (node (lf 6241394717) (lf 14362484822) (lf 6241394717) (lf 6241394717)) (lf 112713432342723) (lf 15101321433) (lf 3293453)) (node (node (lf 125906229469349) (lf 1835190) (lf 125906229469349) (lf 125906229469349)) (lf 1663051) (lf 62129454243881) (lf 3522881)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486285992611741450374) (lf 119860189937736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7315529805) (lf 132506789404841)) (node (node (lf 1695919) (lf 3506547) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 1531270608053633044) (lf 62129856897103)) (node (node (lf 6715326495144419672198) (lf 11274616839) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094074909) (lf 51133398294605) (lf 208915598770268)) (node (node (lf 14966579351) (lf 12483493912) (lf 14966579351) (lf 14966579351)) (lf 56630687899719) (lf 59930162520101) (lf 3162395))) (node (node (node (lf 1122437) (lf 3539287) (lf 1122437) (lf 1122437)) (node (lf 92919941079177) (lf 138552693194836) (lf 92919941079177) (lf 92919941079177)) (lf 6376005711) (lf 9150666052579047833768)) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (lf 797232803100295312) (lf 1540282755446358038) (lf 1080995317913600174)) (node (node (lf 101715631349911) (lf 1835015) (lf 101715631349911) (lf 101715631349911)) (lf 499745) (lf 121510733455517) (lf 16712081633)) (node (node (lf 2886000675) (lf 116559507521576) (lf 2886000675) (lf 2886000675)) (lf 127008023109831) (lf 129757943210148) (lf 3309863))) (node (node (node (lf 110512261243017) (lf 3424613) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431523) (lf 15302656100) (lf 102815948431523) (lf 102815948431523)) (lf 16040714439) (lf 59930565189709)) (node (node (lf 46732801187861) (lf 11275378728) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447573) (lf 119311441764505) (lf 16175194321)) (node (node (lf 102815008792731) (lf 11275477032) (lf 102815008792731) (lf 102815008792731)) (lf 46734143692867) (lf 123710025195735) (lf 3449251)) (node (node (lf 88253503491431971867082756) (lf 15033860148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 119310502125765) (lf 130857454854342) (lf 3195187))) (node (node (node (lf 1417349) (lf 3309933) (lf 1417349) (lf 1417349)) (node (lf 7315267629) (lf 136355146301546) (lf 7315267629) (lf 7315267629)) (lf 8855446076609772716176) (lf 139104127639781)) (node (node (lf 7822230220957683957892) (lf 15301640197) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614297269) (lf 136903761928345) (lf 25233924200)) (node (node (lf 85837127663781805736280084) (lf 1835153) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 125907840311491) (lf 15101305041) (lf 3244303)) (node (node (lf 8412526040113556504708) (lf 16107618416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12175256455500821782594) (lf 66528037642341) (lf 3490115)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 128656283091016) (lf 26940786663461) (lf 26940786663461)) (lf 13758980293) (lf 136905372803301)) (node (node (lf 270353) (lf 3408249) (lf 270353) (lf 270353)) (lf 16040452267) (lf 119311307415701) (lf 7449960527)) (node (node (lf 7896026205551422750854) (lf 1490951) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723570810925) (lf 68725718605853) (lf 1711436585126035516)) (node (node (lf 1297054836503805968) (lf 119856968712216) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 98530627489893313900199942) (lf 57731139018789) (lf 3490077))) (node (node (node (lf 73735) (lf 3490139) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 126458199326806) (lf 128104447402121) (lf 128104447402121)) (lf 7449731147) (lf 13355938164705535475786)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 122610110881991) (lf 62129856946225)) (node (node (lf 119307280490633) (lf 15436144742) (lf 119307280490633) (lf 119307280490633)) (lf 1597507) (lf 139103053717709) (lf 16913400032)) (node (node (lf 11208532131) (lf 125355600674856) (lf 11208532131) (lf 11208532131)) (lf 8486466157489704943750) (lf 1892455) (lf 3457321))) (node (node (node (lf 237585) (lf 3359079) (lf 237585) (lf 237585)) (node (lf 129205167022243) (lf 16644833400) (lf 129205167022243) (lf 129205167022243)) (lf 62127843434569) (lf 68727060930661)) (node (node (lf 86321931657363) (lf 1491077) (lf 86321931657363) (lf 86321931657363)) (lf 103366442524820) (lf 136903762043081) (lf 16175177937)) (node (node (lf 102815008776339) (lf 1491089) (lf 102815008776339) (lf 102815008776339)) (lf 55531042021443) (lf 123710025162911) (lf 3383707)) (node (node (lf 95119098552483) (lf 131953475846196) (lf 95119098552483) (lf 95119098552483)) (lf 128107132035269) (lf 130857387475110) (lf 3391797))) (node (node (node (lf 1679533) (lf 3342703) (lf 1679533) (lf 1679533)) (node (lf 90673421238059478307651620) (lf 138555109113976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5704933395) (lf 132507057823949)) (node (node (lf 1252013892092182534) (lf 15704342533) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 101716973658265) (lf 1794139) (lf 16711884985)) (node (node (lf 14832345243) (lf 15436226662) (lf 14832345243) (lf 14832345243)) (lf 125908377215173) (lf 6913040483) (lf 3178773)) (node (node (lf 1324114368157466630) (lf 14228602964) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 120410282221763) (lf 66527500738601) (lf 3342661)))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 117661971955796) (lf 57727649128485) (lf 57727649128485)) (lf 15906513101) (lf 136904835899561)) (node (node (lf 1319057) (lf 3506553) (lf 1319057) (lf 1319057)) (lf 3288703017) (lf 120960776315028) (lf 132507192090831)) (node (node (lf 10330320810210796666888) (lf 13422362631) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100906021045) (lf 12839492372788972978204) (lf 2072765)) (node (node (lf 123705863938201) (lf 128653061865496) (lf 123705863938201) (lf 123705863938201)) (lf 118210990497987) (lf 13134550210374361710628) (lf 3277089))) (node (node (node (lf 1122439) (lf 3277149) (lf 1122439) (lf 1122439)) (node (lf 8560118005452542083208) (lf 138552827412566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14027448523) (lf 15906726091)) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 122060287959238) (lf 111225344864161882050265136)) (node (node (lf 7969822190145161576596) (lf 16107233392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 5033746499) (lf 9298167940976811278492) (lf 3187075)) (node (node (lf 1351717) (lf 136350717116456) (lf 1351717) (lf 1351717)) (lf 44535120437257) (lf 13208364209916567371814) (lf 3195179))) (node (node (node (lf 368669) (lf 3506535) (lf 368669) (lf 368669)) (node (lf 1053944578930204834) (lf 131956697071716) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 132505178595529) (lf 68727060930605)) (node (node (lf 117108525670547) (lf 14227767301) (lf 117108525670547) (lf 117108525670547)) (lf 101717107859607) (lf 136904298930389) (lf 811091)) (node (node (lf 1286173) (lf 13422960712) (lf 1286173) (lf 1286173)) (lf 55531042086981) (lf 1008928926708973726) (lf 3178765)) (node (node (lf 125905692565667) (lf 13423263816) (lf 125905692565667) (lf 125905692565667)) (lf 8560226109437932765320) (lf 57731273498697) (lf 3522869))) (node (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (lf 15906218155) (lf 6107586627) (lf 9298240007368016167116)) (node (node (lf 118207768879251) (lf 16643981317) (lf 118207768879251) (lf 118207768879251)) (lf 833265998702641304) (lf 12765570287955625001034) (lf 2072795)) (node (node (lf 14832345237) (lf 16107315312) (lf 14832345237) (lf 14832345237)) (lf 8412670170696942895236) (lf 7181492323) (lf 3227927)) (node (node (lf 100617059377319) (lf 15302344804) (lf 100617059377319) (lf 100617059377319)) (lf 1053962173398221003) (lf 62129453998121) (lf 3342663))))) (node (node (node (node (node (lf 286739) (lf 3490121) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 16912957564) (lf 127005875298467) (lf 127005875298467)) (lf 7315497035) (lf 128108608659625)) (node (node (lf 1695879) (lf 3391859) (lf 1695879) (lf 1695879)) (lf 15906218149) (lf 51132995510293) (lf 62129856929895)) (node (node (lf 118208171532435) (lf 1187975) (lf 118208171532435) (lf 118208171532435)) (lf 103366643761306) (lf 14967070923) (lf 138554170359994)) (node (node (lf 14966595743) (lf 92369177608216) (lf 14966595743) (lf 14966595743)) (lf 56629748359235) (lf 1876069) (lf 3473689))) (node (node (node (lf 172037) (lf 3424599) (lf 172037) (lf 172037)) (node (lf 10920940892388331929608) (lf 128657088397396) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1695823) (lf 136904835670185)) (node (node (lf 1812111379) (lf 3391869) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 52232641470535) (lf 131407411994799)) (node (node (lf 88520954929301) (lf 14362402902) (lf 88520954929301) (lf 88520954929301)) (lf 1135011022429847708) (lf 123709890977949) (lf 16980582641)) (node (node (lf 2885984291) (lf 12215189544) (lf 2885984291) (lf 2885984291)) (lf 118211393151171) (lf 128108474179749) (lf 3309861))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 163834346430498) (lf 131956025983066) (lf 163834346430498) (lf 163834346430498)) (lf 14966972619) (lf 62129722712141)) (node (node (lf 29139004497941) (lf 10200743941) (lf 29139004497941) (lf 29139004497941)) (lf 1387137825643986964) (lf 123709622509781) (lf 132507192107217)) (node (node (lf 50029725442067) (lf 10200743953) (lf 50029725442067) (lf 50029725442067)) (lf 13624729795) (lf 6376087631) (lf 3326211)) (node (node (lf 55528357437477) (lf 116560312827956) (lf 55528357437477) (lf 55528357437477)) (lf 12101532530700077023240) (lf 131407277777063) (lf 3178801))) (node (node (node (lf 1417361) (lf 3457387) (lf 1417361) (lf 1417361)) (node (lf 4094009387) (lf 136354877866086) (lf 4094009387) (lf 4094009387)) (lf 8265082710607389065360) (lf 132507057873125)) (node (node (lf 117110136348821) (lf 14630821978) (lf 117110136348821) (lf 117110136348821)) (lf 12282282134) (lf 136904298930377) (lf 25233924200)) (node (node (lf 4093878293) (lf 14630469649) (lf 4093878293) (lf 4093878293)) (lf 117111478853827) (lf 15101321425) (lf 3326221)) (node (node (lf 125906229502117) (lf 15302312036) (lf 125906229502117) (lf 125906229502117)) (lf 58829979623499) (lf 66527500755017) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 15034024008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6241755205) (lf 136904835915977)) (node (node (lf 927837191354318982) (lf 3539315) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 12544200348022960848916) (lf 7584211023)) (node (node (lf 7895918115861830975622) (lf 11275395112) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8389107765) (lf 68725718605909) (lf 208915598770236)) (node (node (lf 999887088878043286) (lf 109961363914776) (lf 999887088878043286) (lf 999887088878043286)) (lf 56630151012419) (lf 55531981545509) (lf 3195163))) (node (node (node (lf 1220741) (lf 3359067) (lf 1220741) (lf 1220741)) (node (lf 128104447402149) (lf 119861129461846) (lf 128104447402149) (lf 128104447402149)) (lf 7449747535) (lf 1925227)) (node (node (lf 3422740499) (lf 3506557) (lf 3422740499) (lf 3422740499)) (lf 1080961229026328720) (lf 1540278906820018198) (lf 1974385)) (node (node (lf 101715094462601) (lf 15301640199) (lf 101715094462601) (lf 101715094462601)) (lf 401441) (lf 123709890928845) (lf 138555110064352)) (node (node (lf 3422871587) (lf 117659019165736) (lf 3422871587) (lf 3422871587)) (lf 7896134315035445444742) (lf 127558718357668) (lf 3375401))) (node (node (node (lf 6198790635083801870468) (lf 3457381) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204227498147) (lf 15436873830) (lf 129204227498147) (lf 129204227498147)) (lf 16040845519) (lf 59930565189677)) (node (node (lf 83417800140907063963435012) (lf 12080021509) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101716973625493) (lf 123709622509769) (lf 16175194289)) (node (node (lf 120407194837147) (lf 12080021521) (lf 120407194837147) (lf 120407194837147)) (lf 55530236715075) (lf 123710025195727) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 125356405981236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 128106595147973) (lf 130857454854310) (lf 3227955))) (node (node (node (lf 1679493) (lf 3342701) (lf 1679493) (lf 1679493)) (node (lf 4094009381) (lf 138554169589866) (lf 4094009381) (lf 4094009381)) (lf 5839167571) (lf 130307900350669)) (node (node (lf 7822230220957885309060) (lf 15301910628) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101717107875993) (lf 8265118743802991411352) (lf 25233924200)) (node (node (lf 10805813403) (lf 15301640209) (lf 10805813403) (lf 10805813403)) (lf 125908377182403) (lf 15101304993) (lf 3260687)) (node (node (lf 1368103) (lf 16644489336) (lf 1368103) (lf 1368103)) (lf 12175328513094859710530) (lf 62129454227529) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 131954818023496) (lf 22542605918217) (lf 22542605918217)) (lf 14832738507) (lf 132506789388489)) (node (node (lf 401425) (lf 3424633) (lf 401425) (lf 401425)) (lf 16040452263) (lf 121510330671253) (lf 7449927759)) (node (node (lf 1253401) (lf 1491079) (lf 1253401) (lf 1253401)) (lf 68723570810909) (lf 68725718556749) (lf 1711436585126035516)) (node (node (lf 88521357631641) (lf 15033630744) (lf 88521357631641) (lf 88521357631641)) (lf 98531217785703672605851654) (lf 59930162274341) (lf 3522845))) (node (node (node (lf 188423) (lf 3178845) (lf 188423) (lf 188423)) (node (lf 6789194545579406164104) (lf 128657222615126) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6375989319) (lf 13355938164705535475754)) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 122610110881943) (lf 62129722499121)) (node (node (lf 119309428007061) (lf 15704342535) (lf 119309428007061) (lf 119309428007061)) (lf 4765294659) (lf 139103053717661) (lf 16644964576)) (node (node (lf 11476967587) (lf 126455112319016) (lf 11476967587) (lf 11476967587)) (lf 1646665) (lf 61029808365639) (lf 3506473))) (node (node (node (lf 368657) (lf 3408231) (lf 368657) (lf 368657)) (node (lf 837765199746654370) (lf 16913268860) (lf 837765199746654370) (lf 837765199746654370)) (lf 62127843418185) (lf 62129722662989)) (node (node (lf 99516071190675) (lf 1523717) (lf 99516071190675) (lf 99516071190675)) (lf 101167217803412) (lf 119311441666201) (lf 16175145169)) (node (node (lf 120407194820755) (lf 1523729) (lf 120407194820755) (lf 120407194820755)) (lf 46734412161093) (lf 122610245099727) (lf 3178761)) (node (node (lf 99517145063587) (lf 136351522422836) (lf 99517145063587) (lf 99517145063587)) (lf 128107668906181) (lf 1908841) (lf 3424565))) (node (node (node (lf 918828892453732484) (lf 3375473) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686315) (lf 6107619411) (lf 132507057823917)) (node (node (lf 1252047976952643590) (lf 15704563818) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 136901614280873) (lf 52233044189259) (lf 136904835801273)) (node (node (lf 10805813397) (lf 15704342545) (lf 10805813397) (lf 10805813397)) (lf 125908377247941) (lf 7181475939) (lf 3195157)) (node (node (lf 96218610196643) (lf 14362820694) (lf 96218610196643) (lf 96218610196643)) (lf 120410416439491) (lf 57731139051561) (lf 3162439)))) (node (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 10920688686960707141640) (lf 119860995244116) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14832738501) (lf 128108474212521)) (node (node (lf 1450129) (lf 3539321) (lf 1450129) (lf 1450129)) (lf 62125695672361) (lf 118761551593620) (lf 132507192090799)) (node (node (lf 1261025489527685140) (lf 13422878792) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 139100905971885) (lf 12839492372788570325020) (lf 16980484285)) (node (node (lf 725166411895472272) (lf 131951596797976) (lf 725166411895472272) (lf 725166411895472272)) (lf 127007083520195) (lf 13134568224772871192612) (lf 3326241))) (node (node (node (lf 1237127) (lf 3342685) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123400) (lf 15034171482) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 15944596496403) (lf 1089543) (lf 15944596496403) (lf 15944596496403)) (lf 33538661834773) (lf 122060287959190) (lf 13577312605488510795824)) (node (node (lf 7969822186296669536392) (lf 16643981319) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 5570617411) (lf 9298154428528259072156) (lf 3195139)) (node (node (lf 29139809902627) (lf 138549740404776) (lf 29139809902627) (lf 29139809902627)) (lf 12101532530700077023300) (lf 13208337187768711561254) (lf 3244331))) (node (node (node (lf 630813) (lf 3539303) (lf 630813) (lf 630813)) (node (lf 1053944579064422562) (lf 136354743648356) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 132506252353743) (lf 68726792429645)) (node (node (lf 117110136283283) (lf 14228168788) (lf 117110136283283) (lf 117110136283283)) (lf 12349530278) (lf 123709622493337) (lf 811059)) (node (node (lf 1946378261) (lf 14227767313) (lf 1946378261) (lf 1946378261)) (lf 97926090784102505085681668) (lf 1008928926708908190) (lf 3195149)) (node (node (lf 125906229436579) (lf 14228570196) (lf 125906229436579) (lf 125906229436579)) (lf 8560262138234951729288) (lf 57731273498665) (lf 3350935))) (node (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (lf 11879686309) (lf 6107586579) (lf 9298240007368016167084)) (node (node (lf 100615985504407) (lf 16644087928) (lf 100615985504407) (lf 100615985504407)) (lf 1116994424628740264) (lf 12765570287955625000986) (lf 2072763)) (node (node (lf 14832607389) (lf 16643981329) (lf 14832607389) (lf 14832607389)) (lf 8412670172895966150788) (lf 6913024067) (lf 3277079)) (node (node (lf 127005338443943) (lf 15436562534) (lf 127005338443943) (lf 127005338443943)) (lf 1053962173398212802) (lf 66527500509225) (lf 3375433))))) (node (node (node (node (node (lf 548883) (lf 3539273) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 116561655005256) (lf 127005875364007) (lf 127005875364007)) (lf 5436448837) (lf 136905372803303)) (node (node (lf 1433759) (lf 3424627) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 1531274456545771588) (lf 7584211051)) (node (node (lf 118209782145171) (lf 10200743943) (lf 118209782145171) (lf 118209782145171)) (lf 1548349) (lf 999920078253801626) (lf 2072701)) (node (node (lf 10671579287) (lf 98966247473176) (lf 10671579287) (lf 10671579287)) (lf 47834058006599) (lf 57731139264549) (lf 3490073))) (node (node (node (lf 303109) (lf 3473751) (lf 303109) (lf 303109)) (node (lf 10920940892388331913224) (lf 131955623329876) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 5436465227) (lf 8855486620552901755048)) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (lf 132503030849705) (lf 1540282755446358086) (lf 1080995317913796814)) (node (node (lf 101715094462613) (lf 14630469639) (lf 101715094462613) (lf 101715094462613)) (lf 1135011022027194524) (lf 121510733455565) (lf 16980582625)) (node (node (lf 3422855203) (lf 12483625000) (lf 3422855203) (lf 3422855203)) (lf 127007486173379) (lf 130307497435301) (lf 3211559))) (node (node (node (lf 79791760533807327459983364) (lf 3375461) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218878664867) (lf 136354072559706) (lf 96218878664867) (lf 96218878664867)) (lf 16040714443) (lf 62129722712109)) (node (node (lf 46731190542357) (lf 10201636888) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136010772) (lf 119311441764553) (lf 132507192107185)) (node (node (lf 155033018785810) (lf 10201735192) (lf 155033018785810) (lf 155033018785810)) (lf 111063963566275) (lf 6376054863) (lf 3350935)) (node (node (lf 55528894308389) (lf 117659824472116) (lf 55528894308389) (lf 55528894308389)) (lf 12101532530700077006856) (lf 128108608413863) (lf 3211569))) (node (node (node (lf 1679505) (lf 3195245) (lf 1679505) (lf 1679505)) (node (lf 3288703013) (lf 138553901154406) (lf 3288703013) (lf 3288703013)) (lf 8855378520966094717072) (lf 132507057873101)) (node (node (lf 6641530511650192507012) (lf 1835013) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107974313) (lf 123709622395033) (lf 25233924200)) (node (node (lf 6241361941) (lf 14630920282) (lf 6241361941) (lf 6241361941)) (lf 125907571876035) (lf 15101321377) (lf 3162383)) (node (node (lf 6641602578041397330052) (lf 15436529766) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 58829979639883) (lf 66527500754985) (lf 3359043)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 125357748158536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7315497029) (lf 136904835915945)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 1531274456545656852) (lf 7449960551)) (node (node (lf 7896026202252887867526) (lf 12080021511) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8389107757) (lf 51133398294557) (lf 208915598639164)) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (lf 56630687883331) (lf 59930430971973) (lf 3244315))) (node (node (node (lf 1351813) (lf 3391835) (lf 1351813) (lf 1351813)) (node (lf 101716168335497) (lf 15034138710) (lf 101716168335497) (lf 101716168335497)) (lf 5302214727) (lf 61030211084363)) (node (node (lf 5570224147) (lf 3539325) (lf 5570224147) (lf 5570224147)) (lf 1080961229026295952) (lf 1540282755446259734) (lf 62129856946281)) (node (node (lf 119309428007063) (lf 15301927012) (lf 119309428007063) (lf 119309428007063)) (lf 4094042145) (lf 139103322218709) (lf 16913465584)) (node (node (lf 6644097059) (lf 119858042454056) (lf 6644097059) (lf 6644097059)) (lf 8486430125394151096454) (lf 129757741613220) (lf 3408169))) (node (node (node (lf 7379382255801213173892) (lf 3506533) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082649251) (lf 15705309290) (lf 102816082649251) (lf 102816082649251)) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 83418980732527781374738436) (lf 12080685108) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163456660) (lf 136904298930391) (lf 132507191877809)) (node (node (lf 102814874558611) (lf 12080783412) (lf 102814874558611) (lf 102814874558611)) (lf 46734412128323) (lf 123710025195679) (lf 3514795)) (node (node (lf 88255274414894044026257412) (lf 126455917625396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 110514274869385) (lf 127558852591782) (lf 3277107))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 136355548954736) (lf 7315234853) (lf 7315234853)) (lf 6107603027) (lf 130307900350637)) (node (node (lf 1237015) (lf 15435874309) (lf 1237015) (lf 1237015)) (lf 136901614297257) (lf 9150562459341049888920) (lf 16712016089)) (node (node (lf 10537361557) (lf 15302008932) (lf 10537361557) (lf 10537361557)) (lf 117111747322053) (lf 15101272273) (lf 3293455)) (node (node (lf 56627600613411) (lf 16912924796) (lf 56627600613411) (lf 56627600613411)) (lf 12175328519692063703115) (lf 62129454227497) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 136352864600136) (lf 26940786663433) (lf 26940786663433)) (lf 15906480331) (lf 132506789388457)) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (lf 1071953480082866342) (lf 120960776315076) (lf 13503521126143666995278)) (node (node (lf 13745439023113) (lf 1523719) (lf 13745439023113) (lf 13745439023113)) (lf 103916399665325) (lf 68725718556701) (lf 2072813)) (node (node (lf 123705863954589) (lf 125354526933016) (lf 123705863954589) (lf 123705863954589)) (lf 98531217821735768159698950) (lf 13134568226422340206660) (lf 3178785))) (node (node (node (lf 319495) (lf 3195229) (lf 319495) (lf 319495)) (node (lf 8560118009301034123428) (lf 131955757547606) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7449731143) (lf 13355929156955920744490)) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (lf 1378130076700524562) (lf 119311441649815) (lf 13577312605488510992464)) (node (node (lf 6789122479188201341064) (lf 15704580202) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 5033730115) (lf 9298167940976811344076) (lf 138555110064352)) (node (node (lf 11476983971) (lf 128654135607336) (lf 11476983971) (lf 11476983971)) (lf 44535120453701) (lf 61029808136231) (lf 3522857))) (node (node (node (lf 630801) (lf 3424615) (lf 630801) (lf 630801)) (node (lf 1053937981860438178) (lf 126459138850916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12396576851988690042896) (lf 62129722662957)) (node (node (lf 117108257235091) (lf 1523845) (lf 117108257235091) (lf 117108257235091)) (lf 103366241058964) (lf 136903762043033) (lf 16175145137)) (node (node (lf 837756402579759250) (lf 1523857) (lf 837756402579759250) (lf 837756402579759250)) (lf 55530505183301) (lf 122610245099679) (lf 3211529)) (node (node (lf 125905424130211) (lf 138550545711156) (lf 125905424130211) (lf 125905424130211)) (lf 8560262142083443769540) (lf 62129454243941) (lf 3473717))) (node (node (node (lf 647185) (lf 3408241) (lf 647185) (lf 647185)) (lf 11611234469) (lf 5839151171) (lf 139104127590605)) (node (node (lf 87421443301523) (lf 16107044869) (lf 87421443301523) (lf 87421443301523)) (lf 136901614280857) (lf 52232909905995) (lf 136904768684216)) (node (node (lf 12684894365) (lf 15704662122) (lf 12684894365) (lf 12684894365)) (lf 7822338331541218279556) (lf 6778806339) (lf 3227925)) (node (node (lf 100616656707747) (lf 14631256154) (lf 100616656707747) (lf 100616656707747)) (lf 981897982156300482) (lf 66528037642313) (lf 3211591)))) (node (node (node (node (lf 873787397950718084) (lf 3539285) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920940892388331929636) (lf 15034122324) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 15906480325) (lf 136905372803273)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (lf 7583703085) (lf 120960574849172) (lf 132507192058063)) (node (node (lf 1261021641035644936) (lf 14227767303) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100905971869) (lf 123709890978005) (lf 16980353213)) (node (node (lf 1008894837821505680) (lf 136349643374616) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 118211393167559) (lf 13134568226422339960868) (lf 3178789))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034107016) (lf 125358956118106) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14966989007) (lf 1941613)) (node (node (lf 29138736029715) (lf 1187845) (lf 29138736029715) (lf 29138736029715)) (lf 29140480991253) (lf 118761685827734) (lf 13577312605488242360368)) (node (node (lf 7969822190145161576584) (lf 16644104312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 97322144410151951708749891) (lf 1826911) (lf 3219847)) (node (node (lf 55528088969251) (lf 12215287860) (lf 55528088969251) (lf 55528088969251)) (lf 12101424440460528091144) (lf 13208364209916567142438) (lf 3309867))) (node (node (node (lf 630829) (lf 3359083) (lf 630829) (lf 630829)) (node (lf 1417261) (lf 138553766936676) (lf 1417261) (lf 1417261)) (lf 123709085556937) (lf 68726792429613)) (node (node (lf 99516339658901) (lf 14362001413) (lf 99516339658901) (lf 99516339658901)) (lf 12349530262) (lf 136903762026697) (lf 679987)) (node (node (lf 6241361947) (lf 14228267092) (lf 6241361947) (lf 6241361947)) (lf 97926681079912863791333380) (lf 1004422578034032798) (lf 3244301)) (node (node (lf 99517413531813) (lf 14362787926) (lf 99517413531813) (lf 99517413531813)) (lf 8560262142083443769480) (lf 66528037642343) (lf 3408193))) (node (node (node (lf 1695889) (lf 3506545) (lf 1695889) (lf 1695889)) (lf 12685025453) (lf 1744981) (lf 9298240007368015970476)) (node (node (lf 118208171548823) (lf 16912449541) (lf 118208171548823) (lf 118208171548823)) (lf 1116994424628740248) (lf 12765561280206010400794) (lf 1925339)) (node (node (lf 8117414157133615939732) (lf 16644186232) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8412670172896167501956) (lf 6913024035) (lf 3375385)) (node (node (lf 127005875314855) (lf 15704997994) (lf 127005875314855) (lf 127005875314855)) (lf 1679437) (lf 132506789404901) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p2463722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1a617c043038e2e3a616c2a1044930ae5c98890985317f43754c278b5225ba612c2a10d71308e34186d8984311b42434c1f813a02645e6c2ef179930763438722983717c457a8ac4983311b42444c178bd630563768aad0b31304e10285d2982308142e747e3963a0b1a3a8c7510fc52a0e541884a981f0bac1684c0d8bb21b92605c5f30dc930261ab8596980f19243864c0588e211cc54b4c038aea192c1ad8596980302ec16a4bff920622fc04780c1018e2a5a578caf10f052ff634185ca97f715d432085eb0b2d1f060c880c502391cf6450873c8ed31da403c47478f820fac3a3880c97f318e431a840507d52fde3248a8c97eb1a3c2dd4b3981922ce25f9c1ed0b752fc60ff82e48eb71d6c0304bef8b26122a5f6c30d17d71c3c5f4cb2b0dd12f9e542889497cb224c3a4c749114a2f4a5f1c46d17c303242444bdf8be22f761ac859697b717c41ac8af50b2d2f663a488a515191cee58785968e731cec39c4bd78716129a5eac89b162212225e9c30d0e1d2f4606482c2979f0d642cb884d090d21c603c86970ede21044384809913e2022191c34308260df2190c32300de0c825e6c1ff04792f2e20d84190b512f2635082030b992eb61d58bac978f10741bb4bc587522f142e584c30d421a7c084808c978b00741d485cb0b9e1a841044bc3978228342678a089783134c2728a2e977f10741be485f90be2efc4d485ef141d2efe2fd85ed1365217e42f8a5a977b1754017803111b217d45ddc5ad11d92ee6021812290bf28542fa89b88ea71c4c451875310be220c31984f70dc12ede1d085ca976b132c25f4bb383ee0b825d8c8b7175f2d04372480390fa200a5d6c69f0b952eae31f85a89753159c09f4ba786e612825d2c8f30c9223aa5d1cb0911251d3e40e86e70e9e226a5d0c1ed0b992e7e1b9849c95af2b5c2dc4b9d83da0b82410c7531042129a5cdcafd11452e6656884a6972f225c4124b959542129a5c9c8b310412e4601380230bc62e3e1508226971b214c4234b8b91de2bb44754b8983c6185c2d54b878af6177c5c2c38b0b712e0e0f186170cca16aa5aac42b16a9210e421877180f21d1c3b84b8196e61c8a5bfc6df09152df61a083ae96f71a543914b7985d61bda5bbc67300e92dd644e82230f6f1d443db47b1912e1ec25b9cafd108d2d665b6870e96af2c3c562432b86562d5c5ac88fa96e318fc3864aed8052009c5764b6f86e616a25abc32b11a203bc59b8b5711992db654187d496af2d5c1868b6b91aa1bf447f4ad795ae216a5b4ca8310312d9e3448b658ae616e25b1c5730b792d862b986890bae16ea5afc1ff0b992d7642487ae96b70e8c2e54b59804a008c5a64b1383fe2c4a5abc027004a008c09182c70fa61e0254eca9d11612d56216872296a71e1c3a7889b0dd11f4e45387d296a32cfc3914b4f8a9612f2424c8a710912d3637481231697226c5a4c8450f0d2d1e1d184c0968b1a3c2e04b4386de125a5a0c74b11292cfe57f8a7e8f17227c3c54b278c4a2c1a3c6c8a10f192b8e32985d715851d3634687228657234457180ef065a0cac013802500461d3437488fb166e233416387d30e921ebc10e88c90f670bbc16f474d804e0094011889311321d243a687d30f660b1c10e8b2711992cf6014802516712cee1ba8074967311b42454b3785d60b7a59ac74d0f652c9e59388c896670da424b4b318cf201d2597c53f0e452cb63878b2b91262ca645388a4964f0b9c16f4b2589921bda591c1ff05c12c86014802515952b5656a822295d32ba43d94b1f8aae130a58dc8910dd11f6e3a887da902f2c6c40b4b1d8fa62c6e3a48b1991261ba258bcaff0dd12c563758893114e1f4c1624b1385ce0b82588c74f10392c3e245884d909a21f440d4b0d903a2c2e42287d89613229c40b4b0785ea1bda582caa50fad2c0e2bd868f0b712c061c084c295ff224457ec8b311612bee2dc8af990a6224257bc59b15eb2ab43754af3912a2bc644b887895df0e242dc4aed8ae6166a575c80315d321f444c4ae783da0b92572c88f0f512b8e0f680ef05ca2342570c4a7086e1c8a39fc73f0f1a051a56fc027004a0b12564c3a315912b5656a87b295bb0dcc1f04adb87862b6640287b495af0f0c402c74f10092b563a688990dd92b4e1c884a7087216e2568c825112e22da567c3a30b9d1fe644787f8959b0e042e74acb88de122a564c4c7097d2aae55587d2958f00a401183c308520f1a429c8b310a52b161ac859a958715cc2cc4ac1899212f255fc5ad0b56107c33a8074957b16b42d5841f06ed2aee2ba86410c692ae62ba86490c652ade2ba8649151a18cc55ac8a3156722cc42f4ab18aea18e2557c85311661eb2556c8491557229c4494aa9932a03244e5485990fa2162553c0bb09112a963a6884c95470d642434aa1953a208254fc749102e122254ec75310292a6e2d785a90c36079a54ac00b03922a523b4c7690ebb018439f875c95331cec06187398e72002a54bc00b152b018439c889f0eb52a4e2f58598952320843a988910dc92a3e3298a8d861a1c32545c3a309752a2600580790e7a22843b44a878ed201e2542c70b15071d2c4544a81820212fa53fc5df0dcd29f60ff85ce94f717ac3734a7981c6127253bca230bbe289a53aca7514ba29942eb8a6e94eb29d452b85df14b529d62ec85eb14c5) (ReplayFast.packedGroup 6 0x186c37b4d2384ea0ab2690c66d0b55347e03983269a3b0edc35b4d1b80960f7a43ec3410b9d219643e88649a3308ac1ed4d1797d2301a68ac04b02812b360f68acc9a27224457e8c1c8fab225c3ea4d118a862872430c8a710c1092612482969a1f0dc42d84d0d8dd22294449466988ea286a333c6670cd201d2685c1670e1d1d9e3b380789a1309ec12b4c4f8716313a683c3c5078e0cd41b04d05862a1c3a681c0c5062a0b0a3b1c06110821d8a680c54319ff11d42534cfd8c7e16ba67dc6430e1933e6594882299ef0e0425d4cdb99b61ada67acc1d173631da39ec73d00151fc644787f099e702ec16147ef91421fba678c0b502de03aa677c3810b9533b663386b899d7012c1f04ce997361c32673c70104ad229645388a50e19339620b867e99c71a3c3914ce195f21b9266fc4751439337635c8cdb8e1a3366594887699af0dc42d44b778c7e1b0233ec67516ed19ee33d80730cf91fd644f87f499ab07fc16e4cd38bde3092668c20505c9333e2f2838b0dca30ac2574ccd823e26c40218a0c99970eb421e844b0db133261828701198f0a4c12b4cc58a6a14cc03a4cc38bb21b9c57c85bc99830b54168817901d12af655e80310b592f3e2b98bce910b22143704cbf83ae16aa65ec02d0062127265dc46f154532e6264849a996f15cc2ba8a608ecf227c3b34cb586860fe25c6c5b9171a165a61ac6e1186a129a659c02d0062127a658cbe90e1532be03c80f30eda21bc3be4cad890e21342cd4cab8c921c2a654c2a10d812a162cb884b950a212a40cc8971032121a651c6531945329644b881899470d6464ec48719372a1440c4c91912e212a3c1c8970f0530ce61988b8991f0c340648bd31152225c40c87d505861b7c2444801912e200263cc4c7151531960338c5d8e06255a619c8590b712b7600d83a90216130a482c5730ca62f72458c6ff12ed21ee1ac848e8ed722c44b9406780c6019c3b587190a791dae648876a90af0e2c412c4a70b721e1e42c88268ed7018c033853b0ed6259c2848787104a215c4bf482592de1cac412897b12c617b42eb8c6490af1e1c2ea809f191e259c4c1876b12de026428485f117ce17644ad897b12e60f7c1c083a312c6150c23a87a90e16328c45447a9813e027431f86490db21a644bb478780c6019c29d896713061dac4b785090f52258c412878712fd20964c1896f0e5625ec329854319521c2a3d4cc33191e018c033853b13061dac4b785090f5225fc3958ac112f612ec32983810e1622a4455889710fa212c42b887b10ca2d9c4b9882512ad230e0fc85cc91631a242dc482592de230c482806718860ea41bc849d0166007c38089770aea1a1c55d85990d7209040dd82a10372254c0ff894a8f531dac4b789830a121e1e3738893114e2294385864919391dae647871900c6019c29d853d12ce260c4128c330a121dac4bf87a912e622c43c38c5d129d1e1e2848c330f0d22c62ea85e519351e1e3d4897312fe260c482807f097612f4077872f0f0e0ebc30a8adc8f0f0d041cd849d12b602ec07185e5128e1b9c449889b114e211445287870e16047c31f804318f216a23d4c97f130612ec25e83a30752256c5f6894f0f5217fc39747a9930625fc03e8065118624143d4894b0bfa1b9c44988a7114a1c2c38789570c7e0c1c38085ab03ba007c12b80b706091ea604e809903c608fc17389528ed71cac56084bb070225ec4ab876b18ee32923b5c8a3116622c44bd8903011e254c65589730d121c8c2a280790ed6223c3d48ca50d1222ac43e88651152225c42b86430af62d1431a85b90356178c0f84cab80fa01fc30086f70e020b6c35585cc993f18042e6482592ce258c03180670e3214ec2a1882512fe1cac4bd8c9f1953228c45988b1194f307464e4c9f80c6019c38c853b104a25fc395897b1306142463b8c9d994a255a412cb171049225644b88950dd1209603180670e32323c29e896712c611d42a18c9d12b61c8c3418957194e225c4128895193d329e38c898312ce258c23a85430a1220c445484fb0e1618bc652c70112ed327604f809906e632741ec872307022e62651c897104a129a650cc8912e5327e37284a70baa17941c085cb12e5327656e86030c2a25cc344897a9937256c56ec09f01322b7264cc8b90d7e325e43e887a992b17dc649c6e51746121a1ddc3bb044d3246297896a991f15a44b54c8d83c62c2e30285ac903b207458582c2991719046424c898d120e2c643cb990e4532162ba859899071dac03c4c81871612b263fcc7718fb2cac3724c7b8bfe16a263cc617129531de321870a956b2ad431a4c7586da16a42e1834696b32d641604c738c7e16aa638c0ef095531be183870e98db17543724be794f6194c5f34c6b90a6228a634c8af0fb60b02633c8b1116621d2632c9731886256a631c0e3028131865cd870e98bf2e6c3914c5d97ca1b9a62dcbe70dcd31665d8872298af1edc1134c55813602640808c5385e204fa628c685189f15ec2dc4bb582022ed217ec2fd01c60c02626c3490939312e0e38ac298931a0c391474b90ae1d2c45b8722988f084c35c4c458c7e165a621c09f013231061d1860d09a60f7a61fc4d30ded30f606482c4987722dc61cc89710ad30de0648bd50dd530d641188a711092a862538aa1090d30ce2b0896a972b2e5460c4c31838e)) (q (ReplayFast.packedGroup 6 0x1c326e4c0a308f212aa6e3c68f14c9008e01280230656047a6e2c3730b61370e1b984969b8306f454b4dbf86da125a6dec4d71ac936ee23980c309112b862a38ae09b7310dc2534b998a8e2e645bd4db786b61da26dac57513a136ce4e98689139d36c64e8868713a536be06381229b5b18245ad4dab818e03043ad834f0e7936a62bc85770e79369e5268da58d1e293a6d1ca510d0e293a6d0c47108e61cf212ac1b704a9367e06580c30eb61d7c39c875903de011c1114d9d8202366a2aacd99040a130c2aa8d869b3713541d184be9b3308141d58d869b2f024404a82269b2b0d642fa84870db62b126c9c6e911262c245ea848f1ae20d6c3ad434f88e20d3c2434d9186b2167a6c7ca5b0d0e29626c6c46d0955362e23687cc9b13032c1614d87802e004c01f4d858c6a101431c4d5d8b5a16a40d98d5c9b0719946bf4d8180860f1a6bfc5ff0b5535f62ba864b0c6935ee0e3859e97ab2f543744d798a1634fa6bbc6990b9535d616284838db6120c2cd4d73960a0b126b8c47108e61ce26b7c47d0e8135b6331806110d935ae4b889310ed135a62fe8a0e9acf132c6b2c1010979358e0f78a889ac31a3c62c4d5f8b5a16a46aec28503cd11965e584649ab7040416f4d5983860b026abc227044a068c0f94d5585421afa6a9c8090eb5208641088909aa30d240dd85ac9a9f082400e81b31579353656887229a9715ec3478829116a1c8a6a4c44b0759351e30085ca9a8b0db41a34d4381de0b7a3bbc7770ebd259e4b38017002600543ee400b86be002c3f94d419a7a051a69fc35b090d34f63c68a869a7711d42554d39947a150c5174d37887e11241ef4d359656301a699c9e90c922792698c043044d34be33e807506ea16ba696c293052a06e2695c6090b9534a6020803d097d2fd62bd8bf49a4f27ac60e89e898ab1a143194b67996e250e3248596927f15d42cb4933926629a43248a5a8ab700bc01682d48ab3156c04485589277062c08649378bde17e452e403b813200ea499c6430ca62962497c49d02f6125a494c10705bd243600c890c924b2db4386492180e2055a48ec041007e174a450c1b5114124662fc86e6922b261c17889be922327941788996921b0374484c2d505a60a0c0f4490189be239630686f69167137c453c6190ded228613b81e6913f071456148978bae2d9a00fc8f9003d223e470888e911b2374446488b91a6222a444c9011111221e47e8886910b23d4442488391b2220a437c8cf10dd219e4638866908b23c4422484191da210241bc8cb106d20ce46b88328fbb23943ee408d8516315201dc02b00750136015804c809f00ac02740478122011a022c091008901260488048808f00cc023404580660112024c0330091005e00b808c802b005404640138026023200fc93b003d223e492801e911b248400f488b922a007a444c943003d221e49f801e910b24dc00f4883923a007a437c911003d219e484801e908b24cc00f4841925e007a41bc90d003d20ce48c801e8fbb24a400f40838106007a040c081003d0106020801e807f00fc00f4085810a007a01ec03d003d01863ee806080171f74005479d8fba1e7203cc84100f11d8643787608e8b21bc3a2474390de1d0a3b6c88f0ed91d0644787408f47223c3d1477b911e1dea3bbc88f0eed1d6644787588edf22843b7482f9142219a416c8a1106d202e450880a8f7722843dd47a191421e823bac8a10ee91ee644f87b88f9b225c3e64829914e221219fc8a7067d1fae453882e8f9722cc3e5479391661e4a3f2c8b3105909ce3f2827282d71f940b547898fca1e223cac8450f291d9642287648fd3211441947e7908a20a2370c88d0dc11f3e44586e08f9b221c37047cb91061b823e1c8890dc10cfe3f4833e8f2b1fac19f47938fce0cfa15bc7cf056d1dbe3e582b68edb1f3415b42738f8609ca0b5c79502d51d963c9816a80f31dbc03c47618eda01e2030c76500c11d7e3af80608e8b1d84030400b8e8a002a3a1c74300151d063a0800a971b15cc5c64bcf8bb62f3a5e2c0171789332e0208cca920b17844824add802e2b72661c57319852e1e3428b86968b15ec5a24c4b8bba312a151c0950545064e0498192819f009406740d1804a03420e7c027039d072e01381ca83a3009c0e841cd804e073207ac03501e903ce01a80f283e300dc0f841f3806e07ca1c9c03907250e5e01c8396872b00e41ca435f80520d7a1aec02906b90d86014836088af025c22b40478046011a022c0230089116604b84588093008c02440cd804a0332691c619187d315604e8d22983f135c62a4b7d80822df25e3c031178d2efe3078c1e876700c45df43b180820eca1d6c04107590ebe02083b086f701041d7405180620dea01dc03b00a111ae04f846a88cb027c2324469813e11a2233c09f08cd039e01680e681d300b407440eb805a03aa155c09d05550abe04e82ae85630274158419d81360672026c03b0099068604d81a0809f00ec027426184c2090a085c03d0215043601e810c822300f4088410f807a043a104c03f0411044e01e811286ef00c41bb40ed805a03b2156c09d0559067e04d819e841b00fc106420f807e083a105c03f04150df6018837c86f300c41bc437f80620dfa0f5c02f03d507a601781e883cf00bc0f34cf1805a33c265ac41319690c8e01883229a4b) (q (ReplayFast.packedGroup 6 0x30ac2564f0f806200ac23184cd07c11f3e018802f0c2e16c2370c7cf0dc220a458887db1126122c16285930dd53c36018802d1ddd3c2e584846f091616344144e3b801a0044007888d09ba38ea784c011001e003444684db1c753c1e28a870a9e0b0cdc1f54bbb8baa00c401785eb17753c0e024811e9e031b9c77fc7cb11213bf61838d0c9df7101c2048c209df305a40b28c189cc7151c7314ef798fa1c3275bc031005e3ada636c89318d93bd64448ef38e5223a2778c1c906120b02777c529093d162659485890e153bb624282c49dd71a646d64589961220a42c484869dd31ba44434ee7874623c2772c5f3038e3052771c5cf0d420822770c141027a03fc0cf4edf8aee15e439c4edd9d82222276dc06b005600bc76cc23b047e0a341564e4986b22b1416286db1c913b5e40e848e9dab0a8410f4ed38baa0044007800d0e56007c1348653151a23c4454860f1da33a6c41b4ecf861a3b361508ecb8d123372764c6db091520ae415811e9d8f1bbc2b84925924a0b0a762c8a90e193b0e26d8cbc9d831c9c4744ebf8716314235ac6b5044d37d6018802b00da0f746fa83e09d7b189437b4ebb81963ae61ad8353152d3ade31f86530b5e23b275ac7cb11453ace2bd8824830b06140cf4eb1898a126a642c1c919093abe337866d00e93ab617b8eab81c60b4a754c30705ad1e1e25687870b793a9e30f83e0863f0e3c1c88a88863b0c7418f80749d4b118c1ef43b186820ec2751c6b715e61b9a750c1ab04853a7e0f185aa9d3b0a842fc86be9d370c340e38e92885b17bc32982a1116a22e45948c97085a1b0274cc5ef0aea1a1c2cb8e9799a6212443b4e9586220644198442d8ca61c3418783110e163a542048427085210b42158dcd0eb6334c23a878b10f221dc5cb87eb0a02051c05584b09d2b1c343858311061e10247194e9399221f542cc8e918dba0b02747c40106b91f0e3e185969d1b15e415987cc952b070454a4c4783da0b72576c3130cbe1c32482c579056620a2134c6530ae6175c34482690b72215461c8b2910f21c3419486b884d31a2448287230bae15cc329803904d210d4623887910ee324461c8b4116522b0c2cb8aed16c21c2c386833503da10340b4826d1a3a3a3c3fb8393094a3a32747c40d03da068c5a087ef0e7a0d742398e8d8dca1f344be82bb12a22534745c2eb05b9347601c8e8a988f1a244828723086a09a401c85d70ae6194c59886b70ece203c6238597154a22ac385840908ad311e21a840708ad241634485d70ae6194c45b88b51172324461c8b29192e2b0c2cb8aed16c2311c385870d166209b40d1840d02d21d8c3d28a8d039509a634485d70ae6194c1348723116e22e46488c971a3a165a134c38b0d12241434485d70ca63a3435c826915da2a9445583290e193a3601c85d70ae6194c43c887719222ca4561859715da1c2c386826d06ae05a4745c75d1d0d24162eb85730ca62cc44b4896110f221dc6488b290b2e2414385834912ba1424262849684d300e434485d70ae6194c35b86b908aa0edc2cb8aa511561c2c3868e8702d209a43ae4b0d85862c342444e89830e042a743c435150d3a160ff82ef04753a0e05f82b505853a0618687d519220b1c16080c5017e1b7415985990b36197432f834d152d2cee24d849d02fa2cea707c36f1c1d39fe00a8017007939f62a28b7a9cf715445be4e798d32173273bc02d0062128273ac4bf08922df2739c37518f539c604b8091078e2562737c5450e4539b62a18a309cd711bc27e4e698166039a733c729149139962a189ac963b032458e4aab95560b0a731c68d190f0e1c6434e618bd626ca72fc5f70dc93976064811e90571e244154e5b8ca61ada72cc8a30fca13ea1e0cad90781395e044810c9cab122c729cb110f9d394623689aa9c9f0f34726c34106f1392e28f849a991717bc645484390861522645c1c719153926586848a9c8f1c8c60e868914c1391640784569c87154c2a88d868f872a943e14e41806600dc49681c704452cc604b80950d7d19de33b8b309c7f365c0e3896c9c7b19ac01780310b5d38ee016803111ba14bc2504e398a5e126a71bc039006a12b271ac57b105138ce22b806110252a6654c875a9c630d6c32a8d7a9c5f15d4716c6410b2d38ae26c851f1b852a2e2668a8a9c53181c37b4e278e0e1cca712c65b0e19311e5b08653188e2b0a711c6510e19388630085aa9c3f13546b24e1d8afe07bc2dd4e1b892e38661a1841306f1385e3018b6e9c2b184c3994e1387160ef2703c46f090d0e0e1c18e069c2302ec24f4e0f898e125a706c4570d79382e27588a69c1316ac2d7861906ed30ce34a838918662dea703c477094d381614e865b0d71380e2ea86f69c03180437b4dff8cbe1d726fec46d094d37ee3068b5a9bf3040c16f48e589d62392629c10109ae314a6fbc4d3151537d621e84689be7137c6e14df188860fe26f7c6650b5137b62ff86710b5537ae535857514b937a622a86450d6d379e02183c29bcb062405c4dd38bfa010c6e94de3840e174a6f0c0ef023d377e10082dc9bbb05bc05a80e69bb7180c5ad4dd98af215dc2088a969baf03245ea4dd5837a0b126e9cb55086e0f126e8c65f113d373e2b985dd0b35373628c874510752c7658e82c28eef1ba449e40f38eee033a057c4af094e02bc0794dcb9506) (ReplayFast.packedGroup 6 0x3432488331eb71c044424f5582120b9279ac0f1063d031618a80c5058d3c3e2a38b7a9de709a400f4ee78a1a324a255c47509553b6e0e38e490dba2b1271ec45105321b625cec34d0aee166a54cc8bd00420ad41598738859f00b401782cf11b22a6471e455b8df222221a7cf5507b90b3e008800f001a156c443834f059e007c76d883700da23b42f586ed1132325c42c8ef307022e7444b8ee7111d3bce018802b07b6114474e86830d12172c4784b9d9e6a23742368011001e00342ad8887059e007c03688ed0bd61bb44488b931eca234a167c34f005a0044007800d005e3bcc167886f173a223c54c88831e1e23a254cc34f0022003c006855b110e3cd446e806d11da234c015802f0be20d64376889310922c243e98a99119608ec0ff88450ae62f7c56281c103923c9c0648f5b118d2e76779800f001a0044017802d059e21bc1a7855b110e01b44768f3511ba234c015846d0dd2224c448884916121f4c5c98f6111b217c454c88cb047607fc422838b17393d8679a88dd0022003c006855b110e1ba44488b9308da0d3c4698f611ecb0e046a184ac9ec300c401583db1e37118c4744b9d80da23b446984ad198603bc5ce4e1380da23b4228846311b20d647094ef39de600b4017806b00d20b541934ed196aa11621a7c02d005e38f4008800f001a156c44385d50dda22644018b3511261f4c584884900da23b479a88dd117a008476888f91e36232c311860b11b221141ac85730b2e2b1413781c11e4e030c06480cb1ec2102c208834f078e1ce47b1c75500893d8646088bd00421d743ad87570e7201141c283c29e4f1f4c58488c1117a0084245848f0dbe35c42088d890eb53c6e2ea806d11da230445e8011001e008400681c71532220c30488451896373c1ad83531da60ad415987390e82367c163830906161d7a6cfc06d11da0d4c1ad81c7118222f401080c91e36367c13582269da701b447681c7118222f401082c51ab203246cf4a9980da23b40e388c1117a00841ac8ac51b2a35ec36d86dd0af215dc208848b1b12356454c4ed18022003c006855b110e17543768899166a01b447688d31da220dc0e382a1188e087a768c011001e00342ad88870baa1bb444c885911a63b4442282dd00da23b40f68b609da33354469455b8022003c00688e91e4e23a4007800d0022156c437806d11da1cac769801f1db63b442f788369da301b44768011001e00341348653151e23c44548ec11da13d7e45c87229e6b3cd4474800f001a00442ad886f08fe01b44768f0909b6222476986f69e6b003c00680110ab621bc44388e91e6a3ccc284852f17da222279ac011001a003c7af88890022003c00688870dd2224c594800f001a00442ad886f1e6a2f4a7afc011001e003444388e10dd222445c988d31e1a1f747aec47505be03bc255c54309553d6e03688ed0bb615cc46982df05ba03bc08081ed11c211b41c587869e3b13941ee4ec191a600ac0178e858c1e3a1275bc46d095938f616a88ce977704042688b4e8fbf2fa4546406d8fbe01b476088fc8fbf003c006801100da23f45dd886f111238f400f87df1d6e175430d8601106e3b3c4224e3d80da23f4018802f0c2616b26c2c68519fb0a841868cdc9777234c016802f05d60b52585c6f105b91f7e018802f0b591ef63868b290fbd01b6018802f0f7a23c42d785ad0bfe235c035806d0e021bf433f47bd806200bc67e8011001e00343de88371e3a1b9c44c8c9711262ca45dd801f05422c2c35c8685110a38f4386888896170044007800d0f7a20dc5dd801f05423c74016802f060e0b5c437830d1232222444c8e3d192e2c2a5ddc011001e003478e8031005a00bc2d7863f0ce22224373889316521c34546830705ae233a585c8f50d0a1ae23e7c2e705a91ef6008800d001e2c2c422802d005e1ba444988991122218442c87bd060e0b5c437830d06120c2c4448e3d11ea15ec3e7801f17761a146c285ba8f9f19c43e74d8580220034007884511ea15ec57e88c1004216e47ad8009035a06ac31a8d850c721f2c31f875b085e1f3c404801f07d613dc7234f5b84223d6c3d381f09eb7230401087bb0eba3a846c247bd806200bc67e87bc9eb306b40d182c08f7b1ba444c8859192e224c4308011001a003c585884504223d6400f8bbb1a1a222471e88f50d0a15ec35c86350b760a7c0d581f115ca1ef47504b0b806200bc5854f598022003c00687cf0ce234344444f578bfe16b27aac4cd11d13d4e1e38f51878610a422c4efd9dfa0b5a7a7c34b152d3b261ac8ec917bd0c6e016802f06360b5a7a6cea90e1d3d2e46088bd004216f42dd8437150e1d741ad8dcf0b2e06fc2088da1090d3d26286870e9e8f11bc28684889ab30c246ac4f4583fa17427a1c4cb09393d0639288f89e7f2f4c4444f3d886a16e26e0c1c31b8136261858d889e77151c1c384a69bb3230445e80211842167c6ec859a9e73060c0894f378c1e1bda79ac50919653cce018802d098a1262798c46f17a93cbe1868b1c9e5b147c24f4f2b899232f240ec0c9103a2f8a794c011001e00341868f278e4e2222792c0c91e470b0c3ea88a917a539260e385f51c913c863438aba9e3f1a4c3b34f1d806200bc2ea85ac9e371fb43aa804701920d7278cc65d1af63c5e206870a9e2b02940a34e2586263892789c6e91e23)))) (q (q (ReplayFast.packedGroup 6 0x219e03688ed1182008458487d3058a0b1c36f830b09161f661ad8f64869f045c47882cf11a60044007800d11960bbc44386cf1126226c5a4834e8d9f0044007800d11a60b3c1778ee8869f232c064806d11da00c40158011001e003458487d315320b146c481c10d9e0d6c1ac835311062b4c308888f07460d3a367cb091092234c0ff806d11da00c40158011001e0034017848b1e4e1b6c236859717be223c2ea85eb11060e8c11c83db11f21b3c2e84117859e01b447688d30022003c006811704220bbc17682e7110e219c4378c0d1126226c58487d316921f6446e80c911fa2a64162800d0022003c46982cf022e0b9c43782ef110e0bb443387d911ba01b44768211181a224c584889b16921f4c06488fd1532362479788490bb215cc46088bd004207046c98cb31e4e165a659c06d11da2304010835b0e8a20ec785851a9533032403688ed1182008436f848b06b60d641a98a990eaa1d6c024819102452b4e46088bd00421d6c3ae87390eae03c478148fd8612072416347d991d201b44768011001e003446982cf022e0bbc4438c0d11222e4c44c885911261f4c59485d905ce21bc1768867042215cc46088bd004208547998e7711c2136446c838b198616dc3ee8f0d11120c347418f5903e21e9c3d5873d08ee2b4c03c45b788ea150c5eb42158022003c00685090a5e3cfa08bc8e9059e01b44768011001e003408b87dd042a22347618887181a224c59485b710de0c0c71d84dd111239dc3cac50917a516de008800f001a00c4016802f05ae127c18385090a5e1c3c444421580da23b4008800f001a20dc2ee82cf11a616dc10a8851154a1f6c44c86ed11fa0bac178886f10ce071c0648edc8b6f01b447685dd059e234c008800f001a1ebc59a88990dda23f417582f110de219c0648f28842b01b447687d911c211d4008800f001a20dc2ee8573059e234c46088bd00421e5443385b7038e07140df88cf05d6221c60688931132224444d8b0910b22e4c5a48ad3042a330c6598c190a1e142c3b44cb3918222f401080c1063d085603688ed037e071446088bd0042085454387671ed6031c6d5850b0eb916de008800d001e1e54433806d11da1f644708475106e17742b982cf11a6230445e80211b9e2b141a98883196623f417584e510de3d6c064845108c63ca400f882310aa21dc1508ad3043e1afc6b185b701e212b2659c06d11da0044007800d106e373c1a9835b0bba15cc3ca88670fb2238423a88c1117a0084606889311322244584885917262b4c6cf8f6d19663064543850f0eb9367e3ec88e100da23b46068891172611d4008800f001a20dc2ee85731132216456988c1117a00846b180f1095532ce06080c7044636dc10f479580da23b4008800f001a20dc2ee8573059e234c17882e9110e21bc6068ee5038e224c6e78ac50fa63b4a08bc06d11da0044007800d106e17742b982cf11a632cc46e811705e20ba4443886f181a3b940e38893113221243e98f29166a373c5628d9e822f1f64470846d00da23b42798011001e003441b85dd0ae60b3c46988671c260bac4438c0d11262264448884916122cd442c8b9315a61e546ff8dd901e23cd40df8223043e045c1508db7183223e428b8efc9bb301b44768011001e003441b85dd059e234c70982eb110e303444c8b3509e6219c6ff8f6d0fb223842b988590f2a11b44488b9315a6226c5a48893161221246ec81911e953db614d81c5043d37663ec88e100da23b4008800f001a20dc2ee88c1117a008408e8121018e03046db821f037e0c7a6dbc06d11da230445e8021053608646db8dd89bff1e543ec88e108da01b44768011001e003441b85dd0ae6303444c885911222e4c569889b16922cd44498b09109207bc79a846d00da23b42ee88c1117a0084543831f105a030460c848b1ed604741ad82150322146c6ff8ac29e6b230445e80211e691e563ec88e108da01b44768011001e003441b85dd0ae6303444c885911222e4c56988931092226c46088bd004212b466185b901e2358c54383530f2a202c2cb84050c5e0fba7b5c06d11da11b424583530bba15cc46088bd0042047c09180f10322358c11181c51e95384e008800d001e219c3ec88e1106e0b3c03688ed10de0c0c0648f290ffe3dac44184e51c253dae2ee838b1ed30d646f34e138022003c006883710de219c0648f2910ee1ffc16783030fb2238403688ed0bba384c00f82a11eb611447b0c6890d7d3d6e018802b0de20f82709c0310056384c7534cb38a3e32ca769cf291b3f103c1a98d9f15323b4a573cae70b753ca603688ed038e21243e98c4b1b9e0b1c162827106163d9a3ecc7d90e06235a3ecc7d911ad3bf639488889dbb3ca41634b058622144c38747d9801a004400782cf11a600b401787d9160a233c175831b110e3bf44444b058022003c006883700da23b47b08b0518951f660068011001e1f7403688ed106e177416788d31eb621bc7b087d90fa62c4444986ed11fa0bc4795886711ba03247a38edc9eb70034008800f00da23b418d88890c923d6a7b0c011001e003441b82cf00da23b446982b9038e3d841788f2b10ce237406482c7061a1bf44444f6780da23b44608021081e3d961a98a990eb53d8603688ed0022003c00688870ae621bc41b8ee51ec2222437e88d69ec301b44768011001e) (q (ReplayFast.packedGroup 6 0x258c6328ef512fe133c2b8872b0a7e152c4bd89670a1a11bc621896f08de1434786894f1e4e175430c86010c36256c4b9894b0d121c8c45b88b9194a30e464b8f47090e3874702835506962ffa793c6f705d6254a78dc8b7116a32945948bab090d3c3628680c91e172f4c77ecb691e8d310e6a089830e5625ec6ea89731886328c4ad4ef5928e3bd44b789631a82260c481808f00fa01ec03f8efd0a7e152c4b3850d08de3c0e3748bd51126224457e891d0e453bf663289631a82260c04f809b00fa01ec03f8571099a256c2f883590dda224c4248b0916523bf478189671e1314347034f039a82260c32488b09dfb0d642f88bdf1d921c34385859f0aee15e428a826d17fd3bd64a38c6512c635044c18903013e026c047807d00f622fc03f8ef5099a15c429f854b12ce143423786e917aa224c44880c716122ca43f58afd090e3d2438584fb0e46100477e4ef592b6251c03d807d00fe3bd462e8d41130611bc28686e917aa224c44c889101922c245948b35129e121c7a4870b06920d541a582710b5216bc5ff85d50376078c4a58043044606bc0d687ca9dfb09c421987689deb18fc6a0898300fa01ec03f86e91126255c594870b0a1a3ba638189669dbb10ac21c86b69da7181453e4ec385420cc2760c09f013615c42a58cb312c53abe3918f1f0eb539fe3208c149cef0b54059883696ff2c740648b7e9c930b9411882de970f33845c34e438c92166271dcaf90dd1384e288870a9a171f4c59483151a160b1a6ffc46f0a1a224c4488b290fd62bf43858df589f618bc3914a858ca62a1264ec64319393766286870a9bab1c9c1348982957f17b455f4db790ee2ca463b4dab81762f526cfc63f0fbd36661598dd49b272bf43a64d878e860ada6b7c3490b51350637e89569a5f050409f80b302252eae1a48bab0e15317662e89669a53027c04d853f0ae225aa662c817090d32ce659896a9983038c24d4cbd8b361b741624cb398ca128c04f809b00f601fc2b88c5d0abd0ec61ef83b107c130be3208632981305ec5e38bdd803603a259dc2d505a205e459d4bbd85a22e8e18b831900e92e8616a82d10b5616b40bc841f16770a1c03a4b0f8c1e2c1a569c2f505ee013255fc64117b92a6e2648496953310840be807488f711ec6b74a978a0e1c0c0c0816d02ad2a5634f8551089d24763f584fb1cd610cc052815d1a81057e28084fb02be350247ccc910faa3a442cd48f5898a12ea478c60b11db07f42e648e98cba3022470c51f1d61237601480270b3d23662e685cb073a081402048d780c221b433048d38b163a42467ca7b155a2fea18ec29f0ed10036006831c9197003472148c7801a39fa33bc00d0ced23060068eae911f003459d488d801a3662443c00d1b0d15560068554910b00346974083801a020a040c00d010100f6006803c810b0034042403f801a00fa441c00d1a510106006804090df003448e4867801a331233ec00d0cf9199e0068666906f003466047dd801a2afa3ecc00d153501d600680748e2b150c39146cf8aea3c022adc41307ed120e13f82ac869f05c40ab431b8d06174a167c42b150d0856186871480db0d6c1a98a9480d3118c30483da805f07140df8a96805b070415982c4803f2e8c245401188da003e06488bc801b01b447688d30022003c00682cf003e231c17882e905da221c4378837038e17cc3768893005a23d42ba8ee50c921934444802f1c7623a2017c84900da23b42cd88670906032c7b38828805b0034008800f0e0220ca00fc01f119e00b418d88d6805b007c467802d005e3aa40344117902201ae0218f511b0101a6008800f001a222416788d3003e233c175888700da23b417388370be61bb44498b29180e22140358069005a00bc16b8701064900ae32f8021861e1c3200fc00d0022003c010888d022a045c478802b111208543d88b411dd20034008800f111a01b44768ec11e1220dc392801f0bde30bc44184df0c1a37d210ac215001a00440078021111a0454015855a842b23d445b88a9001a00440078021111a045401588891e1a1f74016834f003e23a410a8eb111c20f462a18c1c869f0034008800f0042223408a8ef500570ae408b88f1059e00ac1a788a915190d3e167811711e20ae40158011001e00345a08ee900da23b4008800f001a3b0441b8e9b177a137c65e402b80da23b44698011001e003431f86530c9223e44428699005600c63058b5e80571a64469806b00220c0c79586071aee173410382ab0db2332c1e88cbc8043032403688ed0572045408b88f1059e00c40158011001e003401088fd0fae1f4c64b8b3511261b3c41b8303111e22f4474888309ca18341f0845108c6232c00f4021819201b447682b9022a0b3c4608011001e0084006834f0422071c18188d91036207c55287db058a0b1c36e830b061a22243ec806d11da166c2f78f4091b3045c47880c9069e0b3c15c811504220c0c44788dd091522f62fa8359161e3b6a447c06d11da071c008800f001a1b7c23682c5111e1f5c45e8aa51c92236246ec34f059e0ae408a821106061bcc064806d11da0d3c0e3811711e20b3c15c811504220c0c008800d001e0d64441860d10ce21dc3d7803100560f8422888cb1e3623e2465c06d11da071c08b88f1054217bc35f821f0d062e8245ec60d006200ac1d184d307b9) (ReplayFast.packedGroup 6 0x13a03ac06300e93ebe2368eff0dd13eb6304869f074217427d5c5730bb2165a7d4c6650c7914de2b085368a4f018c295852700e93e9e0bb8eaa9c8715d47214fa585da356a7d1c28505ad3e8639e875d056635627cfc06310ce19fa7cec06303c63a7c2d6841f16752e8e0318ba29f3705f41924f99850e0a1416c47758eea1e627cbc4bd1f2b02cc0854f93852a08227c8c49b093e13641bc4f8f80c614b429880749067018c00a8013002e20ca7c6c06306e6370c2d485ad125e108414280749f17110c1a283f6959f18445674f89820e0b927c3c1d71a593cce0c38f329f0b1b4c2b84a958756117454a4f8382ea06727c0c64313a13dfe2ff85cc9efb17c41ac83bc9ef7180c2e64f7982ea15c27bbc5d9139d3dd61cf84ba9ee71a3c4e8435788aa0d5c1de4f718f46073a78acf1509fd3dbe08280809edb2a1436d8ca281ef03dc0404f6b84d2274a7b3c27505553d960fc823a9eb7133c25d4f51840e17327a5cc5f19552e363478b8c90e32bf43f2872309f610cc43849438aea250a7a0c38b0bb62e3275aceb50e153cfe4fd81c7134d3cd6500865313f53cce05b81569e57194c5e989cc9e53018c00988c69e4f15cc2dc85dd0bae26e2781ca1f0a1a28f277ac5d70ae60d645424ee981fe12f276dc1fb05b922260318015002e004c4444ec187ba0f7c20c837c9d370d241ee4e99852a221a642c1090979221e031888696cf190474c46a98c5a2d9a353c64d190914e6353808b0d5114de29b80710a713a3e2fa8eda805f009c017406d804e01b218fc039063d358e01b8d62970f17945c34d6b91de35aa617c575185d39ce3398e729c6317bc718489f8bba227a744c5fd1a6137462ee8dd09d0f178475f4abf8aea2afa478c6a111e10b3e04b82ce9cff00e47434e39898a38e26ffc3371d1d0956148825480cf110c0334dd5816e3a22422c063002a004c00b88449b73328c4ed4bb7976e21be0318013002e00544374887802a221a596cb2d0dd935063c4881e9a530bc47054ce7869216c2659c373093d329e00c81dd106d02fe05f82c49943135c634c2f70ded319608082e905c1317600c80e6983f39dc16f4bbf8c3625fa550c0e313070bcc16a497f89c625ee17c86f692ef11b46514973861a3a6c762496f83ee0b724b5c01901d5259e151833092c700640d9883692bf15e40d1859892b717ac2ba8e7e92af21242cb49538036039a031c06312d5253e2718e2892971f4c16348bf86b6324a135c26b04e20cc23b5c5730b75027e3248575180e166404ec30703760b4204dc1b303d1023e32b875a80f70c346348a8c80cf0d141bd406392ae026c033809f00c6257c03d897f09b615c429f808f0e4622d445c8b29192e254c031895f0e5625ec26d8d4113061c044bb8643151a253c17586f70baa1ae4150894b177e186c550407b811e019c031895f013e026c03d8963098a15c403fc53f00fb2c5c391407b811e01f403d807f0dd2224457e87230a863ba2047cd411306023c03e807b117e01fc34187030e02259c4bb86870d1e1a4c4bd89730e5625fc04e86e91a1a224c188830f16521c2c288875d0ed5027604f809d0c7e192436c85ff12dd0ce60b38dcc80cf018c4af851f00cd02662368c9280c735044c1833900c61344273896312b611b460f88931652310c58480650131310e18889038a2e1c3a04ccc1f0672018c268896308da22443d48903011e1d9c04c4c1f983e1ba44bf40998672307c4bf8d411306045404788bf0f2e1d6c0c9830f0dd2343444e826b0ea20cc2032c51506aa121a031cc1f12fe35044c1833908fe026c04c807d00f60194031807f1966258c6328ec112ce14342378c4312a60404174895702720c9c67880eb060a00646734c43813602646d58140983f0ce404f809b00f601fc63284e90ae2254c4ab8c1f0e06157a613c2f10ded2ffe32d829f0d712b86187865b1a19251e06482c6887310e46dc47a997262bf457043399a82260c03d807d00fe0ce42868c5c8ed7240c0478a868d6b077416b433997fe11b44a384a31a82260c23f808f117e0ce44bd872b12fe32cc37484ef17aa224c44880c716122ca457e84870e1e1c2c1a4840f04e218fc3ae86b512e618243d48c268d6b240c0478f0f150d0ce619c86b512b61dac2ea86e512fe18643068aa192de37544b9476b97fe11b404f80990dd225fc63284e51a520f841ef834907022a8235ac33900f601f403f8c4312ce2ffc23689471a82260c72f8ca312fe25bc35a876b0e1622a465287b1090e2f8c1a4894f0b5a078c0dd894b171f17ec458c043171d1dae32188b08d6b319437786011a52328219ccbff08da251c2518d41130611fc04788bf112622645848b29166a200c42c8489090e2f8c387870b018e0d24207894f04e218fc329806112de1fcc2d785a90376078c2ea894b06720ed435a838b12e618042778cb28d6b010c35a83c4867317544b7895b06be180c19c83350ed5310e04d84f300ce027c5ff84a300fe01ec2af85710a8635044c1846d188625bc653897f09ca1cac4ad8ca312f5329e481808f1e05310e6a0898317fe026c2798067013e128c03f807b0abe15c42a1846d08fe310c4bf84ef0e5e1ba430a88931bfe2c244bb84870cca35ba621cbff08da35044c186ef0e5625ec78d8ca697ff251c6a08983013e026c03e807b00fe))) (q (ReplayFast.packedGroup 6 0xde4039825b0baa280c3738a0511262124227425b8a9615342a788c70c5214fc2ea8e491e520a9c0fd82dd05da24ec50180190dce096c448829715fa3122825c20705c9231e8258013118e221c172504b8d42081c8414f398dca4164449846d109228c451d86a91469243650186d78dca224c448884915fa1c8c4ff89fb0d1e1aa453346c98282243479c813c889f27944f48d33127d08c639890b30692175411890bd07aa0f341e986090c4615c450286c90dae0834815904b13f508361be832300e6141c54b844f03020064009820d04b60a5a85ed0b30692175470c837900a2141c038841920da3ccc85890b90926137485d860b14061b9444988991092216482490b7140942ee18082d32176224c84850bb909227ec4ff8f3f0aea166a85cc5070ae2060484350b1898a2d3a118c5d5069208c41ea83d30c12188c2b88cb7140642e481586e7112621244fd8f3f0b3540ae24d80dd19822a5c858902aa17308c430485d506fa0c8c03885071e660b940f686e7113227fc42c85c597ea27f2118ce1906f2141c03884191e660b9416f82310c5233442e385c5040e00fc2278155002542de65b8d330b2d42d60e389d6a167147c1d950b1811232d2825d04b154a427644c9090a13727ec65589fea06740cc344868714c140ce531868f14d138be2a6844e97f7426c7178a211452289c5fd8a249c5f426c819909d013229ac7178a6ea15f165c5528849115621dc35c8a71195629a2856c9e90c8627aa855c52500e942a6515846d1475429e4e98c7713a142960bd817d05ad3a1e5368a191476299c7438a708a47148c39a50a393e6414464950a185d20b52248c49107aa12ea248c41d06fe124425d509f8c3e1cca84eca210132297284dc84f154a2c4444c86e51452308451c503b936a40ec52b509997460b5a83aca5d14e641d4532509789b627e256bca6b142e29944dd8a39133e15ec347838b00862b5a846ca13136e298451a908d133521be355886ea12b104c1a18376874b12f41d284baa12727f43448a00a1231b94501503d946e40f4258508f81b202e2846c38b1bcd422e73b82e0918b008c4624f3f9e7e2702842c4c52109422645b8c911872165c8245087a10e141a7b9cf73139d421e82d849aa10b12f425d8f29074b041c1d28040a10718242e9908186820eb283fca6d0d1e299a83ec9ff13f6280c4678a00a0b702d482d507b94aa29441348a4ca0f306ec6074e2d94be29b47168a70a0ef24cc386507584d229ba839c6fb0e5d2486028837f00362482838c3d308320dfa837ca970ae141b60388073064941ae1e6834100a141a618689cca0cf2f6445a506589660eb2831c6210e654176499905d14bd41866488e42a0bf093c0dc505d94da1904538503ba076298a82dc16f02ad416600f86e481d704f409f817501d5415e2bd85baa0ab289c2368a36a0a728942bd8a22a0a327d423689f2a09f007400c850702ae01c41bb904d87aa0f3425d504b996e4112824ca591462295c507904787162c0a822c59b0d5227440e389b69b8f371c535504394b21a3c52b504185ea0b425c6c93314c629a452d8a37207a2e3281fc2af05113ace51b8a6314d240f43478eb2a07b298c1c58a14a0772d9c5304cb7996e29642bd8a56a07329b47db8a66a06f29b44ad8a5ea06b15d457b5033947228c451b8bfb146940c620c8376a05f00f401f82e4a05b10246e6502b8a3e13642318e4b1de73e0c2b848419de62102814ca670a1a2902670c1411a4a00ea3b5c5d919c21daa813c61516dd40962f286eaa04707547b250218bd631f4547501f8c2e3e7280ec4d92025406e302901983ae2af216cc1df05b13d0e0718f42a02f18142e650158c8633f2809c6031f19404664586411d2d403e2638f74a01b1f244b3500b83f60b92804c49d125e039a803c5630ac2125a802cf8f09363f7c07350038be21bb2800c0fd05c53ffe1d480409ffb0bb401d81389ff73a642e74ff98c0a173a7fbc3a90ba537866f082e49b5f06446d74ff58d4a1a8c7944ff38d3e1a8479447a38f461d7a7f8c2e719a93fbe1508cdc9fdb0ea41d5801300813fae2fc89b49fd308f411d827d05593f9e1738eda9fcb3f940bd8f8f01d13f967ef80e91fc701d41ba84969fbf01c40ba8fde9fc30c94038817702fa3f7e23385709fbb20dc074806f03d12d2e02186ed1696047a56ac04315a93f6e2e68207176d3f661558cca9faf13747c7849a9fab077416a4fd383ca2cec2d74fd1873e13027e7c69d1f9b0a9c36c4c3588da30d2788c46d1e221b927e5c50d09fd1b4636b86d105113f2665c8a9b02f2107c03a4fc785e20bbc0264fc5899212ea7e1c62509be3f0617786f69f7f0b9c59d4fbd84f209627ddc20705b93ee60eb85ac9f6f1a3c3a58bf49a9317346a485ce84a3094400a43e587ca1da27dac34909410bf616882fd05ad3ece317815e956b15d4603864915693ec67d889b30bce295a7d8c5d90be626d254cca5f0be626f2031c06315312b4e0318ad29677018c59d4bbd80c62ef25d0c06317410036031800c9197018c46548c780c6231a33bc0630ced230603188c0911f018c447488d80c622322aac0630aa922160318884802b018c00a401380c6004a00bc063002d219e03188668cfb018c33e466780c6199a5e2c06317891f7603187dc809b018c026404f80c6) (q (ReplayFast.packedGroup 6 0x2c7c36a860b04620dfc277807320da07a470a89fb14061b94449884920de27fa118c3490baa0da403a883f060e24845398a6b14ba19242ba8231180d24863728893109227fc470c9fb1286281241fc5d50da206ec50189fb206a27fa36ad0d50df60d2441f434f8daa15c20abc5070df61c0c1a485d5069e416c0ab892111c201bc7eb820d107e182c0f490bb05ae0c0c16f483f8baa18a4501883f1c921b9444988991092216485b904895cf20dc1a188c70dfe1c0c283801b068217542d285ff0c2e2b9c26184bb21aa13441a7905b02160b5c181909d05b92b9e41b86ff0e060d9c2ff85d514061bb444c885913e227fc86e89fd189e27d2463c6fb0e06231c37f853f0baa344a486ca2908da28e2463c7310a96153c2a687030dfe2b9c29f83490baa243446389d895cf17542ff8ae69a2742445008d1313fd43c686e8722a1df27140e389aaa1db316434789e6a1d70a3414450e98522174a85ac46d17ad42ce67189b6a16319245275087a0661c8a837d035127e192481f4ced983a1a1c676506b889e080c00a505f849606e281fd0b513793fbe5398a5d13aa29ac1868d609e731a1c5384ec390c218d272bc30d19f538be5348ec3136d20de38180508deb1bd427488369c2b0b5c09a82d0907f29cc5338a3b14da2864372857b107d382659490769ac31aa45418c069a5f29cc6b08a66971b0054100844e90df29ac60589b69083297479c8a208a7334bc41b45058d0a3fba227d05f0029014637d8050841b4354086405180a227e20aac26913f501460aa8051075e42cc26d820d0c1a181c70c837908321bfc85c854d0a9e21bc1e6c9d90de23eea106c1550e56055402884db075e42cc1a485d5041a38641bc84191cae096e37f89fb140a27f41348b8c841b05541e9805109b6392c1d790b3041a036c0ba85710de215342a788410106377c4ec420d875e0554312820d07a6014426d8e4b2166175437f844f0a0a421c2b886f1024a0b7c81f420d82aa014426d8e4b01ba0ebc8598cc107a60f3437886ff0a72421c71790b90a9e096c4ec4051841a05541d780510c1a189430f837d00e20c8c1d986ff089f175481f85d50de21bfc874420d82aa0ebc028861f0e6605541d780510c1a189430f83d520d641c42ea834906fa382403982b10dfe14e44f7820d0a7e113c837420d876608342b84e0980e60bac745809b813641b416843af8df6055470483af0a3e385272bc54b21710ebe72b8e0902aa186c30086130baa1bfc84b83af207f435c4f743af82aa184c30d8e091cae16941ba86ff0642126c81f83af21621cca86bc9a713fa28044e089ff0d124052858d0b10212435a1d7c6130c0214e430c89f9075e43aa81fc0e101ae0bc48468075007e377c0db903ea1d7126c1ba86190c263774843843f0a0e38bc2a786f105be02cc12d5087996a1414779c08908763bca72bce0902aa186430086130b4a395c4ec443f88ce022421f90869caf2cdc17582d50926038c06e86ff0e66395c86a90d70219395e37f850500ce32d425d8e569c13055430c85a51c122f1c84a80710dfe276430085d50de243a616e82df03da3ccc283853f13fe3edc4fe4f4d88da28ba118ca830b2d055637d8155046216942ea872f0c2a2f1c24a851f1e9a294a873cad117ad3d36284851f1e99413e25d838116053d363728893165229547a6902f97a6270257cc30d1381221607e8f288a931c2c4ff86431401055637d89d90dfe08c439786150bfe185c2a48155110a435c4fc48858baa2214573c53f21be280a442c37700e2425482785071e66130c172837b0116082a2a4c2310e5e1bfc57389f9140617541a486150bfe185c2798af90c2e17fc30a83490baa13cc19085490b4a137424d80e101ae2214817908d036e1b42846c2dd024e0b9257cca0321ca152241fc68f15f22e122a4c6e511322244401885915fa39c484689fd16061a3c01c89f107121c8c3b0838b107e1522872c4dd1981438e0b18330a1c3369c3914ae784621cbc30a85ff0dfe0ddc03890950baa280c373889910b22b9c29f90df98b2437686e89fe95cf17542838f3313fe27f4347857b15cd437634789fca1b711241bd50d995d6360286bc54b098a421c65a84430975434e32186b8a0df434c4ff4f81a06631622e2c5c513fd2b5e29f8506816f02dc01e487f9f02274a12cc80510fd0556118872f0bfe1bfc0448cb521aa18541bd8b1f0baa16940aa89d9010e17fc30b8089196a4354172820b003207b41a487310bfe185c30a86d50a9e175483784dd15ae1bb444c880310b217148464155811232d41bb808700e60964398854f0a0e055404081b9213b07b44ff89fd17ea216484e50d58316061c28350d3983a2802868c0e11fad433e17382d0a19b3f5c18050cb935a3b0c51b4adf95be2332864c0c920b108c637d82308f471e8c0e550c7a0b2059c6494aab854226ca444caab0dcd2116059803c9083004c4448845002a2102862c1f50371430e51d8a2b13ae2ce44d050c183a606e285fc155010142f60ef82d0a107152c25d4c4984d227aa227cb73089d08c6118872e9703111c65a42318dfe08c2441c4bf0166220a36bca3b14ce2f5c50c425b85be0b7401e82011e5108c637d85d50462096c30483490a7e1b5c52e8a6b14e62994354868f17011b5e1a4853f0dad096e11887310692) (ReplayFast.packedGroup 6 0x224c44c88491652216472186a91956301c581826d081a05a468e433d996e0ed419e44a590922ca404f433d8dce226442c8b0311261a3c3b581ef18b20ae42798c49086a218401b8e7f19061eec3fc833d10522dcc02f82431af90cf621a84a5067a0e4a624c70312a92dce40587bb16e5210605488410dfa27ea420c0a913661a3c09786290baa13cc4208c590a7e292c23184d90a3e15c45fbd02b092d21061da8a21125a25b4475868f196e1b9c62c889311322c2442c8b031c3a10d473f87ef1b42320c41487f910820c7c42148419442297c00380a70726128c60c88410a2a0d7a0c0c18102da06725c3c729149904be37d812e96e71dbc00383eb0c6618e43268ea0904b3a8431c47478dce226442c8c590b7210d44214499838e390a097c0a9196e175427986ed11262264424886110b204bc4c08a6714be29b44de8d2f20fe275c5fa8b03207e1a9c77284351cfe166c32587bb10160cd475083eb156104be2ea80a90dda224457e88930fa62ca44248cb70c522dcc0978975126a23cc52c8a6113a226dc470904515da3c6418681c70a120d2416380bb02ce12643ae84c7150e3c3c51a412f89e6175405487470dda226442c8893165220943478bf518b207b429f8703213627e4284812e96e702a42ea86ed11262ca442487d316e61c0c4fd8f3f1c852dce65b8a5913a226dc51288e1208a0c340e38485058d20964e78bf714ad1d1e376889910b2224c4308b29109232dc4f2882513d2279c4f790451c861c843248bf5160632ac6038335081a09b40d18ab90c6a10d43a3824295af03bc09040a98e0602a450146f58d1e22a461c8c4720ad1716083839b008113c65318bf514d10fce0398fd2815302a42ea86fb0e061bfc27986e51402224c44c88911652218442c8afd1c8e312450240a981521c0c54b85d50c2e18544ec83f30b5e19d433e854909e10fce0f281dd0e061bfc27885270a92127c03a82cd0dca0b7c4488f33108a2bf41f98ad721e113c627887030dfe4372278c7030dfe27f44ff89a713e230a462c8899112214fc401885915fa17145818c4f03da0e044fa8c6509762dcc27840a98df61c0c37f85d50152185c30e8b8681531bec38186ff0baa1bd430a80a8975f2ebc4314c6b89c229e207cc0f9007931264fe868912aa27fc2bd8643160631dc3198e7f17e60cec201880b07d5168e2d1866d16752fee2be85b897e73b7421a887918722c0a5c3d03309e6245c4aa8a0513e227f450089ff170e190c62c8ea308a6210a37aca0513fe28044fe89c114fe1bd4449454981ca152258fc77110262c7a444c30d11112dce4aa8917094613cc5dd898b0086210c5aa838907892c7e1e183c5080e1162585c16702c62ee2573c51f21c92a5e2d0825a8153270437289d91132216444988d512aa27c44fe89a713fe17143478b0318b2313c1c08435070a14fc4fa8d63056a130c71a80ef020202a45a5898a92432184319483f94320e2c51d4825a1da27a237acb291cad1526293849e8a7329b46288a708a53148485545238ca20082248c51f092d0dfe1898e22854b079484c425d8d1e2092097c2dd05ca0c0c097812b069d0836141832682af29945818a6a80a3055c20e825b00a2181c37a85290a3e1cca028c25b02ae0144294841d12420dfc304852280a3096c1068157083a14241a485d50dfe1c0c0288341054a124412e42a58bfe14242ea8a03140a280463f89fe84bb0a9428f825c854b0d242ea837f0c122fea12dc6fb107e055c20e825b054a14e41a485d50e061bfc284905d196e40cc50289fb13fe42bc1948d60854b0d2412d883f02ae142420e820d06fe413438185d505490ebe18689d484b71bec490861b02ae107441f85390e060ebc00e85a50dfe096c29289f884b7175428489d900ea096c74581ed206628144fe89ff0a9231ac82b425b86422764585825b0415248641f8703075e08340ab85d5069214241528341097615a44fc42a5a146280a124c2a5049123865e989d0918f29ac04c8a24907f055c28f8230906f15cc5c246f58c0218341bf45398c26187c1bf4503852643a212dc29121d508362818157906e006c00e83430682055c37d825b0e060f5429c820d13f10f4e83d8a4a841b1c0c54b8ec71eb60f4c20c846720e2022c300861b0416276417282dd05e2083229cc3d506861c0c00d8a9706ca0da439984db087e15c21eac703079b1cac4fc425b8e060f5441b86ff02ae1ccc490853f0692152c12d83cd0c4a183465b853f0baa20fc81d9033210e22dc4638c3917e63a2a1e6d05d069217541e6860f11c1096e12d8921003616941b3861b0076152c29f85d50c02021c84388b718722b9c29c8e8b03da171229cc6f50de2159c29c4ae7a1ae3a1a12dc73312420d941b683490baa152c1e6860f04b50f361e68626924324843994943889a1aaa490c54d0a9e005a470ccb72112421a463d05d116e22d46488b2909de297c4638a5a89df13bc49f89d0918f296472b89cc907f40ec36ac9e5189227ba277c93f1af626da1eac1570e4a055c37f87030c0e184c29f83490baa43c44ff8b7311c1055e83981570461097652986e514aa224c4248a4f1286292a118c70313f1055e41b801b0686231c54b834f07aa231c41b801b06862a5c1a786fb15ce141c00e86ff0e060d041a485d502ae021c0a690d504ba))))) (q (q (q (ReplayFast.packedGroup 6 0x17f45a54e0b82f63f7a670ce0b19c13ff600e901a82773ff409d43578bda0d5a2aac2070aa9446e1748d5aa0cb16cc8194fc9850e3f227cfc4211f3d2236103888c908310044204f0588924192604c4011e09156e24a8c0886870d0c2ad4063850e018a86bc093012a0cc2345c68b150d019e37d80669e9b1c9c4f1471d8e3a343c00645c589a612f42e284ba99cb3d3450f406780ce33944fc84cf0dee4464672806713f2133c37b872b13b20bbc37f8a05140227f44d385e321ad446617589d8a22f445c2f485e11371445e50a85e3135144560f190cea22307745d050ff883a16a2672ca0513f243fc03391110e562764175910b0dee02d427285690a0e425437f83f319ca16a2889c4e5164d44464fc90ff00ce0f344ec910b13ea262c46a895513fa27cc48b89c114020c3488788a9116e2f4c7128f0f0a2a1aa2887c0c9194a1f5459c8d51058d443618682c3124a1f443ea86590cb61ea46a9510b89d2309a884c7b71101441e0ee8abca20b0bdc70550ff940a0f340aa89fca08b411451150df83060672822d045144102d605a82d305aa41b486f40e9850601d205ac0b502de03a287ec4d712f52a9e36f8aa705a5394e2b983591ca543ee4e68cd31345019e37d8066a1ef1c9c4fc4e539ca6121a876c359195942e639290b18e4e294221fc43f2171019e4fe8a0500ce02a487f861b21fa175437f90d684b309641e24fe58dfe19ea7f0c68914e136f63448a5a994f42c44d040678152019c6de90fd152e329a6dec0a900ce43f437f867b00a2329e39983a58a3e136c24b406780ce27bc03390fd015243fc30c90f705d636f487d8ca703ca0b7c08383a514a9019e87b86ff015243fc30d90fd0baa019c4fc8f5b070227ac4ff864318a230e443c90ec80cf02a487b90ff0c3243f41758dbd21f6329c0f282df020e019c1d2cdbd05d6133c1d28fe11fca0b4a377c6f518ed019e2ea90fd015243fc30c86ff05d643dc5288dbd05be041c52786430dea1c3438583070a120b4c074816f0a0e019c37784baa1ef1bfc05490ff0c3217544ec89f113ea0bac1c589ff20a215ec87b50fb85d643ea881c8451211440613e827f05ad43fe50290fd02a943de59b80ef21ed30060dd8c0082ab055450046c981c60bdc27186c896af0d6416982d1017606ec5ab4e519ca226b287ec3cd015143ee6de8c1ea1f3006c08550f7988e1e1a87ac68f14491d3e3a78c189b17362c51c50f383ca16ba876c9fd140227fc34290eb940230944d34ebf93fa28044f889ff1d7e27d2874c1e30f9d437e141817100e931b62068c6ca17727342b989ce98ab15ec62a50b79e6a1c2a81bd03714e142c65158a3b17c6275a857ca0d145e293485a8a1e8da30c5c36850ab92e23c5c4ac50a38c9a227a84eca8d139542468588a4a8a9301bc2a45089941a0d64525507b86020b4a839c0fb007940ae32a875b005a0b146b8859509153e662b98c149a2b139c17980df03363452054c6fb015131ae7cc852684b740ac0718c6b04b6149a838c2bf0b3541be030883d0a35094e12981b8815302a4397504d82ea05dc1695045944e09a4515503b946e09a451d502b89c2330212dcf9904b51b4612581d90da131164248c449c2b11b44ee4d7590921f4c6ba88288eaf006407441578eae3852097c2bf20b102a637d80a90baa13cc09786ff205629740ab8a72a057175409786ff0e06437a806c16312cd3f4e136870c9e2f025c048896107160f12757c8e90db601926bec07902c64032602c2bf091504be0978d7c95071a9c5418aec96e7123c24380cb180904be054812f0c4608442ea84f30dfe32dc5b9896d125a295c8218a0f1d5e29625b9c6ff015232dc0978623042217542798b73128226045338a6d143241fc757c6e511262264430885917ea2c0c21a8e7f070a320c4058ae517f206ac0f84b738dfe17545b986e49c930c5c85e4b738baa1c0c4ff89fd1126212432488dd12aa2dca723cf5903e1388e32489fe9c2b01141e34d1382f601d2097c12f1af9055e5328a6b0d1e25f447d8d130e4630ec0ab4d7d8e06280a6a9c8a90d5134be34a83910b7131fe6e88a83005531b6208859697ef2ca4424865d1e2e3eaa481c039006e16f2097c6ff025d21be207870a8c531c0c4fd433d862a240a097c0a90c52175465b833d14b204bc5fb886f112621246228a4f092313642484c458baa0d24622825a97ef26dc5308a59196e2fdc37e89fe97ef1b944488afd144a29b45bd88f3126a25d44498849165237443a386a998861da2097c33d14c202a452c812f196e18a43548729149d1aa62ea86e5112629b429f89b70baa1aa452784d90a3e2fdc1a748c78a2e3be438746a99092289444c88591ba22ca42798c430d511d1e1ad865d0b2d1aa651288f3126a25d439085b90e8e34741ad8515118d0cf605485d5067a26d452b8c7f18da1aa437d8a668d5323bc498897110922ca472186a91956301c0e2840d02d22ec47574c7f94ae32dc2ea84f30dca224c63f8b87970e299a63fc64911de25c44248b2910c2390c3548cab180e09b40df840d02d21d8c03087bf101a21041218636908310c4782433d825e02a431485d50d1e210419e8c7f18b1344e39188b510c22ca445b8c911e96390c3548c07157210341368169085e354c7824c7f98fe1ca44d84c7f929223244de86e516e7) (q (ReplayFast.packedGroup 6 0x160c4144e9b87023a6a912cead01c61c7c006836f0941488e600848aa4430f2c1bb83ad09263ac290fc44307f132be3b887fb08da36342538caf000e0e5290ec39d06ce0f6a66bc0750cee335a90dc46f08da28b290cc1d503ee08ea05fc2b5017d485e4248e4303821a9c59485751956301c63682bb062a20a43af847b1b9905f607282eb16f20b5416985a502fa12827d3c0e505ee138c7d38140a2bf12f407f915e80db01b4245481d861a143440e51fda3fa28a290ac1e50b55484e3028e9ea42321dc3604f078cb23c1a907c1cd058d483600b91a4a41719d436c52098bfe172a903cb7d0b512bee57d86e4a2bf004c8af41b7836e0822867c013229d1c760f1871d219d09de13b8256a40b0a7c32386b88d6f2cc459e86b90d6e3bec18e501783fe405a8e7c0fd239d3ade01c80351d6e248a14ec647053a1ae2901c039006a3c4449152018bee17e44d451e386b24162730c93714de478c52d4937926e39844dd51ffa37e29bc8e0ca5b0be228528dfd1c1237e285a8feca1706b22972844d089143d47062f591c0a3f71f740f08074a3f3180422351f7806a32ba8fad1c7142247ce2f88a569a2f28a45128a211a2e28aa254c0ef09513d163088f44a3e3473450885f714c546568ca8a1ea3df0a6419851ed824225128f5cfb10dcd47a633e9026a3cf176452642a785da012c15351e580960ec28f1c5f31371478652f8dcf13793e8e0318fa2a3bf297c5b28a669f7318747dc51dd8c0645aa8edca6d0aea297a8ecc39d068d475e02683daa3ab28bc41b8a4a88cb119436c51d3a38e17942f386651d3e26a28e8c28b0db1473e17482dea39b177c2f28a14a3970aa40ef823ea393076c2d551c78bb217945074aad981a2ab47d551c585e63e72704ce091125470e52f89d71dca26f220bc443196a16a48a28416a38317dc50751bf8bda29728deca710bd6297a8ddca71184a26f28dcc5a100a146de60389fea36b2ca484d8a04a36729ac52e864914e546c62f885f3135146be1ce83d6a2af07fc7f44df99bf2020275fcc391d7d14168348504a2a317bc5424e99a2ae3a648a851ad81ae1272635c4e31982038c17b8c6b09c60bdc53c80510ded46ae26f8b26a3530bd472451a786da357a476c6a511d946961d68446a3472af46af81e700e60dda8d0c687146a25dc509519f9402269c4ff8a05202a27028cec9f1140217ec4d34fdd9fba24228cdc5630ded466631f85a920b9465e17b88e4a32b3064517519397920052630cc610e45464631f8d7ea31f112422685caa31b13a48b3518b851e0a342e6518985220a4c2e65011a022297a8c3ca5b133a26e40078a14a2fb45f4513518587563d6a8c1cc910b3a0afc3e65181942a1a1c5094d1f8b921b62020c0711a3d00fe01f80410b9d457e00b801522bd45fe2e785cb052a1aaa8bec687144945ee1778cd4888f173c74c85ca8887111c22185caa2f3173422585ce8f6730d479487b2986b0bbc76d4067846230d42a5870300cd45de2bd8634a2eb178c61251738bc633f274bca6714be29c44eb8e97137945c68a28326802328ec5158a5f1432275c4de8011134145be00e8d5e986b08c43718703186944c64fd89fd140209a45024c35986a44c220bd16b0b52105c03a4e159c2a277a899d133146545b64cc899d04d2265a8b5c5ad050a16a28b4c6d513cd459e17c8d248a0b41742828a5a9ed7273c4eb8f6b1399459687a8a22a2c723cc49a89750ed14586475892d12da1da233fc4210cfd457e020803d09850a9e15381fb0479457638189d8a2b719244e8515982123ca2234c0c902450f761ef83dd083211a28abc8871fd13af61778ebca22f445c53189b50bf62842808ca6d13ae29c480889bca2ab279c67189e8a2a707842d55151851e08f2193c287064d2ece0808bb2a29f00f401f82e096af15cc2ed8b56a29b32945f1514b83c64102282ca571366297c52c85e30a0945260818b36972b11b45ca51478ce6335a8a2c07100de19fa8a1c06f03ca1f728a0cba3177a0b4c0f280df00e944fe2d780510b5544f64f78d2914312fee1c78bfaa2771ab439942159652085244bc6891d2e19542eb8573192230e42cd88971a5e0cd41ae87670fd93a5e74b8c4aa27300e401a80370f0d44de275897b8c4a25ea89ac38f06b944ce81d8a30a263019c29f89f513fa27044f9912f0e5628043448723116e2e5c85a89f113b20bac453512f8e4e27f4502872b02a944b630d8b06914f1394453512b85ea186c7ce51298e56298a893c6bf0caa115a892c61d1f39448611f823b051a083a637cca509112a9e5848b29105231bc553511f83da3a2a61ad11f0a7e27e461a86dd13fa15f42bf8727140a27cc4aa88d5122e1cac50086890e4622dc45a87d516520c345468c4317a638942089120986b27f488f89f90a7e27d482889f309e61c9c4aa88d5122e281489289f1071642d461a8b9910462e5c15982b5161222dc0328ce30ee22a1c406873d07de0d2c19f5125940a0c343958a0102aa1a2430c8723116e2764885910f1315448e62589b88837106c2344d1b89ce118c68d51218eb61ce406182c2a23f019c501511d81961222832c65703922b0a48ec46f12392b562fe8ad4906f176c41b4fcb88de3f2a815c6ad20c93f260318fc8a037195c8154fdf8be625ca6c9c5471b252e661c88b989697) (ReplayFast.packedGroup 6 0xdcc56983e10ad637ca91fc9b705de27a291ec2eb05a548a626483a30c1a31e41eecd3707b9489e4f48abf13c912662f98498a41b1454327870aa373010c58f51b785660ad45444ea589b23a92342c68522e92a462f28a9119013ca627f84050e1520d641a84110eb6146413789469dff11d42a1815f094e0cec1f6488b84ea08e2443c6830c79007e2bd8efe802f4094064801e802b118c31183de8027005400980171e52221c172888a9a9b12ac2a18d4c991311d42a18c88a29313948a450cf802e005486751498c3e3a92882c4d90a5e370a881c2f50165418e83186f69fe709fc11c4fdd8e5629525a3c4cd168d3f2e07f80fb232600f27cdcb6917a53e4e25c818b088d247648e87229f130c1c7a44ee189920bdc7d380e31dc13db617b8d5a9bf717b450e8359149248b47b64441874631046fd844122fd3e1e6a38f059f26173a762cd9b1b5a03fc7f94e298dbe0b0a01fced3075207fc3029179202e3e2401f8cd11f0e4562677c2ef1a4933361f386910c6521b65948b0908de3d24385848704e20594207875b0e8a01843bc87f310da33bc71480cd057a333491488289c53001c053858906bd33be584846f090e103c3f583590696198466680cd014e029441486311f9533365848487081e36ec9138738995746e41d24bc19d263b1249dc4db1c95155e037853a8aab276425ac70113d10f5605982eb18e902ce39589f907aa02cc3928e290e561c0c69c84d314aa12d450f43d581661cac50f83d50e4a38a43958a55178227e425ac72b020a292c059809b0e061c0451e8a4f08de32ac5b48fa887ab128c08287250166026c3958a5513c6287c4fc823107aa22a46528b97232a363405d80ef162624221eac72b020a292c04d8f9a8463081416e40b38e56278c8bd8e2909922404392872b020a0f544f189b1149629545178a0d147a17d44fc80b31046129478240b3895603bc59b409b8e5608c463a82eb020a026c059860716f21324480894f0e5634e451782eb1d162cdc10280ef121202ec094877f15fa2e4c39184af0d0633ba094cccd132902ce8bd8c74813731d43038105013645ec5bc80b302522cda059d19716f2135c17582d5246e242204dc72b18ea0bac392922d0c0e2de40828cd5013624ec25a85570aaa0b8204dc6070e56142463a82eb0e4a48b438180b519aa041428386ff01660b841028fdd0036487c039809a81670bac08280b3211f081474540b3921202cc7ee493b85d63a2c59b82052206006c49d5089803a35227d4ca1f2112121a7cdccab1e0b1c0452744b38966486c50d4ee393f646dc5024cdf9a6627ba46cca3f1492192452143cb9e8e122c0caca1906b2297a09bc3590e75041639581050c0e444417589e2820b181c082801b0e560f2c63a8b7905d645ec09b8d471efe23641d48341074e081c276803b0b5248340ca867c826f1cac08286c3026d31d639589e28967486c66f411186ce0e7464681108797041430391431ce60db403a85a9125e0394379849f00c60b4a088cee3241104160828607007e44ac0888089010e31d42598103041217342e786c3075a16a41e5923c98eb04440438089020a181c01f912b228619f403a85a906e20eb42e79149041104460828607007e44ac8a181a118ea044433e80750b520dc48408ccb01160aaa63ac5cd22f21a8400941a1a4121a7c8fc41118c0e00fc06c80710e4a041489585c903420bac17b82090222022c8c480b9029e05441fb8fa90e0906862e480d900e21c948958607228638041698ba302e23e6c05c81a1220a2edc7dd811083430eb4782808b0886141c15587050cca332a082c607007e2eb408281a1088e1cac44689e297030c6418241a1a256021c5c041058c0e00fc2e685cf0d423fb40828465096619f40d044b38292423a232c553099e12f20d0c6070b520e8c65087250342119471441a1820a132437984b306ee01c40d0818d02a602d25c0c105166e082209bc6990c0e16a45c086a10d3e3a7c8a1834106ce0dac00b85cf007601d41048b7905d6413409b8c7502122cda09bc0fd026d065607e8195026f037c09b4c7598ea0d9c276523d8e5637965bc89e288cb35fc5d681dd059a00fc6f2844700260e8c350918b08c937960828de50979453e3108b06a17b0bc46ad40e780e201cc073801903d525be38b85aa8abb48fc7ca42338dfa2762006c72709921894378860f001a3d340808d671cea24bc0c28c5304660b8a156c5091535003600687191535003630786f10c4a186c73a923d055a0034433871f2179003631286f10c1e39d40838cb901ca157400690bd00e915761b4896f229d0ab6312860f1cea186c91e8107055a3f1472780710a66039c65c42ad8992186c31286fb0c1e39d491e81090de2175439387250a7e157404582ad0e32126a156c107009e039c038806f06f20ab400e86fd03d608d40f686f9149a3edc4ff4e75899239d4560523d899248f491fc08903162df47e2523d9f2a042c24d801b0a660de291dc49d201202cc00d8ac121b612fa8d6c4e32359023e32a808ea4733a445625237803a48d60d98d48a46707fc5675231838e17bc3298e92a45f0e141c48a8895870cd41c9426795861ae44af826704261e8a916cf0314a93f462a88fd0a4571f4c4148905058e0ad439c830b0eb548a676f85810cc1489e48282b30cc2))) (q (ReplayFast.packedGroup 6 0x50412d92ed146e2a5c52284750baa150c50087011d6542e607190a09e8342e452d814104b64bb451b8349142a298c977905d20663d02977c70114014bb60808e74a5d7401c6b252e7a56622d212dd13713d628044dc92e71a52096c4e98a5b038e0c340a08a630bba4bb2974cebb058d096e528814125ce280488d8a3705e213ac5bc825b148a26e45318d2914b617742a19285116a1294657c70114d1096e12d8066828329440a08ca51152206c552881525d228dc2d98979127213a43938a71195e289c82a92eb05ee4a84587919714b6217c5008703148a027c2a1850d10e14bae51388a913a60c347a492ea995f1c9c53884e9195e274c97792f114b532be6fb8141102a2e4c9748a37232e0bdc63580e300762914979813c828332bc4e9919705ee29442748f370076050431dcc630ada33020a0ccaf13a6465c17b8a5109d23cdc01d92a114b61c9c5388a1525d228dc513905506b23084245850d017629140a0813d0e06066c0cc863b0226006448452f381de12aa657ccaf14b61804528910b13d54bc62718e0105e227aa657ccaf144e4b9c977cdf71372071c5008707061a1ccc4f5858522161754976cbc10e0224ca657d2e9146e16cc08a897912724bb41ac90b114e24bac186846d0a863d2445488a3172e1ea465752eda5d228dc236848725ce1434975ca450e062802770c2f709ae3304770856d18c54ba67ff89eaa5cf42c453852e5803a0ea47c34fff85e2135c6b28a8112523ffc25c8cd0a5c318345ad4e8583763a1284fc4df213d0f4e39581eb83d64b9437d867b25c2014437d83a507a5372e6718dcb16054b8637d81eb25c20bbc8b452e18df61ccc97284db0ded372e29f83811f8907ae97286fb25ce136c97081ea847b372c2cf41eba5ca37dc97384df009e136c26486fb047a1bcc30781eb0e6508f697392e503fe136c4f141eb847a08ec84482a903d54b9e79b82ef22b937de27182f91e6d2d6e6fb8b5aa5cb4574971d17b00cd4b868818732a5bf139402752dd86822f1a96dc2ef1e6d4b661d485caa5af31d44f552d5951e0c3491888a8a033186c80c4f0b9e063c2a967c9a114564b3c50c52d3992e45d254fcdaf0a1e2a7c3c052d18cb60c3c76552cf93ae26f40078a5ea59b122458887b4a59724a404052c98dfa27e2567c1f9159d4b1e37e90f687cb0f9c1f252c590b24122961ca4108de288a960ca3f08de288295fc9af08de26aa95ec9df08ea278295dc9a9135a2f5c4da5251a4a2271a95cc1c71d26269c2fa89f09b6b26dc4d49047135902e605c8080820736d44e6403d820600f295bca330a862902736ce6d147d37de269860d074637dc226926ea56b10c412180790f7d451e30a9146a5672ca43f5870f09fa0c1c0a18304a56326dc32489b2a55f15fc41481ad0b793c1678285ca9c67109c71952a787024a9a956c04f1db14aae6ea84170a52141a76cc2f503c6484c11f82811db14a7e94f86f69db3078c76c43dd87ba12ea883c01d220d4aa61b58074a54f1a0c6a352a584fa0aaa951c0df05d20b4a818c0d901010f261e49030a5430bdc2748e00a53f133c399529d81de353294dc4e5099e281c6448a1aa53311240c58012a0030bb480052978ece4a563e28966a2df137c7c6509fa13e1bda068c1210246028c068469da2f2173c6a4908122dd1a6e34d869d002548ae47e82c5005a0b1c15a830b1d71312e0e385dd0ae621243e98c4b0b3623f4162840f06a61b7c915501b8dd2224c3e98b09019217ac32b929520b22dfc36f901aa52b03240168595017e0b1c0b48eb89cb33964385529389ca1cca1a8c73d06a21d724a3c30d128d087e15085ef043d4a4627182f701c604f2947c3ab231e3f12133c5d720ca195c133528d942a2864507826914214a2e56885b6a5131a2438a528789b63f8c24d8dbf01b7036c04052858e564a0638090868c774284169890903b20c9225bc5a90c7e0bac88881e321820b7c5bc810d0102133c26984c9096e019c1a387170c764a02941cefd1bb14a064d88a4d141a287c51e8a55149e17a437a8dd8a183021c1058e8a9e9f11bc7a3848700ca031c0608f4e9f731bfc7c5863c9d333fa40438e9891170dcc7dc41d383a6222c860527f811a08e293ec39d24f70d941eb52798026080c12886a5052d49de1018d2d0b9949d61d4927389761544937527180e6092c5d18304a4df12fc7c984ba9fc73e3c7f1526d802649ae2a984bd24d3060c2b8526789363e8c7cf52658b5616a40f2837500e9250e072853109351aae69689430d56112c25d52638d0e266a930c6051f39497e46e88eaa3831a8c3528012a37f143451640838d0e29ba040c0810105021637291bf2381020e0428083002549762868beca03705a480d525b83fe182c73c52598d421a7c00952579196130a92ac5431491494e1d08d2aa4a326444d68a091436003c518524f98c229ca926ca3f0bde26ba925ca5f0bde26f2924c49709360dbc0728074a48f13646e140fb975a12ec25e80fb01fe464c7ff4df591222bf444987eb1be90056273804b002940261bd8b7d00364022826d04d033949160d9820881e711bc75a40058382001401682c102ca03ca921c73d1b420cd424551c58c3a471242bc46f0a86215a12ec54304b9490638a89de959b17ec59a8803185a2b341e1455587a21552569c6191166) (q (ReplayFast.packedGroup 6 0x3afc06c89f1055e27d41c5817d068644fc64489f686870d240dd85a52216262c0218adb171d05f615789f513e24c744d3817d138227e43938a0515f244bc75f80d913fa1cac50086890bc60e942d789f703764a2445b87d518723a445c242af93f2136c4ec82af25da4baa157c9f1263a269c0be89c113f21c9c5028af9064244bc75f80d913b2136c3958a01131648ec1ba836d1cea4bdc98f8109055e16ac8e481bb1f1e2e3c75887af0176252a157c6ff09b61cac37885a505123e3c7f18eb102ea15c42a890cf06860944696863c8513093414481b9051a0aba0bed12f13f2276426d872b14024c744fe82eb15a62de40be89f1007632ac4fb8c8913ea3b847f1807303ca0fcc97b8c0f05aa0db473a8279092a020408481b9209a08042b8855110653afe4fe912f13f2136c3958a010d121c9c502931d134e0a842f189ff233e434c569887925ea3afa990c36d263f041c73a531d93b244bc84b8ceea6370d2491d506385de418a897d12f13f14c6687b8a04a62f138c37b415593fa4c4439584e905f234940aa5315838235d448248bf98da22fa989c5ed0cae07146c84c6598ca474c0fd88ca87bb134c593804d188218341d183dd0aca3d6a988c72714094c3e28b930d818e2f52437c6e911262ca428a886f12514c2e90686a89afb35f4984529582c64a52984cbf70ed12a4e32b830903923a4454953078a7e12e418d872290db2c244368f46a60b0ad406182c49aeb1b6c36f8d74a60736a42cc859703820d4229ac8c124c9149e2d5926503ca039424d85350a4e1c12980c4c71f194bfe1d184cd24e54bf60c480b8a5f700f40a480b8a5f3137424d8dbf01ad4bde233843d0aa212ea97ac87910ea30e457e8c51183a0e0495cc53f0975474e2688d64903311bc40c51cd876e121a133c05f04cd2a7e0638a9e9163445c458506584224ae212ec57b04b9044600e81108a0b1c1c28240858dc602126c2c5e31b09406600e9018999b15ec6664159a3a6473206ec5d720c9020606e8080829f053c0404149829202020a9c1530101041e083808081a7034c04040d781ae020206ac0d50101028605080808037006c0ac401980320562085c0190215043600c810c821f006408748b1936a266450888b114c54bbe4de8ad514313b5676a89a8a5a729c44de88b1143146b64c789931e9226828b9c9af0a1a26aa77ecefd1e9142f61cf84d50981424e53f86e70bce26e2802c46f0a160d54649440788de142c2038c92974f03842988ba69d9f33bc4f74ce9a482278206cc0d922e6136c67791188227044c50a40d9827e42c43358701140a199446086ff235a04fc8b9870101b219bc31f8ce9207a424c7674ce993ea33a42a189f69d9f006426d85311d623b3c85e8fc5200a05d421e8e64a127199438080d90c7e14fc674caf919d2424c39151738cca19ac3994ecf899224bc2d086f6827f19ac09f8cdb8e02281209fc6ff01b2199431f813f13a627244e78db3134627146ec92d3115504fe8d686ff0cd6199431f813f1a52186476792ef19b626748b98a44a5df4b0c5208f6d13324bbc6ec52f3891a4bc61a485ad252306ec4a34cdb8c3234a437f88c102b619ac31f929119b6178c4d785a3130a1434977c8a901920c3465287d5058e35442464cdb8d1234a4546830d19fa22a44518cdd19b62524464890b135e26146528afd0a1a03242468e7d080e0c72948c46f250b1c044fb517381924a0a767c6650c7e289c51189ab0d1245ca09fc6650c7e445c09f8a2714463b3c4d5413f8cca445c01d91ad0cd61bfc460863f0e664a449428dd911522e5c09f819b1d9e4aee38089a6833700344ce413f93320bc4274819b18a604fc9798a32a52318fc33286ff222e03249419285948a26bc7678a40a35f02ec7a351ad8cd60364332863f22f327ac4f789bf13ce1a248b989a4a2331c044ec50c5817603bc09e4bd797ae282a858c61922dd40f629892869fa307740dc40d98e020362766c54313bd399637985708b4726f44d58dd9135d036606c88c10cd619942d1466d89b61cca2d1c73309b6250a06cc66b0dfe230433686650c7e44642d18b3b0b4e446494f8733114e036425bca711476299c5248c891431036689591190e66229c88b86f709d24a7c25989d9096e0b7c06c80ef05a60c1c38688a9172e27dc7668e6525753b362558a331d9a28da7b6d02914453a668bc8e9882a305440404eb3a22240c41694cc583ae4312410c46d10421ba2568c46d0f512a5e28a830d113a1d4444987d31682354c3b3826b0f2e20d40c9492988da3312367c367235d1a8e00986a3176d1b262668fd084b71b6c38584810b2d05062f986ce801b42c400641138b6e28da075c10105e200ec4948f6d01d5003608989d3001a289c0a08067148a11bc12d8a1514c627ac59b8a0101de04043998a370716150c2588ad12509044e0a0800d00ce29145138a710a1a11bc12d8bd311522e5c4f582f105be356c0778a370a8640f2006c00d13d503a607182f700763e9c0898ee10d920dd475580e905a9044e94882f709c6318c0c191ad1e86044a006ca9709c63acc51b892f25d6359417886f704b606143998c53001a00ea759c25b142a0504531838b152e138c17886f70baa29441d28a450a863acc45b8c3916063d069778a689d6705049428a00952f138c17886f71e82) (ReplayFast.packedGroup 6 0x141c0648f33166e2702443c9f910d627ec4ec8d291316055430086dd04f227cc1a184e50e4e2de450289c115f23c92435c9d9079a28040aa89f922f6269c435860d09ca1c9c5bc8a0525aa2702435c9f904f227cc4f883590b0a1b6c1e68343090e329445490b7262109e61e6815510d627e413c83731be647747c74279910e269c500815510d618044fc8727129e262c13c89c1140a0d0c5e98ee11155221e4fc888702a921ae0aa886b13f2221e26d92db13b121ae13c8f3f134e27ec43581ed110e1edc10f8ada910f09e44578a790e4a221a435c86b115e43dc53cc27913820d0c5e98a0490d709e44e0834302aa1f6c87b8a0510d62be450082c705823a443038e7901761b7c4ff86490e2622a4832918309be31324a7c27902aa37dc27189d905e2253c7008887938227ec50089a721ee21ae96a8a049067465c074471989b60b340f285a71f1e1282388c5ab24ca07940ee903c84f327641a1815505d602cc4808a010e320d24419849301ca2c3c70089a7233a27ec70c886b181e0c1c38d8a051e6a45443888575115627fc64b906d064a43ac59d8279110d21ae0aa82eb0e3220cc2498e0101662c3c4d3819f131606ec4fc8155120227c450083430e4e28145c787af165242da419c155212e0bac16a82d305062c3c700908f03d1067e17589011bee138c07190b91d5a00ec09e82831f4e318c07e8075033e1c9c83647198e32138c53c4719a12e1c62126c3a51f1e1c140ec824d03711c660aa82eb1c02125c38c8a05068602cc79a870b11521ec44c5890113e22c3c4d38043233a280474581ed18590d0e41989f513f20d0c4f984db13b221ac3938a0502aa2de430089fb0e562804329860d13e2175496d89a70a1223544aa8917092e0d245b389ff0dfe27dc23a85130a22398c6a08a9d154a0c1c742d0790b3d20ce4fc834313e6136c4ec886b02aa2de430089fb25b6269c3958a010a122a6c1a48b6713fe3a141a08fc5097e15442a98ff51bc620ca742ceb105d608c4040486b82aa0d0c4f989f909b6276496d89a70e56280428489c121ee281474292d513ea27ec54d86011b7e40741ba928f24e64bdc435926b209b22341724e85868627cc4fc89d9140a055439589c1140223544aa891704224b544fd8e85209a27dc71586ff233a27fc343919ea09b142428985110e2a1a0c3468c9f150e08143ae825f250d3a160aa8601068627cc4fc8e8513161cac5008509117237cc770cacd13e13a161a189f313f227640aa872b140237dc8858727134e180450292d513f5348e2fd8ca898af06cc0f3487d98ae21421a1c15513f20d0c43e860d09ca348a43ec15513f20d0c43e84cf1d0a27ec3008d229d0b21f44f8835902aa0d0c4fc84cf161e269c3958a010e4e28145b3850d13fe1bfc4fb487d82aa27e41a1872b10fa2c3c30784e90e4e4ab4502850d13ee354637f81ea90fb27c423f815513f20d0c3958a01134e46741508e850c024a844c580431aa23b845c78225037607b455e887d0b593b860aa872b1402269c30092a113162b34455804311aa255448b87b50f62201443c8d810786114c22a83811a8e1a0c3938c25140a3afe32d86a89aa305541a189f90e5628044d386012542262c56687850086121408f80ef166e2762566c043166a2b346a88b8e9d0b269c4fa847f20a227e43958a0111aa255448b89fb0e4e281428b85151cc6350455293130ed13506455802b0ed134b62458d41023d2a7611e81c50ed10d0e0aa83430c0227ec3038a010c1e27e44d389c125aa4c421a1c9f902aa2a741a189f5099e1c9c93a8a050a1a27dc2a58b4f230a2764435c155020e0424102919322f617348ce86831fea467a1a1cd2d09d22a74988898b1382013c4f8846d11aa255448b850d0a2e14544fb89d9068622a445b8a8d1d0a1aa43b1875b0a8e1ea4731886b0e46205478f8b3906b21982742c37f0dfe27fa1a1c9c102aa1f541a18e85128d34b654e89f10e4e281428a8d2d22162762696c727140a11b44e088d512aa245c4c589d90dee0bbc3958343140222a47318e250d512a760aa84e50e4e281428689f702fa27d428a89c111aa255448b89d92216262c75e872b14020d0c45488b71c4a1aa43a6c5470e990d0e4e08ca50faa2ce44a38349037616b479f417d8746420a0aac17d13e6019c4fb834313f244bc0aa861909ca2a74691cb7913b12a76897815513fa2b6c3448d2d131605f403389f713e623544aa89c101922a744fa8d230e4e276450282ef15f22f4c4d38c611e4622a445785e3054233f436e8c390ea23a5496886591a3a16e254ecbe3153a4a22696c155225e34a44ec4adb879a28020aac17d00ce27dc4f981550687143498c415582aa27e2075c4d701d505560be806713ee27cc0aa834315b60c1c7a4931095b727640aa82eb079a28044f8817d13e6019c4fb846f225e27f460782d3229606ec05d89a705be2b6c4c58101191227d256dd2cd171d0d0e4518afd11521ec44ec82eb079a28044f8817d00ce27dc89789fd251227d42678b37223633bc73b898b134e0abe0dd8b8e82ab0f3450089d902fa27cc03389f708de27f44e090f7140a2be45e988a9114622bc6528afd0ea22f844c58155134e00ec15083312512063c62989f482fb44bc75f80d902fa18645b7417da25e27644fc872b140227f498e89a70bc6)))) (q (q (ReplayFast.packedGroup 6 0x1bb444c88590b06240c4498ba512ea4c2452c4d0589920bc4175923a80a301441d24a958ca2338c68e8b0287eb2b1c75643398a26341213ad06501fb03f4699416188de0d6477340fd82c2386438380fd06464ac479a91b3067232748488c291122226440182750bfa2b1c1fa8ead06222cb213acb930e0e0e1c54a8274958f19743278a5887eb30a4448889b16922264401889316524244383841107ea236454a8ead1886058c0b38d7d15ce2ee46314a9595fa17f41c38ad116aa0f146be804315ce318a19ccc2911222e4c44c8803166a224c3e98b290bfa2f4c71f841107ea2a545688f3b158e1b7c4448d5906712a56614889316522f4c20885fd11322cd471f8e41061a22743a8889115fa200c49986ad0ece3ab43f6880f00b2310c68581631da2071c19882191a0d0fd620884750a261ea47564323864641e20b0c3f50752058408482e503fe4ac42e38cd107020c8c07e8ec102120b940f689330c7e1c1c8d98c29112622645948b3510062a54631911b193a0c34771815301721c0c06b88d91e9235f254ac5fd0086089471e83c482c30fd41c080fd12661c1c44682e501de3b8408085d50c0e182c63191b32562010c6148b4b1132224444d880315fa2d241e2812108162d540b08eac87eb0c8c84883f50986378c443c5510aa6004a1fac933064618a495880fd0e0e424439591b31852226c5a48899166a224c5948c13110e318c2fe804301de042408381210ba6378c0f688cb002608948428a95065e35f41fa8f4911b12bfe60992d9020e2bfa314c60b03fe1742191c323126649643148e192122154c08484c2864724cc92c86291c3204241914ec188ca4242314d09112661cac38384a30d0603f48d986290c9217c4372889115fa1c5446c870313fd2bfe2e8820724ad09d668088d881fb24cc6a080fd02631a7c92940fd9a8224cc07e8f250e0e24cc1ce86090b9646cc7768e190d0604d437488d90e0604c207ecd4104ea420c07e804d0e0e3b0457f91b302621ba257fcaff12653b0649986091dda386438387030b962364341813523662bfe8a4909084ff0c3463041358dd22bfc38a413191262ca484d87090e0e3b8a07ec93301fa04d43048c110e0e0b7c17282f1040e46cc009909108c6139c0cc83df02622c6438391b50a124bf42b8413585be182460882e5040e004c0a980b9026a04c406b8ec084eb350407e90831266182431f909108c6334417282070b92004c36c82ab04ea09fc7118ea582a60c12711ce2313f50c8e2e482e481fb3bb470c8707126603f41c083a1073a0c8c79291b2864703bc3748f1311222e4c257853f212224cc23186090e0e11b423a8d7d11b2136428f85710306464c4228e4a81fb3bb484189330c12425c07e804d0b961a0c38380ef1c3224cc304909122923a9403491b31afa0c8c1a489291a9a142486a88d8a12f24cc92c8d2a9ddb24cc30483a31822425c0848eeca12f0e8c25f84cd2121420e84192331c31420e83c87070d06335417791b305ce32741768c630dd22fb4448889b08222bf45a487230a8e2fc475680ef0f8141e601889328c531ba44488afd0e4618a4736506da38e47ca832ca570c9229827e5c2eb01653e9e286886c8c5f18bc27d4f3da3663cd64998f258e564242776d25925b2041a770c3a9075604248c981069d770bb475d4ebf87520eac7e54ebb82022c8a756ce9914b2197c8b14e998ca219248b04e19946a19245184d7d944a19245104d41942619245074c9da2b62732631c99b0c92265a00ccc63030e0062631c0b7030e006a59dc9dd1bb22782595c4c5075612ea577c75b011e07242cf4adb883a0de254ecb7b0d2a3cf2204c89d0ea235f4449415780be104420493031af6055a1e3c3590be21b6c57b8bdf038e07240e08d710eaa1d6c208840b091e0f1c064804494f305545f68a02929f1b94595833c910f134454045838d2a2bba2c0c57310922ca44148ae305761c321e6c30d1e910d0e2c68eec84f330642438dbb1d7505564fc827921ee28141a18583079a3cd438588a90faa05544ec858110d6262c30689f309ca3af45bc89c11e7e251a435c2f111c9160e87b85828e8703247854583879a1ccc502858113b234a44c581550c1a09e44f9834309ca2de44e08af9205e03244548f23194a1f5436f92f28b0327641e68a01068605544f885831ffe262c4fc84cf25b6269c2c086010e4e2de45028acd115640ba2c0c9f1079a28044fd85ed04f227cc1ac89f90b020d0c54293108b0727e413c89f313e241444ec83cd14020d0c0aa8727140a328c4fd86012216262c027858305de07fc74c8b5e8b0727d413c905113e627c41a18155079a280465189fb0c02398c46a8955122e269c566881b1156019475f870a8b031b744ec82790686055443589fb0c02221c4fc858313ee16044fa8727099e49d45028b7915f22af44e081bb16b1160e37f894e8b03055443589fb0c02221c4f8827913e627644fc910b13161b6c1e68a010686235448b85810a8627fc37c8a051e361c8c3418d4716be0e044d384a7159a209a2c0c5430b02160c34386db07a2353445b88b501e232943f58743091213f43c880c7028d253e4ff827913e621ac4fd89d902aa18044fc910b13161b6c1e68a0106861bec50284171e36327463b8c1d069222a429f85a922d6329433f91450912) (q (ReplayFast.packedGroup 6 0x1424294872700e601bc0e9810707520d04381923b0a79074e26784bd099e1c2467781db0e022e3482f918503da0b6c81981d3136e1bbc4da41d38542089486980431335039e027810b01122df43008e0105f607e40e94019809e3dbc0838297003227bc5d480e6852f18047008fed23160bec0fe820f83c208e2073cb7d0116083c4ec89eb0a6e186c07381e124fe0c12073c20d1fe5023629484cf049a02342b0852d0a622b047e28e691c9a1272046c24d0e4e14a40278a9b1d623774281834106f201c4073804118ba211473a84651fda0a5c30781fd047202342e342979536140c1a08eb10a5209341bc807118ba211473a885f052d244638089d0852f2b0429f84650e4e41340aa8a9b06921c0414b45038a5209347588a9b06921c9c2678f5b097e170c2a8855302f2004c7ca85030dee49bc17791171ed6244452f8a71137a28145b38bc78e0229b2488c9110a0a2ea6380815492230c346b08f41120709a496a89b48a071bc476d8ddd0c4e140c2e3c30502a9170e4a98c5d11050ac65388f2114d90a5e82e89e509de211c57e8d26849b133c294824d1eb612fc2a885530ac2004c7588f9505d62de47f38fbb0c4d093639384cf049a2de48b484cf049a1bdc93a83ab052e2a6c7588379059a020420c927724d90a5e26792751286147c2b0852d1f1e2b041bc8019093a02049388154849b133c14b9007093a125c1d284cf12862b0400c8f8f049a189c8d48154849b3e3c39383a90b8e0204938824c852f1c9c2948e4f068201cc2968419083e3ac40288081120615442a9837b0026183c2e185c7056224441278296922349e43824903899e250c56090df1d8d14a6267812705ee32842948cc11e86038c2b685610a5a33847278fc48a53049c267852922ce00ec0aa92a1099e459c39382f7001a240c0808ba89207019c38089ef0f67319c29bc9a513ce27a48568db70d0914a639385291ffe27bc2948fff02aa00344f289dd0e0614dc28689e08acf1c0452145378ca61c2c4548c9113b61c049134529824e328439382f70c4e45a4095cbb318c9049e3938127025614a43079169099e1c248e985510f6514a609581270c4e3ffc2ea800d13de27944d289bf0ca625ca095c727221627bc2678115024e1c9c37b910b21fa0554095891110be240a095c70120b9049e26791671a9e442c66f927324ea0eac2338127025615847c784bd01fe14a4839412b899e1bdc93a9273075632e409580e101ae154c7f185298026076c93b41279a9e133c37b91672216337c93a92730756119c09387270076468c55e88a103b60ac4294926b24f21c140958567097204e44b58cf102f20c12095c4cf097a04ac7324529957a076c29b8bc71dd216a493c867e824f133c2a58b4f0256049c7328e4b0a522f1c8b54cdf8e4e337a6a7c4cf22ce00ec39386f1175204046994d41993a12d2699c60119bf45e40aa8701215a27ba5d4cba9097932763218d8498cf27845e5c50d13b9119e5e5846698c7299c531870714c23db463b4ba58d3a2e940458087040646948fc83411abd2e966a7869c960b14347a74ac79326032450e49338c1e2d7a48acc2518ce1c52156c8491652165c38583490559240e08a82f905ee26944b98914904b283c4d4897313851026381815487eb1c1c79e82758dc609d407e8cb70e0e1ba4449889911222ca442c8afd081217540548a9d11b22c141fa44098dd2224457e889910b209d407e8cb708123ec44128a9d07e9209638386e911262ca4188870f0a2623643818e22881309d4374889115fa226442c889310c203f465b8ba5158e10242ec8a5912da410c3288ce312061d6c7568d1d0f7210c44128b44920709d420485d90dd2224c59489fb0e0e0c4438785131dc1102610882750dd2224457e889d0ea2226442c80fd196e2b1c49986ad12062a742048ead18c6016c029831103224a5a204ccdf042238f464e84091a8224cc70c8d329c7b1ba44488afd1132216407e8cb704ea2a74481889d0ea2224c5948ac712661ab41868bd321ae3ab43b3805b2529337e38382ed19bd38668488d1b8096486423184e71a360f841a080d501f204f26bec39b24f532162a8900e8e13154c64244098e0e0ed407e8f35236641b420486e488ef1c24243440984ea1c1c79a91b311222bf41da80fd20da32dc44c88590b06240c4498b290812128c5638ead00a60c44621870f1afa144c46c90911086152c26291551aca38f463144098e0e10241da80fd1e6a46cc8368275196e2e945638e190dca0e2c89c8893113222447808b99100621645c98f17255e41245818c811a022a1c056880b0e7a0fbc1a68792881303f465b82750e0e3cd48d983b520da1b9444c885911262ca4563858308121c3c1888eac88131c1c79a91b304ea0ed407e906d196e1024372889910b2160c76088d90e1234cc481889d0ea2128c8488bbb18c638f486b884288130ed407e87071e6a46cc8368275196e2e9449986ad1c321b941c5847708f2224c44c8b291006216478b8903170a16f482185830cbe358c984831108121c3a770c70311b13b0656385131d5938f63838f3523661c241da80fd20da1b9c44e875121ae32dc13a889910b2240c44d8b4911222bf45d289330d5a160c391868f2086197c71e8b0b08113aae1748eaa9c7b09d41da80fd0e0e3cd48d9906d196e) (ReplayFast.packedGroup 6 0x228c57e84f11a520034275897b0a6d13c60a28d2909d61864700812d24810f961da913c878334a44f4412d874611048bf812d231e42f20c2cc53125e06121afc0f115110c963f7835e863b137c809429785e24c5a139cad9185909163b083e50f22051c27f41eb88de38d20a2c1eb0032051453840b7972612aa00cc01922fa07ac0cd80b71b6203241868a010e063bf43b440b783d627ac05e8b790fb202f481986830b9607ac0069033211e006482a80b70e0e41741228a691b1e15d405e8b7905d645f452884e52302013c1d683590116455c484885f01761cea122c1eb14d2363c2ba80bd05d645f48198683003a172c96c839d126641548c0885f121202ec09b40b7817a0bac00c870703d6003481986831a8e2e840f28381253e28dc05b8341233216a48a28bdd247a0c1c192870d0e0622a43b48b971a0102de0f58019017a1c1c175929f20aa28dc5bc87330ad2158c81986831a8e0e04888841722fa2cdc42284f101de02dc256850710461da45948f48803307ac00c8db1017a09145bc89ea848b1c1c33640198e0e19b40f580bd0dee006417789ea803307ac05e90330dee055438187690e0e1ccc18682b914d21a4c006897912721a0c17d82971a8e327c1c082051abe00641a08a37014211d42a18d0110462ca43f58fb3151907ae0f58687028a29b48198273136e091418e83c11c024b546c743c18d0e07ac17889e8863b02f46348db084e71a1c819824525b627a2122c1eb09d2368a0f5c687028a29b481980bd149e09148be8273063a26dc58784e5099e4ab46c781eb234214343b4431d817a40cc3438a4f04e609148be926312ea24d434685b305420c745bc84e5099e460451a85fb008601e43d587211aae2cdc3d680ef1726363218ec68713d109ce122917d0d0e051453682730a1a102452142739b6209148be92630d0e05146478a6c848b1a1c52780bd09b61bdc91f868d0d0e24d44ba814514da498c05e9033149e136c37b82731b62091447088af0ea21d843c8830d11521f5474188a30fca1a0c10882a125aa0bec74a8d8f13fe1c840a38c9f0e0608143b4801909fa11d451a4273817a1a1c52784db04e61bda122c0bd0d0e293c26d86f7048a09ce17589e8848b02f43438a4f09b61bdc931814514da25d447989350d1a36c418683c1115222bc3ea87511d06196c20487690a22144c8b1831d00f22a1c3df923f1f42070c004824504e5196e35986590cb63a548b143c18d0e0514536830d206602f43418a8d20ee18fc35886af1a8e385c6338381193e16ac8c08349045206ec4db8b8f00860f026b0c3811a01353e08384be8ed329143438a42876f212458492230b3502f605e81458e4e368a05ec409206618043078d4f0baa368c1db8f39206618046d18d8f0baa353c30783b70aea41746b0893911ee25e40cd8a151372291434987691152228c4568c9115fa390c49f88e9043606fc0e2834d19061d6c3a083110a2606440a280bd0ec91da64bc88f712721c2c01585130a221da26b0d0330c02368c2ea8d4f0c1e1a1c1dbcd8f20ba29a453689b714861a341db870b0056144c2889162876f29a450988a91156228c6488b97192e1f946548455076e165c2cf81c51ac2144c8b14d618aee1b6c4ba88f3126a458c3b88a87101a36a41f6814509fd0ede5098359076e2894680808d1469353e30690329a7b136c02886f69a673f845334cf1899e3d6c25f855321f1337e30092e498cf18042d44c2f817613c23ecc4cf1c4d1bd67e5873289e30c1c91e442186a6166a193d031017107d604581f5089d06f63438c2e823706f40e1897911ee24e408d85110a2637043ad83e90f72090c10d88b510c23c7c31c421b8ece3c7c737411b92f223dc49c89eb038e296c0e181bb0c5a1c1c15c8bd31152228c45688af0f0630e45a087e50ea210840ad81911d2a1d9410982190436050c278811b0dce03bc53782e519a2180410385ab064e3424182442187ca13fc27d81470a8a34f214bc72714e229a452d857509b60fd460388a919221f5414b8349093a02ec16381c70b2626e417792db0dea298a14bc59d0b2e071c2ea8fc1137100662648707052e00646df884509350a5e26484bd097e1124210837306da0dd473a804f0fb2126c06d80750e661194009904b052d1f662b087328843132425e8497125e158429d807308421f62447c4c90c02186491d401980321274497895310890066383873306da0dcc2848f8f0a62158400c8fc485ab0b540f2888f05a52d869448c3b16c1174656483a307be0b6c36585d098c718445af4c5d8a8627643808d268cff1a342a28c588b8f46247b386d889ab0db42d7444d9b3613541d18ddb0c0603fc25d844d1ff5074e18681d30cfe33ea0e9c6ad0b660c3415c8a25148626dc4ba89350b8e3d2496a82a10bc622a445588a3115e2cb428287b1192e2bf43a88a6b1c5e063c81591750d7e31842a18e7d13fe1964228853f146a1d9c52784cf101e15c422b83b503a519fe45588651146190c2bd8c9d18aa23244a4890b135e4afc1f383e9236e1f2a2e3c5c722e5140e3838c6317a645cc28185c78a1a291464e8a428a07289c64e8a2483a71c9c29484cf03a60bec69986f683a715847ad85090e4e14a40e98f8f0cfe4b742d785a903761bc430088b10dde266c5c789b683a7133c2b084bd1eb6))) (q (ReplayFast.packedGroup 6 0x36da48cc05500ee015c0298db122c617e448c88e580ee015c029805522c238fc5ae8c8a8cef19dc4c0872512f236c4059894d00aa01dc02b805322c6239443c8c91191625b4300896e8cef36c4059894d00aa01dc02b805322c619dc3dec30d0f7a435a33bc07700ae014c31f8e211d3102ce6d8867712fa02cc16b830721ae1f8464b8af096ef1bf44aa40b38cee25f46d880b315e323941ea897891cb015403b805700a6458c356814511c902ce0598945017602440498af091cb025404b86bd166218fc32085d50b5625b2059cdb10cee25f402a807700ae014c8b18095012e0bdc47280e3016625644ae8979028a17ec35f887919222afc4b68601174119de02a805700ee014c71991610be636c433b89811a6a458c6058b7711360c1c5a482d10176024404981231c462512719c677130234d405d805500ee015c0298db122c602440498e330dd2246444d897916921f7409180df128938ce04a80970baa17fc4bc8643109519de69a80bb00aa01dc02b80530122024c33b91611816226c44e8b490ea2048c4a28e1905a2388e17489509c330c1c86b46778176024404986e91132226c4018b490246251406f86770b5e16ac1a485d50c0639c269ac6e9113a1d4475490d696ef34d43724aeb812a025c5754919812a025c2fc8ae9123206ec44c85ab192e2dda3d9c7b31231104e3328def0d321bfc31e84131f1635da574c5f915d224626dbc6e715d32ba46cb4a9586b22a526d8c70112a9368e4c0872712d12bc657881229b3704247fa4d8f924e1c544914d8d9492340451d4d85a0fe477a21bce1d03de2d8c21b83929a4f349c28985110ec5349e387870b062219743b14b4380ea3e3c5a14d118b5216ac1ba81d703c240f403a4cf3908e228c2cc870d03760c1c8204caf87aa1cca0bec4cd02f9329e33e867521a1327e86c8c28921b1374268890c993328842868a3e98d313447744a89927a23ec5444b9b99e6126a579c72b14792bae329884a95b32bac8554a958dce22644018e708d0b1a145e949638bfa0f0a459c5131659221678a848c90971b943d9caf30d811a1628484a08cdb194c7ef45a38e8a1d7c3c88741066e3c5222bc10105ca081c22b80128a073eec44282de88af134438444418c9e2a5214ec28302f201d2122c2450c1a2f744f5829d028a09143068c68853b091408d919707ba18345ee89ef081233a445a88b91652325c4f2865319a6168a122c11b076a019c82284410a06091439188b7116a22e461c8b290fd6325c14e8941130226f452f924b23be0a8461286bf0caa10a422b8767101d0a766218f07053a25b451f8a57136623ac55592c10a1a178c96886bf1c6613ea122d0450d0e34cc34492c3205226d452088ef12e224c452b8653048a0a72281d04500ce2914538850d02aa140c2e2c7010289140e538815514b63d2c65744418236019c29f850314b629145318543207611044f545638cba212c3a345038a7e046c0338401023645a4220c2eb0b8a446c4b18e8a880344cc73692b70a860fb61348a48853b09a432990290e15091672c88a30fca074e27e86530e16228c57e88a9194a1c8c3468a871016074c200835307d9074e8a8848d014a36a208dcba9258e19b42b18ad909a6013430c83b5028a11040338685023623fc4a08981137a29245388a2b134229b453382a108de03242f1829d048a30e40e985390a1e142c1c0875b07be086c2288c98848b29c44de85e3054226044a08879116e22cc8dd41d3994a30e42468e9b0a71046e0e989b9133a28045138a4514d2298c064846f0a1a0c34281857b1e4622a415a87d50236251a0e9c7b3173609140e98a229737074c52047b383a62982122c50d18ee22bc3a888a30fca2bf44558c9711521f54321846f061a074c86b89b5133223bc49882a1128e3a0c74a86bd03862d54122468593ae268c4e989c5139221fc4e889cf1bb23364342466d95b2158c02692c70c322ea40a281550e061ecc33689d3138a271c4e4887f13a20f4459dcb9b1bb11ece5248a71147629b41e888b7194a2e5c65390c31a0248b41a483811e3919b659d87b3144e19b4522427f8a8609fa3d9c30d193e289450e86430f660f4264fc30d193e22a44518afd221e1c544c94c9f861a395c7a48a42967712cc50d8a2d13220c347a488a90faa4bc465280c9221e46fc24647b3916e22d4594870d235a28ac8878a3a8ac710245d48619258e2f7456c804d167611043d98c9f13de158c52247b393de1ecc5134c9f93de143429b89ea888318642204b3b8c324b1c5ee89ef258e18645ee89eb16763b344f04b3b97524b1c30c8bdd1a4e22d45948c9f1a22190c59d4d11948614345124c9fa15a1c2a634cbdd2231314e22f837107c130be6888a1a97bb4a4c5bc4ad9a58e2ea409648b38d7e39f410d840b1c890a7614e8309038621e43ea82c68fb3071c1868bd312e62d64454865f056a0acc3ea92e911f11eb615580731f711cee0ed80748e43038c16a46b39e9230bc7a346b1817648f2357c81308ad19b6186865b8a1a157e2a18c608783022c043855e825b04b41e08d29081227822b1c0670f6513c652483e58e062812096cd2913de1ccc69483e513d222cc17c8e2b09d62b4c0068619028a34a44d289e1137e327472b89e7114604b457e924087cb34a44ee43c1801a0f041f2850d18ee) (q (ReplayFast.packedGroup 6 0x4ae3758c2b1c6d02ce92a8a3a80ef01dc4f74097812a2a3c64c40959e561c2a049d15d19d102462d68341157901de6dc89e480af145469f40559ed646ac946405380aa014c02b8077012a25f40958d6b16ee2604059896500ce25a404889591c56117c14740918166259404a897d0256019c4b483a5069224ec05d83d906ca258402a807700a6015c6b580910126025c1c583bf100e1e2409140b392d2015403b805300ae04ac6b5836512c202544be80b309ca2564644821c88bf0254395897c843b1cac4bc40b3812a25f45bb898100aa01dc0298057025635ac059894912a233bc8b0872b04390f665bb898100aa01dc0298057025635ac04a897d016625244a282f912d213a4395897904d234944b643658166252404a897d06ca0bbc4a8436592d202544be805500ee014c02b812b1ad602cc4a487270e56133c4c089791a4a09a48b0428fa2c208761348978825702cc4a4809512fa183c4a882ef25b607fc4b484e909ca1cac0278bcd1fd20a3c499409592a21ba444d8b49012a02cc4a4809101260b7417282ed0439025604a812b12f1025604a894d0dd222743a887b306ca2602095c05500ee014c02b80b3129207fc6b586e91132177c09540958166252417383d9012a25a21ecc94501662524048809307b225b487480bb16990f664a2809101260f640778b5302410f664a280b312920b9c048807700ae024c0298055162635ac606889b1692048c05d82d3181a22743a88e1886c70b9c892412b992e200c59886830166252404880970d1225c40ff85d316be0e0430883c512b1025605989490256061404a83d912da3e7405989490baa181456c86e4812b02cc4a4818506c602ec095896112ba11b403b805700a6015422f86e520b222641a48c97012a188c30889791ad61a24598409580aa015c03b805301662524273804b0cee458404a80971a3625e44258aeb0c82260437c89748cef187462981e31f7e16c222fc0b31292175468d89790bbe33544b8436392ba02cc4a4812b12c201dc02b805300aa43a48b083d906c642821ecc95d12b217c454a436383be0754273804b1a2a04f403a80ef01f2117c1b183e107b217541c08f10830b038c55081df1fad02ce02a807700a6015c0598d6b030a25f42f380950122024c373889911362cd45a4822503da254433b894515ae0b9233bc05500ee014c02b80b31ad60254048818512fa179c33b836513021b9c44c8b35044a25440f6889d0ea21ecc4a682e905b919de02a807700a6015c0598d6b030a25f42f3821112f21a2459888791682424a234c5e70dcd087607791ec830b368c0c2894d0cee25e402a807700a6015c0598d6b0bc60254048821d0f62254488f8224843b19dc4bc805500ee014c02b80b31ad6178c04a80970439061633b897900aa01dc0298057016635ac2f18095012e061410ec8791ec10616108821d12b219dc4bc805500ee014c02b80b31ad6178c40089510d7606140758f16830b19dc4bc805500ee014c02b80b31ad6178c10e880112b23c5c02a807700a6015c0598d6b0cee25e42f189510d760874234821100764bb46b2852903091aee02a807700a6015c0598d6b0cee25e42f1821d08d220043c189590572024c4a286bb12ba39c498d90aa8d7703245dc446990021e0c0598091012642ac26b84c9128a11a44ae421d8cee25e410e896d0c32015403b805300ae02cc6b585e30d7606ec36088810ea21ece18690d68d8325e404a809718e61b0235dc67712f2015403b805300ae02cc6b585e3012a025c6cb87b110f225542e286be843b015403b805300ae02cc6b585e3012a025c0e38653043a2b8a0b7cc0f247a3a2c59b81b3041643044228291060a1c0c0b7801a89330bac5d043658e5225a212cc365092d08861d48cf0843b212490840b3843a08844be80b30376015402b807700a625bc8b042219b62015402b807700a608748b080b30376458c11085ef12f21c944c08e990e4a26041ea87bd1299088602a807700ae014c8b18095012e365c3d787b1109221e472189810e4a25e40a286410d75087605981bb1b6202540488097043a256424c897d0c021ecc4bc81450bf6239411081ed0b9e0e0412c8b308f671ecc24cc21d12b217f405981bb1b6d087624c82110166246430185cf1a561a0c92c86a103664914574896103da06ec10e85431892259210ec09501221c8c45b87b104392ba6084925712d124660dd8211123225f418e811a923325e430185f9012a02442e785cb03da1a0c11088e5a2122cc224cc0b30376084424c897911ca046c574897c91cb239418e897c91cb385c31f849912f202cc0dd8095012e17e46cb87b110f21b0224cc4990f6725f433bc72b12d1126624c901309b225a224cc95d074625842368381016606ec04a80910dd222644488b351726087425681ed01de0b944a840b380aa01dc02b80531b62458c059894d0cee25f4472898109321ecc4b64499838e17cc24c8b5d1b2d1ece02a807700ae014c6d891630cee25f4059894d11ca26043d989791b3e35fa3d9c095012e17e432187b291cb02cc4a6867712fa015403b805700a636c48b180950122025c48c85d515e225e4472860312b21b9c44c8c97166a200c11281ed078a39c41c083490b5e18fc18d86ba923324644bc8af180aa01dc02b80531bda45840e3896f8be6) (ReplayFast.packedGroup 6 0xd401c8125121600dc491892b098a04ac483819f123617f45a586ed017622644018c4d12c5067e09084c50e120a3c498809b127a0e8c63c8c85202614fc009892d040e17cc18d8c58825704842628709051e24c45da8101209900de495809b127a04944858121006600d401c8037125a067c60585f3120e226444d812b10062d2423a811f124e02ec28f8e4b093e13641a48963123500de090821d120e00dc48d84d9044900de1478931013624f401b8033007217f46148ad5113206ec59a8803185a258c49c83491ead0876090828f1262026c49e8037006600e426e821d123617f46148273113206ec59a8803185a258c49c83490bfe24bc3ee421d8242137410e4273813624f401b80330bfa2dd461442258242087614790131261067e090809b127a00dc019892d181617cc44c8b351c82088c48781bb21710496092809b163624f2092c125033e128c1478931202e1a0c57e8d8f0e06245a0cfc28f126200fc4914125851e24c4090821d024a248c5da8907044a3fc44874125813624f4496819f123617c4147893104e6241c1768125164509ce01c892d033e246c04d893d0be21b944488b931a02249c090892b0a3e00d4019889910060f0c1a4889b1692384408f421d925a0a3c498821d1626243c112890705da2c8a112c09b127a24b40cf891b0be21b9c44d8b4911222e4c44c880311262ca4090828f126200cc01a803912560f0c08f8349017608944918d01124e3bbc4a0872f151a496c19142258242131471c84a10f2a250210ec09b127a067c48d85f1051e24c40908033006a00e409289070dda24ac44c88911136200c5c98b490786047c1a480bb043a0eac0848e39002623c4397421d824200e44918d011e5a249a092c121013624f401980350072040449186e5113222444018b9307860f142578d0106921144495853f124e137428f8571024a12820cfc28f1262067c10e83a1044a241c1768502844b248c04d893d024200cc01a803912561ba426c889111362e4c5a48d01023e249c05d8e4a843b0a3c498861114f9067e14792331261048604d893d051e24c448f81211216087448386e911362d240cf890f1fe2244a10ec21d0242242c48f828f126222445c98eb71d76244a10ec09b0eed048604d893d1636087404d893d024217cc49685fd1236247c14789311726113475b421d813624f409085d50bfa246c2fc89390422247c1478931009a1ba4495889108c62e4c75b83a3099a0f7a090c91f013624f4901809b127a1b9c48f828f126200dc01988931132226c5948b351692088c0dd89130242243c720819f120e30b449c8ded12820f344958bbb124d067e01980351cb904864898033006e226459a822511362d2401a911b120e0cb4090409b92560a3c498809b12361834272872712821cac49c819f125a1f9c379890a833f0a3c498809b12360c74139819f17263adc48f419f9226228c14789310136246c306819f125613943938b7925b62504487872b02362a3449c86531259067e14789310136246c3068fc309be2de4487892b0136246c48588a30e561c9c49c894125aa2f4c49685091be5026e495828f12620874483809b0c0212c204dc72712820efc10e890701360a3c4988df712161ab41da8273124600d449692d5121e31ac0748927033e17146a6421d813609cc4918033006a00e410e8543124e24ac1d2893b069202ec1ec83c3100e1e2408f43d98136136c1df85fb0fce242a10ec03904e6248c01a84af104e2cd41df809b051e24c401b8033122624ac26d92db121617ec616409b84e6248c0198039123e026c4968359125608744138803078617b41ec409b851e24c404d89070c0224ac258d10b1225026e1da8115009e09cc491891f08da0a3c498809b125a1804258890f020a3b6449c890b159a209c71b44b188da00cc01a80c9023e1dfc5c98e36813709cc491891f08da0a3c4988033006a00e41ac8d2d0192243c04d890b220624e42f683c30ffa2e4c10e409b923e0d641398923051e24c401b8033007217d41e187ff100e2c243db8c21185a026c49c4273925612c4496828f126200dc01980390e561c9c267893912821f9c48585ef25aa1ef4487860d049a246c48f835904e60f0a3f3c28f12624b6c48947bd896224b4379d2d5121e2de448944b1851e24c430084b112262d6c01f82eb1236242c48786f312561cac393870924e624e44a0888d0bf6173417286831fea33f4321893489630a3c49884b11c011ece2a891d28d830bb45d943658ce6343a147c28f127a00dc01c8365126a38ec5a243658e02245a147c28f125a0d9449c826912821c9c49546bb955e16fa147c28f121600dc019803912561cac49c86890bc616fc33bc85d0f6e30b2258c4cf12550a3e14789231256244c22fc4cf19dd0a3e147892708ea00d401c854309621f9c44d8777125600e4147892708ea00d42a184b1172e22dc2518d8f0d120f663958938877f24e41b2c72b12550a3e495828f127a128c01b8039077e246c1b2891f1d6e209c42c8b450dfe24d21dfc037006a00e42f286e51132224442c8b930b7a1b6c6404365851e24f401b80391c56330c496428f8b6600dc019803900ce24ac26d83a50a3e0d2439589390d120a3c2df885b100a1c9c4a08269125a370c1e1891a851f175c2f0892d1b86246a10ec4a31d6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29244718993147a1cac52282a1063a29042f18689100a1c8c5638b350f621f8443c8e9522ea1afc702865907b20b3a563c99305ea26bc51e831d10b6282c021872b148a29043448baf13c2178c5248b8f185a06ec0f68e8b05ba27243788c7319f9216e39590b1023520165d782f5135e28f43958a45063a290434485e30542292445c8c9721a6120e9428a42863b27845d78a3d0e56291418e8a1d1492180417a89af1326046c5058acd11563c1c02187851b5e209c47184830c7e2a3438689c9061e2de41e184cf145a12cc3c3cf3b0de5120e5d78a3d0e56291418e8a1d1492180417a89af1326046c5058acd11563c1c2fd88e318ce16ac1a481bb171e1ed43d8880510f2379c6c0838108a6351c3418e050d510c763008a3d0e56291417a8baf1492136c70084830e220bec4fb831d0e02190c52144838c7e278418eca3d09b6380417a89af0e5629141508baf14920bac4e48a8d1156325c0aa8601148a3e343808a0b148605142fd90d28343184c18e81051afe22845a9870503422d741028f55087d06860828d7f1142079c141827d1d4a184c0d0843f19950bd63c3912b139108ee0f1861b05ea08ec11f828d1db2120c60791208f0f1e1c8b384e914791e1e5dd8a1d1766282c30d8baf1492238c0278ac7147a278439582ef148a4a7c51684b310b61b7461a91571fd229040f6838b0bc2350c3c34bbb93c233bc26d8a3c9767278417788a714792ebe3938a3c96ef25843ca8c870de52dd63a28ae503e12dce0cc80f702712d7691a85aa96a717fc2094b4d9b5a31e456486090d3e3e4a59fc38b04b925764ae8d5696633e0c0c182de96471bfc4f4455d8aba39d2465c4491f2d07f694781f903fa232c0098f6f15812c7e96989a0849f004c6ee85c301b605e412783048b87170c734904d06f52c6e17581e517792c4e4f490ad184a21d643c887518722bf46e54b05834a073a578c915138d219e27182f70e411c7e26f922485b3038c433871f05b12bbe34489148aaf01cc2ab42d985e60b62575c08109352ba6045808723492b9e17d8b248bdf26b42f78a3695b3202c3a74ad7875235124bcc37512f12b5625e8e0b1cd12abe50485fb146d2a8650685e914990a064d189c30bf6274a107c281041d2a5e0fc9088952b0b6c05c4a8980de482c13e87dc85ab038c17484cb05a92a1e1c0920894fb185c4c0c2e71f3925f607290f300e915363798e44887f2eb492c8f5100250a1e30a8dc4850b138425042659476131452a40038bbe000c2bd868917e61c8c45b88b5187221842dc842f18a9000e2ef8b3f183a2ebc2ef84b1101a1d3c3448c5522ee31f4386870b02d2099420184f507b2000c1f540a9850a0e94054916a850b2b9c142827b050e01cc71586ff06da0b5c04084931fa210fc2a7854d002608044ec443f8a3e10fc77983f8887f147c21f4083828a020a1b2c1e305ce0d945de49798ce616c24bac40d12dd25c6136896f82d21d6a4b6cbe912c925a67d88c5a92cb0fd43854083810629aa4b1ca73180e29724b0c6510c9e0f0a4aecae50e89256683984bc92ab00ac62183c292a31d043a2494d97ae29024a4c97714ad251639c83c29283215459486a8927b1bcc1e1482b905612aa41fc9b504d226ca200d1330a861004522474b94ce02cc699883f0e96477a029c0531a4d235e0298a888b47014c46b40338066014c2d143c78066014c1e341578066014c0ab493b80a640b249cc03300a63e9a1afc03300a60d7a220c053088124d60298aee843700cc029821a8fb3014c01987d884f3014c01982788d1700cc029868a9267014c0198a969263014c0199302925b014c019930890db00cc029886c925700cc029930a924f00cc02992b484cf014c13349238066490a48fc03300a6406a047c053011d0d46029803306a100160298004923b014c0198dc0923700cc0298c4a923300cc029922e922f014c019922a922700cc0298b04921f00cc029891c9217014c01991b6920f014c0198efe91cb00cc0298eb880db014c019806c906b014c41a489780a600cc90b48818066014c8dc47a380a61e8a35bc0330d6d21c602991f6801700cc005485d80a635b242dc03300a64432425c0530066225a421c05320dd201e01980531aa52006029803310851aa601980530d511ff60298033163d1f9e029803316e51ef60198ede8f2b00cc0298f1e8f1300cc02988708eef014c0198fa082bf00cc029815e88f700cc23d402f8066014c01742cf80660b3a3b8c03300a63a023b3c0531cfd0c7e029831e8ec7014c68e442d80a610b23b0c0331b411d7e0198d708ebb00cc6d4475b80a6373239ec0330e791d0601987408e7300cc39c474f8066014c54347458066014c64146f380a600cc3b344b18066014c3b844af8066014c3b040798066014c03c444d80a61d12211c0530ec501860298060882b014c3af43d980a61d721e1c0530eb50efe0298d6287570dbc211431b87162e52147c5e9170909ce0198d86844b46c46b489b281fb03f4658421d8c7a10547dc41d38c124bfa0cfc4e723ad05fe7c784d9249105265248a5f145611bc0ca8cac82573e3c75841258bce298a090ca450a1a289a04dca3b0e9e28aa01cc9ab0bf2289a01bc0530066143423786531cb21c2c4518afd0fca30740e9403581b605240bf40339226048404d893d0066) (ReplayFast.packedGroup 6 0x3102144c4af0f35042e53880e70642492c4de82db051226844f7810b211e0bac484890101762864745804303da30b43da8b491a86047a190c73309b60b6c96d89ee85b70b6c07383f3076a0c821f9c3f3137a039c52f8a6705b629c411d85d70ae634cc14489a111fe12dc7938e1d087a28ec6978bfb06be353225bca6714e20a842eb8d3310b230e445c88791cfa334c35f86f30caa391221ec0e7251a137c1f989bd14e2297c6998381097614fc39188b9192e334c66d905c87e70fcc7e189ee87e70b6c0738321896e023452a42db8e66039c69982db0dfe19ec69e89ef05d6404216dc0e71aa10a26144897f0c421ccc0738a5f051237dc533857312fe188469985d5226e28642948a3b0e9620dc1d28c4510a90a2607389ef05e20a2416d83211fba1ccc6998e970c7e34f2190c0e714be0b6c81f89d7051227bc178829708fe356c11d8a67137a039c51d83211fba189a190c0e714be0ed430f8a712512212c45b42db93de0bc407380e3217224240d98e8a851327bc178829709c61834303803b0e6618ec085c0e702aa1c045dd40e794aa0a2430080e7221627ba073c28914aa1cac538860101ce28ec2758a191342042c4de8acd1172281438187010476051438a410b8512295408584db114e3802085cfdd14e213ac50c80e7147628ac144860114aa28144f7917b0e06442c4de823b0166268456688271172042c6fe4289940a039c38180b314ce0a2445b8ce3178d0a2652a80e709d630e439587011d0d04fe6a388150d062bf438a410ba54e1c52073cfdd0e66039c53884eb143214a426789a10216180476789bd159a1e1409f8b7913dd04fe4d084eb1432133c3009275157a3b3c4de80431c0228ac4eb91a305f603240d98de08217133c76780e71456019c11d846f09d628645388a670bc234cc29489a10b0a26f4021810b05722a7c14489ef027e0bac1c08c1f1d1606ec0f686bb25a50a264de8a71054228642f088ff116e22e43d88c39192e2c7c70e91bb0d7e09bc2058f71082904fe2678d3325721c8a085c4eb0a52268450c89bd008634cc0738a2b13ae032414480ef023e1dfc57e810b07022cbc7ad410b81ce28ac27585291342275c06489bd1432010c14480ef023e1e142678067047611bc085813e851313ac0738a2b099e14a44d08a1900ce08ec23789bd0086275c064810b1a6612f425f853f07023d7c09fc4eb143229c453385e10a52039c59a88590a7204fc2d781bb163d042e1a48d2d01de12f473d84be81cf1ccc4f780e70c0213ac294810b05124c8444742898992250c1758fe325960db41f9410b8992042c4a18fe300e62c6c502410b8216132438480e709d614a444783750b4a4bdc1448cb9166215c42a88b8d14090a2607384eb0a52223c2d285a11342186c4de8a19008632ac30085d50ac23e3c7e2838105b60c84144870485b726f45338a710e02417c29c81ed0ced042e37880e789d614a42648b250b860074073870905d6042c2b085511972093c0aa410b964a0bac26487090a522b047e282db021634148048375087a09ec7c780751ef204aa13dc1db239209ec0dc410b9656173456a8ff50d56076c09540e78b8613ac2948b250992080c5608fc5021602240c184671cca3e3c8b591c901ce12547d14203964a15842a885530aba004c8c482031fa2331417d45c389d614a4592804f09922f342b085510aa632e46df92870026020444180db06f6462c2e182fb03c207f411c4bcd964a2b044f782ef05d6469c08348a785de27ba0bec17d00cd13ae4f78a55114e0bbc42d429189d6309a0dbc291036d082e0d9820a977705148084bb38ce643fa5d7c4091a712c563dd874e928b030c065894495e728348ea8a4c958f0704160445b8a1202ec7da416d827205b405c43a18742116c1ef4ab38be6071c58a4685861a0b1c74880bb0b360d2434249838476291c3748893165227dc4c18a83a41a159a4c1c23b148e1ba44498b2911c61aa41878d0d0ca2159a4bbc30f04d63432499c6e91122224c5948c4308da1ea45f689331519201643786a88807188c68d423b82aa1c0420189c905ea28fc5218baf11b2292451e823b135e1cac5228145249a334c43b84a505d62782201ca43147a201417a8a3f175e292411d89af11c649343438c8b1506211c5528849156622ac43b8abb037a31dc67d8e5b08060c5421383c30f722024121800907d524be346874e84772ebc11d8a4122f6278211dc31d047648b452482f5147e09a4402c72b1489157654d855d19710c7617a8a3f147a136c3958727148a2924134892f148108ee579823b063a28744028a41147a136c497d2db13c1201652282f504d228fa3f0c4c9153624bc29d431d947a1c9c18e89930e56291427482f905ea28fc52482691e6e290218ec23b0fc2272418e8a0b164e139451e431d863a0bd451f88050e0e11fc6fd82f5147e133c4bb8a2c900b1f844e482f5147e453c5878a451dea29023f0cc8f04772ebc5244133a032078c896823b009e04cc4c142f585ea0c765798a4485eb0bd44d78baf0d5a1ccc18e8ac71482178c3f0431d975e1ab4399831d0d12201452047e1975e1ab4399831d0fc230e45638a4113c234a41788a0b0a5228b41c58c470b7d2b1e18e88058c02442c4f047e1975e0bd44d782a1149221e48698ba914850c7617a89af175e)) (q (ReplayFast.packedGroup 6 0x66c4cd85fb2029039e019910b081208ec01b813f076e1434019872b01ce00dc4e189c7191245ec4e7413f881208ec286846f006e12644e189a3138e261c0218a9f027e030418d881511462eac610431b8a861f943d4874f0e7e13f209fc54308de0c6c5ca8489139e0e0409f4499847600dc1dbc50d08de0f344548ca5172e2f84286846f1322263479d84ab1b7621c21c8c601174900de01b8291881208ea01bc7070066139401b872b08fe0edc08d8ebd13d61434148902f18ee1c0447042918066139401b872b08fe046c89b87071d7a0edc30c850d137e22a43ea8ca508de262406492f284cf26fc4c4850d079a22a48a689de806f0554383847f00661394133872b076e1c0c11d850d006e039c04a88a9194a0e444bd829104750e463838f6b25b626fa148c707052244cc96d89de852314345f1916d22f62622073ca3713a60034073899c806f00cc383847f04ce1cac27283b70e0608ec28683b5006e3dac148800d072100de019870708fe099c39584e5076e1c0c11d850d006e10f41c8c39113a510f6381823b0a1a10e42a1870101b910e61f289c6806f00cc383847f04ce1cac27283b70e0608ec006886b006d0f9651892d5135900de286846f012a22a4652817d13be27942a1803713490ede593824487232f4c18688a9194a1f541c88be3128e28c40e389ac8723066c4c29231132d099e019872b0e0e00cc272826707223af48b443918c4a4bfa133d2e10e0e11fc01982670e0608ec28683b51ed62f4c45487d5052200344ce8a5b1372071c4a3429197a6228c57e88ab192e20fc150890314ae36f42f191751cfa1bcc35f86591c89099e2728b270e5609120bec029004a1232094c8231bf9042e0178598820b35bc24340eb814a05740a340dd828a317c4b240339c4e00cc23f80dd01d64b8403340eb80660374269861f0e0e278c83189b1187e0bac4e582f1155226547e3847f04763c0c23783cd115232943ea848d128e0d240dd81c71d4e292c36985b081bb037452680eb17523692075c0dd08fe019c01980eb132a11fc781823b175e28bc3a18c610e2a272c18388b7194a278c358919481d7187c14889e281cf3e6c5f140dd881208ec23f8ce5175e28bc35683d513961d0c07340338066272c06e8aa9081211fc785823a81bb045423f870701ba135c4f1906301d5037601980dd139611fc5178baf19ca1024073c30d11ce11fc11d8f031e1624e463080c3104610e443884aa80671c1c0858033020a1cca019c10b08fe019c11d80dd14a2184c2378f03149a283447380e7132a278c175812916122ca43f58aa700ca3d1c243870b18861c3c2bf80c104e200ca094c2eb08fe019c11d817d132a29348838a0d0f021ebc45a8e7d225626c416f80ef0252010c06082eb149a239c5508499259606ec19983bf044508b648c888082fb13b46f240e788fe019c781823b11ce045465080e710da208a085c47f0216019c526823b1e06292c50685db0ae6158c237847f11ce3ea440a8ca515fa22a473e86f312a9042e3838cae81cf2ebc85740dd8e0e44ea059c72701573f7439980ab0166134c06e8ebd13dd037605980ab25c2042c055824513ae039c52f903f14e2492c4de8a2b016605f411d846f076a23fc5338d33045a212448291e101ba38c41a98945123508b62b9885510ee22d454e86f319a60a84407912681670f94059414990462e5c58488b7121e1222059ca3b016608ec38a85c5140902ce51d8a7101ce22dc45c8b97192e3634059868d072210a45338149137a492c6aa4149a2f627ba059c0e714be042c5158a3b047622dc652822d215202cc0a48b971b1a0e0445c8c97192229c405583b511fe1d3c1ec8657053e099c533860d076e0e543fa880f17fa38321dbcb971b1a32946488a3b021642a40558a2b01ce297c47f800700120d4c2bb89231842165c8c1922d2496444c4eb426794e223fc7f0826716c108b61ad850b1841052645a87eb116e3294287848902ba13f2055c10b1456039c52f88ff143206544f78409047611bc0a4811505e208b44de803b1fba29c452a84e90a5228ec0598e63076e4c4c055850b0a1e24f2055c46f184220545c987e5095613f40558870876f11bc42384b7109d08b64f78149081208ec50c810b1456039c52f917b14ce15cc2ed8fdd1a66295442b8529147505260858a2b081208ec23789ef01ce065450c8a5f11fe26840a489d7259e0324245881510a645ec533843d0bb60acc15a822d03da24645b1422d85de0b720a4ca19021628ac4d08409047611bc4f780e7032a297c47f82eb02923f2c8bd8a7110be26f4021822d03762c7c54f87af10922c241db8d91173a122c2bc808f01821ce2116c9ef02160bac73b8b36829327bc1758a19021628ac204823b08de039c0ca8a5f14ce15cc2ed8b57076e208c42a85b7147613ac0a487cf211639dc0bc875703da07ec5b1838124ae29520a4c4eb081208ec50c810b1456299c4f780e714be176c175819508de15cc1db88230b6e28ec0dd8149245a133c5bc822d05b913ae204823b1432042c5158a6713de039c52f85db05d606542378573076e1ebc60f81bb029248b43958b1e896f2e4c58884ab218a122a144c289032510f60858a2b01ce297c53380670ae608ec2378e5482173f7408543f38f7a166a190d2e101190b6e9148c790aca) (q (ReplayFast.packedGroup 6 0x190c72b88a91156228c468898902aa1f544328afd1d061c0c62a9155063a0fa41f384f709ea1d3c75a82b30e790036033872b061a136c15c80770126055438182f50e02006400680b5022623cc4db82a10bc600dc7658659027e22d445c88bb16521fac64b875103361afc7178513089a10548b187910f3615142138193116e1f5461c8e1d08f614047418146827f39f438a872322c628d429f815b1972359c7348ac08227395c64e88a9114630e457e8715135a372c6e19116816b019c03b80930e5605543818701001a0bd418684db11ee29a40738c390169039e18688a9116e2f4c38680970a26258205ac7d5172e02d46f98112816b15ec47b8cb91b8602ec50a911705862c0c2c1838512150036395801902aa1c0c17a830d09b60ae428485311f1e2f4c630825f115222ac45188af0a7e150c2a287b11872325c4328afd0ea2025c3a787bb016a003451b8a691582372c7348b9f222d02d605a89ad136e12ec321857b22ee0e0475085c0816b0c345c882a1193a45d41988a350cb2359c1e181911335024e03b80670e56136c53189b50542055404985090e022f4c00c8a611156190c64b8cfd0d7a175488b8e0308a20dcc7e383e08127019c39581550e0226d4531801914c2190c67e8df3222d01de4f3872b02aa27ac6a089a480cf00cc0338a23012601dc0738033016a00cc4d58c9d024327cc3808a2481cf00cc50e872b0242277494d8cee80ef00cc3838076812f39f437940938066024c3958a270c862ea4512409397a6228c57e88ab192e00cc0338a1d1446024c5108097016b1cac51340978066025c50385e10d124a246128a1b1356117c4ee409780661394395811b19de2772049c0330e0e161403bc72b208901964e880c9133500de14f92d080670a4404b8037027e00cc03b8529099e024c383846f0a1a02d445488ab114632943d88c9715fa039c5078a5b132e121c1e5806506960304063822d161e2c1c52b85d51b7a39f45ff9160845b296c507850d08de05f442f89b31556010c5c78c2d0346244c39e92d10f4e355a073c037027e025c237850d01ce2c3c42f822d142a26a43298cd319521a34784826786b61532116c50d1975039e3838aa3251902d6286813f0126259438090b680ef024c09f8097006e11fc03b82eb016a28dc5188a090812194c2f68359047612cc6ec850d115232446528d911802123205ac09700ee0bac16f80ef052212ac133882280ef02d404980370e0e11fc204823b096601da05ac13f13d5024e09f80b513d6025c01b80b501ce180423f8707027e04cc8838f870122079401992a10126133c94f8cdf059a0b24116823b08de14345d487070e0a0a0425e80b90a7e050c27e87e9115a31dc4f442819baa3dbc7f69189060908b626786010dfe2d3c2a592aa81270a4405a80e70c02024a05ac09708fe04fc01980b52542019c11d822d0a86055413388b5250108b60198037012e02d4950813f001a14a423f8067047604cc133803714661a240aa89ad054204fc88b887721a61c0451a40b5812e0bac383803708fe04fc0998033045a18047008ba123364a7c2b481bb016a08ec13387af050228dc5e18991171e26b205ac60105d61c0c37f80b5082e141a140c09705d6099c4118f5c845b025c175847f006e04fc0998067222e307c16f823b037603bc14089b9133a285447b8a630086099c3c087af0ffe22d408f82231cfa03040f7822c850311fc033823b04ce025c23f82eb006e04fc0998c1f0376445c3d788551162055474581ed05022fd4380899a8503025c23f82eb183e06ec01b813f222e3b5423f80670476143404b82eb183e06ec01b813f222e2e3c3778701136d099e04b8b0916521aca073c13f13d611fc033823b0a1a025c01b813f02662ea429b4093827e11bc2868f1b01262ea40a240bd8aa2461204bc0330e56102405e803701ce217c04b8a15141e194c41240978476143423780e704ce02f401b80970a1a11bc4e68ca313a5025e23f9187012e328c4548997194a2f82073c03704ce039c05e847f0e0e4b8c8bd823b22da3dac237850d01923e6c1e5426781ce02f401b870708fe00cc274872b001a14a413392e325b608ec94691330a1a32244a44267806e00cc3958529001a02f421e815481cf00cc39580bd13d6102401b8707047611bc03bc50d00ed02f601980e70e5602f401b8529081208ec4df8f0d1311066e63b88e081cf039c09fc72b0065039e05e8409047604fc07389de827f00cc8c6826681cf02f4204803708fe0e444f580370476279c64489da817b102411d803701ce180430980bd027e270c4e389d31912273a09fc03301ce180405e861b0c26102411d850d006e04fc0cd828109d20bc418683cd1152228c4578ca50ea211bc2448dbb0176032c670831b031e432a140c991131a32244cc413f822a126205ec0e70c26102411d8037006614a409f86130a1a11bc1e688a9194a02f45f0899c817b0f3445787511156325c186861b0c26175401b81550e0202f45ff8281054233f486986bf06621964509899b08a606448b142819e1a261209fc0e70c26186c2ea8409047614344d183b713a5039e204823b0a1a00dc01980e7099e1cac677813f1346274c14083b785422ea44e9801913a2429c66c90d2827f00cc39584cf19de442c01b81550e0200647868985131a) (ReplayFast.packedGroup 6 0x1444f3870718ea1b5202fc9e300be26fc0288f4d003227ba02fd2d700a20bdc85889db00be277c4f386ad191208ec4f184db19561c0c4a1871101523f8a02fd11900a2279c03d861313d61a247a689ef00be269417b90b113b617a4589407b85ee03a402f8b2505f60bdc02880e9216201ec2ae855b024e3e8c90a412785ee3e3c4f1407b964a132491d849d059a16b2028c2f700f6180409381fd00a202344f1407b83fa049c028807b01120884101812d13ba13244f18553049a11944a1871108ce060c29a8fe324ce399424a916a8407080c028422180be03a402882fb04071bdc26789e283fb014402f80e90e4a181c4f7803307aa2b9c4ee412780a2017c074860d187e0bec1ea80e900be18340288c3f07ba0bea028c9e30e56014203dcc7500be03a44f180b30066277426d807b00a2088404680bd0c02380400982fb12861c4429a871924ce49dc040405180f6276c059803313ba1c1c4f581270c0207f47f2805083fb03a44c489df00be26942fd8043054216cc4f092bd0aaa398c45b87b112b9049e074898913be02cc02f89a5054245744f085550a8622dc45a88b911761ec45cb8b29159a1d445c784ab0706279474a80f1005e194c709407b816600cc4ee84db13d603a402f804d134a23441da82db1202277c17d8ad313ca10b42aa823b074a0d245b38b2280bf278c09380b30066277426d872b161e26fc0fe820325c2049c059803313ba136c58789bf0e5627ac0fe89e5151e228c57e89df0e9a1d3c05981270066277439589eb09b62c3c4df81fd13ca2a3c4518afd13be1d3405981270066277426d8b0f137e0c3407489890e5627ac0fe89e5151e22a43ea8e8311a21d7440587ef1146277c10183b50fca22ac4328b971922194c116807b018a1674159834906a237fc248805f037a241c4f0422d8166049c01989dd09b62c3c4df872b13d607f44f28a8f0f7622ac43281c9038227641218f210969080e059830d01d226244f589e5151e22a43ea8e8311463244329803313ba23444ed808d0bda277c3b881c11b261d3c39e875d069a165a0fec127016600cc4ee84db161e183c39580e92026013c688822d044202f40fe820f1f1e04ac943820315a908b6093860f016600cc4ee84db161e26fc688863f151a228c57e88a90faa404c186872b13d608444ef8a971b261d3c3d0822d0a3e3e3c674866f028908b62c284db17364a1c24d82b304be02ec907412785ee278c05984db0e561c1c8b4912d003226fa074c0e9045a26fa074c12705ee219c16c883301d2187c38f916885b30bdc43389e501c6049c37885d509c6188479b89eb13ce15cc660849d0a120b641a48a8513dd08b609386f105ee138c17c8f3704590be609386f105ee138c17c8e01045b08b44f142f9934a27947a689ef25aa4b5a093c2f709c6049c37b42f793ba04b60198390824f10247a689ef09c60be44d282f7137e31d44f592d513ca278c0938355025a2e9c460412785f2269417b89bf1e9a27bc63a89eb25aa2794271830d13c2278c1168155076e36fc093869d13be2ba41048c5d16ba22d431f8bd8876f1b8c2848f8f0e1e45ac451837315fa049c380808324810e4605989e286ab2dbc08d40b597a62db41868b59058e1b7c15984fd09f631840ae8433016907ae0f58a28863b20c44548f2885eb14541ec42bb943a032411d8a4716120bd4244848b06960aec36e8f2e8577287428b87d31652238c41481a705760ad439c88350e190bd643087d311c6287411d8a4701920bd451f86db0dbe11c42398e291a060b141898391148a0c741aa83b7123a185c4d7431d96120c721dbc1bb11c60d241aa85b1082a018431f86650e82203452181a50c6a18dc2198c0887231f4c50e80c90476291c36f82c5037638a41898d0308e611c436d8b291612238c17a8a3f0bee397c7838899063a24741ec841510b20d2424089af0e821c2c0d1863f0b621814520868b0b750c7611d8a47143a032424586df1e5d0bd62f883590dd6224c584848b10f6145c2f886eb112622644248803078d0a06266828085e3104c34c85c685230c4487142818746182460892751a9d019e14882111f620bc41408a57170e104460588930fa621240e388ef061a197c1608e91058e0acc15a859b02ce239420a8a230e820d34508806714990bc61408a57038e0bc474988a9063a1f4c449870d0dda0bd218ec1c71d223b944b982f594ca1c9453342f1861a0b0a140ca5714c60a04532866d0587299c37e89fc85232994140ca4d045b0064059406789b2019c52b81c70dce224c4248b290fa61a12033c281045a1ba4533806711250a06116852f149908b69238a4c833718541b984d908c604fc1f081e1009904fe26c8f8f1b85044e374889115a21bca06cd0b3136902d65e988a30fca0c343a787450f1a11ec27e80eb1e460ad40a3409390aa22d46e5407789b633bc42d401997520062033c5090e91006600680670e0e0fd454688a315fa0064395803787a6421c01b84008033006400683f5151a22a464882b90e56141413491228033003452b8019120644a200cc00d00ce1cac1e9823b07ea2a344518afd0e0e006438a9133006f45a47e1808c801b019c26d800d19de01dc01b89e680ef186c06c8d10806f019c26d800d19de1cac4f5830d00ce00341088bbf09b633bc692923f0af6)))) (q (q (ReplayFast.packedGroup 6 0x1d6c28c826b053609bc1a842138476291c12c8a0b0bfa0bdc51f88e30dce224c44c889d0e522ca459a875114922f4c546863f0822084c3ad8519038609ac14d8351907a3a243ce819284270c3411d8a470bfa1b9c44e87511132216444987d311c60a440b38889058e366436e82b50376084c6bf8a41123216f217bc9f704b2282c11d8a470be20d442c282f686e70a846bd81c70776348a1a8c9f706471bf4524431d85ae0b4c0f190cc85ef1c0418e42598646290411d8a4705ee29142ef8373147e15cc1c6825906a229221c6ca3f1482291437c83ec86e70c8c520823b148e0bdc5228a1d06e618fc1c686790cde29240018a42871b04fc50e4373827e0dcc52085af09b208ec52381bb03ca27248828b9f14fe292405d8893061a252a17bc3231482287426c8463071a28fc30a837307c20e4417b89af1b86012c7c7819b0cea37121c8c61506e637bc521846309b20f5c1c0823b148e1b9c44c885916050e3611d87291492291c1918a410bb215cc94283518476291c3738893165221242c288e3148625947218c0718da25c2191ca1d0476291c03189e104421ca4524832324b623645f48a8d1fe2272218ec23b148e28fc373889310922ca4015831c8647088450e8729149208ec0318a3f148e26bc17b8c0b11262124594802b250a0c7611d8a47147e238c521827512ca301c4ba893e8443096411042e38e021da212cc6fd13ed088611d872e813f1c041fa407f8476291c374853f00fe088418e8351013e096452082e3147e1824231823b0782224c594802b13c20c8c50e84d924fa34ac22492990026334417282df17e2062454a835581ae020418143238476291c51688e3243607f662181fc85c708ec5238a2d00c62874543882084b314fc126889115fa338c24140af84b22baa04fc3510476291c1108a2d0a7e238c50586e91126226444887d310b22bf45c98383013e272418680af148225342f2838b16f61b6c23c85bd077e3d645ba40af86a208ec5238a0b0dd2224c594809f13922a3418e89e100fe02bc1aa89af24b6405c19140af8a7e08ec523831d06a2088451686e911222bf404f89c911262ca454689f70e462e4c03f80af0d26159a057c5b30d5a1d14258877b10e602bc34b83810c5a482413a409f8a7e08ec523831d06a208845168a0b0dd2224457e89e10e462e4c44c885911262ca442486ad00fe0b8c2d98ff1135e17f41aa899305d2140c2128449096248244398a3f013e1a5a1aac23b148e17f429f831d06a21ba44488afd0b661c8c44c8803166a224c59486ad00fe010c6e987fd0e8a12c41c08ae510e648246ab8697147e0ca460342e3941608ec523838311c629044a68ccf0bca0e2c5bd86db08f203bc2de81ed077e0b8c17389ae86a3399c18ec23b148e1ba4522853f11222bf460e8482844308844f042fb8aca1b62110c9f705f6175411d8a47110e01fc29f822109722bfc3808a4114862c5c67142218476291c80582e5135e081c11042fb8476291c443853f0dce316444889e113ee2bf43808a430d1e2904103930705c901fe341823b00fe291a17cc47910510b3611d8a470dce224c4248a3f11d22ca44718a4307ea259460382cd1c850bde11d8a470bfa179c2f98a0b1482018c51f42d98cba0f62166cbdf12e10aee45b8b4104990a8e5998aea84af15cc54e892c8443179c52041d18f8a0a8a0d4c23b148e17cc2ec89af24b62902089c23b148e264c374889316522c2423f81bb02260aec1868a8d14162dfc31f861519cd044e2c2822b094608ec52389930dd2224c5948c4311222bf444c885910062184471811304da0f0c21189f70f4a073c58281a90e02260c52187950e4610c431c41138b0a2ca435681bb0476291c471870f1a1a18fc1378d7f07860f6421185a314821fd440887a50af607440e785e70012069c0d18e1d0b7a20a4348848100d60e4a066c8e304de11343bc83d910220f0c404823b148e16542c885850e0e23642c58649148a1ba444c880311262c243d1875f0442122c41480a70226033439c8a2d00d6282c7758a4104ae0e344c1425791322164448879316ca10cc1f741138476291c686826f11c6044c1e1424d84761ba4523422b8476291c5f48a8313ed085628a89290dd2103c10a88928443165423b40cd8916431c06641fd8dd222443d4886f1279075e5158bed1451018e3018b6f00c6199433581fc821f08b418240638c063e3426f81d7203a018c1b991dd021e2dbc7cf8cb31116036c66b872c83af180c1b9810f00c616b41ce81d704563fe2031c60316de043c33e806306e619c4739888b23ba08b4110824d073a036c659852b0e090936087860306e616b45b792091ff21b1468c42218e06080c8ec814f0609080e22183fa80c705e40318cb2821f180c7c684e1203a4c041b985ad16de080c33e8221049a06d40d9810f1f5a27e438191930ab2052c182817703190936110860316de080c33e8f8d09c2137c1b98d5f01ca127c031907a8443180c5b782030cca19f4338837323ba08846af80e50a92127c3828173170208b68c482568443180c5b78203040a1b0c7bf42038c063e3426f901d0e6907f67c684df203a1cb20ebd01d06e6180c5b7921d23b210ec20d412d83ae18147b241278d321b62074c18b24d102a62f28c4e80f72dd45b1405f8a220c72028c39100be) (q (ReplayFast.packedGroup 6 0x274435c887515e1015600684db05d601547c792871faa03947f1405580e62c6a01bc00d003200cc26d870700fe273452b872b16f236f452d85d5006e26cc04f8aef184a44cc43a870114b100de3958a5b14ae3f0c02a808d191244ca019c00d09b61c1c03f85850e020fd40198019196e02cc177872b0dee3dac2ea80ab006d02ce03f872b0165024e15680928167003438080330032161426d87071ed62de4313817f062e05ba019c58507ea136c8bd872b028a00cc059811b028a16141fa85430e2a037445b88b50a12324459484970e1a0d241838e8509dd046e0a2858507ea28dc4d68a3519a610e443b82eb094902ce395832080671c1c2c285d510be2f745ad85ef0e2a00cc45a8bd913a502ae57e8cf280671c5445a88b91652325c54690fa801b1c0400680b3015600cc4d5824502661cac157811b25c24112157c033140e2894513917d0a52190c2fd82a1131e309467e8cdd10f2271418387b105d60abc16842458e0600340598133015600cc6178a2513560c8c4e2872b048a289c1508a070c8617ec67643238e0601fc05980ab006604cc50d8a250e56289c321906707a10c7e5bb8a8d1152228c3ea8b970f520e0c3bb874e81671c1c059831f143d003637e80ab006600343958a1e801b00340558033186a0bbc099904525b6183c8ab910b25bd04ce0558033143d00360558033186a287c67780ab00661394395800d02662712006c61b19de0bbc88584e50e5600340279156863f00cc17cc6fd01550bde0128027058d0b8e0aa8a0282cb071c7728ab30582059404742cd863e0ad417c41ab83e206ac0048bf884eb08442f38303188e2fd212cc30b0f823a0c07a424d864a1d3a11dc6db0b1a4162115c2b50e8108862dd85bf0afa0e4a03fc07f14790736373889d0ea2224c3e9805b0616362406587e30dbe0acc15a905917aa0d641a581630e720cc43cf82a10399055e48c85b882270d641e390c920b232540618157108501fe03f86ad0441033686380cb0b2a245a03fca4504762784523928514860934251822b0dce2264448885915fa01fc5058281148215ec67180a3953a200203fc07f135e278411d8a4704b208ac373889115fa226442c8803049a4a1452180a3130610945aa869318b210d458183c51482010c22b899280ff278411d8a4704b208ac3738893148a028c3e9824d019a28fc03f861723a6264c089894713022722115c24d019a28fc4f08a450476291c1158a410502282c2fe803f135d09369428a4304b2028c4718a2d049a224c4488b2915a2148c495422b8baa033451f8a4504b208ec4f080a3148e238c2f285e7141626bc1158a2d126627dc1b289c88457033451f8259047629144f080a300fe291c8e989930dd2224c4fb81130fa60d944a389c8819b096411d8a470146238c374889311222c2459480cd08da015c01581a995a21aa2066c23b148e29144f0825901461ba444c880311c628b4115827513260b8c520828114160d642f880cd0db615d482c8a430182496c3ae8117135d033611d8a4713c2291451682e314820a0450585f104b2028c11586e911262ca462188490352161460d8bdf059a033492d81bf135d0b8e2b9823b148e176412c80a304561ba44498b2911222bf444c885911c600ac54e86a884eb278403f91d2835309641868585148a08ec4f08a470146238c3748bed1a1a224c28b85150cbe09d442487d3078606a446993150ebe3c0415a88e5057741c482c42599cce2912109cc1911fa122c206835307861d0415a8d888147096410983511132084c35689f705c608ec52382591416084c2fb83230542028c2d98b3513ee325c17b8a3f13c2287474e84530e8a2b946ab804313260e3415d89c88147084c12c8a410d120d4444c889115fa1c8c42c80a286a3282c11d8e5f148d028e1098a410d120c8c11d8a4704b2282c2fb8e1d0d5a08443158a1d05ee28fc4f088e3192e200c74e8c2508a61154167863f10021fbc147838b17f61bb436d86dd0e7a0d8444985ab1522028c6f387d30376264c162838d13910c8e12c8a0b0476291c10985f7143a0bdc51f89e1135e0c8c4e4898121d20b9c30280e514821bb444c889113ee216457e83511c9228b41d2c4c51fc50c8e4fb82bb85760c8a1a8c6890e9a0e2c5c285bf0afe2dd215dc23b148e084c12c8a0b0bee1b9c4498b2913ee0c3467d856684270aec50e823b148e278410989af04b2282c03f83511326359c1768a2d049a22644018cd514821794787838b0de63d8c3fe4351948a0bdc51f89e1042626bc53e89c90476291c3948a49061a096450588e30dd22fb46868893113222742088b290fa6200c3a88351106a1d6c28c86f306fe09ac137883916aa290c16387f124b6046452083918bca341a1a8c30d00b606440628d0312ce0acc3e387a10399084e52282f7147e278411d8a4704b2282c50e85fd042627241c689930dda224c44d8b2916921ca4524835106222c2c387438d89ba0ba439043518476291c12c8a0b0bfa1b9c4488afd1132200c4498b2913c2291410989c905ee287447183510e1e1c2c183830f1d56264c021838d082a01843f888131da2341a1c6c5fd0816103c64f43518476291c12c8a0b0bfa1b9c4498b2913c2287447183510e1a0c1c187896f1d5624ec2068c9f13250d462fe86e7113a1d4444c8b350822) (ReplayFast.packedGroup 6 0x153e489827e8a9b0294246454b829a0f721a2c3451be1152639480aa8a7b138c25e44ef8dfa0b8a248c0ab064a1ca424844cb9e860db42658f431982107427790a502e60774069453b85a60b5c0f183008a732ed486d8d668a6f15ec5fa8d2f035514d61b685a88a6718148a9452b8c8e19141e145298fca18ba292c74f101615d45588bf900120cec5818b450bba2dd2291c8f1040e0b7617f82dc8a4303246c48c3d005a0f0c2ca875f091511ee23d84148a3f48044dc85fd1429124616d82ad0c82080a213c49113410a1e16d86430559066e51d8297104228aa09fc13f084e47a209fc19b027e19d4143442b8dd20912203c6e511262c242158efb080e2002283c6b908161afa282c5f123c5140e26688871eea004a27bc88723a505262a18148800b1774002400185660002178c5ff05e10d0e36e8342879711bc1e541cd8812073202cc5f700b1000e321800289e7154459544ef89e614ea276c4f30e0913ae279853c803713cc00d43fb89e60fea1fbc4f307ed0ff627983fc80ff42fc03f415182a201fa274c52b00fd05360a6807e89cb153c03f44e38a9601fa26fc52500fd136e290807e89af147c03f43f187e201fa269c01d07523c12267c6ad036d052623a8148886f0bdc41a4005801210da000c00100090bc633282f0899300745ae44b788de2a7a25ac8dd126112ce0148916839b476c71641b5836a0b8a02cc0590399126623a8b3e8137026c14b446ba5ee11aa248d2ef052d120e26580fa84bb11d412e41118c12044223cc341244111de81b829688cf470c14b409981320bba232c4d91685117e30b91fa88ab17647cc4451804a25121b2c61506c90d7e2fe8c9e833f067c1eb432b86560d7a201c2e90805112601488e4887b009c3d1400b8052002a21dc88721090e8630483a083eb021c0fa4439898e35f2216c6c118c9109e2708ba68837180c36744178c064872153c623054d05662ea8158882714cc707440d8aa631a2204d1bd052d100654c829687db29dc13b43c986820f221f2d25900610f76283807e85c300cc4e042758c4618747b541fba3a6221c0fd810105da0b82069d07301a50036006827487ab00346e34355801a0d5218ec00d063907ae00681ea83af00340eb43d3801a39821e2c00d12c50f0600688d68777003448643b7801a37aa1d7c00d249d0e0e00691fe86f300348fe4361801a345a1a8c00d126d0c9600691b2864700346c54321801a0eba18fc00d20e90c0e006907c85fb003417e4301801a0c0217fc00d06050be600689ba85df003447d42eb801a1cd216dc00d14d50b4600682fe855f00344f642ad801a29ba14bc00d14e509fe0068a1684f7003451c4277801a28a2122c00d13a9090e006899e841b00343154209801a2992101c00d14b906de0068a74836b27f466189fa834300343984099805223ac47788db11be176404c417f81022bac56d849c82df188c8f2415787ea42720aac00d0e6d05160068fee826732dc8f5889310c218d44db8a591dca274208dc00d14e629ac55a8a5c81bb0d244ab40d381a602e205ec4b110e502ce05883e904e502ae0068a52813f270453c8a0481270034397408d9c3618f2041c6fb00fd0036006815480ef1bfc03f4055836a09da028cb15048500de5ae869d15d20822019c70300fd00360068050803306dc182400d8e060be401b8707003200cc006870100aa13248318cb707ea292c5278a4d13621774049405587ea1c1c02a88b7116a30e45948da715e64274175909e80ab2ebc87040378e021c1c00c8733003200cc03f800d0c260a5c01b8da7149e2834526805509922ebc517928b19c50156526857b132a2834473870716f2418c4e589b1061a2a8407387d518723a0c70e8156806f184c8b7403380321c1c03f800d0066018c300917b0e02389c7e580550d3a35741b681a10c7e272c5278a2f006e1a0c6a383811a0233e45464055801a18043808e73040645ec21f8ad71eaa068410286751f92054c087403793960c343008063141a26c44738baf0d3a28bc1028d5d08ea0db463080a10a22144c18f40338e0201fc00c809f00661c1c84e88a30fca2bf445487d51922003401b8607052e45ec02a8baf0e46272c4738a4b136226545178a4f061a071c74184750d2615d405a859d018a1d3c0af8511066e1dda02ac00d0c0e132402a92590d3e3d542e4926e80ab181c96c800d052e45ec02684c9164a174421f85cd040a054c03b837900e6015203bc00d15361f842ab80558082043a01bc70700321cca019c0190e0e1bd200cc07f001a1b8c26d803300324b6c3958037013e26cc52d805505d62404701808d14622454380808280ab296c96d89b30542027c03f800d139a2a3445588a3192e2bf43808a59028a01548698fc71c05015652d89b3054229640a290d307a2217c16d83e4806f0034383872b09b64b6c0318601052e2de43808145006e1a7410382051aba0db4059849b0a1201544e9827f146d015605580550bf62abc03b8a128167377405e80db016616aa05ecd0922e20c12059c8a1041a0c1202ac0ab00aa190c43f827f146902ae4db89ad00ef150c67a405599fa2bc201bc00d09b618045bc8063052e1c2405e927524e6093c446812b05ca09ec0834019801a136c03f8019006e33bc3958077222e01544e78db313a6268c38082a110fe))) (q (ReplayFast.packedGroup 6 0x1bb44488afd075d0ee62ea83831302147a1d7c9f513fe0f44500428581c60a12151c2a300e90a161b7828486ab0f5441b8208864b022446542eb8f66115a164c44d1075083e07292130c0a32341ba836d00ea02040fc820e846f143464d83ca846b08d411b8623009d03ce28680f285271344149428789a2221c14389588527221c8af428f8cb20f62145cfe301c204aa143c4d124e909f626b924684bb097488282ea84bb18747c684d902a9093e14b8a6716a229c20f5c08112863f441238fe2830f3b4c30290810b5102ce7dd80b2806b00d4143817189de0a5a059d15905bd022e0f182e7211500d615780ab0c7e022c01a841d02e2061c0f080b304ed07868e9813f098a3ac43848dbf09763e0c1bd845d0ae102ce16d82af011600d4104841d0c7e02ac3948171030e0f542aa91d304860a5c327865105de02cc0f088b71cfa201a0f0c46f23a6090c2bd82ef194a30e43e681e10e1212ec2ac8013073e153a0f0c50d05de13341dc827e81670a5c327865105de02cc2a288070de632944b080c71e8d02ce14b850d08de0bbc6718d4b075e22dc45a830d064230e43f58fe709f639ac17c80b31c3a175478d41878e520a5c10482db05de14fc44384e307aa338c45b88b518722ca43f5817704ee07ac237850d079a0b8c73584fb01664acc0d6828b0526415c2ea82fa82ef138c2a888870aa604fc2628eb1092e36fc5be853911060804276844f03ba093a0b8c03505b602ac157841d0e5208241ea817705f205c40c3827682e30b8c13d813f04fe0e2c2f48170830f082413d846d052e0bbc0c3896117321bca0c3c2e3052e145c188855f006505de14b8177027e09dc171827b06ca0c840c3417782ee0b8a0c3c65b006505de13f827b093a00ca0b8c25d0065010613d871518760a3a01ac549064a05dc01a85ff04fa01cc31f80ab055e0a7404380550082022c0c380890bfe31ec23c83410e120eb423181710db1061e31f80ab055e152419285ff02ee0a7401a81e103b60a5c020808700aa0b2416d818705c50b2629a803d029a02e41aa82de829b01fc0a984ec806b05dc31f80ab055e152419285ff053a021c02a804101160b2463d814d1ce601d40b88197182200d20a6c63f01560abc2a483250bfe05dc14e8089052e01040438055059231ec65a808b05b605c4608818709da13941ee814d255201fa0c3c2770066143418284f90312061c261827a82e3022465a85c9079e05c418243cf89da13941ee814d1e660b9201ac53500690b262ff829d010e022401882ab0db2118c2b7870909bd0a7692c80311ea2004c22e92a50db105de2a49191064905c60c382e480831524192863f1afe152419282af011602ac31f85ff18f605c45d684d50212154c38484c3008211e20b8cc7b050617fc2258089196a05dc1b5834100ea3b4c2e7817118ae2e8c27684e507b905de1418c7b0896022421d85ff0592118c8a3829d00ea05dc97d81dd182232fc1188479079e0bfc0748138859348dc1bb803d0083010416482de889717fc92c803124123d445db9081074e3f6221dc5ff027e39cc29a8d7f05060a7403a812b246e352457492fb03fe0aac009925908ba1b620b9c01324b2378a045c0ab0e5202ac0b9845d055e18fc192808b0ac210ea045c08b0d3e17fc80b86d915120aaa21dc297064a05cc0458089055e02ac16d82ef0c7e08241ea8569089614a426b8f8f09d623d421d8381239217542768b030da230e407382448a5302ac16d82af02e608242b4844b04fe15ec14b864f0ca2109404582ef04ee201c6528b971872155423787cd0a5209ec2ac891309ee090a2acc1ad19ee2d12294c5432169112e16d82090af60f5414b864f0ca20c94055817308ba109415782ef0c7e04fc13b82e3100e00cc28482e304ee1854212808b00de11bc3e6852906ca0aac36c844b07be0f5c02683710aaf0ba48a04529852e09145e982b5056622ac432805107820fa431c43b988de15ec6528c390f9a244c24381ad17ea0ee45a244eb84fe09ec24ec4750e2a150c8734173815615840b9406f80e601bc2754173893a05cc2a4829704f609dc28482db0aaa13e623682ef0a8613e418889610f16086c45a87eb09fa13ec31888290162051a27cc5430abe1c3c29488a2883b15241924173815605cc394832484170ea41a3417381561ca4157849d0a1202ac16d82970aae136c0b9801309aa08241ea82e304160404121856909760e042b5857b0c9e194413b82ef0c7e107427c829323a113e62bd846f0c9e19442ac8b4509f24b9c39144f98ca2151403c86f30f7e258475083111886031c0c888ab115a1d9443284f90c711566237885512821514959441d85de175430a85b904fe25042a28c32841715a425e4173815618fc157849d0aae136c2848087021215640b984eb083a082414b82db05ca0b7c0f6820b0e1e22a461c8b011689082e19082e7041616ba2acc2af02121274055855902e7065c0b9818c8ab317fc2ab84db176613aa2abc07300de13ac2aac03305c5127628482af015618fc26b852f0a623e3c192813f0aaa359c26288f50e12127426ac5ff087d12761bd8b7d09aa12740f289528aab04fc2aa827b04fe0a5c2a18723116e22d45cb8b290b6e2f4c104824503ca35fa2aac68307aa137e63d90812411136e26d84df00e90ec61ef844b0761) (q (ReplayFast.packedGroup 6 0x226c5a488c50d5a15f400889b3132e28c45468947042a070c2d1457d8d3218246958e791ea20e741028df90d4512ce00484b314bd15a600486e911362d244628893165222444eb89cd138a271c0158ad11009159e00485670ad20d86515830d06c115a63748893165215a400486e911262ca42b7889b169223144488b091476476c85490c315a2113c414456f8012297c2b4c3f5151912ce00489a1207e430c06484b28acf0024374889b1692231444888931652275c4e689d1138a271c2acc02b15a224aa008c009002208944a786e511362d24462889111262ca4584855915da015c92883c30f521bca2b2c55d0abf4c3c15982b5089100de2ff80368abb032437045599ca2071c6ba454f89b20f8214fc89310921904353829e80cb296450980651d9115264fd89f317be27c229cc539091515064c389a31ed2270a29cc93501861ef2131c68712b606f460e8abb034a098c493452f938a11b44e3452b88de19a2294c5e5140d0ebe58481af164207aa15dc6e911262c240d78849058a241478082b508920aea162c6dd0dd2224c3e98b09075e3bc448285770477114416285870475149e43e85988a430b9c93044f78d323dfa004c009259113be3418a8688271f4c5848c3d01922fba0f5c84903d61a9c5848575262a1d7c41482b50892122c15f9034838b15d432681c50b3107ae60181ea87f71d9c03c85250f76202c3d58ea1214606aa1f7c029004a009c65e88cc854f2cf446f429f91222bf444c8c97112621841fd40098e520022036c0c91d0601b43f14267838e11bc2ba86eb0282224c15982b510922c24353859b035e1122119ca331332088615384f683d71a9c1e141af88de143c88e40f5806207fc341929d05c9020e7bb89cc80130024277404987d20f02004c6f90012104c37e8083099a099c0248a01206627f42ef909318b222644ff853f10b233dc628400984661bf42098267010607ac29086f9007e0ed44fe8a010bbe40cc2518a7f18b227fc44c88910a7e15ec42c8afd23a62a7400488008093133430183ee801308442519033009203d453f85df113219fc42c84b10ff608845ba8009035e0e4c2dc40f59446298447789cf133211bc37480c9113222445ea8c9715fa143c2858c1d043614ac1e18545101e0a7c706404994d2298c4e98b17144e11bc10884a319c6086c73e853f095e1d548e9877d0092267437480c91126226c71a8b49056a03d408f45218c3a1c7227dce7d16e910be2a2842f09f513e627184ba88f311e427c86a5110d13e623c8d9b168d11e61d18de308f113ae26685d5036e0fbe1d19272867f064c135408f8ae61c54236874d0de61d1419f885510ee2fec11587cb102a1f446c4808e867f1d3c40587450ae611b4424890510520b341158353067e165c20283ee89bf071c4498899120a2cd40f9821e893b103c2088c2083e306b40f843cf94f6224c3e988490de605945ba895f079e3d62133c6f9010607ac37e826705c511ae1d1849c84cf27ec23589f313fe280426f83b51762190413344df8d0e27fa24ecf4508f3221c545446b8bd6280222bc6550cae247c29086df186d099e75188cf16aa099a1fdd31507f5114e65287d5055e106412180c91672164c259444f86a6242a109c5eb0dca224c42487d315262c24236868d262a24bc3a286f30426032c06184b481071be4041444d90922c244148c05158910ee1158fae886b0d642368d93218e1bcc047c08f0d6d0ebe2378d78817b07fc2e9408b98b22d5421a8f7c810b02f434b40838dfa27fc04186fd010a280417183af13e207ac045441d8a1e4c32045c4a30d0e27cc72f88991122325c57e92051bd21c8c4ec88d50116269c74e8453059e200420e83d908de2704287911b17aa031c4c5408b8a7e397c44c88590d0e128c8e9803f13fa15ec2c19057100207b4045843a81071bf417186fd1402020c1d7c5f713e1020e37e86e511222bf41d78082810b1bf40f5844d05c60214449884913e227ec55f89f2889b1bf45004445869608aa21dce5f11262c24590889115fa30742a2846f0d0e226464b8de910b2481420e821b139e0f0c82b8c511c6a143c0d68b75239a3a7220ec68700b2481449e40cd819a210a1fdcc1d0d0e3b741fd422b856608aa1e7c30b011d01ee1c0807a82bf057c34986328677045417f4303800e0cec0af42dd949617c450641eb8dfa27e439482330a5e104c71c84c50e12125c0f58a810f660d0400980d7040242320f5c4131c7214bc262849704661c240f58f83060644146df83cf0ae21be429f88870aa21bf416e837b11061c5c1718f810baa32fc28f42dd840e00fc16e43038826131437e852f092e0d2437c830288330bb466a441389de1be437e8083162e0eba1fdc05115750ee60d3843c870f0e1c2a08cfe83d71c6c37c81ea848f2bd42cf41eb83d6091c1dc92c887a31c5451743b98a5e136424d4247a59203940f583b9082601d4263852f015e076437e89d90e1232140098201048e06e21dcd2c903d6441439484ef0dfa020c1d788b71682280453d89fa841b1b7c27f41eb83d614bc964420b84160fec044844515b907ae37c86fd13f20ee437e82331d561ca471c84c501ca1c2424b819d06921c5c1e78571110e0c0c88a8dbf0a4e07ac040820504190f3e20c846a87731bf44fc823301061bf427787290772) (ReplayFast.packedGroup 6 0x107c2b8889d0db20c340c7875123dd0e5e4498083a62a020a1b0c6e7112622445a0884916524c545c58aed06c215cc04143618a8228ca13ac009001e299c2b985d9147642a40368065181a224c44c8849262a20a442c8d2f00f704bc108807b002904be004857311fe40fc210890a80db0194007812f00d907ee2ec89e6825f07ec09785d913320324374889316123d1c01989fc83f7002435689a10012299c606889115fa226442c85730bb2133425183b5153a07ec31682750012303444c88590bb2224c98a87d3161221242b980c911fe157445f848b056a0d4c115873d10d21e9c3fb8ac316c607c47728c3104e2198a0fdc00914ce303444c8859112617646c28a6d07020ebc27c406d80da04bc2ec899914661ba4236889316122ca42098b3915da157a097c6e5112621245c586e511262ca45768b09129e4c5404186db0dba15cc02b8589072e2662041c6e511262ca45768849129e1d1c1e1875f1e020ad4224812f15ed01b600488ff134242a45338a3b0bb215cc606855d112622645848859218634bc2274065801e01944e789c3010642ec372889910b2160c4e68c1b0012275c4e186e511262ca41ac8aad0cba09bc46686a880cb27340078083139e01944df8009099a273c04190bb139a23344eb806d020214f40fd850d0dce25a444988991122197c594885915fa2a74621892c846f0d84372406d846e01b413ac46f00ed01b60048987099a118c4e78083217627344eb806d042209d478086e5113221644488afd153a224c5fb8849261e0ee41a483d707022d8c9578b7487732bdc7d5826f077108de00489cd139e275c04186e511222bf44498bf7165242ec46683f51ee6259422a870d0e462bec28b826d0ec501b600489872176275c04186e5113221644e7889115fa2a744e68893109223344d1930f1ba224b2032c00913ae23344e3852f0dca2e644498b091652231c496865f1fa61152007c06504ee0914101800f00da3b14157800904fe134414b82ef1d76040417c853d0bea14343ec406d80ca09dc122820300da08dc157925b05f2002413f85f5052e0bbc3ec850d00ed08de004806d00ca09ec13b8297029301dc11b850d029101b603283b7006a09dc122820300da003a1afc1ff20020f92036c06d04cf1064157406d84f60be400481c708da0a5c54688a9114632443ea8e8d0f52167498283530781019603689c506be01920f5c5f3038e302c449884916521f4c98a8aed067a3c6498283c308920fca036c06d093a07ac00782671d8a01b42b482250dd6224c2b387d310923b142b4870113e23cfc57c92388acf00243e98b091092297c50c8195262a159a2b4c6990c1623b446182868acf00244de903f1d1e35ec5628d95173a3a44208827108a1127638089fa84cf099c0f5849d00d915964ef854190de2b44403449da4ba01da133c00903d601b451d90a913de002452f88ff0c5a1ab492d8401137a40fc37588931122212458487d3172608dc50c88bd158a364406588d3093a09c442e42378d3201dc6b08d2a83d700244eb88cd00da003c08a86ad0dd2224c49c807680db003c03681eb046e099a259c6e911a20d8649c889284cf002453682671d7627ba133c00914be10044de826709e107ae0f5806d046f0fd43ef41eb801201b40078a3b14da476c85481eb001210644f741eb8012297c47f8401137a40fc37582671dca0504449864b0c9a0acc4248b090fa609e42cd8843090a05a4618406d8dd2224c4248b2900da271c00489d713a22734466889311222ca42ac40118be2281a007c00f002200b638082e28023003c01a82af001e090c13b8011050209140648009052e08dc2aa400f801e00b44ee406580120d82016c00f13ca004401684b3001e01944c480c90dd2224c5848f4700ed01960048eeb13422864064900311262c241e58076805b003c4f284b3001e004406283f511a21ba4686889306260c544248b09165225946ec851509c60f0c545802d00ca26342f881ea8967003c4df406d8012275c1fa806d1bb2270c081c4e31515003e00480110502040c00788db144228ac50386e90be20486449889702410d7e38089f2801f0a041af925b044a1bac449870113f63cfc4d3898b13e235d4007435f80120a041af8a5f07ea10a68348d0c86bf0d7c1fa8429133626342ba8bda88530fd43748d0d1126226c189831510922c245948b4900ca48344b288c5072f00b41e1435f8012268450c80c92006224c5028b09079600ca081c00900220a0425185b30d5a275c4e689c5130e270c2f883590dca224c44c88491612200c757806d24b61a644d1854106be01ac1c08429101e174c6f18c130fea495c1cb8333020d01b600489cd13ae0fd40818bde80230044157801113ba00444f284b3002203144c486e911262ca419e87d31612385403644b3802226fa016c6e911261f4c58480c9005a1d7c24583430ac9031600489ee8023002400882970406091413b824304f60b8c06282158e0200d2062c0c9061a2a3449288a905660ad465287d517c62ce447e85170891004600486e91126226c4248b290fa62d24462856724b60bfc2b480111442263c51589ab21de0c340158a8d0afa17cc06280bf0582197450382b3082a2e743a040118ace00442b4406d861a01b2008c6e911262ca458487d324b612cc19e82ff0c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x11418f80450156003c02282ad00b20e0c1e98277048a080c03d88a90106040c229827a810700243ea8ca5052e020c13382428107143423780c9128e164c246407b80122a3c14b4059801201141018297001e0ab43298277048a0bbc02c8877116a0c845478bc1115207040e48c91194a01943b0807b0a2e032c1a6848d056a0d4c39e407b85ea0f6425a835b01861232032c74f125e2d5472d4059801201141018297001e0ab413b824505de2ca478386530e160cf4424825b0fa62c2404183430a710116004800f008a055202bc0c912710116004800f008a27145108a2b2042289a022c00f008a273402b86e900120e0c52d8a5f11d6224c4488b2915fa389478386a909d61d34518405780f61b9a022c00f008a00240db8f6b0dce224c44c88911682212442c8afd1716015c8108b2915da0d845314057801206dc7b586e7112621245c5889115fa226442c93151a6629c4533824f0ed60a7c2b98a9d011e20041e784fb042204ba022c00f008a016402b83d30bd60c34032841913d501962f5899d019234342c887e280b3002402289ef0012003c2048a710dce0a7c536889310921f4c549889910062c2447f8065019a11e450c805917be0f1c1628112819b002437388911132325c4498b0911fe28ec1098ad1086a316475184b1080e1aba032c009001e10243738893109229c43e98a93161223fc22b86551342019423c8ebb0acd019600486e711264c543e98b0911fe28ec85482bb019a09e2022c00913ae003c4e98be70a1a0b82007c045001e02aa022c065001e292c0078045139604dc16e80578dd2224c58487d316522bb402b884907de048202bc6dd00ad01160228065801e287a022c00f1496003c37488930fa62ca458489cb008a04dc576806515be015c8f38120826f002452a4045801e1ba444987d316522c244e58137151a2bb41fa8eeb008a015c7d78a2e808b1ba44498b091dd60a9c594833d15da2d0444886df05660ad4224848b008a159209bc009001e2952090c3970dd1019637488930dba1b7c8f3808280af1b6c2bc857700ae08ea022caa91b3a0524517400f808a080c007820904ee0914090827f06f204dc00482090bb615cc14b82ef0d5a01942398471028a05bc0e08741032a07241ac85150829065618a85171dad05be6b98ac4828b002435682ef052e0194237846d04f6138c06482430776359415740658bb615cc2268e53032a1f2c3e18e550ffe215428a88470cbe030c2c18ac50382019209bc0090bb615cc13b86df089a21542c187ff052e0bbc3568145026e122c32f865d194a201a0a2c009056a0acc36f85db0ae609dc14b82ef01960afc15e90ed11f214544548aed00c90486004800f008a080c104857304ee091414b8121028a197c18981c905821f5c3e887d5154a1f2c454859d09021c4a0a2c121008a003c1018277028a002410485dd05f209dc122829702de0c840f58925005a00d20f5c0c904860884157416f80120a5c104857305de09ec191846d17321f2c40a8057100d04860048045001e08241018277028a177417c85d508c615cc12282970242197c18981c915da22a464887d50b3a0b1c1a480c90486139c67541218012011412282af056a0acc36f800f0412080c13b81450bba0be42ea829705de0484224832102de088412180c90916207c65287db11520b1c2c8870c82df00241778297040609dc09086df041209ec5cc816e82430acc36f805d067a145c065812103d505be00482b505661b7c17c820304ee0a5c177844902de122c65288a9100e14545e9416f801209ec15786df08c609dc14b82ef0176032412184e7009600540b782ed027a0f841c0839901de0df425683ff172e201a0a2c2090406051413a435988e61d7c22483c3091e21343a342758012091414b827500120a5c2b983af048a0d34177832106b211cc23884150e824c540e08855116a0b0454e87d5100d0ebe28a856286b315cc41487cb10aa22d442388a3153a1d1c354434d862a145c0658f2282430c5428b812109110516004824504060a5c0a282758cbe08ce18981c9178105160048203041215cc14b82450dbe020c45a8855153a0ad415982ef028a0d4c1ad844908a2201c28b8c6e828b00241718701028907ae5b487e6832b0c5428b80cb1619048640f8ca50fb622a416385950e25020e4248b0916524c544148aed067a0ad422490710915019603083c310261ce422c834d070a0ef2022c0451442003c51189c5001228ac2ec88db02421b92022c065008a1ba403dc893165212742b7406d8a1a00ca022c6ad001e019403691f500f60114373857323ea224c4248b8b010501164778a1106b21b9402288930db615e42bb884916122ca42828eaf15da114203dc00923ea1ab447f8a19032a299c2b980458dca306c4498899038e07040e488491612113440186df078e1d7c02e8755101e1f9c7a98169163a0112036c00f00da09d403d85d90be608ca03dc00f00ca01b413a807b001e1b9c449889911222d044248b2910b22bf45c58aed03d608cc1b0c57317ee2a744034233894604544da823313cd01ee0048a67001215cc2ec86e7112622644488849262a216457e807b105211bc2718e1f13dd01ee2b98a9d00f509d6032806d09ce118c007827506c217547d8804b002a05bc1f083b11a6e0e641be83b30dd2) (q (ReplayFast.packedGroup 6 0x2e2c356821102671764373889115fa226442c88930ae621245948065113a1d4403dc5d90ae62a7412b807906221f248068b2c80cf017458c8001139e0c345948c0713fa1c0453040658cbe1c34136859880bb00240008a670ae617640188211001e01940048a670dce224457e889910b2224c83f8a6d1b0a31641c0853f0ece202c02e8a3b04ca12ea02eca9d0e8a2b9443087150a6d00c6018807b000247ac4498b2915da3ec44248b8b0fa6003c23f8067012a09a45fb89b9038e2f4c089805c812b40845314067800247ac4498b291f6221245c5889d0ea2224457e889910b2019c2b98a9d0d5a2ca45768095038e342c12b409596522bb45e9892d0de607441484067936a019c5e9407b80f60252089c6e711222bf404b83c3019b0c44459409580620004007847f012a0fd465b8fb123d63b9444988c9112e26da04ac3f500023ec44e789d113463dcc373876b18b204cc44981ef1092218444f8927157100c6004800114ce15cc81f89bd13ae3ec4007847f23d6119c44988991122216457e803100cb002466d40318012299c4248dcf081e15cc54e88ff20fe36145368c591c3a428c32082cd019a2002000c0650062000404a9021006627ea04ac0090062000452f8a7b11262124430889115fa01dc0048a5f0d5a29b40e681bd183a10c456c8840800300c40328001012a4084525409580122954000c0310d5a019404a83830dce19fc4498b2900020ce471280bd22c200c4000902100c902f632c851118b5000600480310d5a02541c186e711362d2444888991006224c3e988490cfe01940078a5f143200040898a930e8a1d3c3bd80bd04ca002451d88ff13de07fc75d8709134247042e9825907020d5c1ec40bd80122e4c57e84750a861c54253868313de0e0405e41138012297c4488afd112621841318a6c8003002404a8a1914be00c435683830dce226459a8c9711261f4c424867f00ca16cc007847f137a40fc58f811515260dcc10f87450caa2b9400081f2812b00c4032800f09b2025430881132042051483488eb0062019451886e9112622445948afd06723894386874d051e1d3a089c009012a184400784d90062297c53d889115fa044c51d814589e60e8c937411380121c543418c6313dd0256018806506a21b9c33f88931652044c19c8e252042025428891608227002401883510dce226459a88930fa619fc1da80650b6623fc52f89bd207e0a843a282270de61d3c3ac8ae5008e02fc3ae81650dbe137a065c4d70ae206041ee8077088632d424b408f80122812018c03100ca032c04787de81970024278405d82261d6a018c06500ba00c452d86e911262ca42b7925b13c900c6374803100ba01944498b2901962804186870120ed032e59480ca81f7276c02289de81972a341fa925b2231021657e84750e2a1ea4042403180ba019400781450dd2002453888931122226c5a48149147600c42f88a1901962952018c00914aa00243e988490c16131493a80310a7e151407d84bd134203bc3e081550e9e12d415a847d017e028441481bb03f2476c1298a0482ab1f4c424830901d505260048b9315fa11d42a187150d0627bc0ff862905ca0e04254414580120174032800f0342002453881450be228640658a3b08ea150c4f7925b14da193437481491be905160048a710c1616cc37388991122226c4018afd169205540a48157147609940658a19006214fc25d80fb097a0e044d080ef0f820514207840b077900c60048c590d0600c44f7414988220522065c60b09b2118c93e8acf019611aa0abc89108ea150c6fa878882ab00243268a6d24b627ba0a4c009113a1d444488afd14e208440a2830b02c6259c4f787c524b6086c536405d80120174052ca5f014a10a2067c05b03860a6c6ac82c706620ad40c98775019d02960048a5f093a0fd202ec06500ba1f7c05240eb84be072447e8f8f1d2202ec7da859c814b002402e846719b6476a02ec06500ba0fd405285f32575029632e865f0dce224c44e884916521f4c3f5875106720fbc21183d907861f243cc878b061a1d3c212854518b210cc05289a512ce064c08a8e8305fe051c059850108ea26b2052c1c718620b0407586df0a0101760048065001e11fc47f8401137a40fc3738a05112621243e987eb00ba0524066405d80ba103c20884050b3632f436d85790aee3c5427f878f014a1d020a4c0090c9a2f1a066c0090dce224457e88930fd61f4c42488ff019a051418588d318620b042cd80a702ba1b7c159820d09fa0cdc2a28950828b002447f885d025f086c1e140cd801223fc08980cc82431824231854e8227059c0b482c6819b0b2428e406580ca26fa065cac91ede4962047c07707e9019600489cd13ae023c3298be714f6224c594870d02d20334004889115fa226464b8893165217ac46689d70a2200ac1ec8064811f27344e9808f0be617c44d189c3019600244eb925b07ea3434066c03315f1032e00489d724b6032c0ab88a9168210aa065c281138e11d42a186e911222e4c6388bf0811f00243738893165222444e689d7011e316c3868af9006600240b489d715f200ac57e88cd0a220f0c10d891081872bf402287950e29023e00489d700f60fd2041c4630c12171a03dc701138101660b4859918da09b43ad404597262bf423a87151e760212007c009001e) (ReplayFast.packedGroup 6 0x4c3c374889311222ca457e8dd9012e2582069c195044226fa005c195099a000409f861508c6038405480d301b2002c17f804d07be0e7c1cd8013031e03140ca8001027e2774286846f055a375c37381c78bce26120c7cddf2595036616180c9a4ba288a005c701042204fc1da858501b205740b281a10dd211bc064857b112622644488dd70f962c2442c8afd0a160acc15a848b1cfa002c5ba8335168903663808211099a0364286846f1bae266c18683cd1152228c3ea8c3915fa063a06cc4630c2a04fc26680d90dd1063e73e8ce30e8a14fc57284bb0702391c5a240d991b6224c448889d16522bf43a8833917a62a3404b85090a2218fc4b083c3144a09ac7e7818f110e15c2069c195099a000409f8615015203641618a230a1a11bc1e688a313ce1f9408086c9002612fc1728d6507360a54100828d0a7e0bec27e867d0286034a06cc001032a02a40e384cd01c2036404a80c50bce04041728d6503da14fc38081f281b300040ca80a9038e0454266813f01c2033c15686e70bce0f3445189a515fa359429f870101b10ab62868be4819f236c4d5830d0bce11a45968893113a14443e98751019e044a0e3c13f04420314374889316520f344ee410791be015c50d400f91de288c0078a3280af2c2402b8f4681c30b8c08380a9032a1ab404789c101c2071c14484c50e122762083c10705c50a7e29887dc849b27f42f289f0842b2e641c7824c820f023c083850917d240ba083c0a9020e08541444279939e270c13c89c6851f0b0c0a2827902910a264fe89f513e209e62db8c2b204908564e0808f020e02a435681c70152065400089d90353131424b83751b7e3ac40f0855100122df41fb81a8838f27f446a89f313e240942f2802d112506a6332869b0c7a09444414107832a02a4070c001027e027e04789f30a1a027a054c03305c600cc4e0808f03520654054800115f2038408386e91a1a224c448863f16521f4c5c9902f13ea27c44c58d7f0376342c16084370dbe1e1a083caf9038e0002070c1071ce6135c26e8ca7093635fc97c80e10e75071e031810780ee23544f989f5020e27fa0d4c08f032a02a400089d90bfe06a4271810309aa1c2408484c509861ba44f983a911261f4c4c59291157906a626892731d7e14f2054c0330151041e43786e91a1a224c4488651165206a2054c2e3020e02a404789c115f241444fe88d513ea27cc43786e9013e2e646868893113a2d0428b880704de1f4c3a88977128e0a22083c0a9011e041c03b8af913fa23544f889f321ba27fc04f86e91a1a17942bd85151682194457d8389100d041e4e08af9015201dc08386e9112622644488b2913e6229442c8afd067a23544fe89a713fe179c2204107832a138c3748af9032a133400086151126229425e863f0b5203ac4ec8367020d07064fe8469134d02a62aa8033015105de2f385e51351016e02d8892823728cc5fa8a3481530654000813f08fe1614356811b0dd2270404780a90c5a224c4fe805b13e9057e65380eb25f1046e0ca84d70002138c0f089d881d7185c65f40b58cfa05d47c240a9913221644fe89f113ea437405489fe8167233449c89c480a3258470983c280932d4c4508d82805b14342378c371271003e584850d17c624e2000c02d009200041478245040605c4177800f06420b8c15780b300a209ec17c81c70bea09fc26c80330a861c0401a83b7151a22a44518c910faa1f942ce8c3108b602d2028c00102e20914171828f001e496c0598033006a09ec546854311462bf4391868304f100b6147800f0002012410182090bb609fc26c824502e20c84016803505b60f5408d8a8d156e22a44518c910faa2bf40758723086201441598ac68093024c00082af000205c4101824505c60854000800f051e0bbc0b88203048a0c841718177016609ec23f925b006a0b6c1db8a8d1782225c45488ab1146070445a87d510ca1f941af82431d0600cc2a184750e2a1a4c024815e8167131427982eb0e1202cc00988f105fd05de00082e30e0205da119c6cb0ae105de000820902e20c84122820305de003c23f803505b60f541198bc1112e2adc08d81c1116a05da10ac2f9042a25ca14bc3051bba3ac2147c001015509e62ea8b5e82ef249c6714009801205da037c00900dd0536004814c84eb0024265426d8012109a134c00909d9066e004819a84cf0024898411b8012046a04fc009013d075e00481d684cb00241e2426380120992129c0091b09026e004809a849f0024158423b80123ce210fc00925a5084e00483ca841b002485441ff8012476a0f9c009207107be004847683d7002420441d1801241fa0e6c0090dad072600484008127002404941a1801229b20cac009034105be00489d682cb00244d0415d801228aa0aac00914e105260048a18828b002451d40bf80121a02052c00914bd025600489bc80cf338c7db88b51d423b0a02ec65f05b1000600480010149016e5948bd3151a10443f587d31122227457e8b930ea23c3c3a786f3101620b441787970cc2016c135826f0a32064c05f890680631b9c62c8c5b112613d4490400180120004007847f0062084402e8067036e3dac373889310922e2c04a81330ae61b9c4498b2915da21243298be70b022b8c3868c6d038205a423d896e80cf0174018800100ce176437388931092))) (q (ReplayFast.packedGroup 6 0x1c0473980a924b2004c2e690172412117410283a71512357c11680750896053c06d863f017203bc182830700ae05c413d870d19f212aa02bc6e91a1a224405b8144809300040058063002e17fc054804916be1a7c02ac6c3030d01260248268807f17fc03184dd194e14d46bf84c901f20a7406b81990275005e000800b0152065400b805500b600fc17f806f055e00040ca800b0152005c02a805b007e0bfc03789bf0d5a1ba4449889b16922314062805713b900fe000800b007e0abc0008195001602a400b805500b617fc2a98a8b009e01f401f82d1025a1ba44498b2900e2199433e8673032e02443638087047e169c105409182964b647b7818c80e3013c01f82d1025a01c434c80870752130c6ea8533198e0c1406283071e922772043cf6f02a602e40768175031901c62ff92d91186054c7b780b901da01c41bb8c7a80fb00040ca800b0152005c04f405b8aa6021c2ff8ec509a2066407f828709823ff4048803b036604e47bf896b02f608ca02ac0010bfe2eb492c8013088e464c6ed92d911e2462c00085ff00aa19cc1bb8d5e80ab0004011c5ff0db20f2463d40178bfe2eb47398063098a49d400b80870aa61c2414984bd009e0b440c18f6f025a0124011805503b63e3c095807504d205e414b40238bfe35fc14f8f84802f17fc2629275175a4964009919311e201241348017004619f433a80db0255008e2ff9189231623c46bf86d903ce0a0c2b58296802f17fc5d680132316496465382fb0905002e05480e1001605c412283210e020824177817105b600d41ea857b151a22ac451886515fa33343198ce307d213d43a2822b0ea5003e59d8722801b15ec44988911652218457e870b0c6613d4671400b815200042c286ad00160034147827900461ba45f688930a1a005c00740238d5a0c3401188ef146628443748bed1a1a2244289808501862582011c47f0b0a1ab400bc30d0dd22fb468688931132224444d889d1682005c28885130fa6200c57e8b490ea2008c73e809701ce1fb440783c300b61164137826b14120b1c08c8390802f0c344498891113a2ca43e98afd0ea20ce45e98a8d05ee025c2888797067e0f0a006c00b015206540008585076a04fc295800d02de273c4e289c70a1a150c4378929042a2082006c13f0a5600345b582c3028a05742a18b99033601f41c785b508761d12006c13f0192497409f85850d5a286c37481350d1e016a005c0a9001a03ac00588cd02de273c4e189c50bca143480281931659002e07580a901b203ac006800b015206540678b6b029205742f2846f200a1ba4449889116121f4c57e81af1cfa025c3a283c30612005c0b284d1038d005e00b844517a1033e0af81770dce224c59483cd13ba033c19d806e82bf021c04480010d5a185c0af86e91126226c5948b49118a015c4ee8109151a0b7c172863f03ee08a492b8b7d0b6103ae0058195098a1c244df81950016131438489e7032a002c26287090002003405485850d5a03ac0bb80c50dce224c5a08b290fa60ce41868bd3151a0bdc284851101ce126c2d189a50176070c16340eb832a002c2628709001a154c04480c50002185c1868bed1a1a142431f8dbf093603ac9038845098100360548195000204fc00680d9139d00360ca800b001a13340e3c709018900360ca800b001a133438489be81a7103c18785a2801b0654000813f001602a4186800d081a0bfc03789dd0a1a11bc5968dd7038d01be08482de801b133409f861508c6003438489dd0a1a11bc6eb8988801b13342a9819901fe012c2b8806f18a6344c09c400b81c202a4005800d119a05bc4e789c30bca1b9c4498b2901a627147a4900503270c3c08940d38dce226442c89cf032a1c047b989d118b22c0c016c53f070223d2006c00b0152065400080d3001a0b0c50889b5061a17f459685090a1a288c0d489e6801b034c00580e1015206540008177005a1bb45b58149012a03144498899112222745848b3510b22bf43a880970f2e00340ae9005035e0f0c184829b03860cc47448192801b0804380800d034100b60bb86ad04421b9c44988991122226c59487d310062bf45a483391cfa0964462802d1356033c50381d7061a22042888e830e9e0e143bb425982ee1b9c44987d316522d04380830d17a60bdc28480e7035227a2110c11504424974067422189a20a2c12f8201061a276c2f286e7165a224c28887d305ee044a100cd6703e715840d440d3801602a40ca800103e6036406989e683e7002c25180a9032a00040f98b6b0292179437388931122226c3e98afd169239f404b87450ef608040b280c501a609640ae846f200a005c1e1834b061208ac58e42019f4a03120f9c0010b0a1ab40af81f30dd2224c44c88911136227459487d310062bf45a487511cfa231402b898f140e075c1868a8d0bca144437981130fda203c4bb826f08b20b1c08c8d0683e7000426280d3061a276c30b85e5165a3434284863f1b7e126c24b8cbf01b60dd422f40d381a606a20afc0010d5a04547d2815f096627720afc15f01a714b4298845e801702a40ca8001027e002c466816f139e2714286846f01a6268c2f38469165a316c4498891061e0c4458487eb15fa063e73e81130e9e103c202878d1109034e0548195000204fc00589c508de273c0b788cd01c21c044e880d3130e) (q (ReplayFast.packedGroup 6 0x9a4022803d01ea012403b80f913f2343418380fb00d6276400080e1254619f2035cd0d0dd2224c594870b11362d2444c8803166a012401e8045118a05a42ff86ad13e227cc4d3898b061e14542fe8061102601ac1a484850b5a2ee40dd832f1a61038600085ff220e31ec84a80e081f7000429089d881f30004022803d01ea01242ff910700ee18fc63d9095032a2764070c5ff01ae136c6bf8c7b053a139407083dd00ea0dac0a640f5812603d4022804900ee09a207ac09300020124022803d0bfe035c03b8e7300ea0394274849f06da1ba44498b290172077435a8d7f060e2dc205cc1510172487c1ee918f1f26062c8d240ed940e17f44d540a38c7e028a046c157143501de2ff80d716a6095427b4045808a00f403b8b1907ea21244ff89fb0aea152203bc03d00ee023402283f50dce316c44988910a2621245948afd24be1c344ff80eb84360c3c028408d807a01dc23f804507ea1b9c62d889310922ca492f870d13fe27ec2ba805880ef27c42f889fa808b024c01e8077011a03ac11286e711221ab431680490b6627c402289f4811b01dc01e80eb044a02344f889f302c227ea075c04924b62762046c9d9007a01244fc80010d32131427989430e12199c0b983a902fe094410e808c81d3281c0228a1a807b00f404940d7a2860002041c4630c121a640938d770106462c3d640bf8002118c27391c505e6012c8e583e1083e02fa00ac00108c6182427382f30096005481183a1073a035c06a8b7281cf00047c7828500e9036e00080e30c1244047c782ab179201f201ec03d13b1036630488c300f9035e92c8fcd002502f600084630c12136493e8699118601f40408f8f22023e8c093403d8002065423180490c120a0406480bd01ae0134374889316122ca406d82f12286451c20b803d026201d41fc80e10a560364385863f18f60d2424389f281c3136c272854a81b701240ca80bd0dd2224c594828101b627fc3748893161202444488b2913e627d42ac89fa81b702f406484630c121a646bb8f5100ee0364385863f024e020c3d640d98a1a27ca06bc0010092032e30491cf007902f606484d9017a030c02683a104d2032a067c4d908c6182403e919301d23342065c4d908c6182426b80cb00fa13948c940c99fe20002061c00108c6182426c927d1cf200f4102807d01024bec7c786672202049a05ec00100c6106407182e90462242205bd0e5000102ce70486e68153000407184e1173d028e2378104803f0574375846f003d017e52685e71361015e80f80008093023c04989d913fa000402f804914fa015c46a90dd13fe07044d3800d0bce1944327811280bf00040248b830146015c46a89f30382269c286846f112622445a085e7165a316c5848afd061e0c4473e8113095e017c20787910a9a051a051c0010092199402b902702b21b9c44c889110062bf473e80010cca409c5c186ad0512269c4f882d51316010c3fe89f90702131438481f30975015e04989d913fa015c2f385d50092269c04fc9810001015e05180570dce224c584809100ee1b9c4488afd11322164449886116522c2402b809f13fe3c3c347857b13e62fec258920d118e203422083eb0c65028e02484a300ee027c2f3824d00020d8c4d3409f8dce2264448885915fa43c44ff857b0145015e000819509ae4394024827d00ae1ab404f8a7d13b1027e02d89fd0dd2224457e88991006269c4c589f113ea025e021838b1e1e1ff2048c2a711b5021e09289b880b705dc50885fd1369015e26284e300b6135c6df849b09760c941bd4049811e27ec4fe80570ae61764373889310922ca45c58065009227d482881fd13e50126000847f0bb21b9c4488afd0ae6226442c8a9d112621245948065171622743a8889b16922fdc02b89f500921d1412b87f106222cb428481670522058c4fc90e51316048c5dc8219042e166c89a81b480fb000426c80ae80af023c4fd89fd0ae61764373889910b2224457e8a9d11262124594806517162fdc02b86a913e5015e04789d913f2016c02b8fb10dce3ec44498849171627f44d389fb17ee3744089405b898a135c24d805b092d015e02b808e80e300040ef81d51f1e0a8a02dc4e30e1213e482d83dd00ee32d41f8834480af0844024c26713fa23544fd86ad026500de15c80018002024a00bc67f017a24f2005c67d1a1e01d2000c001055e000401b80a9018a27742868bed137d000601b8017001602a40ca800100ae016c07a82ff009a01c4295804900fa05c4122827f05f209dc02183cd0a1a207425b88a3056a0c6a03ec6e911222e4c7ae40718bfe08c4231803d082e37e202dc52b04f605144e38991143614346eb4057801600dc00b80a9022a0126000804902e20914190827704f60f3432d88a90d062e5c6b09208809316cc00086ad0dd2224c4488afd1726012402ac1450e2a13bc680404981662bf43e98b29061a041c546833905ee021410d8960807b49647ed4037802e000400585b301521ab4031803d00aa01240ad80630bfe19f429a803680ab00f4000800b00c639cc00b85b301521ab422f815b00930abc46886e9112622445948afd137e031407d837f007f086c028403d8002005c00585ff032a00fc024805505fe08c416f8d5f06da00f202ac08900c617fc02a8b5e809300040058195002e00fc02485230bfe) (ReplayFast.packedGroup 6 0x28840998a2280b303740b6821102fe32dc02c8015030a02740c14059996e11fc3738c5b112622644488849165221645c5870d02d2279463680650b3204e40d181a70f96016423a811a830b05fc65b80dd02da00f400a8127030a01ac372809d258a22620c2ccb7013a292a0c1ca5b14ae000c52c40dd82da05fc65b81070062060c06e84c513c5060e00a809c806332dc52c90430061037662d86e70a12224c06e849680d73e3c035416d82fe0fd2053c0a702d905fe380803c817f288c0018a24810f02fc04340118022024a000c521000105ee5c4800082f325f40004177a22a00020bac20f000105be29d800082db09d4000416382fe00020b0cb830001057e1b2800082b33acc0004037806e09ca0abceab0001054e81880008103020400041519fa200020a7d0b90001052e4a1800081a300dc0684147a4ca000209ed107000104ee9098000822304440004139806e10f2098d101000104b67d180008257129400041279c920002092d0990001045617e800082272e8c0004101977a000207ed111000103e674f800081ef00dc3b740e7806e1db2072c037056d038e646800081bf039400040db81c6000206ac2cb000102de01b81ce815300dc0e5409985ae0002048c2d30001012618b8000808f0c64000403b83ca0002014c1d90001008e0f1800080330754000401585ce0002008c03d002200640ca80150152031200ac107003200541478019011e031200ac03d0022006400a80c48033000400c803d0022011c01d86ad022a00a42ea805b032a02a405b910700461ba44498b09012202640194029807a00443568115020e01240ca80a9016e00a44ee4023800217fc0238bad09a2134c14380f924de0354350918b02da19f401140b7800202a42ff914301c639cc5d1831c815300042ff82e90aae2e8433991cf05390126083803d00221ab40ca80490dce224457e80a9014e1c0476691548153277408a8028814f000426880e31e860a2c1ba82a4809300040ca810700320044356811505d20e346ad804880af281c50d90f520a62e12023c00105e6015a00cc001007a00440ca84e708c6006400a91c5014e011a00cc001002a18548e280d70836451c5d1807501be1ad40a7801900022e8c6648f7a814f279c2f389a4813726ac2f38a22808f041c008803d002a02a435681150dce224c58480470122026649c89dc808f004401e8015020e02a476289dd0dce224c5948c4311222bf46ec8f4904e211bc2868b0902fa1fac0c789e6802b00048a385568023004404c8095014a302c4498891161202dc00a803b026e03140ae8b93022a041c10980bb01ce13440a28ad10a8612ac6e48870802b026405b80a5002202540e480c5076a057460588911726226459a88931612212408a8015011e0b0c10681450ae61ea43798745117e20a43aa80470136036c25580ad10e1026e01b814502ba2dac04d8c21014e0d4c1df876d01d3069c11140db98160b0c3a7882d0f7622743a8889910b2224c430803d0a361c040b48163034207441988e1d04c2149205bc001013202940088095181622445c980e301b600ec05b84dd015e0314073c00105d204f407781010956051206dc099007a02dc06580c4816f04dc04cc0db002202dc11280990dce224c594803d020e2f2c09240db8002004405b82250dce224c5948195007a049c87240af8002135c8724099816e065400886ad020e00f406d80990e0203f204cc001015e446c04c40db800202bc28685130a22039c46d89ab144216cc605889311222ca457e802b0786086c88d80e8816f06540088107022602dc06d8bcb00f632c206dcfb123d6039c4498899112225a4424885915fa2e2c4f28b2d04e20c4412b89e6816f0004008819509ce038c095800101c600440ca846309ce00f430480db24fa02dc7c7852d1f46426436c81d924b215b42b0815301ee0632095c03d23d6224c594849b024f1424092c70112c9044e083819500221ab401e80150196023c04ccfb1022a039c04c82370dca2cb45108a2311262264448830f0622216457e825681cf3ec4286851111b626ac5108a2318fe044a065c00121723aac141831901cd01ee31f808307e9012e4d585f31441005606580008023041c00880a5002a012c0a485f10dca22445c980c5000206140ae846f085a03240a285430399012e00a80110249005609b8011820e065400a8001030a1ab408a804b002211bc28686e917aa224c012893880971ab408a804b00f600a6286802880f700040c289dc809700040c286ad022a10b40648048802b0654083807b0002188c23184e700960f841a48015030a03fc28688171c0d01ee0008185002a084435681150dca224c44c8891113a2124594885915fa1d445c589391442288c015807a805311bc01441258002100c06240118022288208cc4610ae1041e019803c820b206445440ff944617645104029992600a411b409d80023bdc04e8c14817f177c7f540158002182c68a80150cce02fa07dc327000103e607f8ebf24b2172a07ac185000102be00080e31d5642e41418fd6811f446c000406b8002061426c80af128607dc0ea8465055208d2024c6e5112622445848b93012208dc5118a1b0b6e281a022c00100ee17fc06b8e7300ea0394274849f06da02e410286b517923ef47e8403d811e024c024804500ee)))) (q (q (ReplayFast.packedGroup 6 0x53454a80d5021d001e00682c3002e057400881650dd2224457e889910b2224c0bf81a103a215ec5fa8b03153a01e425887450f561fec083846f0e2a38d40d680e703e2001c06080ad16960e4a00bc00d018a003400f801700c6052400881650b0a00f4000803302fe02540d080430dda22644488c97166a2bf410d879f005a055411d821f240a30b40d180b6805b003400b817f0342004400f80010dda224457e803d0066086c3b9889b1692226459a80630292059404a804308fe17fc73980d7022601d40ad80df01a202640dd832d044d005e0498107001a0b0c00f817f034207442bd8017027e05243768499113222440a2885915fa16e40168722802f04dc006c17f020e005c006810702fe0044373889b1692007c462889115fa224c5948b090b0a1ab406680218042015c512400d820e05fc00886e711362d2400f800d118a224c594889100a2005e06680110dce226c5a488c511222bf44498b29002e008453440518bfe035c739807502b61ab42d98afd0142008610d805112c20082050c085146a02fc527401780221b9c44d8b49118a033400b4097800217fc34c82f11bde0f242e5401795c2005a001c9e713d2000c4f540578a1a3d246ec80d31c0d0036049800d0d5a00f401986e711222bf44498b291612007c2c2850d08de3d246ec817d04e2310c703840f025e168a018cf49060e46bc0b7400d8dce224457e889910b2224c430801f002200f40bf8031001a288c46d8a1b22ca414c51289dd00ae2fd45818f0f143e1c545fd861502be07b41c08463096201344d583db101a0efc1b38bf9014209040a8400d807a007c045803102fe1ab4373889b169222445c98afd11322164008810701d604fc05988c5019a00344da8a3314220e1c02180dc801b226442c8db5012e1a3c00640eb9b4e0f4206ec6e711362d2444c8b3511262ca403c84af0f561de46ab8329065a1c3c091816701a1025e4488afd1132200c5098097146902ce4cc899b1322411c4c64031803e004401e803113ba022c18080b313c602fe262814b074902ce039803b0201022e011861702f625e433e806981be0492018c17f0dce00f40188a2311b645945128033019a0032018c01f002200f40198069027e1314018406980221b9c44d8b49118a1b9c0668a4f1b4e2934006c89115fa226442c8441001900c6384814b035219f41d2852d007604942ad8178804f11bc20e401f804e02943748893113222444308c9715fa05fc0d0801f02aa07bc11d824f037a307490280be803f009c052803102ba00440b286e9112621240bf81a118062dac07b8095038a007c1e180c700d211bc075401f8166007c013803102ba1ba44488afd02fe068444c8803014a1e543798c590a8e022c062814505020522034c01101ee013401380950166007c0bf81ff006205740b286e9113a1d4444d8b4911262c240528daf0322031c021811d029203bc304810308c6051410680dd218e0a6410c80c506923054034863f1a3e0b9207bc01f004e016200fc0270062057400881650dd2224457e817f034202944498849180607fc44c885910c22dac161825303a22fd454e8ce30ece1eec00f81c51c3a1d8c7508761018e149455884f517a9007e01380310dd2224457e817f03fe226442c82c3153a068467180790f56094c3b3880b17ea0744449886103e2007c0d540eb8a1e2f5206ec1911df20cc205fc1a5124d00c60498011004e041c01885b302fe068405286e7112622443f58b9300b2025405f814508ea150c69d8cff02821ea43a780c501de02b4258830305ca03dc3fd839503da06fc1da826c817f009c373803111222bf405980c509e6131401e8b4d0e12037492c80131f1e081c12440b3804e04da02cc0c9018900c60bf8031004e07443738c59113214fc2a18859028a098c67b82528063009c161817f03fe068405281d10dce31643b5889311322244424886110b22bf41298a9d07f5009e049817f07ea009c3728ef7112622444248b2915fa497c4b28169020e1444286830f025e2892013c17f07ea1ab401385b30dce316c449889110922ca492f870d02d2041c28880b3017e01640bf83f50062316c08385110dce224c594870d02d20c1c424925f11222bf42848027098a125c1a480dd022a06ec187859f0786086c52c40dd898a052c27980110e1205cc21f819d075222341a78163260e334205fc05902fe0fd400880310dce224c594870d060e316c284804d004e136409083a10692033c08a89e50376091a02cc17f07ea00c462d81070dce224c594870d02d2212492f889115fa292c4d88a4f038a00fa018c17f07ea1ab401385b30022041c0188059009e0194372889311223bdc4248b2924be2594289851101670c3c036c3c315fa086c0428a3480cb182c26292750296058c03881f911861b3411c4059807a1b9c62d88930a122ca403e870d003207e4183809920be037c2324031820e05fc1fa86e51dee224c448884916522bf492f89650a2603ac5274027820e05fc65b83f500b200c437589691a1a3054449889911221444289830f004e216457e83c304ae086c530405980b208440bf83f5196e019435680bf03061b9c0598c5b182e0c4418788931122145409c88491652069c12d87ca80cb05fc02c8211007a1b94449884916522e2c4b2806d00c90276286810680cb) (q (ReplayFast.packedGroup 6 0x18240648b4d08c61364061804d04f60e841f082db0a86033c2848f8f092a3d2c098812d1845002e0038c910f06390c08f81bb00150026001820300120be40ca8021055e000c00384dd01b6032c0ab814f04fe0c1c08981bb0bea14b438084a1006a0d2411e400981ea0652002c003000e008c010800504ee003c13d85430e020022007c003000e008c00282770412006416d803507aa15ec0078dd901e6151445488ab055e3294432808f095e18d412181b101ca03047a34009806a0f5400740058006008401180050412022c17c801905b60f542bd80ab027e09fc0208003000a008c00c80ab027e008404580a7017e01cc02486750076049408a81790ab600240f04005800e000c00a8203000a09ec011854304ee143400880198e02008200ac003000e0034002827b0046150c23a80210412080c2b9847f0e020b6c01a83d50022338c6a585130a2222dc45a8c9118722ca443083550056014c31a863300c21e943df81b107d21fcc033835d0bba02a42ce40058006082410184a3004a090c011801505f2006413b80070ae61774237850d003e0ebc006800718fe15cc354874f0e8a22a445783d90ff2329461c87cd06220644063816b10f602c400280e6803f39f434a88b7116a30e43f5842f0b71006600380030406082400a82f918fe17740118195004213140018209040615cc38082db006a0f5400c8003000e0b6c101820912ca0044454853f1872413a00cc007001a144c28883d907861d3c3dc854500cd00560018023032a0094010820900320abc262814b00e2005438481271db604040ce8f8f110e046200cc0030422006415784cd002a1c2476d85028033000c00382770a1a11bc101857304fe0de400c801f0bb6381c876865f0cba32940d388a9188604e2012c003011e0aba011c0330043000c17140198006006413b401f800609dc729827e80332f3c13f40118006001c16d83d51e95003600182ee800f05c4001c03d000e1754001800d002205540f585f9012a03e401180e30032107c092834902ba02ec374889316122b2c0194011801a000c008801f0dd2224457e8b9300aa031200fc00d0006001c01e8063011605242fe809480230034001800700b20722006c0070baa007c00686e911262c2459481070a1a028c385400d802200940068039000d0046013803f0022008400f86e911262c245948031020d00fe012800d01da001a013c0070baa007c00180d7228e01d401e811300420034008830102220562010c01f00061ab401285b3007a025c01986e911262c245948195005a0084385863f18f60d24703808c8043004400f86e911362d24462889115fa224c5948b09004a16142898020804b004401e8003003e001c00680630a3e1ba444d8b49118a224c5948891006605fc028401f801a001c0bf801f009602744b6401f801a001c11283d30022013400185d5007a0094180801f09b2118c090927d06de044c080809101be02040148464804b0034008817f000e08941e9804d0006007c26c83a1004a033a00fc00d003e001a012c50912d9007e4d885f31495006601e8023000604ec071841f024a0044031804f02e90036049803d001a000c09d863f0002008c33981250176022c4ee9283020d0036006810700320fd4374896d1a1a224c448850d0a260c3c5948afd11b600fc51240198006003492d86ad003e2772006c00d02fe25b2006c1070d5a000c2d980070022144c288800d009e0b74032817f07ea1ba4686889111360c3c5a488c500d900362848003000e175401e80c9001a278c26c846300fa036493e801903f21a7c1fe905f0d860eac0348074801b000c06480bd13c5002e05d809880070034003803d00060b0c2ef85e70bca055404a814902be0312001c00d000e009c005808707da008c083846f0a1a009444a88a91e920c1c0bb8002804b001c2ea803d1a4236ac092400b804e00342c280070d5a002c04d810708de14340bf86e917aa2fac4498891004a0c445848b2915fa0082005c027001a0044083800b008e11bc28680570dd22f5444980bb16523e240b74057800e175404f800c808f001c2948a228017041c00680230016026405d80471e62003401e815f004e2772023c00d007a008c005809902be278c0838161004e001c2ea85090a1a459409a8a1b099a011c65f81f5110e02d2023c00d0046001c2ea800b0b5a0d9c1b8809902a6117a005c0070baa00f402480470015009e0068007004e47c412e8086804f0034003803d0116016c09f805e802f037c33e8146801b001c00b800d01fe133c01e86e911262ca400f83f51bb200ca00fc0110dd2226c5a488c511262ca45848007007a18b4019850d1272381c7a48dd9004e103c2c782710b45005e00380a50bb20b0a006c007001a07ec4f2400d801a05fc00391f51f6206dc01e8015024e01ac374889115fa03ac019400d800e47d47d881b70baa00f4263800d002e118c0a5843908ca01c40398127024a020412581b903ea3214117801307c212549354017800e479c4f2400d807a0054093806b0329001e00680c5000e00440068165002e05745b5801f007a000404a86eb1132224464b8afd172601540aa82a102fe068411d8c1d1d3a481428382cf07b2009c0194055807a025c019813700aa00b62ff80d700021354140810900de154c09e82e5178a) (ReplayFast.packedGroup 4 0xcc022400980060abc001802300120014007801104f6002c00e8cd101de04346a680890d060eb4609400b8006001c101800f04fe0014011801104f6002406482f90bea090c02184750a860654010870105b600d41db80130a123e3c7a5870b1cb2012434988a907d232440058599037e0caa009c003000e00840028701076e00d416d8203001e09fc00480c905f217d41218043032a004c00a849f06920da409281bb0a4e0ca411e40158006080c0108023002209ec007827f000a002406482f90bea1c0416d8195006a004c1998243008611d42a186ad0176037c00a882b01de03c401281430302006c0c48019003e124c1a08571069e1b2c2e540198006001c01a8e590a220062012c003001a0ccc1db803505b6080c2fa84750a860b9418281ed0482009400f8349127e1f0c42880370f6e03a2012c003000e0edc01a82db0406396431b85130a22218c0179060803f150c1f183e7068e0e0467f882710061ff200cc003000e0edc01a82030a02396441885131922042a00ac00701aa0b7c09580ef104612aa009c0810006080c24f8f91069201cc49f81e9154a0264455830704c900460078005032a008400484f3098a1c240a59259002606741038de31ea23fdc17284b902c60d3c83580291f1d003e0018007004606540048203000a))) (q (ReplayFast.packedGroup 3 0x34007c007000609ec00280c90c12002413b850d0e1622a46528b9718420d240ca84631ac2067a006c003000a0a04055400b800e000c00482770046143410180050b661ab4248864924b6065417c807b04fe0de4006808f001500360018007001a080c2fa80090cba09dc011850d0d5a090c0218e07096e206c02e8803022d002e13d8c21010a2052004c003055e002c00480050bfe035c0ca8f8f017e39cc03a801700c6127c1b68d49040a4bec22586650b4e0494134400b801200142ff80d7032a3e3c05f8e7300ea005c03180af0016003c24f836d017203f454b8300801f0014004803300ed002e002800900c6) (q (ReplayFast.packedGroup 2 0x25c116920925660e04094400d8006008c000800d006a003c157400d832a002c002866502c2020a000c003055e0024002800b0bfe003409e81950002025c01684d50212154c1348bc501c201fc07d867c801b06540e980048017000c157800700060024011800b001a0de413b850d020a1c2a006c00b0046) (ReplayFast.packedGroup 1 0x930006001c00580050bfe035c0048277000209ec23680230a1a150c171800d027a3c6c38a82af0d06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463722 : (runProg 6 (evenMask 217) (s2463722,get4 s2463722 0) p2463722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  intro h28 h31 h32 h44 h48 h58 h59 h61 h63 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u31 Z1534 31)
  have u29 := (R u63 (R u32 (R u31 Z1538 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1541 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1543 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1544 31) 32) 63)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463722 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3654,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,(R Z4086 u29 29),Z935,Z935⟩,(R u6 Z1912 6),Z2675⟩,⟨⟨(R u71 Z308 71),Z3832,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1099 70),Z2122,Z2804⟩,⟨⟨Z510,Z3936,Z510,Z510⟩,(R Z1426 u96 96),(R Z2302 u61 61),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 Z714 71),Z4011,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1746,(R u57 Z2505 57),Z3433⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z974,Z4116,Z974,Z974⟩,(R u70 Z1951 70),Z2691⟩,⟨⟨Z368,Z3868,Z368,Z368⟩,(R u32 Z1181 32),(R Z2169 u122 122),Z2839⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3958,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1529 u96 96),Z2357,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R Z791 u96 96),Z4030,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1778,Z2579,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1004,Z4134,Z1004,Z1004⟩,(R u71 Z1994 71),Z2754⟩,⟨⟨Z425,Z3901,Z425,Z425⟩,(R (R Z1291 u28 28) u58 58),(R Z2221 u123 123),(R Z2885 u64 64)⟩,⟨⟨Z579,Z3975,Z579,Z579⟩,(R u65 Z1670 65),Z2393,Z3321⟩,⟨⟨Z854,(R Z4049 u29 29),Z854,Z854⟩,Z1822,(R Z2620 u59 59),Z3525⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3803,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1060 6),Z4153,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z2051,Z2776⟩,⟨⟨Z460,Z3920,Z460,Z460⟩,(R (R Z1372 u89 89) u123 123),Z2264,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z644 6),Z3995,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1718,(R u128 Z2464 128),Z3376⟩,⟨⟨Z884,(R Z4068 u27 27),Z884,Z884⟩,Z1851,Z2653,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z945,Z4103,Z945,Z945⟩,(R u6 Z1920 6),Z2679⟩,⟨⟨(R u71 Z312 71),Z3839,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,(R (R Z2140 u44 44) u58 58),(R u63 Z2811 63)⟩,⟨⟨Z519,Z3944,Z519,Z519⟩,(R u32 Z1492 32),Z2329,Z3178⟩,⟨⟨(R u71 Z727 71),(R Z4017 u27 27),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1752,Z2547,Z3439⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3722,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z979,Z4120,Z979,Z979⟩,(R u7 Z1965 7),Z2697⟩,⟨⟨(R u1 Z377 1),Z3876,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1202,(R Z2192 u44 44),(R Z2854 u127 127)⟩,⟨⟨Z557,Z3962,Z557,Z557⟩,(R u32 (R u31 Z1589 31) 32),Z2361,(R u128 Z3304 128)⟩,⟨⟨(R u1 Z802 1),Z4036,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1786,(R (R Z2588 u113 113) u122 122),Z3501⟩⟩,⟨⟨⟨Z164,Z3776,Z164,Z164⟩,⟨Z1032,Z4138,Z1032,Z1032⟩,(R u71 Z2002 71),Z2758⟩,⟨⟨Z437,Z3905,Z437,Z437⟩,Z1306,Z2252,(R u128 Z2890 128)⟩,⟨⟨Z607,Z3981,Z607,Z607⟩,Z1693,(R (R Z2404 u15 15) u48 48),Z3331⟩,⟨⟨Z863,Z4054,Z863,Z863⟩,Z1826,Z2639,Z3550⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3813,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1071 6),Z4158,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z2061,Z2783⟩,⟨⟨Z469,(R Z3924 u48 48),Z469,Z469⟩,Z1404,Z2268,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z653 6),(R Z3999 u48 48),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1724,(R u128 Z2473 128),Z3384⟩,⟨⟨Z894,(R Z4072 u27 27),Z894,Z894⟩,Z1869,Z2657,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z4107,Z951,Z951⟩,(R u6 Z1925 6),Z2683⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3858,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1148 71),Z2154,Z2818⟩,⟨⟨Z525,Z3948,Z525,Z525⟩,(R u32 Z1497 32),Z2337,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u32 Z751 32),Z4022,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1763,Z2554,Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3737,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z986,Z4125,Z986,Z986⟩,(R u7 Z1973 7),Z2706⟩,⟨⟨(R u1 Z385 1),Z3880,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1215 u96 96),(R Z2196 u59 59),Z2862⟩,⟨⟨Z567,Z3967,Z567,Z567⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2368,(R u128 (R (R Z3313 u96 96) u127 127) 128)⟩,⟨⟨(R u1 Z809 1),(R Z4040 u48 48),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1796,(R Z2593 u122 122),Z3510⟩⟩,⟨⟨⟨Z190,Z3783,Z190,Z190⟩,⟨Z1043,(R Z4143 u48 48),Z1043,Z1043⟩,Z2011,Z2762⟩,⟨⟨Z446,(R Z3909 u27 27),Z446,Z446⟩,(R (R Z1317 u89 89) u122 122),Z2256,(R u128 Z2896 128)⟩,⟨⟨Z613,(R Z3985 u27 27),Z613,Z613⟩,Z1699,Z2413,Z3339⟩,⟨⟨Z871,Z4058,Z871,Z871⟩,Z1830,(R Z2645 u123 123),Z3563⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3824,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z4163,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u57 Z2072 57),Z2790⟩,⟨⟨Z478,Z3928,Z478,Z478⟩,Z1411,Z2275,(R u128 Z3096 128)⟩,⟨⟨(R u70 Z667 70),Z4003,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1731,Z2483,Z3390⟩,⟨⟨(R (R Z919 u23 23) u27 27),(R Z4078 u29 29),(R (R Z919 u23 23) u27 27),(R (R Z919 u23 23) u27 27)⟩,Z1880,Z2661,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z963,Z4111,Z963,Z963⟩,(R u70 Z1944 70),Z2687⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3862,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R Z2165 u105 105),Z2833⟩,⟨⟨Z538,(R Z3952 u29 29),Z538,Z538⟩,Z1513,(R Z2351 u48 48),(R u128 (R u125 Z3187 125) 128)⟩,⟨⟨Z772,Z4026,Z772,Z772⟩,Z1773,(R Z2563 u58 58),Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3745,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1000,Z4129,Z1000,Z1000⟩,(R u7 Z1978 7),(R Z2726 u61 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3884,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1269,Z2214,(R Z2881 u64 64)⟩,⟨⟨Z575,Z3971,Z575,Z575⟩,(R u1 Z1650 1),Z2378,Z3317⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4044,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1802,(R Z2615 u59 59),Z3517⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3789,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1054 u69 69),Z4148,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z2035 u48 48),Z2767⟩,⟨⟨Z453,Z3916,Z453,Z453⟩,(R Z1321 u122 122),Z2260,Z2908⟩,⟨⟨(R Z628 u69 69),Z3991,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1707,(R Z2429 u127 127),Z3353⟩,⟨⟨Z876,(R (R Z4063 u27 27) u29 29),Z876,Z876⟩,Z1847,Z2649,Z3569⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),Z3828,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23)⟩,(R u70 Z1091 70),(R u57 Z2080 57),Z2797⟩,⟨⟨Z503,Z3932,Z503,Z503⟩,Z1421,Z2291,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u70 Z676 70),Z4007,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1742,(R u57 Z2497 57),Z3417⟩,⟨⟨Z928,(R (R Z4082 u29 29) u48 48),Z928,Z928⟩,(R Z1901 u69 69),Z2665,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3656,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z937,(R Z4087 u29 29),Z937,Z937⟩,(R u6 Z1914 6),Z2676⟩,⟨⟨(R u71 Z309 71),Z3833,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1100 70),Z2126,Z2806⟩,⟨⟨Z512,Z3940,Z512,Z512⟩,(R Z1427 u96 96),(R u125 Z2305 125),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 Z717 71),Z4012,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1748,(R u57 Z2506 57),Z3434⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3718,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z975 u28 28),Z4117,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1952,Z2692⟩,⟨⟨(R u1 Z370 1),Z3873,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1186 u23 23),Z2170,Z2844⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3959,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1530 u96 96),Z2358,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4032,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1780,Z2580,Z3491⟩⟩,⟨⟨⟨Z161,Z3757,Z161,Z161⟩,⟨(R (R (R Z1025 u5 5) u23 23) u29 29),Z4135,(R (R (R Z1025 u5 5) u23 23) u29 29),(R (R (R Z1025 u5 5) u23 23) u29 29)⟩,(R u71 Z1997 71),Z2755⟩,⟨⟨Z431,Z3902,Z431,Z431⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2222 u105 105) u123 123),(R u128 Z2887 128)⟩,⟨⟨Z580,Z3976,Z580,Z580⟩,(R u65 Z1673 65),(R u63 Z2394 63),Z3323⟩,⟨⟨Z856,Z4051,Z856,Z856⟩,(R Z1823 u44 44),Z2626,Z3534⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3805,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1063 6),Z4154,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z2054,Z2777⟩,⟨⟨Z463,Z3921,Z463,Z463⟩,(R (R Z1373 u95 95) u123 123),Z2265,Z3052⟩,⟨⟨(R u6 Z648 6),Z3996,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1720,(R u128 Z2467 128),Z3378⟩,⟨⟨Z886,(R (R Z4069 u27 27) u48 48),Z886,Z886⟩,Z1852,Z2654,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z947,Z4104,Z947,Z947⟩,(R u6 Z1921 6),Z2680⟩,⟨⟨(R u71 Z313 71),Z3840,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),(R (R Z2141 u44 44) u58 58),Z2812⟩,⟨⟨Z521,Z3945,Z521,Z521⟩,(R u32 Z1493 32),Z2334,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),(R Z4018 u29 29),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1754,Z2548,Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3724,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z980,Z4121,Z980,Z980⟩,(R u7 Z1967 7),Z2698⟩,⟨⟨(R u1 Z379 1),Z3877,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1210 u96 96),(R (R Z2193 u44 44) u59 59),(R Z2856 u127 127)⟩,⟨⟨Z559,(R Z3963 u48 48),Z559,Z559⟩,(R u32 (R u31 Z1590 31) 32),Z2362,(R u128 Z3307 128)⟩,⟨⟨(R u1 Z804 1),Z4037,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1789,(R (R Z2589 u113 113) u122 122),Z3505⟩⟩,⟨⟨⟨Z187,Z3778,Z187,Z187⟩,⟨Z1035,(R Z4140 u48 48),Z1035,Z1035⟩,(R u71 Z2003 71),Z2759⟩,⟨⟨Z440,Z3906,Z440,Z440⟩,Z1307,Z2253,(R u128 Z2893 128)⟩,⟨⟨Z609,Z3982,Z609,Z609⟩,Z1695,Z2409,Z3333⟩,⟨⟨Z866,(R Z4055 u48 48),Z866,Z866⟩,Z1827,(R (R Z2641 u113 113) u123 123),Z3555⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3816,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1073 6),Z4159,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z2063,Z2784⟩,⟨⟨Z472,Z3925,Z472,Z472⟩,Z1405,Z2269,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z656,(R Z4000 u48 48),Z656,Z656⟩,Z1725,(R u128 Z2475 128),Z3385⟩,⟨⟨Z896,(R Z4073 u27 27),Z896,Z896⟩,(R Z1874 u5 5),Z2658,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z4108,Z952,Z952⟩,(R u70 Z1938 70),Z2684⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3859,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1152 71),Z2158,(R u63 Z2820 63)⟩,⟨⟨Z526,(R Z3949 u27 27),Z526,Z526⟩,Z1499,Z2339,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R (R Z761 u15 15) u48 48),Z4023,(R (R Z761 u15 15) u48 48),(R (R Z761 u15 15) u48 48)⟩,Z1768,Z2557,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z987,Z4126,Z987,Z987⟩,(R u7 Z1974 7),(R Z2721 u61 61)⟩,⟨⟨(R u65 Z396 65),Z3881,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1225 57),Z2201,Z2863⟩,⟨⟨Z568,Z3968,Z568,Z568⟩,Z1640,Z2372,(R u128 (R (R Z3314 u96 96) u127 127) 128)⟩,⟨⟨(R u65 Z821 65),Z4041,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1798,Z2594,Z3512⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3784,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1048,(R Z4144 u48 48),Z1048,Z1048⟩,Z2017,Z2764⟩,⟨⟨Z448,(R Z3910 u27 27),Z448,Z448⟩,(R (R Z1318 u89 89) u122 122),Z2257,(R u128 Z2899 128)⟩,⟨⟨Z618,(R Z3986 u27 27),Z618,Z618⟩,Z1701,Z2415,Z3341⟩,⟨⟨Z872,Z4059,Z872,Z872⟩,Z1837,(R (R Z2646 u113 113) u123 123),Z3564⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3825,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1079,Z4165,Z1079,Z1079⟩,(R u57 Z2074 57),Z2791⟩,⟨⟨(R (R Z495 u15 15) u27 27),Z3929,(R (R Z495 u15 15) u27 27),(R (R Z495 u15 15) u27 27)⟩,Z1415,Z2276,(R u128 Z3097 128)⟩,⟨⟨(R u70 Z668 70),Z4004,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1733,(R u57 Z2490 57),Z3412⟩,⟨⟨(R (R Z924 u23 23) u27 27),(R Z4079 u29 29),(R (R Z924 u23 23) u27 27),(R (R Z924 u23 23) u27 27)⟩,Z1883,Z2662,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z964,Z4113,Z964,Z964⟩,(R u70 Z1947 70),Z2688⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3863,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1174 32),(R (R Z2166 u105 105) u122 122),Z2835⟩,⟨⟨(R Z548 u28 28),Z3955,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1514,(R Z2353 u48 48),(R u128 (R u125 Z3188 125) 128)⟩,⟨⟨Z778,Z4027,Z778,Z778⟩,Z1774,(R Z2565 u58 58),Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3746,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1001,Z4130,Z1001,Z1001⟩,(R u71 Z1988 71),(R u125 Z2734 125)⟩,⟨⟨Z421,Z3886,Z421,Z421⟩,Z1274,(R (R Z2217 u105 105) u123 123),Z2882⟩,⟨⟨Z576,Z3972,Z576,Z576⟩,(R u1 Z1653 1),Z2379,Z3318⟩,⟨⟨Z845,Z4045,Z845,Z845⟩,Z1812,(R Z2616 u59 59),Z3519⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3791,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1055 u69 69),Z4149,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z2043,Z2768⟩,⟨⟨Z454,Z3917,Z454,Z454⟩,Z1356,Z2261,(R u57 Z2926 57)⟩,⟨⟨Z633,Z3992,Z633,Z633⟩,Z1710,(R Z2431 u127 127),Z3372⟩,⟨⟨Z878,(R Z4065 u27 27),Z878,Z878⟩,Z1848,Z2650,Z3570⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3829,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1093 70),(R u57 Z2081 57),Z2800⟩,⟨⟨Z504,Z3933,Z504,Z504⟩,(R Z1422 u96 96),(R Z2297 u61 61),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u70 Z677 70),Z4008,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1743,(R u57 Z2499 57),Z3425⟩,⟨⟨Z929,(R Z4083 u29 29),Z929,Z929⟩,(R Z1902 u69 69),Z2666,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z939,(R Z4088 u29 29),Z939,Z939⟩,(R u6 Z1915 6),Z2677⟩,⟨⟨(R u71 Z310 71),Z3835,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1102 70),Z2135,Z2807⟩,⟨⟨Z513,Z3942,Z513,Z513⟩,(R (R Z1475 u89 89) u95 95),(R u125 Z2316 125),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u71 Z721 71),Z4015,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1749,Z2541,Z3436⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3719,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z976 u28 28),Z4118,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1958,Z2693⟩,⟨⟨(R u1 Z373 1),Z3874,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1193,Z2181,Z2845⟩,⟨⟨Z554,Z3960,Z554,Z554⟩,(R Z1531 u96 96),Z2359,(R u128 Z3301 128)⟩,⟨⟨(R u1 Z798 1),(R Z4033 u27 27),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1783,Z2583,Z3495⟩⟩,⟨⟨⟨Z162,Z3763,Z162,Z162⟩,⟨(R (R (R Z1030 u5 5) u23 23) u29 29),Z4136,(R (R (R Z1030 u5 5) u23 23) u29 29),(R (R (R Z1030 u5 5) u23 23) u29 29)⟩,(R u71 Z1999 71),Z2756⟩,⟨⟨Z433,Z3903,Z433,Z433⟩,(R (R Z1293 u28 28) u58 58),Z2250,Z2888⟩,⟨⟨Z587,Z3979,Z587,Z587⟩,(R u65 Z1679 65),(R u63 Z2396 63),Z3327⟩,⟨⟨Z858,Z4052,Z858,Z858⟩,(R Z1824 u44 44),Z2627,Z3545⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3806,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1065 6),Z4155,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z2059,Z2780⟩,⟨⟨Z466,Z3922,Z466,Z466⟩,(R (R (R Z1374 u89 89) u95 95) u123 123),Z2266,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3997,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1721,(R u128 Z2469 128),Z3380⟩,⟨⟨Z889,(R Z4070 u27 27),Z889,Z889⟩,Z1860,Z2655,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,(R Z4105 u48 48),Z948,Z948⟩,(R u6 Z1923 6),Z2681⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3841,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1142 71),(R Z2142 u58 58),(R u63 Z2814 63)⟩,⟨⟨Z522,Z3946,Z522,Z522⟩,(R u32 Z1494 32),Z2335,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z735 u95 95),Z4020,(R Z735 u95 95),(R Z735 u95 95)⟩,Z1758,Z2551,Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3733,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z981,Z4123,Z981,Z981⟩,(R u7 Z1968 7),Z2700⟩,⟨⟨(R u1 Z382 1),Z3878,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1213 u96 96),(R (R Z2194 u44 44) u59 59),Z2859⟩,⟨⟨Z561,Z3965,Z561,Z561⟩,(R u32 (R u31 Z1595 31) 32),Z2366,(R u128 (R Z3311 u127 127) 128)⟩,⟨⟨(R u1 Z806 1),Z4038,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1794,(R (R Z2591 u113 113) u122 122),Z3508⟩⟩,⟨⟨⟨Z188,Z3780,Z188,Z188⟩,⟨Z1037,(R Z4141 u48 48),Z1037,Z1037⟩,(R u71 Z2004 71),Z2760⟩,⟨⟨Z442,Z3907,Z442,Z442⟩,Z1309,Z2254,(R u128 Z2894 128)⟩,⟨⟨Z610,Z3983,Z610,Z610⟩,Z1696,Z2410,Z3335⟩,⟨⟨Z868,Z4056,Z868,Z868⟩,Z1828,(R (R Z2642 u113 113) u123 123),Z3557⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3817,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1074 6),Z4160,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u57 Z2067 57),Z2785⟩,⟨⟨Z473,Z3926,Z473,Z473⟩,Z1409,Z2271,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4001,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1727,(R u128 Z2477 128),Z3386⟩,⟨⟨Z898,(R Z4074 u27 27),Z898,Z898⟩,(R Z1875 u5 5),Z2659,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,Z4109,Z954,Z954⟩,(R u70 Z1940 70),Z2685⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3860,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1155 71),Z2161,(R u63 Z2823 63)⟩,⟨⟨Z527,(R Z3950 u27 27),Z527,Z527⟩,Z1500,Z2346,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z766,(R Z4024 u48 48),Z766,Z766⟩,Z1769,Z2560,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3742,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z998,Z4127,Z998,Z998⟩,(R u7 Z1976 7),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3882,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1226 57),Z2203,Z2875⟩,⟨⟨Z569,Z3969,Z569,Z569⟩,(R u1 Z1644 1),Z2374,(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩,⟨⟨(R u65 Z824 65),Z4042,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1799,Z2606,Z3514⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3786,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1051 u69 69),(R Z4145 u48 48),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z2023,Z2765⟩,⟨⟨Z450,(R Z3911 u29 29),Z450,Z450⟩,(R (R Z1319 u89 89) u122 122),Z2258,(R u128 Z2902 128)⟩,⟨⟨Z619,(R Z3987 u29 29),Z619,Z619⟩,Z1704,Z2419,Z3351⟩,⟨⟨Z873,Z4060,Z873,Z873⟩,Z1839,Z2647,Z3566⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3826,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1086 70),(R u57 Z2076 57),Z2792⟩,⟨⟨(R (R Z500 u15 15) u27 27),Z3930,(R (R Z500 u15 15) u27 27),(R (R Z500 u15 15) u27 27)⟩,Z1416,Z2278,Z3098⟩,⟨⟨(R u70 Z670 70),Z4005,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1736,(R u57 Z2493 57),Z3413⟩,⟨⟨Z925,(R Z4080 u29 29),Z925,Z925⟩,Z1889,Z2663,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z972 u28 28),Z4114,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u70 Z1949 70),Z2689⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3864,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1176,(R (R Z2167 u105 105) u122 122),Z2836⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3956,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1525,(R Z2355 u48 48),(R u128 Z3199 128)⟩,⟨⟨(R Z786 u96 96),Z4028,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1775,(R Z2566 u58 58),Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3749,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,(R Z4132 u48 48),Z1002,Z1002⟩,(R u71 Z1991 71),(R Z2749 u113 113)⟩,⟨⟨Z422,Z3897,Z422,Z422⟩,Z1275,(R (R Z2219 u105 105) u123 123),(R Z2883 u64 64)⟩,⟨⟨Z577,Z3973,Z577,Z577⟩,(R u1 Z1655 1),Z2380,Z3319⟩,⟨⟨Z847,Z4046,Z847,Z847⟩,(R Z1820 u44 44),(R Z2618 u59 59),Z3521⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3792,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1056 u69 69),Z4150,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z2045,Z2770⟩,⟨⟨Z457,Z3918,Z457,Z457⟩,(R (R (R Z1370 u89 89) u95 95) u123 123),Z2262,(R u57 Z2927 57)⟩,⟨⟨(R u6 Z638 6),Z3993,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1715,(R Z2432 u127 127),Z3373⟩,⟨⟨Z880,(R Z4066 u27 27),Z880,Z880⟩,Z1849,Z2651,Z3613⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3830,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1095 70),(R u57 Z2083 57),Z2801⟩,⟨⟨Z506,Z3934,Z506,Z506⟩,(R Z1423 u96 96),(R Z2299 u61 61),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u70 Z679 70),Z4009,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1744,(R u57 Z2502 57),Z3427⟩,⟨⟨Z931,(R Z4084 u29 29),Z931,Z931⟩,(R Z1904 u69 69),Z2667,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3660,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,Z4102,Z942,Z942⟩,(R u6 Z1918 6),Z2678⟩,⟨⟨(R u71 Z311 71),Z3837,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),(R (R Z2138 u44 44) u58 58),(R u63 Z2808 63)⟩,⟨⟨Z516,Z3943,Z516,Z516⟩,Z1481,(R Z2324 u105 105),Z3158⟩,⟨⟨(R u71 Z723 71),Z4016,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1751,Z2545,Z3437⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3721,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z977 u28 28),Z4119,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u7 Z1962 7),Z2696⟩,⟨⟨(R u1 Z376 1),Z3875,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1196,(R (R Z2191 u44 44) u59 59),(R Z2853 u127 127)⟩,⟨⟨Z556,Z3961,Z556,Z556⟩,(R Z1533 u96 96),Z2360,(R u128 Z3302 128)⟩,⟨⟨(R u1 Z800 1),(R Z4034 u29 29),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1784,Z2586,Z3500⟩⟩,⟨⟨⟨Z163,Z3775,Z163,Z163⟩,⟨Z1031,Z4137,Z1031,Z1031⟩,(R u71 Z2000 71),Z2757⟩,⟨⟨Z434,Z3904,Z434,Z434⟩,(R (R Z1295 u28 28) u58 58),Z2251,Z2889⟩,⟨⟨(R (R (R Z601 u5 5) u15 15) u29 29),Z3980,(R (R (R Z601 u5 5) u15 15) u29 29),(R (R (R Z601 u5 5) u15 15) u29 29)⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2399 63),Z3328⟩,⟨⟨Z860,Z4053,Z860,Z860⟩,(R Z1825 u44 44),Z2630,Z3546⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3811,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1069 6),Z4156,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z2060,Z2782⟩,⟨⟨Z468,(R Z3923 u48 48),Z468,Z468⟩,Z1403,Z2267,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3998,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1722,(R u128 Z2471 128),Z3382⟩,⟨⟨Z892,(R Z4071 u27 27),Z892,Z892⟩,Z1866,Z2656,Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z4106,Z950,Z950⟩,(R u6 Z1924 6),Z2682⟩,⟨⟨Z315,Z3854,Z315,Z315⟩,(R u71 Z1146 71),(R (R Z2143 u44 44) u58 58),(R u63 Z2817 63)⟩,⟨⟨Z524,Z3947,Z524,Z524⟩,(R u32 Z1496 32),Z2336,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z739,Z4021,Z739,Z739⟩,Z1760,Z2553,Z3445⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3735,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z985,(R Z4124 u48 48),Z985,Z985⟩,(R u7 Z1971 7),Z2703⟩,⟨⟨(R u1 Z383 1),Z3879,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1214 u96 96),(R (R Z2195 u44 44) u59 59),Z2860⟩,⟨⟨Z563,Z3966,Z563,Z563⟩,(R u32 Z1601 32),Z2367,(R u128 (R (R Z3312 u96 96) u127 127) 128)⟩,⟨⟨(R u1 Z808 1),Z4039,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1795,(R (R Z2592 u113 113) u122 122),Z3509⟩⟩,⟨⟨⟨Z189,Z3782,Z189,Z189⟩,⟨Z1041,(R Z4142 u48 48),Z1041,Z1041⟩,Z2005,Z2761⟩,⟨⟨Z443,Z3908,Z443,Z443⟩,(R Z1316 u89 89),Z2255,Z2895⟩,⟨⟨Z612,Z3984,Z612,Z612⟩,Z1698,Z2412,Z3337⟩,⟨⟨Z870,Z4057,Z870,Z870⟩,Z1829,(R (R Z2644 u113 113) u123 123),Z3559⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),Z4162,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u57 Z2070 57),Z2786⟩,⟨⟨Z474,Z3927,Z474,Z474⟩,Z1410,Z2273,(R u128 Z3095 128)⟩,⟨⟨(R u70 Z664 70),Z4002,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1730,(R u128 Z2478 128),Z3388⟩,⟨⟨Z902,(R Z4075 u27 27),Z902,Z902⟩,(R Z1876 u5 5),Z2660,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z957,Z4110,Z957,Z957⟩,(R u70 Z1941 70),Z2686⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3861,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1158 u95 95),(R (R Z2164 u105 105) u122 122),(R Z2829 u23 23)⟩,⟨⟨Z529,(R Z3951 u29 29),Z529,Z529⟩,Z1512,Z2348,(R u128 (R u125 Z3186 125) 128)⟩,⟨⟨Z769,Z4025,Z769,Z769⟩,Z1772,(R Z2562 u58 58),Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3743,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,Z4128,Z999,Z999⟩,(R u7 Z1977 7),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3883,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1237 u27 27) u29 29),Z2205,(R Z2880 u64 64)⟩,⟨⟨Z574,Z3970,Z574,Z574⟩,(R u1 Z1647 1),Z2376,(R u128 (R Z3316 u96 96) 128)⟩,⟨⟨(R u65 Z830 65),Z4043,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1800,Z2613,Z3515⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3787,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1053 u69 69),Z4147,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z2033 u48 48),Z2766⟩,⟨⟨Z451,(R Z3912 u29 29),Z451,Z451⟩,(R (R Z1320 u89 89) u122 122),Z2259,(R u128 Z2903 128)⟩,⟨⟨(R Z627 u69 69),(R Z3988 u29 29),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1705,Z2421,Z3352⟩,⟨⟨Z875,Z4061,Z875,Z875⟩,Z1846,Z2648,Z3568⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3827,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1089 70),(R u57 Z2078 57),Z2796⟩,⟨⟨Z501,Z3931,Z501,Z501⟩,Z1417,Z2287,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4006,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1741,(R u57 Z2496 57),Z3415⟩,⟨⟨Z926,(R Z4081 u29 29),Z926,Z926⟩,(R Z1900 u69 69),Z2664,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3715,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z973 u28 28),(R Z4115 u48 48),(R Z973 u28 28),(R Z973 u28 28)⟩,(R u70 Z1950 70),Z2690⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3866,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1178 32),(R (R Z2168 u105 105) u122 122),Z2838⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3957,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1526,Z2356,(R u128 Z3200 128)⟩,⟨⟨(R Z789 u96 96),Z4029,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1777,(R Z2567 u58 58),Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1003,Z4133,Z1003,Z1003⟩,(R u71 Z1993 71),Z2753⟩,⟨⟨Z424,Z3900,Z424,Z424⟩,Z1277,(R (R Z2220 u105 105) u123 123),(R Z2884 u64 64)⟩,⟨⟨Z578,Z3974,Z578,Z578⟩,Z1661,Z2382,Z3320⟩,⟨⟨Z849,(R Z4048 u27 27),Z849,Z849⟩,(R Z1821 u44 44),(R Z2619 u59 59),Z3524⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3801,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1057,Z4151,Z1057,Z1057⟩,Z2048,Z2771⟩,⟨⟨Z459,Z3919,Z459,Z459⟩,(R (R (R Z1371 u89 89) u95 95) u123 123),Z2263,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z642 6),Z3994,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1716,(R Z2434 u127 127),Z3375⟩,⟨⟨Z882,(R Z4067 u27 27),Z882,Z882⟩,Z1850,Z2652,Z3615⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3831,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1097 70),Z2117,Z2803⟩,⟨⟨Z507,Z3935,Z507,Z507⟩,(R Z1424 u96 96),(R Z2301 u61 61),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z682,Z4010,Z682,Z682⟩,Z1745,(R u57 Z2503 57),Z3432⟩,⟨⟨Z933,(R Z4085 u29 29),Z933,Z933⟩,Z1905,Z2674,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463722 ok2463722)
