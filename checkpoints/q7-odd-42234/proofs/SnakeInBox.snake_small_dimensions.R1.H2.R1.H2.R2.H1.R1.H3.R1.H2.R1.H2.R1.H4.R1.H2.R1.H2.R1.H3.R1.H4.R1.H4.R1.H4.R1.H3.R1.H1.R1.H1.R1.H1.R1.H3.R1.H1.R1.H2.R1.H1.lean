import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2464998 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8389369917) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 16912539772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665309) (lf 14832853197)) (node (node (lf 1695889) (lf 3277089) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 12215287860) (lf 129205167055019) (lf 129205167055019)) (lf 869299194305118384) (lf 7047258149)) (node (node (lf 819742003801809030) (lf 3440987) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8855301943827497287824) (lf 128657088397396) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410416439491) (lf 1117024664621465768)) (node (node (lf 2080595991) (lf 10201636888) (lf 2080595991) (lf 2080595991)) (lf 136901614297269) (lf 6241820755) (lf 140203773452495))) (node (node (node (lf 73733) (lf 140204310388927) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 14227767313) (lf 100617059360931) (lf 100617059360931)) (lf 1564735) (lf 69825364451415)) (node (node (lf 1204243) (lf 3178801) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 1491016) (lf 11879686309) (lf 11879686309)) (lf 15235326147) (lf 128108608643239)) (node (node (lf 828750302635278484) (lf 3359079) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6863008549520194945170) (lf 131956025983066) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14832771277) (lf 129207784521898)) (node (node (lf 1318945) (lf 1089622) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 6376054867) (lf 132507192074417))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 89464347790445215167578120) (lf 17046683665) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117023) (lf 14967087265)) (node (node (lf 7748434236364146507923) (lf 3277117) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 125356808634426) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 57731273498697)) (node (node (lf 120409073885339) (lf 3359091) (lf 120409073885339) (lf 120409073885339)) (node (lf 846776247694688404) (lf 136355146301546) (lf 846776247694688404) (lf 846776247694688404)) (lf 13893198023) (lf 13429734147099646853164)) (node (node (lf 6644097059) (lf 1105937) (lf 6644097059) (lf 6644097059)) (lf 103916399648923) (lf 1794139) (lf 2023635))) (node (node (node (lf 1417373) (lf 3260687) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 139648178307096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738221944865) (lf 6913024035)) (node (node (lf 117108525703317) (lf 3342667) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494582086001678942224) (lf 138551351017536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436416071) (lf 62129453998121)) (node (node (lf 85837127663781805736280084) (lf 3416479) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9076653868811560468630) (lf 5839167571) (lf 69826438291503)) (node (node (lf 29140078370853) (lf 14228185172) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 122610245001371) (lf 16712122600)))) (node (node (node (node (lf 548899) (lf 16980345020) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 10201735192) (lf 1368103) (lf 1368103)) (lf 106115557138605) (lf 139103053766869)) (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 116560312827956) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 869298094524989600) (lf 125909316706469)) (node (node (lf 18143619751945) (lf 3342685) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 139652204838996) (lf 3557187603) (lf 3557187603)) (lf 981897982156300482) (lf 7449960523)) (node (node (lf 6375858207) (lf 12080685108) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 6241820693) (lf 8855513644349823500462))) (node (node (node (lf 1122437) (lf 140204243271870) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 14630469649) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956063) (lf 69825364418639)) (node (node (lf 5570207763) (lf 3391797) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 15302312036) (lf 1433647) (lf 1433647)) (lf 14161633475) (lf 135805324288167)) (node (node (lf 1269787) (lf 3506535) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782356) (lf 126459138850916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465227) (lf 8389484645)) (node (node (lf 10805829785) (lf 15435874309) (lf 10805829785) (lf 10805829785)) (lf 9150418326558640242840) (lf 12617996332616565440534) (lf 132507124957360))) (node (node (node (lf 756683911430455428) (lf 3547567) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121824421) (lf 102264782405656) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866543) (lf 122060556337312)) (node (node (lf 29139004497941) (lf 3375425) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 136351925076026) (lf 12819226795) (lf 12819226795)) (lf 8412670172895966150788) (lf 62129454243881)) (node (node (lf 120409073868947) (lf 3539315) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091735) (lf 138554572243056) (lf 105015777091735) (lf 105015777091735)) (lf 16040714439) (lf 69826572574827)) (node (node (lf 12013838499) (lf 11275395112) (lf 12013838499) (lf 12013838499)) (lf 105015911211163) (lf 104576584825608357357961290) (lf 1728691))) (node (node (node (lf 253969) (lf 3178773) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 105564391079976) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238511067168) (lf 15504023779)) (node (node (lf 7822122132367603810436) (lf 3211601) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 14630469704) (lf 106114751783085) (lf 106114751783085)) (lf 50032947060803) (lf 128108608659625)) (node (node (lf 14832345243) (lf 3539325) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 6107619411) (lf 132507192090831)) (node (node (lf 88255274378863047984037892) (lf 14630838362) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738221977629) (lf 999920078253801626) (lf 16712007864)))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 1597573) (lf 1597573)) (node (lf 10846892702916925472774) (lf 1490961) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 139100905971885) (lf 14832804045)) (node (node (lf 139273) (lf 3408169) (lf 139273) (lf 139273)) (node (lf 368683) (lf 126455917625396) (lf 368683) (lf 368683)) (lf 6644342851) (lf 1044961022799544484)) (node (node (lf 88520954929301) (lf 3514795) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550840499) (lf 15704342614) (lf 12550840499) (lf 12550840499)) (lf 5436448837) (lf 109412288176132714901618730)) (node (node (lf 14966595743) (lf 12483338298) (lf 14966595743) (lf 14966595743)) (lf 106115288703129) (lf 117112149942421) (lf 1974385))) (node (node (node (lf 1105927) (lf 3162371) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 15704342545) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405495) (lf 17114587355)) (node (node (lf 10134659219) (lf 3522869) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 16644489336) (lf 7449485359) (lf 7449485359)) (lf 55530236715075) (lf 9076870068535266394278)) (node (node (lf 50031738707987) (lf 3309933) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996995733) (lf 138553766936676) (lf 103915996995733) (lf 103915996995733)) (lf 7449731147) (lf 8389484589)) (node (node (lf 12953329817) (lf 16107044869) (lf 12953329817) (lf 12953329817)) (lf 94905178124558541550665770) (lf 8120885321) (lf 132506722107568))) (node (node (node (lf 368645) (lf 3195149) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 10201251864) (lf 128105521160359) (lf 128105521160359)) (lf 7084410014100092207262) (lf 14765654176)) (node (node (lf 83418980732527781374738436) (lf 3522881) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 116561118134336) (lf 16040583343) (lf 16040583343)) (lf 56630151028807) (lf 66528037642341)) (node (node (lf 2214830107) (lf 3424633) (lf 2214830107) (lf 2214830107)) (node (lf 135802505322663) (lf 139654889193596) (lf 135802505322663) (lf 135802505322663)) (lf 62127843434569) (lf 69826572574799)) (node (node (lf 15235080355) (lf 1491079) (lf 15235080355) (lf 15235080355)) (lf 855787295844155546) (lf 122610379350227) (lf 16712130743))) (node (node (node (lf 385031) (lf 3211543) (lf 385031) (lf 385031)) (node (lf 96218878664867) (lf 119858042454056) (lf 96218878664867) (lf 96218878664867)) (lf 106115691389105) (lf 15772475619)) (node (node (lf 47830433718291) (lf 3359063) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607919) (lf 16107044936) (lf 132504104607919) (lf 132504104607919)) (lf 12175328513094859710530) (lf 136905372803301)) (node (node (lf 12684861589) (lf 3441023) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 6107586579) (lf 132507192058031)) (node (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810925) (lf 68725718605909) (lf 8389615675)))) (node (node (node (node (lf 1335443) (lf 1720444884831944766) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 12885426193) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697948) (lf 16980353181)) (node (node (lf 1187977) (lf 3162411) (lf 1187977) (lf 1187977)) (node (lf 499757) (lf 138550545711156) (lf 499757) (lf 499757)) (lf 97322144410151951708749891) (lf 13208364209916567371846)) (node (node (lf 101715631349911) (lf 3375461) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282388643) (lf 17046683734) (lf 12282388643) (lf 12282388643)) (lf 14027432139) (lf 129207851638955)) (node (node (lf 12819095703) (lf 1089608) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 120960574963860) (lf 7584161873))) (node (node (node (lf 581639) (lf 3227907) (lf 581639) (lf 581639)) (node (lf 31339370061861) (lf 16643981329) (lf 31339370061861) (lf 31339370061861)) (lf 106115691372719) (lf 140202699612367)) (node (node (lf 10403111059) (lf 3391803) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 12482838586) (lf 4228243495) (lf 4228243495)) (lf 97926090784102505085681668) (lf 9076870067985174806694)) (node (node (lf 102815008792731) (lf 3375473) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 136354877866086) (lf 103915996881045) (lf 103915996881045)) (lf 14027448523) (lf 8389533773)) (node (node (lf 2885984291) (lf 16912449541) (lf 2885984291) (lf 2885984291)) (lf 105016045559987) (lf 5704851481) (lf 811059))) (node (node (node (lf 630829) (lf 3326221) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 128653061865496) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588483047582) (lf 6778806339)) (node (node (lf 99516339626131) (lf 3227973) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695688745) (lf 126456722931776) (lf 62125695688745) (lf 62125695688745)) (lf 127007486173379) (lf 66527500738601)) (node (node (lf 6241394717) (lf 3187075) (lf 6241394717) (lf 6241394717)) (lf 9076653869361651925158) (lf 16174948559) (lf 61030076833839)) (node (node (lf 1351717) (lf 12886007872) (lf 1351717) (lf 1351717)) (lf 35738222026805) (lf 121510733439131) (lf 1144050661371723958))) (node (node (node (lf 647215) (lf 3277083) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 131952670539816) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 15772442787)) (node (node (lf 100615985504407) (lf 3211609) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607913) (lf 14227783764) (lf 132504104607913) (lf 132504104607913)) (lf 129206509478091) (lf 1117024664621465828)) (node (node (lf 1302559) (lf 1089543) (lf 1302559) (lf 1302559)) (lf 11511308769138242289688) (lf 14698569923) (lf 131407411994831)) (node (node (lf 125905692598437) (lf 16107233392) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187757) (lf 68725718556701) (lf 8255266907))))) (node (node (node (node (node (lf 286727) (lf 1711436586065559612) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 17046683655) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021045) (lf 16980353243)) (node (node (lf 1302663) (lf 3293473) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 102266661453876) (lf 129205167022243) (lf 129205167022243)) (lf 869299194305118368) (lf 13134550210374361710628)) (node (node (lf 819742003734659206) (lf 3490139) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466419) (lf 131955623329876) (lf 1466419) (lf 1466419)) (lf 129206509461699) (lf 1117024664621449384)) (node (node (lf 4228112411) (lf 11274616837) (lf 4228112411) (lf 4228112411)) (lf 106115288719529) (lf 51132995624981) (lf 140203773452463))) (node (node (node (lf 172037) (lf 140204310257855) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 14228267092) (lf 127005338427555) (lf 127005338427555)) (lf 35738356244511) (lf 52232909938719)) (node (node (lf 1543675923) (lf 3211569) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 14228570196) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 135805726957799)) (node (node (lf 828746454143238280) (lf 3408231) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1482805) (lf 136354072559706) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 1071985919098699946)) (node (node (lf 35736342749209) (lf 14630821978) (lf 35736342749209) (lf 35736342749209)) (lf 7084382990303170461848) (lf 6376054855) (lf 132507191877809))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 92369177608216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015911309487) (lf 14966988961)) (node (node (lf 1220629) (lf 3211583) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 126456320278586) (lf 12819243183) (lf 12819243183)) (lf 954875284410613892) (lf 57731273498665)) (node (node (lf 102815008776339) (lf 3391859) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 138554169589866) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972619) (lf 13429788193594112835628)) (node (node (lf 6644129827) (lf 10200743943) (lf 6644129827) (lf 6644129827)) (lf 103916399583387) (lf 52233044189211) (lf 2023603))) (node (node (node (lf 1679517) (lf 3293455) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 98967321215016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568176) (lf 7181459523)) (node (node (lf 117110136316053) (lf 3359055) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494649641645491191824) (lf 139650862661696) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453641) (lf 66527500509225)) (node (node (lf 10805813403) (lf 3441021) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 6107603027) (lf 110620845065368920025317422)) (node (node (lf 55528357437477) (lf 704519) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 120410684874907) (lf 136905708339384)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980345020) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 11274616849) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138589) (lf 121510733455517)) (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 12080300084) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 128108474179749)) (node (node (lf 2214797333) (lf 3211615) (lf 2214797333) (lf 2214797333)) (node (lf 3959840803) (lf 14630469718) (lf 3959840803) (lf 3959840803)) (lf 1053955576194228418) (lf 7449960491)) (node (node (lf 10805829787) (lf 1490949) (lf 10805829787) (lf 10805829787)) (lf 136901614297257) (lf 51132995510293) (lf 9372026984762365821102))) (node (node (node (lf 1220741) (lf 140204243140798) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 15301640209) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705583) (lf 69825364418591)) (node (node (lf 1812127763) (lf 3424565) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 15436529766) (lf 3288719403) (lf 3288719403)) (lf 15235375299) (lf 128108608413863)) (node (node (lf 50031738724379) (lf 3391851) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363446580124630417428) (lf 128658162139236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465223) (lf 7181475917)) (node (node (lf 12953329823) (lf 15436128358) (lf 12953329823) (lf 12953329823)) (lf 9150449853405433495704) (lf 5839167561) (lf 1085498367650955440))) (node (node (node (lf 237585) (lf 3383707) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 105563317338136) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866527) (lf 14899970208)) (node (node (lf 46732801155093) (lf 3408193) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 138550948364346) (lf 16040452267) (lf 16040452267)) (lf 1026937276964839556) (lf 66527500755017)) (node (node (lf 837756402579759250) (lf 3252619) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 135802505339063) (lf 139654083887216) (lf 135802505339063) (lf 135802505339063)) (lf 16040845519) (lf 69826572574823)) (node (node (lf 15235063971) (lf 12080021511) (lf 15235063971) (lf 15235063971)) (lf 102816351084699) (lf 104576584825608357357961242) (lf 135255098540210))) (node (node (node (lf 385041) (lf 3195157) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 11274879016) (lf 58827831861283) (lf 58827831861283)) (lf 11806208974138999439392) (lf 15772459235)) (node (node (lf 7822230220957683957892) (lf 3342673) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849709) (lf 15301640264) (lf 132503030849709) (lf 132503030849709)) (lf 50033081278531) (lf 136905372803303)) (node (node (lf 10805813397) (lf 3359103) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 5839151171) (lf 132507192090799)) (node (node (lf 95119098552483) (lf 15301640199) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311925) (lf 990912328639266970) (lf 8523849851)))) (node (node (node (node (lf 1204359) (lf 69826438225983) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1491089) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 139100905971869) (lf 16980353237)) (node (node (lf 270353) (lf 3424553) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 128654940913716) (lf 3288703013) (lf 3288703013)) (lf 5033746499) (lf 125909249589412)) (node (node (lf 84122774184073) (lf 3162467) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170915) (lf 16107044950) (lf 12148170915) (lf 12148170915)) (lf 663629) (lf 131407411962059)) (node (node (lf 10671579287) (lf 12885426181) (lf 10671579287) (lf 10671579287)) (lf 136902151184565) (lf 121510330671253) (lf 7584211049))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 15704662122) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 14967070879)) (node (node (lf 10403094675) (lf 3211577) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 16912924796) (lf 3154468903) (lf 3154468903)) (lf 55531042021443) (lf 8781695141208057757862)) (node (node (lf 10404224882845128286226) (lf 3342701) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 99517816152213) (lf 139653278580836) (lf 99517816152213) (lf 99517816152213)) (lf 6375989319) (lf 8389533797)) (node (node (lf 7084274890716363292816) (lf 16107217008) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 94905178124558541550665754) (lf 5839069209) (lf 1007715))) (node (node (node (lf 630789) (lf 3244301) (lf 630789) (lf 630789)) (node (lf 128104447402121) (lf 119856968712216) (lf 128104447402121) (lf 128104447402121)) (lf 9371810785588751548590) (lf 1859683)) (node (node (lf 86321931657363) (lf 3547567) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 12885606464) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687899719) (lf 62129454227529)) (node (node (lf 1946378261) (lf 3449251) (lf 1946378261) (lf 1946378261)) (lf 135802505322647) (lf 12396576851988690042896) (lf 69826572574767)) (node (node (lf 12013887651) (lf 12482723847) (lf 12013887651) (lf 12013887651)) (lf 846779546229620890) (lf 122610379350219) (lf 17114783975))) (node (node (node (lf 647175) (lf 3162395) (lf 647175) (lf 647175)) (node (lf 102816082665643) (lf 125355600674856) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389089) (lf 15504007363)) (node (node (lf 10256524826167014998022) (lf 3408215) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106114751766697) (lf 16643981384) (lf 106114751766697) (lf 106114751766697)) (lf 12175328519692063703115) (lf 132506789388457)) (node (node (lf 14832345237) (lf 3473791) (lf 14832345237) (lf 14832345237)) (lf 66524816023593) (lf 14698586323) (lf 140203907735759)) (node (node (lf 125905692565667) (lf 15704342535) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810909) (lf 68725718605901) (lf 8523833451)))) (node (node (node (node (lf 1597587) (lf 14093884496544365527102) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 12886089792) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401632412) (lf 139103053717709)) (node (node (lf 1319057) (lf 3195179) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 139650057355316) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 13208364209916567371814)) (node (node (lf 101715631349909) (lf 3391845) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282388627) (lf 125358956118106) (lf 12282388627) (lf 12282388627)) (lf 13758980293) (lf 130857656139978)) (node (node (lf 14966579351) (lf 14227767301) (lf 14966579351) (lf 14966579351)) (lf 106115288604825) (lf 117112082825364) (lf 7583965233))) (node (node (node (lf 1122439) (lf 3260675) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 16644186232) (lf 57727649128485) (lf 57727649128485)) (lf 106115691372703) (lf 140202699612319)) (node (node (lf 14161207443) (lf 3440955) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 116560715481146) (lf 7449468967) (lf 7449468967)) (lf 117111747289283) (lf 1908841)) (node (node (lf 120407194837147) (lf 3408241) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571364) (lf 138553901154406) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027448519) (lf 8389533741)) (node (node (lf 6644080675) (lf 16912523388) (lf 6644080675) (lf 6644080675)) (lf 105016045559979) (lf 8120868889) (lf 679987))) (node (node (node (lf 9887797121271134814212) (lf 3162383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289417) (lf 131951596797976) (lf 128104984289417) (lf 128104984289417)) (lf 9371806279240076607646) (lf 6778806307)) (node (node (lf 117108525670547) (lf 3375433) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605737) (lf 128655746220096) (lf 35737416605737) (lf 35737416605737)) (lf 113263053914246) (lf 57731139051561)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 9076653869361651925142) (lf 16174948557) (lf 69826438324303)) (node (node (lf 29139809902627) (lf 589831) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311931) (lf 121510733373595) (lf 2039929))) (node (node (node (lf 9961593105864873607174) (lf 3490077) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 136350717116456) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 8634112179769926238370)) (node (node (lf 100615985488019) (lf 3293529) (lf 100615985488019) (lf 100615985488019)) (node (lf 7084346957107568115856) (lf 119860995244116) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410282221763) (lf 9150666052579048063144)) (node (node (lf 2214846491) (lf 1187845) (lf 2214846491) (lf 2214846491)) (lf 106115288719541) (lf 14698569875) (lf 131407411994799)) (node (node (lf 125906229469349) (lf 16643981319) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187741) (lf 12839352759550854397980) (lf 8255266875))))) (node (node (node (node (node (lf 286739) (lf 2072796) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 17046757502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021037) (lf 14832853149)) (node (node (lf 1433735) (lf 3227941) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 105565196386356) (lf 837765199746654370) (lf 837765199746654370)) (lf 869299194305052832) (lf 128108474425541)) (node (node (lf 1253401) (lf 3178845) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 136353669906516) (lf 3959857203) (lf 3959857203)) (lf 129207314800843) (lf 1925227)) (node (node (lf 6375596059) (lf 11275378728) (lf 6375596059) (lf 6375596059)) (lf 106115288719513) (lf 46734814781461) (lf 9372026984762366017742))) (node (node (node (lf 303109) (lf 140203773386943) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 704529) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956091) (lf 69825364451407)) (node (node (lf 1812111379) (lf 3309873) (lf 1812111379) (lf 1812111379)) (node (lf 12684992677) (lf 1491030) (lf 12684992677) (lf 12684992677)) (lf 14161600707) (lf 131407277777095)) (node (node (lf 828750302635278472) (lf 3424615) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 29140480991253) (lf 138553095848026) (lf 29140480991253) (lf 29140480991253)) (lf 990906280989769924) (lf 7584178277)) (node (node (lf 10625473221738958618640) (lf 15301640197) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9150449853405433594024) (lf 5839052823) (lf 132506789224625))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582280) (lf 98966247473176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309471) (lf 14832771233)) (node (node (lf 29138736029715) (lf 3277119) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 128655343566906) (lf 16040468655) (lf 16040468655)) (lf 1026932878448541828) (lf 66528037642343)) (node (node (lf 120407194820755) (lf 3424627) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091763) (lf 139653681234026) (lf 105015777091763) (lf 105015777091763)) (lf 16040714443) (lf 1957999)) (node (node (lf 11208532131) (lf 10201653272) (lf 11208532131) (lf 11208532131)) (lf 105015911276715) (lf 51133398278171) (lf 1859795))) (node (node (node (lf 1679533) (lf 3326223) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 12215189544) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568160) (lf 7181459491)) (node (node (lf 117110136348821) (lf 3457359) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494649641645356941328) (lf 14227767368) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 99135754491495030974873608) (lf 132506789404901)) (node (node (lf 10537361557) (lf 3473789) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 5704933443) (lf 132507192090855)) (node (node (lf 55528894308389) (lf 1106006) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 999920078253867210) (lf 16712122552)))) (node (node (node (node (lf 1204357) (lf 16980345020) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 11275477032) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472877) (lf 139103053766861)) (node (node (lf 1695919) (lf 3309863) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 119858847760436) (lf 3288703019) (lf 3288703019)) (lf 4765294659) (lf 127558718603460)) (node (node (lf 1677893641) (lf 3318163) (lf 1677893641) (lf 1677893641)) (node (lf 3959840787) (lf 15301640278) (lf 3959840787) (lf 3959840787)) (lf 1679437) (lf 7181459499)) (node (node (lf 10805829783) (lf 1491077) (lf 10805829783) (lf 10805829783)) (lf 136901614297241) (lf 12544200348022960848916) (lf 9372026984762097385646))) (node (node (node (lf 1351813) (lf 140203706269886) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 15302008932) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216705567) (lf 12913148743045081579550)) (node (node (lf 5570256915) (lf 3473717) (lf 5570256915) (lf 5570256915)) (node (lf 3288719399) (lf 15704965226) (lf 3288719399) (lf 3288719399)) (lf 8338874188302428700867) (lf 131407143297191)) (node (node (lf 50029859659795) (lf 3178861) (lf 50029859659795) (lf 50029859659795)) (node (lf 11363464594523139899412) (lf 131956697071716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6376005711) (lf 7181475885)) (node (node (lf 10805813401) (lf 15704342533) (lf 10805813401) (lf 10805813401)) (lf 9150449853405299277976) (lf 8120885333) (lf 132507124760752))) (node (node (node (lf 368657) (lf 3211529) (lf 368657) (lf 368657)) (node (lf 128104447402149) (lf 10201137176) (lf 128104447402149) (lf 128104447402149)) (lf 140200551833775) (lf 122060556337312)) (node (node (lf 46732801187861) (lf 3440961) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 139650460008506) (lf 12819226791) (lf 12819226791)) (lf 43435608825923) (lf 66527500754985)) (node (node (lf 981871590655615122) (lf 3375481) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107859607) (lf 138555109113976) (lf 101717107859607) (lf 101717107859607)) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 11476983971) (lf 12080701492) (lf 11476983971) (lf 11476983971)) (lf 855787295844221098) (lf 104576584816600607743361050) (lf 17114800375))) (node (node (node (lf 647185) (lf 3227925) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 116559507521576) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421881) (lf 15369789635)) (node (node (lf 7822230220957885309060) (lf 3391829) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 15435874376) (lf 106114751783081) (lf 106114751783081)) (lf 58829979639883) (lf 132506789404841)) (node (node (lf 12684894365) (lf 3383707) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 5839151123) (lf 140203907735783)) (node (node (lf 99517145063587) (lf 15301927012) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311917) (lf 999919527894007962) (lf 8389615723)))) (node (node (node (node (lf 1335431) (lf 1720444884832075870) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 12482723857) (lf 96218610196643) (lf 96218610196643)) (lf 7084401006900703232156) (lf 14832803997)) (node (node (lf 401425) (lf 3457321) (lf 401425) (lf 401425)) (node (lf 401453) (lf 131953475846196) (lf 401453) (lf 401453)) (lf 6644359235) (lf 127558718357668)) (node (node (lf 101715094462613) (lf 3195235) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170899) (lf 16643981398) (lf 12148170899) (lf 12148170899)) (lf 630853) (lf 131407411962027)) (node (node (lf 12819095707) (lf 12885991488) (lf 12819095707) (lf 12819095707)) (lf 101716973658265) (lf 120960574963908) (lf 7584211025))) (node (node (node (lf 188423) (lf 3195139) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 16107044881) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 17114587343)) (node (node (lf 12013707411) (lf 3277113) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 17047142526) (lf 4228243499) (lf 4228243499)) (lf 55531042054213) (lf 9076843046387410583718)) (node (node (lf 10404368998033204142098) (lf 3285391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447589) (lf 128658296356966) (lf 103916265447589) (lf 103916265447589)) (lf 7449862223) (lf 7584129101)) (node (node (lf 1335331) (lf 16643981317) (lf 1335331) (lf 1335331)) (lf 94905178124558541550600218) (lf 8120885273) (lf 1007667))) (node (node (node (lf 368669) (lf 3260685) (lf 368669) (lf 368669)) (node (lf 101716705222821) (lf 125354526933016) (lf 101716705222821) (lf 101716705222821)) (lf 9371810785588751548574) (lf 6913040483)) (node (node (lf 99516071190675) (lf 3391811) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 119859653066816) (lf 1450033) (lf 1450033)) (lf 56630687883331) (lf 62129454227497)) (node (node (lf 6241361947) (lf 3473785) (lf 6241361947) (lf 6241361947)) (lf 135801968320663) (lf 14027448525) (lf 69826438324327)) (node (node (lf 15235113123) (lf 12483354682) (lf 15235113123) (lf 15235113123)) (lf 855786745484361882) (lf 122610379350171) (lf 17114783927))) (node (node (node (lf 385055) (lf 3195163) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 126455112319016) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 15504007331)) (node (node (lf 87421443301523) (lf 3424599) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030833321) (lf 16912449608) (lf 132503030833321) (lf 132503030833321)) (lf 113813212455107) (lf 136904835899561)) (node (node (lf 14832607389) (lf 3539327) (lf 14832607389) (lf 14832607389)) (lf 66524816023577) (lf 14295916739) (lf 140203907735727)) (node (node (lf 125906229436579) (lf 15704580202) (lf 125906229436579) (lf 125906229436579)) (lf 95509714830349899919622172) (lf 68725718605853) (lf 8523833435)))) (node (node (node (node (lf 1597603) (lf 1720444884026638398) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 589841) (lf 127005338443943) (lf 127005338443943)) (lf 9298010295745849426076) (lf 139103053717661)) (node (node (lf 1450129) (lf 3244331) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 12483739706) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 13208337187768711561254)) (node (node (lf 6789122479188201341064) (lf 3424613) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824099) (lf 126458467762266) (lf 12550824099) (lf 12550824099)) (lf 14832738507) (lf 130857656139946)) (node (node (lf 14966841503) (lf 14228168788) (lf 14966841503) (lf 14966841503)) (lf 136902151184553) (lf 990909030104334484) (lf 13577312605488242360368))) (node (node (node (lf 1237127) (lf 3293443) (lf 1237127) (lf 1237127)) (node (lf 57728185999397) (lf 16912449553) (lf 57728185999397) (lf 57728185999397)) (lf 140200686117047) (lf 1144036915530023070)) (node (node (lf 12013756563) (lf 3506491) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 12482953274) (lf 7449600047) (lf 7449600047)) (lf 125907840311491) (lf 62129454243941)) (node (node (lf 102814874558611) (lf 3457393) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571348) (lf 139653412798566) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966989007) (lf 8389435469)) (node (node (lf 2886000675) (lf 17046683653) (lf 2886000675) (lf 2886000675)) (lf 105016045559963) (lf 8120770585) (lf 1666398938913718322))) (node (node (node (lf 1286289) (lf 3211535) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 136349643374616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 7181492323)) (node (node (lf 117110136283283) (lf 3490121) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446953) (lf 131954281152576) (lf 62126769446953) (lf 62126769446953)) (lf 126457193447558) (lf 66528037642313)) (node (node (lf 6241361941) (lf 3375485) (lf 6241361941) (lf 6241361941)) (lf 9076626847213796245654) (lf 1080978823360118928) (lf 69826438324271)) (node (node (lf 55528088969251) (lf 1105992) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504365) (lf 122610245066955) (lf 206716307046456))) (node (node (node (lf 1302673) (lf 3178785) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 138549740404776) (lf 102816082649251) (lf 102816082649251)) (lf 106115288670369) (lf 1876069)) (node (node (lf 711652314142883974) (lf 3359067) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8855234388183685070992) (lf 125358553464916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206375243971) (lf 1080992019110461608)) (node (node (lf 4228128799) (lf 1089553) (lf 4228128799) (lf 4228128799)) (lf 101717107974313) (lf 981901281160872082) (lf 140203773485263)) (node (node (lf 125906229502117) (lf 16644104312) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472891) (lf 12839492372788570325020) (lf 8255135803))))) (node (node (node (node (node (lf 548883) (lf 2072764) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 10200743953) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021021) (lf 121510733455565)) (node (node (lf 1695879) (lf 3309861) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 12080185396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 869299194036617376) (lf 128108474425509)) (node (node (lf 1677910037) (lf 3277149) (lf 1677910037) (lf 1677910037)) (node (lf 3557187619) (lf 138552693194836) (lf 3557187619) (lf 3557187619)) (lf 129207314768067) (lf 7449960547)) (node (node (lf 4228112407) (lf 12080021509) (lf 4228112407) (lf 4228112407)) (lf 136902151184567) (lf 6241820741) (lf 9372026984762366017710))) (node (node (node (lf 565253) (lf 140204243271902) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 1187926) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956079) (lf 69825364451359)) (node (node (lf 3422724115) (lf 3375413) (lf 3422724115) (lf 3422724115)) (node (lf 846773498580123812) (lf 14631223386) (lf 846773498580123812) (lf 846773498580123812)) (lf 15235342531) (lf 131407277777063)) (node (node (lf 828750302635262088) (lf 3457383) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11363464596172608782372) (lf 139652607492186) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1695823) (lf 8389533803)) (node (node (lf 10805829789) (lf 15301910628) (lf 10805829789) (lf 10805829789)) (lf 9150449853405433594008) (lf 52232641470535) (lf 132507124957392))) (node (node (node (lf 684626317392527492) (lf 3514795) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826477860678565896) (lf 12215058456) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866551) (lf 14899970256)) (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 131953878499386) (lf 11745452199) (lf 11745452199)) (lf 1026937276495052932) (lf 62129454243913)) (node (node (lf 120409073901723) (lf 3473779) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091751) (lf 136355548954736) (lf 105015777091751) (lf 105015777091751)) (lf 14966972615) (lf 62129856929895)) (node (node (lf 11476967587) (lf 11274616839) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 52232909905947) (lf 1859763))) (node (node (node (lf 918828892453732484) (lf 3490067) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (lf 11806208975238779502624) (lf 106993846205060452603936802)) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524526761) (lf 704584) (lf 97318524526761) (lf 97318524526761)) (lf 1663051) (lf 136904835916005)) (node (node (lf 12684861595) (lf 3506557) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 5704933395) (lf 140203907735787)) (node (node (lf 55528894341157) (lf 14630469639) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977645) (lf 999920078253867162) (lf 136905708339384)))) (node (node (node (node (lf 1335429) (lf 16980345020) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 12080783412) (lf 56628003266595) (lf 56628003266595)) (lf 139101174472861) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 3375401) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 125356405981236) (lf 3020251173) (lf 3020251173)) (lf 5033730115) (lf 127558718603428)) (node (node (lf 3825410069) (lf 3342687) (lf 3825410069) (lf 3825410069)) (node (lf 12282405043) (lf 15435874390) (lf 12282405043) (lf 12282405043)) (lf 630859) (lf 61030076801067)) (node (node (lf 12819112095) (lf 12482723845) (lf 12819112095) (lf 12819112095)) (lf 106115288703145) (lf 121510330785941) (lf 9372022478413690945710))) (node (node (node (lf 1613957) (lf 1148553160883421374) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 15435874321) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 11732417495893935505438) (lf 14967070927)) (node (node (lf 82814444134824463330082835) (lf 3506485) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228259887) (lf 16107618416) (lf 4228259887) (lf 4228259887)) (lf 1613893) (lf 9076870068535266394310)) (node (node (lf 50031738740763) (lf 3195245) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608667668) (lf 136354743648356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449747535) (lf 8389484621)) (node (node (lf 12953329821) (lf 15704563818) (lf 12953329821) (lf 12953329821)) (lf 1531963) (lf 5839167513) (lf 1085498367650955440))) (node (node (node (lf 630801) (lf 3178765) (lf 630801) (lf 630801)) (node (lf 128104984289447) (lf 116558433779736) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833759) (lf 14899871904)) (node (node (lf 83417800140907063963435012) (lf 3473729) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 12885491776) (lf 16040452263) (lf 16040452263)) (lf 56629748359235) (lf 57731273269289)) (node (node (lf 1286173) (lf 3408249) (lf 1286173) (lf 1286173)) (node (lf 135802102669479) (lf 139654620758136) (lf 135802102669479) (lf 135802102669479)) (lf 1712209) (lf 62129856897071)) (node (node (lf 12013854883) (lf 1490951) (lf 12013854883) (lf 12013854883)) (lf 855787295844221082) (lf 104576584825607806998102042) (lf 16712130791))) (node (node (node (lf 253959) (lf 3277077) (lf 253959) (lf 253959)) (node (lf 10994736874783114616866) (lf 11274993704) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 15369789603)) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 15704342600) (lf 132503030849705) (lf 132503030849705)) (lf 58829979607107) (lf 136904835915945)) (node (node (lf 14832378013) (lf 3408255) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 6107586627) (lf 132507192058063)) (node (node (lf 125905424130211) (lf 15435874311) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311901) (lf 1810525) (lf 8389615707)))) (node (node (node (node (lf 1597575) (lf 1720444884832075838) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 12483436602) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401697964) (lf 16980353229)) (node (node (lf 663569) (lf 3506473) (lf 663569) (lf 663569)) (node (lf 368677) (lf 136351522422836) (lf 368677) (lf 368677)) (lf 6644392003) (lf 1892455)) (node (node (lf 88520954929289) (lf 3260771) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550856883) (lf 16912449622) (lf 12550856883) (lf 12550856883)) (lf 761933) (lf 131407411765419)) (node (node (lf 14966579355) (lf 589829) (lf 14966579355) (lf 14966579355)) (lf 136901614280873) (lf 990909030104334484) (lf 7584210993))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 16107315312) (lf 31338833174565) (lf 31338833174565)) (lf 140200686117051) (lf 17114587295)) (node (node (lf 14161191059) (lf 3359035) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 105565599039546) (lf 7449468971) (lf 7449468971)) (lf 55531042086981) (lf 9076870068535266164902)) (node (node (lf 87421711769747) (lf 3309935) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 131956831289446) (lf 103916265447573) (lf 103916265447573)) (lf 100949364644900102929465414) (lf 7584129069)) (node (node (lf 2617548835) (lf 16644087928) (lf 2617548835) (lf 2617548835)) (lf 94905178115550791936065562) (lf 8120868937) (lf 811091))) (node (node (node (lf 630813) (lf 3293453) (lf 630813) (lf 630813)) (node (lf 128104984289445) (lf 126454038577176) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751483038) (lf 7181475939)) (node (node (lf 117108257235091) (lf 3457347) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622121) (lf 125357211287616) (lf 35737416622121) (lf 35737416622121)) (lf 56630687948871) (lf 66527500738633)) (node (node (lf 2214830101) (lf 3539321) (lf 2214830101) (lf 2214830101)) (lf 7010591510958326464662) (lf 132505178595533) (lf 61030076833871)) (node (node (lf 8338730055520019054755) (lf 12885426183) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1548349) (lf 121510733439179) (lf 16577781943))) (node (node (node (lf 647199) (lf 3244315) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 128654135607336) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171377) (lf 15772442819)) (node (node (lf 100615582834835) (lf 3490135) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607917) (lf 17046683720) (lf 132504104607917) (lf 132504104607917)) (lf 120410416455883) (lf 136905372803241)) (node (node (lf 8117414157133615939732) (lf 1105925) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 14295916691) (lf 140203773485287)) (node (node (lf 99517413531813) (lf 16107044871) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187765) (lf 68725718556749) (lf 8523833403)))) (node (node (node (node (lf 873787397950718084) (lf 14093884496544365527102) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 1187912) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808193998979228) (lf 1826911)) (node (node (lf 1712273) (lf 3309867) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 12886392896) (lf 12684992683) (lf 12684992683)) (lf 14161584323) (lf 13208364209916567142438)) (node (node (lf 720660063086346376) (lf 3457381) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824083) (lf 128657491050586) (lf 12550824083) (lf 12550824083)) (lf 14027432133) (lf 130857655943338)) (node (node (lf 8191210140627843104918) (lf 704517) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184537) (lf 120960574849172) (lf 132507192074449))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582308) (lf 16912621692) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117039) (lf 14967087313)) (node (node (lf 14161240211) (lf 3522875) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (lf 125908377182403) (lf 66527500755045)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (node (lf 828761849185206420) (lf 131957099724906) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040730831) (lf 8389435437)) (node (node (lf 3422871587) (lf 17046741118) (lf 3422871587) (lf 3422871587)) (lf 103916399648939) (lf 1549304248150851608) (lf 2023651))) (node (node (node (lf 1417361) (lf 3244303) (lf 1417361) (lf 1417361)) (node (lf 8560081976655523119240) (lf 138548666662936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356228145) (lf 6913024067)) (node (node (lf 99516339658901) (lf 3162443) (lf 99516339658901) (lf 99516339658901)) (node (lf 91880723694654925561987088) (lf 136352327729216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 126457663250566) (lf 66528037642281)) (node (node (lf 6241624093) (lf 3391869) (lf 6241624093) (lf 6241624093)) (lf 9076653869361651826838) (lf 1728595) (lf 69826438291535)) (node (node (lf 55528894275619) (lf 14227767303) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 122610245066907) (lf 136905775456441))) (node (node (node (lf 1433745) (lf 3211553) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 139649252048936) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 6778806309)) (node (node (lf 819738705199775878) (lf 3391835) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8855301943827497320592) (lf 126458065109076) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314784459) (lf 1117020816129425576)) (node (node (lf 6375612447) (lf 10200743941) (lf 6375612447) (lf 6375612447)) (lf 101717107974297) (lf 1744981) (lf 140203773485231)) (node (node (lf 6641602578041397330052) (lf 16912449543) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665325) (lf 14832853205) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p2464998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x283c20f8841142e305c18b84470baa0534651801900fe017c3e583cd0e2a0a1a420c96b147e32ec50d83eb142602045198a3b0f9a28b451b85ef112a0c144af89631082210c46588ab0fca0d8c1c6838b0652282450682dd021611aa667c7c70e3532ee0408a33147632ec5094ccd8dce19a43474cbb813a026c21e8387090d329e3f883e1100528ce6538a26912b1fc444a4a2d944e02044b58a2d194e28ea516ca3f0f9a32ec3b38a330fc21bc45164ca78b62287a4b5c613194d0206653808100fa17fc31e493992d625b449c4ccb8f1a1c6a664c311079d331e0718126998b31444014cc38e8e330632e8698997f10844144b8181862e0265ec0dd06810eae1d280e3075532ee04f809d0f5932863f98ca099731b9c3c64cb792e224964a98924996b07941938bc5174d32ce338871a9963006400d867a995f0c3c33487ca995b0f5c4014cab83ca0cba654c2dd0489329e5118a270b56287a605c7d118153296478894c994701f402e80bf029932863a48814993f15ec0a54c9d87160d7264dc3d71019326611286b8992f089435a4c958a1617b2468c97508ca212642488d09927134c648c7550d31323e3aa869a991b15ac4184c8b8c12201241ac95b10692dfe5bf807a99130324194484f86d20c141ec83269067213c02d4831906620c2643c43d090d32161f588029907032c1944a2d8e5228b2640c07b0ec6218c48689369037109440d48df92b2237a20cc49d0a36132220bc41900c2105a1a6c1c5069a0cfa63fc5730bcd2f964038be5081d31f62ad87b09797087c131440f881e2f2a63dc51f0d1931e63b882230d6131de1c1835898e731cc63ac617100931ce40288070c322f2a638cba10a1131be29184c298db148c2644c6998d231b453586d515d531b637086d314e531a66348b2c8d2319a43484c6b900a201c206860e98d32bc436d8a7897072e0c57686db14e92e0e36086c314d5183e3078b8298cf10f44154c3392aa1f72458c8b118661f72632c2c50f4d318e0f78c618cde1a3a62fc7c50d1d317625f868c98b70a940334c5987321f9262bc6710d5d31561b187e498a70d8c3f44c51977a2572627c99b188b31144cf4c4d8e962f3260acc151369312e1eb8806982b30543e8898a982b30544bf87e5071a262a624c767172923d64a988f491e325b44784c47933631162d58996976f26a45db89a4918b01ec2178861126a2312621c2090d3d31062a7864c97a307ec5e84c3f89a61a6261ec66b0e3930ee33587ca987307ec3798c378cd61a3a297c52d0a5d2f661c78bd8986b184c4074c339092255a618c31107ee0cea432c90f107f01ec41f8864985f1f443f24c2d87c20eca615c7c70e3930a63af8814984f0e043f34c15982a267a201c403101930960a483d49127254c4494c2396da200a425c96b109624643414c2180ce13043494bb7804e00945db4b6d96da22aa60fc6550d31307632a869c983719543a586bd0d352fde2188bf69833087c3584c17862e111c1e74c158b66265a609c781104d3046166808e981f1bc43f04c0d8dd61f82605c3810fc914be297881498130e4c3f248a992c222a2603cc071029246e4b0891a97832d9c3a58bc092a3210c4a84c07977e2d9a602c8a110e725644394c0392a2254c4664c01903214d440b485d80f604d442e887592b621d25fdcbfb114d2ffe5df881897fb1d4440a4bfb909625ac40c4bf985f2121a5fbc31706b52fd62ac87ac97e713040334bf18fa20c3c1c0835a912b0f6c4014845908a22525f7c7bd114e25b44a04bed87fa201a5f5c6ef17d30e743f14be7914e212c4b5881497cb186c4024be390062f864a78bdf92c2257a5eec30f06f60d6a5dacbb511292f6e0fd868e97b30be42444bd58ae62f525ebc3d907612f562ff85e697a721244584bd18de61a3a5e7c40710192f36425896b102d2f2e20680669793253c4b088a9065523b64b088ec978f0e5c3f34bc5923e22b25e1c7bf0d1d2f0640b8bbf929a2ef64b6896a977724844a64bb989a21a625dbc6550d052ed649f89549117252c4454bb3870e1f8a4bdc3b1116f212c45b497792f625dc2228443011d237601280230655225e1c387e4908f225c42388dc9763184c4024baf87261f8a5d6c65d0f792e365c688a897570c3c3e8838106b92ea618283e1064d24864b68920974f12d43414ba58f9a1f925d1c40900cd2e8628e8804972f15245cb4b9f8f0615240474b9d85061c8a5cdc2190dde1ad25ccc7cf0f952e5e168808e972b1f344134b938f920f042f34b918ee6209a5c7c91b171b25844a74927927e249a39bc84f0e6d2e2e1e7819d0bcd2e260a485e6923f211448f47378e6e016a38ac71510512e1e3e986710f9520de41b80c7106a002a5c2c6930d1a1bd40ff4b838c1a019a5c0c4af0b352dfe42e885180b620dc4284b7d8e8e1a6a418c83100152dee33b85070e412de6005805b106225644274b77880a20325bac5050c7217925b9c31107ee0f3a5b8c00b00f620d44ad885c96df217403d4b6d9086258a5b5c7bd16be25044b6894c96d3128424e871a96cf1b143ee4b65843e1ad25b1c1d90d252d8625f869296bf1b443ee4b5d95221b1454a4b5b86d22a7a5acca9f06e629925abcaff0d8a2c0a5aacaa10b622a925a9cb53165e2ce435e8b4696a72d4c59486c516592d4e35f86d1166d) (q (ReplayFast.packedGroup 6 0x256614e81fe80bf2da433584c100bd007e4d9801e92a726844ac494b933a254a4a4c9951295251e4c68948928b26ec4a34941936e251249fc9bf128124d64d7893e925f266449a4917931224ba48ac981122d244e4d589149223269c489490d930a2442481c9911219231e4d1890288a71f5c22940458f9e011204ec97d118d00c64bc8030811f0afc04e403b805200ea023c029008d008604880330041005e00b808e802b005404740138026023a00fc9f9003d25664f2801e92a7278400f494b93b2007a4a4c9d1003d251e500801e928b27f400f4941940a007a49fc9f5003d24d64ee801e925f273400f4917938a007a48ac9f1003d244e4f6801e9223272400f490d93aa007a481c9e9003d231e4e0801e810b021400f40838106007a020c041003d00fe01f801e806300c400f4087810e007a01ec03d003d016e463805a80f7243403d400b921a002a47dc90d11f5220e486888290c724d44314855926a215241ec935107920ee49a883a9073252c41c488592962212436c94b10d9199e4ad866691ff256c497489b92b6226a435c95b10d5219e4ac88669133256444c48d792a6235a47ec9611a1521664b0885891ef258447f48b992c222e246ac96d11a921864b6886091a725b447e48bf91a622fa0b0c91102c102be48880ae91cb244448148e3922223da29bc93f0a6d126649f84988f7b25243de48d7928a1ef246ac9410f7921ee4a387bc8ccf245433348679226199a431c9170ccd14de472853690c3238c29b449991ae126242cc8d50931058643d8160815f219c057407b90c601ea42ac86100f5016e42c805a90a7214c02d483d90aa016a005c83d001520ee41d800a907320e40054d7d8d8a1b2c5784b9d8cf22e7265ac6db196934560208d1480fb15ec03e4bbb8caa2eea6afc66b1abd0d3618c834c90371fdc40d461d808218725f4c6f517d1114e18c84529a371f5c6be4d0f8fae346a657c3851a1d31e63eb8cae973f19d463c4b9b80822e7a171c09505c50b8604a82e085cb025417241a581260692068c02301a10b7e04a82de83d300940f440f3806a03ca108c0370421084e01b82128973009c25c4553812e154a022c675173500860108044819f008c0674d338fd6205a17fc3931861027604e82fe98df0e3c6994c6d805e31ba26fc02f18d9136e02084da89bb010426e44c78082137a024c02f098d00ee01d80488abb027c2ae40e78056039a074c02b01d103ae01580ea85fb027417e42fb813a0bea180c09d060106ce04d81b2808f00ec0234b9780822e5a07ec03d01f9040601e810081ff00f407f422f807e08ba114c03f0451040e01e8102898700bc26140ed805603b2103c02d040d08b601f822c846300fc118422b807e08aa264c02f0991131601784c4899700bc2654205805a0812100c02d0401080e016820283ff00b40ff4d418056350267cc51b19f11066017841885ff0a6c17f4d7d862e346a6bdc065083d35e60d88650975b1de46bb49399272205a4a1c96112862eb26bbc5050e3535d63d4853f0f6135ce3a287a89ae3141433887790e3535be37787e69adb34a45814d6b83f209926b4c3271157254c4554d6783f21a3a495c961125535960b1848297d71f3c5f54d638f9a20a26b0c27305a5357e38d851b0d1935763e787e69ab7065c1e7485b90b601ea6acc4f90e35355e31a882c9983134c6604d558a361a4a6a9c3f31005354606483f30651351e6a38b051a9b35345724d4f82ba0ca242bc05b121a215a6a6c5b115f1352e3e483ce9a930e743f44d47873a1fa45f68b070dea1bdc68ecd1d15f93516251871a9a871c9c5834835906a002a615cc2b079923664a588d89a8302cc0b280ea9a7f073c0e683cc9a7b0a741e64d3b8e8a20ba69cc729160134de3aa88149a6b0a0c1e64d3383f630c2698c1ab028e067a697c5b115c934b637a87e29a570be43d44d298e4e2c02693cb031a3e2c1a692c56915f5348e338871c9a430b1c38e4d1f8e662bf268ec7331605346e10f835888ab109454f4453844a0d821afc4550112114a1abc35f0f860d5a60cc7d7183134663158818992f19d43eb8c969a2f1ed43dc8ce7102d345626d853b0a921eaa30ec445172d186e30e861b00cd186630b861900cd344e031806508292eee35f87dd17761a72688c33f067605c40744d0f887603e41ad4d0d958a0f6c56d4d0b92861ef2608c03f182134263ba84491051341e015802f0b35341637886949a070b0c3d44d0185861eb267fc305153933f62f385e90952142a67dc6550cae2cd242dc95910b533e624e850a99ef0c141934cf5888e0d82679c7cd0fc133c62f7889499df0a0c39048ef92a623ba676c5070e3524764a9891c99cf339c4b94ceb8de21f9a674c66b0d19339e493869899cb19ac0fd869299c71fcc40b47198e320f52670c0bd0295337e18787ca99bb1d1438e4cdb977e205266cca1b1031335e19087ca99ab1f3c6064cd3996e2052668c2190d6132ee44a8ca397c21f7264ac42106b128ce02e8a2d813e026c3274a1b977e1f7250bc4e70e3525ae4b9895f8f3a24f649f893c90bf0c543e548438a121c82420c425102d15f600c801d0af91c5642f807a810319a403fc6e50d1901f600d81491929017e284871a80bb284c02e8a33181628ea02eca13197602045198a3b0f9a25ac03e805f00ba) (ReplayFast.packedGroup 6 0x227c42b8a311a4628ba76dc055060a055c0a8832d1db30edc0ed826e9daf1f3c3e88aaa9dab1ccc57549bb8dce26ea769c31b06322522644c36b191237fc4284ed1884a37961ec8de49d1f109440c43dd860a0f747474ecf8a82142a75cceb90bc93b365f08ca69d9725643904ec992b21a3a763c6530d353b162bd831b0f953b0e2b48b149d8321444198b6f10621d4427585369d7f1c945a04e0587b2381275ec3191d7719e43e54eb9832e17aa75bc2270d71315e5948b2b0fae315a75ac1650166039a64dc5730c1216640618c9b0651353e1828d4e90bb326c182832907660ec4063818510b9353e1ef8d4e9d67145c4284eb196de3abe44d826e99130c141ef8c889d5b0edc133871c87c70f8c14883b09d5710b42158b6e876b0ec41da830d0269283e5078013002e005448b49bb93761f2a754c4e90b913a9e6e58a529d4b253c4a688b9177a0ecc2e18818830322e474e40ab830202ac09a4ea3994e17bc2cc4ea18caa1b0c3414e9f830639fa715c3051c553a7605280a9076e23f415a8e8c9d370c141f08ca70a2e25ec482815502ba0ecc1948e99915622ea482c5fb107a241a431c517060a0f842fd89051212241c439805b1bfe0a4439888a717a60edc4ab81350fba001400380ad0d9a218c46a4e97802a243274ac015128125ee182897a9b8f371c0684e938de22eca748c75516713a3e0f0832c93eb2c142b98a3b136e2cbc744866b13ea038406b85950e3a2504260827900cd3a36386826e9d17275c4e789c30fa236fa744cb051d0f15cc2cc4e8599ee37fc741c1db16f13a0625f85949cff0c146ff8329107a029443c81349cfb0c144b1895d1156235c45b83b30762070c387826f00aa078409a80c7065939de18283e11cf630044b8896f11562f7c45c8e391bfe329c1d985f71cee21cc4194e7b860a0f8442a885b10f239ec65385f70bf220cc4bdcdff052225ec4534e7b860a258c4ae88ab116e39dc1d94e79819a0cb273bc3051c720ca473ac0c7026939ce493887a9ce337345234e6f86da0c141f0894f129a2f7c45488b9194e388467b8e390652145c0ed80c70b0620cc429883911aa21cc44c8663026a39b613783b69cd71f3c35c4e69952a1d2c5484e6795261d2454a4e658cb6196441a4e638aca159c41a4e61839a0a1272fc5611631397618c831b127d396e0488095048d39661d98e578252179a72ac2b1057608fa729c9b7147631aa728c9511175393e721826e9c9b225c4c64e4b8e962b62724cad71c361bc43a58adc9c8f2cb43a48b2a9c8b373454f4e438aca390633188d69c7f19e471ec2790e3938ee1b18c2f14c938e618283df019a0ca271bc017002600fa71ac875113609bc1db80a5026938ce44d8b6e9c6319ac3494e2f8cd21b9434748b183ca1b644588cf69c5b22ac715c3291c53030c2cc485d856e2172713c54319f1388e71183b29c4b1b9c3464e23917e25d2710c36d1bff0c146ff45858f6e16143414e1f8aca159c4184e1d8fca373454f839f148d386e56b86e715b138660658a429c2f383447e8e158ae220e266cc42506e63362709c74300b624ca708ca2f13de2dfa707c6e315d52e0648d88a90d062e041954e0d8cc6382e2b788fc9c1308341058b709c0f1b8c3ee4cdb99b61f72702c84f0476118a701ca7b1bca2d1a700c2dd08c537fe1ee8dfd83c20c9a6fdc247048a06dc1094df59bea186c4024df98ae215bc0978b709bef2b3c1c38aa09beb19ac40382a5053e1a4c38e8721097e15146384df3884a2b4a6f8c229038a1a3a6f7c84912e937b6378868e9bd71b9c6f4c7cf0fc1379e6e68aa49bcb0b741b284629bc71b9c5764de1873e1fa26efc7d10fc12ece3e88bb29bbb21b443b4ddb8cba1d5447e8dd992de20526ebc54909b5287e4cc8a1f17c937562ba84bf0959374e216842b16fd37463e3835a912f1f4444b4dcf8dd61f8a6e6c7d10fca0e1c1c68a4a9b971f441c687e49b9304c45bc4dc790da214a6e2c8a712d9370e18288fc9b831f3c6dfc39f0fc936f63e6882a9b771c945a44db59b6a04ca6dcc319045536de47e896e97f710945fd896c9b6b21d45b74db39b660dcc1b48a629b6729a41b68a849b6329941b68a8092db0f644b64daf8fee1fd455f4dad84ea1c7a6d5c9110e5224d26d4c0e508160cf26d3ca6506ee291a6d2caad0e522aa26d1c197029936861bb8043048d367e59986d914fd367616582cf03ad366e11186b89b332cbc3948b409b2f0a0c38e4d958a861c6a6c9c7f10fda2b126c8c7ef0fda2c7a647c65d191d363e54e8455103136365578ca11559362e0cb814a9b132d143948b3293fb27f459f87291659361e33c8d8586261f2a6c1c7f10fd62b326c0c5750cee1f2a6bfc19b01f9342e0cd8102940b19cc3574099813200ea500ca6506e2291a4fec7270e662caa4fcc9b71476019a4fac66b19d927c63998b2e93db2aa44d78a8093d300bc25f89d493cb166c0b9859493c30c542bb87ca93bb1fbc3f88abe93b30a6c38e49a380320c544d149d5864200f401f835693a3018c0a549cd808200fc35c49c98d2625660e38958938b1b7c3ee49c1948a0e3454049bb8cd61c7434781d312b126be0f28ba89357174c38d49a381ba25f619f833d054a08024bcc5730a0e13fc2e984c50b2925b6182836503ca0c9a4b0c66b0ae612fc4adc5070959))) (q (ReplayFast.packedGroup 6 0x37fc46e8733194e17bc2f987930f2e1e542cc859f1c221f143e085770aea00bc4e6805f13d628ac6e9405f895e37fc215842d060a237470881050842017c6448dd3111200e401989db1bf6211c272405f9462284402f8453011603f251ec42b085a1fdc59189e714522714755894f117238d211ac2351625289e5e989570fba233e3718af0846b16c4578409f813e08d453e88cf1e5229c43108a6e941b06c432549ff86ce320a467ce3b119e29a41ec84250fee0c1440c8975109225c4455832908ca030c0d089ff14da032c5218dcb14c927fe309859f0ca2192c29e851f0ab9233e4c28a0d18e51c3e2b08a6c846b027c3fb8305046a393438789ff147a2d24570842507b20d94513470f9e7a3ca479f88cf0e1e22a44658ad312bf109478c48cf86ca0dac6f3470f9e7e31343878ad312da2c32387c6270c4a37fc30f87f7060a37ac467895f0ac62f3421283d91e3233dc46688cb1192076c46b88b9177a0ec479888170e1e1d2c13789ef145e38ca5e6ce45060a312c776495f8fee2b4457f84251e321d2c5e688c8919f37ac30986470a9e2b4c587842505ba3c64364874b12be233a626c7f715aa3c5c2128f191bd623246268b1c9e7f1fdc182862b0c52188456a89e7145210941ec83651e32233446588c9115622e45de8cf7065237fc1d98f31102e076c0a98b6f0e9238d279ecf291cb53cee3fb8b6f1d5625aa79cc5730bfe1662792c72516212196432862c9de7225c5524e5b964239463108b12846b027c72882351692394c5704df78946150426d4235846a394c6fb8a9e9ca70d947924df78fa21f941b18f251b9a37dc51bc5b315a508d63fb830515ba10941ec836517f62064596897112ea22ac492884919ee0ca4231823b046a2abc3e889b3146e372c3f08a5b0dce032c59b8b03191e322c6fa8b3e9ca3027c726c883112e2aca441ce4d00ba31ca42ec81519421d2c59a409f8fee0c1404f8a7b14f221745348db3084a0f6444188170e8a1d243a58a7714ea19c438e8a6b04ce1b741d88e510fb9220e1ec830512e225bc4ba88ab12a222e4424884f06522d7c1d883b308ca06e4147815302f6042c0f481a51106221a42ec09f14fa29ec537885d180716b4536485d930a28345f2409f813e3c6c6018f1b0fee0c1442e4a279de63c6204fcf2b1e3a027c7298e5b144e3cd679a8ae69e6f025c04a879c9e6b16dc57c4a278afe026c5134f3395de16dc5804f318fee10ac797c753102d396e2d88e5a9e47293c73cc1b1070a120a72dc62115d2322c697c5ad15c928b60b58650813f39e43fb836d138a253c4aa894d115221145de8819102a1d4404f8a2d00ba34bc72d857f01362f9272dce2106da0c1446e86df15f238e479181e50e6a396c4f18dd29e4716dc5754d2f98e619ac7914a2d86da27144a68bbd19422c4204fc09f143f16b4697409f8b62287a02ec05d1459026e015802f133a184c2cf405d8136027c02e86509e5b16c45774f2b96263c3657885b1168d300e5a48ae11e1a10946018f189c0b3c6c3fb8add084a336440c897112ea22ac7024e53962a18847298b229e53180c4024f23805a00bc3494a27944e31ca789c24704860ab41714e79947626dc6394e03860a0f7c73c4c9b960616b4589485d9e463ca442e89fb14722b7c2128e0290bb1fdc4e2894f129a255c45488b9177a21247898f191802205c56989d714320c143fb862115aa180c64d8ad11c722172789c4251e262b4a794cf1b0fee0c145a389f7136228d456e8af1084a0f6437187dd129e253445488b9177a37fc427832907660ec4600881703b606140528153056e01ec42a8b6f106a227c43c826f1c1a04d2791cf1b1e463c9456f8f27959e16c45694f258fee109478c8def10313c8e3fb8b4715ba2bc43718cd89e4315cc2ff85e50c92141478fc4ff0ab93c7658b8af50b622d3278dc36d06ca2b7a789c8a9084a0c1431085ad1e262b52701ce0307b23bce46688cb119222ac45c8bbd1bfe33dc1d98ef307613c661ec8e009e2f2b5478ac96d16353c4e64d8ad09e2316d45894e0590923812787c1bd04dd380e56f83d91c0538165a38e0515b93c365a68b4906da27126e7c7cf1b9d25ae3a982d912d53c2e14a82e292d725ac40b420b8cc2082c34d4f098b2a3c1e24e8f058a36131271ec7bf1c793c0e3048594807700ec0934f018cc620e277fc2af04893bf62b986090b313bee43c889f0cd62dec39084ff1dde076419680c70b0604d446b80751d1b070c7464ef991560ca277bc5f70bf2374c2c483dc9d3f215c44f83e1060a3a7a77ac7f7114e2f4c5de8969102a329c3a88edf8bee17e476f49e98cd615cc2cc85950f96035c18c89e8899b10ac21683e1060a0dac6448d5117520ca4755890510a6076c0628551107213347604ef39802205c0ed8185056e3abe5b787491d5d3bc628d85ea9cfb1ccc5394e63860a257445b83b1056e0ecc4b188ab1dc601ec42a8b6f113e21e473e85671cc604d40ed8e789ddf130c3494b6d96da329a776c36b19053b665b683289d3f2ea474f8ed899cf1d7c2688ce718513bae39c8c889dd3001405283dd04dd3b9e11c879c939315cc5528b11161a1f4433587cb06360c644a989e913922dea772c73314a93b8e011802506593b8635d86c91dae1f9a76fc73b1ba53b7647a85a89a47099c3a2875304de) (q (ReplayFast.packedGroup 6 0x187c1f087f7060a2c8c58a862913e225ac2b088d5106e1ce439d89f99ba6380c11e8ee6906f15844fd8a391d562c8c477842b085a26d43fb83050a9e1924302860113f20a2c513851113ea16347218665106d289e215842d10b6239e47385ab0aa527d643a830500ae14442c680c71c6a04d40e183b692d72c142ff896a93e3109456f8a3913f626d42f78edf12d721c4472c72716811e5651c89fb136a1e52423c0ab0cce28e44fd89b5108e2f4c4b48795994e1cec3938795164618942744795968217bc2128adf147227ec4da861f10e21e5424b4871960a3a2463f8eb503623c82423c66707c22ea40ed884712ba21c445ec621162921c645b83050652030c6ff842b085a28e44fd89b50fee2c8c79c8b051c72031c58a86290ac23aac46a8e350cc620d2423cdff147227ec4da8ca71a9e1ce46e987958c522c52333c3e10fee0c141b686df138a253c4aa894d17be22a445c893d177a329c39d8ee3064e3cc46a787390e4e076c33383b1102e1d2c69146679a9e0c141f08ee30fee204c79b88331d3e22642e18e6c899b0ec4385881687bb253c5ef8ca70fee0f8428b88a906da353c45c88b1085a10ac6e986251cde218a055c0ab168d03ce18283e10b120ca2055c36d144e326c1b6830507c20ca40618f391cb5017e04f805f0fee3c6c0798e53099a2b7c50c89c5129a2ef440c80ab102903ce7028b4680bf027c1f087f7060a3cac02f80f3103225c44b78893115625445ef88b9194e1cec1d883b30e721c9c1ee8155060a0f8477187f717520ca44e281d903b628e44f88b4110a220cc41e866b11d22264437868f04de1aec03a807905b225ac1598e7f0aa609142f88043147903ce07983dd86da2c52079c0f312e225444e28b1481e713343fb8815144a2c54055c7510e9637fc18288dd08561b7c4e2894f12aa2f7c4228ca71a9e1ce43cb88531ba6024644580331bf5017e04f8f2b07c21fdc182805f06da0dac4da89fb147229740d88091103225c44b788f517be22e4653873b07620ecc39c87330e4e099c0aa885110662cbc5a0887110e6226433580f3120a02ac38e85610b521c842a288d7092a070c433826f0d2e0aa43c640f391ea15a4097813111ae03cc0e185a9092a20c2048c05f06da0dac52e8a3913f626d43fb8091114e2f4c77a8bbd12d220546508ca70e761d143a88b410bde1ccc27489f516450246215805f06da0dac52e8a3913f628ec4da836307c21fdc1828091160a15841ee897112de25cc47a8bdf117224f4653873b092217e42fb87270ea220f442b8879113e16242f8832d060a08f40ed823904de1e741db852b015616a21eec5610fee2054650874b0ea21e541ee44919dbe329a1eeceab07c21fdc18283dd065a076c0f28497194e258c47788d70b1a124433344978bf217dc6e940918842017c1b6836b14ba28e44fd8a3b136a0d8c1f087f7060a0ebc2bf80911646125c4b7897317be22e449e8ca70e7617cc2fa84e9106620f43a8889910de211c19680d1000a3a72423c23d04721e742a88af2892f15a43fb881519421d2c3a884970f2b030c01d44979d560f843fb830507ba0cb40ed81e509d2329c4b1895d11ae234c33384970b9113a62f985f51ba502461b68ab106d629741b18f390ae617fc06180d70b2a0cb40ec81e5165e12fc4a0866f0e4e1a3c5a087010fae27a202fc3e10fee0c14266832900be024440c897112de25445ef89c5194e16245824091908e02442b4879509d225c44b7895117be271465385f116091e5651c8a21138a17c476644e98fee20543a88ba903b637fc18283e1065223743998eab0f2a27145828e39018e17c46e98835194e13a44ae88d30b911e563fb88150ea23aac44d874b194210ac216830507c20ca446e894f12aa2f7c47e8ca70cce12546a785f30f2a06047604091885637fc18288dd0fee02444b8896f12a22f7c45c89c5194e28e458285f90bee1c9c74f4091885610b442387f7102a328445e874b0121211e4fd85ad13bd02465d481db1bfe28e404889c50426253c4238888917b1fdc40a8751194210ac2168ba903b637fc18283e1065223747558847129e27145828e391dee38d465388bf12d1211e18283e106522f7c45c8ca71a9e38d2266c3e10fee0c144538bd3116e2ef44b48957103220546508ca70e7627143a2875116821ce44da89fb147227c43358dd302aa3ab202fc3e10fee0c1446e832901863ce402f881912e225bc4a88bdf1172271465383b1076627ec51c89f1164617bc6a785f30e4e099c09885c50b32167c5a08e8511ae1f142ba84c10cbe1c8438e8b390ef2142202fc30507c20ca45d481db1bfe23742bf87f700be25c44b7897312a22f7c4e28ca713f628e45918d4f0be620cc41e889910de2bcc0c084cd01a1017e2158ba903b637fc18283e1065215fc39987f7102a32843a5875100be211c2b488bd1112084c0488eab007200d44fd85a9194a2712048c091012a28e436f89c5176a091245ec86b113609bc51e83b7117622f446b88e50cce125c2e74a3d826204ac06848479752076c6ff830507c20ca45918a3d138a353c766405f8fee20543a88ca1085610b45d481db1bfe0c141f0832911ba35440628a3d0ad2017c4b1895d12a2234c4e289fb14721c546e988390be63aa202fc3051aa21d443a58745085610b41f083290186) (ReplayFast.packedGroup 6 0x2ef44248ba91bfe0ec41d98f31102e257c0ed81850e9209bc44f879300f508f63fb8e9b0c42278c4b542398fee18946008c511d350586038809104720c141f0823d12c622ac771895d116e259c248836b084a10ac3fb8793030239c439c873b0e4e14ac28886251d56374c44d80cd1db604ac0b04511892208f44b18965127a257445b84250f26060439d8739060a0f844558ee306d6204c29b86290a2227e229bc4251bcd14ae21281810f26187c2f78edf0c5228346f94511885a10ac41f890f0e2a0c141f088ab1dc63b7c75588ef0fee18b42b088d7144e1444295858d1c86199406388388a5701644fa4491884a10ac3fb88470f26060411e896312ba22ac45b8e391bfe1ce43938dd30c4a3a7a11ec42503021e4c42384910c523bcc6f94239812201c411e836b0472281c266cdcb142108e6399842506d63a2c1b188130c3e0f841828e71092e3b84295896312ca22ac49e8de70c42133479c85ff01860cb411c879d0a9e191a295c425092e211c30f8ca70e7617bc39c8727015617d42668a0d084a10841d78ad708aa2b6c3e889e8847b01c4212809107c20c1439988470f26060424b823d12c622ac19480c31e72133431286211d563bac6f344cd95aa225c553423d884a125c0c08793108e10ac1f087f7060a329c39d87390e4e02ac2fa8d4f02aa229c45b83b7047a18a4755889b04de070c2d088d4892f2b4444b8aa2847b109421083af15a62c2c5528387139102ae48286251ba502460388667146a26c44fb809101560f843fb8305047a258c4ae88ab116e2ef45d483291bfe0ec41d988171802076c0638185056e1c5403d8839113e393a11ec3e10fee0c1465385f70bf225ec42b8851126208f43a089af114e22dc5de83b10766205c6008185056e2dba11ec7f7060a08dc4558e430652031c74242378fee22ec4b884cc812302ac5818a35136227dc1f087f7060a02444b1895d115622dc5de8ba9065237fc1d883b3102e30040ed80c3014a061415b871500f620e479c889f164209bc2e38e40812328d44d887f71ca23a6a038c3e10fee0c143ca8e53012220644b8896f12e622ac4928bdf117224f47718ca70e760ec41d987390e661c9c0aa8181107a215c428883300e221e444f88e90f2608dc2f8823d092a09bc70f80750ea60acc46b8135000e219c364869f1e7613842a944959156076c0e1832d0b06235a11ec07700f23ba409a42379ca61e4c0aa8181106624943fb8305092a2414364874b041608f2038c8ab060a0f8419480a51752076c0aa8ee311261fdc41e885710a221bc44f88e904de01d403880790ea60b641598e7f1d0a17c42e28a3d11ae197c76b87e10d761e7412280430aa502463ca82370fee25745de88150e9602447298494846f02441b1842b1ca60f843fb8305194e1cec39c87270f26211c0c082370bea13a442b88330ea2227c40a8ee1092a25c44b789251172082c13783b7047b04c42e288310cbe235a11bce5307c2060442387930e4e1ce439d8ca7012210ac216823d0bf2125c77a883d10ae21e444f87f70ea220544b9893d12de22e44b8892506c6394c1828ee1092a082c13783b7026a031c196823704721a7c295879c847b394c0c088470f260d8c3fb8305120a05740aa8ee1092a1d2c40a897112de22ac49288b9065a082c1db823d1d61125676b836b1c3908f611c81db047a0dac3ed87f7060a1d4440a896f12e622e449e83b70f3a09bc2a8889f11f616fa048c42b085a394c1f087f7060a1e4c42381810122258c4ae88ab116e234c5de8ba9065237fc40a8ca103b61d445b7889b04de0edc0a980a510a238d441a85f31bf23aa20c0ca19021b225c50840918fee0f843938739194e1cec72988470f2610ac18280911ba620f442988570ea221bc445889f102a25c44b78973112622ac45c8ba906523a7c0ed81810be220e4068856f09d6235c24a865f0a6e084c3cc879b021a0912423c98b112e264a3c9c9d7112e273a048c42b085a1fdc1828d4f02aa22b44538845116e2ef41db88150e961d443cb8793108e09bc44f889d012201ea423c1db037a08fa3cac3e10fee0c144fb89b1146a199c40c897112de2f7c45c8ca707c60ec41d9879501570d94055479582aa145c42b893110a622ac1f08305135e2ea4194874103b6029438688391c2e390c4824667884a02ae557889715b9017e04f805f0156199c3ca8847117a02ac3338a3913f6187c1f087f7060a2c8c58a862b0c5221c44ae88b7177a0ecc40b81291cc62f54582487196463c6c1b58a5d036228e44fd89b507c21fdc1828ca70e7617bc39c87270c922d042a788710bf220f4428887916de3cec798823d12e225bc45588b9065a39d41d948478f2a02ac3338a3913f626d41f087f7060a211c312862712d6258c4ae88ab116e2ef45d48dff07623cc440b81db1d5d25ae313862507c21fdc1828ca70e76170c2f985f50766214445f8b6f12ea3cc2423c0ab0cce28e44fd89b507c20c14591884712c62574455883706522c140618f38908f02ac3338a3913f626d43fb8ca71d361ce42fc8837114e211c3158b14908f0f843fb83051cee39fc7118f30906f0f843fb8305116e2ef41d98f311802061473d47958156199c423879512c622ac58a86210156199c1b58a5d0f2a257445b8965127a258c2128adf0362204c51c89fb136a)))) (q (q (ReplayFast.packedGroup 6 0x19745be43dd8d161492055c6d90fb9027e00a8017007900ee1d7809f0ffe0f7420b83e10842017405584150aa200ec558441581560ebc04f87ff07ba105c02e83e108422aa401dc41500761c1a20ac87101570ebc04f87ff07ba105c02e8421082a02ac558803b14b902ae20a83af013e1ffc1ee8417084202ac04c85b715421e6452640ab86da105402f83af013e1ffc1ee841707c210841828099108e02ac4b188ab12a20ca470380c31542168452648638362049a423c4171546293c3ccc3850362121c09382a3108d02ae1b683af0ffe105c0558bd312ae381c5508a4d0f320e140d88e2f024e0a94423c171083902ae65383e10a2e17bc1b683051dc62ea46ff83291a9e07640618e2f0b321f142bb868f0d761f744a68bbd0156219c0d8864b024e047c1c28d0a8f37189461443dd87ba1094210879b108e224c56f4847884a10842db8847159d1e6e1ee85bb0b722bca383ca5d14aa15461b688b08a571d9435840ab8fee28744ed8aed1ba602ac61443dd813e0f84212842d00be1e443fb85511e3628644eb8adf132622c456b8acf1c0e1b8c4a7894d17be22a445c8bbd194e2ea46ff8d4f10c613a438381d907ba339c2954551813e0f8421284210f3621c42a888831162224a438c05f013e1094215879110e20dac1f087f7060a22b44538bd3108a22dc4b48957194e145c45e89b514722bcc597804303ca1ca436d873f0486091c78588a11146226442881551e1e0eda45ec3e11162381c575487186d626bc59785b516191e6e02f809f084210543cd88471106224c703894f17be22a465385ef10e1224e5588e7914b9220e1b1836d090606c452e4871860a0f842108ba90652076406185990f8a1a3c43381b1090a1e94328486794ba16c45284847954239e45264837805600bc2cf479b9e462a8a383c5170fee215c0558931102a1c1c3a04415882a125e2de84968f332bcc57687958d9a1f723c9caf3092f16cc58a441595e60a3e2da8ae6813f017c04f828f1566109444b8ae0851f125c20a8425051e2012333cea1095e165220ac425092e10522e3c2a10d1d125e212830519aa220c22a8ad90fa237343f0836b01961bc456b8acf03ca12d423dc32b178a3a8220acc35092d01fe260807e881b189440a428f8c26185c519899d081e2b4204fc42500be1fdc182809f051e26dc51d8b4d15be201c1eb840f0c2e156c32386510c3e11ec0d887ad14ba1d145f38eec851f109421083af051e16ec2068a3f15662b8452f803b83620e1424382a3083a05c401d440d86da0f5c2dd88b1084a105402e8ad7134e295420685c70362186429bc55b0ca1105602e830506da0f5c2dd84250fee0ebc40286170c0605d42e38ad5082a158c14f82a51c5e2b6436687dd129e14dc47e8adb0ca638c4390871d0a8a127463845c7881e00a4015898d130216860d88385024d154656b8aa91cf2295229bc8a911fa0c9c32e81d90a5738bc56c45118b6e16b4573428f884a108440385bb051d125658d862116190b662b185ca813f109404f89b714762d345828be515bd0ace2ad86468387253c3ee409f884a027c5838a23133a31cc568409f884a108402f83af013e2ec45598ae10386297c0d88385090e0a8c20e861501c219443258f390242156407c863c813f1094210809f186a0a3e5598ae11cf2297a04fc5b5013d070e2de8af482c30bdc3d6409f986a2c5a02fc09f000e29e40b087f70386017c53d828f102e1d143a4874b14ee29d4338873314e61c743738ec8851f15fc4c18a0b07c20c144b8896f11562f7c45c8ca70e760ec41d985f10bee17e4399872704ce29c441e885714e63bec53b4239971a0ca202fc05f0387271c4c18a0b07c21fdc1828a6d012229ec0e1851112de3cc440b8c010e8a1d243a58a7714ea1f3c11c896312ba22ac45b83b10766061403d889f047a31545d4423d83720a3c13742398f9e19c44e38983141625ac3998a7114e615cc4dd41c39306282c1f087f7060a20644b8896f11562f7c45c8ca70e760ec41d981550e721ccc482883d10ae1714437888711ae070c0f48ba9065a043c51e4161884a2994534889702c106060dd81e882c3024453d40f39cfa29e2048ca6b0b6229ba038ca6d00bf16b45374007813e017c038809102c203cc1b2884703021ccc079836306ca0dac11c83e10fee0c143c9800712c6257445b8bbd07620ecc7988817180206143a48e6316de158c44d88d703861cec137400781e60d943c9836306d608e41f087f7060a329c39d896b0bee17e4393883d00b62144419887911d6379c31586290ac22dbc3a982d91e6225c44b78973124a235c45c893d07620ecc24a82b3026a001c43386c90f3a1a7c269855284731fdc2958239047a28645038ed71b7d14ae4bf8dcb131508e674587f70a2225bc40b8733047239c2288c3e10fee0c145ef88b9194e1cec4b583b30e7212460aa890484731d2c76b8dbf1c921f9a079c511047214ac1f087f7060a14dc24882390a56154445380f28aa3329c2fc87f70e7617dc42b889f07c21c9c2f88305116e2ef441b83b11e62000c13740f3847203cc65345378fee01dc03980790c4a39da11cc52b0a2208e2295c30511ba22a442388cb12bd144639987f7145608f46f58a2e847b1b243a589391e6d08e61f087f7060a08e411e849192c625744b488ab116e) (q (ReplayFast.packedGroup 6 0x3d262b48db71d093d1e09381250162040a35bc7bf0d6d3d163eb87ca9e87038c2cc4f418d061ee41954f3f897a1c6c2a484ac9e7b0dec19e4f3b87b62a72773c7d31dcd3c165b48f049e6f25d4424846292870d744a1835a9e5f006c0744f2b86220cec791c3ff0802019a790c31d063e251a78cc44905021dfc4178f178f7e1c72785cf0b0bca179c282814714263c3e14083cd05a21c72785cf0b05023c3c2f08505079e06745094f0f8e3617ac2a5814714253c2e1e985e10e413bee1578f2e978f1bbc5e34ef790061ce41f288329deb1f0c1e783d502ea0a7c0334ef38cde1a4a775c73315513a6e2bd8579128d38562b78e149d07201430c8e79880a201a6dac5cf0b92060c0aa8db49cef247445589670d0539b65568727155d38de220882a9427284c00a8013002e251a719c817180205fc1588b6e9beb016c49987409a2319fc4b34a338ae628cc63f4d07817635fa504ca09002a005c00989148e0f1f243e0835906ba066407e400d801a1c1a209c00d0825027e006809e93eb00344fa4799801a1e62639c00d1c6d30860068c2098d700346fa4085801a0212041c00d010500f6006803c93ab00344ea4087801a021a01fc00d007d01060068040939b00344e6461b801a186a30cc00d0c31316e0068d10881f00342074bf3801a31aa307c00d0c1d2e160068b8480cf003403349bf82ea05a41e849b78fea188440a49b38a3614224d3c1670295268614e8284931300344c4487182d61212296c52d10e1264633887d70d71263633887d30d7126263a2874b139a244a4c2c00d18e520763158429103926060d9864c83c719c43b286b283bb078c0ee8b788053077c183832a80230e0c1ab400f8dee1fa2006c98d0022003c0068029131239e41c0837f005b38cc4a04029805a00a44db89851d0626024c2c029136e2634008800f001a0d9c44b894880530044007800d06d20db44a48029130900b6008800f001a00b45f989911ced26662d58952932300b44c68011001e00341c68915013716bc4a9402d801a0044007894b1322251401689a7131a1ccc4d9809b03ca26144cc88c7128226562d88952918f1f4441bc6f70fc1026e006800f0022252c4c889451dd624d441b88c7137e268462d899507d6026c683894098b72634008800f001a225c4a085b518b62602683c00d0022003c4a588371dd624d44c88945118e26fc01689a70bde312c4b189510fba1b5c4cc49918c2620da463c5ef005a269c39989b3118e26445b6cb6d1751231e3b3898d020f1f5474d409b801a0044007894b106e17bc01689a7131a2684683855f0ae6231c310809b128a1ccc62589b312c622ac47a8dcb1cda0cbc48a81070b513bae41b802d134e0044007800d0e52184c4a24ee98ce21dec6264ee78eee20a2771c7fd0c423362770c19301f93b7e0c9814c9db718846504ecd8dda3062764c3e703ce0cba760c2db03c608fa758c62710313abe3148c289a4334841154ead8356121a690c2cf1a413aa63aa8ce29d3f12c432c86829d3b15643d34e9b888e20a2745c42916fd3a163fa862110313a0e6e5898c90cf1bbc4334e7f8cbe198441c4e7d8bca152c38d4e7b8efa18e4417417f82fa05fc40c4e718366193a016ce71136e00b4008800d001e26344cc8e79071a24542dc809a9cf339c44db8e77985e26324a1c2cd045500b6007800d002225144a18e71005a26da73ac7ed100539c6008800f001a2684737c5b1125d28ee0d58648805326842da802913010ab615c82ac837f06fc0db8326855b0ab42314943803e0044007800d0e4e1ccc51d89350cd6269a017c7ed128500b6017802d1a0939b6008800d001e335448989a109a624ba719ce331229398e2f887ef100537f61f38dfc85270f9c193829308c5396e14083d49ca722140f44e518a661a62727c8cb17be3212726c2d108b13926140844907a9390e2f7864a9c830fac2314e3b83c23a0a71cc18d020538d640c8c0110c938ce2da89529c471bdc1d14e1d8fca1f8437a83a29c2f1efc3f04e0584521ae23adc75b10b537fe052813280530e6c01448c18de61a521fac5730b3900ae1fa883d118100a6015802910c511b619f846d068137ee393801e9bf311cc3254df3873e2e926f3c7c1104d35ce31d85e49a4718dc4154ca591aa2532644c2c505f9320e3e1843718e318c44154c5b805600a42d04c55843610e41ab4a3b805e00b451d4c4d85021c72420c7f71081312e3f58c84986b18d45c84bf392822f9e2d6895297cb196432d8830979b0e843f24bc58e7e196432d8b78976b134c6614ba38e4a007a5c6c4db0d712df6399801e947f033425bc4b709662de251dc7330d26269a519c5430bd5289e3e187e49447038c19e49f989aa135c5b844138822104c03349f5900e2014347817518b527c62d98a6093d329842d98af693931f4455a49bb85aa35ca4cec7c3079e0f5414f841e93070f3c14f83d492f7062c324496b85ba1b7c3ce49678f720c9a0c8c1910365257e22383cc9273196c18388d6921f196c18388fc91f70e041ac48e98072214444148bd872230c2458c781105d224e33986751269220e299887183122dba433c21f07160982423c0c506120ca2064c3eb06ce22ac48e832f064e032406287b9060e1a0c39e873f09622de23ccc5990b3605d45f947079b522e8a20acb45167a) (ReplayFast.packedGroup 6 0x205c3a29072a0eb1f1438e4f8f8fea28944f1899f0e52200c588873f0e7a17d438e88330e8a1d9440b8815161e062431286bf1f1d3a3e7478b17100a201c202861a9d1f41ac74790738f8a1ca4838c71d16210eae19d83ab068141b63948b10a0d715dc2ba895305062c443948e83162d1b8e2ba87c10f8a41ac35d906d161e1b8c6eb506f8d7641b458787c50f821b8c35a857520dd1b8e8368b0f0aee15d44a9821914de1b8c5734dd78d62375c35a506f9bae1ac2836c6cb15cd41ae61887dca0d31f043e28781105e151c35c48b18f8218d44584c31954a0d8c2bb857512a61f243e08c3115160db41b48a6f15a6085c82bc43106b130c61b185770aea254c3e487c118620d741ac87070862038c569905706e629ba618c363038a085c618906794de0dcc5694f5985323d62832c14d00ce0654202906384ee0f32830c7690ed6004a82fd05f0cee19e4486505f8e361c8416587691d2d417682e8a730d9a2ca282ec6bf0db229d277acb310db229f202ec05d1de93cae02e8f2a9d070174741400d80ba0032209c05d0825027e02e809e93eb01744fa479980ba1e62610c05d184131ae02e8c6a802b017400a401380ba004a00bc05d002d186e02e861a8c3b017430e461980ba18624c2c05d1309103e02e840e8c1f01743074b9b80ba2e6a023c05d008d2e5e02e8b9680cf0174033505b80ba31cc0098017002a0104359505980ba182c3038066a0af1f242ba8577067e07b401e505581c605b40b78a230f921662829c36916cd41461828369194b32945b3504586fe038c822504f854a0812826c367108d3a5602e80171d29412e4148f3f06c141262d68b18a08f192c32785210ab93c8e02e8f22a08b0174511833f001a410e152817508354106435887e9d2f017400b8e969f8301743eb835d0d6a3f04358503f8e4e2cd281ec1691fbd356e0ce8d5aa0770174308861500cd40e630385eaa06f40dc5a887ef164d40de3f587f5164940d6390871b05960a12819c05d002a004c00b8902a05f1c6c817871ea0630174402880708221862817c67905920a125f9c05d17e535be3e78d6e801f0e74007502d803a140c143502b80ba13fc03386050276179a814c4db204f006c07e50258f0620ba7efc1931fbd408e0b581b2a0431b94358501f82820f4a80ec27b0e39406e2da8a8a9feb3fd454a50198eaa2a4a80bd00f152d40562d88a869feb3fd4547501387b6398a808c725151d403e54385b1151540360d8864ea0171c9c5495009913220ca6ffc5cd0b9206146ff500785d61eb2802c05d02c2186207ac0f50105400e2ae8646a00306ac3254fff8f520a6c17d4ffd8c861eb27fdc21b18ed3fe611386b09fef23f44b7881e9feb1ccc54c4ff3854a0f320c3c62b1032061c2d44ff198a23832640cbbd11a6206440a85c9057a14c46404fef8e522a4a7f6c51d0a153fae56e8fe98e662b5a4f6c9ed14c93f9e1b28a649fcb17b42f2816902953f8e5638fe18e662b027efc0b902953f7602e8013013d1af632a86990d861af453c4fdb84fa0f327ecc7f91faf39cc6614fd582e2107a7e9c38b1fa30f540e6822a9f9f0b2438e4fcd889a3f227e5c77d104d3f263bf88289f8f0b443c44fc580ba005400b801312893f0e38d89fc9f8306645cb4f3f859e31ce02e8c729d1f1ca43998b110ece2c4a6ddcdbb166100ee191803a800f08cc003405f9022017a3c3c6771d1d1ade02e816500cd1ace35b86b28f0b1e140468786807708cc01d40079022001a752c7f71d492fee3fb8bfa83bb00940ee49f9807227e202fc32300bd0f8e3f883e29bb71fcc6ed4e09806e3822747c4f51e7d38464d48e109c1b1fdc7474dfd86ca37f26d0c7f91c1936562a58d9499231b8c6d04bb58cba3242296c6c71769025e04b852c8f371fd43cd48838072220a6cdc6751b3533be33c8cee931b1ddc4c64c55870631524afc31712bd27263e689c89d1b0a447464dd58cda3752730c2c71cc126860e389a0912719c44494fbf8e4e2cda7dec733166d3eee02e80150026005c4894fb98e6629e27dbc73315b93ed602e80150026005c4a44dbb9b762d0a770c0b91dc13ece02e8013002e00544e64fb194f6087c59c4c1180ba3042639c01518e5202e1fe880a9f5f0dec21e835898b700640fa8c5a9f5b0c743e54fab864e0cbc18480d09f5303141954f7f9df63dfa7d3c04306e2091a7d2c95907993e8e3ea8317088e0d625d7c6f1175d3e860718395067d3e7e3e987ca9f3b0c5c61d4f9b839e08a27ccc6e71ab93e5e0e382009f2b085c1ac4f9388ca11ac15782e09f2310f463b4f8f90b63e363b08d3305723e027c5cdbf1812039a7c4c56111a93e1e6628816911322241094f85852a0a642354f838fa2309a7c0c6550d3523ee18788fa9eff1d4c3ce4f7d82b211927bdc5f50be621427bcc78d0e393dde00c814a9eeb0fbc7b9c5f910053dc6424846a9edf0e343f34db986b636e41ab4a17942e1722633c7d518cd3db622c81cd07a93dae2bc87ca9ed3032c1974f678706343a5c4c57b17113d960fa83409ec725c440a4f618fd620527afc0e906813d7628385e496cb1ba45b24f5b85ba11aa7acc29508c509461b0825106b5068e0d184649eaf05241e94f55929e253447b8bbd0b921c2440a4f53894213227a8c1490bd53d3e65b88169e9b16547a5c4a10989))) (q (ReplayFast.packedGroup 6 0x155c83787dc9d1f1ca45864557954a13bc569834d087215dc2ba89530876005421083630c362c4c2768b190ae62c2c3718abd0ffa1f242ab895d177a206430f85590c8e193c2c781b108de294419e836f2035155e55284ef15a60d3421c85770aea254c21d80150c362c4c5d88b170dc62af42ab8a8b06de329c52885ef1b4715646bc4557954a13bc569834d087215dc2ba8953087600541b1861b16262ec458b857316161b8c55e87fd0f9222fc3838a2307ae11bc00688030aae17bc32848bf954a0d8c2bb857512a61f240e28217067e29bc071837714a10d3655283630aee15d44a987c90f820d3230dc4ed16322ec458b86e3157a15cc5858a2513c6267c83584e90fba13bc30d8ad289d31ff44a7894d17be2ef479888bf09d21d4420644e9885a1cec3fe84e910b63bda45fc94d177a3cc44a78bdf0e761ff440c8c010c4e216c5b78f7b1ded186e3c884ed16322ec458b857316161b8c55e87fd0aee15d44a98a2513c6267c3e487c10f8a0d8c552861b06b2108421d8439002a149c6d18a8b07c20c1402f88bf0762099c74781d6917f1ff445c88bf12de25a479888190e76200c31385f30bea2dfa747c1ef1a45368e3e485770e0e2ec458b857512a6038c19f81f51a471ccc586461b954a0d8c2768b190dc62af42bb857512a61f240e2821714de017c1bb8da315150d361ac835b042e29bc1b6837715162944071834c89db13b42bb857512a6186c5898c318f823a3c3ba8773002a220e2208d228c3713b430d843d1549186e55284ed17622c5c2bb857512a61c9c58887c11d1e20ac7e6854b110513be2bb857512a60da41b98a8b14de07b430d44ed97622c5c56986e3157a0f6c2b98b0b0ffa15dc2ba8953036a28944f1899f0abe3b7c58890510bde200c4ae88d31862187c31a86370b96172400a812f026213b427782a916e130c62af86e3157a15cc58587fd17622c5c56985770aea254c76f8b1120a22a9430a86110f921f04415882705a2113c00a87730f0214fc5898b0f0c9e30c40d990451515414676f8b110f821c9c58990711056209c168877320a20052838c6350c6e00543ba8829089a2a92828c18f0c953b7e3e08edf0efe1df400a86371056113c5524edf8f8a379c38e86350c6e09fe13f80149d1f1f046f38829033a18d421f80148c371f2474744118822186a747c36306ea368e19f80e314a1186e30d8804994b19746524d3b8f0620a2618c65d20a12f3e11282170e01220e31b80148dc715cc5858a2513c6267c3e286e3129e25345ef8bbd1d1e2c345e78c3116321fd469d83d7110610841dd88171802206474187450c4e2c5c40185170bea1c7458887310eba2dfa441c6e3129e25345de8e8f161a2f3c6188b191a760f5c2b98b0b0fea25544938bdf0aee15d44a98a25133e1f243e28da3029e101c0b38b1707aa200c14181c70a2e2c443478e2f0e621aec3798b0f10a229bc3aa8c8f176a3aa440a820d1105368e371894f129a2ef47478b0d179e30c458c8d3b07ae15cc58587f517be15dc2ba89530f923b7c1ea8e83029a368c58b818b1c86200a76fc7c520e134ee58c85770aea254c2b987c90f821f1469d8edf079a41c60e3827718413b7e58587f50842205c3a2907107a606540a64d3b8ae62c2c58c87f50aee15d44a987c90f821f140308d3b0842205c40c87450c3e40ec83883d3032a058c76f801508862a92838c283039a2c4475490789a7715cc58587f50aee15d44a987c90f821f141e683cf1a7e09f414181690272058c58880151dbe152c69d4edf8ab2192269dc61f0a8e205435c8755161d30c65e78e8f161a15dc2ba89530ae61f243e08edf1a7630c40339071079a0f3c13e8139002a1dcc31a882ea0f340845874d3b9a7641c62238aa49a773a3c5868bcf1dbe1b8c4aa89270aee15d44a985730f921f043e28d3b02ea059c0b683d5038e1a3c414879f0ca134ee4a9806720f207cc14f8b110d1e38bc0eb83d50d762c3c1048da30cba34ec34d4edf8aee15d44a985730f921f043e2806300ca30840e281c7154a111c1b08edf07a930c60308277079a0f4c225814c979f1f043e485730aee15d44a98c310dc6253c5ef88a912aa21144ab88491d1e2c345898bcf17622c5c83887c50d26130483c907b8e4e2c4283cc2830e3a33bc3be8508a0e70fec1fc8066a0e32c2c512899f03b207140e381ef03ea29bc54586df20e22b4c21b83cd07aa0fec0a6819306c22a92838c7ef0e760b741f58c850e72091c231846b065e17d441e817d021222040d25065901a3376203840500cd2f3e5898e8f161a1b8c4a68bbd0aee15d44a98b1919ba2c443a48ce320ca071c13b8727179e2c5a835c6dd15cd2f3e81d8bcf0f8a3082832c4210ae615dc2ba89530f921f043e283cd07aa059c0a681930e4e2c5c83284c10d262a940e2836099bb2c642b98b0b0fea1b8c4a68bbd0aee15d44a987c90f8a0a0c835842119ba205a835c95305060f341ea90790e393a3e371894d177a15dc2ba89530ae62c2c3e4906b1d1e2c643fa9073162641c43928b1120ea1d1440b842107aa41e60b3814d011602240c9878d08a62a9283bc733162d41c6589857316162c643fa87c90f8a0f3421088170e8a1d2483850739d1e2c642b98b0b0fea41ac371894d177a2554493894f17be1f243e28e83162e3e3c1eb83cd0842) (q (ReplayFast.packedGroup 6 0x130a6f3c6390bd10d46046831d1bce447451985730792449c337868b0de61b941a8513d923a24943418b2aa2772acc8818d89227225c440c5139923a249489b8b2a992725c448e8925165644dc57a8b171686324c59d513799f644d2595cb2b161a2ca457584d3176944d634187291526079453b51278c5e449a899cdb10fb944c63f587f3168544be23887aca25b0e445115127a24e4472895cb41165e1ca45a64e919d222d02894cb2b0eaa2ca288ec62f003a130c28f86469b1336245a8510b8c72442a886c08d01160cec1a080e9117a0dfc22c4de7863a02346f3910d146615cc1e49125225219bc34586f5223a1f2a894c62f225113be1cb84eea2534434893c573003a179427b84c4a24b19d45cc49e993d22c62891cb4b166e155c59f512195ea2c5c2d98a5ea23f2cdc2698af0a23b1f4488dc22f03ad446600e8048a22b1fcc2ab4cfb99f62cac32e8b2886a3075c11783510f95440e3f587ed1689379e6f3831d0116440c337868b221a28cc2b984c107920ef40a087cb03ae019c3548bcf21ea0a9c1798700a21b18bc8865111962e2c1c2d78a5e91cb23945a3510da2061a2c3378de7063a007426191110a3633bc2f4878507921a9c0eb5103a20628cc1de910d0a0a4452886d10314660ef4406910ca20718bc8815117842e075a88ac80d1b75443e3ec87caa20f0cec1a0839501d1419657e8b010e4a2c0a792cb0d1e4a2c4a6f3c31d011a0074223863920ca379c3e691070cde1a2c37386f50f9608bc2b981d709860f2428d85e8a20f18e48328de70f9a0c7488385730bca1f2c27b8f4aa20f18e4881d10f20cb440c27b9064a20717a41de880c9bcf0c74883866f0d16379c519857309820f241de81411f3e1c040eb8067049e0a9a6f3c639003a130c28d851f0bca440c6f35113a0162a52888c68b0cde0c7400e84c30a36147c2f4854d0792137435581d6a21f1064886ccef1b75304e3e98c12a20f18e400e910722171794884c5730091441e2828dbb93fa36ea808ca9520222a4a882cb2f168e1ccc5a65103a14e191a880c51f098526264c4874b0e92224c48950ff86c60d745094995810e265474a50fd810e02141438935053e20343938fc4a1f705040b883d296fb2df448850f980ce13fc38d501f9e46407a87bc19903260f5287ac2cd08b143ce0c980b9020543c659d85f1163943be03180650839090e0f2836504853d762bc8f5ca1db0c4c18e8a9b07c22b32875c20d0eb31d6434d50a9802a42a27ebc65d1fad43a617690e78872121a872c2f90dda098a871c573146633e42f550e18f7e3c1438d50df8eee20ba86ec7c7067d436e33486af0d721ba411450d983f61ba4347434383ee0d0a86bc725155d435655787331565434e3938ab2a1a319a437486b09b9304ac6e44e0186e63802867cda515653a3e7478b10a19b03dc1d650cb807e0d82864c3190105431e1c28356a18b1dd441450c3897e19b434650c1808e097285fc44d089e005a85ec59b13ca039a85cc389217142ee31a88269a7334e457e50b9889e42de07c8356a0ef2c4c83b8b0ca16b24445d18934a1670e2404c811ea157429c85550b19e7e1ad25b2c66916c942be21883cea15b157432850ab833a152c16890a98026005c49f50a78a9606741688014a14b10ec608830f06f610e47ee835ca1471dec3bc8fdca1431dbc3b88fdca13f2214429509d8e4e29da84dc76d105942662839034a12f0c3c1be8d0ea12b37ec49a509382da06ca848c017002600544a9508f861e0df47c74d57844e31cc3c08d569caf22541d985ef1cad423603384c10b29422e2ae8648a11319d4339803ca10f2bac842caf521071ca4577508195de1c9c578507f85420bf230dc61b162d14ee29d84daa0fb0bec68a5079a0761662838c1f5067d2f865f088948c37186c588506f844e11341ac506b81320492828c1fd0d254116223882ea05718cc815501b873606c4090475d85820bf23adc75d0eb53e3e10f87d706b93dee205840900cd3ace75985e69dbf15cc63f8eb38bca050427f80669c870fac3f588cd12c625c47208465190a0a5471981591d65334e1f588cd12c6119464281a11c852afe2bc857b122522fe5238375153d1c1e52c837515b5064632881910c8d1b8e3fd87f9157d104620888068c371c9c589458f8352113c07c819e8aaf1d546698c8e89df07b419d44ed92da19545f7434d83ea1a4a006c57316161b8c55e8bb1162e13b458c8557001a13bc1a68ad3154a10843838f7b117e2a2a006c55712ae21244a68bbd12aa249c4a78bdf0c362c4c2768b1917622c5c3718abd0fb615dc2ba89530ae62c2c51289e3133e1f243e2901b15a63b7c0e681c5001a2a9410b8a6f00762a2c1bd833b1b520f5c2048f8f18422c32006c5770aea254c4cf89e3144a15cc58586e3157a2ec458b84ed1632155c4a78bdf129a2ef44ab884920362b4c76f81c50c362c4c3fe87c910323dec30f8a8b154a0dec19d833f001a163c159501b8ffa0f6c212889508ca118c2f985f51eb221447194edf954a1c1e2ab894d177a186c58984ed16322ec458b857316161b8c55e87fd0fb615dc2ba89530f921f0476f8421087210ec40c80150c3e15647bd8a8b06f640343834f7b929e2f7c1f083051d4a329a76fc94f17be2c641ac8c7706f629bc54583e1060a329c01d8ea48aaf) (ReplayFast.packedGroup 6 0xd4421e86851d36344c41191c78bca33e429c86469b573dec1a04d138c6236622c0ca1510961a2c34283511b560d7c22b808d230233e42c0880d0bd6059c89f814b00360c6c3e5834b23663bf468984c2a31b36cc3ee511f95922a5c18283b28b0328546d5845706a2460416182c910961a2c2c084bf098202142cc80dd01b6105c4e9c2a700cd160650a8dab08ae023467c835123020d7c8c3884b0d16108435d85810fa21f5c1a585eb025244fc8d9918d13a647346db45a58a222b422c0d1c70c3e28546d58457059a0d7c425868b08421aec8e486f10dce1bd42c085a51adb2b2c5a8805f153116968c38d6d223e473c40c91d912e216ac2d2892515da2ed4577511fa30e473c40c897112ea23d442491d90ac216ac88f8acf15722a1c6f28a6aa3b32af402f8a8a8b032eac1c0830f01de0cec1eb858123af2c1c8eacb1723a716ac57a4581a30e35b48e7881912e225bc47a8bdf1006160488f872723a32bbc2d58b10a23f2c4c88f85a8a39f2bdc2d58b18a393471c30f8a151b56115c16682d1011a461c425868508421aec8e491a70d7246346db881912e225443ee91cda02e472e288836915a147266d583512392212a66cc61f22be144455d8ad119b229b28e4c685142a115c8c08cdf06bd471e50a8dab08ae023467c83512302179287acb4f16822bcc58a8b391d52134c65b8bb49b57212c34283511b5615cc31890f50faa36626d5c6311b5547168a18ab8a3872be48e0cae5237f16cc52751bd95b646ee3938adca37342544a251b7957a46762da8a48a24f2b4c5678ad90a5a2b7250ac08b19f245724e9cd93231a36dc3ee894f129a254445c8bbd102e449c80c9195131e274c50a8e431595465618283d9076536de5828ac916822c5459c8a97060a158432e8db71d5146365848b190b5a2d3a8c1cb45227b1c9c5a5512795b63aa456c4dab86a236ac87a85790af646040418450a1eb179c2f2819519f2404604684509b57212c3428351089e1f546cc85790af646d48934d998f96179c2f280bd2369212e1a88dab0ae645dc8ce90e302920ef440691b50bca212c21991b6909736ac2b9919d06a2438c0a491b50bca187c1de880d02820f248bb8421095e46e48c684591c9a43d41618085093612ec2508067054e366473581d922061aec6c48cfb1032212c5544d9983b2187c35d913d1b321c0c0fb901116b6460a6ccc61f0d761bb46cc513da20644f26cccd99040546362249195231946e622191b78c5e463600b918ca36b33e424e8086a3670c3c19f5019a0322a428d6c573235946c61bd897ca35f0e2c3f251ad8b3244fc87151aba27e3ce28d4c6b9234f126c26d51a5817203f28d1d13f0b3146865a187551675467e5758b0d0b6629528cecdab21c60654743d13f1d0d36ae4028daa9c0b1bbc3e78e04a33715ec8bf51978fa20c5c3e5517f96fa25126d5c35122fe465c20c915d1b552e8e5d189109b5736ac3179199802e01226d5c419171217942bc8dab1289465e8bf841906a20b4416191810bd60ef4406919696b72d6c5585197a2ae1eb46dd51918a222a8a8c1d1031b1220644b889510fba44aa8bfc3512306201420c915d2322116c22b915b22ae10642f587c10f9215e42bd803d007e45fc1ae5191883246544e89190a32b18e42f291938af215ec04351919bce463e00b8013231b36ac7e2518b8e5224424e8c01700262744264512f9fba1e3c897835ca313269c4065187a30e1fdc3f98ac4a30f2b343fd8b44a30710641a89181230617aa89fc0b3227d364e6c98acb0ff62d0a8c2c8e51699460e044915aa30315e42bd8084a2ff11cc328516f960e16b458b515b8092132c00d89d0a2af147c265513b8a3e1eb288cc5ad160113be031806508350d461a8911922ee00548ab913b22b613ba89dc66f0d1645ba277d15706a244648bb80150892438c1de880d0ae633e42f2861f063a110c16182d1084212bc8bf912509de1aec89d86f71b7513be892801d230213bc37e41f183e20a9a8c0c7ad0a3e13128bfd1572232438c1de880d06a245dc00a844316aa44aa8bec97112a244ca6ccc59901c63c748818d991b122ffc898515786a244648bb9157002945ee57a91798b622c5a8bbc19d032a31fa8bac2dd15ad44f68958cfb22e6206489e8970a2e72bdc2d88b18a2e3136c6cd5157a2ae456e33c8fcea2af022488c85730032455c871511986a200748ad91190cde1a2c8b78015028e06742f48cf909fe130a8b7c31d059a45b613e81d6a2d711242258014a2d32c542d78a5ca26322fc3ee4f258b5a3c9275fd0651e4a16b45a38ebf165d440e8819130a2b70d448ad51679b061fdc56551658b7629227e7c2d11f9d458e8b08b32a26344c45a851618e662d2a8afd0491611456e00e8049098619bc34580630a36456c8aec19d032a17a28adc019002a30440a582c90bd61f240eb5159889e113400a51578b3244fe0b2814a8227044c2cc4351a27e0d4404580191466052c0b28e86985b0c14616515595222a2c549852d150d454e3e986b9039e1f2a8a8c7cb03ae1f54117513f803a44fc27b84c2a29f1c9c56d4d439a862c0a8a6c123024a05ac075514b8cba1a6a8a4cb030ac22c4a8a3cb010cba2bfa8a2cab9157a450e2d98a48a27f0d44317913ea2833dec1bd833aa27f022c00e8019224f17a488ec14b00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e32307ce790c1d0f161e283b9054d05ce1a8884b0d0a05cc7e791fd06be36540ce8016a3b3476458c52218ba61c6c2a5878ca43f17fc636521b9592329c54b5215802628242d7894aa4071a143e98d710dd22e1c3bb91a71f361ae21afc57906bd32e63e58d87062a020a203c7d519bd0d7e00d8507080d05ce425868b06a2148c65c819d23fa12fc90d81730de21bd43178605002e019c16482c3054e48546058f7b06bd116e53f8a9b1dda29820b9d21b109647f425f8cb906a21a2c291921f0c06461c00d819d0bde108435d92210e02480c0b9835f08b60e3c7bd82c30c821222910c19d236718bc31f8d01002d05ce2f7830f02e646ca90fd21b109647f425f835119721a2c29186e50dd2487c3019212a43f06742e88c7906be116c7bd82c905860a9c90ec60500cd486e3188cb8a43322545695217a3f247242d691d922bd3c160428f0499730d448fe801b0af232e290ad1f9239e47642d58ab900be2a1a901d0f5240648148eb8ca72225484e8e3920523b2017c908ca89241f16ac543520d8e922c0a905c34106760dfc0745209960a2c54903c5ab15e5481655d8ab90b562af28d9d0f5236603a41bf833b240632b48eb520392ba2ef48e78f330a223aa457f51b3a3660d041b187dd129e25345ef8bbd195a2d0c59d8ea916a105ce0b98175068147f61a885ff23f9381e1be91b2977f2efc70352018e4e2b128aad155152947fe5a18af5162e2cec2968b48a3fb31b41a85141861e45028fdc1d7010947e655d8b0900be2a228fbc5bb0b5a29428b4d169160947d61bf91b2a3e7152c00b51b1861e46c28f4c015215546661f083db150945de0608082a1573f140098b7ca05f2b0444a8ad69a030b44680484b86a217fc4254cb9893a101a5f3c523098928b6045819519f217b2425c3511047148c265446d960e2c5c2d68b4c880f17b40b4819502950d461a8846d1096101c342868b1f9e2f9c25f857322ee13044118cb91cde021c49791a30de21b9c2ae878d0e3a09ec0338a2d0b3132e641185731f9e2e2476f8c7f010e09ec1de83c70e3a0a9c61d87a10d461e32411c57319722094411871d078a1f2a65cc5731dbe31fc13d83c70e3a208461d4be797ce0674425846d080e1a147e78e6f205e0d448ed91e90a96005c4978cb9234540be2038685109611b45f38825104647a438e85dd078a30ea5f3c84b08da101c342868b1eba2f9c27f8eee9de33c8c1a04407909640bc2b990ab101a101420383bd1de2019a855d1f3205e212c8cc91f508da0d4435d91771cde187c2b984211e0e47a42f587450a9642ac1e480171f8a1fac390892f0ca619c47dd881f12e2249461f9090a3e7212c8cc846d104a47ca8fac84b08da0b448f9cf0723d147c658c91ed8b6a29828ccd02f0ae63c1c2f2502f909611b41a8841922ba344c5f3902f23d2152c8cc51e98e361c7c3e283c90bd540be1688b6901092f9e2f285e90f8a0f24390484b90962f9c25f835122ee11b43428fcf142a3654009892f205e115c22d88972347004c4ca502f97ce45dc7a9c631142932e63788cb897cf11b442586851f9e0d445f3819d1b2a005c4e84f05802647a474a4be788da212c34283511eba27424e9c195010615ec2f349d1a3b6274c261484b90960d4423689d122ee15cc5f38013234628ca5f3c35108da27448bb85731e0e17ac0a5806300c23d2c81a4a158ae6468c2f3484b88da0b44782884a93a310648ae884b13a2464c2f28d950a963d4c032902e93a310644e880170bd613243e289d380ca40d2425c2d11b5a40ba236c80506a2212c345846d13a628543428be7097e15cc8718149078e24bc3e589950fa2251a5f3c35110961a2c23689d3142a1a145f386f123b6344c8f689470af2005c3178f50a3df32dc75451ed862e1f443e58579237144be84a8fc497cf0d44425868b08da274c50a912f1cde477c5f3512f97123d442bc8be69ea32e248da85e493a7023416482c3230233e468985eb010a0ef40a084bd13a539be00985431a25366618b8579097a1f2c1a58f2a9a2715ec7a84cbd9cde254a5f3c94117ce252a236c805142a46b423645819ef60c5465e446d9a26160450a884b0d160d446cc845b011a460467c912f0de21bd48f687c308da17aa8f6cc0923c911b689f846d23cb471c8beca8100be2a72897cd13142a366422d808d19f20d448c0858110961a2c21086bb225e1f0c2f285eb0c3e44fc236917d23ca47ac37487d8a3d744cc8e451e59b2625345de8819238d44be6898d99142a116c16682d1011a212c21086bb225e2d5487a51c7a3062d428bec61f1b261aec37986e5156a36dc8be8818a3532bcc58a85b314b944be34291a89b33344c2c08a1506a2108435d84391b321f043e887d723d6471a6ccc581112e160421c8d13142a212c342835108421aec6cc912f23ca47ae87a91e98c5e005c00991e7a12216b44a551e58c5e478e3c58fb2a25f212c2c08d131b320d4421c86f30dca08ac89785790af647864a98e6f128144be8ed8439142a44bc18d85eb0296018c26191df8c5e005a897c4390c5e005c880912e9b3316041a88d990f9215e42bd8941129600fc01e835d0b760e1448a4d9990961a141a88d98a3bb14446a651cfa39e2c22733ce671535476e28d849d09854736561874b158d47265648b4f00be2a5a689c5811096) (q (ReplayFast.packedGroup 6 0x49e66c18d8f156939763e18313062a32e472e4efd80ce039483c4e5d810a284a4eacd7307921a140b9927913aa1ba43eb8e5d1ef60c3c1bd851b06b21a9c38d4e5da1de130c2b98c779cba1f2a4ead2791ae60f24345868502e61c0463b90ef098615cc93d924d24fe3bf43e1831913a949fe1c180130436315417680f72181493693d8633249a179a63bcf7b08120c3c703851b245a1c8481a87c1039a31da72ece5d06320c6c93ec90300be245a93dc5050c5e179277ed1fb04fe0a7c77e51fb8e3a3cfc8fd878c947718cc51d5279879213bc20b927918f215cc2615279882e0c3c2778d7307921a2c34284c30e0215cc703922d02e20374282841b053e493c7bc52778bce17ac31c8cf8a4e70ec40c18134a4af011c1d3825ca2d31f243e0836118e6495c01f4f53905e49042f44d019a022bc214ac2950f3935ce7a98d730ae615ec9394f7185ba3dc44ab4d4d9a9a45a293acad91eb629d2137c3b707660ad413752738986476c031851f24c9499e3d98c3ea4771fc491d508b89a61a7a6b9cf530c76179c6b9851b24ce062c045908aa4cf18ec045817310561f046b985e70a3633e43b38e3e9ea73d4c9335271802604fc9258066a4df0fac55b526d8ece20b2935d2330b3149a646e898693ab337c18d838313a935960b38d64a4cf18c4933857b223a476c2f452678c62476c2f252578f921f041108360a2eb1f246ce918090e305c44384f0580c204fc77ec08505093afe8ed89d124be005226fc6391e09132667c92410c7220b21e4c4df07923bf42bd857322ae1064264806324ca3afa884d17514e53afe77e85730992019403184190af61f1426f83c91d7e1c6c390926320693afe77e857322123afa923cfb31b36273211cc2390fb94916783922c9dfb442477e86f8a21b02c401e4efda48e137c1e4910d1dfa012286bd0d71559137e92292570f8a15cc2bd84df0992455c20c806300ca1c6c390903524c6499631991a4a4c7052c13f854b0bd1498654585b51489435686a8aa8a467497c27f92350e3a09d4919525f8e360b2c390525d8ce21dec91a871d04ea496e9198598a4b30dbc5235257a48a442492386f8a4ab2aac929c74b155d49468b38cdaa49f09d4042821503ad07ae0f581d6a49b02243c68e3ea4971dfc13a871ca493051404150c9863643225bec01516f9491e6b88671248e3c1c2628a2d0e3640e4031877b032e0d4286fc7d321bd491e3388d7109be132420c80650e423ae413f9034a48b44246dd51a58bd219240c5814a813f027c10d835906c20e248d2524383ee0cea8a6c5b115ed0b568a682d4a483151467c51f3853e0d0223cc33f068213bc23c8650a21344248f9523f9e0e3ae291ecacd16a22a6c6c1923b87c20eda91ac67904fe1c728f9cbe723e648a428d8049244f48b42cc4e3f8276051471f8066a19b0d841ac90cd007947ce91391f2971f2e3c750523380ce0a1406d8084a45b17948fb85eaa44f3c1c37f8765196538fe71f8082a41b44fc1a04cff99fe2a028f9d10923e547f61ad8359007a08847ee4efda1c63bf48fbc197227d47ce516834b229a01228efca510b6229328d9c771078945363178cf90c6646ac2f55131844e0d8204fc013013e31cc1b0506d961a41b458b4e3996b62a024d1c127134638e4091510d8bca0b5420c4cb79582109456b4a2d9e0e131429185e490972b2c2128ae08a9f2b142128ada88e3079454c43c98c12137a1e2c2f10f590d46009814a869717fc26f42d58bca28540458cf882e71aec21083510a4605cc1a591fd003615e424e849b094247cc516884b0d161bc437386f5232e11c43c2921d078a005c22c8bed07f2440c31785ed0a9a0f242a782a705aa32dc55a4d9995e22c4c680c5b314b532de6698817196e3402669ccd30e961d2459a4d01902e25cc49e879d166e2bc45898cc1167d334e59b8755167d0f1604c91970bde10841618d99078a0f5c1de84050f9617b488187df0c3e190408181252242200c4ae8bbd10322ad25ffc62f0a9911c62bc92350f9a48ca1dcc311244d0d4e37884c486970d4430191fd109612fc34581730af247cc51684a1093612741a885230d763404302806719a6440c1a5918506a61f643e583c7077217b46cc91de86a7006c081860500ce15e421086bb0dd202645ff8d99002e116431785ed07920f1c153910d08e245341a94d9985920b0c1534bff8c0a10841de8f230bda03ac899861f0c82047c5ff922c86a744cc916894d177a205c79991f724190d2e24e849b094215e451684bf0c0a006c2108443062e48c46cc80170f961e1487a80eb0c5e0d2c1a9854d0c8a04846a6d1f71a99334e30285790036108435d8449088e10dc91a80170bda0f241de83c7054e1f2c7cf830104b62084883854d0206405c0758645023e2d6c8c2913112aa254449391ff19a61fb458085bb14b1334e66991bc9a03212c345817323fa15e48f98a2d093612741a885230c0a019c8d985790bda0f241de82a70f4a340291cc6091b7547ce250849d0af21c847e78b69079217b40ce91f2a46f1a8c3e55235889218e400b52338bda0f1c3e55231862e3d12917c27b0e4148b68fb8b089a030a9c68087a12457153400b52298de61312516c19d1459489e18e8202a44b1c8438e85050e8a34cc8544ef186223bc2911cfcf04f6365638e87210a0a) (ReplayFast.packedGroup 6 0x49363188646a47b1d9c87c51e599de021c8d6c71b24be1e328d2cf3316811066188851b08323c8c34583cd19923bc40a486b704f609dc8da4c7798ee044493543218f861f7c19082a5067945f61138358a21b44344a14ce1810a47a263bc04902230444645811118da2012088cce10bfe0442190c7c30fbe0cfa088cce10982044437a86f10d0a48f48be832118ee15cc16a4c778ae631dc2b98e7d0aba19440d891ac864345f467084c102221bd437386f10d161a1491e8321234a47928e2c573245a438c67c808b227d4696088923d0d0a1bc437a8ce10ae645f463b43218ae631dc73e84170b32469405a832103a61c743c682c5054e019c07091ada3b22ad487691c4a34b15cc73e85990aba15cc73e924d0ca205ac0d980d7204649f449f4c778fa231da8becce109820444345917d07263dec19d87c3181145f6670857302221b9c3788685247a45f466585731d7246b2665d25f1cfa332a8bec1110de23384260917d19f2022c8d6517d8ae614142ae85991e8603940c843ab875603f2670c1110dce1bc43458685247a05cc7778c6d24c6147c03191db18da1bd4378868b0d0a33848d2917d23b633843458393067e48b43e08c08a34b018c67086f50de213bc93c917da34a1f2c3e8917ca34b338437886e70f0a1bd42bd84dd17fe45f48d29265250945f68be8ab4a50b1f048fe9169071a341a93ccce124660d042bd922ca44f15cc913526f8e261f2a935c5731e0e13142919226a4d32ca453a8ad912da2a4292eca871516496e2d98a44a4af2b3c56992558b66292a91ec17318e20442919c34106760e640744ce18f9217ac75c8ce098e31f346384e5d9cba457a8f5cc8f16813fc67f88894a23b360c4014c51912a31444205061872235325f0cbe120c10f261e48abaa0c31f741b980709e0b46649378a829a1b364c68691fe8223487c0884ebf81f23f72686c8031a1a1c9c563889515b937be6f78840822320140884e4b957216c455e4bbf8fee38347258814879316b455e4111a5062efc08891ad079128ee51d8b4e9cbf1e942434d7386b204541b0428fa3be125c147447982b211aa1e4c3c91cbe130c28f91db1ae61b943798bbf02221a2c34281730d7611e48778ebf0c8e187c31791cf1e0a2b2453d90f5206700ec54b4f059e0a0bc43d684810e8a0d8c9284f05802a32f60098cbc9d7f473c8ed8d930d7628ec6d987dd129a2ef475f861f19b63a1e40c8e870a9d3afe2f4911d0af6179223cc479227e17a431791cf1d7e0c3c1bd8f0505e21eb479f8d9d221a0d5a782cc731fba0d5a75fcd9319b3336451d4e878eaa275223cc30f08f1397e5df8111235a350e8c285111a863cca72eccd319b538b62bd91689adb2b1c02f8a94817302e401e4bbf8222022c67c8bbf0ae63ae251dcac9147643d25dfc08b19f23a1c2614a3b884a2b7a4eacac3084a2b621d5c19b075516068b98b4e8757064c2f442759cbe2c2208dd255102904461e4868b0d0a05cc088811b0ae6130473e89d50756160413a876b142516061d583c90d0a046c6b981110de616024eac3c90d0a046c2608d7302221bcc3458173075615cc73e85812282275413ac71d246a09d463f925b02c20a7c17b8643090927563a2876b20c2005481990a91f8a3a5c50789410fe20c141b683e1007638b44b888168b0315cc73e8581246a1664919801313a3468c49742759e0a308413a83508b031d143b590611f6a005481990a91d2e3a54497884106e62efa1d5c3c902361304088863318fe38fc0c5879f0c99046e1e481110d0a476c26189d10e361c8428f8769039e09fa088cd7307921a2c34289d50222046c3748d711d7e130451d83ab1ae215cc3e1858124d63eca2c0c77b14250eae35d8d710aba0eac2b9857f0b821f2c351871d246a099c2c08cff23d635b48e4894f1b622f7c45488b924d23974876925d206543b602f8a809cbb33fc5208acd153648f41f08ca702aa4a122c0c58124ad26564ca892e94771aec1e486850d1635cc4ea811102361ba46b88ebf098215741d58d710aba28ea1d5c573075647ac6b6894d177a191c30f9278875739741d54ebfa3b6130c75f8e878a3e073e319897b0bd1046e6b9811113aa0f24345868502e61aec3809263098215cc0e792931d0e31fc3ec87cb250e15cc3ec87cb0c3e39f494a8321246a00543a282c52522019c0d7811b08fe030c070836323520c0c928928921da2d4294acd8724af24bc0428994839f4a4c2b9927b0fb21f2c72e92870ae60c8450981d3039e48d416282a724ae019c0709078a52715cc9264e7d8a0a39f2948c27524ff0ba4153502384fe47ea088cd7307921a2c34281732046498c088857309821c0493d924d24fe4a4418c8bcf04fe075a948c03d007e0042811cd7307921a140b986e90fae4a442b98c7918ed392e7258adc82230f243428173204635c43eb92910ae613043e5855d21920442948cd710986274475f851f08a618cc947c18d0c99408e6b983c90d0a05cc9318573098249ec926855d0221046e92f85e102ee019c13a82e7054d04462cc86512046046c06b811106ae2f3c01f528d861e0df419d528b854610724eac9d525054a26928823915354a1e05a8598a50b360c4018517120a1cec557528396aa2ac2940cd4f1209498e8ed84c313a21c6c390925f00c60064931808b0f19))) (q (ReplayFast.packedGroup 6 0x19742148427191e1d5403d8923113e24ac13687109f6b36cc3ee895512a2249c8b98fb5152628c44f98b35135a2c445a18aef15b6134c72188130d3d3ed66d987dd12aa249c6479264979f31dc0e78631063a17943558cf904ee02348a8441598ee073c3428ee7063a1f2c3458257005a05cc7da8415101a1014355862f0c6644bc3ec44158d0a0c743e5868b082a1aac7138eb9179e18bc8b64bcf979e1f62355c5e50bce146c0a08066882b440c18e86bb04ee3d6c1e68209179e0fe48c28e390d561f748918955129a249c5de885d08291aae71c87dd12aa254449386ab19a62aac8a58aac8d5729044de8a03167a2a6c5a28b510d56452a81ccdb319b53ed663b81cf1dce1a1418e87cb0faa4a0a773c257039e31dc0b986bb1ea2187c7138d131282244c49a84df0c6224fc3aa86a38fe6336a26fc03d007e0d8c1ab894684af31dc0b982571ae23ba426f831d050600540a383d489bf137c3518bb10091247e0e78c7716ee3aca351c257123e137c63b8ee90ce235c40e786bb00923c1c2628a2d2072344c75c871b0e42187c4a0803f007a24fc4a287450d460f2c87f910e9d370c7c3e54c338fd60db466d491f82e63b9a26fc2570ce2073c63b84df063a365c3518c3a89bf20140e7825718ee3ba4338923124061ba43728d71005a05cc35d84df0c3e247c28d85e118661f0c1e783d5053e019c0b88a13033645da619cc3b063e250400f893f128a36c44ccc989221d247e689871b128224fc4a287451b62443a26fcc771712478212bc1cf09be31dc12b8a2d1e0e3ae435d802d0dda344c48f84c500ca081c18e862f0445247e2578941122e244449a890d0cae07941b68683123e30ca12bc4df039e31dc0b9899921c6051c0a490b50e06095c5164d3d8a8e152c35c4257843219d418e862f002a088c13e8257246e0b4a4ccc4df0091088e33a916d0446005226fc1cf18ee00b4342868b0dca1ba426f90e30982051c0a4814100ce3a6c69e87cb0d523d6c5bb89989eb709dc0eb49999a7a021c7a8861f13313a6e0a48f9f07820c7440691b889bf1ba463b81cf0d0a1b94345802d23b6344c75c85e509be201474d409b922a026c4a54e9b9a7a187c31789989a7b1f0c18e8d3c9333440c91886bb0f961aa48b691751282007c49a8db10e92336a26fcf9f063a137a0e7c573009215cc2bd8c7723b6073c6778998839f1f140e785730d163bbc28f8fb509ba476c3788c7702e63a6c63887850f9240945ff801504fa3d6c1ea506987d646ea74dc57b0f921f0401f803d06c23a6a7dac6e70091379e12682d288e311c453e41cf8ae6073c0244d3d810a021c04191e28d5744f43a488131c862b720e7c57b0ae6266469e86ab0ae6130c28f91db0dca1a2c2bd87c918ee05cc6778de7204a073c7da862f0c923d4e0d88d4c9bcf1f243e087c51ea6379c69f906922d91aae2b9857b133231dc40685730986147c8ed86e50d1615ec3e487c502e633bc6f390251f6a18bc2f483c303ae1aac3538bfe9bcf1f243e087c51bce0f540eb85df0d4e20ba69ec68b0af615cc69e8999929626644974d3d98ee15cc8ed90250986147c3e487c51a7a191c31792629eb7177c3234d3d8ae6476c63b90250986147c3808d3d0c5e191a69ec7c90f8a49e25d1cb3f15b63d6c53b441985060f52016cc7702e60c4420c802d0a46164c82c8f231a7a3bc2201cba3112500b620c802d1e72037407281730ae63d0c63b912d08063c1c2628a2d1d72019428f862f24d645fc37b820105fe0642935c311002a09f41e683f7032144b618886850d1613043e587df1e5543f618883f722591fb656b872915b50cde3a28cda805b10642b9859901ba03947a18c77080605cc3f6833721fa3c1c2628a2d1d72147c016862f24d600541788190a1fb05cc63b841908060cdc2b985990fda03747838703145a3ae431791e1062219d40f6821922d90cde2b985990fda03747a190fd1e0e1bfc0238a2d1d7218bc8f0831103da005413e821505de0f3419b825ca1fb1be43f6c0dd01ca15cc18886bb0d1613047958f2300ce0d8c1e68cc904f609dc0a38941128a24d47a887ed0c3e18c449f90fd19b6007c3aa86e5122510666368418a4f3005410a916c883310640244f53828e18ec7a9526b862219d400a822304fa0b4c1ea86a30bbe1f2a931c01522da36748d1c2c10f5944be00a822122d940960a386330bd122c657f85ad161d106663b817308321a1434588b10de21b9c777851f225d379e1e1827d1ea6379c812512f9a26100c63891e5225e465c45e512f89ba31c43c28bff1a260c443238633250a22f27dfd181050d22f645e8aac9ebf25c449291ff191e3efa45ed0d3155d22c6345868518ee05cc20c8d1308060c447af8e2f0986018c28f88bd1162073a7dac68b0d0a469c89741cf8d1638bc374868518ee344c35d8647039e187c31791a71f6a44bc3e586a922da24bc04291a2a2db45b400a5175927e45b4854512f8f82491c8ba91e29f6b1c6c92f87451d2e3f147da8e9524c642a2887c7eb19b522c64588f9ea04b18ec00a48b18fa6344c31888b10bd2437c8128147002a44ba7afcc77062205cc20c8d130d16130c7af851f0d0a191c317863323c2005413e83d503ae177c110910ea4cb2bb42d88b0ea4c71fac1b98cda9ebf130c28f924c917b0c441fb88bd1ebd) (q (ReplayFast.packedGroup 6 0x187c11187450f5a0b4c321834f06aa04946a64223a07220545a08af316722c544b882158cba07ae4928c3e83ab15e475c8e7d039f497c00b402d83d6073c63b821503aa00b42f285e71ea21aac5c9851b19f20f0c8928405054a0d4c0468dbb0d0a1bd419b402d900a31dc0ea81cf042a389c2f583c11d7207ac111802d0f9a18e400a84df01ce36ea26fc6850f95039e3e68d08805b31dc0e781eb03aa085471385eb0782088c1e1802d1b76187c35d86850d161b9c8cb81d70412039a20acb110b5e2962073d1032246471c42e8f5f155900b610a8c77005a073c0f581d50446389c2f583c102823ae468986f10dee0d4c02480650a3e107c103862f01cd0cde8cb911a81cf498c3df8dbf01ce1662111ce271a26088a0eac21503d6073c63b802d02e620340ea8f510d560c7483141d59c4e344c75c81d50c72088c18e8fdb0029088e49a89451bf61bc48c541d59c4e3ae40ea8223063a1052111ce271a2646e20eace270c3e12bc35d86f10dee1bac111831d079a07548cb8ab3066e2aaa1dfcfef151d0cde8818d89227225c4180c81504af1d5455642238dd61bc4689867b232e251a10ac1eb039e31dc0b98257042a2e242f285e71d66247c5c9814707860a946de851b06a6141463b83010cf2088c81143018a360d4c2828085066e1c74342917e842b20140b98c77179e085412b81eb18e205cc63b8bcf060230cc783830182e631dc5e781eb039e00b434286e71cfa24b48ed83bf0a3617841ea8c3b20e609ec4ce81710f3108560f586f10092322c10a425783d6073c63b81731332095c4068301171217947598085010e09ec6158c71066f1e343738f06860305cc0f58c7104ae05cc63b8999060230cc2f087a08603095c0b98c77133207ac0e786850dce39f48cb8ccb0bc20f3c1e8831f0502020c509425782e631dc4cc880d042b07ac3788c771e0e344c48886f7121a1bac48984af005a245c0f28ea112322ef44a28087010a00f401f81cf145a187c75c835300ca018c0b989d083d7085412b81cf18ee05cc35d81eb066e2f3c26f8b8f06021c646898eb9010a021c40291e8860324b428d8cdd179e1bec180917e9867344c8bf4b8f866e137c0b98c77042a07ac5e78b8f1a26203c8bf4b8f842a0cdc26f817318ee07ac5e785e1101a1e861e7831f22fd137e0b98c77042a07ac5e7861f039e1aec5c787a12452146c68985eb12820f0c26f871f0e8a1d9c49f880519b61fac4a24bcf99de178420c47198f8e178438c4b8f83d6187c10a81cf18ee05cc35d89990f4248a403180650a36344c75c880d128200fc01e8085128a021c26f87dd129a2ef44e8c9d10f7e1f1c1b0894693a348f487c90a90e8a3d824ccc31d1a691e8612b86ff066f07ac10a8257039e31dc0b986bb0d0a1a2c73e83370de61e84496851b19ba18c437dc92d0bc2106473e861f077e0f5413d828100ce05c44cc86fb1cdd26664a08913003e24fc4a284df0e96443a1dfc31f077e26560428f788f4320344e886310c3e46b42f083cf0f860c7c4a0801f127e251426f8998866f1a2c34281eb042a073c63b802d02e61aec19b880d0f4226544e8c31d050634fc0eb49958c62187c4e885e1079e0f4418f8281010626524e8cd131d721c6c82f8941122e24fc4a2874518650cde34281eb042a073c63b802d02e61aec318892d0a3617848ed841919ba187c4e8831f062e0efc4a0893f128a36c438e87eb066d274649685e107aa09ec03381710b3124b62f583c30e411e8612b870088330c7420c46fb83360302180c63b063e05247248e6e83d7085412b81cf18ee05cc5c485e50bce3acc48f851b0a0a051c13d81eb060248a437d83cd063a338237dc27b028e2e245c982a50df647ec33c917e8df7051c78c91e8860307ac016821518ee073c759827b0bce051c2f2850504ae05cc25786bb0df60c041e68c2b07721e84153430197122e4c1fc82a5060219e46cb8d9d00290c064a089171222244c486918d03ca2e3a0f5c21518ee073c759827b171205cc342868b060207ac1e6831d23c107ae2f285050bce051c759827b0e3a3cfc5c48b93249e07ac4e8430198ee08540e78eb304f61a1438e868b0bca141412b8173125a0f3415387a1058a1e346418300925b085463b81cf0bca14142f381471d6609ec342871d1e7e1a2c016891f05162e2412b86bb17260fe47ad8949128225148c6894f129a2f7c5de8913010a0274018802d122e1a1438e87450cfa1c1438087910ece24fc91284270fd6312c40a81890a2e1d04496885b1d5e254a10acc771d0608522abca750eaa29da10ac1cf18ee42d47138eb91dce0c740b98215082b0f3413e862f002908562ab8bcf2452147c0328415042a00b463b81cf216a389c2f581410c3e05cc35d841f05f244ac6c4910321eb1eb43a28cdb06c6121c0d8828ea16b10540e78a2c9f6b334c40a42159dce10540e78c7702e649dc0a38557179e3c1c88580150eea09f410a82ef05a52f3e20a82570dfd1be63ba83c48aaf105412b86f8813f1f5404f441598ee3a0c12b86850d163b9c20a86f3179e31dc0e7831d0f9600b40b986bb0aae389c75c831d0fb218bc8974557a2060c740da83af0bca1aac2738cf9051609dc7ad8527079a08241fc90b522e63ed42ab8f2d9e5a2c422abc55724c942d64fd8a3916822d3c56f8b3921ea) (ReplayFast.packedGroup 6 0xf5c4018963124a25448c68b3923d62d3a686c55917fd33863d282eb2455335e291806705ee41cc656cf53090910167788311053a1012649c655187d2e4e3b9882c822f17b408b8983063e46d2355c2f720e60a9a25ec6e709950f1637884ca86970a7c39042e7a0e60f42111c22302e631c40168603078a0b9c01685d306961284641925f1b750f1611186f50dce1a14173802d0ba6174430f85230bde05cc2ff86050c5e18cc32084c300ce46b400b801d239e440c3c28fb512e225bc4928bdf172634341748897090a08b414f82d285cf00b411186f10a4617fc2654223805a180c11142598eea401a111ccd9097a088c12c90651e4a441212cc6bb005a17bc3188cd9044611b4291860500ce190412c8c83097a187c0b99185078a0f2417386e924262f842d282e91ef61212173c6bb0792473c3808cd319263fc41738363090e16921e2c02d044612f466c8259230a18c488185230c0a019c64185d50c3e05cc35d898304e60f441e083ff078a0c5c71c8e5c8a7b1f6466b422399b200b429184cb04b2320c016863f0a46181403382eb0f5a1dc416584bd0c62440c3208cd90c3e17bc0b986bb0d161bcc15382230d5611b429e895d1959088e01685230c0a019c12c8c8305d618fc3d682cb0d160a9c37987710e8a12f431891030c3e1aec1e083ff0446160266cc5ff0059324e1e487f719b512f612c802d0ba6128492f8c8284b3487c0164117863a09dc1ea402d805a15e424e88050bca045c12c802d093a12840ea8dbb190612742bc801b097a02342ae85eb1b16058c32848fb8fa223ea641c62f0c66005a63bd12715b52f3e8418aea971f2c0c58985af14b5286e18883f70726286a08bc02d093a12840ea8173022e09645c7857918e2187c6dd8b9389421b9c8cb91cf1b1a25c44928e6d23fd2e3e25f8dba94370f3415f848093a32c444968b0087831a2c25e90730782019a12cc805005a045c12c86330de212742bc89d122b617aa4e8c49d244d269e488892d8b56247e2d78a4c92232b9c3d0c5b914a112ee5758afd0b72295212cc02d0c6618bc00b8117093a15e42f5814104b205cc63884a124be1bac37886f70c3e007425786bb0f42190c25d84cb00ca080448f891118162aa45518aa50b564212488d103083e24441e6491fa20633ec17882ff0f5a473c3a28c931029244667d8303062e2acc554913515462a947c489188977440c250801b095e12ec2cc919700ce0bac13987ad0e8a24440d98f431566362489c8f62922341cc7c5885d8f860f323d0c49d0af217ac0a086330c5e005c37887a122ae19423d0c6eb0dee128400e84bb232e1944033822d0f4a1e7c6b04117805a12742bc81170bc914b67bd852d06820cec09d839101d11aa64558eec8a5b269c9064117805a12742bc801b022e1aa42f58eb923111446799851124ca2c0c572852d15f114f65de853d239d1aae3178633002e0bc430f86ab090e3dec1b191cf0f424944799875524c91e865648db7206629ea37dc7d31a751aa63188173005a045c2bc849d094207542f5801b1b161aa403182d509951ae63eb8eb68d5718bc24282f1002d1aa600d849d0af217ac6c5816300c61aa431790ac8d5312fc00d849d0af217ac6c581631d72269c35d86e50de618bc00b851f1b2633648e7453d9d0e205228fc2f10909146e54481e514d9045e7418631022d095e1f58cb4822f00b424e84a103aa045c12b83c51b75101679183cc87730ee41e643c58c3e12842bc86bb0d161ba425e9231078a0c44791833b06c6471c8c28a1b1b190f168e391850c3e44cc4a68bbd1b190f06139927e84af045c016849d094207546dd802d093a12840ea81170f0a15e42f581411d7205cc25e87010c5e019c00b82e704ae09cc16983c104360d563ec84de86a7086c169433795d616c4586425784e6379c153420383ca29ea08bc02d093a12840ea85790bd6050475c849b02e60cdc08b86ed04060c4412b8f2307fe0fdc28f83530ee21eb416086b90fae433a1a9c01705f6093212bc4a1079a095c12cc2bf04b1095e00e8257050d080e08b86ed005a12742bc85eb1d7212840ea8337028205cc101862f002e1dc41a980650a3e0f1420f4353822e00b42bc849d1d7217ac0a084a103aa0cdc3768173040618bc00b877107860f0403382a305a61aa43e54203803a080c250849b06a6019c28f923106aa1dc43d682bf05820f343e186b886ab007400b828704520f343e18d3c86a7128412b82eb04b20a9a12bc017049a0a6c1e687c3062e3e6c69e4117805a12742bc85eb1d7212840ea83370282045c18881730dfe18bc00b82ef04b20f34791912b0976421c79985b715fa1ca4583424d8a7a152c3d64117805a12742bc85eb1d7212840ea83370c3e18bc00b802d093a12840ea91030af217ac0a0801d003605cc35d86ff05de093412c83cd209e44ac6c4811704ae43d428f9072822f0bbc35d821b05a61d143cf8cdb06c60d5c12e83ab022e194212bcd892256440c71c8cdb04ae2aaa12cc273059644ec033424d8dfe0bbc88186bb07820c5c1e58d89049a0a9c033851f0f5a1d148958cdb21ea38e2126c6bb049a096416984810e8a44ac71c8cda866f05042bc81730d761a2c25f86e50de612f4033862f002e09cc17582a71e460f041fc84df22061f6419b8580869f16b458443378132)))) (q (q (ReplayFast.packedGroup 6 0xa0c0eb51518cf2075a80fc16b02da0cf2100c0a901a1072e10081cb038e407a7adc31d1eb5216626a8858a2970c741e9513d85920f3a89dc30511a944e6178876b1ff9327e2f28c9f0bd144d627b85249b5b1dac6d65133a0e610cc2424cb199623a6a896c5e51e0e3c0a69bc7f31a6d449e1ec836908c5448e0ac8f929f2b0c647ca511b82222e4a88cd073210942a62ad90a89f033e0415c8816a21f443c00a5099803a19dc84c510f8ed648d2886c39b03621222885c4ff19dd441e21083d4a03f407c27f87209a8719dc2838d431b1614f280fc311203e019a2ebc7c50bae48ba841c55b21053c0e2b98f02a1ff19e46cb50f999de266427f90729cbb0c7c72e50f58fd6258c7218e8b884e3a2a86dc8ab1c85135e3af84d70d31431e22284431bf53b7e82c8ede83e309e40f850b586223c8c842505fa0be1a0a74bc0131d2d42be6148dd3103130ae8398281185542b62d68a24a10b0f3c1e6814121090abe72a8d33055e0ae411f50a9805a420a4adc67712b5421e10687611f01421613d8066a10713fc30085249efb255c424894f17be0fbc7be8802a0d300e401b869c9ee70fcc7b94f97853a3e5a745cf751d1541960c5906382c606ca830cd610c8d417e2c5832ea09f42941ad503986e60dd4521503395861d545624e01955e29947008a9ea047022c3198cfc9fbf17e42fb883299b3336457981111fbe2c52743c66b1d0d405e07b803c90cb28944f188649fe70c3c349833f0f7e19b4337910c9fdf16b455d4fdb8cbe1a626cacd211fb608846ca4b6391522d8a7efc5ab17262c125b1cb6317513f6e0e68d209f170f8418283b09f130db41bb8a449dff083477f4f798ae617fc7a14cd9822233627b1c36d01213d868398f529ebf046c3f58ab29eaf334c40b4f53862e42ba7a8c50b1a252e4631c8b909e4b16cc5044f2195ea134c58b4f198ee61eb2307c60f10093b9e222844300293ade18f8f569d2b15e4743c507095a1c6c2a491ac9cf333bc14181d70a0a1c74167878c9cdf15e42f385e5028213ec0334e5d82922e244c18d609bf7004c74a4cbd802a005c65e4de78f920f526dbc3171e41362e3b58c4c9ac3180490e4d4d9fe607fa6a1c5050ed21c6a69dceb507a934be21890c68a3f10cc28f4cd9a3ba2e4e2b98b9299af15cc0168b938bfe165251dc501002d208e66483d305920a1a296c16100cd12f6152841e82e719b4337803c805b04440b9802d0a4617fc25e42238dce36ea0b9c1730222088c29687d3105514f62bc8017028e17b2296c02d0c063364411802d0bfe044437286e90d161a14111802d0a4617bc0b986bb23b6130c00d801d0af2126c2f6816900ce28ec0a5808b0112062c236852d16f60a7c14d853d08fe418490b453d97264822296c78b2426461463c853d21b61f0c2964a3b80ce48bc6a1411199b20444411c8230059094e3ba882c822f2b7c1f58a96822300b4291822319b2045c0888579093a094c1e2801b0bda05a40a5808b0316411a129c02d0c06094a2d2c4551569094e08b8111093a15e400d8cd9044600b429185ef02e617b409481690296019c04580890316094c51d8cd716f6099c14f829b090a11b490485a507922d541ed87f1112a1f544ae84df116e0c0c1db4cd78f1220b251dc1170222127411182530af217b400d802d02d2052c0c58173195a20b229ecb9308d9094e08b8111093a15e411185ed003600b40b4814b03160224045852300ce3f7c66c801d0d161a142f7817314761c048d682890b0246142368cd3079231442d282f3054e3dec29e80eb00220e0c129811d1a9928ee08b8111093a15e411185ed003600b40b4814b0316336400e868b0d0a05cc35d86f314762da4656c79f0c9d2f865a78ac918a22b7a51dc5ed02d2052c0c580890a46019c2f7828914760bdc24382a71ef614f41c28d4c947711b451d8b9387922f842d2411782e6045c6388b9299471f242ec898297272e4c301802c97272e4c345868519b2088c01685230bde05cc35d91db09861c0400d85790bda05a4033922f19463c8c18891069947328c83982f31959328e80b91852396461423685a50fba0fac4a78bdf1cea469208bcb930d161a1466c8223005a148c08b8eef23b615e48cb85ed02d2019c9178603117915366cc91110e4e2bbc1e0cb110b562c021aacf23062248ca08bc02d0c063364111802d0a4605cc08b8067028205d44df83cf0f920c7418f85ed236a141c282828101063a5400a91e6822f3364016852300c22e4c34282230bde05cc35d91db09861c04917801b0af21e1408b910306aa051c1e0918508da405c2d28cd706d2328a1e0c49b00c2148c83983c105e6005c2a686450909335e401911320d233825c9ccd9044600b429181730de21bcc66b84c3105600743ea805d172608b40b48147002e019c3ba82eb1ac1335e66c8223005a148c8ed84c3003615e42f6816900ce0d5473c8cd686ab1a2c791831124160d52670cb451526312c56d4cd799b21a148ed802d0a46088c26185790bda05a4033922f0de61a2c0b986bb08da335c67087451a7634bc59c85ad15fd34be697892712aa46349038b049a773cd458a4d2f9a7633046978af29a7744645a04d35a2961a7c2698aee99c3440c0168523044615e42f6816900ce051c24d85ef02e61aec6708d0d002e09cc16982a70412) (q (ReplayFast.packedGroup 6 0x456456983db12220e641d092af15cd456686491378b562a82864c1011bbe2a8a83dd2a914dd3f5e2128e3689230f8c24883b29df31ccc8a44ed38b5e292a74ac10119e538de1b380cb1be73be47214d938ac238346e1896e9a730a940334cb5816605940744b7b8fa23dba50acacf0b72292a48bc1010fd1240e1f08cb48e1f1b3c539458b803615ec93e85ec82033ca466c858b0e1e2cdc59d8917226e285408886f5020240fc55587cd18ce240a48bc70f19b2285469c8de2921b1bd402f470f82222e4c38749038ae619ac5bd87cb06320c6c8648ed3121a240c48b91e306ca17bc5b681d91c611c3e2c58cd9142a44dc08081110dea1c3c67f8e371b263a545578df3154a2a8c2d78fd7149938de66c87cd104e04443be84c712b631c43e688270efa0b4471b91faa0170dac5234e378f9a38dc6f98d29a122005490a470f8f9a372c3878acb16922c1c57a8b171532480c1828d931fad1c3e63387cd104e1d146388421171e45646c9900b24021aec694830520f61c3c5358a6f22ce29da83dc30520f615847eb8acf15de19749424fd78d7615842d784d31fae29628acc7cd104e31c42278b9705a21df44ad909122b24852901c8270efa480a89bc111172644da907c39f208e022c7a351378b16040466c91371429459e32e8e72a26f1bd48fc91d9241e44dc37a805f239d39ce7398c3e942b459c2b985ff172648fc50a51fb88a244fe0c79046a27735b45a5503d8e66017c547501f96921d2c5a84ff3a5262a926c2c66f1b093a563e68dbd104e40447e34e8799a61d1c5a246878d0e3fca080ccd7020132e618787d10f9649e425590bf207a2fc21e0c1f51de504060808cd90f9a459c088858b078232e463888271f8e14fc808929723f60e4c7bd806724e2414265cc3c1020233643e69167022219ac63888270efe1df4263895b1d0e114465c86930af6498a743c7cd1be638dc00a8d958026424450485b3125d0f060808cd907022e92080d1d70202162c1e04cdf8c8e14e428c855c90bf16cc52c43c1a27e0f043938aee878344fc39383c08203459c088858b0202217a62dc31318b5040666c8cdf0cd61bd404c81110f821f0c3ef8e8720a21a4c0fa90350a0a13fc6ca80670112021480f80d9027e3d1c08080c090bf19ac3498e9503fa07d481a85051b2a460442f80849b2b1e3489d4cdf8cd61bd408887d119be15ec2bc86931b2a07d4956c03d17554a9e15082a30681459e8eb91671b89483658685ab15d5459e2c58733227f2c4c58185ab15e1327e031806509fe180484c8c9e8b1744fc2c58aed1a732bfc2d58b0e8b1744fc66c8d391892473c89f858b160e33643788b310caa2bd45658d391892459c37b86bb162e15849068c0b1565483654c8471060a4a9a2c5d13f0b15268e07183991345436e2d98a428b173364378858b1b8b2bac57e85ab1619162e66c8d391892459c2c592ad240a195437b90db14d62b3c9068dc5150d436e37b90db233219542d592af94de2b4c5458365060a32d286dc99b1442277c5368a8915a225b41b2842521b54ab666c92ab98164a965508c09954a1e862d58aa28b17481432a8cd921521bdc35d8c090f4229ac572920d150e24644ae88a7060a0f840f28ca70b160cb23d0d2a50f42397e37b8099073e06c4092864f1e8e066472f52a58caa1bdc95291bf14de2be45288a8b060a0f84954c36b19694a9e46a8919174d4a961c386f7013206c409281270c9603dc951c60501d5302604c83931ef6302494f92a195421e868df87a115f146fe2d591bea53f06c40928f470332120a604c7d11811474e0e2803ea26f16ac55c470f8e1e29ba836c4b5226d34e666c86f1227e34e4836513f8ae617fc5ea864b227e166269cd1d3179e16ac69c51d3a3a62c1a94ec5ab15f94a6e577875515ed44a68948b32a5332c043aa8b08a52f022c031860109ee327a949c92525254a560c7864e90f721ec4939293987e2a82948c2a1054a12121fac3f5105940f62f2903d0bd94a260fc82a6a50f0c147eb5285860a379442487bca4ff07cc349527d8a8a142a703c1fb1c0d40460459010a4f3022c00d8501029617b293bc5490a8a12b40434789811602243c443f58bfe0fd284ccd61205617925bdd0991c620a745bd52718f8e1a1c19d513b8cd644ea935d23524e20212931c1f50105494682c8e31053a1c72901c7d510560b44901524f8efa35da91ec77d1b7548de38e829f083540be81788031fc61ccc1ed8adca4570bcc23f4e3f89fe38fa5bec01700262df2914c775087e20b2912c44b1cba020a1a8c71d04f63b7a0b1c18b02c60d4289fc18b227d487e28e85ec9f171fc47c543f598fe0fd40ca913ea2771c744d086928ff71fec89d521d8b622baa90bc4211059484e1b689aea08b1f54822520d95ca2b9c54385612275482e57f8af919262b92903c44d1051480e2278fc48b17162c34151fb8c6218148f5c1af0c99479e87f80849f9b1f547e651e38ae6179c89f859c980b04d460282e0a3c3129c26e51cb84f646ea0eac6770a0e07528ddc71d0f8e0f524adc57912b523464688ea8a36b3ad48714eb784f63ada6ecc7f71b8637628d2c149010d370e3fb8dc28c1b33743068804a313235c2b08b14a30b141c0425177854a0a8c12e5175951216b4545516da2da2c0a87cd0f922fd45b62dd8a5aa2b7) (ReplayFast.packedGroup 6 0x14f6283853ca0f71dfc14091e70cee141c3914d5b863e356c4c18fd501813f4e3e8831706b63f4c1b0503d902a1d1487f4f6b8cee3daa7ddd27f212216ac9464f498a0e0a0c0414ef9a26e2a926a4c6f517b52fbe9558bee97e71fc43fb8b5097df48445454a2f83f6338c1328261058208c22b3c3971a59124618d80fc88b70bc43b587a884af485422d92050ca618c4317863309222fcc12b8b3d1676159c59b805f0e4e1ccc59a91ad1652476c37a868c8acf2c3c57f83231df1095e5f986530646195432e8567239e095c517805f0dea378420a9203235928be32a920c84af0c8c438920d0de2095c20a47b3a07a2cb2248cf290f721ecc318862f0c66187c2e0849117de26a45178fbb167a2b6459d82a913aa3fc440c85f70bf225bc45c83e31f16215c44f8e8c97df170430f863109221ee432983230caa19745f791cf00be483437a91d5177e25bc5ef897111560f84653868f03b216241964befa41a1bc412b91d088b74854318862f0c66187c22d8aff161e2b0c59e85611b8625bc5f7929715fe2c3c2b083231a923be643891669a932b0c1f08b3d0fee0c1446a895d1b8625bc51789a913de2cdc6ec911d1ee61cec40c85170ea2374a5f7ce0d15b1265e37b8ed288b74814794845a8acb1f843f487d10745116e90a86310c5e18cc30f83230aca159c8ea83230c6618bc318861f0aca159c4cb8ef908b62fbc58686f523b12fbe2b085ab239e3d24578445b9bc235243f883e1060a0c8c02f827517de116a77cc7f1060a3be446a88fd12ba25bc6538f730e7e17dc39989f7136228d48578b4a932f0c8c2b2856710e2265c4968b0d1d262a92438cde103620e7c37b80991e8e049c09280f71fba03ac178843910e1265e1f08305132e2944573800f20f5265e3f883050ac216ac46a88fd12ba25bc6538f730e7e17dc57b8a1d132e276c8574567a4fe159c6938d93a3f21bd45d98aa28acf0bc48e18de103620e7c37b8487013210e47a34565860a17042488d93144a2c644cf89e315a62c5c3fb8ff1084a0f642fb85f91c1a25c44b788ab11ae22e42b385650b060f8c1d8832d10a606e441c4d938ac20c146c987f111fa25bc2d58acf1c1a2bda583c2ef24a512461828ad11442266c5848b0707b21fdc7f884251c1a145c4b788b909214abe4d0871ca5532c447e49090a52f2fcc59d529392de38327e4c43f1f9149fe009801724fd4a360098017002a24ba942c3a11a5949fe00a894a9b272b8458b8d9316a149f657383d9255d494e37b87a8a4a30a9434a523f92de210291dc83310a620c444280c706520cb41b281e8a42b052c9044f498e96376277bc73b1ded1a1e3fa8f488d0b1a143434c938d82324a743c7911d0d32663eb8c9898d7322c63552018eee1f3441386710c6a20a40ce8fcf1f6532063fa8c809d171fac74542d585aa165277bc7f11ded40f63c8903c9fb319747ec4e33812a38ca825c7d5209500ee408803a8d0f19a43434e5f9cbe3782411c311104547a600b91e8a2a719d48a95075850641d27c6c6bf1f19001e1918006841f198410751c58cd6494250dc4331435421e36190868d570194355440580ca10122c9c5932389274e0ce89d29c5b15e4716512f863244ba875c65d21d542ce8598120a3cf1dfc8f34e878d2e3a1a8bec7d722f943a6182923a86bf0d7c7ae4c2d8fe230b22c7c6370b1d326633a8c98a0df1f5483750c9870643a27c8c7d51f2141c6337927e851f1f6c1474b658fae2d92816c31320e13fce046902c80ff19a403f49b3893a26ca107c74f041e1a6a3a6c74d16dd3966052826e82973ca40a54d2983f64a32646c56d1919338e0fa8c608297052c0808bb302962a9455181011bc216bc5234a018eaa00bc4b78ce2937733e43464455802e34a20a5c1011bbe052c5594257a42a3b2a0a5c10102963e0c54e8a9f0202095c0a58e951376360c7369201156a2a8c55584551cb20d8c3f387c114020c2c1868aaf131628444e78a650e961b246288d170e721cec2fc883310623cde26a8aa49cb30f6c22a8aaf14ca1d2c16e8f371081280622a925307b639624ddce95020248fc938914524ae3e0c0238a0113d2360c5528aa30ac226ec5554a0183f60e5c630826504c20bbc11849bb940226ec8648aad15421ee453287550d9e3fca4ddc42507b623344b884631376205a938c3990fd1418e2d78a449cb32104628896f0bde22e472c4fd78c9a418c2f4414b84ae04046ef814a9d9719ac346868f23b63b2a0a5c1011d2a052c5524ed387421fa20a5c7e10f7e1f048cc8d4121e6052c7eb8ed315a1052e3f483a10132047c0d681a902961a3400d91db18da17928ccc7c10f7e480c2f64903884a240a7ebccff153a4664551898b1422273c55a8a811fae291a931c2a10f6148fe335868d0d1e476c0fe81f520694856335868d0d1e476c0fc81ef2069480e8ed868ca40319ac5ed50c991ae19745564e37a3b6292692f89a10e41245e808882e84af095c8eb490387b60c1471b4257922e0d8c8648257070e0e4c1ce839f22b233fc8fd8903149147ee4968b0e920719544968ae71516240c53751678b5e295a12bc2570fa2244608087e084af245c864836312222b0c5608ab70caa29241cc83a1150633fc53382571571292655e85af1491244655589111551456658685af14a9244648b90c90caa))) (q (ReplayFast.packedGroup 6 0x18bc7b5860f257200c438c8679186501762aa805d0fa222f402e87d10f861f043df801f0c661e1c66591db0bc2027202ec555003e18cc26e85d700ba15322ebc4dd0aaa007c319862f0bae18342bc857b1a0e38b42108ee71225183600f862f0aaa13742eb83170f9619b40b98d130a161464031819082e70c5c3e5866d1f5a25240b945d78cd600c226ec55509ba372c45e45558c1a202226ec01f0c663ca4335803100bb017461d8ebb19960c7c283894680bb15e42bd85df0bba251c5ce8e4d083100c600f86330c5e0c5c8cb8ec51ed6177c018401f8c1e017400f8dba87972f3437e401f80ba183c00f87d11179007e02e801f0c1e13741e58d610c1e01742aa43cb803e017430783cb09bb10c445e43cb803e01743c2860f117a2e2418b838702e625dc8ec8bf70af2020c0e690f680bb007c307805d079618046b090731d6e175c91187c50cf213722ebcd611d6e266465184dc8797183c02e801f17123d748bf8679079610d421985d723d10f2e5c48f5d21f103a67728a5a80bb007c3c3805d01d2141480140e99eba2e2433591e480bb1e1c3358d6104f6488c91785db05cd007e30780e9003e0f2c6dd87c30f821efc48a86011ac209ec91187bf00ba176c3904915971249ec75984dd002a3c3c1528e788797183c074801f0f7e1f0c3e883cb11790d560fe8354879724543c38e5d210a42d41e589470832050425e8eee8797141c7ae922f1ac1007e307801f0796435226ed17f0cee141c7ae860109961c6c4ad9277098d0f2e307801f1b760c5c307801f1ed60f2c3e2857b09ba4ae42ebc50523c913762bd917f0f8a252c20c43cb862e3dac75d917f029239742f685052571007e1e5801f0c1e22f200fc60f0796175c21084dd1ac2180449787c50af215ec49f801e925f175c21084dd0c0217bc30783cb22063eb449789531eae471a4a9c97112de24945ef8c7723fe32148aa492f8702488479545d789ba35841e5860f0aab39746518173117914e63938ce089bb183c1e585d7131222f43078b890842007c2bc84dd0f921f143c28ee70a7205042f18bff0aaa24fc03345398bd2476c29c84f7125e24fe0f98eee925f019c3498649038e05b41e9401f8af2157c55f8935125e007c4a98945127e3a1c50084d30d8e345a4c4c5d70af213743e48b8907961e14074860f12ee251c4c481410bc626541e6827704fa019c00a855517fd26562bc87c5132a107c25e80651ddd26560fa927f18bd26262f483d523b635524bbc57909ba2e244bb81410bc626244ca8bff0aaa019c2619070932b1f248fe9169071a3b824c4c579232626524bbc7c9171217a44c183d51f7e09f40e680151fa6476429c80fd023219222ebcb8907963eb42eb919702e619b44a4c421122724d4497801f1226254c49f84d30d8e47ba2ebcfad0bca2e244a3850109f6400a0b9cfad062e465c336817321950f2e33583cb1ac2175c917827b24463eb428285db0a0e46ec72e80850f190f2e3358b891eba0f2c4a4894b8bc647924a4c3cb0f921e1c7ae84c3171219ac074860f0bd21414018809d813a24567e784588d5305fc232409d8cd6106485a8983170900c63e48f1f08423b9c2218977252e24bc00f80311296244c4a989451292027449f92b51312283c26986c706c60e2c1c683eb1c86345c74b86a912293c7e20c8995807a45a21e5cf5d171219ac93d85e71f5a30ec1e5899481d3022c0a380e90f82179c300913f00b903a630780e907564352779c18f0116457478f86489aab071c77948fb8682051c72e841901050d06044808b0a7903a63079023028e022c47d910313d2334c6aa8421031e495c40b897112de24945ef91ff01d23d248ae40e98bde18043028d61190a200c03e80e922aa0f5c18881fd0681355630783ab028e39748dc80ff033e069c8e587c90af20f544c180831ac2019c0e38d552049472e3e583111c3923ee04580890f1a051c3c388fb034e063c8e58066a047022c0d490469e93192428c902291f7022c044878d028e19ac3c3855d0c92358413d922323750eae0a38089062e11147e983d5130639741e780f91ac239bc1d580831e92073481188fb00c6107a963c2f10f514b164d689f314622dfa961c9a513d628ac5bf426385de086c1315233862248cc0a0913c9f5b19bc7d6513da27a0f4a960c7b10f4e0b1417d52bf85de098a75dc31d1d754aee52c872914a90c061808aaa97e34aec0204a2f8dea0e5c5174bab975630445f84fed8bda3fb42f351efa3de2ed295ecaab1a6e2ab295dc49b0d194ae6221844523d13d7e3ff87eb198a3d7a95bc2a51e1d4ad601e803f06b9332e3358ccaa5671f043f14ed99db2200a3c3d10b0cd613fc3c3919323594ac618886790506362c38e8769002a051c1e992ada2163c8a94bc7d11d8a3dac01f92aca37319bc33691b8a4ff044477952538cd60c440fa915aa44b07f43474f2b86223c8c795833d03fa32d44115221873248523c3c66b09fe497c8d68ccb24421e1c2f6814923c948561888f231e560cf40fe80df00cd4846349802d0d1d33d663980171fba284c6db8cf4a41b411455751e793060a1a8ecc7d1062e0d627edc4d51fb53b1e1048ec6a3a31f448b3c38b1a5933a63788ce8a26f18ec88ec44b105542be7e2907b889642ba724d07b063e052472450af828e1064044863b244a) (q (ReplayFast.packedGroup 6 0x1bc41a484550ab218bc1d1825b8ab218bc3d782f708ea3584326409b803e3a0c024825b011a0224438809b001e444444b8aa305661d143b583ab01d72e0c0758aea875733ec5508aa923f641b448c8921187e2a92159c01f0092096c04d800f05650d563aa91fa85670bc43d6855b20e644cc0d786430c8a019c2ee83b881370bc4378809b18fa0b2c83983cd0f861f8212dc01f1d06012412d83ab001e02641598ab305d2095c1aa84550ed236921dcc3b90d550eae378800f1d961e3c2ac862f074715146ba82f71ac219342f2847d2565096e00f8049001e026412d82b305d2095c72e80ff1a621154180c55902c200b46b0864d035e44d403342e99cbe18cc0b942b38fa20c5c1c38dcb17ee0d647708fd084b737845d982571cba03fc6988e9d08a9095e317863308a9026e378800f0f4e156c83987a901360bdc4ac81ff063a0f3204dc6f10135012695580488443156c3d340eb8e1e2ca2024c049003e3a0c12d80eb0ed60b2c16882cf0746433a075c04905d2088430f8049011a131c1598099003e3a0c12d83ab0c86156c31f80eb0d760f14881830104b6187c0248089011a1f4418b8dcb04ae32c46bf8361041227a44e8911523f62bfa075c08d0aca1f846e587c3094203ac00d8f5081d7342c08f8d4101d605c489e44a18f7e31321d5c2210c3e012404684c70566007c741825b0f4e1aec1e2910309420c065598ab515422a8c18083ab12e11286044808d0fa20c5c6e58257196235fc8d18360878b0a0485483c52376052425043a38fa20c5c6e583611dc20f52110c04904420ba622192a484430ba435d8049011a131c00f8e8304b639741d191570942433c741910304b639740248089011a0acc3e883171b96444407e8e2d06c2465c16382210cf612ac1e685e507ae17bc8e78bcf1006258c49283ab16562bfc94c920a87572474492906d16550e8e32390071ac10ba602482b30132007c68183ab0ab60e8c0448e5d02060ba4302864501d6047c2b242e985d2050403385d385d61ea2250d0ff12b602121d5c7af05d641821d1c0890fa20c5c6e584431cba03f41b081d185821ea2024c01f074601240e884a10f3e0eac94a84588757007c74183a3009212843cf8dcb075611542a28fd70c0a39c2250c2b3003e0e8c25092a48ba316ac56945558b562a2a250ce83062e372c1d584550ab21eb417d82a300c20a6c0d983d30c92176c2ec8d0d23c2465a0e8c01f05660e8c0248e5d09421e7c1aa86471ac2328c95287d1062e372c8cb80fd06c2074411544a18566007c1d192a51d060c5c6e583ab09422fd422a43a38c5e18cc7dd40498566096c00f83a31f06155422c808b028e17443c78341256201244e98083210635847918eb68ba30c443d3855b1e463ffc1e94555803e0e8c9388311056612843d483551aea13721d1c2b30aca0acc04c801f1d06372c3f08ab30f820e8c21084590116051c0d481990bce047c2f786010c0a3584075807d1d6e0f5c15187a90e8a27242a6c7eb1f0d0e8e3e183a309430bec14d82a307990e8e3d483551aea284a1aac08b11f61e3a174c5dd1bce179a159c01f0dee3b4c46392a084b7007c378825b056618bc31982e906aa13742e883a30942050465a840500ce156c6328c7c89430c4466483d51e460afc63e435585d20acc319862f04b6007c37892710fc23eec1aa83a39c9a340a1aac7c30f7e3a0c1aa81410d1e12f47d243558f821efc4ce8605240617aa174c01f04b60acc319862f14260ba47268b0685d3007c12d82b30de23b4c0238a2f0c6618bc50982ef18fa12840a086f11da62c1c1658e1d0f860f52159c25b003e1bc417482b3011a156422c8e5d0ba615542a686010c0a35841aa8d7507460a6c151885d0fc5174e2ac86f11da615346b082f51ae9153632690650366179c0b68d4a8567007c17482b304b615342aa85d309ba175430086051ac201f41aa45d59712175491981f503fa175a2eecb8904fa09cc2ebce6f0109175679184010ab626022e9c5550ba31bc42b2455581321bc474192710fc21efc3e087c3233205048798d410d1e047c34684bd12b2476c1e685e51c9a116416186450f5d153615986f11da6011c50982ef18fa1284302814119f9128617786f100ce2c1c0fc8f3f04bd0ace6748d4318da0acc26142e98de2051c8cc87e084b7007c3788dde84af341c716409b9a0a1a3c25084c2803f1f6c00f803184ae2fba00fc01f0c5e18cc0188897013619043008d6114260ba4899409b803e18bc3198031112e202c04d91e91a4e10cc8ea907704b616bc074425b9bc20e7c0d88f470dfa096c243409b8062202c44b809b117913768488f2525190d266f0839f03623d1c37a809882e70e7c0d88f46813700c43c3907301360c4417f839318de286c0fe907f067a019c0b58488813700c400f809b0f0e41cc33586330c5e1f043e18ccb2232476c2f0843307a6005413d8b84813700c43c390730cd6007c44b8be9013202740b985dd0a0e1f2c7d6831f013505ce335862f235902761cf929e8063007c31780310baa180c6b0809d21aa0c5c95c8982813b00c43018d61003e18142e985d50ba2027445e80ed8cd648ba04ec7d1062e372c60587e51876260c0768349018205ca02ecbcd0dfa1f82018c05d0062183c86a403180ba00c42aa8dba80630c5c3e8805d003e) (ReplayFast.packedGroup 6 0x1f342239197062e19d41ad906f1dc20fda228c6390c76005a1a4c5730c721df42828d770bda19dc8d2434581ae166a164c02d0fcd044656e8fe915c102763e6809d0baa04441a28c8b05923f348b3838b0fc6040431c863b23d10d163e6809d0ae63aec724913702222f3431888270efa1152164c7cd12221f340888bcd013a18e431d82c910521dfc26e42c988fa18ec04e882508a20d141648c3c868b0274412847d0c76114416489790e3d044604e87cd02223f341a29137088e39ec67a43458ae61f3404e81111f9a372c1a2882b1cf6177a1a2c7cd1f9a113c318882702021df43f18013068a49bc7f2411198e2027408887cd0bc2209c3be83488bc318e41a44111813a1f342f087cd0fc204042ea809d104a15cc3f086fd022247142ca45e1905620a473d863b0efe284a2eac09d0c62312204ec7cd0ae6175431c8b911b7a209c64585450bc202746dd45e18baa18e474a45df8c7613722ecd269158517562b985ff172618c467c85e48acb12fc85e44ad887e1bea23ec5ff0c6231c46fc8ba488ab005c6ca43c789b6052a1dcc21f07163f0468742e98d1a36ea073c77b0e4501f62f685e502d249e2020c04100fa112c638407d8082007c3e7807d0dd6039c5c8876d20b5096e00e801509b61e0c6cd4257a212118a03ec041003e48043188c711826183c224916b1f8a005c12b4041803e01f402086730cea19c41748147033a096a174c01f19aa01f4317801f00821f1c1dc8149002644f400f80410cd219c46dd860319ba2e846894041803e3354020425b8112020c18f83f681372e7c00a404180fa18cc02040498fd6331440a404180fa012404d801f0f9e18bc02086ef1dd202646398fdd08aa34bc0b940418c5e175c0a583c70c5e0104174409b80922fb400f82231bd2007a024c07d003e1f3c04d86eb078a01245cf86330029012600f809b00fa18cc3e786eb078a175c23e803f0026096c024447d8f9e1bac1e280170ee20b143d443c58a8e152c357409b8c1e026c03e801f0f9e0f143e485790bbe11f42568089033a0f5420c81cd0f162e32256c7cf002a09f41ea82d122e111f61e2809b00fa007c3e791810bb21b9c2ea43c5803e100c00f847d013601f41e286e70aca3ba48f48147095a020c283871b005a1a944ad45d58c6647a22b2c3c50446007a265c2c7059639aa256c19b033a356a1fbd1e707a90f1600f809b00fa1f3c319814b0bae0ba4020825b1b7601245f840418ef60a0439180490a0e0102174c6331906004c01f42c5858a0b04358425b858e0b2c358409b80fa007c3e7808d1a7a151c2a586af0dde026c3e591971f35026e046808b0f92464c2ef82251ed901f600f809b04b6183c33886690cea19cc3e283c500fa159212dc01f013619c4334825a8137007c04d82e9078b1bac3b78e9c85d3007c04d860f175a088c174801f01362eb430787cf074607143478dba8683247c57342e9803e026c5d682e90682007a174c01f0136464c04687cf07460eac2f285ed0c0235840a4808709b212b4174919704510ba66b384ca8137007c3e78c0d003e0ba404d83418c1e088a174c01f0f9e0ba400e809b0ba90ba6307801f0136088c04d801f0f9e17641fb807d0082126c346825a8397391c599409b803e1f3c04d8019003a136c0e580150ef6491a0e5c01f01360d0420186e70dde183c1748ee705060c7400e8019028e0f4c83a86a7078a075c1ff81ca8683007c307809b05d20a0c18e87cf0bae11140a383d306824ab400f87cf0bae007400c83c5831e066400f804501320f1477992a3023d0f1688883559dd62aba1a0c01f0f9e007400c835485d323ec1e3409b8c1e007c1a086e7013615e48cd409b803e0d04373860f0f9e0ba42ae809b078a3ba400943c5878a1dec8f443c599da273204dd29501350d0600f87cf078a007c3e785d906823a6c04143c58bae0f1203ec14900fa2e222eec0631af515062a28541193101f690f807c8bb315e42bd803e8baf052c6088b970d61175626d83f68acb224c8c58944807f00fc02086b4877319a41dc447d86222e62201c31d22490f1672e88fb1dd2005c00a804107890fde35a86af059e1e2a1e3d0ff0ef600521e2d0b1248d0ee633a86730805052e35a8f3f0d5d011637787cf09b601140a543558cd2136c1aa868e875715142a086ae87471ac42a486b486ab474c35a414b89b600fc35a401f803e18c40a5860f0f9a31c4225844906aa0e8c5c88c4922d6463a1d1c01f0c62052c30783550f9a209c638923d089611248b5801721550e4e1cc8ba486ab007c3188355029502762f68149078e02743e543558c6231c422384490f9a209c3f086f5022208bc1a4853f0c8e35841aa87c5232607cc7ad43558a8a3eb42f68149013a49da1a4c44b089233d2180d07309050bfe94d8aec85d301943008eb2856703a452f425b8c1e36ea12bc01321290276336866f010d026e31988fa80930c7c6124031850230f200fc7db0062007c024809b06220bfc1fb8393067a095c218825b013a32d41e9800f1f2d02766f0809d0dee026212dc39304ae10c421a83f705fe2ebc1a481f503fa1f0465a8d61104617ac8ed8ce884af0fdc5b98483036232d204dc049003e3a0c04d8435086210cc159800f01322acc174845504ae2a8c1aa87690602096a1aac0eb156a0eac1aa84148567)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa64015453398521d7c299869e93b31ee418383091072382438a87610d3527363e986e90cd21ad2457c1df1c2a23f20f1c50f0b9903c637681e2815f0c142b4813101e2031442380af115d13b618284ec932b265494690910b6628246e58a12937703b403349ab81c206b408f499d8c2616624caccbd1bf526262b5866311f926063998b2492f71f440d88e5f241d25de0b781b292c32f8c3ee434b82ea19dc291849d0696019a4a9ca29005a29024a5c19b02491c2638485c884eb09d4016887092932a7c79d8ab2928b0f4c1e681951c9921c64a2887115f116962d28a9c928f156c960494590e234924a0cae10be22b4249fc21b1f2124d64c18fd5079d24be92180668e6f407483c43458aee0d1239ac7350e6d24860fe8066923f07146eb44cf899e13445b8491990620fa44194917921e0c1c3a0866511f924561f58df292271bbc1dc49118756142a47dc66918322d9421d8b96917b2c6c3998b20912716b483b48718ac61584585485d8036040a412c36f06123ea2405c53f0a96193a318c0e50732415409340b187d60b747278462805b202c318802d003e480479480b11bd636ea411c9d90f51202e405802d2411202e0168f35005a287a404c72f0e62214a00bc7d5088e20aa00ac5ad16ce2c3a009c0170026005449a47af94d20ddc525478b8b622ae23c3c7750bc11e1625184da819f377406747238cd21b94357470f826a06e41db46d18e763f7c77b46b9839a08a2355c135076d1a9633a897c853b0a741434115861e045233dc7d316ca087c32b90b91735195e10f90d0822b03e408a463b8cd243621afc6dd0dbe29aa166c2cd168e2cb436b8af0859b0d7c1668af28c730f6c72b460d8cd240821afc6d106bd182634781f900cd052e3738669029517863ea92068bab114457686d71651165e93e8a8a8b170f642a8453da34e1a3226ecd7d15da1b7459b44cb85ee1ea21fad05d0fb90d4e17a82a686a3253c8c6434985de0d4a16acfb914f9094e5988c1f167505163c48195105d02f65e487dc813f2d0c32b8b30805b027c05e876706920d44318802d0ae617fc5ea8c9f16ea3d741fa88271bf61efc9354101857e268205ec5ff017a18c41a4810106a2027c016857304a613747ae85e50bce13fc09d814500ce0f1c4a04253813e0b54335924f013e0b54335802d06a202f46fd84c712c2094c05e86310692040404f802d06a237ec3bf8d5f0cd615cc93585e686930d4404f802d1c920d2483d8dfa86a318c404f80bd005a15cc2ff8bd516ea3d742f284ff0b161d9c66c83f5104e1efc1a8853d24d6132a2c5c4dd013e18c42ff8f5d17aa02f42b9858b0202165c84c8145078e020a2cbc6310b1646ac5ea458b8c62027c2ff857316ea2f547248147197913763188573013e17fc5ba85e509fe15745ea897b05ab18c42b985ff05aa137404f42d5813e17fc2b98b751c922df416a4565934247ca1facf5d07e914f62b984dd9eba28b48f144cba55e1a3a16ac631013e3b7c724834905aa42ba1a4c77d0a0a2e741a444c9991a23f21fac5e51c7e179a16ac60916ed094e925905882c7114436586cd0cd62f6c535411586fe0d6a04fc631013e0b542b985ff0bca10dc2648594813f15cc31885ff0bca2f54645802d013e2d045a68727168e0454129855919f20fd43ba81630c95027e04f82d58ae617fc16a409f813e3de4147447d962e16d452f425397aa051c2b985ff0bca04542ad85590a1628ec2248252822b17fc926409f8ae600b431885ff17aa17940a392830faa0c5c82284470a8a490479f8359013e0d841d681150b2d11561798d6a84bf011c12f44518d7e1b2c575440389064a2c24343c783e6318205ec573017a17fc3188bd516ea3d7486f819509b630444c640bd8fa615cc3188cd7017a17fc2f28669075626ea1afc6dd15d50b363698b2e84b736cc11c40bd8c6202f43e9876d104d02f691c8dbb0ae618c4896409d95964654570407d85ea1eaa022c6d70db229aa01fd073079900b604e847d0f9a15cc01f802d0ce21ddc02280bd0c7218ec03e8fb3234e132c38e40bd8eee19c43e690df09ba0d7c26d898d0d5e454c1668e0480fb00b4022809d0ae62e1c3bb86710f9a18e431d89ab04b63ecc2ce922d016a4612022c09d0ae62e1c3bb86710f9a3aec724831f06922734228853c805b00fc04e847d0f9a15cc01686690dce1f2c03e868d097e100c26e8fed234e0f1c05e86b5011201147cd44038c7218ec1e3407d8f9a15cc04e86690f961b9c201831f08a900b603e802d19e501f604e8cd500f913763c08916859319a471240b18eda2e5203ecf031b7500fe04e87cd0ae6177c01f86710eee2e1c76289cd0a0e333a01fc573013a177c3e682c9071a0e0403e86690dce3b142b2803e80fb0b2404e857301623c1c26e807d0c72469c2c58607244d162e2628f4b08a21e0c35c407d9e0e1f34516807d217e20aa26ecf070ae602742ef87cd232e19cc7a58a2d0c0e18e431d8d13010a33d2058c381071a15cc04e87cd0b2a166c85e86071d6a0c6c05884dd0c7218ec009844d226113762c58b9488ab317401f42c98f9a0b242b9809d1b96115404e87cd0ae61f9c2cd85d509ba18e431d8d7f175642f22efc3192249175604e87cd0ae61f9c4f2859b09ba42f41878cb9224a4ad226ec31b1d8a02c4350835c88ab) (q (ReplayFast.packedGroup 6 0x8164338bcb0542081250bc977137f335400f49779e5236ea489c7cf178d201e1c58d6e8c1f201c01691030c1e461a456c6fb04c1201e40382d69113112413042d79b220b5c5a148079d06097a3fec28318e11f8e47b8a168dc7202c29f897688ef44fc23b461791963b42276c7c90f8a244a23dc5f116d911de8238ce103650d063f08e230fc90b5e3fc8b2484871df43bf8994846304e41ea40af8682225c74183410dc602bc55e8dcb228502be37183410c2e372c05789bf161502be3fe86e30fc60d046e5847b04621bac37b86bb08ee201c27689a9165227bc53a8a5715b249a4548804303ca0dac4568bd307b20c1442287bd015e090c7d3865b1cca0b5c44444ed88ee08c437b86eb08f61ff437187e3100e0d046e585b314aa290c6e684ed14891f8e60583408dc70d0423d861704621bac37b847715d22ae43fe8c0b0fc510465768a570b662c3a1a0c6e308220d045514c3595422e865528b2b8b66291a58fca6b21b629ba1a0c341134d210e58f8a6a8683210c1a082310dee02641cf81731cbe066c6674843912e0d022cbc99501f210ec6dc43418b2e0d042bf85ab1741165e4218dcb0b2d210e1c988428683210c23d861704621bac37b847715d20d047418ab90ffa0e4c3f148438462185c4218ae915ee1fd4375847b0dee11dc74190310fc5210e8188842963f16e452148438b2e15fc30b8b1f1086473a58fc5b91d4d210e74187f504621bac23d86f708ee210a23dc61708f621c2507cb1d0ac62bfa4e4ca710ac629b223dca0f1816283c6e587d10c2e08c437586f708ee1f941b189c90f76157c5868a6f161e11ec5454a0f8c2e27d65528569154d27262b48ae9137f16cc52946e3930a165e5d88e830c2e08c437586f708ee481443886e30b2e2ba43fe87e28dc72bec3fe86e28b2f371455586550b56165c56948438b56201e5868abd15162b4c53784ed161d1f8e5758a87157229ac56784ed15d91b8e57e8abb14da2bfc54484ed15a1185e11886eb1916007a301cba1125a470a290c08b01121e3a209cc35053f0a7c3c38a2c81830304041429fa18a074e130882a82d320a40ce882681f705a44df83cf03a60a1a01ec0fb0079097e3718ac50ffa2c7a118c8050c2e1f843e887cf0f9a385c402880702ea11dc0338413081e337414f82a50546169467f87a91aea1d14309860310e227246d7823104be14844b8881f092a1f8c32a88fd12462a846498aa48fc72c3c3108b1c8a4333fc4558a0f0bb1097e4cb825e84630744118878f003a210a23bc6f113ea2cac3df87e3100a201c0ba82a308ee019c29185211a0a09549604b2b8de22caa4fac6f11c2e1bc43d88c7b13e9074616781d099c3411c031816f200532263c3891897df0bc421f84868ebb29dc3948a7287fb298c1b78db31b620d8c1fe447f8ce22fba14dc31708fe1d7414d83cc8ebb0c5c17e82bf07990ff652181b114c633846768487090633b415182fd19121d741fe8a7f0faa20a21fecced14f2017c533831707fa0d6453e84a1213933b621e843114fe017c5334ce1948606c46628ce100e240ec17b848708762654126c559049a193a674c7450a9933860d88cc51b46265407c8ccf836241aa662c2f121cd24663ea8c6711063312014c0291d9224641974ccb8ce23d12662c635132932f62be8d8499730a8417d4cb586260c5404140df81be0dfc19e40d981b2020a130c63504c132c62be8fac8a7719ac6f642618c6e265207bc21f0dda343c7c781991f82428484486750d6603dc29d804700fa08141304ca3871242da64fc01d0cea375a524c66b0d1a1a3c52489591366151438e431f8cd63aec61d868d063e12fc04141018f4e1ea42ac89b302021c7a646c3a30a7a1ad23b5c7690ed62652641d02b1d7131de1e386b698e7063c0c68360810b022c0424c718f8a1c742a2872098df0fac7b44c6d8886396a632c0e102ea166236ac2dd0daa08fa5d3c39901c6048a22bc08b011a115a4c0c981164111665788ed515e90c9648e88ef11ae2e9c192858c832b0f4c1e6819508b131861d08d6e98bf1d2c4db4c5d889611244ca45558aaa2a1a626cbf90b323a0406dc0db01052e267ae8b8901053126141914a987b1d8421588169867197c7054c25888210fc4ca4c138f8230d2237c46f21252f865f08b4c981b3c4452d4bff851e46a25fcd03b21192fc6347868d03fa13040334befa1461c6c77484f913291dee3bc877b13292fb621a89948af715ec2bc808297c71d245a34bd58fae429484b492f871e36a47bd892e979335644ca4baf8dda34aa5d6d073086a1212295c7d7043e1bb42954bab960a17c45914ba58ee21dbc4ca452b8ce214aa5d0ca5115ce2e6e2dc8af897332d340248b4e972f120c2438d65251525de4bb8646972307141144b8d83be0014014832702b6371a15ec815057a20625c3c39b17f12df62b48e7296ef1f345bac8831f9226764ca86351f9511ee0f28613133a165406184af08f52dce55a89b715490c863e092711e86038c190903a96572014346852313e92c1e53b838b15592afe3cb846a947716e45504a2f9d0a2c3a516c44f1329286e56a8f1514e1284e38f871d0f5a12ac2ac8508941f235c32a8aa894134044043c8290a9620aa042c08d08b1020e0438085010626524f4c56915a512966eb84a50d6900ae195832702b6) (ReplayFast.packedGroup 6 0x40c45d88d59150e393418283d90f7a2f4c776416f90be01743e68c0f02de356474191210e4e36620b7c08710be017467986bb0f9a303c016841502de104492d90312241104642f860f09a600b43e6805d181e33cc35d8415250e1f3402e8c0f005a2c845a48aaf206210441828a94882b134c20a8727152a302c5574415860a10543938b20882b15a47ec8d00882333cc35d87cd02d21d145be4087810e01746f5841087971d3c3a640878cba391c588405d80ba021c3b687830f021bec1c9c261132a022c89f408780ba33cc0438dbd05a20e4c3b9879f252a26521c9c7cd0fca33cc02e83cb0dfa0e7423b808b0dc5021e02e82610eea0f2c3bf8dbb00ba1dfc3ba80871762470c6cc87250829017602e8c0b154a0e4c52385b3154105be016887117622c5c2b48b2480bb05bc02e8889155501763e68cf3111205bc22786f700ba30d2227c0870f9a1f941b18cf31112113c0b781b3005a277401689f4944f15a455249dd8caa1bf40578ab313ba356446a88a713d922263e68168889f1f340d9816919fd06ce4148889104d05be3e6816f02d342ec0b485e1132905be66a80872402435a043c087112e2aa2043caa9010e11341308b951552021c226844f132a0984405853f0c8e05bc6e581b2810f1f340438d6315521f346de919f0c6e0e3479f8a2706b1393e3ae8b3095d72cc44028aeb161a184c94e4691a34e1a42726caff15ca2bec8a38a89060a2df2724c5b315e1391e32e885e9c7f402c540414b9be20234044814a9be337c46464e2d9ff2369217ec1ab0906121c20482fc90bf217c577414b8a7a052a712ca5301962bea37dc6fb04c236f270ec05f15092f3e3388317232e3ba40a68cef05061504773899521ee114a3aec75d179d048e05d80b702450aee34e82bb0d311aa621486a88ebb1ffc70e875d2255288e1bf8a229c3b3874747419180c6156c29181909c47335c3f04e1d8ffe433c2d98dcb2575385e3988d371d5223a45da4d538bea354a705d03b141938163ba86ff0f5137ee2ac8f189bf33424130882688d30b8423447a383561e8c2ad8bac985f18dc6174d158dda3b3417c8ded0ce634526f9c2c3132937b6376821f0d65379e1f580489bbf2e9460886b29bbb066c3274dc5808e43926dcc7a91aea1e3a3f6cba51d3a1fb2617c44121351fb65d292c713291d762d88e8e877f37147478dc5077e44ac2d88bce877f0efc6dc87ed0132225c0b98c58877f37143ae83bf06da44ac1b18c2e9b8b37148674dd1887210ec4ca4dc7861e413a6e2c7ed1b962bd48bc912a9b731fb46e28a7d1b722b826e2c3630eba371456b8373225630be61790ce9b8b1d743f6872915b636e61b9912b1b96433a3f6cdb90eba4aec1b887ed219e36e495d875d06ee225c8954db9a19e29f452f836b06ee2a64605912a9b633dec2418481035e36be17b80669b4b098441640b98c1a07445c8401b8036064c00c401b8172064c00d4da38f8216526cdc7bf1ba1365680686f904c130a6614875f1ca136467e083589b0b1ba466c4d838c4e10a440c4d7f83622e1a6bec3eb1cc50ee637783b916f60c641878205808e08126bdcbf103fa07d42254d77833203f26b5cd87010535a60e281fe97fb18a45fe4d5f8fa226745d34bdb97b6381c6718d5b8cda020a6acd1451b962a7218ac00f062a36fa6aacfe31a972b2c5d8920487971f341e58cf29a871bd43474d1383620e14243425f9a96350c689825e9a972b2c318802d13b9350e6a18acd1a1a2a726a1cf291b5d34363ea8d0c8a6b14d4158885a88271f542094d419eea1cbc4198e8b0eb6205a69ec7611a492dfe39e8f8d16fd34662148d189a631d4c692c427102d344e01691869a1b26747e681d29a17166418d80d68d431a841128d07829a1f2a5bcc02316f118e63f8863899671fcc7aa4c6f81ba433212dc32304b531360a68c4c81630d9405847db8fb600ea0a2c1970289112e0a6844a987b1fdc61e4c6d86ce31ba06fc30f01bd15de18b8c6c8aeb1ddc659431b8aea3a020a6c5750635037618c814c81070374041413d827a020a09bc1370105050e0a1808281a7034c04140d781ae020a06ac0d5010505260a48082816b02d404140bf817e020a05bc0b701050c6e2bb8082816702cc041414d8636020a05dc0bb0105028605080828037006c0a640ff803603fa00cc019029903f600c80fc9a0b293c5298e6314bd340e53885f114d933f64a08ad499f707bc8604cf596ce1f743668a7899db3f3448c4ce19b6e30ea5dfc815177e473266ecbcb14b5320e56a856315a12fce88e8994933b3f34227899c8897185462644498f9a2e9c225844913392e9e3e68dbd10521dfc13049e193c236040414b8f8c422a924d1d0f115fd25ee5e58b8e92973584641413f827e020a318cbf31b062b2a1a2c419214e2e72160c7d506b20b0448c4315813205ce1cf81b102e6252c4bd410381c60e6404c8631198e2e9c0c683450206268c18a84c1144634e419f4345974e0e64663818d068a040a667c0e323e9322e76e8970984704bc5bf4a3f947e0cba5bcc5cb0b92054c2478b788ec701d403b87629797372c5574a1798460c9a4bbce4307d635a22ebc19d0bad219e66b87e687431ca4894439792ee1bdc3f48a1707420e5c43342058dde0e2c1024bc7948e2a041b38a9e90cf3ce45c985ff2369))) (q (ReplayFast.packedGroup 6 0x27bc58e8a0f01271ca439e873f009622e445487f107c20c146e1890f0cb219fc6e4826f1c064022035c04d0fe20f8418287330caa23f4641804f15f62c84035800f139101ae454891b03ca1b0c2c2832c809f2f7c2b18b03194e158c45c88a90fe20f843ff830506460ebc2e283b3001e108428d8d03130a33dc1b58a4e809b22e45ef87f1060a10946258f8b185a099c026804f0cfa1d74035806d01262bfc00f86550d2a2bea049c42511722f7c027867d0eba024c18285730c7230b40948c4b0bde17ac33e897881272f7c62588b9084a3e2c133804d009e19f43ae806d0bde30b422e809501261efc3e0871d0e421da44d98594812b19f445487f1060a0c8c1d78a1b14221762049c837009901ae22e88a917be0f84182857f13fe398c035801f00db19c43a6406b91522f7c1f087ff1436265c682404f809a1e445ef8c4b1172109461681550a2e0c141f1804b11520f843ff804f11ba2ea4194885703b224c43a087050eba38bc035857f0b06007c50089a280d72f7c0268791060a22e421283e31896145c0258c2d02aa22a402788dd10ae24c43a08f8b0e1a016c484806997be312c45c8425185a055428b87f1060a23f42e285fa809f01341b18365009e3f9c53987d119d5013e0268367132e291c8e88a54809b2f7c62588b9084a30b40aa85171f160c141f1804b11521fc41f0804d0046029442b88531066221c44f886d10e6013c035873300d233dc1b380d12026160c09a80751d1a23f2034c1b900d207a2035cb0313fe3372034cc4b02aa109419183af046635b43938de5047a232403a8753177a04d42e1881a809f2f7c6258517117210946168155060a0f8c02583e10fe222a47c5804d0046214c4368857110e20cc052857f01a20d9c5d481b9000e07a40c0873313ee1324589404d86520cb41b28367004a06e466e88570e662f4a025c8a907c20c140498095072e28844318a39021a286452084250096119c51a88c90e661c9c5de8a2b1462013433580c306520cb41b281d91a86282a025c10d14320e5c51088631472025404988a907c20c14212846711922ef40258a0b0dee01340618c53065101365128e851e7228a2025c42500da01ac034804f0126012c02683e112da0d945158ba903b214ec71792c511a23842520c05d14810436431810d1471284632a86958b8a23f22c9c0c3065a076490886950cd6164a4a9c8a91c55218e50e85b114490e5e5ef8ca70afe22a42f88a2912a642b451c801f0f9e0e5c06180cb140e218c5158c0f250a017a431c8a90772282c4d7896d06c6218c50c43b9932e1ccc5e543978afe007c036806b00d2013c025804d07c20c14194832d06c63e6496181e514160e5c50886710771060633f818097e72fcc6424d998bea25826cbc02d13a5358e2ff801e9abf1f743658af69ab744cc4ca4d019dd22652679c9d314fe0db45a74cc38dca336263fc6ed19b131c61ef826e97e717bc2cf430b8cb60c2c46a4bd3910e07a25d3c7d722fa3afc1ad4b9b8bfe051c3198c7e972b007433c888897171cbc70b4b89854a05c40334b25964a20525c2c73322b12df68438761084e3d3a4c0c4950c422602020d037008218c25bbc6211bcd2d862f886211fe12c965c78aa6963f1f146cb814c95e3030c2cf4a3f83ca0d941f58c85142e258c39f8309060e22ac51f8e76946736dc3e54a0983e6019a19ec0e3067927c69178b8493bb035c2cc49d395ee2c6455a8dcb13e121ee3e89197062e36040a68283111231c443d49d183562eb24c2c39f0362121c24190ef0546019c0b888638132218a444c71d0e421514284487b8bba217a3c6cd9d0f1921c62f880498c42012242fc3cd088a1ef622189948f3343b46ac41cb8f321f3c0e587e08e9303540604223839637a466941cb83962ec411141cb92f6072c3a489d11b962ab20e5c05d16962d143de86e70e4a072a111c2230f33334c3cc805d0f7b3a1c59e47a195da1d1c577479999a601745a547198fa20c5c7b587188f07407c59d47198ae61f448cb8ebd171205242bb85eb146626544e987188e9f2abc5568cc315551d363b2871c8df71bec89e85e70bd6150c4ca46fb828e2e2a1f8c3f1052e259a0e9c7d3095a074a206cd8310b61d6c20646e38b6a292a19ec33f03fa1e642cd833d097e32d219fc415067d183e06880051cb111de3fa87510c4a336a239c66d16c1113e3378d5a882b1f1c5b08cb4872709845f942d58b722a22043c2d514e501761c9860f00ba021c6e587cd181e2f2c62c8cf31bd61054227847308ee2bb43938b3b17621e8223bccff0d7620443a3865d08ee2ec4869447784ea21ea239c44f0f9a01746078e83010e372c8698bca889f021c6e58393155911262fa8852872701740438dcb0f9a1f941cf8c0f08922e9c3358a091f9e0e4a20ac0871b962a92208ce4919b9021e043841116ee1f3402e87e51bd6303c4138dbd1f8e11cc405441180ba021c3e68b77130a303c31a91211b32220c3938aef14b216cc954408780ba1f34607808708922e9c6af866b20223f3c1308476810f01746f58087161e01746f58a570b662bb2043d25700ba33cc37a8087163d05be86d8a6a810f01743e68c0f010e2c44589872714a22b9c58b8bb11735021e043860f00ba33cc35d8deb0f9a303c016885f02de2ba45268af10ad21d1c3938af51d06) (q (ReplayFast.packedGroup 6 0x2d1c39d8857113e20f443787271cc622e4454830506521e4c307441d809e00bc56f8bdf0fe20f840018803005a2c8c2fa8517009626d45a3873b10ae227c41e886f0e4e398c45c88a9060a3c6c1b3860f065a190c164c10d11f900be0278003005e2d1c393802f009e2d0467682c8872f1f4c3bb85c28593013c558802f805e09841f087f117be013c40185ef141a2ffa017c02f1e5a023445483e1060a1fc45ef802f05920ca43bf8fc90f7e1f044018589000600b445c8bdf0fe20f8418288030bde0e5c4d9859516c63472164c32306c60db41b783fd10060b24130843f05da121c0d88a591f9a4962164c5ef18ce283492c402f80061ffc19183af0e4e00bc1b1836d06de29e45578a5b087a06c46898b9709064324179858f083a09844ca8da502ea06ee29f864c805f000c39389b113ee00b459088a91752004e0258bdf0fe20f8440185f505922022001c02d009622a45ef87f107c20c143c888030a2e00bc00987050e621d740dd844111ba2ea41948d4f1012016c4998467000611d44f38e6313bd11d63f8830505922bec2c180c71e0223f2001c7310a2e1fc400189170592160c57d4467805e004c382875d037611042fd83f088830c8c1b1836d07fa0be43798dfb0f521dd44ca84411d590fc65ef83e10fe2200c2f789528593145c02588b90fe20f8418282c9073a23f20ddc02f009e3224558409597de0982017c02d009e0c1401781bb168202540b4876d08cd06ee017876708e900be31a869517be1fc41f088030a2e1e4402588b911520c141b4884f11fa23741948d4f07e234440dd865310a637d4382802f0cc61c343ae83b1076e1084052883913de273c3e9876d0dca38b231ac69517be1fc41f088030a2e00b402588b9060a264c4eb8ad511fa194c37782c915b61c741338635242e0ec231ac30507c21fc445c8bdf0d2a1bbc02588030a2e264c4eb802d15aa23f41648adb072e1ffc67e85ef0c6a18dc91a89b3029a1652164c7f10cca1cc416446ef8ece1db456d802f15b11a56016869513d22b5234acbdf0fe20f844018517005a013c02588b911520c1434a8bab06d2213c46e83291a9e0a5c2c1890510a6277c1ce46958afe190e016804f0c862f7c3f883e11006145c02588b911520c141b4884f11ba353c14b890510a615a44f1839c8c873b0c59145fb986205322ebc77504c217ec3b989950bae1a3a233c467164518e64fd89b516e1170e4148827087e098223ac09502d31f540b44095809e2ac2009c013012a1d720e9cc2f0fd9025602788b90ece11d40e98da5012a0bc4702839b17fd11d6210843f1f1609841338f17104d02563b3926d1b4a44e45f74013809e22a41f083230026076467b85c3168202541b781b114b102561918b4106da0dbc1fe8aad14b210f45c340138026110421f899504c237ec2ac84750c9d004e04a922924da20b43b980130bae1a3c2fdc7bf1055175e0d58cac812b204445487f107c20c1431a82610eea1be4178863f0c86121c1b183290186175c349859f0ca602522ebc02d009e22e43f883e1060a26cc1cb8f2d1681170e33587670e3a25642c2c6f31a55132602789b513f6012c45c8f8b185a09a40958c2288cf2c5459c8569005d0ee60178b38873f1bcc17c838304c90b2645c8da10e1a0b221cec5c51c2a06e487443978e3e1c6c13387bf197e0ec2164cdc9076d052e45487f107c20c141b4884f1a2222ba086c297213e0602007c00f1b2d032e1e285d6812b09d447e409384ce073464a83b0809f003c026c05d13a5003e4548bdf07c20c1402780930652030c00787c11d45003e0268897012a003c1918be921d902560268897001e0d52049c04d112e003c3ff90d506c61f943f488970dea02640b98092809b003c027804d11522f7c3f883e106462b7440187270e6617bc56d8ad7063619ac04a836300be1bd469691d10d1e1f045e381ef13b902561918ba903b21a3c37a8e1c801f0134454800f01962b5c37887e906c62ea40ec80948197013c66a804d001e2b6445487f107c20c1432a88fd019629a44d7836b1c89032e1918997118e2f1c56983290ad2030c79c8ad4801f22a41918897001e0c540498ba903b227b404ac6f11786303a049c3231c7e2992035c0750269013e035804f003e1f3c04a809315fa2fac37386691766052a049c09500d6013c00f88a90e662c0c3758de1001e293c049836b14d90256035804f003e032c39988a9012a0c141f08d5d0dd61bbc66e8eed14f1032e035804f003e22a404a8f9906461fa437586ef0f6502561f0830506c60e741cf8ba90652024c0ec80cb199a2952035c04f003e013445483e1060a2b44035873315ba1bac3f48363065226bc0658a690772292a035c01f0d2e0ebc56b8e1b0cd2335456e872715b60b2471b868e809f01345ef87ff009e33f4653404f80d622a41f080951b82013c1b1839d175207640498ccd0219024e1f0830506522ea419189af1c32146a027c06b012a0f847cc810d0e66373c581804f136227dc049410d97be398c57e4095915202541cf8de11f321bac45e409595f60f841828a531c4a3bb41948a7106c635ba035c8a907c20c14035809515f62c6c0868a531dda2a9c8e88a70821b372c553409580d6013419183af012a2b4457e810d1d262a8a086c8111b2502565ef83e11cc501ae03589a915fe) (ReplayFast.packedGroup 6 0x3842148c06b17be0a5c3f883e11006145c012804b11521ffc1828d0506de16ec6a887dd13be2bec6e98ea484c7330c66c8d710eb9052e2ac8bdf0fe20f8440185ef0f4e152c323410f8ab2152c3d34101829a41e2054c5c51209024e17c8dd1090e06ac4ca804704c501ae454830507c20cb40118cf70216012c45c8bdf0fe2200c28b815d00d619f40548093107a37d443c886f02020dbc47e870d07620edc0c180a5059204d2080c04f15620c1402780a90096042c5ef87f107c2200c28b88a9065a008c035867d02ba024c6fa83b90d2e0ad467b8363021e2b7c0808a5d06d629ec7d88dc4821f000c0278b4f13f6012c0858bdf0fe20f84401851711520c14196802300d619f40ae80931bea20cc05482b519ee22e421283651f1630b45008a7b04d6029459c8fb10de620c43eb86690916375a080c1050006013c5a78bdf0fe20f84401851711520c14196802302ba012c04988511166042c035867d1bea02a467b8379018b013c45c87f1060a23f401d870d1f15024e454830507c20cb45ef87f11006162404940c186460db406083fc812722a418283e1065a1fc445c8bdf05220edc052812907c6060c2108731015201ac401815d056a030c67b8363064603141b6884f06de23f41fe80d10ca621a443981350b82024c060ca9f1afe4962049c093149e2b4417c8d1281271bcc1d780930d1e1a340f784bf01ba030480b803d14b21dac08040c591520c141f0832d0fe222e45ef8291076e02941f1880302ba33dc001804f169e2c1421280c501a221ac459803b06f1031615a806b009e1cc45a0866b060a22e41f18003169e109456f8ab1085622a41f0832d0fe20a441db80a50252060c05480c319ee0d8c025810506d6011c53d839f0de614ac04981ef0d1a098c59c84bf11fa198432f80dd0c720304293803d132902a6454830507c20cb45ef87f1100605742f780c319ee013c02588b90b0602a4062829107c60edc0c185c5026a21dc43680d106de3a2459140c58152160c2af815d0bde145c0618023107a21bc068836f0b322c12035c8a9060a0f841968bdf0fe2200c0ae802319ee01ac2c180a9018a043c06840c597be1fc41f088030a2e000c02588b9060a21a44378873107a1cfc14883e316660edc21685c5026901ae454830507c20cb45ef87f11006057428b802319ee013c02588fd00d60dbc06289fb178a2cba035c7f1060a23f45ef875d0e0a22a41f0832d1006057428b82b5004633dc0858003009e012c45c832300d62cbc4f58b331bea0db4554829107c60ff429583b716520294330865f1076002c43c886f113e052c164ce6301a101ae5ef87f107c2200c0ae85170046012c45c83050e7e243c41e885710f221bc44f860f04de17c403542b582162c4c027810b1e19024e3e287c10f9205340f78093222d042e02588b911522f7c3f883e1060a200c393873b0a2e042c2bf82c90bea0ad467b832d004620f442b886f113e043c30742b5859222e45ef83e1009e000c3c887270fe21cec4018517009617d40128857113e0ad42e28887107a21bc085857f11520c1447e81810466001c67983290c1e125c57b42c9821615fc5ef87f107c2200c28b873b009622a41ce82c9004a11041b6928088830e741648bdf0e661fc41f088030e761c9c45c8440883b19ac908439d875e0c8c5ef804f00061e4439987f107c2200c2f7810b0afe22a41828b23165e47246c285931d11042e5ef804b009e10744da80030f222c14368889910e61fc47b98b4f02160f8440188b911520c14003839d065a160c063806b11fa052c1d9441d82162f7c00187910e661fc439d83e10e4e200c45c82c9083a2c240038441873a055487482b50372394c44e439d804a2f7c39987f107c2200c28b873b0e4e012c45c8305107a215c0868879110e227c47e81e9056a02b41ce441d859200945ef87330fe20f8440185170e761c9c02588b911520c147b986d110ae21cc44c8887056a01ac194836d03d200141cec1b924e501ae5ef87f11ee60f8440188b9060a160c06388fd026a060c03542c997be1fc41f080030ffe1e4440185ef0a2e1cec393804b117222a4182832319ee0cb41b1836d06de008c0ae83fd107a215c429887910de227c3078583018e23f403584210296280c8e38b27156a075406e8d0f1cfe2cf20a5c42b085a3a34355406b9f1630b40358e8c82172f7c3f883e1009e000c3c888030a2e1cec393804b117222a418285c11cc617d45d58b091336277c41e885710a621bc44f8007005e33dc196836f0c1d00be5ef87f107c2200c2fa8517009622e4182839d0591000e02588b911522f7c3f883e10ffe0c140168003005e200c28b841d087e23745d483291a9e0a5c41e885710f221bc44f810b19fa052c39382b5014a119c09a8e63147a110457c446780ea108c11ec23d1f15052e5908e631605042e454830517be000c017841d087e23743f883e11006353c025851717520a5c02d893310a615fc482810b13ee2b74009814b0e81042e5ef87f107c200bc40188a9083a10fc6a7804b060a237428b8ba9052e15fc4828857113e221c41e886f065222e4393860f056a171447e85bd021606045678f7113890ad63f883e1060a0ecc87482b5047911062da841c887f0da4793441d883a2f7c3f883e10006013c4018517136a00b459185f50096)))) (q (q (ReplayFast.packedGroup 6 0xde602689ef19aa27da196c9e30b56277a026c04d13c509961c786f303f60be41328ce30d1e19b486e80d5008d0b7e227859a85931c741419236856b322c62f404d809a0ad44fd404d859201345bd89ce8593270c2d989da809b1a5c4ed85ab13be013488d89e6809b0ad44fd8039006e1aec16489eb183a24a447180350ad216a4310804c85930ad44fd89db0de227dc35d8037006a00e402e89d30e961a7c49488e30b56277c66b89e70ad218842d442b58b62276a09cc28304f6050c09c84fd00cd060e50e8183140e218c2668a3885531f4c12942918c2214da131c7c50949094e6fc8d090ee60e4a09ec13d00cd09163e09079047b03845fc41f783da07da11bc6f317b5080e3b78bd484031bcc63e41ed9f4207b40a641f781c63e840fb907883b70c5c82b41c38faa0c3c7d741838b6628920a5d29103fd042e0d88cc6818b359400d40c19df60b7a056cb512342094a054d2490c66179a049c66b244901d6001836d038501ce041859880df0c3c79e406b93a61602034c1ab0c8a012e3b587ac805f09ec1e94013802617d42f988568027200c1f7873d10ad0016346868f098207bc0fc844b00cd000e0018005009e1602005c4af0b3d00165ef87f1002608cc0058f730009004e0178bdf0fe20f84009880311520c8c6d980a9046d002e0178bdf0fe20f840278013100601ac08588b911520c141d78233000a05546a785f5076643a41b48ad503722b7456889d718fe2b4c0058093196d00165ef80130fe20f84401851700d60a5c012804b11720c1441e810d10f223f4034842d084a275c1018075000a1c3a034cbdf0fe20f84401806b11723e2c61681b90b8a01d2017cbdf009e004c3f883e11006145c0358297004a042c02588b9060a27ec56f84251f1630b40dc815510ae20f44198931120e00bc47e8e1f00d100be14b867f0e1a1d02009c04f021601bc4fd807300d6009402588b917be1fc41f08803052e145c05680c11f1606e401781e51bea1c34035802517be1fc41f088030a2e0a5c0258833060a004c47e8e1f120900be5ef87f107c2200c28b806b052e00940258853009e27ec182810d005e01d447e40c180d600945ef87f107c2200c28b8297009601cc03780ad107a22d4437804f020a11744548305007604341bc832911fa160c10040ad917222a43f883e10ffe0c1419183af029e05546a783b306c606c4210840280df01cc22e88b911522f7c3f883e1060a0c8c401814b00de05546a780a907660ff421082f91a26030203ac06b17be0a5c3f883e11006145c025802510ae227c4298885107a21e445c830503d21ca413780ad026a01d40c1823c80df01ac0128bdf0fe20f844018517052e012c41e88791066052c03988b9060a0c8c0d880a9021a031447e83fd170e10847c58c2d037202b42e28905026a01bc70f414b97be1fc41f088030a2e01ac012810b00960c144fb80070406052c2bf8f73021a452447e414b82162c844fb804f075e000c191913b17be1fc41f088030a2e01ac14b8025009622e44548305160624140aa90e9162606e40058b2d1b0a024e2c98f3880170a5c01288b90fe21ca433f826f11fa227c2b6856b001501ce085804f00e62d1c4fb8a5b000e080c2dd8bdf0fe20f84401851700d60a5c012804b11520c141b78d51120901ce035810b009e012c3f883e1060a01cc0ed809314ba07640f28b2f11520dac4238d5102961cbc122414b83ca07844fd80251c762c544c48df48127013c0ed8073029629ec55883830125091661b8b4083b701cc0a588a917be1fc41f088030152076c11bcd4f0189076e191836324b2024c1fe40c58fe20c14025806b004a2f7c1f088030a2e043447e855f052e22a41948583120a080c1f889de815301ac5ef82970fe20f844018517004a042c02588b911520c1490987db06da30b41948d4f1bea03142c180a880e701ac012810b009622a45ef87f107c20c1435d81db1006145c14b807324261f6c1b68d4f0fba37d44a8823680e7013c03989c31486080c63f8a52840701ac5ef82970fe20f844018517004a012c017844880e701ac5ef82970fe20f844018517004a012c454830506de16ec6a882b5120a214c039802e83b7052c0358025009e012c45c87f107c20c144fd8a5d04062c8c0ed8a7b0de61bb45978b3903ce077c619865511fa1cf470a8dc9113a1ca413741db809e01ac1018b230d76012c45487f107c20c140f2836b165e354442386e504c62bcc59c85150086144c28781db09a218943af886111b613920edc04f00d6080c454830507c2079459787f11646012c1b58d51108e098c0ec872f168219ac34989b303c200944fd81db0dca2ce46198839113a22e4137812f106a2bcc02186bb1d56382431c8f8b05520aac3b08267132a091438f81ab111e1e7c5de881f0c3e193a101ccc318fe080c597426393f600940f28e3b165e1b946198b38829715640a58291009e27ec293808b00d60094085804b17be1fc41f088030a2e0a5c1318b230bea374c2648b411bea1dac0f287ad05f229ea148c6bb0a4e01ac012810b009e012c5ef87f107c2200c28b829704c60a442bf82b51386294c00985f51bea214c0f2802e856b01ac5ef82970fe20f8440185170d760094027804b11520c141b78d510fba24144aa8ea5124e10b401d8dd30856043483489c70dda) (q (ReplayFast.packedGroup 6 0x1b660b288a4817b1b640f280bc90370fac1978967064e030c34187b5095e2fca404c4a11b490b2633c82c88ea31eb42ac855b13a226521c3cbf513290316007838717ee10c40628f528bbf43fc68344ed8ea20cc2102c4ed0bbe08123f4c9591a991f7e335887a8fa32a9c5748b0b0b663a9a08fc3211116084207ac1a901ea047a3e7c669123e1a3a3e6cce5098224ba3d9c53501650cb61c081fd1e460cea18cc31906590e661cc833c8f3f05342ce4793861e288a1a1c39506850cf6071833d205a0532135c26b08e907b63e481ec8eff1f5c0a6822504c50cfe071839503f60cfa3adc7c10eb605323bac00f181d1da657386cf161d1d9e5318a870dc22a523adc219193d171e2e387aa8e9f1f5c358474d92424502226c44d14591cd610b91768e2b07ec460470f81ca113c8288066869b1f141a6814c8e1b03743e546f98d9a29aa37bc0e102ed1bbe33c87208d2b072c34a46d38cda19bc06a46578fae195a355c3170d562652368cf2322791aae22283f68d2b2f8c5a046658ae612fc67090e28cc70a0c8a8464f8af605242f546458e621cbc059427984f2019a321c393064118e65458569151918d64968a508c1f0c5405945d995a62b3c2d58ad08b8b10445894183930241da009c183002516ee0c18638821b060c0864593830637d22c7c183171500ce01981831c6910360198183081916260c18033147d0f2e0198183079514d60c180330a69160e0198183118916060c1803316fd157e019818316f114fe0c1803312ed14ee01981831a8114de0c187348a4f060c5c64029830600cc01444e9830600cc71d44cf8066060c26744e5830600cc4ec44b78066060c25b44d18066060c48a402b830600aa266c033030648ea264c1831c25129601981831205125e019818321e9122e01981831d1511d601981831b91119e0c180331c85112e0198be4889300cc0c1875a8883060c01984e8885700cc0c18c80880700cc0c18db487e300cc70a43e3806638ca0eec0330306077204bc033012d0326019818301910ee60c189f8876f060c474439f830600cc6e9439d830624121c9c03310710e3e0198830866300cc0c18b6e864300cc0c18714862b060c019885a844300cc0c1883e82e700cc0c1885480f700cc0c1807a82d7060c41e41658306215a02dc18300b504860c188528207060c42840b3830620ca054c1831c11003e3e8800f15663ca43e88aa50f9a274c55386210152356476b800f156602bc557874b0f9e04844b889251542134c3638c930b561d3c5548c6b154502a63e8800f1d062aca007c1030fa202cc540800f155e0e4c5528ed70f9a274c3df8aa102ca1a343478005098212fc4ac8a650d9e02a455687551982248c0278d5902d61ea41508245165505ae3df868d098212fc054868f0f9a1f3c3e187c10a4205cc81d8bf90b3243ec0b5833082e71f343e887cf0f860a941508945079a10cc6dc40a98f9e1f043df88890e3a358c3b580a9078e252a0b2c7d11542040c0078aaf07261efc3ae816502e60884411806682e73b5c3e88aa90d820e4c0078aaf0eba2a9426980b315021f344e987eb0e8a1dac60f8923124e000c4b9838f1ab105963e687c30f821efc03180610c2a27942cc84c51e0e05c40b2816b003a07545b49035079e0cc40ce864a82071f440598a81001e2abc1c98aa50f9a274c37b86f119ae2994554875d15422a9c3108b2b062a2a7c5fd8d5902061f443e781730ed5040e3df90e1203a40ec6d140b38fa20e4c1908c34801f0e4c3ff87d1154a1efc3c890d51542003c5408d4902062caa007c3930fa21f344e98ed70ffe1e4486a874b0fd61f3c3e0839d154e358c79c8b9319ae0c6c260800f102a187c2f38c770165003e3e887ff1dae1e4486a8393154a2a841ce8aa71726130479c87cf1ac61b1c26987c30f821efc4b8896f124a003c3a78d59083a2e24785439d87261f443e689d3154a3b5c3ff879121aa2a8436384d30fd61f3c3df85c10c4215a462f85b312e225bc523892511ee013c122874f1ab20194917827b09ce22242e485ef06350e4e3e88aa10fa230221c7cb9b16490de63678c3e8663202c31e864a82e70264057805d0e8a1efc045852103520de419887df02e6192c6b19037071e14ec346895913661c821c7c05d13a62aa45528aa10e8a2aac649892712e62c920b9c7d9013205cc0d489d30f86187c319819d0336065c81b811f126a169440f8971115624945528aa1149217646498aa8866306a409283310fd10de60d4839924e20494198c79f1bb901160228e0f14e50cb61ae8d7706b106460c8859484831f543b38fcd133a36920c8c191098904de2d98cdc82431fdc08d404d964217c45814039807229bc4e28b12807316b43ee8a6d0dbe2c0a01bc1b1196a1f0c1c880390b8604844058331006d00e63e1888310b900de3e18883091237cc241403581b604dc0bb403393b600cc4fd85b113c500ce4ed89e3009a27bc3e7803700660cb41bc85b3138636fc1c78c6113ae271c16e8035111e32a4120836503b2272c66789ce806b278c2d989c3065a01344f787cf00ba280c01a862113ce273c1c68866806b23c45de837900ba280c4f185b3138601344f787cf1b7e275c01a8039194238342d489f31ab2157c3389197139d0e3e1968379009a27bc35d86d30dc227ac4e386690009) (ReplayFast.packedGroup 6 0x16e633083928b130c748ad4555974a183229cc05f14c514a60cd928e80e7053403940f581ae03d228dc6cb198112ee65a89e0896f195460e82bb023d078e2f981e289532a845d0800f18b22a046df8a9f0fc202bc00286eb17961b9c77544958ffe02ba23cc30f19950f2e1be822a81731b94717876d0fa602e21c6d0390f5d078e3f7890103c50e2e3cb83cb02fb118c0be846a836f1cec34d8121036e394a1a8c3ef08f10d060d2846a84df17d42f98c5f0e9625c44b7892511723f6c105873b016611d444c838f061a376c400826e864b1b4c86e400b80160c9459c400b84660c8c22e905d001622a41a8400b8466417459481e506ca17bc0558341129e2cec48d800b15fe203c1eb896720bd002e40683d712ce0cbc005868286830d94055894f1152246c0f285ef13520fac39f832712ce0cbc18383090d06030c0ae84b7095e167c57f432588ba001600280ae84471f0c2e1413785ee2eb2075c6d30d1d013e1bd855b0ab237446d8404d85f2443200fc01f000a2b3c51b8dcc803f2a7c002c0eb155603ac002804d00ba274c00f83250fa204dc6ac89d5009e25bc51741919156119a09bc01f000a013419280eb16520c8c3ff873303222cda075c04d000a007c02e89d30646003c3ff813704461f941b180eb064a0d046ac819183221f1443d4191801e0c5c6c083251b96465c0c8861120763d2c13d859b1d6a0f541e9844505461dac50943418fa21094027830512de3834742849514de267c0f2853e81d7007c41c87d1001e1f941b18137000a03ac02e89d307d61fac5548a6513162a8455289f50caa1cfc5be81e50c42339c39e8341189617d40598315096a10a44b8853f123a24e41848e9f071d088e00287ff21aa001409b87ff20ee116437e8b7b0b6603a209bc01f044601744e9804d000a003c3ff845920ee43541c587e70d760c943e88183071a12a462f813689530c5c3e8856909a60c8c00787ff12e223d449285a90b6603bc66e8c9d10f61d2c763438d8fd635645df804f12dd0c962ff8b931e7215cc38c92448447003c41b404d8eba001600f804d04461bd43358004844701348e88775155e0134119800f1a5a1c9c583404d803e1dd41f5805d13a61fac19187ff009a0c9402f8d5901921f443ef8223071a1c9c4d68a7706ca0b74364873b0e7212a44b7897312ea2f7c47b893d109214e43ce8ba31c8217d4214842702d6048496288791102189429481a512e222ac492820b07e2173c8268132895326dc588438d8eea1712192c04d003e1dd402e89d306461ffc59b8a750246356406487df207d048e0278616809b007c3ba805d13a6017c6ac804d0193003c2ff8b930ae6199418d8fad0291013602e89d3003e1dd41f587d1009a17bc5c78f5e809b274c02f8d590646003c3ff831b1b6e2abc3938aad0cd6341c1418b950e3a17744a2401f8082007c19280c91546010425d805d0646003c2aa86f1009a47e404c87270a360c5c580838d187619ac6588123093e12a44f8455596f6146e02091c2897701048e88aa2819301043ff8d270192231c55140c98082017457e801f15f60c942f985f513a62bfc56883eb13361fac1918a6d0a362e0c1b28b7d0e7e2b940b580b310de12d44b888ab01923eaa25acd830f360c521a0c3650caa258c4ae891d115624945de8e9f064e30a46c184e4864b01744e9804115fe007c57d8ad107d6266c3f583230ffe312c4b1895d123a24945de8d830f360c9433e8d2715ca1b041a088c714da146c1b28a1707573a7c272434180822a8a192c04115fa01744e98c4b12ba2ef457f801f15f6003c6078b0318be2be216ac3ab0f09035633a867301aa1a92117c281220d031603289468083003c0208c59134d02c60d480f9024901062bf80b1068212ec25a83250fa217c42b1822f05aa231c1a080c512c623bc455884303ca01045268c6d112e2852020c8510ffe15fc02e80410db616e42c48dcc818b1f442f8805d13a6329c6258e631ab20f5c0628a14896b0d044294325864a08be11783419b960b5600782d51b7e18d2117c0b1045d0c962bf89be85ab003c2aa83410aaa2a0405887ff0afe01740208cd5132e007c0758aab15521f4432a85630be20b544018aa112c612d4192455586aa02c677c855500ba216c37386f50de21aec42a87d10ffe15fc02089d3001e20fc6ac831710ba337442b838d112e17446be895d177a02c45738c5f1bc502c66be8965127a258c49285f10b5629bc58780b105ba1d2c210879d06b2138462145d18ba22b3a42ec105134d216e5bd89a690af29448df8a4c90ab003c2bf801f0dce1f82429d063151516be25285af133d08be2bf8b8512f508b6116822f059e43fa428c027004616323ccc0a502a604ca09ac13510ea0cc216ac3eb153d02be41d80af17620b548188a8685ab1e6481882d5148902be428883b17623564429885500ba274c057800f235e017a42ac7990c6b28ec31a48538f32470a428ce83107520fe48689d28f33003c6e5805d015e2f3462c89d31d061e620a1c143079d20f66c182bd0661198e10b86628aa706940b98880897312e4341405b8aa6016c475483ba242372c5594839801e388a41ace0712851ae616386b8838b0714115483396b200e2189c3131ec920c639c81029053059c00d400b8186002a05ec36d0179209e1c4901706b9))) (q (ReplayFast.packedGroup 6 0x6433283cc80330c5c01684470032006c1658106823319b424f869280370fdc1438061003500662238317005a046413e8018823343dc0644019862e00b4223866f0faa09dc00c81190326050c1e74119862e00b4223831f1f4600641bf80fc80330984633904504ee0c5c0168447063e3e8c0b780f9023200644ca416f8faa094c1308c67208a05bc3c480fc82df001418b802d088e0c7c7d183ad003a1e0426d89cc81f7001447240c9879a1e5c1ea4019819205d407d8019182d050e65e903b0ee902be05782d7005a440a09cd03b0635048e6db814281ab04e438e40af800a02bc30b87ef1e3902d6130882e815f00b431880b501aa052414186790e3a02d4016863101aa05246db8147028202bc67785e30cf2442c73e8067132a4adc6ce40d5816a02bc0ea40b5816a00b43188db701aa0f4c624827b0af6358437d40d5805a03543f5806a81ab001406a802d0c6236dc5a681cf15c2048c1ba836914be2a645598183039215ec3a44123805a073c06a863102de0ffc791840109fe0b2409141cf81aa00b431883f920e613fc5ce812283930014016863101aa060c5a6901708f9060e5ce84190a0a3b9a0b7c0d5005a18c46db816f000a2d3479c916e82df001454c8b4d07ae1ed4061893504720eec38e86710cd6114459d40d5805a18c46db80d50a0a1c4c38b83d51f9e26545cd8005005a11b43f591ce81ab00b431880d50bda33bc2bd40d5805a18c46db80d5068a048e6b0864e81ab09ec4c182d10e421f1410085ec816b00b431885070af217ac6b08677245d02be01686310bb602d40a486770e3600b431880b5029219dc2ed8147039e00b431880b5029219dc2ed81410a9202ba05ac5db005a33bc31840af92b6148c9178066810f0a042218348800b001444b84a880bb000c9494041805a185a00fc7c701a9003e3348c8c800b02bc020800515f220342544005800a302c2544005815e001466a801f001e2a1c3f28a8b0b662702002c087016a021c002816f015e1ffc007856720ed00160438005001e048c2b3832d000a356405787ff00ba274c00780870246159c489811107b611640c185b3056607dc07187c9061e16642f78f5e8247021c091816f853a08142544123810e02d68e884a8810f02bc02e89d3000a3564007808704ae048c02f816f1ada14e43b38727152619ac13785731e7217fc20e831b0f96072405a426f85ba261c02e89d3000a356405783db084a1fc430b86390c423a144ba884908c60d8c7cc8e6904de2a420b7c12304ae021c0b78347082105be1cc816e868f0e6402e89d3000a356405783db084a1fc400782dd0952309c35d86e719ae185c31085691d0a25d4424846306e225fc52b874b04df09bc6284123868e001402e89d31ada29bc0028d59015e095c02e89d302462a2a1a3c0051ab202bc12b83db00ba274c2128087001e0e642548c2714de2c4c52886e705ba0dc458784630e9637ba12bcacf010e01744e98ad3000a356470e839924a9021e0578feb0b8a021c0028d59015e01744e983470c2e348c1ed84251d0a25d4399884904ad0d1e002832d8ae63ce42ff92451725021e043832d15b9021e0578fe9015e1ffc04380af06e212a46e58ee4865b33741b88a78853b02bc3ff801f1fe9071e0e3829c83771da453740c98a9606ea002c4a9092a001406485ff0e310326002832d000a032424a432d9e521d7441d417582ea107a002c05d00090c7e0e686651a7d08166308204800b001405741cb8cf2162206dc3171995001630b80051052125444b87ff19aa201c4e9800f0dce19a47cc8f6f1f061dfc18f81cb191a08941a3868d097e036c2cc85ef065a2b7454a8b771625036e75a80db0d1e256425e83d0865b453c393911316ee2c42002c495112e1ffc007801f000a303c19687df22250cb624a91d1001e0c5c1c08c270d0a0cb481d8c4d03ea1dd419d432d862e01941964005912e007c0028c0b151d001633e8005105312545e7875c800b20a444b80051816372c92e4829912e302c542801f19aa3eda24ac4951076010457c880d9b964702355c08b01121aaa3f3c0bb06c11f860118025065d18d66ac8ac888c3274c5a743e39e1e1c8438e81950a8a217a0adc1e5017a0c9c0ad8536876b0ee41848634851b10941f1846110ea040c14683b48da719bc33487bf0da6405c1bf88348fa30c241c947af8cee1c6a09cc1390e351e7e1bd830f06b11e5e0b380188dfb1d2c4a68bbd12aa249c93386fc8f0b268471747759e46130434981f506721e7a37ec74b17fa134c61f86f58d3e198408f46f186fe0cf2080c31302011bae39e839c8c2f1f4430b8b228d4b0bbc3d4466590520f5231ac56d11f9183e1c28317174d146603280632076192428c8bf919de0532100c19d0a96265209ec2f9040104e6140827b0272265427c8ff3027910ce2198bec8b871ce430744ad8e7a040a204c7d3095a220c20485c284471f4c11184ad110610263c08994856f05641ce42ab81c607dc3e4907908120d0a11dc1b10522331c7bd8bd90131061632a8c290b0104d61ec8305119a232c45588b906520ec48ca82b7030a02940a9813482f70f64182836912e225bc4ba88ab12a222e4424884f06521f741d8919508ca0a4c231823b02ae0aac0bd80a51809185e57485b1161518363ce82970a26040a2e8c8a105c1) (q (ReplayFast.packedGroup 6 0xa74163832d050e09ac05a86f104ee045c0248461002e113431a8417105a000c144876d12460d1412086cf198109ae3a2812b000a1184226882c82571f5c04091a70e45043e389827d021e40ec17b81430f121c4c13e810f0c26006c14e81430c2a18443a68277065a0b1c397903b05ee0a2c2ff87f9182a108421e84311ba2118431a84391aea1c6400183e1060a090435d86f3124604ac32e826b068a1a6410590eb11ae189c2b884ce821f043c50680b488ab1804302806688a7011c22a8066887315643b790050f4e1b9400d440f847602d2087c143021e006c207880f0c32190431f900505ee152c6e88484881f31d4207410f821e1bcc04c8453028610e43cb4453853a050c14385ab04fa114c4ca85590a96058481d85979af202d2229c0b5070a02c2087c143021e37442298597132a1e5e17887899a2602d231bc379050d165e04580890c6e14846dc82870b0a0bdc14e85ab016a09f4122859688a719a43f687d7019606ac0cd8bdd08a61e240a5c14b0d1d1e2610f80108a8b15642a291eb0a591e0617882cf0f590b2e17882cb0f591dc631990008ed31564317864c8ecf051c31983cf0f92179a3acc51f13291d5e13e87138e260a723a4c1b10c051c6607d875d065a30543a280050dca1fb43d487a702f20bdc2ad844900ce053c322470b8de60be40d58c7d1759128e13e83b38b560a721d8c0a50b1909a62518ece825f187c2f3412b917625c41d983b1025e04ac38582690166207c31283148e2f09f4389c5ab050d1c2633486e51af638ba383c5b305391c0e17b82f12076019c13081af0c95074e37281d28e0300f41b0451d883a179c28e891085df1ba43348771043a0bbc35987ab08d21a3237fc6f318c50f4637987b11b721ea416882cb07a20f340a087c718f6178a37dc6690dd2359a373c57324611b4e2458ea88d4305242f5469b88e6020a342c473029119b6469870886d70dac137426b8fe6207c7fb896f0ade22e41d9826b07610ea62f291f70bd503de13b836307520d1c07b83448ccb02d4331c6f123b90d7e1af88cf14f10d76331844d0f0205a205dc0bb06b9007e33a8673061e0dfc80b8f8f003d198e3e988ad10550ab632e82ad0eb10d4e32e875717710a2637982f5078e1ea414481f906a50a2616582888c9f17c42b187e28c7b2a2c80a82768aab30442aa401f8cd2007a31cc7d70cea08946c845138a261e7230bc1450eb90c762b985ff0bc90b960f7831c8183030417240138fde004a160c37b058100061838000853710c414d40d5a1fe03522c4c66d0b1117062e0863c8afb17042be45098b8214222f5c5eb0c2d17962f286168bcf179c30b41498292185a09fc13f0c2d140628086168c0f181c30b460b8c16185a2edc5db0c2d04ee09d86168283050430b4147828e185a27dc4fb0c2d18ce31986168c5f18bc30b46058c0a185a300c6010c2d17fe2ff86168a0b141430b44f789ee185a283c5070c2d13fe27f86168af715ec30b45738ae6185a318c7ff015e200a293c7ff015e32120dbc025036d0b0618782c080030004293460f8fea20f2306c0250c19182600e87ce85fb022417e440d8fe6103214dc385053512d63fa84b4806f0c3c01b45ed8fae1a822cbc3850b2d0276057809c8bd338040a145e38de618222e2c0dd104d16ee3fa8d8289d30094274458b88723fea2c4ccb50da50c7618e86628af33744307423b872208ea086c0250219098e3e082628acf0c5c42f454986f6371a29cc7d71ff1148e37488fa82c71aec0b140e78ce2039a0c0c297030112a60a2806a894f1c1c19644959dea0b1a23ecd9f08c111be5ab827c88db2d7413b4469893644020c7c18f08dd0ff61fe834488a32e9407b44438bd2185a20ec5ed0c2d03de376821f0fae37b48688c19094e1f1c07b436995320b1c1b48ae088231b1434d44018fee2062002c0051d210fde0028e3887a700142dd43c5800a2f821e1c00517310b3600282cc8777001486343ad800a462208bc005022d0ea60028b5a874f001488243a5800a447a1ccc00524350e060028c6e86e300148e44349800a3ec21a3c0051e3500ee002803a868b001453d4335800a2b7a196c00516810c7e00283a685af00141d242d5800a0ea2164c005168d0b1e0028b4c853b00145794287800a2c5213ec005160909de0028a9684df001452e4257800a1f62128c0050e0109060028b38844f00145974205800a1c0a100c0050dfd07560028b52839f0534041807317ce166a0e4cf5908d1064e0028b4d15962cc42c58a7c83070b5435741759bee26320b7c00524ca2ce20a2c2410191050e0028ab0820f1f74001894e8193001494140bf800a22fc55840b5800a2ffa016c0190faa094c6dd401b800a44aa00cc447062e1f5400c8361003634fc4af8c17058e071c016822b0cd23e7c349849f017d00b60028019062e111c3ea80c906b5006e18b84470faa00641b0801b039a0b1c1e183f680370064016801b0faa0c5c22383610d4e089c05a401b800a006400d8317088e1f5401682510e0100b60028317088e1f5400c835b005a03261c48bfe805b006c18b844707aa1f5400c8361005a03240a2904a81930c5c22387d500320d6c2298669020e1a3a016c447062e1f54016808b011a032411587810cd20f148224107866a1fa200dc7d504a500662238317005a) (ReplayFast.packedGroup 6 0x19a412c82550587480c2f242b585e60fe413d928881a719ac0d882310866034c1fc922a81a706c422a829f09fe41cc0698066853f497c67789950af618cc2f242318a0a03b4677823084ff01e431641239dd219c487f871b0a0a141c27f8433132a41cc091426d8ea613b2124c6710ef20922135c71b203a13fc03342598ae6430c631819c81cf265413f80e681a7050462481770af6034c28385ea84ab318c2bd424b8c4215a426982b48493141438d423188aa15ec0f5c50503a318bc2f241cd87f20fec5fc41c7828217aa0e2c6c90d8a0d120c7c28706de2942095c0af058e2cec5a48369180d0016002812981f602ee16380358e262ec413e4017874619a45b286e90a7900160a18017006a02ec094812b0e2609f400284610f0e0982002c28704820a7430f832d0cba001469b8971124a0de466083450d76318c86181a682d325c449281c4825700d41968143021e005c05d8129100a0b1c39787310256063c31a81c702d211820e3c287065a090432e8335000a21044b8896f124a000c13b8d29068a07161bc829c831f0a1c402832d048219740168461000a0a740c789b712e224942d58c3f038a09f20c7c5e509461654323855919f104ae1438805048204ac31a802d08c200140c784d30539063e31a83d7050e0b1c0578335065a063c35d81c504fa21c42f285e702ce071c0ce866f039a019c20f8bd10189073603282a31aea142a0e3c4fb093a494403341c58d76430c14e86cf068a318c0d3c9dd016906760a485e6831f18d432e8c150d3247bc4918927124a109c214892b12e63abc4db826b066217942f3827d1136139c0b3871104da06d40a484fb1a7211ca095c805075e105c095827d031b3d0c05a41698faa20ac0b48773089904ae40283af082e0a1c057832d048219742b0818d17a2101c1a28461053a1b3c00284d3025639ca0c6c30f0f7e19bc2c4864b2126063c044818d18e60f2c6cd412b84820cd45e88407068a11843678005084a345a094c2590035032e2d9826e8177005c402801b021e005c0a18081065a2014163872f0e6200d423080050f921f043e282410252032c2ac812b0d761a3c3468db90542127c960824903de095405d412b8ab2020423087f30cba191c30f8815050e25c40f5829c8197050c04084610f921f043e2803504820cb409580ca8253020423081290481062e16182d10f5104ae30f8995033a066c1ad83610412445435d868f04960712065c0350286020423080050482005c087832d100a0b1c398872f019604a6094829d0fe6197419a8c15050e04ac493892512e626dc757857304d609f2095c7c90f821f1461f83790d760d14347868d03a207bc24f87e68253020423087f308420b0c16888170f5225c414e86bb124a104a065c081100a0b1c2308005065a1fcc3e282410cba265414e80cb08420eec40b863512e225bc001892504ee2f4431b83448197020423080050f921f041208335065a032c35d86f3025208241158c8f039a249c4b988410c6a0f540c5864a825331cc32540cb8f921f043e28db90d1e1a3415082fb093e09240f7870081031f04609829e806b096400d8529006a01940f980cb029a020424f84c28197096400d8143019619a42b880808197096400d85290cd21b940a1810f0a96022c16387d70e461db423080cb04fa04a426c86328253050c087801704b2006c37285290cd2152c01a922503f20b1c1188089038e022c0408cf9019609f41a28277068e07642b385e508f618d2065c6690fae430c38640358a52050c0878259003619a4372854b0462005c04080cb00fe1dfc0338571034e325c01a40cb84b2006c0a1810f0cd21b94294854b02561db4040812908c21f5c00b86130f9218643568c7308d2032c324461984fa050c0878259003619a437285290a96022c1638c9709b215ea309c14304b2006c33486e50a5202043eb857116ca1ad463c8d688ae31f5c24d870c8253050c0878259003619a437285290a96156c03381a702561db4230808b04620b1c3eb8017050e182401a827d0c9604a43194035a18600d2095c6690dca152c045812a8a972e947668539132a156465c87aa8a530964717801a8a43000c91f44d982520a1a118c259003608c471744698fae11a4356852906c108c612c801b0286043c152823109b20202118c143021e096400d8287054a133c13e82c7011602240e3823118f207d41ae857b08c204a62f881288463022c20b841f062e0eec11844d98dca19a43eb8ba51d9a1c8c29c91a709b241f2267c6e5087319a43eb90c30efe1c3212cc805002f005c3098756802f005c2ac810f0286006c12c808d0ede19a437286570f56171c17d42598286043c10a801b08c2001412c441399820a1a15ec37f24290966163846104b21d5a135c96312e21b4a12cc5ef066a17fc14389b712de2f7c62580b50de209da10ac4130285005e00b863f0eae17fc309903b00360a74135821504b2098210ac2870c3e08542e0426b8dca498c717421588c20cb412080050a4234dc3d389710d760852094c32d0ff209f40878335028604a41634017802e1d5a094c561182a18847f88635077610e413b826b07ae0fbc32282bd12de23dc2e5812919910af615e840c84d71884024826b1ce910e631083eb18960124135c66d12b9005e2f7810f028617fc309903b0036))))) (q (q (q (ReplayFast.packedGroup 6 0x11c424a87dd129e246c57a8e9f15c222a44dc83f3013e2d0c341872b095e167c061832b061200a2091c035224102ae0f08009201e081c05583f30bfe15cc109894f0006048c5634213859a1f72103c1cb015507861f98009201e078401a8a73166215cc2ff804500ea2b04091c1230eb90786004900f03c200d41f980090bfe15cc5a4913b0e522cfc091c1231dd21dec31986b483c30fcc2ff80450fba253c2fe800307e615cc3ae86710eca1c6c0918f0714ce136c2ce8cff0c25002619b8035001202f65a88b4b09521d72004c1e10fba0b3405e80090eba14ac06441e1817a0024807894f12a2000c0f0820713622b1c56e846708422abc68d83891819081e3b78b5483c302f4004823503971bb43ae87651a5502f6004900f015600d405e81538dae2bd205ec03515c22d2434b87dd129a2ef42dd8153017a055c58b40bd8a2e02f20abc94d0ad21884659842a82a700d43968b430a562aca05ec03512ae21244a68bbd15c22d2411982af07d205642328f931566109c450852b081a2d0a055c03516921144559400980120cda012c05503c20b6c6fe832f08d60c240d2904101a1002680783f3001211f401a8b5114fe02ac4a78bdf123622a40f2802500af206c5714025815e00d45a88a7f0156253c3948b450ce22d2c3b2871b09ce2f7c39e873f137a354c0b288a512aa21140f2857f08ba3c4c57b8001815e02ac4a7891b17be1cf439f8d5302d621e409088f7115201d40f28e9f0086186400080bd064e0fc44008dfe8013403c1f9857f0426015c02280af0e7a1cfc34b87dd129e25344ab895112362f7c45488f700062ef44248d53004a059408180b3114a21fc439800907d6119c2dd84270662189466d853102a63e4c0d288470266173c2b48a6e82a702bc0f28cab064e1e643dd85ce801302bc39f873d0fba253c5ef8d53024223640b288a5111a25345de8955108a22a448d800914d1015e01a8213201e0fcc2bf89b91692125453e847115c21f740c9894f12aa255c1d7891b115223dc422884900ae029c01a81531565015e05780570a2a145c28786831e821edc32d86591bfe173443b80a50725054e01a87d715c229f424a828b0e5a3d6476082071686108410481cb0ce21d944c88d450701029e01a80af0fba25345de85bb12ae21244a788f71152246c4dc823f055e0fa46888cab064e1a0c053815302ae1eec183850108ca172c24784270c4a190a157c035015e16ec4dc84c901661124692840c847f00d44dc815f08d1084e807869707e615fc22e80450fba253c48d88a9004a17f404880af0e7e1f744a78bdf1aa61cf40b288a502422364446894d177a255442288a9123600260f282af05c608fc10980090002196c64884b88bfb00d48bd415f82ba057c197446988d217f2282c1af0a091dce06b859e8edf14ac3ae476d870a06c46628769016226523a4c2f113290b4616882268d5302bc35440798cc225ac108405b815e01e477d805a8e4700d44494185815e06121f9d1dd0ead033605783f30bf2033476c4493815e1d847c04403976a323c75482b907710e3e057890f1f1a2f7c39f873d000623dc3108d531d0a02cc2c08403071e124c0c34719815e0fcc4b0815d04710e1e01a91d684370be41c1870121821dac10d838689b709241fc84db01ba32642bd8cca8a0b0fec282445185f20e0c3808450803700d400d4713828e1dc44c18454815f00d405746518e921942388ce2109911c060d5843b090d14162198484892331546898490827f12fc09f43798cd60de428280ec8df737445d346d383be2e02364c50708391ad61ac85e7028e26522dcc62115cd046661985b911f902de70381fb023202da356c66b0eee15d431d81758e3a1ae40ba40278e3a1c6c4ac91db1c6100960138023004a3d044c3468d86e61e52062c201018919d6317878e8c9b193483285e68cdb051c31985e68c6f419c31b85d8815302a4208463786e6300a2e2c43f22e914de0d28f84837f1efc33b85c480b7144c02d415b96be253c454831502b6047c29b81be806b18dc01a46458aee265212fc6331329016e02d879c8067219412f80328c832ca43828c571322087c102425f9c1a097a31bcbb123b918b65808b031db62be20cec57b033917b633587770e3a15d43e984ed1bee1ba44c689590d7211cc06e85ec86c30c5c87b83608c330c1c3e84475860a0fc423a889d18e2048229bc3e90a6d0d9631e836301920d941a48fa28c27030c05e45db89fe17ac209c413028e1daa0ebc21707123e543df81d684331bb410c86b28b670d7c8c645ab8cd248c22d0c445033d14f629e8e850fea2f0458745718ae63c242f245298ae605c40b385290b3914f65a58e85162514a62f58e270bcd142e2858aa48a031ed43dd85cc83a314040e8450b8c423632276c5750eee060a24ec7c1093913660fb80b4893b05340f68319842e0c62148c1b10521122621881b11a26168414882f70d6e3d8223dc225063111a60b5890686b314142f240fd803a36dc21887d7044a0d641b0838501f901a630084551ef60bdc0348488889b13fc390441583f610543e6441387f243fc0a443f98a0e1eba1e5c67519a10e8e405875081cf092427f90350bd617940cb80e686f309ec91784330bb60b9a179c50508650b4639982c8858f1bec81d423d8eb6166437d823c84b3) (q (ReplayFast.packedGroup 6 0x253c32a8569121e23f430c84d517760aec10840a7815e1afc3ee894d177a253c3c88233014e15cc2ff80ad150a000c3948ab715b619b420985e70bd6187c3178507103226546db822e815b02bc35f87dd129a2ef44aa892709261cf439f8957109202b40bf84291efa1b640e440ad815e1afc32a8c290926061403d83ef114a448c4b040a7815e1afc3ee894d177a255449386551852124c4a7873d0e7e23c404f8a85014e2b4a003c00b0bfa002459e80ad129e001a056c00915222b644d483f30afe2f7c00187290e7e312c5618b350e7a17bc0568573073a19b420985db029e1dac2f3826b00ce18bc3e389830f7a2aaa056c00915222b644d4879107e615fc58780af17be1cfc39e8d5302d621bc43c8013126e048408188a907d63444394800311ee18842b488fd061218640568681065e16d406840ad815e1f7466d894d0ec62ef4099860f09d6173a005d17300161afc010800105f217f400483f30fba253c48d8bb7021215cc2ff900f000602b47254109815e1afc32a87dd129e2f7c39f894d177a25544938c2905f2015c0848d530b0205e4313876b103210840ad87ad0ea2156c615415b9afe46da084c057150600949304057815e1afc3ee894d177a2554493805707ca366202bc0af0e7e1afc32a8c290e7a16041cf8eb08017008400082f90bfa00241f98a910016253c0018057158615cc2ff80ad8cda104c3b585e70bd63ff431784ff1ab5015e2fe80091522008400083f30baa02bc0018ac3004a295c5ef8d530e7e22a44d48aed0b62003402b873d0cfe02cc412844a80af000c56189a90e7a04840578025123626a402b88fd0da60fc202bc9a90c322aac74f81d904350096026829120e500863ae85fc80170024003c5d50fb900068078025000e002482e83f307ea253c48d8bdf1152000453f81e500ae0fd44a7891b167a29fc3998b4b20ba000c5668bb712aa211422e802100162c62010c5730bfe19b4084400b815e246c0f28ea10e6619545ef873d0e7e15a46a988fd0206048430c884d114612c478985b50041000601a83f3001241740038025201e0fd44a780011f7a1ccc53c894d11e22ef44aa892720ee02bc32a8c2912362edc05385730bfe0794333400180120fd44a78bdf20ba246c5db8957109225344788bbd12aa249c1f98001001602bc32a8c2909261e4405680af17be1cfc5378a691a32312c2c083150ba20d42056c8a917be246c0f28ea1103612bc0568ad280172b6453a800b1895042610080918ed61e9c3d485590e91000604880af07ea253c82e8955108a25345de891b176e05bc39e8655124e30a422e879100062f7c382857f03ca056c0068abd04022b9c74f80010bfe0422000c0af03ca1cfc6a980b30206237c45184f100023c4a0adc94f1236079475084af20ba2edc4a688f1177a255449380ad814e02b2084c66d08261dac2f387a90c5e1d22056c5ff0ae61652053c0af0caa15a447e8309071d027e05787dd129a2ef425a80b307de3662015c4cb00cd00963ae8007806a02bc0048b3b0caa2d442388a7d153226e482e83f30afe0fd44a78955129a255c48d88a9108a249c5de88f110923a842498c29013e00945a480070f061af45e08c1b19b612340c484e502b6160a012c0af006a1c1459d8a7d08e23a8428a86551852124c54c857f0f2200ac57080251a322c5a012c22112661d0c1f382db1f0a3b240128109048d00ae01a8a9914fa2cec2388ea10a2a1c143c880a7137211740158035015e1eec59d8655185229f44dc8b171e422bd40c383aa814f00d44dc81e10e21027e01a80af1676246c75085150caa2d446148493137246840568b4319b6205c105872d0e4a06243ed8583076a029c4324009813e0024103803516621ddc33881450d2e3f0c6fb86411551081e01a8e4f013f027c399809f16be255442287910012084c103423f815e0c145eb4213806a36ec2ba8df7006a263410f8ab2840f00d43c887d314fa11c43928b43072e19c43bb8ae10daa082410286b0813f027c0048207059a002430b809e840f18f43ee894f00061ca41038b3f158e1ddc77482612419081e0a282a91589027e01a80090c7a027c5a441538ad22c5a04fc035028a2d0c04f804105522b2c09a85690ff625340a987dc83c30f7c2a8417b815e3dfa09ac035162d02f66fb8990801317f40048733066d00a60578621129e25345ef8bbd1aa61cec5fe88310c1d002601a80bd005200d45a4900f07e600242b985ff059a1f744a7800313fa2b1c055c66d00eb09246804059806a36ea014c0290012016437683f30eba1d9403a86330c5e1a944ca40758bfe15c202cd00f001202ac014823300b20fcc2b985ff0cda2e9403a4059806a02bc57089b91596212c18283d902f621047068c01026a449c3548465056214d445082e100aa01641498e99051901d601a8ab30dda1f5c7668ded079619cc6fb86a08053002480783f300522cb401a8b310eba29cc2ff81e1008a01d45604029806a02ac80783f3005231a45a48a7915ba1f740f2894f12362f7c454881a83271c7441187a9057e0bea014c0ab0012403c01480af07e617fc2b9857f0eba1cfc39e86710eca07841fc8f05032633fc022896104b61c64011839c83271f5c3864029806a2b84807819307e617fc01481e18eca09241fc8ee921fe097c0ce4029806a) (ReplayFast.packedGroup 6 0x4c09e8635017609dc2308241053a0a1c00184d3124603141a286cf176a06f419640c5818a050a09ec1910bf9004e2ff8013027a08020c8c01b0322080480781e7129e000c56681e50325080604c85ff0ae619b4100899505e210cc11482571f5a342c16a81cd090108a610085ff0ae619b44ca82f10a0a1db421883170452156c26082cb1a761672114d07300ce09cc2b342018bfe15cc31785e509ee15120f3c7dd037706ec0b785b10df107962ff8573037b07ac05a8a0d06361664319910f01ad06462ff801b0ae6064209ec2f9027a41cc1e841918de6064418d8bf9078e069a0c9c94f12aa000c4938ac315722af4819851b1589064605a8c650099031617c86f3027a17fc1c180c5036206bc22940c58ed23744243401d8fae051c355801d0a39015603689591c5d006e0008055028a006a02ac0c500aa00041138143032200042724191868a1b6c14e40c5800211d402ac001074a00040a180c50002305405d822704ee118402a8335022e1e440de863507e60c5c0c98345000a19c43b2871b203a0354783903b0b3e030c20f8cab084206420c9c00109ca0316000814300020a1c1f98c150176089c13b846100aa0cd408b8791037a18d40f381df0ad21884068834503ca1cfc39e81930bde03120c9c631091a258c4ae8307061222ac73b88d308d20cba062c001044e015413b80bb066a0fcc60a8461022e1e440de863503ce034405a83f3018a0804114876b21fe064c0a68f4c81a30a1c0ef84610c4202ec08b80d10bde40ec30883c305ea09ec3a287ad0e3e1c742ac81bf8cee1422068c0b5045203440df4229862e111407c81a92166192c0cb841e837f1dac4ca90ff0ab21eb432387a7049e150c0df871a83bf15cc2ff81de83cf000400241df8cda104c0f58644837b0c140018425119625bc2008e41045e14fc3548535056207940f385d082ab40ec0d8829120e6019c4d590f30ded04ae21881b105220e141804055800200140008461074a000413b83f3025605543b28671044e02ec60a81cb068a026402a86351dd2407487f871b0ea240ec6fb81df04521acc3d2859682ab000413b83f302aa18d43b28671044e02ec0e5871d068a099c4d7803b114e22dc7c541558bfe004a095c001044e0904382828701760fcc39f873d02aa04ac0de81430132077e24480b4837b009405a412b8ad2188432a82770176305431a812b060a37642fa86870ebe0e7a0aac0010176089c39e873f0caa09dc1f9857f0bfe004c31a83050006248c4b784d7092606f41a281e5135e00ec5b688a70802055414585a70d3906f60008227017609dc1f985ff002618d4001892312de124c32a84d707c20c1439e873f0afe0be414e8c9309a61d1434e83f90f5a156c262815515e2105a0aac0bb04ee18d41f08305182a0e746a78155114e22dc14590e9071e15ac2b681bd085a0f4a02ac1e500062db401d889112de17d4200822f052601543138e55066104ae13b80bb182a18d41cc830516da258c4ae81df051a22dc2b7812a89d7189c20044e58a56001223ac22704821b0414e41198e520cb2057c0af023104ae0578474806b00d409544db815e354a26ac0af0c9d132601a861a86d300d41b4402d806a00b200cc035003112f60578bfc861702bc18540c1815e030225cc0af17810efe01a83be896302bc61444af815e2df2256c035208512560578d3c891f00d43c1448d815e285a23ec0af1a3111c60578d3088d302bc2af42b3806a0aca22cc0af0a75044601a8110889702bc61943c5806a0f121e1c035078511260578532885702bc4b04429806a250220fc0351269106e01a8948882f02bc76c440d806a41da1fac0350bb9027601a809c87d300d486a42e9806a0ba21f3c0351a4d0f7e057903c875b02bc1d643d9815e40ba1e7c03509790f2e0578f7c823702bc08d43b5815e3dca1d5c0af1f690e9e01a91a0874b00d41d3438f815e0e921c0c03523fd0bee0578cda85e700d442542e7806a13ba171c0af19490b860578dfe85b302bc7ba42bb815e3aba157c0af05b10a4e0578c00851b02bc46b428b815e2352140c0af11f909ae0578d8e84c302bc297425f806a26e212dc0af102908be0578816843702bc2e54213815e1722108c0af0b9d082e01a8b42840f02bc40c41e1806a2aca0e4c03515c1061e01a8a9882ff00d452f416b806a2d220adc0351675054e01a8b50829f00d457a4109806a105a056c035083d029e01a841a810f00d453e40558e7e12b2005c5ff063a1ad428384ff0502002a010c0af17be149c28b894d12ae2ef44248eaf1a3234f4198831511fe21f43a080551f0a16d40d2400180020cda009c5730826004c17985ea8027004c209907305ce0f3c13d8db700ce141c30585ea8027181c2ed40018026000401080591a1a00fe3998aae802700040108009002600d431e8087169201040a9803e810f00d41828acb15663434016403f815e19545b54021800205140104013806a2cec7de80350c2e2cea000c001000d002e6db803e800f00d483b85b108b1000601a85fd000200241f9800b000e1afc3ee894f12362f7c5db80a715362b8c0018d890a4e2b342f780130ae6104c33685e70ed618bc55a80871329004e05786bf0fba253c5ef873d0e7e08cc6a98013024222340568b1881a31dac04340ad815e1afc3ee8955124e))) (q (ReplayFast.packedGroup 6 0x12403f86e50cd21d6c2f186150279015600d84cf0091013637287d70cd2430c7178609202e152c06b81a92165004e00d8049002602d403f86e50cd2133c007875b009a31942f1400f81121b9404c8e2f1722003c12290c3078e03d2009c01b0092004c05a8ba50dca0154265824480ab2e9437286690d5e01542a385c080ab06c48068e0b1c5e15642aa92908093004c00d8055009202ec13b846100da0cd408b80050cd60a1c310856900fa09f42f888711afa1d144ae871b11a6139c109407d88c20a1c0a1862100fa02d4222808b062e19ac05d8117035203e485980e1083e065c06a85190e8a019c1e180ed0bde0c6c284407d8cd6362c04e876b132a40ec87f871b029a140c0d3406d80920a1c2518055016a0096012806d01320242024c013003601f42fe900f23ba45cc0b78f27016a041402480ad03cd012679383eb020a02b43ee86cb15ce012406680c4809317bc30886150092178c33582fe819b1bfc0a640ad87d6253c4a6895717be22a45de884909b6149c3f085bb092a12d42f9887d0a6e02ca04ec66b0ed6407204dc09f06621454287887505c2163203ec05500fa477400d870b013202d4048c1ab02560a4409b815480fb477402a80b500db04ac01281b10522026483981550a3e0bdc1d1899480ab004c0488055167a054c54d8acd0006253c6af4055813601b40bc80131c96015412f818702b607241798305029e1b2c3ee894f129a22a445c844b177a213c11f809d187a1e6c0dc81310c850156725809b0026006c33e879100fa261c5488a85084a2a1c365805480fb392c04d80130006253c4b787dd00fa05ba04dd00f00da392c2fe808b0006253c3ee81e702de02d46bf86cb1ba22a82036c01300da024605d827708c218d4001896f01220cd42128e85050d024614e87170036004c13b829d0176000c479824108c20a1c310856909a616a405a80ef0362024437986ff2036430c06b4091813204941c2814280db17f4807806d0bde004c00d8e4b060a0f846538b6d02de10ac4ae81d90d961aec573868f0ad2194c145408d8fba10ac4aa894d07ca249c5de8c3d0b1d01b6009900f22e617f4725800302de253c4b787dd00da01f67938e0d0d9616e2036c0b50b2e15642e08a0c80ab1f7465d894d12ae0f2c2f98192803b16f40bf40138036004c33486e5027601b402a863302860244056801c80db04ec14e806d0bfe1c5a036c08d0c6604ec31a846104ee02ec03e826f00da026c13e406d802604ec05d82770c6a000c230808d02861f5c00d808b12de0c1460a86e50cd201b419a8425108214fc3a281d90d221aba036c7d70c661b94334806d019a06ac21d800f044a052a04dc5af20020cd2046c013174a04ec00d86e50cd2050c29c899500361b94334855902861d3c32b82250b8e07fc347407d82760a74009801b021e1c5a02ac09b0dca2e9405680550bfe115403e808d0ba62652056c6e50f8215ec5cf819e80ab011c5d280ff0dca19a40ae8995031614e418f81bd00aa02b40a081c70a52060c3e1913c837b087495f415d8dca19a42ac862f02ba179c03f81410b8e019a04dc6e50cd2043c04d80890c66051c0cf92030839067e12a819e8137043c3728ba500fa02344ca809b0316174c22a409b8f82026c2bd418b974a19a437289950a7201f407f80ad0282071c0c18df70f861acc6ef86b907a902b637286690f52062c16282eb057e1f0c05683cc811b1b94334808d0ab218bc0cf815d0b8e11520cfc6690f8215ec13182251be1057633482c280fb2e940ae86e50ab218bc0cf807d08a9067e372825882bb0bbc4ca40ff83be05740d58633086a051c389819f1b6e0c5c07f415d8dca2e940ae81af0379077e3728669036205740ef8601026e11520efc1470c6619b432384430f821e8c0c1415d8dca2e940ae81bd8f4e1ea42ad8dae82bb18141fd87690eb104ee009801b016a4774087c07f0ae617fc2cc8e2f1a16038450440cd8bfe01fc33485e3035e1da417c85730dca14a42f385e5090a04ec1348dde80db1b94036845b0f09004e00d8013037a050c0028091862e19ac20982311b160eec4ca8983083211542bd866c80f70fac4a78955129a255c5ef88a9124e2ef442485270e620aec24a847d0a2e01ec1ce88a502ba05641948f93060e0c243668402807715dc4ca8633035203e42d040218042253a013c37908a9004e00991cf002606f413b824104fa18d4066810f003619ac13b80bb000625bc01d822f0e8a1614013403b8076050c1a286f305f20e0c3808090819b02ec001896f11960f841828c15066a0334252842510821aa423282930ec2154a0dec01323b9064e5de88491eb23aa42c94191956e2b0c3468a668027006c009819108c2064c0de8004832702ec19a8277182a17fc2b98635060a109471484d0832345cc009801b032606440f38955124e06f40f981df15222a2c54390190a362a4a0f9c15b029e04d41d3851b0415077e0de81910bfe15cc0ef80b483cb1b343658a6a83bf079c33e87911a1619bc7d68245078e07cc35d8f5b04122554493894f1e4e05bc6478021162106f62ff85730cda077c335876b04ae0fe451941918bfe06420c9c013003619f43c881bd03ce403c2fe81930e0a253c0018ab71586008455e41bd8bfe006c0c8c573027b02d4062c6ff1a15004e2ff801b0ae6) (q (ReplayFast.packedGroup 6 0x1c062807d001e0dc40a186570a46087c0088ca30ef5031600380bb001e0b42061c733044d01f6003807d0ead0306300866b09fe08c414f4081801e04a203ec00708c2003c1d28287016201f404080070e0e09ba040c00f000e0b2412081c5050e020414e8c5f12e224943a584d304961a7c07782091a5e050a03ec007050e02c400783a505920a740658143017601f4393832c80fb10c418b839b0cd60ad4122807c8163118400782c904821d2c13b80bb06e218d41198003053a248c4b786c709a630fc0268f31097a1bd2004cb1f0b55001e0038409001102865738abd0dba041a004c5fd201e0024064800f000e3d8c04a8235014216c476a40a1801e348c11a409d885a13aa004c0b5013a001c0048669001e02840608987152a2a6c5458a630c42271436f82fb129e11043a28e6709aa2a240588a80818345cc064800f013a017c05081b1000e1f5c1c280b10072253c4a68bdf177a030418b8bf7053632bc1eb90731cc611fc31640c1801e017c72540b1870a06c40038009001e02640588e4b053603f40a681cc8143403c8b980a1019102a60078c9a8143003c04e805f000e392c1c287d703622fdc2bc829b03b641cc1128601202e15ec0e8409d813a02d2008c6e90cd21f5c10f852316ca375c00882631bee3b848138633083902768ee800700120b1c374823c812b1ba433480178fae087c00b40778b7a2a82038c5ed1621016e33486e6801711dc2e140078bfa05bc807800b0192016c1b78f63004a0d8c00391df0e4e10c418b81b100ee16c45778a1f0cd601f43e0807080fb3e54683407783621c9c58891dd001a30ec038c1cd24560912003c00f000d016e0058f630192016c8b987d5087a2464441893f05da124202dc05b00160db401286c508ba1d2c04e8923127625bc12d8c5f0f36189c55e8c3d15ce0c54450807709c201c203bc29501821e7202dc00b0192016c7b180250e4e1ccc03b807d086216c42d68d470ae617fc0e6831b15de3d4c4cc814880fb063c03e8b1080ef003c90e840c80b701048b9800b06da009436287270e9601dc050862b0c52168c04a892312de1a7c34c8d330572016a050c74b04b625bc04ac0030f1501de007818f157a2c440d8800315ce25bc2db825b15f2187c2b985ff063a19240f584ff0ab901c634f869900b7070408f400ba01e002c0b740198a0e3752005c0c3000200943628b67129e25544a68bdf124e2ef439d800b0e72136c00c898b0242016c55285691fb6186405782e316e62ab45ba87c10f864a9421b81cd13320f34050827b0271016e00580c308ba0094000867d075e016c3a2874700e200942d887450186453421b81b31b4a12843d0407196322c4421b880916e9006622e80010cfa0ebc02d801922e501ae2b480770c4604b4278821080b72d9c4a78bdf09b61b1439c873b129a2ef44aa8927108a24f447b88a90e4e1d2c25c8c5f08ee096c0c4899f020602cc0b2812111860cc443988df110e083c15c809507e210440f487b90cbe0c9c19584f110020b82005c06b001600945b380c30002003c25c83af08ba03440388c4f129a2ef43a5825b03122554493894f17be1b1402d83b50e322be43dc830905763f6c054405b929a2ef439d8955124e24f4418874b04b6062446180c5085e0ae4845805a81a3020405a400b804a030c005806b808201aa005cb67097225345de874b04b61c9c119894f17be1b141d7845d0016351c62280cd0b5a0312005c94d177a1d2c12d81890c3e10844aa89270ae6002c5888aef1a6a0ae437e40cd8e761ce41da8102818b0624461890b04fe10ba061d00f004a05bc5b380ad929e02760018e4a812b1b143a584b905f6189c217817b041a016c77f84e30d3d02464e28b6714e9022633681eb132902060d880410ae617fc0e68d0b0536095c7d6401999da006203ec39b01a501b66768058809b18ac2168400804b003c11a401b8faa3e74016400f801e013400d802500d9006e026800f019211441fe801b1f120dac13b406d81ee1d94002404d801e01340a2863d00da10fc002406d809a3224064404d816a00941438277001e006c1a38345009a128c00286f30cd6430c37f868f029a035c0fc9078809b009405d8227023200941208287001e032413b801b068e0d141f9829d09a6089c36080bb066a118402680d10c69013632a8425060a000c02e86871246187c31586290bfe0c7425b8f070a0e06d43b9401b804a0a1c00783630192006c04c84a30362331414880b1024e26540708559101614b2012d00f001e3d8c21f828f00370be40648d7f036209346e84013842e33ea007c00f042a004a007c02500fa02d48ee8013055204240a2801b009a01b416b800e80db1b943ad806c80fb17f48ee80b50192006c00980250c7a05140168081021201b47258003129e079a036c0c5051240ea012c013042a004c00d81d323ba02d400d806d002618f40128cff02de17ec6ca82910e0637ec0d881451e5a010432e8c25090a0f5c63280672522175c416863f0b32030c19488a7144e0a2a036c01300da180c633838503620252036c013016a10f414887031a25004e00983f280ab19a460c8b650712187468d404985e63a1409a400f8132003a009c0550026006c024806d01320b5c05a800f801e01fc3728669174a3d1c0d6868f00ce0a843d4406d8036) (ReplayFast.packedGroup 6 0x1c000833504ee148405d4021801e001c00080bb022e398c4ae88d312c622ac2f8856305920cd413b8173066221e444080210436204c0d2860d18d9008600080bb000e045c13b879902660c2420b401780020202006c00f074a000631e85fd23ba003400a8025000e10fc000800f0e4e01c42f685b1210100368b980170046009c0108023002e00341f58007087e005421580290bde15cc39380ab1559008601180170042009e36e8aa08047005c03e4021802e33fc00388110b4a00341f5843f0fba08e44a8802308cd005e8ee8021002a1f5c003843f000219a40078017006a0c5c013918301b636040a6828319de15041f1806b87ea142201ac025002e001c21f8001002a003c0508035129e16c42d980b50cf62bda01ac007087e000400a80030e4e2b342f68ac4802f001c21f8001002a0084334800f004a00a435d801706bd00a600683eb000e10fc3ee842b129e25344ab85f511522ef4424873b0fc21aa4238800a8043477400a8007087e00040078573004202541af4021802a001c21f800100b615fc020800d07d6003c3ee842b129e254445480030fc22b1c56687390e761c9c233854f19960e741818718801b003c0038add001a1b74567400d800e17640038a9f000e10fc3ee894f00062adc00387dd129a2ef40008015004e016c571802101b600340a6862107bd008600780072379005601481430bfa499401280150c7a03041f5800700520fdc000867d00821b1482987390856253c4aa89570bea22a449388490e76262c0818121004221fc01a844b064e01ac16e84e908d605f482681a480d704340db40358f72186479b8698805300546868081006a0e1c01a80291162003c00a80410c7a326c408827507d6001c21f86c520a61ce4215894f12aa255c2f885f5115223dc493884915f2266c39d8727020602cc090802110fe237c7ed861905020c9c057810d209a01ac16e8340806b17f400a80070c7a10fc0008027005200d40b7863d015a414a01ac015000e18f421f8001004e003c5638003129e01e2014c007002a18f421f8001001e072456c8add16ce253c0018ab70bb2009e18b8007005a111c3ea80411b02006c0a690ff133210643be83f502ce14244dd4015802a050c00a800f0592090403d8015050e009c13e803508c2003c16482410e96001c19a808f12ca257449e8bbd08e2207411784bd08be0c5428988e70f39009e00a8277000e0cd401a836704de0d1c1a28461001e0b24120874b074a02ec143829d016200a4363897112de24945ef8cc10a4e0cb42f782e5004d00d600a800f0592090401a827d00f600541438461001e0b24120874b0176001c08b833504ee3054047896312ba22ac4928bbd1fb611c440e84bd064218641d683290cc2031c1c9408f802a02ec00383350482003c16484610e760a1c3a58733022e09dc60a82d90e720334090808f12e222ac4928fdb0c320eb433084cc811f11c440e84bd066100d600a8461001e0b24120874b074a0a1c058802912de00d403dc6c7053900a6007825b136e00a201ac57f000e0cd413b80bb001e2f7c454852701f617bc335803509b6057c2b9823101120764336912f0d0a15da01ac0bb001e0b24003833504ee2f7c39c852711521cec3a58117182a0e7408181210ad2317c47c8971124a3f6c30c8329015e4134051824b0b7d005600a8ab5002a00d4047801503c22a0455583eb000e0fdc3a586c520a61cec25c807b05f610ac4a78955084e17dc2fc88a9127a249c4c5812102060edc44280970d3225ac0c0896680f70fac00383f70d8a414c39d842b12aa25344ab8927177a21244c5873900f5023e00a807c80f313743ee4035800e2a7a014c61f0bfe337c18e4015802a45ca010cabf07160564081401580420e1c01080070b8a008400780a900521f7400a846e805300d405488b1129e2f7c39d8957109225345de8955124e24f445489510e961b1425c825b00f20fac29384950fc2145c03d82d9019a125c04b802880f3001c2ec4035801e001c4c3846d15222a1454a8e6915121f7439d84b9084e253c4aa894d17be24f44938bbd0e720b64245812104c212c4224888b00f100a6258896b021a259a010c00f000e00841b4815b02d6123c0008b67097200d44aa82f30c3e249c18b81350c4215cc2ff83810bca179c33581eb0112141c0a080d51e1e06741e7878c8043403c2bf8007087e023c06083eb004202444a78955129a255c5ef88a9124e2ef4424873b0a4e1f8428b807b161e49d401482b680f70fac35484710e961b1404f80c5073a0b741a84021800e10fc000867d001e2cdc4d88b1314f233d401086cd0eaa1a8c310807a811f001c21f8001001e13743ee894f12a22f7c45480c107d6149c3f085ef08ce108404780b4818b027c1ce87190f720c1c20884b1023d023e003800f07120c6c01380dd042e07bc0eb83571f2a023c3e0811304b903060038f2680fb003c5574009887a3d9a003c007001e02ec07d8007001233b40a14011818602ea004c007050e002413e8007076500260038011018a01f400780bb01f6001c0a187d70862002421c85ab0ef61a9c0a6828306c1009e0a68d0a80230044062807d001e001c230827701760dc431a800312de0a1c4db87450cae050a008c007001e04a4062807d00220304839823100ea10cc01387668023)))) (q (q (ReplayFast.packedGroup 6 0x3ac8b24057956e264c56d8429011a1b2c56740558002014400e8007046e015402b802503ca1f72012c425129e25344ab802517be2ef442488950f363aa404e8c3d1eb2145c9624057803a00544c78ac50322299c4aa86cd124e1cc439790eb013d003e21283db129e255c0128bdf1092398c44a899b001d014e00e8015131e2aec0c88a670be2158c4a7894d12a21b3421588ed177a0fb41f7879b0b76125404f817303c6145443c83b10265014600080070e0a1e4400e867d02c61f744a68bbd0f3601542dd8495044224cc725801900a2014c3a04055802a3c9a026c00100971bc405a40498846068a013cbbd1d522ab200ed1dd000215cc2ff818c8033109400b4015802a056c0a98019003a123c0b586c505f6188409a401d802a0e1c00080150476048a00cc015070e000400a85730bfe053c7a1801c802b001c00c801522be460c55a8001061e0dec6d480310e99005600c915f0002005400cce4b004e0064024803300f10126003803b8cca0002018c4c10cd600aa00cc007004e00c412b91dd0032137466987dd12aa249c5528aa11556146c55640318002009c003837b007600c403180610816181406f806f1a52316c35b80d9007215ec4a68bbd0092141c1d44049825e0eaa018c001000e009c01d874d0c0213743ee8955124e1444335803109fe46b4045862f1eee110a01dc0010ae617fc024874d09821674227802b80022fc434981fb04a1009e01391dd0002001c13281e7129a2ef401a825716e61d1401580630816039430a8313029a167425f8cb51b561a243e5402b800200ec26084bf005632d43458dab0b22137a01dc001069a0b7c000834d0d2607f481d859d06661f2a01ac001061e0dec0278da90e9a1304308834d07821674292844f010613d43498dd10672120c24081ab0e91009e000800704ca06ec003803504ae477400085ff0032012401383c103ea19bc2608c211ef60bdc1538271007615643b889948077058433a8646804f00042b985ff009200ec013859d089e012a013c001098212fc3458026809700042ff85730d26167438780830ab613ec1ee4049800217fc2b981af081603940bb859d062604fa01dc00117e2430c3378072803300042ff85730cd6361c0f584bb098e006201ac0010fba25345de8007009e00d43a686010c8e187c317863304b637444ca874505e21e0416582d2806b00041bd8063035e18146d887691ba100ce4c58441155d00c6032866b09fe40d2014c4150001009e65a80831b55003600083910679001e003800d02b6352c0a98aeb03921afc3ee894d177a383442080490c3e1d141d38387004700042b985ff063a141c27f8efd0b3235ac71e8082801b45cc003800d16522b5c56089a5196e175400bc4b90fba32ec4a68957004a2ef44248ea9001f3d6428b8592801b001c00789a915862b644ea8b0f0baa1f7465d800d129a00945de873f1d0a1baa007c0070caa1afc3ee894f12aa25344ab891b17be249c5de8849176e1cfc7c684b1001e0f2402b8023009a061400b802515a1003e00080070d7e1f744a68bbd0caa255449384b11f1a253c48d873f176e255c424800f00ae15cc011804d030a0f9421585ef1e861b8c012c4250795008e56983db084a1aa4019400f8002001c35f87dd129a2ef44aa89271f1a253c48d873f176e1cf455e8ab708fa027c0c2857307de10ac2f78f432339001e2fe8007001e2aa2010c23b23b9003e0038ab5001e22c400780070caa1afc3ee894f12aa253448d8bdf124e2ef45db873f09624814552804d0b02005c551400f82de000401086bf0fba253c48d8bb700ae35540078abc804300042b985ff1e86001c03b8a46800f0cdc932800716320d3c00391610002005658c823b23d9001e35f87dd129e246c5db80150e66001c64d800100ae1d741bd804f00d2194200bc5f907ca18c2003c0010d7e1f744a7891b176e015c4a68bbd0eba1ccc2b985ff1e86005c60680010eba15cc2ff81eb06f6001c6d882f109fe2654319831c802f10846e882070c3e0d6200acd55157a3fbc000800f84764672006c3db0fba32ec4a68957079617dc5de88490e7e383442086a90f66118a003c001009e0dec380804b0eb9000e1918001801e001c00a8697000202ec13b8335059200340648347068a000c1b284610046030a001c001000e09dc0068347068a032400a833506ce09bc00782c9017618d4001867b0185000e00082770176000c4b78007001a0d1c0648015066a0a1c34b8349001e1184212805d10820fcc742861f0e8a1a5405e831c801b00043ab80010176003c07d800d002a000400b85ed08c1005e0078001059200340108023002e0d14370829c804300040a14017801a2044007800700020b2405d8117066a09dc60a801500460d1400b837105ba009413e802112de25cc4ba8bdf127a21242938d7d019a05f423585ef04da068403a879d0c663102010c00700020cd405d8117102200340118017001e0dc4012827d05920d1416e827700be0a1c60a847d097a11c419880cd12ca25744b4893d11a62124720846b004e18842f8802102a20aba013c0150cd2009c3bc877b028e00ec4d34027a03a00c487f84550af60222012c317002a1f5c334800700b61f2c6c0814d05061ff42b3806b0e41008e00080150cd21ba460c8745004618d402a80b48047) (q (ReplayFast.packedGroup 6 0x400480210052099473681e0804300241f485fd002f185c00a40098012003c301400980020054644800706c60c3c0048da9125e008400a8c8900d9003e0078015800e009400a80170c6d011e0258ad0806700cc088837301e5005e0008007004a00545ac838d06c6038c6678793054a12b4053816d008e40b404c814d002d011e0008007004a00541c6803796b2333c01b8792802b013c3018001000e009402780bf06c600540fd8e071a5211cc072804701061cd40534015800e0094027801502220dd4159404f8002012400a83e9067e4642024d1dd00020c3c0fb403d8c0218bc27b8442804b00948ee40318e66296c1bb8a78804b0004012800706c600d46d3830f1b5200f43a680310092053463c40318002005430884c104a200c4671814d0b3a113c174403d804a001c01a8015007603a41bb80f2806b001c1b180250132042c0004025804a4772015c72307cd009614782ab000100860008e07089e13040154015800e008401280150b4a2ad45ac80bf03c21bb48c8800103ee038c0f68f430f8632d483c859b0bde0d0c24d83d719d22812010c001004a001c01a80211b4d00d6012801503c201540e54025800e00941b18015009e000418786ed043e425c84784571f8206646ef801f205100968ee8015000e009401a803d077d00ee043837702fd00560038015007616948c8800103c22ad405f8b5903ee07b419f80e3196a3d0c83c859b0bde0d0c1eb834b0a9a0e84556403b802a001c01d804f871a011431b404b86e629b2022c0010f26333c3788037895a00da021c1f723b900ee8ee8001061e1362019c1c906e6021a00bc0170239008e539837714a9003611180090065001e2fe80010086001c00680230cd20d7431d803b1cd9010e003800d004600041ae863b0171003600691dc801716ec005400d8002010c01180070c760d7c3ee89571092003405a833d06fe169402940438002001c3848022801b00348ee403f8d5a0002019c033000100ee2ba877702e90036011800d0169008e011875c80670dec21e81c305fa355a012c00104063452011c0070046009401982cd0fba253c5ef83d90be200ec01f8d1f0076001c3e980330ce2010c10284ec808700cc003803b0ce20d54000837d093a101a01fcb2d06ba00fa01dc033059a1f740118043046900ce8ee814522e600940a28023009601143ee894d0f22001c34b8e4b009e00ec2d28032809f1f744a68bbd013a253c5ef81572431012e0008145000e14ac37684a90eb61694019895d1e4e02d47258cf11e8500ce5de8e85154900968ee8015004a0814003867100661f4c2764033802a0b343ee80230096000400a8025040a001c187837b0c7246c407180b4804b47740038397000e009400a8023155e458c16687dd00663f82012c0010fae0c3c5ea858b125e1de403284f90e3e26841428ccf0049012e55780438e6626940214041881e000201ec00106f60c3c6d487650476013c02491b302c246c41428067010613f438f402380460b343ee894f17be00f41ec85ef129a2ef400391dd0ae601440008249008215cc025855d1e862ad4135861f0c9900f6003803d06aa008e8ee805700b601143ee894d177a001c3b280410ae60144011861f04d62ad202dc00723ba00043b286710e361c741fc8df7196a08640788083043a15947304057800e47743b28057000219c4025871d07f23e5c65a8dab01ca09e404140578eca2eba01ec00106f60c3c01e82490df5015631d800080a7106c2f4405188f20002025c5730ce2019430380e6807b00041bd830f0fae09246e885490f3e45f47708225132a15ec01e819b0d9101263eb847a80873f8c39984411665001e2fe800723b9003e00081b1072210f41608c86800f2d54000804b001e0d54007800703aa1f744a78bdf07b200ee2f780b5006f000407187931e86167c173849f0989009e6068ee50b6a348a012c00106fa0c62003c007016a00040718391036200dc09381f7013100663ea8018801f17f405a800f0191007600081fb0de60e54192868e801f0004331800e803300041bf830f199e1e4c07181f5095a250c0a680178b3a12fc80b4015816a0084000400f8c2e001e007800700760782007c001002a001c00e800f002e2cf45668ae316961b1465d8ab50be22c2437891f0802f003c00e801713522b0c59b844100f1005e007801d002a001c33e8017004a109425c89b109ba0062012c98f158e1b1425c87390e76109c04f4017956e264c56e844116cd003e00e8015000e003c59e8acd156a2b8c00b8b090be232ec35d86cd00b629fa00bc00107b626f43c8867d046e29fc366868d197625544ab85f30bea211449388490de2298457b80430092005c2c98103055a0d4c198401785b60a5c123400f80a22aac00a80510b4a00740038017153e01541ed800f004e25747318aa2801f000454f87910cfa1c1461c800f0d1a299200bc001002a01442d2801d000e014c02a8017004a1f7435d802712ba22542f790c319c601ca00bc0010cfa30e40dd898b002d01560288a9c80a7005454f8051803a00540038051158622c40008ad9046e29d40dd8ee3161d014600e8015000e014402a805700a600943ee868d0d76016c2ab8a6d0be2314202dc00103f6381c075860280a700040038015003a014402a80571576014c0fd8e070de6) (ReplayFast.packedGroup 5 0x1c9c796802300ba091201dc003046900ce015806323b900ae001800700520164039802b006600747d184470faa0d6c028824321fe348433b90168067000c1aa402b805601cc00180590012001c014840d22c601d431080330fba00d417d894d0e8a2ef487f811b003a00ea015c003002a00aa03bc003193501ce00180070052017c0394075800601ce3918d1c80171f744a68bbd001501c63eb8017000601d402c4017888a0142001c003000e005c8ee4001857a000200fc01f000101be2c4800080db1dd4000406b82020002034c6f10001019e11d800080c70cfc00040618686000202fc1f700010176049800080b707b400040578f260002029ccb50001014608a8000809f1014000404b9e860002024cef10001010e8168000807725f4000403798f2000201ac0e3000100c619d800080530c44000402787fe0002012c1fd000100860fa8000803b0dfc00040178002094c3e0831101c641e420292a718ba20845fa40038bfa45cc0038017003a000c01081ba8007001c00b80030043477400086690dca4894071807f1e460402001c019000e005c00e867d00121e440108b590fba25345de800304ae008c5c792bc80470004188866b045a494c4f0400380122d640018aa2804300043318016803300548ee400380061f744a68bbd129e23dc5ef88ed12a200240828007075e158c2f888511cc60a6454f85bb05b2006414984590b26078c28a850f0b1a0b8405280ce80331f744a78bdf05b225345de85bb1cc60a642b185f111da214447b8007075e109c555879b0135003622a800c802f17f48ee80010012004c00380e3002e0004188903b0eba0ffc953827b03e206541f181cf095636b200bc00101c6001c7a1859f029a3c1c677875c802b00042ff85731e85004e00991dd001f00041bf80070622038c667879312fa3e5c152903b0b3e3c1c377875c801b00041888413001a003a009c001000e0c44021400f8af617ac04484ff0da1003600084130506312433c844d1e450026000800721fa4772003c001000e0d8c00a8009001a0e3405f830f0faa003c00b81fb1c0e34a40b880a70546004c05b8c3b094e0064010872722d900860008e071a5205c479782e709861c5200cc69b0001005e006800f002e009a007c00d0012001c0e4837502fd00360078007001218dc0038009001e2d64006801506ba0062007c001001a0cfc8c880010cca00360048007001a18dc000800d000e002401b400d809207841aa8049002e0782004c001002a001c004800f1b4e070c0108c89001a0944671822b059e1782010c0070012003c01180150076185c018400f806a003c8c84009a3ba))) (q (q (ReplayFast.packedGroup 4 0xc002400b80020012004c0011829001e00080ba800700340138029082600bc0064001816a17f4000801900060b3402a835e8003006400380210e4e0004004800f0cd2004c005803f1e65002e00180190e660d3c0054013806a004c03280250091004e035903b00d9003e00380030032008439980010012002c02c9163003a005a005cb0d099200fc58c40098002008439d801b00320024001800f0046004c6238621003e01545ac883305f6253c551875317be0b64005401f8026003c00180178b5a3472009c0011549003e000801b003200240018007005200d402f8b590fba25345de850b0ce22a9431089b707be1d140a687368003003c00380190fae005c00f80210e4e004c0008f331dd21dec5e4402380121762010c00300ee003c557401d8fa600a433887770bbd003e003802900be01a4007401b802a006c55185ad154a006e00380190052007400f87d7002e006c01b80010af600840218225225e00c46b983bd0079006e00380710033006400184dc8033008c8c88023006600ac003801d00de0004286801900ee1cec01c802d1f46006c2be8d20807300ec82480090c6e00ec03b8009000600e423b894f129a2f7c5de8c4f0a7a122c2ec403b80ee00240238af915fe2c24310874b05f5008e019802b0006001c03482510076) (ReplayFast.packedGroup 3 0x2c7c025400b8052017c05a40038002000c00340098e3e02140df4007816a0004003800f068a18d40068335044e11840648287008a09f45b0800700120004143856104821954230873d066a12bc31a800b0e0a004c1e28ff1112a1d7c315896312ca257411083ad0616238418683b907a613cc25984988027000400380090482118439e8287095e1cfc2fc8103002618ac314833080270024003800104821b0c32a84610e7a1cfc2fc80b311be0a1c2b0800b0e0a38344b8896f0b0e247449283ad1d42135c18681dd09e62162007c0010eae002c05a803500b6017c025907900a6166c1a58060801b000402087568007)) (q (ReplayFast.packedGroup 2 0xe0008757016a000410a8001000a001c00a806700061d9400440078002050c03380448007000410a8001050e128c0008003016a01a40a1400380021d5c0008003000e0034120800500020a1c23082270caa002c1a2800f02d226da007c745016a002601a800f20761844013901d04f6013c02b8008801f) (ReplayFast.packedGroup 0 0x2050c000829d0e2e013400180010021000e00180010591)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464998 : (runProg 6 (evenMask 217) (s2464998,get4 s2464998 0) p2464998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h64 h100 h107 h112 h122 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464998 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u54 Z3178 54),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,Z3976,Z894,Z894⟩,Z1513,(R u112 Z2357 112)⟩,⟨⟨(R u71 Z303 71),Z3472,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,(R Z4048 u27 27),Z1045,Z1045⟩,(R Z1635 u128 128),(R u54 Z2554 54)⟩,⟨⟨(R Z525 u107 107),Z3737,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1214,Z4118,Z1214,Z1214⟩,Z1889,(R Z2698 u100 100)⟩,⟨⟨(R u7 Z697 7),Z3904,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1405,(R u44 Z2118 44),Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3255,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3993,Z935,Z935⟩,Z1534,Z2394⟩,⟨⟨Z368,Z3545,Z368,Z368⟩,⟨(R u70 Z1095 70),(R (R Z4065 u27 27) u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1676 65),Z2624⟩,⟨⟨(R Z576 u108 108),Z3784,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1263,Z4136,Z1263,Z1263⟩,(R u70 Z1946 70),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z739,(R Z3920 u107 107),Z739,Z739⟩,Z1421,(R u44 Z2171 44),Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3331,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z974,Z4013,Z974,Z974⟩,Z1570,(R u112 Z2465 112)⟩,⟨⟨Z417,Z3602,Z417,Z417⟩,⟨(R u71 Z1142 71),Z4083,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,Z2650⟩,⟨⟨Z616,Z3833,Z616,Z616⟩,⟨(R Z1320 u122 122),Z4159,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1997 71),(R u54 Z2776 54)⟩,⟨⟨(R u1 Z808 1),Z3941,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1460,Z2276,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3386,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z4031,Z1001,Z1001⟩,Z1601,(R u57 Z2503 57)⟩,⟨⟨Z460,Z3670,Z460,Z460⟩,⟨Z1186,Z4100,Z1186,Z1186⟩,(R u44 Z1804 44),Z2666⟩,⟨⟨Z656,Z3875,Z656,Z656⟩,Z1374,(R u57 Z2067 57),Z2824⟩,⟨⟨Z856,Z3958,Z856,Z856⟩,Z1488,Z2317,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z3980,Z898,Z898⟩,Z1518,Z2361⟩,⟨⟨(R u71 Z311 71),Z3500,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1056 u69 69),Z4052,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1639 u128 128),Z2577⟩,⟨⟨Z538,Z3749,Z538,Z538⟩,⟨(R u57 Z1226 57),Z4122,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1900 u69 69),(R u54 Z2703 54)⟩,⟨⟨(R u7 Z706 7),Z3908,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,(R u44 Z2130 44),Z2855⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3259 u125 125) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z3997,Z945,Z945⟩,Z1544,Z2399⟩,⟨⟨(R u1 Z377 1),Z3564,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1110,(R Z4070 u27 27),Z1110,Z1110⟩,(R u65 Z1684 65),Z2629⟩,⟨⟨Z580,Z3791,Z580,Z580⟩,⟨(R Z1292 u58 58),Z4147,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1962 7),(R u54 Z2758 54)⟩,⟨⟨(R u112 Z772 112),Z3927,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1425,(R Z2196 u59 59),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3339,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z978,Z4018,Z978,Z978⟩,Z1575,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z433,Z3614,Z433,Z433⟩,⟨(R u71 Z1150 71),Z4087,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1744,Z2654⟩,⟨⟨Z625,Z3841,Z625,Z625⟩,⟨Z1354,Z4163,Z1354,Z1354⟩,(R u71 Z2003 71),Z2808⟩,⟨⟨(R u65 Z826 65),Z3946,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1468,Z2297,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3412,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1019,Z4035,Z1019,Z1019⟩,(R Z1612 u64 64),(R u121 Z2516 121)⟩,⟨⟨Z469,Z3690,Z469,Z469⟩,⟨Z1191,(R Z4104 u100 100),Z1191,Z1191⟩,Z1857,Z2677⟩,⟨⟨(R u70 Z668 70),Z3879,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,(R u57 Z2076 57),Z2835⟩,⟨⟨Z868,Z3962,Z868,Z868⟩,Z1493,(R Z2326 u125 125),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z919 u27 27),(R Z3985 u27 27),(R Z919 u27 27),(R Z919 u27 27)⟩,Z1525,(R u112 Z2366 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3509,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4057,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u1 Z1650 1),(R Z2591 u122 122)⟩,⟨⟨Z554,Z3763,Z554,Z554⟩,⟨(R u121 Z1249 121),(R Z4127 u107 107),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1918 6),Z2726⟩,⟨⟨(R u71 Z721 71),Z3912,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1413,Z2152,Z2859⟩⟩,⟨⟨⟨Z88,Z3317,Z88,Z88⟩,⟨Z950,Z4005,Z950,Z950⟩,Z1561,(R u112 Z2411 112)⟩,⟨⟨(R u65 Z396 65),Z3570,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),(R Z4074 u27 27),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1696,Z2642⟩,⟨⟨Z599,Z3816,Z599,Z599⟩,⟨Z1301,Z4151,Z1301,Z1301⟩,(R u7 Z1974 7),(R u54 Z2762 54)⟩,⟨⟨(R u112 Z784 112),Z3931,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1450,(R u44 Z2231 44),(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3373,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,(R Z4022 u107 107),Z986,Z986⟩,Z1581,(R (R u112 (R Z2487 u108 108) 112) u128 128)⟩,⟨⟨Z443,Z3619,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4091,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1752,Z2658⟩,⟨⟨(R u6 Z635 6),Z3860,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1366,Z4167,Z1366,Z1366⟩,Z2017,Z2814⟩,⟨⟨(R u65 Z834 65),(R Z3950 u27 27),(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1478 u125 125),Z2303,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3424,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1031,Z4039,Z1031,Z1031⟩,Z1618,(R u121 Z2525 121)⟩,⟨⟨Z478,Z3716,Z478,Z478⟩,⟨Z1198,(R Z4109 u100 100),Z1198,Z1198⟩,(R Z1875 u5 5),Z2684⟩,⟨⟨(R u70 Z676 70),Z3883,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,(R u57 Z2083 57),Z2839⟩,⟨⟨Z876,Z3968,Z876,Z876⟩,Z1499,Z2335,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3234 u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z3989,Z928,Z928⟩,Z1530,(R u112 Z2371 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3517,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4061,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1661,(R Z2615 u59 59)⟩,⟨⟨Z559,Z3775,Z559,Z559⟩,⟨(R u121 Z1257 121),(R Z4131 u107 107),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1935 70),Z2745⟩,⟨⟨(R u71 Z729 71),(R Z3916 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,(R (R Z2166 u108 108) u122 122),(R u54 Z2871 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3321,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z962,Z4009,Z962,Z962⟩,Z1565,Z2422⟩,⟨⟨(R u65 Z405 65),Z3591,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),(R Z4078 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1715,Z2646⟩,⟨⟨Z609,Z3826,Z609,Z609⟩,⟨Z1312,Z4155,Z1312,Z1312⟩,(R u71 Z1988 71),(R u54 Z2767 54)⟩,⟨⟨(R u1 Z798 1),Z3935,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1455,(R u44 Z2238 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3380,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,Z4027,Z992,Z992⟩,Z1585,(R u57 Z2496 57)⟩,⟨⟨Z453,Z3635,Z453,Z453⟩,⟨Z1170,Z4096,Z1170,Z1170⟩,Z1784,Z2662⟩,⟨⟨(R u6 Z648 6),Z3866,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1370,(R u112 Z2045 112),Z2819⟩,⟨⟨Z845,Z3954,Z845,Z845⟩,Z1482,Z2309,(R Z3050 u107 107)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3446,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,Z4044,Z1037,Z1037⟩,Z1625,(R u121 Z2532 121)⟩,⟨⟨Z506,Z3726,Z506,Z506⟩,⟨Z1207,(R Z4113 u107 107),Z1207,Z1207⟩,Z1881,(R Z2694 u100 100)⟩,⟨⟨Z686,Z3897,Z686,Z686⟩,(R Z1400 u27 27),(R u121 Z2107 121),Z2844⟩,⟨⟨Z884,Z3972,Z884,Z884⟩,Z1509,Z2348,(R u57 Z3122 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3181 u58 58) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z895,Z3977,Z895,Z895⟩,Z1514,(R u112 Z2358 112)⟩,⟨⟨(R u71 Z308 71),Z3473,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z4049,Z1048,Z1048⟩,(R Z1636 u128 128),(R Z2565 u58 58)⟩,⟨⟨(R Z526 u107 107),Z3739,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1216,Z4119,Z1216,Z1216⟩,Z1890,(R Z2699 u100 100)⟩,⟨⟨(R u7 Z700 7),Z3905,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1406,Z2124,Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3256,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3994,Z937,Z937⟩,Z1537,Z2395⟩,⟨⟨(R u1 Z370 1),Z3546,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),(R Z4066 u27 27),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2625⟩,⟨⟨(R Z577 u108 108),Z3786,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1269,Z4137,Z1269,Z1269⟩,(R u70 Z1949 70),(R Z2752 u125 125)⟩,⟨⟨Z745,Z3922,Z745,Z745⟩,Z1422,(R u44 Z2175 44),Z2895⟩⟩,⟨⟨⟨Z161,Z3333,Z161,Z161⟩,⟨Z975,Z4015,Z975,Z975⟩,Z1571,(R u112 Z2470 112)⟩,⟨⟨Z421,Z3608,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4084,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1741 u100 100),Z2651⟩,⟨⟨Z618,Z3835,Z618,Z618⟩,⟨(R Z1321 u122 122),Z4160,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1999 71),(R u54 Z2777 54)⟩,⟨⟨(R u1 Z811 1),Z3943,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1462,Z2280,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3388,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z4032,Z1002,Z1002⟩,(R Z1609 u64 64),(R u57 Z2505 57)⟩,⟨⟨Z463,Z3680,Z463,Z463⟩,⟨Z1187,Z4101,Z1187,Z1187⟩,Z1806,Z2667⟩,⟨⟨(R u70 Z661 70),Z3876,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u57 Z2070 57),Z2829⟩,⟨⟨Z858,(R Z3959 u107 107),Z858,Z858⟩,Z1490,Z2320,(R (R Z3100 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3981,Z902,Z902⟩,Z1519,Z2362⟩,⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,(R Z4053 u107 107),Z1057,Z1057⟩,Z1640,Z2583⟩,⟨⟨(R u44 Z540 44),Z3752,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1234 57),(R Z4123 u107 107),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1901 u69 69),(R u54 Z2704 54)⟩,⟨⟨(R u71 Z714 71),(R Z3909 u27 27),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1410,Z2135,Z2856⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3260 u125 125) u128 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z4001,Z947,Z947⟩,Z1549,Z2401⟩,⟨⟨(R u1 Z379 1),Z3566,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1113 7),(R Z4071 u27 27),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1685 65),Z2630⟩,⟨⟨Z590,Z3803,Z590,Z590⟩,⟨(R Z1293 u58 58),Z4148,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1965 7),(R u54 Z2759 54)⟩,⟨⟨(R u112 Z775 112),Z3928,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1426,(R u44 Z2225 44),(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3341,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z4019,Z979,Z979⟩,Z1576,(R (R u112 (R Z2484 u108 108) 112) u128 128)⟩,⟨⟨Z437,Z3615,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4088,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1745 u100 100),Z2655⟩,⟨⟨(R Z627 u69 69),Z3854,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1355,Z4164,Z1355,Z1355⟩,(R u71 Z2004 71),Z2811⟩,⟨⟨(R u65 Z828 65),Z3947,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1471,Z2299,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3413,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,(R Z4036 u100 100),Z1022,Z1022⟩,(R Z1613 u64 64),(R u121 Z2519 121)⟩,⟨⟨Z472,Z3696,Z472,Z472⟩,⟨Z1193,(R Z4106 u100 100),Z1193,Z1193⟩,Z1863,Z2678⟩,⟨⟨(R u70 Z670 70),Z3880,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u57 Z2078 57),Z2836⟩,⟨⟨Z872,Z3965,Z872,Z872⟩,Z1494,(R Z2327 u125 125),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3231,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z924 u27 27),(R Z3986 u27 27),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1526,(R u112 Z2367 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3510,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z4058,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1653 1),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z555,Z3765,Z555,Z555⟩,⟨(R u121 Z1251 121),(R Z4128 u107 107),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u54 (R u6 Z1921 6) 54),Z2738⟩,⟨⟨(R u71 Z723 71),Z3913,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1414,Z2161,(R u54 Z2860 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z4006,Z951,Z951⟩,Z1562,(R u112 Z2412 112)⟩,⟨⟨(R u65 Z399 65),Z3582,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),(R Z4075 u27 27),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1701,Z2643⟩,⟨⟨(R Z601 u5 5),Z3817,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1303,Z4152,Z1303,Z1303⟩,(R u7 Z1976 7),(R u54 Z2764 54)⟩,⟨⟨Z786,Z3932,Z786,Z786⟩,Z1451,(R u44 Z2232 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3375,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z987,Z4023,Z987,Z987⟩,Z1582,Z2488⟩,⟨⟨Z448,Z3620,Z448,Z448⟩,⟨Z1158,(R Z4092 u107 107),Z1158,Z1158⟩,Z1754,Z2659⟩,⟨⟨(R u6 Z638 6),Z3861,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1367,(R Z2033 u48 48),Z2815⟩,⟨⟨(R u65 Z835 65),Z3951,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1479 u125 125),Z2304,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3441,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1032,Z4041,Z1032,Z1032⟩,Z1619,(R u121 Z2528 121)⟩,⟨⟨(R Z495 u27 27),Z3718,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1200,(R Z4110 u100 100),Z1200,Z1200⟩,(R Z1876 u5 5),Z2686⟩,⟨⟨(R u70 Z677 70),Z3884,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1393,(R u121 Z2096 121),Z2840⟩,⟨⟨Z878,Z3969,Z878,Z878⟩,Z1500,Z2337,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3235 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3990,Z929,Z929⟩,Z1531,Z2372⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3519,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4062,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),(R Z2616 u59 59)⟩,⟨⟨Z565,Z3776,Z565,Z565⟩,⟨(R u121 Z1258 121),Z4133,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1938 70),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3917,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1418,(R (R Z2167 u108 108) u122 122),(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3323,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z964,Z4010,Z964,Z964⟩,Z1566,Z2424⟩,⟨⟨(R u65 Z409 65),Z3593,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1129 7),Z4079,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1724,Z2647⟩,⟨⟨Z610,Z3827,Z610,Z610⟩,⟨(R Z1317 u122 122),Z4156,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1991 71),(R u54 Z2768 54)⟩,⟨⟨(R u1 Z802 1),Z3936,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1456,(R u44 Z2239 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3382,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z996,Z4028,Z996,Z996⟩,Z1586,(R u57 Z2497 57)⟩,⟨⟨Z454,Z3652,Z454,Z454⟩,⟨Z1174,Z4097,Z1174,Z1174⟩,(R (R Z1794 u100 100) u107 107),Z2663⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1371,(R u112 Z2051 112),Z2820⟩,⟨⟨Z847,(R Z3955 u100 100),Z847,Z847⟩,Z1485,Z2311,Z3052⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3456,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z4045,Z1039,Z1039⟩,Z1627,Z2537⟩,⟨⟨Z512,Z3730,Z512,Z512⟩,⟨Z1210,Z4114,Z1210,Z1210⟩,Z1883,Z2695⟩,⟨⟨(R u7 Z688 7),Z3900,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1402,(R u121 Z2109 121),Z2845⟩,⟨⟨Z886,Z3973,Z886,Z886⟩,Z1510,(R Z2351 u48 48),(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z3978,Z896,Z896⟩,Z1516,(R u112 Z2359 112)⟩,⟨⟨(R u71 Z309 71),Z3491,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z4050,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1637 u128 128),Z2570⟩,⟨⟨Z527,Z3742,Z527,Z527⟩,⟨(R u57 Z1223 57),Z4120,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1892,Z2700⟩,⟨⟨(R u7 Z701 7),Z3906,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1407,Z2126,Z2853⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3257,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,(R Z3995 u107 107),Z939,Z939⟩,Z1538,Z2396⟩,⟨⟨(R u1 Z373 1),Z3550,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1100 70),(R (R Z4067 u27 27) u107 107),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1681 65),Z2626⟩,⟨⟨(R Z578 u108 108),Z3787,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1277,Z4138,Z1277,Z1277⟩,(R Z1952 u118 118),(R u54 Z2754 54)⟩,⟨⟨(R Z761 u48 48),Z3925,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1423,(R u44 Z2179 44),Z2904⟩⟩,⟨⟨⟨Z163,Z3335,Z163,Z163⟩,⟨Z976,Z4016,Z976,Z976⟩,Z1572,(R u112 Z2476 112)⟩,⟨⟨Z424,Z3610,Z424,Z424⟩,⟨(R u71 Z1146 71),Z4085,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1742 u100 100),Z2652⟩,⟨⟨Z619,Z3837,Z619,Z619⟩,⟨Z1349,Z4161,Z1349,Z1349⟩,(R u71 Z2000 71),Z2806⟩,⟨⟨(R u65 Z821 65),Z3944,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1465,Z2283,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3390,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,(R Z4033 u27 27),Z1003,Z1003⟩,(R Z1610 u64 64),(R u57 Z2506 57)⟩,⟨⟨Z466,Z3684,Z466,Z466⟩,⟨Z1189,(R Z4102 u100 100),Z1189,Z1189⟩,Z1822,Z2674⟩,⟨⟨(R u70 Z664 70),Z3877,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,(R u57 Z2072 57),Z2833⟩,⟨⟨Z860,(R Z3960 u107 107),Z860,Z860⟩,Z1491,(R Z2323 u125 125),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z3982,Z905,Z905⟩,Z1522,Z2363⟩,⟨⟨(R u71 Z313 71),Z3505,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z4054,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1644 1),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R u44 Z542 44),Z3756,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u57 Z1235 57),(R Z4125 u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1905,(R u54 Z2707 54)⟩,⟨⟨(R u71 Z717 71),(R Z3910 u27 27),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1411,(R Z2142 u58 58),Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3261 u125 125) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z948,Z4002,Z948,Z948⟩,Z1550,(R Z2404 u48 48)⟩,⟨⟨(R u1 Z386 1),Z3568,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1116 7),(R Z4072 u27 27),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1687,Z2639⟩,⟨⟨Z593,Z3810,Z593,Z593⟩,⟨(R Z1294 u58 58),Z4149,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1967 7),(R u54 Z2760 54)⟩,⟨⟨(R u112 Z778 112),Z3929,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1427,(R u44 Z2226 44),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3352,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z981,(R Z4020 u100 100),Z981,Z981⟩,Z1578,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z440,Z3616,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4089,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1747,Z2656⟩,⟨⟨(R Z628 u69 69),Z3858,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1356,Z4165,Z1356,Z1356⟩,Z2005,Z2812⟩,⟨⟨(R u65 Z830 65),Z3948,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1476 u125 125),Z2301,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3415,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z4037,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1614,(R u121 Z2522 121)⟩,⟨⟨Z473,Z3708,Z473,Z473⟩,⟨Z1194,(R Z4107 u100 100),Z1194,Z1194⟩,Z1866,Z2680⟩,⟨⟨(R u70 Z673 70),Z3881,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u57 Z2080 57),Z2837⟩,⟨⟨Z873,Z3966,Z873,Z873⟩,Z1496,(R Z2328 u125 125),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3232 u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z3987,Z925,Z925⟩,Z1528,(R u112 Z2368 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3512,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4059,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u1 Z1656 1),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z556,Z3767,Z556,Z556⟩,⟨(R u121 Z1252 121),(R Z4129 u107 107),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u54 (R u6 Z1924 6) 54),Z2739⟩,⟨⟨(R u71 Z726 71),Z3914,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1415,(R (R Z2164 u108 108) u122 122),(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z4007,Z952,Z952⟩,Z1563,(R u112 Z2416 112)⟩,⟨⟨(R u65 Z402 65),Z3585,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1124 7),(R Z4076 u27 27),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1707,Z2644⟩,⟨⟨(R Z602 u5 5),Z3823,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1306,Z4153,Z1306,Z1306⟩,(R u7 Z1978 7),(R u54 Z2765 54)⟩,⟨⟨Z792,Z3933,Z792,Z792⟩,Z1452,(R u44 Z2233 44),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3376,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z988,Z4025,Z988,Z988⟩,Z1583,(R u57 Z2490 57)⟩,⟨⟨Z450,Z3623,Z450,Z450⟩,⟨Z1163,Z4093,Z1163,Z1163⟩,Z1760,Z2660⟩,⟨⟨(R u6 Z642 6),Z3862,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1368,(R u112 Z2039 112),Z2817⟩,⟨⟨(R u65 Z837 65),Z3952,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1480 u125 125),Z2306,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3443,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,Z4042,Z1034,Z1034⟩,Z1621,(R u121 Z2529 121)⟩,⟨⟨Z501,Z3719,Z501,Z501⟩,⟨Z1202,(R Z4111 u100 100),Z1202,Z1202⟩,Z1879,Z2688⟩,⟨⟨(R u70 Z679 70),Z3886,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1394,(R u121 Z2098 121),Z2841⟩,⟨⟨Z880,Z3970,Z880,Z880⟩,Z1505,Z2339,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3236 u59 59) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,(R Z3991 u100 100),Z931,Z931⟩,Z1532,Z2374⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3521,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),(R Z4063 u27 27),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),(R Z2618 u59 59)⟩,⟨⟨Z574,Z3778,Z574,Z574⟩,⟨(R u121 Z1260 121),Z4134,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1940 70),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3918,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1419,(R Z2168 u122 122),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3325,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z966,Z4011,Z966,Z966⟩,Z1567,(R Z2434 u107 107)⟩,⟨⟨(R u65 Z411 65),Z3595,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1130 7),(R Z4080 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1725,Z2648⟩,⟨⟨Z612,Z3829,Z612,Z612⟩,⟨(R Z1318 u122 122),Z4157,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1993 71),(R u54 Z2770 54)⟩,⟨⟨(R u1 Z804 1),Z3937,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1457,(R u44 Z2243 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3384,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z4029,Z998,Z998⟩,Z1587,(R u57 Z2499 57)⟩,⟨⟨Z457,Z3658,Z457,Z457⟩,⟨Z1181,Z4098,Z1181,Z1181⟩,(R (R Z1796 u100 100) u107 107),Z2664⟩,⟨⟨(R u6 Z651 6),Z3873,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1372,(R Z2060 u100 100),Z2821⟩,⟨⟨Z849,(R Z3956 u100 100),Z849,Z849⟩,Z1486,Z2313,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3469,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z4046,Z1041,Z1041⟩,Z1630,Z2541⟩,⟨⟨(R Z522 u107 107),Z3733,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1212,Z4116,Z1212,Z1212⟩,Z1884,(R Z2696 u100 100)⟩,⟨⟨(R u7 Z694 7),Z3901,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1403,(R Z2112 u107 107),Z2846⟩,⟨⟨Z889,Z3974,Z889,Z889⟩,Z1511,(R Z2355 u48 48),(R u57 Z3124 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z3979,Z897,Z897⟩,Z1517,Z2360⟩,⟨⟨(R u71 Z310 71),Z3495,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),(R Z4051 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1638 u128 128),Z2571⟩,⟨⟨(R u44 Z531 44),Z3746,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1225 57),Z4121,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1895,(R u54 Z2701 54)⟩,⟨⟨(R u7 Z703 7),Z3907,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1408,(R u44 Z2128 44),Z2854⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3258 u125 125) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,(R Z3996 u107 107),Z942,Z942⟩,Z1543,Z2398⟩,⟨⟨(R u1 Z376 1),Z3563,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1105 u118 118),(R Z4068 u27 27),(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u65 Z1682 65),Z2627⟩,⟨⟨(R Z579 u108 108),Z3789,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1291 u58 58),Z4139,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1958,(R u54 Z2755 54)⟩,⟨⟨(R u112 Z769 112),Z3926,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1424,Z2181,(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3337,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z977,(R Z4017 u27 27),Z977,Z977⟩,Z1573,(R (R u112 (R Z2482 u108 108) 112) u128 128)⟩,⟨⟨Z431,Z3613,Z431,Z431⟩,⟨(R u71 Z1148 71),Z4086,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1743 u100 100),Z2653⟩,⟨⟨Z622,Z3839,Z622,Z622⟩,⟨Z1353,Z4162,Z1353,Z1353⟩,(R u71 Z2002 71),Z2807⟩,⟨⟨(R u65 Z824 65),Z3945,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,Z2289,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3408,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z4034,Z1004,Z1004⟩,(R Z1611 u64 64),Z2511⟩,⟨⟨Z468,Z3689,Z468,Z468⟩,⟨Z1190,(R (R Z4103 u100 100) u107 107),Z1190,Z1190⟩,Z1852,Z2675⟩,⟨⟨(R u70 Z667 70),Z3878,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,(R u57 Z2074 57),Z2834⟩,⟨⟨Z863,Z3961,Z863,Z863⟩,Z1492,(R Z2325 u125 125),(R (R Z3102 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3210 u118 118) u122 122) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z3984,Z911,Z911⟩,Z1523,Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3508,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z4056,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1647 1),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R u44 Z543 44),Z3757,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u121 Z1246 121),(R Z4126 u107 107),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u54 (R u6 Z1915 6) 54),Z2713⟩,⟨⟨(R u71 Z720 71),Z3911,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1412,Z2150,Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3263 u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z949,Z4003,Z949,Z949⟩,(R Z1555 u27 27),(R u112 Z2410 112)⟩,⟨⟨Z391,Z3569,Z391,Z391⟩,⟨(R u7 Z1118 7),(R Z4073 u27 27),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1693,Z2641⟩,⟨⟨Z596,Z3811,Z596,Z596⟩,⟨(R Z1295 u58 58),Z4150,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1968 7),(R u54 Z2761 54)⟩,⟨⟨(R u112 Z781 112),Z3930,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1428,(R u44 Z2227 44),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3372,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z984,Z4021,Z984,Z984⟩,Z1579,(R (R u112 (R Z2486 u108 108) 112) u128 128)⟩,⟨⟨Z442,Z3617,Z442,Z442⟩,⟨(R u71 Z1155 71),(R Z4090 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1749,Z2657⟩,⟨⟨Z633,Z3859,Z633,Z633⟩,⟨Z1357,Z4166,Z1357,Z1357⟩,Z2011,Z2813⟩,⟨⟨(R u65 Z832 65),(R Z3949 u27 27),(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1477 u125 125),Z2302,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3417,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1027 u5 5),(R Z4038 u107 107),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,(R u121 Z2523 121)⟩,⟨⟨Z474,Z3710,Z474,Z474⟩,⟨Z1196,(R Z4108 u100 100),Z1196,Z1196⟩,Z1869,Z2682⟩,⟨⟨(R u70 Z674 70),Z3882,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u57 Z2081 57),Z2838⟩,⟨⟨Z875,Z3967,Z875,Z875⟩,Z1497,Z2329,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3233 u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z3988,Z926,Z926⟩,Z1529,(R u112 Z2369 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3514,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4060,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u1 Z1659 1),Z2594⟩,⟨⟨Z558,Z3771,Z558,Z558⟩,⟨(R u121 Z1255 121),(R Z4130 u107 107),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u54 (R u6 Z1925 6) 54),Z2742⟩,⟨⟨(R u71 Z727 71),(R Z3915 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1416,(R Z2165 u108 108),(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z953,Z4008,Z953,Z953⟩,Z1564,(R u112 Z2418 112)⟩,⟨⟨(R u65 Z403 65),Z3589,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1126 7),Z4077,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1710,Z2645⟩,⟨⟨Z607,Z3824,Z607,Z607⟩,⟨Z1307,Z4154,Z1307,Z1307⟩,Z1979,(R u54 Z2766 54)⟩,⟨⟨(R u1 Z795 1),Z3934,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1453,(R u44 Z2237 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3378,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z990,Z4026,Z990,Z990⟩,Z1584,(R u57 Z2493 57)⟩,⟨⟨Z451,Z3627,Z451,Z451⟩,⟨Z1168,Z4095,Z1168,Z1168⟩,Z1763,Z2661⟩,⟨⟨(R u6 Z644 6),Z3864,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1369,Z2040,Z2818⟩,⟨⟨Z840,Z3953,Z840,Z840⟩,Z1481,Z2307,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3445,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z4043,Z1035,Z1035⟩,Z1624,(R u121 Z2531 121)⟩,⟨⟨Z503,Z3722,Z503,Z503⟩,⟨Z1204,(R Z4112 u100 100),Z1204,Z1204⟩,Z1880,Z2691⟩,⟨⟨Z682,Z3896,Z682,Z682⟩,Z1395,(R u121 Z2100 121),Z2843⟩,⟨⟨Z882,Z3971,Z882,Z882⟩,Z1508,Z2346,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3237 u59 59),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,(R Z3992 u100 100),Z933,Z933⟩,Z1533,Z2382⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3524,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),(R Z4064 u27 27),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1675 65),(R Z2619 u59 59)⟩,⟨⟨(R Z575 u108 108),Z3780,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1261 121),Z4135,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1944 70),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z735,(R Z3919 u107 107),Z735,Z735⟩,Z1420,(R (R Z2169 u108 108) u122 122),Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3328,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,Z4012,Z973,Z973⟩,Z1569,(R u112 Z2463 112)⟩,⟨⟨(R u65 Z412 65),Z3596,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1139 71),Z4081,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1727,Z2649⟩,⟨⟨Z613,Z3830,Z613,Z613⟩,⟨(R Z1319 u122 122),Z4158,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1994 71),(R u54 Z2771 54)⟩,⟨⟨(R u1 Z806 1),Z3938,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1459,(R (R u44 Z2249 44) u48 48),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3385,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1000,Z4030,Z1000,Z1000⟩,Z1592,(R u57 Z2502 57)⟩,⟨⟨Z459,Z3661,Z459,Z459⟩,⟨Z1184,Z4099,Z1184,Z1184⟩,(R (R Z1797 u100 100) u107 107),Z2665⟩,⟨⟨(R u6 Z653 6),Z3874,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1373,Z2064,Z2823⟩,⟨⟨Z854,Z3957,Z854,Z854⟩,Z1487,Z2315,Z3087⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3470,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z4047,Z1043,Z1043⟩,Z1634,(R u54 Z2548 54)⟩,⟨⟨(R Z524 u107 107),Z3735,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1213,Z4117,Z1213,Z1213⟩,Z1886,(R Z2697 u100 100)⟩,⟨⟨(R u7 Z695 7),Z3903,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1404,Z2117,Z2847⟩,⟨⟨Z892,Z3975,Z892,Z892⟩,Z1512,(R u112 Z2356 112),Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464998 ok2464998)
