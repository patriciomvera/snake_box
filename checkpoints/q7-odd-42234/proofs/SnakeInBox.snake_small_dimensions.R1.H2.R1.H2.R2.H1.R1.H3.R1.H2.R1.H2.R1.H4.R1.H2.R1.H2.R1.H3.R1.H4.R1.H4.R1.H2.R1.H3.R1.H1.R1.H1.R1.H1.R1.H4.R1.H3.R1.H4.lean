import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2458773 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 811059) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 3383707) (lf 11476967587) (lf 11476967587)) (lf 8523341871) (lf 123709622493337)) (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 828759099802157192) (lf 15033491552) (lf 828759099802157192) (lf 828759099802157192)) (lf 56629748359235) (lf 12913288357382309134366)) (node (node (lf 2080579607) (lf 3244331) (lf 2080579607) (lf 2080579607)) (node (lf 16040452267) (lf 125355600674856) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 6778806309)) (node (node (lf 6241361941) (lf 3473751) (lf 6241361941) (lf 6241361941)) (node (lf 8120639513) (lf 126458870415456) (lf 8120639513) (lf 8120639513)) (lf 12544200349672429731908) (lf 59930565189709))) (node (node (node (lf 873787397950718084) (lf 141303956054201) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 11274616837) (lf 125905424130211) (lf 125905424130211)) (lf 4228358201) (lf 122060556427466)) (node (node (lf 270353) (lf 3178765) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 11275477032) (lf 102816082649251) (lf 102816082649251)) (lf 127007486173379) (lf 9371954918371161129118)) (node (node (lf 48930482233367) (lf 3424567) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557187603) (lf 138550545711156) (lf 3557187603) (lf 3557187603)) (lf 5436465227) (lf 7449927751)) (node (node (lf 2214846487) (lf 3260771) (lf 2214846487) (lf 2214846487)) (node (lf 11584834533905444192282) (lf 139653681234026) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 52232775721043) (lf 139104127639725))) (node (node (node (lf 1237127) (lf 139104060407996) (lf 1237127) (lf 1237127)) (node (lf 6912532515) (lf 15301640197) (lf 6912532515) (lf 6912532515)) (lf 5033746499) (lf 123709890978005)) (node (node (lf 10134659219) (lf 3162391) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 15302008932) (lf 7315267629) (lf 7315267629)) (lf 119311039013061) (lf 123710025212113)) (node (node (lf 6789122479188201341064) (lf 3547567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 123158724870216) (lf 101716973625493) (lf 101716973625493)) (lf 16040714443) (lf 8121016393)) (node (node (lf 14966579355) (lf 3178861) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 53332287348821) (lf 69826438291503))) (node (node (node (lf 630829) (lf 140203773386943) (lf 630829) (lf 630829)) (node (lf 3288670245) (lf 10201653272) (lf 3288670245) (lf 3288670245)) (lf 97926681115943859833552900) (lf 9298167940976811344076)) (node (node (lf 99516071190675) (lf 3178785) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 117657945423896) (lf 3288719403) (lf 3288719403)) (lf 120410282221763) (lf 9445746397716005191840)) (node (node (lf 120407194820755) (lf 3244363) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825639449) (lf 14631485526) (lf 3825639449) (lf 3825639449)) (lf 8265082710607389065360) (lf 13355938164705535475754)) (node (node (lf 725166411895472272) (lf 3408249) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021021) (lf 66526963769417) (lf 17248936173)))) (node (node (node (node (lf 286739) (lf 2040039) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3506559) (lf 29139809902627) (lf 29139809902627)) (lf 8523341883) (lf 136904298930377)) (node (node (lf 1302673) (lf 3326211) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 15436144742) (lf 58827831877675) (lf 58827831877675)) (lf 47834057990211) (lf 123710025195679)) (node (node (lf 5838725143) (lf 3211569) (lf 5838725143) (lf 5838725143)) (node (lf 8781505959783715651750) (lf 138549740404776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432139) (lf 7315693637)) (node (node (lf 10537361557) (lf 3277149) (lf 10537361557) (lf 10537361557)) (node (lf 136901614280857) (lf 139653010145376) (lf 136901614280857) (lf 136901614280857)) (lf 12544200349672429617172) (lf 68726792429645))) (node (node (node (lf 303109) (lf 208915598770268) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 12482723845) (lf 99517413531813) (lf 99517413531813)) (lf 4094042145) (lf 122060489179290)) (node (node (lf 1319057) (lf 3293453) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 12483436602) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466157489704943750) (lf 53332690051161)) (node (node (lf 84628054252200188107210772) (lf 3359035) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959840803) (lf 117660227125306) (lf 3959840803) (lf 3959840803)) (lf 5302214727) (lf 61029808365607)) (node (node (lf 4228112411) (lf 3424613) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 52232641372183) (lf 16980484301))) (node (node (node (lf 40134926082057) (lf 210015244632158) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 15704342533) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 121510733455565)) (node (node (lf 1220629) (lf 3375385) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 15704662122) (lf 11879686315) (lf 11879686315)) (lf 972891882211819716) (lf 141302345490641)) (node (node (lf 7969822190145161576584) (lf 3178821) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101167217803412) (lf 136352864600136) (lf 101167217803412) (lf 101167217803412)) (lf 8781650092566125297862) (lf 8120999977)) (node (node (lf 8191210140627843104918) (lf 3285391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074925) (lf 53332287348809) (lf 16040943823))) (node (node (node (lf 1679505) (lf 141304359002337) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 12080701492) (lf 101716705222823) (lf 101716705222823)) (lf 125907840311491) (lf 9298154428528259072156)) (node (node (lf 117110136283283) (lf 3424547) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 126454038577176) (lf 3154468903) (lf 3154468903)) (lf 129206509461699) (lf 6913040483)) (node (node (lf 981871590655615122) (lf 3211601) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 991289) (lf 128657222615126) (lf 991289) (lf 991289)) (lf 5839151171) (lf 13355938164155175485482)) (node (node (lf 1008894837687255184) (lf 3506553) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1135011022429913260) (lf 123709622509781) (lf 17248936113)))) (node (node (node (node (lf 1335429) (lf 1892567) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 1089543) (lf 29140078370853) (lf 29140078370853)) (lf 8523341855) (lf 9150593986187843240136)) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 16644104312) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98531217785703672605851654) (lf 140202833862863)) (node (node (lf 118208171548823) (lf 3375413) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215841098488869093392) (lf 116560312827956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14027432133) (lf 130307497435301)) (node (node (lf 12684894365) (lf 3277151) (lf 12684894365) (lf 12684894365)) (node (lf 136351858458776) (lf 138553766936676) (lf 136351858458776) (lf 136351858458776)) (lf 121510330671253) (lf 15906726117))) (node (node (node (lf 1351813) (lf 1711436585126035516) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 14227767301) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969645944864) (lf 53332555767837)) (node (node (lf 1543675923) (lf 3244303) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 14228267092) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 40136939708425) (lf 53332689952801)) (node (node (lf 101715094462601) (lf 3178813) (lf 101715094462601) (lf 101715094462601)) (node (lf 29140480991253) (lf 126456320278586) (lf 29140480991253) (lf 29140480991253)) (lf 7449862223) (lf 16040911047)) (node (node (lf 6375858207) (lf 3424615) (lf 6375858207) (lf 6375858207)) (lf 103366643761306) (lf 12617996333166656798742) (lf 9298226494919463764140))) (node (node (node (lf 6198790635083801870468) (lf 1720444884026638398) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035923583082487942) (lf 16912449541) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 46734143692867) (lf 139103053766813)) (node (node (lf 29139004497941) (lf 3522841) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 16912621692) (lf 11879686309) (lf 11879686309)) (lf 972891882211819656) (lf 141302345474265)) (node (node (lf 1270046982634954770) (lf 3162439) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1396149973103820838) (lf 14631469140) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 12396576851988690042896) (lf 1621361843262521384)) (node (node (lf 6509830175) (lf 3359091) (lf 6509830175) (lf 6509830175)) (lf 8389107741) (lf 48934106505241) (lf 16040911023))) (node (node (node (lf 1417373) (lf 17249050873) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 13422878792) (lf 97318121808009) (lf 97318121808009)) (lf 125908377215173) (lf 69825498701911)) (node (node (lf 117110136348821) (lf 3162407) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 139648178307096) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 7181492323)) (node (node (lf 2214830107) (lf 3375445) (lf 2214830107) (lf 2214830107)) (node (lf 3825639465) (lf 15034171488) (lf 3825639465) (lf 3825639465)) (lf 51133264076883) (lf 131407411765419)) (node (node (lf 6644080675) (lf 3375485) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 123709622509769) (lf 17248690353)))) (node (node (node (node (lf 1597575) (lf 206716306915384) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1089553) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139650796044462) (lf 122610379350219)) (node (node (lf 1695919) (lf 3178761) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 17046757502) (lf 129204361732267) (lf 129204361732267)) (lf 127007083520195) (lf 122610245099679)) (node (node (lf 963857191877664902) (lf 3506485) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 797232803100295312) (lf 125356405981236) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906480325) (lf 129757741613220)) (node (node (lf 14832607389) (lf 3408225) (lf 14832607389) (lf 14832607389)) (node (lf 11584834534455804051498) (lf 138553901154406) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 118761551593620) (lf 139104127639781))) (node (node (node (lf 188423) (lf 141304224522429) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1785861) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 1812127763) (lf 3178773) (lf 1812127763) (lf 1812127763)) (node (lf 4094009387) (lf 1786001) (lf 4094009387) (lf 4094009387)) (lf 114912455614661) (lf 12986944728738600452128)) (node (node (lf 119307280490633) (lf 3408193) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363446580124630417428) (lf 139650460008506) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966989007) (lf 130857387475110)) (node (node (lf 12819112095) (lf 3359083) (lf 12819112095) (lf 12819112095)) (lf 4094124077) (lf 14967038103) (lf 61030076833839))) (node (node (node (lf 368657) (lf 141304358887647) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 1187847) (lf 22542605918217) (lf 22542605918217)) (lf 55531042054213) (lf 139103322218701)) (node (node (lf 83417800140907063963435012) (lf 3277083) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 98966247473176) (lf 15906218149) (lf 15906218149)) (lf 1486230763086635074) (lf 141302345474209)) (node (node (lf 102814874558611) (lf 3424585) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396149972701069334) (lf 128657088397396) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 123709085556937) (lf 59930565173291)) (node (node (lf 87046200935750735069642768) (lf 3506547) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665325) (lf 53332287332377) (lf 131407411994799))) (node (node (node (lf 253969) (lf 1157564759124410592) (lf 253969) (lf 253969)) (node (lf 828759099802173604) (lf 14362402902) (lf 828759099802173604) (lf 828759099802173604)) (lf 8412670172895966150788) (lf 69825364418639)) (node (node (lf 7822230220957885309060) (lf 3424553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 116559507521576) (lf 12819243183) (lf 12819243183)) (lf 6241755211) (lf 7181459491)) (node (node (lf 2214830101) (lf 3539285) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 16644784248) (lf 66524279119913) (lf 66524279119913)) (lf 51132995624981) (lf 129758144315562)) (node (node (lf 3422904355) (lf 3473789) (lf 3422904355) (lf 3422904355)) (lf 8523341883) (lf 119311441666201) (lf 1153052362329948336))))) (node (node (node (node (node (lf 548869) (lf 679987) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 3408255) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 136903762026697)) (node (node (lf 647199) (lf 3227907) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 15301640199) (lf 1400875) (lf 1400875)) (lf 47834058006599) (lf 123710025195735)) (node (node (lf 47830836387863) (lf 3260715) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 126455112319016) (lf 12819226791) (lf 12819226791)) (lf 6241755205) (lf 59930162520133)) (node (node (lf 6241624093) (lf 3490135) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 128657893703776) (lf 66524279021593) (lf 66524279021593)) (lf 12544200349672429731860) (lf 59930565189677))) (node (node (node (lf 1089541) (lf 140754200232120) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 11275378728) (lf 99517413499043) (lf 99517413499043)) (lf 4228358177) (lf 999920078253801626)) (node (node (lf 401425) (lf 3195149) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 12080021521) (lf 129204361715875) (lf 129204361715875)) (lf 7896134315035445444742) (lf 9371954918370892693662)) (node (node (lf 48932092846103) (lf 3473719) (lf 48932092846103) (lf 48932092846103)) (node (lf 483379) (lf 139650057355316) (lf 483379) (lf 483379)) (lf 5436465223) (lf 7449927719)) (node (node (lf 4228128799) (lf 3309923) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559979) (lf 138555109113976) (lf 105016045559979) (lf 105016045559979)) (lf 52232775720983) (lf 16980484325))) (node (node (node (lf 1368199) (lf 1153060608667254972) (lf 1368199) (lf 1368199)) (node (lf 6912598055) (lf 15301910628) (lf 6912598055) (lf 6912598055)) (lf 6644359235) (lf 123709890977997)) (node (node (lf 10403094675) (lf 3211543) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 15435874321) (lf 4094009381) (lf 4094009381)) (lf 114912455598217) (lf 141302345490653)) (node (node (lf 7969714099905612644488) (lf 3391811) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 125357748158536) (lf 103915996881045) (lf 103915996881045)) (lf 14966972615) (lf 8121016361)) (node (node (lf 12819095703) (lf 3195245) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 48934106603593) (lf 13503516619794991923246))) (node (node (node (lf 9887797121271134814212) (lf 1153061708313116862) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288670217) (lf 11274616839) (lf 3288670217) (lf 3288670217)) (lf 117111478853827) (lf 8265136760400524181660)) (node (node (lf 117108257235091) (lf 3211553) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 14630977560) (lf 3288719399) (lf 3288719399)) (lf 129206375243971) (lf 9445746397716005126304)) (node (node (lf 120409073901723) (lf 3342667) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639541) (lf 123159664394326) (lf 8120639541) (lf 8120639541)) (lf 5839167571) (lf 109411845445267746617638954)) (node (node (lf 8264866511433774596240) (lf 3424633) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100905971885) (lf 53332287234073) (lf 16040960209)))) (node (node (node (node (lf 548883) (lf 2040023) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3539327) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705583) (lf 123709622395033)) (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 58827026554915) (lf 15704342535) (lf 58827026554915) (lf 58827026554915)) (lf 56630687883331) (lf 123710025162959)) (node (node (lf 84023517438318590189256710) (lf 3244337) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 139649252048936) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 7315693605)) (node (node (lf 12684861595) (lf 3342685) (lf 12684861595) (lf 12684861595)) (node (lf 136901614182553) (lf 126459138850916) (lf 136901614182553) (lf 136901614182553)) (lf 121510599237829) (lf 68726792429613))) (node (node (node (lf 565253) (lf 208915598770236) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 12483338298) (lf 125905692598437) (lf 125905692598437)) (lf 11806195463340117327904) (lf 1810525)) (node (node (lf 1450129) (lf 3326221) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 13422362641) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 53332690051153)) (node (node (lf 84628054252196339615170568) (lf 3391803) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3959840787) (lf 14631256122) (lf 3959840787) (lf 3959840787)) (lf 6375989323) (lf 56631493189671)) (node (node (lf 6375596059) (lf 3457381) (lf 6375596059) (lf 6375596059)) (lf 104466222637226) (lf 12617996333166656897094) (lf 16980484269))) (node (node (node (lf 79790579942186610048679940) (lf 210015244632126) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 15704563818) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 139103053766869)) (node (node (lf 29138736029715) (lf 3408153) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 16643981329) (lf 11611234469) (lf 11611234469)) (lf 7969930299079227113608) (lf 123710025113761)) (node (node (lf 7969822190145161560200) (lf 3195205) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103366241058964) (lf 138551887888456) (lf 103366241058964) (lf 103366241058964)) (lf 1712209) (lf 6778593321)) (node (node (lf 1318945) (lf 3309935) (lf 1318945) (lf 1318945)) (lf 4094074909) (lf 66526963769431) (lf 16040943791))) (node (node (node (lf 1286277) (lf 17249067257) (lf 1286277) (lf 1286277)) (node (lf 97318121824393) (lf 12482723847) (lf 97318121824393) (lf 97318121824393)) (lf 125908377182403) (lf 9298167940976408625308)) (node (node (lf 99516339658901) (lf 3522851) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 128653061865496) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 7181475939)) (node (node (lf 981886983952629915) (lf 3244369) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825541145) (lf 136353804124246) (lf 3825541145) (lf 3825541145)) (lf 5839151123) (lf 131407546245323)) (node (node (lf 1335331) (lf 3539321) (lf 1335331) (lf 1335331)) (lf 1135011022429913244) (lf 119311441764553) (lf 17248919761)))) (node (node (node (node (lf 1597573) (lf 139654621610198) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 1106053) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866543) (lf 9150593986187843240088)) (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 16912449543) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217821735768159698950) (lf 140202833862815)) (node (node (lf 118208171532435) (lf 3391797) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702701) (lf 117659824472116) (lf 11879702701) (lf 11879702701)) (lf 14832771277) (lf 15839568068)) (node (node (lf 14832378013) (lf 3318163) (lf 14832378013) (lf 14832378013)) (node (lf 136351858360472) (lf 139653278580836) (lf 136351858360472) (lf 136351858360472)) (lf 120960776315076) (lf 16980484331))) (node (node (node (lf 1613957) (lf 1711436585126035516) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 14228168788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441185969377509408) (lf 68725987057741)) (node (node (lf 1812111379) (lf 3260687) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 14362001425) (lf 1417261) (lf 1417261)) (lf 48933703852103) (lf 53332555800609)) (node (node (lf 119309428007063) (lf 3277117) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661720085) (lf 128655343566906) (lf 33538661720085) (lf 33538661720085)) (lf 100949364644900102929465414) (lf 16040911015)) (node (node (lf 86441664369572614550798358) (lf 3457383) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 104466155389082) (lf 12617996332616565440534) (lf 1957999))) (node (node (node (lf 7379382255801213173892) (lf 1720444884026638398) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035923583015338118) (lf 16912523388) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 46734412128323) (lf 123709890928845)) (node (node (lf 46731190542357) (lf 3162395) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 17046683665) (lf 12685025453) (lf 12685025453)) (lf 972891882211803272) (lf 123709890961569)) (node (node (lf 1270046982769172498) (lf 3211591) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1396149973103820822) (lf 123159530176596) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 123709085573321) (lf 1925227)) (node (node (lf 2214830105) (lf 3391859) (lf 2214830105) (lf 2214830105)) (lf 68723570810925) (lf 66526426882073) (lf 17114718415))) (node (node (node (lf 1679517) (lf 141304224751841) (lf 1679517) (lf 1679517)) (node (lf 101716168319113) (lf 14227767303) (lf 101716168319113) (lf 101716168319113)) (lf 125908377247941) (lf 53332690001951)) (node (node (lf 6641530511650192507012) (lf 3211559) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 98967321215016) (lf 7449600047) (lf 7449600047)) (lf 1053962173398221003) (lf 6913024067)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (node (lf 3825639449) (lf 15302606948) (lf 3825639449) (lf 3825639449)) (lf 48933972369477) (lf 130857723322570)) (node (node (lf 2886000675) (lf 3391869) (lf 2886000675) (lf 2886000675)) (lf 516155) (lf 136904298930391) (lf 140753462198480)))) (node (node (node (node (lf 1335443) (lf 17249018073) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1187973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139650796044446) (lf 122610379350171)) (node (node (lf 927837191354318982) (lf 3211529) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 10200743953) (lf 102815948431523) (lf 102815948431523)) (lf 118211393167559) (lf 140202699612367)) (node (node (lf 963857191810515078) (lf 3522869) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 434227) (lf 126455917625396) (lf 434227) (lf 434227)) (lf 15906611405) (lf 129757741613220)) (node (node (lf 8117414157133615939732) (lf 3440993) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11584834534455804051482) (lf 139653412798566) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 120960574849172) (lf 130307900350669))) (node (node (node (lf 319495) (lf 140754468831452) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 1785989) (lf 2751782947) (lf 2751782947)) (lf 5033730115) (lf 12839366271999003951132)) (node (node (lf 3422740499) (lf 3195157) (lf 3422740499) (lf 3422740499)) (node (lf 7315234859) (lf 15033171985) (lf 7315234859) (lf 7315234859)) (lf 119310502125765) (lf 12986944728738332016672)) (node (node (lf 119309428007061) (lf 3440961) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464594523139899412) (lf 116561655005256) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040730831) (lf 8121016421)) (node (node (lf 14966595743) (lf 3391851) (lf 14966595743) (lf 14966595743)) (lf 4094124061) (lf 14430036119) (lf 69826438324303))) (node (node (node (lf 630801) (lf 141304358756543) (lf 630801) (lf 630801)) (node (lf 2751782949) (lf 1105937) (lf 2751782949) (lf 2751782949)) (lf 55531042086981) (lf 139103322218653)) (node (node (lf 83418980732527781374738436) (lf 3391773) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 102264782405656) (lf 15906349229) (lf 15906349229)) (lf 1486246156383649867) (lf 141302345375905)) (node (node (lf 120407060603027) (lf 3457353) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515577) (lf 136353669906516) (lf 1515577) (lf 1515577)) (lf 14027432137) (lf 59930564976683)) (node (node (lf 123705863954589) (lf 3539315) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665309) (lf 66526426865737) (lf 140203773485263))) (node (node (node (lf 385041) (lf 3162371) (lf 385041) (lf 385041)) (node (lf 792726454291169416) (lf 1785863) (lf 792726454291169416) (lf 792726454291169416)) (lf 8412670172896167501956) (lf 69825364418591)) (node (node (lf 1237015) (lf 3457321) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 117659019165736) (lf 16040468655) (lf 16040468655)) (lf 7315497035) (lf 106993846205060452603936802)) (node (node (lf 4093911069) (lf 3359063) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119897) (lf 16913219708) (lf 66524279119897) (lf 66524279119897)) (lf 51133264076869) (lf 130857655943338)) (node (node (lf 6644129827) (lf 3506557) (lf 6644129827) (lf 6644129827)) (lf 516143) (lf 136903762043033) (lf 140753461969072))))) (node (node (node (node (node (lf 155655) (lf 203416228479026) (lf 155655) (lf 155655)) (node (lf 93469629776035) (lf 3441023) (lf 93469629776035) (lf 93469629776035)) (lf 4228341807) (lf 119311307448473)) (node (node (lf 647215) (lf 3260675) (lf 647215) (lf 647215)) (node (lf 32438747504683) (lf 15301927012) (lf 32438747504683) (lf 32438747504683)) (lf 56630151028807) (lf 123710025195727)) (node (node (lf 5838675991) (lf 3309867) (lf 5838675991) (lf 5838675991)) (node (lf 16040452263) (lf 128654135607336) (lf 16040452263) (lf 16040452263)) (lf 7315497029) (lf 59930162520101)) (node (node (lf 85837127663781805736280084) (lf 3178845) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973658265) (lf 136354475212896) (lf 101716973658265) (lf 101716973658265)) (lf 12544182333624451366932) (lf 68726792478797))) (node (node (node (lf 73733) (lf 2072701) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 12080021509) (lf 125905692565667) (lf 125905692565667)) (lf 4228325409) (lf 122060556427418)) (node (node (lf 663569) (lf 3244301) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 12080783412) (lf 129205167055019) (lf 129205167055019)) (lf 8486430125394151096454) (lf 9371950412022486253726)) (node (node (lf 48930482233365) (lf 3506487) (lf 48930482233365) (lf 48930482233365)) (node (lf 417827) (lf 109963645616186) (lf 417827) (lf 417827)) (lf 6376005711) (lf 6912794663)) (node (node (lf 6375612447) (lf 3375461) (lf 6375612447) (lf 6375612447)) (node (lf 103916399583387) (lf 139654620758136) (lf 103916399583387) (lf 103916399583387)) (lf 52232641470487) (lf 15906676941))) (node (node (node (lf 1630343) (lf 2089087) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 15435874309) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97322144410151951708749891) (lf 139103322218715)) (node (node (lf 10403111059) (lf 3227927) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 15436226662) (lf 7315234853) (lf 7315234853)) (lf 119310502109321) (lf 123710025179345)) (node (node (lf 7969822190145161576596) (lf 3457347) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103366442524836) (lf 126457259802696) (lf 103366442524836) (lf 103366442524836)) (lf 16040714439) (lf 6912811049)) (node (node (lf 14966579351) (lf 3309933) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 66526426882133) (lf 16040943847))) (node (node (node (lf 1286289) (lf 141304359002361) (lf 1286289) (lf 1286289)) (node (lf 89462576903014139050622984) (lf 11275395112) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125907571876035) (lf 9298167940976811344028)) (node (node (lf 99516339626131) (lf 3277089) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 123155503644696) (lf 4228259887) (lf 4228259887)) (lf 129207314784459) (lf 9445746397715736690848)) (node (node (lf 120409073868947) (lf 3490127) (lf 120409073868947) (lf 120409073868947)) (node (lf 466985) (lf 125358687682646) (lf 466985) (lf 466985)) (lf 5704933443) (lf 13355938164705535279146)) (node (node (lf 1008894837821505680) (lf 3449251) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100905971869) (lf 66526963769369) (lf 16040960177)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089191) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078338083) (lf 57349) (lf 29140078338083) (lf 29140078338083)) (lf 69823216705567) (lf 136904298930329)) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 15704580202) (lf 58827831894059) (lf 58827831894059)) (lf 56630687948871) (lf 140202833862871)) (node (node (lf 87421443301523) (lf 3260721) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719401) (lf 102266661453876) (lf 3288719401) (lf 3288719401)) (lf 14832738507) (lf 6778560549)) (node (node (lf 14832345243) (lf 3162463) (lf 14832345243) (lf 14832345243)) (node (lf 101716906541208) (lf 128658162139236) (lf 101716906541208) (lf 101716906541208)) (lf 121510599237781) (lf 13429720636300764741676))) (node (node (node (lf 1122437) (lf 208915598639164) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 13422362629) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969646010416) (lf 53332555767885)) (node (node (lf 1712273) (lf 3162383) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 13422960712) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120453701) (lf 53332690051105)) (node (node (lf 84628054252200188107210760) (lf 3440955) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1482805) (lf 123157785346106) (lf 1482805) (lf 1482805)) (lf 6375989319) (lf 61029808136231)) (node (node (lf 4228112407) (lf 3539301) (lf 4228112407) (lf 4228112407)) (lf 104466222637210) (lf 12617996333166656897046) (lf 139104127590605))) (node (node (node (lf 79791760605864921497911300) (lf 210015244501054) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 16643981317) (lf 127005338427555) (lf 127005338427555)) (lf 111063963566275) (lf 121510733455517)) (node (node (lf 46730922074131) (lf 3424537) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 16644186232) (lf 12684992683) (lf 12684992683)) (lf 936859236700815496) (lf 141302345490593)) (node (node (lf 1269787) (lf 3227973) (lf 1269787) (lf 1269787)) (node (lf 846777897163456660) (lf 139651399532616) (lf 846777897163456660) (lf 846777897163456660)) (lf 53331750412361) (lf 8120770601)) (node (node (lf 2214846489) (lf 3342703) (lf 2214846489) (lf 2214846489)) (lf 8389107765) (lf 53332287348761) (lf 17114718439))) (node (node (node (lf 1417349) (lf 141304358969569) (lf 1417349) (lf 1417349)) (node (lf 101716168335497) (lf 12483354682) (lf 101716168335497) (lf 101716168335497)) (lf 117111747322053) (lf 1826911)) (node (node (lf 117108525703317) (lf 3178789) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 136349643374616) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 6778806339)) (node (node (lf 981886983818403986) (lf 3342673) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639529) (lf 138552827412566) (lf 8120639529) (lf 8120639529)) (lf 12470386349580669698066) (lf 131407546245291)) (node (node (lf 2617548835) (lf 3187075) (lf 2617548835) (lf 2617548835)) (lf 1135011022429847708) (lf 136903762043093) (lf 17248919729)))) (node (node (node (node (lf 1204359) (lf 2039929) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 139269) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866527) (lf 9150562459341049888920)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 10994736881380318609451) (lf 16912539772) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 113812943986883) (lf 122610245099727)) (node (node (lf 711652314142883974) (lf 3424565) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702697) (lf 14631206964) (lf 11879702697) (lf 11879702697)) (lf 15906513101) (lf 15839568036)) (node (node (lf 12684861589) (lf 3342687) (lf 12684861589) (lf 12684861589)) (node (lf 1531963) (lf 128658296356966) (lf 1531963) (lf 1531963)) (lf 990910679573102740) (lf 15906726093))) (node (node (node (lf 1105927) (lf 141304224653533) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 14362001413) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441184869865881632) (lf 68725987057693)) (node (node (lf 3422724115) (lf 3293455) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 14362484822) (lf 3288703019) (lf 3288703019)) (lf 5436416009) (lf 12986944728738600517712)) (node (node (lf 119307817394325) (lf 3350935) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464596172608782372) (lf 136351925076026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027448523) (lf 131407143297191)) (node (node (lf 10805829787) (lf 3211625) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 122610110881991) (lf 69826438324327))) (node (node (node (lf 7379454313395251101828) (lf 17249067231) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 17046683653) (lf 1384489) (lf 1384489)) (lf 55531042021443) (lf 139103322218709)) (node (node (lf 46732801155093) (lf 3195163) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 17046839422) (lf 15906250925) (lf 15906250925)) (lf 1663051) (lf 141302345474257)) (node (node (lf 102815008792731) (lf 3260743) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396146674166186006) (lf 125358553464916) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 14027448521) (lf 61030211084387)) (node (node (lf 6509830173) (lf 3424627) (lf 6509830173) (lf 6509830173)) (lf 68723570810909) (lf 53332287332425) (lf 17114718383))) (node (node (node (lf 1679533) (lf 17249050849) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 14228185172) (lf 101716705222793) (lf 101716705222793)) (lf 7822338331541218279556) (lf 69825498701903)) (node (node (lf 7822122132367603810436) (lf 3227943) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (lf 1679437) (lf 6913024035)) (node (node (lf 4093878299) (lf 3424597) (lf 4093878299) (lf 4093878299)) (node (lf 8120639541) (lf 15436824678) (lf 8120639541) (lf 8120639541)) (lf 48933972369429) (lf 130857723322538)) (node (node (lf 3422871587) (lf 3416479) (lf 3422871587) (lf 3422871587)) (lf 4228341807) (lf 123709622509721) (lf 140753462198448)))) (node (node (node (node (lf 1597587) (lf 17249018041) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 10200743941) (lf 95119098552483) (lf 95119098552483)) (lf 139650795946142) (lf 121510733373595)) (node (node (lf 1187857) (lf 3227913) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 10201735192) (lf 129204227498147) (lf 129204227498147)) (lf 127007486189767) (lf 140202699612319)) (node (node (lf 1253401) (lf 3359031) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 128654940913716) (lf 3959857203) (lf 3959857203)) (lf 8707854109071898132676) (lf 1892455)) (node (node (lf 1302559) (lf 3490145) (lf 1302559) (lf 1302559)) (node (lf 11584834534455803985946) (lf 136355146301546) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 990910679573102740) (lf 130307900350637))) (node (node (node (lf 581639) (lf 140754468831420) (lf 581639) (lf 581639)) (node (lf 3154452519) (lf 15033171973) (lf 3154452519) (lf 3154452519)) (lf 5570601027) (lf 12839492374438441746460)) (node (node (lf 5570224147) (lf 3227925) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 15033573472) (lf 3288703013) (lf 3288703013)) (lf 110514274869385) (lf 12986944727638820388896)) (node (node (lf 101715631349897) (lf 3506497) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464596172608667668) (lf 117661166649416) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13893198023) (lf 6913040457)) (node (node (lf 10671579287) (lf 3457387) (lf 10671579287) (lf 10671579287)) (lf 8389107771) (lf 999917878962077846) (lf 69826438324271))) (node (node (node (lf 368669) (lf 17114718431) (lf 368669) (lf 368669)) (node (lf 26940786663433) (lf 1187975) (lf 26940786663433) (lf 26940786663433)) (lf 97926090784102505085681668) (lf 139103053717709)) (node (node (lf 83418980840616371454885892) (lf 3522845) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8707709976289488486564) (lf 109961363914776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 9445746397716005191888)) (node (node (lf 120409073885339) (lf 3162443) (lf 120409073885339) (lf 120409073885339)) (node (lf 466997) (lf 138552693194836) (lf 466997) (lf 466997)) (lf 15101206733) (lf 61030076801067)) (node (node (lf 123705863954585) (lf 3252619) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 48933972287513) (lf 140203773485231))) (node (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 828755251310133384) (lf 1785991) (lf 828755251310133384) (lf 828755251310133384)) (lf 1630279) (lf 12913153249393488019486)) (node (node (lf 1677910035) (lf 3162411) (lf 1677910035) (lf 1677910035)) (node (lf 11745452199) (lf 14631108648) (lf 11745452199) (lf 11745452199)) (lf 5436448837) (lf 1876069)) (node (node (lf 6241394717) (lf 3408215) (lf 6241394717) (lf 6241394717)) (node (lf 3825541145) (lf 17047437438) (lf 3825541145) (lf 3825541145)) (lf 51133264076821) (lf 1941613)) (node (node (lf 87650737709102135901454371) (lf 3539325) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 516127) (lf 123709622493385) (lf 140753327751344))))) (node (node (node (node (node (lf 548871) (lf 2089209) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 3473791) (lf 1351717) (lf 1351717)) (lf 4228341791) (lf 136903762026649)) (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58826892337187) (lf 15435874311) (lf 58826892337187) (lf 58826892337187)) (lf 56630687899719) (lf 140202833862875)) (node (node (lf 5838659603) (lf 3178801) (lf 5838659603) (lf 5838659603)) (node (lf 16040583343) (lf 136350717116456) (lf 16040583343) (lf 16040583343)) (lf 7315628109) (lf 55531981545509)) (node (node (lf 10805813403) (lf 3195229) (lf 10805813403) (lf 10805813403)) (node (lf 136901614280873) (lf 138553498501216) (lf 136901614280873) (lf 136901614280873)) (lf 12544200348022960848916) (lf 68726792478765))) (node (node (node (lf 172037) (lf 68726792364093) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 12080685108) (lf 125906229436579) (lf 125906229436579)) (lf 4094107681) (lf 120960977551514)) (node (node (lf 1187977) (lf 3260685) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 12482723857) (lf 129205167022243) (lf 129205167022243)) (lf 8486466157489772093574) (lf 1843297)) (node (node (lf 84626873552489231146975240) (lf 3522871) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 417811) (lf 116560715481146) (lf 417811) (lf 417811)) (lf 7449747535) (lf 61029808365639)) (node (node (lf 2080595991) (lf 3391845) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 139654889193596) (lf 105015911211163) (lf 105015911211163)) (lf 47834326425623) (lf 15906676909))) (node (node (node (lf 1122313) (lf 69826438225983) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 15436128358) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 123709890977949)) (node (node (lf 84672462880915) (lf 3277079) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 15704342545) (lf 7315365933) (lf 7315365933)) (lf 119311039013001) (lf 141302345490649)) (node (node (lf 7969822186296669536392) (lf 3490115) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103366442524820) (lf 128656283091016) (lf 103366442524820) (lf 103366442524820)) (lf 16040845519) (lf 8121000009)) (node (node (lf 14966841503) (lf 3342701) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 48934106603545) (lf 17114718443))) (node (node (node (lf 1417361) (lf 17249067261) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 12080021511) (lf 97318121824421) (lf 97318121824421)) (lf 117111747289283) (lf 9298167940976811278492)) (node (node (lf 117108525670547) (lf 3391779) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 125354526933016) (lf 7449485359) (lf 7449485359)) (lf 120410416439491) (lf 9445746396616225063072)) (node (node (lf 837756402579759250) (lf 3178833) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 466969) (lf 126458199326806) (lf 466969) (lf 466969)) (lf 5704933395) (lf 13355929156955920744490)) (node (node (lf 1008894837821472912) (lf 3473785) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 851282596235411612) (lf 66526426767385) (lf 17248936145)))) (node (node (node (node (lf 1204357) (lf 2089175) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 1105925) (lf 55528894275619) (lf 55528894275619)) (lf 8523341871) (lf 136903761928345)) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 16643981319) (lf 58827831861283) (lf 58827831861283)) (lf 98530627489893313900199942) (lf 123710025162911)) (node (node (lf 118207768879251) (lf 3309873) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288703017) (lf 109963242962996) (lf 3288703017) (lf 3288703017)) (lf 15906480331) (lf 13134568224772871192612)) (node (node (lf 10805813397) (lf 3244383) (lf 10805813397) (lf 10805813397)) (node (lf 136351858458792) (lf 136354743648356) (lf 136351858458792) (lf 136351858458792)) (lf 119311307415701) (lf 13429788191944442740780))) (node (node (node (lf 1220741) (lf 1711436585126035516) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 13422862408) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969646010400) (lf 68725987057749)) (node (node (lf 1204243) (lf 3211535) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 14227767313) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 48933166964805) (lf 53332690018337)) (node (node (lf 84628054252200188107194376) (lf 3522875) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538661834789) (lf 125356808634426) (lf 33538661834789) (lf 33538661834789)) (lf 7449731143) (lf 13208364209366475784230)) (node (node (lf 6375596055) (lf 3408231) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 12617969311018801217558) (lf 139104127590573))) (node (node (node (lf 110512261243017) (lf 1720444884026638398) (lf 110512261243017) (lf 110512261243017)) (node (lf 783718705347707014) (lf 16644087928) (lf 783718705347707014) (lf 783718705347707014)) (lf 1613893) (lf 139103053766861)) (node (node (lf 46732801122323) (lf 3490073) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 16912449553) (lf 15906218155) (lf 15906218155)) (lf 972888033719779464) (lf 123709890961617)) (node (node (lf 1270031589472165906) (lf 3342661) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 4228276247) (lf 117661971955796) (lf 4228276247) (lf 4228276247)) (lf 53331750395977) (lf 1621351947657871400)) (node (node (lf 53328528793625) (lf 3482023) (lf 53328528793625) (lf 53328528793625)) (lf 8389107757) (lf 66526426882121) (lf 16040911055))) (node (node (node (lf 1679493) (lf 17249067233) (lf 1679493) (lf 1679493)) (node (lf 101716705222821) (lf 13422362631) (lf 101716705222821) (lf 101716705222821)) (lf 125907840344261) (lf 53332690001999)) (node (node (lf 117110136316053) (lf 3227941) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 138548666662936) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 6778806307)) (node (node (lf 1286173) (lf 3227987) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 139652339056726) (lf 8120639513) (lf 8120639513)) (lf 1744981) (lf 130307900137643)) (node (node (lf 2885984291) (lf 3219847) (lf 2885984291) (lf 2885984291)) (lf 1135011022027194524) (lf 119311441764505) (lf 15906513073)))) (node (node (node (node (lf 1335431) (lf 8120901689) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 1187845) (lf 55528894341157) (lf 55528894341157)) (lf 105015844126878) (lf 9150593986187843141784)) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 17046683655) (lf 102816082665643) (lf 102816082665643)) (lf 118210990497987) (lf 140202699612375)) (node (node (lf 963853893275631750) (lf 3473717) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11879686313) (lf 123157382692916) (lf 11879686313) (lf 11879686313)) (lf 14832738501) (lf 15369535652)) (node (node (lf 14832345237) (lf 3375457) (lf 14832345237) (lf 14832345237)) (node (lf 94902964506261946789871642) (lf 136354877866086) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 120960776315028) (lf 15906726061))) (node (node (node (lf 73735) (lf 141304224653501) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 14362386518) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1597507) (lf 68725718556749)) (node (node (lf 5570207763) (lf 3326223) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 1785873) (lf 3020251173) (lf 3020251173)) (lf 99135164195684672269221896) (lf 12986944728738600517664)) (node (node (lf 101715094446217) (lf 3375425) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464596172608782356) (lf 138550948364346) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448519) (lf 15503777959)) (node (node (lf 10805829783) (lf 3342697) (lf 10805829783) (lf 10805829783)) (lf 4094124085) (lf 14967038151) (lf 61030076833871))) (node (node (node (lf 237585) (lf 17249067199) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 17046741118) (lf 26940786663461) (lf 26940786663461)) (lf 46734412161093) (lf 123709890928797)) (node (node (lf 46732801187861) (lf 3244315) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 92369177608216) (lf 12684992677) (lf 12684992677)) (lf 58829174300739) (lf 123709890896033)) (node (node (lf 120407194837147) (lf 3342663) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149973103722518) (lf 126458065109076) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15101206735) (lf 61030211084331)) (node (node (lf 6509830169) (lf 3473779) (lf 6509830169) (lf 6509830169)) (lf 95509714816837451367415836) (lf 66526963769429) (lf 131407411994831))) (node (node (node (lf 918828892453732484) (lf 17249018081) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 14362001415) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412634141899923931268) (lf 69825498701855)) (node (node (lf 7822230220957683957892) (lf 3309863) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 109962437656616) (lf 11879702695) (lf 11879702695)) (lf 5167996997) (lf 7181459523)) (node (node (lf 6241361947) (lf 3490133) (lf 6241361947) (lf 6241361947)) (node (lf 31339638497305) (lf 15705260138) (lf 31339638497305) (lf 31339638497305)) (lf 51132995625029) (lf 1071986469458493610)) (node (node (lf 6644097059) (lf 3441021) (lf 6644097059) (lf 6644097059)) (lf 4228341791) (lf 136903762043081) (lf 130857723101360)))) (node (node (node (node (lf 1597603) (lf 16711884985) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 10201636888) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196232862) (lf 122610245001371)) (node (node (lf 139273) (lf 3260681) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 11274616849) (lf 129205167038635) (lf 129205167038635)) (lf 127008023060679) (lf 8265145767599913156766)) (node (node (lf 18143619768341) (lf 3408183) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187619) (lf 136351522422836) (lf 3557187619) (lf 3557187619)) (lf 1695823) (lf 7449927779)) (node (node (lf 2214846491) (lf 3514795) (lf 2214846491) (lf 2214846491)) (node (lf 11584825526706189451290) (lf 138554169589866) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1761367) (lf 139104127639757))) (node (node (node (lf 1122439) (lf 140754468700348) (lf 1122439) (lf 1122439)) (node (lf 6912548903) (lf 15033475168) (lf 6912548903) (lf 6912548903)) (lf 6644342851) (lf 12839492372788570325020)) (node (node (lf 5570256915) (lf 3277077) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 15301640209) (lf 4094042157) (lf 4094042157)) (lf 119310502125705) (lf 123710025212121)) (node (node (lf 119309428072601) (lf 3522881) (lf 119309428072601) (lf 119309428072601)) (node (lf 103916265447573) (lf 14631370824) (lf 103916265447573) (lf 103916265447573)) (lf 14966972619) (lf 6913040425)) (node (node (lf 12819095707) (lf 3539307) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 1777753) (lf 69826438291535))) (node (node (node (lf 630813) (lf 17114718399) (lf 630813) (lf 630813)) (node (lf 3288670247) (lf 10200743943) (lf 3288670247) (lf 3288670247)) (lf 97926681079912863791333380) (lf 139103053717661)) (node (node (lf 86321931657363) (lf 3522847) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (lf 129206509478091) (lf 8302034753247350751392)) (node (node (lf 102815008776339) (lf 3195211) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825639465) (lf 139652204838996) (lf 3825639465) (lf 3825639465)) (lf 15101206729) (lf 13355938164705535475786)) (node (node (lf 123705863938201) (lf 3375481) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 66526426865689) (lf 9372022478413690945710))) (node (node (node (lf 385031) (lf 3195139) (lf 385031) (lf 385031)) (node (lf 828759099802173576) (lf 15033171975) (lf 828759099802173576) (lf 828759099802173576)) (lf 47833655337027) (lf 12913288357932668928030)) (node (node (lf 47830433718291) (lf 3195179) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 123156577386536) (lf 12819226795) (lf 12819226795)) (lf 6241787981) (lf 7315693667)) (node (node (lf 4093878293) (lf 3424599) (lf 4093878293) (lf 4093878293)) (node (lf 8120639529) (lf 125359358771296) (lf 8120639529) (lf 8120639529)) (lf 51132995510293) (lf 68726792478821)) (node (node (lf 11208532131) (lf 3359103) (lf 11208532131) (lf 11208532131)) (lf 1040447) (lf 136904298930389) (lf 811091))))))
set_option maxRecDepth 524288 in
private def p2458773 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc5204ccb85ce10ca664cc6113c131d616b80768db70ffc42546cd949a1b6c3668c74991331842c44c7586b6048c50e880b1012201c4118a35148a29542df86070c1e18346448a31145a28f44b88563090e19c461ac89712f616aa366c6db06ba1b325fac8290db331644f846cd8db60d6c5268123143a28944058809103630d45188a3506b6048c50e80fb141e332c1b285c30b8228845168a3d009e052436c86cc8db7293436d8bf5144a048c50e8029004e202c51a8c7506360ce448c889312ee32244114c75871628844048807148a295411f83ff18e932262df860719911b6e5268c8919ee1b6a680c89713fe331a67bcbf5144a00a4013831b0672244444b89ff19ee33fe3388cfc99b7336c3874cfd87fe213267dc671198e33e662085aa99eb27944bf4cf197fa16aa63eca0112f52fd663e8123143a0e246788cf51046201c52a83ff17e933d66788c7d199733dc0918a1d07120ffc5fa8c35146232444b8889713fe332a5fac6070c1a28c451e8c9117ea331a678c123143a33c467a4cf7900e295267ac5bf19e70e244114cf198fa16fc0918a1d071230d451885c10db721dc51e46cd9472052436686db0c42134426984490a7a12a261aca17004603bc61a834719df0b5c1a44123820a048a467c3e507c6233a676c029004e31ae18d8c6a99d308b4640c7910e29221e1de839a8a4f14942934123824633a45268101110d285624f84d0919f1ea403b488786de28d4408880f148a29541ff8027004a206450a89df13d222cc44b8893110e27fc46789911096213409787bf03ae19f24c6c9ed131922de01580271901222e043888b116d33ae4598887132219f2674c10518f9339e1e1839a99cb32fc2c44ce392e627d44cc4123820a048a670c3dd108132960b283b299431e9403b4c5f912e27fc5dbc8490f661fea091cc7d149a28d44078a5502460ffc62f8ca114a2203c52a85e7145a177c5188123176d317e526880f14aa179c51685df146232945288bb7902229145db8a2518ea0f343918c5e99bf1e443fb4cdd8f7e212247cc9e511f1336e62c89a499b3333c4164cd799760cf266ac7a319a711c43894cd18f4a1ff265cc7a91971333e5e18914999b2f0c4ba4ccb909a21dc3388a3c999332445184cc78ce22132662c849198731644cb4cc18606026a65fc9750d7a32f6447899a97eb2fd44ff4cbb922624e2293c5271091244e4fa8912934f27d44d34cb98f5601da65bc9e9196b267c4674c3f987e212a5dbc73b0e8629045db8a2099671ed43974cb18ca632be2368592995b2474655ca01126d32a644789e291a727b44694ca7876a10ba652c5e510ea28f2651c9e313ca24ea650c5bf142e008c2ef85e50bce28c451e8a2d0caa164c2cb846d107e20ec0ca82db00ed327e0e3841c993b2134298884a91ab27bc46a4c9b992a244264cc6711032316c4264c978b5614bc4244c95912e27fc4264c9387ba0eb2648c02b004e3232647c22d0e2932362b1858491f70ef44164891912223ea645c805122228044e84c8998fa2932643c69509d618a2642c4670b25320e3d78076990318bc2c44c7f912a25e263ec80b146931ee4f08c7993ea27ca63bc88d13e620b263ac029004e0c6c19c835118db2f6c4884a15942a283440c89df112e27fc426884b0a6231b262ac35118aa2472639c3b7073131c6276862898df19043124c6d8f82021a48dc895123531ae19c8c69922622344f0881898cf224c4bb4c6592ee318e4cf891898c327d44b94c5f9862212a62ec84b18b7277c62cca0113fd315e4ff8c55912e314e4ef881891eb277447a4c51873224a644b8928989f0c74626c029004e0ce2625c47109a531260438c43115d311e43e88d3029d31163cc883c9887220446a814e988325fc61fc9e5140930f624685aa98771f343fd4c199832244a61cc8d9120727244814c37863a0f0c19a4c358b2e16641a381991867145c03b4c218a1a3082618c31b13fe281444b888f122224dc4908337085e047c1a94c2f85c20a42616c95d13da2522615c7170e2a14643d3807698531c5c38a851908e9309e375877f0ebd3096375877f179e1d7c4dcc9f1140226e2611c6eb0ed13086287883a983f0a5c1d74c1d8b0211f460dc44f089930664fa89e0982f04240838c149367273c4d94c158482090c5e4cbc90019304e1d38628982303242c14c0f840e1c62606c44f0e25302e064833898130eb4603c1c70c4930160b28624935722444d54c03820a0d4a600c23f06a12ffe2d6858317fb2fd44bd4bfb8a361dca5fcc88d12260cda5fbc87f00192fd644b897097bf003410b8bde97e7193c03b4bf188260eca5f7c3e117ad2fb63ba877b05b6143c03b4beb915e2fa60318be79102228a5f2c87b00192f8e276877897c300345efc06310f627b44504bdd93be2f6e500891c97b322b44f6896697af1e843cf807697ab13ac5e9c69b0c412f46204884a979f0f344154bcd892a2f2e273844c9793021c43f89ef115d2f1e4578086978b20a45e1c88f13ed2f062248772977f11c45a04bbd81de16625ddcbab10312ee61b48818976f11c45dac22d0e2d2ece2df8bab0b2611c45d8cbb116c6178459e4bb18b96173c5a04baf96ca172c5bf4bab97562eb45a785cb16a52eb62eb85c516c52eae5ad8b6b0b822e125d4c02f018606240b3808900ed) (ReplayFast.packedGroup 6 0x25cc2d68daf01f6032443e80c703d6008243ec32d023a17042b18a59142e277c4f089e3112e2234447897b12e6266c2d685ab0b0236bc0588439001a21ec43e88b901b205e435b4de39bc62b3260ec56313be278444b888d12f625cc60e85aa9bc72a941b185c10cda18ac6f188189bd7260c4cf89249bd325f44fa89d29bcf25cc44689990d6d37962b1848708b216ac5fe85809bc717042b180ad014e277c4f08897111a25ec4b98d518b5635442c04de195622ad42b1866d0c5602a405386bf17fe224c56685c51bbe20644ef89e1112e22344bd89731b5e03240a18dc51539377e05480a71bbb0d6c1c081491539376e1b788189bb31cec5604dd595622ad44498acd17fe19b43158abd0b8a02a40538dc9153a05240a1835b019220646648dae9b930e040eb88190d6e32f665e89e291272ac40538bff0152224c0a48a9d156a171c2b1866d0c56023404488070d461a946e2864512f62b4444b897113e236bc6e48c7f876a20b2449cbff156a2ac4336862b015a02a4053808d14ba019450d835b11262a946ea8a9d02860e2c06480f71542007418d8809100e2b142548ad5047e13441ff8aad06a2170c4938c7f1b5d33c66788dae9bab224c55285630b8e03546d78971112e25ec6e2489386b6158c1c48387153a2a8408285c70b5a260c44989251012201c5628ad5047e2fda6e8c10503ae16b44bd8897132e1ada6e6c1d70d6d366e4038acc97ff03ec5588ab50ac619b431580a9014e37445528bff159a17142d68dcd12f6032406a8897153a277c6cd814a97ff2ac4315866d1ba22a9407d8ab50ac6375454e85c701aa2ffa6eacaa501f62ac455a8563015a02a4053808914ba046c18d80c102960d6c1c58aa11baa249444989830b5a16cc2e1847d1b8537561aa823f1b15374605480a7011229746e88dd5159a04641c4814a9bab03ec55a8563015a02a4053808914ba17142d6897b112e25c42c0844f0232052c1c28dd49baf1d345504dd595421d346e9c4d3155937460448a5d1b9f030408d4dcd8ac62ffa6e5cc7d13bd372606480d5068e2a926e3c7131581371608285ac9b8713445564db99b720cda6e0c7b30fed36fe34386e29b7b158c2c04dbb98da0d4a6dccc7d122136de31586b49b6b192c3104db3867a36c61da88409b5f158c2c141cf839e1aea6d6c73b158936ae322883e9b5313c43144da790ce20f26d2c8671075368e634833c9b3b282c49fc42f112b225449f4d8b90122b12410c671109117de410888d119636745668da3040e367c5508215154a17dc54e860f1b1517de5508da7019217dc55a837d020a36922fbc5bf0be617dc2fd8abd155a2a740eb804906fa04ba6d3c207069136962df812b025201240eb8aad0c122af26d1cd9d103e2b326d0c32306a5367e05580a705012f0e5e189a89b3b16fc410888d13c2081c05580a70e922a841408d9b86b620626ccc62b0b35365e1a88257085936562b48be49b2704146b5c3f306a520864108aa11ad636463a48acc9b1f21d44214d8d8aca159c5f04bdd97ba0d4a6b5c8211542085455289f313a625cc103870d1ad5362e3a58aac9b1304b46c3c91d140223226b5c74b155a180c2fb8ab1156a158c56486eb0b7e1614064834b076a35ac55483dd15a236163bf882a9b07296450b809d019a034c5f04d7d815a02ac43887fc9ad70c8c4024821840e02ac0538d6b158a360c566827b050208e41ad8821070e2a9418d86fd015a02ac6be87fb15aa1ecc1ff8c3f86a230fc4904d839ad62b1410380ab014e022c033827b0472092415582810dfa35f456a835b0b7e02b4055808b011201a4033881913be225c48e89ff083a0ffc1a8884b06461ecc55487f70ff61ec441b83aa9b03204455a4bf787fe0d5a258c5af096204aa43fc9ef10fd2206440845517ed2fae5f580869aff04142d74d7d815a02ac03480670f9a30ec3d887f69af70b0c15e84349af30c6c1a94d6b92e635aa6bbc7690ec213ec26c4d758efe2f3a6b9c7b50db535c60e883fd086535be1c382809adb034419b4d6b840e16fc05580a70e761cf43868281159a2ab41c386030bee183c5528ab1156a2a74646c0d5191935a60eb86ba9acf0edc2174d658c8a2ae26b1c3751ac30c741db8334987702b405588671875357e34b8ab8914322840314d5d8e8e2ab26adc3cd06ea35666a3882c978b2f144f14d578ac6355606a85829aa70dec40c4d5188fa113c2664d4f8d0e2ae25f2c87d17c935363418ab89a97121c2d54d4993d2319c2c14d4793ee351644789e31031350e1e6882c9a83035419b4d3f810e1f0c45a89931395213e1fc884e92bb27b44ae43eb8892142c23c43e987d601c41f44d3d907e20f432f8cb89a771ba43758b970f8a2e72668c55d19a134e628a85110e2534de28d80770cb61ec269ac51708e934ce5bf85f316c934c66988b410be62cf2698c5f70c122d8a697c7450e7e157c5a14d2d8a2e11e2695c7d10ff534a63e68ac49a4f019c03480ad0f621ff2692c031006628bc3a58d238e2e290a690c3771a3f01240974d1d96de17b45af4d1b9a322d143a58b029a331cf439f8af697e719445f94d178fa615543fd4d158c161b92689c375103134462e28c909a1f0c543fd4d0d8ffa342e17d87f29a1327845dc4d07848e09f24adc9cf12b534163be87129a0710246634cf79492)) (q (ReplayFast.packedGroup 6 0x14dc2a287f69d17197c32e80769d13196432d807684e709cc2694e8780e601d41f34e858b8236f2741c349068a065407a4e81877a2cca614cc291cff00cc38b4e7d8a2a158273dc3651cf30c8c73bc3f306a1274e4e98804895f12bc25686b49ceb088438a4e739a362e2c738cb430e8a2c02660c043198139be18a87d50ff539b601780330b3139ae53e809a9cd30b4c1f34e678bda165a732ca910135398639e8b3c9cbb201c4078b6a9be71cf459d4de98dd21bac5ca4dd98316189a456c9ed1159374e22484f09aa300bc0ca8cb893ff20146f485aa919f290c4678b1893c700bc019859a92ff203456a4975958a25fc5688893159a2b0448e8ab90c5627fc55e86411562158c2e28747155a38c441489f713ca25d44f185811032113c1b78dd30c162a724ffc97f11262b345628ac1123a167c03280690c561a9c2e5866b15a22b3405480a7011229743a38aad1c6220a44fb89e513c620641ad836f153a18144ff497f91262b34560891d0b3e2ae405680a70c5619143258abd17562ac42b18dd9158a1d1c556880d1be62b543d98671109228144f2897512fe35426ecc8931bb22b326e7c31d066927fe0a48dcf029526761ff88509127201c4ce88711012224a4cecab91cba190455e891d0c5627fc2df8607153a201c56a867103ae1adc4ce899f141233f24ffce5f0c562ae448e88091cba190455e8e61158a167c71b8aad090e172456880ad015602a405386711cca1fdc3d98821140a27fc38989e5140216444bf89970b621adc07d81d71c6539963be879115921ed45fa88209cc3167c7308ac09cc71dfc4144e61958a1cf471b8aac9c1b02b4053847d090e383272fc80715a9397640486bf015a02a403280690cd621dc3728609155a2b1439e8ac1015a02ac045808d0ffa1fec3c888070fbd396e500897b0b5d337e05680ab0f8a337a72cc6031895395e66685809cab27944ba49a993ca26a248ecab5123a3782466c9e51199394e1ff8e478636350c1ae8e4292b327944ac491d956a24747234e519c7637ba727cabd0c822ac2726c7471581392e05680ab13c2278c4fa89e513e62814414877d0ff21ecc36d4e479022203c56a83ff158a203c56a8ad1015a02ac72389f1140227fc4258d730e761ecc5648e4999be2b02723c62b1052350c3be8aa50e761d0c5608c8f1541391671d8ac49c8727dc720c92106a5247655a880f15aa2ae404580890c8a192c55e8ab10bae20445628369103227844f189df13ea2794500892b13a6281448e841d07fe35cc5648793112620e4720835310960c6c19187b3154a2aa43b9861d1925390655c8a59013a285c42587b30f7e1dcc3ba861d05060eb45548323074221341a881ab01721ca460a856510092f7618d836317b9249e4a089269c7f38545564e3d803a03146d44e3b8e761d045608aad0bd638aa71cc4590b1138b64fa8e2c9c6f02b40538a5d011a13442698463095138d662d8848912702b4055808b011a37cc44987fc9c67050c54e4e31815a02ac3be877f0fee1f145644e2b8e8238aa717c7b3109538b64f988289c57312c5564e29845a2a92625c0ad014e312a713c14b1539332666485809afb13bc3bc4c638f4635f24bbc97718c60cda712c10506ce37141ff8e239bd60d4a710c3b7063a0cda70fc60b155938761a98c1706a122c645880869c371fec3a08d289c331e8c6d34e1799861ada61dc74118762b1270ac7411589384e4cf899c9c2320645664e0f803a05946d44e0d89962ab2705c2070e2d26e64dc87609c0f11ac3894df78efa1fda6afc77d0e29349e1e1882c8d7f37dc42a86be911b1d0455646bf8c561afc6af8ab51bee381c05680ab100e2b343fd87c715a20da405680ab014e1ff4693877d105227cc44689e1103216fc2e78e0a9c0f357c35f808d0112192c32a869e9bff190455c4df79abe1afc04680890d4619043524d5f9c0e357c6fb8ad115aa19b431580ad015637fa705cc4b155938264fe891b0669381e6f08d5f0d8637dc40a88789c0b02b4053874909a611c45604e0381de052a700c6d9105937fe3fe87fb0efa1ecc4148dfd8db221226e9c0ad014e1d1c6e94dfb8d6e20b46fccc79133137de35f808d0112192c32a86a09bdb0c6c19a4dc981d20d2a6a6c4230d6d225e2f28dc890fb0e3c07783928d7f01a403286bf10fa1a3434b866290fb21f435f8ab10cda2b546a68abd1bda1e4c05680ab014e37cc3d987c50ffa2b144388acd0bae21244ff889713be206439d874306b60dd45608aa1154a37d611682809bdb2b2456a8ded10921ecc6f9c0ad01561fec41a87f69bdb1d4c4ff889713be37842eb8df315821d1c39d8aad158a127c6f64df3815a02ac046808b0f461fdc40887de9be302b405384d09bdf20445624ded815a029c40c836f09a217e454e4de38bb237326f0c80b1599375606a83389a9b353435f4c1d87fe33f41a88bff940a24864f28920936328144b9c9e51361224e3c987de911f177c6ed487d8d7e01a4032866b0d0619a235fcab10cda18ac0468089156a21f456a86a30d4a1afc322861b17fe224c5688acd0b8a377c40c89df13c2225c44689ff13e6213441683f107f20ed41d68aa890fb2ac455a85630cda18ac046808914ba286c6f08abd0d3e37542e086190c36201c56686110c26378c5dc89df13c2307444b888d12f6) (ReplayFast.packedGroup 6 0x51253cc9d70b960082532c01b14c929d65c28b6b0b9a2bb2538cb171626172c58f49ef840227ba536c215186d29a630c864d140201da532c0e914c30d241a382d70465297627684e50c3211dc2c94a5b863a0dc410a833494a70fcc1b2842c942711ac507c4ed089928063b982cf0ef527d60eb837d086927be165823093db0c8c1f98365047e0d44656842c93cb170c6f24021946e00824edca3313b5276652989d893af28fc4eb49d5949e27524e9ca5713a5274652589d0939f28bc4e749c9944e27224e1ca1f1385268e52389a29343290c4d0499f9446267a4c9ca2b1325261e51d89868137286c04d49839436260a4b7ca1912dd00fe016803e806b284401a4935804624d24eec0311d850156016805480a300b40284053805a014a025c09f0095013604f804c809700dc025404d806e013204dca130135006600c809a802f005c04d4015802a026a010ca790041276e53a802093b32a5401049d7950200824eaca910041274e54c802093a32a3401049cf94e200824e4ca690041270e530802093472a2401049a1950a00824cfca650041264e5368020930f29f4010498394ba00824b7ca5b004102460488020811f023c0104045808a0082021c043004100fe01f8020806b00d40104935941e0082049c09300410106020802080c724d4031400d926a0032043c993010d1bee4e486fa914f2724453488993922222442c9c9110925564e48954921b2724486489f9392227a2b6c9dd0ad9220e4ee888291df277447748c593ba231245ec9dd117922764ee889c92cb27bc4e1495f93de261a4a3c9ef12bd23fe4f788fe917727bc45d48fd93da23f2478c9ed11e123064f688c091d7279447548b593ca22d24a0c9f513a523764fa88dc83fb27d40fe418593ea0612495c9f5125523a650088e89167250445941b3928206ca455c941115524be4a0892e91a325044684533933e14ca46dc99f11b525164cf8982888b273c222480593b620124a1c9d9100923ae4ea880491d3274440248e793ae201237dc9a10df5237e4d186fa8adb25bc2b6453392ca14ca222c945088923764a1844491b7251c22241fd91ce07f245ac8e903f922ce47581fc8367237c0d9418591b60612455c8dd0309021e45a8086914f22cc04340639156018a452c8a500c522264538062801b22240064885910a0032441c88300193c7e238871698630d846184c178072305a60ac03b18292eee5dd8b849d1b01147464bb3902a2eca43dc02910f5233e3d188ce9e3b180c71b4cb38de232ca764c38b1d913aee1c58eba99db0d8c6764f1b8b96344a085c03902150c46051831083b302840ec40db804e036a06ec02701b908660148218843700a410d424580760912247c03d091d124e01e8492892300f4248445f8056117a22ec02b08b911860158460809700940254551814a1542026c0250099036601380d89d870b2c7614e7d815a39f269ac0331a6934b60198d2c8953011425444a3808a128a253c045094d129602284a480ab00fc02a4561815a1582079c02f01e503d601780f481ef00bc07b431981560c620f0c0a903c1079e05481e680a300fc02841e9815207a2029c03f00a530be15a8c2e83c702a40f141158082045208cc0410231045e020811684a3010c128424f8086093a08dc041023511d6019847481f300bc07c4237806208da0f2c0a903c9094e021825288f300cc23c4477806611da23dc03308f508d60188234846700c41194231806208c2752c0a91d493b1e0178ec69ba7142c6e943eb80660faa43dc6e90de61bd4006821b10f627b44764f1983ae0dcc2174f17833219ac78ac07507dd3c4e27586209e2313ac3b94f0f8a8e14e43fd4f0d8fea14ec3fe4f0b8e8e2cea784c4eb0fae1dca783c73b16ad3c1602784d09e070d8460149bd939e26f2780c49f0be213224f9c9f310313bfe207884a9dfb05743124efb809e052a77ccc5710413bde3b786269deb0cd448ac9e512293b864088b4e937708ac38a48af93ea26ea451cee30f76021c45789ef11463b843c3878500c53bce237871a9de31e6c3b9850b0e2527ce4f989e09ddf07041d64eed8f2a1e5c03b4eeb97ae20f2774c29f07553b9e0c0882c915b22b40434ee5859e0aaa771c63507aa20b2770c82b10520f541e9863300c53b7e17982f106a13b762088edb8cee213276cc0d107aa0cda76bc181066d33ae67580869dab20445ab48a980c6264c45445158fea14543fd4ed398f225f2768c633105121fe43f800c97cf018c5f38908929b27744a64ecf85ca0b8c1a84ecd81920cda765c8031b89252e4b489ef12953b2630788229d8f030c0c480f69d8b11f439c4ec3840208d2760c04f02813afe31588409d7b080c1d54ebb809e183c0a44eb98c561ada75bc10515bd3ad66208dc49d67013c26949f393ea27cc4154eb18ab21b7a757c7b510913ab62a88bd997b2021a755c3b51d53081c19a4ea788ca1c4a752c1b5030e078a751c3b510553a863a08b3a9d3f157c3fd4e9d8f2a1dca74dc46f0e253a661d983ab03162fb2650c7a719413a5e04388ad120d25464f689509d2b0c8c204839a9c47192c41f8cab8c4a188416d818b184201da20dce231d1d106620d8095083125ee1b381d71b8a10bc655897a9d2727dc4cd8635105a05ec35b4e91882219ec4264e8f820a17442d74e8d8946))) (q (q (ReplayFast.packedGroup 6 0x20f441d865107ce20f4169901d8f661fd261cc14f18720a4a80ac7a314853d967b2901517a1406e3758b68a02b28146b0c9151ac13d965e88fff202a19c433a867707f2281448a8fdd042a406c5058895076e10bc0508f650f462a0a80dca05122a3f74501892b12420c7441e83b5066e0e6c06780d5029e235c462901982160d4a80bc1a706a540567ff8849201f28145058895201d404e01880331a4540464048a46a01f245449083f9076e10b46e782571eb540362b286f711d53ffe7ff900b8ce240264058afaa00f035478c900599760cda801c29d0ee93ffe1fc884d06ba0efe5058895140624ac5028915076e0fe45318a9f1b9e3c9c1df8ffea003158c2d64f27876e074421743bf877e0c7415b8f269fff281448a8fdd14162254501892b063a0fe41db8f65085a0e6c19b80851ffb02cc0a788d9121a0c427fdc56311d53f7618e83c11f13035c19b4f6594162254501892b140a245418e83f9076e0e6c1cc8337085a02cc0a782e11ec9388e7b38fdd1c463e245d34ff9803200540214f8997462c247c486711fcf3f9c5b64ff3866e05cc1cd44fb8ec213ec3b44f8996122e8c1bc8f891fe53fde059814e9feb1e7438c4ff390321d0c2e58b9910222db27f3c7431fc320445cc4f9d93c227ac489892b112a3f9a711c3951c46295c56a8b0b16be2e94325883f107632ac16d874917261e647f083e69c47388c5ad8af91f3a19c47f8ced5169d3f9e18e83f9076e3f9a711cff106e23fc4325883f10760b6c4f183951f363cac3368e230c4a1884034808d159a2ea43a4859b15821e646e94ff18c9620fc1da831d160e3fc45028f5f1fd53fc632589e3154232ac7f7c66d1e553fae48a8ca9066e206406485bf0b2d3f767b38fdd174e3fac3388fed90162db27f5cfa316113f964048b989f37282c44a8a031256281448a831d07f20edc7cd4fa390123e8c5cc4fdd872a3f7456a8dd916bd3f767ee8fe515f13fa61768c489fcf0cdc1cd842d1e3210bc0598171061a036c45e88b09fcb3e747f1c67110162d3a655c83f195620ea7cec31d07f20edc1b88f9d10993e660598f989fbb0e547ee8dd98c9620fc41d82db13c6388c6ec87990f5a01dc7f0c18b032a189c2cd8fdf8a7e374a7eec64b107e20ec16d839500ca0f9a797cfd507353766325883f10760b6c4f18e231bb2065403b8c210c4e030c7974dd985b6192c4f185970b36180c28c847700ee11246ec4fdb88b22c3a6a4cd4910313f6657f8fd78e8620445c04fd5925e282a7e9c6310c5a2fa27e8c3791f3f0c747cf4fcf90222dd276ac7431da9363610482111b193f366368a5a9f97113c38b4fc98aca159c5f24fc78c5a3ee26aac5d91aa93f165618a8717d53ef63a68b429f1b3ef438a4f679f1a3d9c57e8fc396f23f064088fbf8e862dd27dec2071ac53eee3a18b809f73153c35a4fb7840e1c527dac37910313ece38b871305b208c27d8c7a30fe53ebe69c85609f3f0efc7cbc21106693e364058f679ece3e7c7c68b7a9ef317042b18a051412395467a8f7911d53e365be8b151eba3e5c5d58afd1f1a2de261acc3513bd3e5e5be8b61162a3ebc7ae831d16a22ddc2b18f931f2d382e2278e0a9f5f1e6441d883d0e26145c0cc86629f5b3eb45a985c316813eb62e085c916753eae6638f191f5322545054fa39e5610241af823f1f453e9e4908f5a9f3f3e7c5be4fa58a9a2faa7cfcf9f16293e8e5ff8f5a9f3f3e7c5b84fa1881230027cfcb61063a15bc57e83f906e20edc6638f9d940a280c5058915125622547cdc33707363c6421781710166067c7ccc14f01b622f446b4f9790122dd27cac40906a53e4e37887b51282280c4244f9188e22d327c7c7a30e293e361bc8f8b90323e264ef8c591e553d9e7b38b729f0f1d2457d4f85881a102c5f54f5186f23d42680c3f91a02277a7b3cf5d16fa2bf47b38b149f07036c44288be9f030c8c7b84f7f917a22927bec0a501421aea7bdc74916f139ae55c8e6a9ef3384c2d589490d69003622f800d129d252622185230b06160406784ad09fa25227bbc31d12813dd644188d69293117c4a4895117ca1bd42484f73918a22c27b8c94114053dbe610844d0a32145c41d4529807a14a4248800d12ad3db63168f6b88b616027b4c6e916e93d9e1fc8c9b14b53d9646a8bc69ec72bf47b0c74916e53d7e1b6836315e5296e1db8a5a9ebb2df45b8867116c13d6e19183509eb30a643bb45398a72150c2684f5787e63d561de842c9ea70a9c74c4f5190322ebc7a7c74915fe172c57d4f4d89821fda7a5c9d5134227445dc8c7b1b093d2608285b09e8f0dbc1b68ad69e8b164422486269e872bfc2f08af69e832e4c79fc74916153cf61538eed0ee93cee77687729e73026429f877b14020aa279bc5430a7e113279ac1c502313cce2a184a89e632e843bf8b929e5f07040b34f2d811a02243514e7f806239fa795c40910993ca659883231e4f10241cc4f25812a1a8a791c031005e0d22790c093011e1a8a761cec31e4217842f38ae49e432d042f28adc9d872e1457685e316912a0623684ca94eb2a0453a4de5838a046a02ac0a700a92a661b2836715ad2a565bf85e515cd2a460828ae295032a045b185d315c92a265448b2a951b16640cb859294d31afc3248a68951320ac1e18b14950b0b243ba4a818b9617945704a7d81de) (ReplayFast.packedGroup 6 0x402451e8abb20de41cc040880b16c6158c33d907b109941ce57f907506be2aec51e831d078641f4839884aa0fb0c741e182ed073224b4497891513fa373c536882b040e357c5bf5075a0ea2bfa83dca05140623ac63c892b1a4e20ac1cc86370c721d640fd82bb11522414149507594fe28f455d835f20e941e618e89f713e22454475892907360e640fd875d05260174108814f20ef033c19d5075863a0f0c8388c9d20e72814501891518f224ac7ee8f9f1a4e0e6c31b906511a62282838c31d0786229c45688d920e2349c41586370c722284628cf9f057631444885071863a27dc4f88915125241941cd506f95fe0c741e18b8506f2416c4f089df18f224ac62c882b0732212c3be875705061ecc3ba8b82a0b72e1457f856f1fae2eea804c31d078618bc69389f1125231641cd83991096213466382ed0cee408482d900913ee0f0c1af82ed122a0c746e78f9f066e4194104857511b223ac481906d8eba0a4a82dc62f1a4e27c462c884d0cea19dc42583c3063a24a41cc82ed073627ec70989f7122a395445b906320b62a7c53188a7178e23640a780d70676160c0f7904aa0b70d7c82d506b81ae0cea834c80b14ed416e72a9063109a19dc42582ed198e24546e78fdd1f3e082482d50218cea19dc3178d2713ee32a48108b0720cf3d7c80f50218c5e349c4fb8915078640842eb8a8f15962f1c46a835f20cb0c747ee8337019e053a810c62f1a4e27dc48a8e55063a0f0c45b902106f22a3c5658bc711aa418c0a780d70676160c104904aa0c7159c0678582a04318bc69389f71caa22dc4fd8e1313e231646548915063a0f0c80f8dcf1fba3e7c19b8a8f159608240679020992f19e464b4cf98cf233e466e505b901629dc5599020a0a70de418e83c313c2277c63c89131256349c4158fd11b9e3f7419b85070412033c2bc88a1114a220c47488d311fa1bdc0a78293073d40867b390158cea40827b3c8ad20a62f1a1dfc3951ece0efc5918af3154a2c8480a8b110c96376441f883b163e1d24467501596422bcc80a8b1f0812416c82ed05d163141863758b1ca0bf034c097505d8e7e202458d505b962e289c5529059076a415c4268a051416248444a8365085a097c7ad5059907e20f43d78bf2a0af19c4814c80b162540565908b1715e6175c1fc8749154a289c7af881913be3164425884d0f6619b480a883d107640a45f950558e922c62829c8a108a621fa828c6ef0dda21fa827c67120010efe7b38395063a0efc5c48b87147e2af457f904f16a6192c6ec883f19562e141da866d06f23cac7f58a04a09f2e2457f8abb147a29fc1db83711c46296c6e78b7f040e3e3a7d1c7b51705388e1b883b707f20c744888919122624a462c8c6712720e6c1cc884b109a10bc21681ab05da14c40b8830f115a2f1c44588e1114223544ca81d9029e19f406a85c70ad636bc2818584877f388c1df8fa3174d41367e98d55209715942b3887ea09322b45e388b1110622847e98452a08f080c15450459106069c46b814e9f472c241af8fa29fdb331c7f64fa3961241145d1880b16da19c47d15045959e2a4c2eb881913c2244c1fc843f887e358a1dfce23077e3d9a820c73f172540de3cc8714877f0efc5858371206d40e61db9006a06f0fcc5859039174a2b4c54b8a55063a0edc4058b6f0b82158c8208fdd1f3e373c19b82070412033c81b904514b62e4a822c7150f322e84378904390122e6a81bc3b7063a23ac474892d127625c41cd8f27206d41062e083b7063a244448c891317b624a4633893906a60d441cd8f27085e10b4083823b02e20c3c81bd037029d40fe2b18b6ea07b170481dc80b16dd40e65698a9714aa0c741bc85d7103227844f58c61122624ac44a8fdd1f3e0edc6b183370412033c81b83f31e4e053c1cd503791ae236444188890c5a114a6b0c74d16990efe6b083bf206e3d7c583503786be0efa81ac73f172d40be1768bea91bf175c40c89e118c240ba21fc5d71032277c62c884d0cea19dc42589e112263f744958c61041200a418e9035125631841088209042a00a418e862d1fa636344548bc712821ef43e082ed11be10fc1cc83330b0940d681190350aca160421f8940a06b221444188d91162053c17683a0a06705341cd5031915a2f1c4508fd308b61622817c8ad11622f1c4508fd308a6220c811c567019e3522229c56508a616026cbcca912590efe18e83f9076e401c6b083bf201e212c81186710cea19dc6cb8dcf1236244c4f58939085e1abc40c902a9b2f35841df90230cee19d433883f9201e212c18e83b7200e365c80f902b863a2a3c565902b12222f6c49483531ee602e41cd502b863a3f7419b80cf2055365e4ef89eb17b622546cb502b951e2b2c7b9902b123d3dce1a98edf1ee6042a815c92b07363fa41cc5027889e1c62811d00f1e55408629386b4a03f175c40c43bf863a2a7c5318b070bae0fe41db83bf1032212c42689e10cee19d4489892b1fba0cdc1cd8399019e3fa26b0cfff06be35827b2c80b156935867ff8f6520460c741ca9021204e19b4423901f1ac224b4815883f076a0e6c816c14d0c4940ae80a86510e7e404465c502985a61fd2813cfff204635845028cfca04b316467e5023a01e08541ca8cfd0cda408480a901ea0430194033889307ce20fa80ad0151956194465c501f872a)) (q (ReplayFast.packedGroup 6 0xefc2048a39156e42748218b791e8a428c4f88c59198e202c5b050a38ade0012821c8190b961d0c80bcfcf16c110f65f488a5129a10f2804c19302953d1618e83c3081228e453d8ab716a218bc69389f1125231641cc884b109a3274176867720e1118636c884c800f001c585835f2012001c5858ad314aa2e2418e83bf07860fcc7f984611222246c5ed892913fa0e6c1cc8d2710560aec3198c51911223641a986ab834e02e40a7446196be31445d28ff315a6295418e83c31b9e0cdc5368b930d5627dc4f889fb124224a4709839b1e8a118480b4f458166036c45c88d306a6069c0a746ab87860c7419b80c91fe62b4c54b8a551a4e20ac31586331cce165c2cd8b6f0b7e181c301844f15e22d340658049210a15a423f86ab1f3e22a44828dcf04120c741cd839920f602040d5909113fd31465af874917263d1448d89fd13d6349c40c862b18a13d165af83c30e922e4c18e83370192410c69389f719523d1440c504387860c7419b80c91f3e2d7c3a48b931fe62b4c52a862b0c663fac2cb859b114a24b42df8471117a0e6c40c8b4d20f602cc4f481a7033e036c65a80490259118631980c916be11842df8603169a153c35e811f1f23096c1aa44618b3211c47c8443da05e2f1c24190430b561c2421e8460a087153424184b6a05f06c43378bc69f232d343a2904292b320245c9873f17351aae496895919ea12dc35585aa98932d7c18e83c30e922e4c62489f7122a32a419b881901923d162df85e11f221662624c74917262d7c693862b1892246c4f5881918a316fc2f09087169931261e18b5f0e922e4c18e83370192166c2388d60800f40241df800715fe10241af8bbf957628f453f831d07862efc4fb89f1122a24a462c83370736212c4268c9d02e602cc83e81ab18912efe18e83c31a4e20ac2838c510df605dc0c0839b066e262e48a892c8df718ec44489888d9b2d4c18e83c30e922dfc36689f7122a32a419b8819019216fc3a68bbf0b311b365a983c30e922dfc55d8a3d063a349c415862b1fd624b43668181066e246c4f588190b7e1d348438b408d9b141c18e83c30c7626144c5898911a6018c7cf82bb0f0e24441cf814f0012002c05f87430df623a2003d009063a0efc1e18409000e2be454f8a21214640bc4268a051406245463c892b1a4e3b8c415839b073218ac319814d05060aec45288bd11de429c58386cd06c22b5a366c6070b2e164c404880b1e8a032407186250c4e267c366833aa14f0dec85350ab802e267a853c2bb214e036c19d81ef2149429e00480b306764296385821aa05f19c457d8f5f205d428e5108a9f063a0f0c7f990a3109a2814501891518f224ac6e783371a4e0e6c1cc82b703de02cc31988a511522224477890511b2086c0a78d8501020a4a851cff314c62a7c18e83c30cee19d485189f713e224544948c59066e0e6c1cc884b01663fa2851c67115f619d433b8ff314c6288454f83c31a4e20ac31986a91b762064817c80b160d36ee18e89e113be244c4958c591b9e0e6442582c5205d001e1af80068d9b14fc10386a3040a0254128456d8166036a041c01713a9001e853831d07863fcc845800513ee27c448a892918b231346e78f9f066e0e6c1cc8cc71096213410480b305da19dc0a788d711b222f448180db05261d74475856d000e42b485240059fe60c741e18d27105618ac3198c51000a21345028a031412233448a892b1c26313419b839b019202cc2cb85bf1efa2fa4452907b12d222f404181a7033e42ac06d4005902a0c7433886cd215a0012366c6cd1b763132002c677078620ac6288d270c663fcc18e90a31112001401c88d906a6053c48f892b073542b64058ab29fe70c741e18ff2a1170c741e1908b13ee27c448a8ca9125231646268dcf1f3e0cdc1cd8399198e212c426820901660bb433b814f11ae236445e890301b60a4c3ae88eb0ada001c8528acb215317946a9508b863a0f0c693862b0c66422c854884d140a280c48a8921125631341cd9017a02e41ea854cd2721521aa46768a4ca1571aec09680490aa142a669386a9213a428c40c8a8ea14f427c7f1c35f063a0f0c7f18ff39dc627dc4f8891512523fca7f1caaf14620c741e18fe3109a28145018915124231e449583531a4e0e6c0d3863320f5429633a8677063a0f0c85189f713e224544948c59066e0e6c1cc884b01963fa2851c6750cee0c741e18d27105618cc6288be911522f1c4e290a3109628145018915125641ec1cd50a3863a0f0c3de82ed07321e34496891514d9314618e8c50a1433dfc06d509f955e28c45ad8379213a206476aced51755427618e83c313c2277c63c8913125631646938ee307362134319867720f5426e4fd8e130d6d3ee63198fb8a133425c06d4bc3978620aa84bc0b10ad616b284ac7b5172d424e2a686baa1231d641494123804e0094091812aa11f11c438d508d8b2e2d6a845c31d07862b2c5578749157e422c2df85e1210e2aaa845c81913c2244c19b80c90b3611c4844c74d1555421e2388592a10b373c7cf908384122f82840c56b017216b283fc46b0b2541ee18e8f9f066e222405988d9029d41ce7668596a0130efc8048b8916160d7c839507583461ada839c62f1a4e27dc65489151caa0f0c80f8dcf14da2e941038b9310162dbc7e58e84a0130c741df83c30812) (ReplayFast.packedGroup 6 0x327457d86771b76206435488111a4e2c0c4fb87231f4d36ee7f983c313c231e4693882b0c6636ea7c6c0671fae3e34204909e9faf18bc80f8c7b1a4d3e36033836b88123fcc2b784092115019e0338a05122a0dac5c38aff170a1d245bf8ed58f463e321b5c06706d63b5458383711fad403e4f787789faf019c1b58ed5201e2c1a7dac6ab07353d460d083529dab28146548bb320ce2be25d9cfb50bae3b5226bcb9d0dd62e3a21fc3f9077f0edc78c436b8ade019c1b58b0706e23e6a1b5c56f1ebe3e6a033c36b077e2e1c57f8b851e5643640338fd71eb9019e5728aff170e10fc2f78066887f2e1c57f843f0c960de42df8bb309ae3d4221fc66d170e2b941bc831d072a3ed44f08913087e181486b50d98cda2dc408e8b850c9618947d0859b0e922dfc23890d78e9a2d02865c1c10c4d0efe1df8f2a9fe3229c4724fe98d7613fc35b4fa18312030c07943bf86d60c741ca866d077e2c1c5d18b790c9618940a684091fc23e827f3c1890b353f8618e83b71e320e6c7ecc92b12713e865bc867116d619b4576835f0bde10fc4888bdb06a2204411f8b96877f19c41df8fa09f3b08545c843bf877e0dec2f2881913c224ac336836b063a3e7457e864b0c4a05341fc89ca9f3b0efc1bd85e51032278433a867706d615bc1fc8fd914f62adc7ce4fd9925619b418e864b0c4a05344e5c3b707350efe338836b077e272c7d0cfe716112ea63a18b98939716fc338866d063a0e540338afd1ebe2bec21f881112222c0c5ed840917a21c8c1a840678cda0de43a1840900ce3f3c7ae4067863a0e54325843f13c6189431085930b2e24440a6850b031224a41cd8ba9076a019c65c884089af19b418e839513c2277c4898bdb087e3d744088fa116e910fe32589e30b26165c31286210192062406181670892142c19b809701120ed42788bd710810efe33886750cee0dac18e83bf15262b3c58483791f6a27844ef892b17b610245e88edf1ee60d4c1a88087017a02e411f89cb12820e843ae87c2877f10fc33a86770ade0efc53d8ab71fb10efe31586710cda0c741ca86250c42053426b83791f6a0efc4f08a9b1566244c49585ef0b26165c74a850b01922ea41da8339108208543d78abe89af19b4312814d0c42278c338839515423d7c57d8ad7103217bc4f085930b2e24ac74a84490a1603b407183b502ce210404b8bd709e10f0618e83c0887f19d433b856f09ae10fc53d8fd9a1962bf221fc671087e2c245b683791f6a277c5ed84091eb608fc7f0443f89ae19b432586250c42053421f44d7814a028426b8a9e887f278c33883bf15423d7c57d8ad7103217bc4f085970b2624ac74a80ed0a160ed403b87ab10810efe18e83791f6a277c5ed83bf007200ec1aa43bf86f23ed433a86770ade3e721b5c36b170a3cac57f837916a62aec53f843f077e3ed44f0891312560fe44258c9d076e2eb618e833707360e6406781ab1fd110fe7ec8bac86d70dac53d8ab715fa2d445bc83f9087d0dae7f8836b1e553b5e3cc884087830f0476b436b8c560c74336836b160e2be4312814d14c6288454f86a90cea19dc204884b205624b465490c39ebe2062815c3a107360ae41768fd3178d0dae35486750cee40ac1bb836b155e29cc8618b5aa1ab141c5f4436b86ee0dac81c502b8d5219d433b902b155e29cc5ad90cb86f2430e7ce8fb4a0571aa4356902b01462b2c1bc8fb5081227ac44a8432a05719c433a867720561aa418e90c29fe33cac18e86770cea19c47f88a9f1442298c5838af90bae3d7c40c840917a2408c4f089df18c2244c5ed8f731eb63b7c06a8d55178e0ce40f6904a9fe319d433b8ff106ee432c5578a7316b617947ce8d52a1970ddc20490389fe319c48658ff116b5432e86580a501422b2c2eb84d6a19719c433a8677219640ae204835f17a20edc81550cb863a175c861cfb513be2f6c204843f215b00e401d8358887f0de42eb8fb513c2244c21f4d6d863a0f046b65039863a40e2814c399110f0a0c3ba44d78d7a32f47da43bf86f2206460c8fdc86d7211c5e84007800e0efc591902916222a8c5338a25162e2bcc86190cb140a280c4908c79125622bc85686330c6a0c8c20490d317d2228446988fd110e0dac1a98f5b020203f4355823b047a0e6c1d08be5178e209c14986f70f76135c3af4887864610248698ad90c0e221a869c3c510560aec1cc4887881218d43198aa3144a2284469882306460d6c1a986ab110d432e0038b2321862c5c82b8f2a9f2b0c8c7ca50c987f242f2861c007077e2c8c8148b11162e2bcc58f90c9140a280c6548c79218618ac8658ad90706179440c50cb963e2bcc3a4874d2195430e8618b1ea193001c8648b22a1a3039c0cd50cf8a022faa866c399073a0cac0a750c9963e2c5c8648f2aa1972c645878605210d432657986711626431e3a190a6a18b3d6c11f90a6a1872bcc414877d0e921d3458c90c199a62c3a814d029217f0d9457950b78e9a2c3a85ac5090ac140a658b90b5163e102485b89f118b2331c81450bd877a42ee0eb842ea16f42dc58b50b9954a005400c8017139142de31788faa16b2c5c859c62f2163407c857c9e1215b31e447d50a790222c6a7a2c7431635001e0038f4516f9428e2e58b6e9e8b001c57e835f1e8942764058f5ca08718bc5a84f45800e2bf40038b71000e)))) (q (q (q (ReplayFast.packedGroup 6 0x16ba872c2071abd1d5e4968a050ead438e35386fa8eaf0e643ab884aa1c324bc4fe50df98ce250a6a0c3731a8141468288bc6a1bb19042cb5051a0a223a2863c64514754316225853d094542de347868b1ff142b6064858499071eb4641507b806200cc38c46bf8d7e41ea84dc02f006628cc32a859c8d7f02a405686bf0dcd424632a8596a0f702a405686e4a0bb00f401c85aea0b71bc44a050578c8a1a0c370505580c625b2815ca5b16e5408606a858486bf17f43209086800f0d7c5918b17000e40ac82b83f9077a2c5c579884d1406282c63c889511f620ac315862f0efa2c448108b0f207a2b6430385930b2e038c0768aa5144e1d2c58c871508d611cc4e4822500ed40f61be90c8a043280c63c88fb0c5e2c44315902120b940ee31a83c7878e20b2815c35f16462c5c815867116262c7c8638af2a05710244268a0519522bcc58f87431636204453890c2887b0b14415400786be001c590887108793f863158db09f3f175c19183531ee6159c05880b92056352221ec35f163e3d7c1af8b1f162e2c8421e8b110bae2bcc591881913be2f6c62c83f9198e43145894f1f847e3d6a76ac5931a431124624c50b08ed10f61af8b1f15e641541af8b1f1ebe0d7c58f8b2315e610f485b4bb39f42166a21ec43d0c962c5221ecb1f162e11c421e8ff3140a29c46a2495987f242ea21ec4711fe6340c589435f800a2ecc585835f0879178e6fc86b8887b2c2c6248ba512b22c2c6248ba507862b545c48a571e3e245c48889191236244c4ad8c7d196a27f449c8d271dc620ac315862f0efa2d7c8108b4d087a16fc76a85e30b263484578443d8c562e243178b5f0efa2b5452b843d15e2181c7ff85931a43038c076846b08e6274c03b89f5844a1c5221ec62b171218bc5af9021169a18cc1e18b0b15a62a5c52a80491a42347485e89f507ea0fdc187843c9a4318ac5c4862f16be40845a68fff0192075c6904f1f961631245d28b891e3e2d7c81e862f1a4e27dc61b820721ba42b278fcc37040e2c2c6248ba517123c7c5a6903b1f3d3e4607d8f909f3f3e7c5858c49174a30dc10383c3063a3c7c5a6856f15a62a5c52a8b892122181c68e8af10ce619bc76c81d71fc218cc2a78d271bf21af27f0d05b20f62f1c1fa8fe0a12330dc1e1831d066e03245858fff1a4e27f444a826121213e7e5858c49174a30dc1038f1f169a2e247cf903b8b9240ea7cfcb0b18922e9461b820707860c7419b8f1f169a15bc7cf86fd15a62a5c52a8b8921be181c68e8af11db2032c0eb909b0c6622a484289c50ad211fc2d589ff12fa1bdc63c878d1055426e84d8d26a1bf03241e18b0b15a62a5c52a8b891ffe349c84f89fb13fa153c2a68e13112a41dc35b909117d207441868bc698932e241bc8fd718912ece0028007174e21c45d950dd8ac640ea86dc89d1149432e4088b9aa15b39547e58580a123294c585507d83ae036a76ac5bf1cce16745b784710b922d325d9c005174a3d040028ba720fa00145c48b0b174a3b545d9507d800a2c2c5d28379174e2e243a48b930f4641f476ac9e112263b5283ec8190bc2334c5a6507988fe435a83bc1d503021ada838c4711fe717ac2c94e238162042a605c20718152efe2f7859680cf192c2cb4005863a001c033800514fe28f455d8aff10e22e1c1e183f906e22efc5a99071109a3274425907d1fe6388c4fb89f113fa245449488951fba0e6c21781ab1fe33fc40ec4e23947a2aec1b883c314fe20ac3be8e2314b630dc7db8b7ea0e30dc41e1831d140a280c505891518f224ac44a8fdd1a4e0e6c2178637033e41ea5dfc37107f22efa7f9c3c3063a0ddc7f9891112520e6c0d59070a0d707ec8484bbf8ade2efa832c915066d3fb60bb86fa9f37085483b9050800b0c747f683c3000a2a7c5318f9b15f218bc69389f713e224544948c5908120e6c1cc884d193a212c0d582ed178e23541ae90649f3700147cd80669fc731e448f40059fda0f0c033831d000a10247f1862f1a4e27dc4f889fd124224a462c88950736213464e884b035642b483580a314a541ae18e89f112520e64176839b13ee24548658087114e2f1c48288d920f2159c825814f041241aa667cccf1a4d3fce1bb8d409f33333c19b40059fda0f0c033831d0ade436c33b840921ba0d7c7f9800513ee27c448a8929066e3e641cd50dd8ade0ddc002837713fa225485e50db8ade10244268a0318f20d7c00250d988e2166286bc5690b55432e01380290675427e6938df90d69402e0648fff8c56165a7f6c0671fda402c7ff8af8a0730dcc81c508b828e05240c781e4a017019c7f68f9ba0160fe4426856f06ba3e6a837c5630b55419e4058b66a0b70ddc6b68f9f17d1414e37488ea9fdb019c18e840920a63fb4502892106be0d4411f8fe4a0a7019c4388006a043180c8434fa79f421892366c53d09e10dae865862080cf019c3668b0706be0daa7c6c7910e2536ee45e80da86d72e141e1831d06d610245ad862f1a4e27c44948c5907360e644258f8d10990dae5c2836b160d1b360338dbb14fe28f455d8aff06f21b345a9905b20de103420590528d9b15bc1bc8bbf081a1b327c6c2ed204136ee1b1806707863f5c6dd8a05140624546548c79186e206441582070e161df47c68af91e86423c5804dbb80ce3e345318a21153e1024663884b109a) (ReplayFast.packedGroup 6 0x2ff46aa514b8a7e189a8a4c02f005a004c008800f02860504307838b1a4a267a8a3c1bf082d45160dd81e487070e0c40c51438f160f3c41951418bd2165a89bc79d0f3601da898c38920e703bc1a3504180e601c43d85021876a0d2a63ac48b091a2f22619c3e307ca01da211c83d10760f8c1f28c32824f20245cd881d15aa295c820812708462bc41c58b0b22562e4c3a28b4d08de1e8c392c83d10761c540cc8c748847049c820880b16de20741ad8105089e0c6c3928b5f0ac6171c06a84450b0a25c44bc8bdb11a20d4c21181288e4b2b5452b872516f937661ef83e11bb13e9e49388049bb33a2c03b851910751c966ec864b107e20ec1ef83e10a3201da093d04110162dbc40f8ba7024e2e4c392877d0e2a3e9c578844f06360cb41ad8ad514ae0e341e68221045611145af847308d601dc4e980e70b2e19345be4fa7824e2e4c392877d0e2a081c5d3831b065a20245cd835b07162c2c4f7823f079a0cd44888bdb06a20fc41f98b3907660eac16b913691b7158c2e39020913b05743134725974e410422788091736202c5b7881f06b61c945a688db0716227246dc3cd090e0c6c1968ad3152e295457881050ba211145af88db123e25f41aa910d06a616bc8858f49048215ac43f866d16fa40bc5c490dd0c823e9a46dc3cd18f2244c46d9072913b1d14585472590162dbc8208127172611c45af856308ca11bc5d3844f06360cb44048b9b103a207c1ad8ad514ae0f342228af107162c2c11f87250192035c898820713de0cd448b8911113a22445ed82b3061e0d541a8807704ca03ec1f883f3008e2ce40a18187076544c638a879117421bc447589f7105522762b18ad3152e29544888919122a2f6c63e8c6713ee0d541a8810907f622742c0862b0c6e18bc5f48b89178e157c24686dd0cda16aa44ec57d10611c961ad8b6f088a2bc42b183371232319c2c285870b8218ac5c4855f0dce1b7409e8f3309a111162b185c701aa25dc2c24127974e4104227831b10122e6c4058b6f103a207c1ad8ad3152e44ac1c58af1079a04142228217113a0cdc4888bdb18fa0d5439e8725169a049c89880471132448428f913b12162e2489fc55f09a144c6404912b04aa12ac02681269217111c254412786b620244058b6f208244ac1c58af1020a0c6c1e6833712222f6c1a983fd221a24544fb8919196a207440f8ad3152e295448581270396075c5c4913f0efa1e245f491310a3e2f1a89fc3cd103a207c46d91398abe1b9a44ec217041e0f3418d80c901aa03440658b5f0b2e22744fd870b11b522760828ad3152e29544a2889d11b627dc4908355221a0d4c39283fd227244ec5c490dd16f944ee2e6866f1e9144e64a28105114e30544c885690b6616bc2e6867e91b718ac419489d928a1ba43bf878900c622944b188830ad2122c2d988db0a56136a222cb6f020a2e9c1e6825517361ba4227831b06b62b4c54b8a55066a245c4888919122626ac5ed8c7d196a24e43878355221a0d4c3be878b0f121cf4392824107fa2d3444e804d12162fa44508bc70a3e44c40658be50ad2111429585b2a2632dbc1ad81270256075c2e38b8916be157c23187fd095209d4268490b81a2074c093489d879a226c44e8be91216074c1888434a2572e6c893c73f1615410618d832d10122e6c1ad9127174e44c41c58b0b047e44ac1e6833512222f6c1a883f107e62ce482087171f6608944f783ab076644de0c583eea24f20245cd881d06b6449c585912b226e2ce489c904115aa295c82c8b7ca27308fc18d83b5066a24445ed8e76a26f449c5858809173644dc3899040a26f449c585880917362b5452b913707c21cfc6418b92a26f449c404881d226e20fa893c8091736202c5b7881d103e0d6c1c59126a26f0cb45cd8ad514ae2c2c8208717190627bc896c18d076144ae1038215226d449e18d832d15aa295c5788105224e44e459c913b1196247c1a983f122562d7c2e3912d0252108c19b513b95e2449c1968ad514ae31844898337076a20f441f862b22762d7c89ec5c71aad44ee2cc8e8b1f420b3c1d8513986360fcc1db835317f32fe448f51378e2e2e4a898c81f15e2449c4058b6f020a0c6c196880917360d6c5d39131122244b45ed8b5f06a6166454683f11f4244cc89ac3f3167144ce1d683b3059a0fba898c31b06b644be1e68336a25b171c2b18911123231f465a85af025611f42438047099e2d32895c5990b263e847459129875a0b341d95127819203542cc8b5e85d30ba40f98290a24b0eb41d882ff1dc9390e1ff831b1c862f3a891c3d103a610d2890c353221a0ff4456511f90020cd252ed0dd0c823e843128a5d0c4d44760dd81e0a23713dc22e5119845a1e743cd83450692065403b5117957a005c00a89d6a22b1bbc18f88ea97bf083c5ef511387a61e2c41551118dde0c7c4a0510f807a2fa48874115837a0452887c52d03622f1a886c35305de0d52885c56908fe16ba884c0cb06420cda883c04f099d44162368ff2a207005c00c8040a20300bc019859ca1ff179c2e88b6aa1fb1d0c5a250fb88e61c4a51dc645157228ea87cc7a3107528ee51d8e88a1ef21d441d50f58caa19045bd50f38bbe03546a98c19066d43c62e29000a1df07bc15b8292a1db07c410d50eb8b8a158c2d68dcb103143a67db83349f373e6c5e350e799ea)) (q (ReplayFast.packedGroup 6 0xcd410a9012847b004c008800f04ee287c019859f0c1a278c1c5899f06360d741fd830d047a0d44490893b0d9627644c38645236e10b2365c3cd085900ce13b8a1f0026004400789d50066182c3654d2386360d741fe810906a50846108908299470f2c7c446cb9a4628ba265c30b047200b4018825f22fd120e40c8ca3085d026e33c84830b5500ce1968277143e167c4f1838f0026004400789d504aa292c51985c50ac6167c13b8a1f06360d7450c8a11005e00b4011800f103227844ef89eb12262f6c63e889522e600cc0a180fb0236452488683550b5a16bc0ce83b50a5a0cdc19a88b1019e07b447a8c75048900ce0098011001e072c0378033132501be1ae83f31acd00ce13b8a1f03ba072c5258a330ac60d74036806b0022003c8ba83b5085e0fc41ff8a5710d201bc0b483b30066218c180809b0fb60aaa019c033005a004c008800f0cda1b2c2d5847d099620345178487134501be43486450d0e20ec31086dd10c614ec037517584ee287c0ee81cb06360d74016803122ea0d442198239061609ea8bac06b001e0fc41ff83ad14ae05a44348daaa2e70d745258a330b8a20644f5889513be2f6c13b8a1f065a01b4035802f005a004c008800f13b20fbc1e691490286072c217916b87fe463c52b51498b3e0c6c1ae80130022003c07d811b037a0d4c0e183f321e70eb44c94a4b84ee287c0098011001e18048b5910093c700bc016800f028e052c258c1b7023509de525800f002600441ae831b0962275413b89d9219e278a82bc455110509de007801300220d7425889d504ee28fc525862b20ae0ed443a883ea13745cc42650578636004c008800f21e645d2525c0130022003c4c38277147e003c008801306ba0c6c25889d5213628cc86789d90c8a177c06a811d00d6223c87990231a9227841da83c907960edc3ff85630aca318448988af132600842c483390d061894310816309aa078452589cf0be221d482b4a4b943228440118e3908ae290c4528ed71106210452581ef0efa1d9a867c3cd21e5426e13b8a3f002600440078033005e261c320859a9db331ec5dc42778026004400784b113aa0cb408e839106360d7401680310bca075c6a989df13d227ac5ed8cb5112a3b644ec909b06a210cc11c830b04ee267c12e91a9025d426e007801100263b644ec83ff14ae4524519909b101e008276cc0130022003c25889d50bca354c4f5889513d2384c4f0891318f2075c353831b06ba0f3476c83351e3235ec1fd83fd22ee075c2f28a191422008c44b88330d7a149486744b1896246d61ff919b900e295a8cbc3cd01aa18bc863c337122a27dc6a150078cde424a258c00f0022004c86389d9079a12c451f81d706360d74803842f13b624ec8cd8921180628da863c0130022003c8639196a33717b473650c7896228fc0098011001e466c84dc1050b9a075c18d835d1432008c06a85630252232c4648c6112262f6c63e8d57066e0d4c88690010b5e18b431883c9221d12c618d835d00260044007880b146e04148da8873213603542e390c71b7225dc19b84b10cda18ac48c89cf196a182409481cb0dc1431e8da90c7236d12c62b185c701aa12c28dac80b146e041418d835d0026004400789d9079a46d42df85ff0c1228cc51780d50ac612c622283371222246463e8cb5096146d60078011002627641e6880b146e0c6c1ae802f237218ac4bb91b513b525de06a85c712ee355a8dcc3cd101628dc082831b06ba00cc017859d146603542e38db9066e19b4488891917b632d41a9812907fe072c52b886d0dc146de0098011001e0ed41e689d910e620fa71cc5dd1c7146d686e8986a36704ac6c38354a3632f6c4cb51af9f3220aa8d6c7bb115946ae4cf8749202546a606a919a882310441a981af1099469e40c8dcb0b5d45de8bb8a3e9a4700cc01887471a451c364a1880518ce246c2c2870d067146964c391a3806600bc325859a9267222449951a1933e45a6019802d22d234928cfc5c51031467623f8bc89f3f102450c8a110046175c40c89e113be24ac62c8bdb198e3b6c4258c9d1f3d466e8a489daa3331e8c38d5149806600bc0098011001e45228cbc80b0041426e0098011001e276c2ff909aa32b10ec26c51938022003c0098807231e27528abd157124941d63399074a32304242d649e393b618ac4f1518f80260044007918e80df004c037876b09e1463e4069162a31b058c4c3518b91d2277a793c3f71e4d3b6e2068edaa3130dec87951878b8a36ba8c2c43302f610b227fc4fd09fe36f28c1d181085e05f40bc8daea303060c0bf8daea2ff09ec5114eb983963ae28bec3c313e545ee10b83c90669103e2078edf109545e61528774a2ef004c008800f0c5618bc8bac9e313b545ce64e8cea8243072c07d802f005a16fc0908143143d45c61ff83508e0731e43818828a2df15fc19c516d8e92267a381cc6112821c0c2c0516b8c82261a8b4c55f09a5459e0e3916583820eba8a4d1490b35458e4d18e7f0e76290a8b0c9eb1031457e7e488ed0431457637686ef17c9456e04b84a4a2b3250c8abc9451d1d36e62b185c701aa36e46e251558b8e38928a9c389143d45460a58147036e07928a7c7930ee5452632589869bf3075c1e686bd1bf220ca09fc45b08aa2f82099c133027e45228a6c8e913e12ff62e085631b8a) (ReplayFast.packedGroup 6 0x10bc0eb9169147d012e0098011001e012c49d8ca900d62754036c033144e00bc0098011001e00c41a4806d143e0e148d5406d80260044007888f210501ae1a883530066289c01780130022003c0188349070e0e244cf89c3047e041452388110041012e1a8806b0096293a035c81506a60d4411c80fb0066289c017802d00620d241a583b5085e10b40e5830b028609ec1c9404b8066289c01780130022003c0188349070e3e22019d19314ae0ffc099806b0066282c44a895a8067012c51b919314ae00cc67f8a3e80d704cc036804b146e00cc51f919314ae19c41ff8277143e0c6c1ae806b005e00b40098011001e24944908f9b128a24ec4ec8987234628cc2e0900101f61cb40a14133809628dc0198a3f2326295c33883ff04ee287c18d835d14322844017802d004616fc099889f1e36293c303860f146628bc2b18955123e24944908c6112262514709893b140a460c800809b1f8e0af442880fb02122fa40a08bc70396332a4aac31b006609dc50f81332326295c03683ff06ba01ac017802d06a603ec0a081cb03ca06d44aa8a0b112a3e7a4aac03300d604cc0178277143e00b418d804b146e0d748c98a5707fe0d4c07d814103ca06d40e5810706a2348c51f889f1e36293c3038a330ac6183c51785bf00da19c450c8a1100260044011800f1a0621444c98edf075a3e7c1da893b122a33d419a809b0b5607b48ce489f80da464c52b83ff006609dc50f831b06ba01ac017802d13be27ac5ed889506a603ec0a0872d839625540f241338b7e012c51b8033147e464c52b835d00260044007813313aa20644ef84b798b233fa099c2770266287a036d19314ae0ffc13b8a1f06360d74017802d002600440078a23012a070c0dc8143028216fc0368239049e0d441c5892722c22752036ca23037209dc50f802d005e070c0a185bf02820254019804b146e464c52b83ff147e19c418d835d00da004c008800f113e0c641c589d5096e206430289df146631645ed8c7d0ac621441a885ab0f661cb423e8739148d227e51181b904ee287c016802f0386050c44f8140944700cc025919304ee287c035802f005a003c0f2811b083a050c0a082f90606227e44f8a23145d12de8c98a5707fe012c01984b6913f09dc50f832d005a00c4307889e9447464c52b83ff009600cc13b8a1f09563494511838b096f12dc3084d25895634924adc03304ee287c18d835d00d600bc016835301f6256c0a14ca787923e5a515c41307550af61e48335057a10b225bc0130022003c25b89d492b7072c0f281b912ab06d47cf44cb8b960f2c0ea8482896f004c008800f096e0f348d289d8896f012c51b831b06ba00cc51f85cb1032277c5ed835113d62254265842c824318bc693404b84ee287c1ae80130022003c65385bf0bf6275440c89eb112a012c51583f3076e01bc0e591488097004c008800f12aa46341ae831b04ee287c0198955022212dc51980130022003c65385fb13aa16fc51f881913c2244c65189eb112a27a470989df17b6279c4ad8c610bf228bc0ce859f065a00bc01690f307e2071c0dc835306a205041c78255130e1894315902302420f2402550f3875a0ed487983ff101e295a879c277143e0d7418d80130022003c65385fb13aa16fc40c89eb112a277c5ed8f9f06a6072c0904f9f86ba004c008800f085e01bc1da90f2994f09dc50f8955022200cc016802f028606d40dc81cb096e28cc51f835d00260044007880f1016295c4ea83ff0bae3e7c40c899313d60eb444a8ca6a2c717bc2cc495584ee287c0098011001e255425b89da9cdb18bc6a14955901e295c1ff8033147e09dc50f831b06ba286450880130022008c0078e6d0b7e17ec4aa89d51032277c4f58c5917b6225476e884d109632743568edf085e2f1c1e48fd29cdb003c0088013101e295c1ff8033147e01ac0f28277143e0c6c1ae802f005a050c07d8353124e27ac405901f13a925562cf8a1f0636286450880130022003c2df85fb13aa206481189df18b22f6c76e884b193a3dca44fc27b071d12de2f78e6c892723bc10d404b94322844011810b1186231c7e98be9113e25542a78fc708ae114c025887f096e09042968492a29300cc13b8a1f06360d74017802d00260044007914906a603ec0a185bf0bf6275440c89eb112a04828a4ca3f00260044007892713d6202c4ea88190b7e175c841412186ba10bc2168277143e0c6c017802d0026004400780fb0242050c2fd89d51032277c5ed84cb06a1420e73689da9f370f3450c8a110046247c4908c79122624ec5028bcf1a860cd4365842f109a212c64e82c50a0e05f417381a517d500ce0078013002200cc010880b1022458c4ea4d678bb620625f8c8f50489292e152877a847b0c1c20e4033806608f48cd49e3854a2fc211ec23d002600440078277143e00cc2cf860d13c60e2c4cf8a4b1466158c18d835d07fe359c4ec9013109632747488f9b21060d427cdca1914222f1c4b283cd0046247c63c891312822f3c41683350eaa3e6c16286370f19420e0098011001e09dc50f859f13c60e2c7c4cf89133d404e1e683ff06360d745028a0b202324544908895066a0d4412b86ca9acf004c008800f130e00cc1ff80130022003c13b8a1f0b3e18344f1838b133e0c6c1ae8d6706a23e2611f90109acf19148db891f1226))) (q (q (ReplayFast.packedGroup 6 0x375e6d98ad11c6a03ec6ef881913be278463c862b10521df455c8c7d0ce216a455e8641156230346ee4db38f46389c71a80fb1bbe20644f0891318c2022c044808d0e261c5422782071bae42e47198ab1238e03242c88db29c6702a405385630b0a032406a8e329baf2ab46478dd6a38f019c55c4e359c6a2ac48e1859f0152029c04491d1238e467a8e8c5630116022404689e113be318463c8c7d0b5a413c8e58e6b157a18ac4ba86450b022b448e4c44f1a0a20a271ac0ad015647243158ab90c82192c55e8ad10ce2474c4f08e3518f21ecc6fb8828a393470c56291cb23a216b42d8880308fa474c4ef8e3517b61ecc2cf8739047247241aa51d38b3e472440c51d1928a27a45dc4e27a386389c4ba91cb0b3e47248e7c819239b40944ef51cb815a02a433686710dbe2af28e4c0a9014e02248e3c35b06de2a748e2c1490296030408d4e27815a02a40538c4b09a2134c558847d089e158c6ee897d128a31844f48585103203241ad836f1c4d37762b180ad0152029c2d585af0cda19c407d8abd0dbe18ac2c08c6113c2377440c51c38b3e1c7405680a7011a1d048de8aaca383154435d4e0d811602240468ab10ac616ac70683eb0c4239aa8dfc0ef0b2d46f6268890b09a546ee1ee83aa98932f0462451b9832e34d400e80f494a70fcc1918a531fb20e628dbc2a70ef141661a48345032a41628dac34523570f641ed8076a3530d241a287150e2e065428c905985b601da297cac520b21c52248c671109216ac2978490a34b0eb41d98199059a01da8d1c387071201428d0c51b033201da744d19b0cb63a2465c919d87be20f28cdc83f10760f8465c519397ae0f9441f518f8b361c441a5518d8abe17f436e417b9f721ad435b854d02f62faa8bbd177105a45fe35686a9090545de4fb89fd1952225440c86af085d45d64258c9d005a0b9c5e351739cee2cda8b6ca2f064a220a8b5c063138e1e328a5d14b0c4945a62e080d722a6338c6d749c3953a005c00c80151385458618d835d06a1454e0ea86310d6d45260ca80f2a26f3c7c1a88353047e04145744f1f96ce3c7c5944dbf90d236fa86bc43921ad108e1da8434801f003c2114dd9801e3762619c00f186542de00790b6a207003c8814c83801e320a88cc00f226d3bae0078eeaa0b3003c88c4725801e1c92655c00f1955413600790589ff3003c7fc4f3d801e3cf27a9c00f1ea5024600780909e43003c7904f3b801e3cea534c00f14d1023e007808e8083003c0204093801e024a022c00f00893a2e0078e8a9943003c6504e89801e3a2274cc00f1d313bb60078eec9d07003c7414d3d801e34f269bc00f1a6d32e60078cb897e7003c5f94c2b801e30aa03bc00f00ed2fb60078bec97af003c5eb4bef801e2fba50dc0d503ae28dc50d812f209a226c02651019cd636fe05680a91b7d43ce4d189a10e7a273a841c51908ed41ee30280f2a04718140a14fc78a1613ba7cfc38103ae120a6a2cd4512753e6e0c581669f2f195487b4f8985960aa2791c18d02d139fe1a3834b070e08ca697c5631c4934960cb8346999f19ec2018850999719c435a4bdf90d220ea52bc3cd1065291e22d845517bd010e0078043008a1cec5234a4f83c21b8a523c9a314871f1439c4a3f8b5e14b42d6420b8426082c5f04a37841e0c7c19c4a33820a04a2513cccf186d288e3ec9178943f1f8c371426384c610d250dc3c9042e0cf212ec12d04ba10ca50cc67919b925563da884a919f152c18587f685df152c26642e3861610b213bc7b30ee907d63048822834b1c2c5e7406b8c5e465c4018d548097100c5f540338c5e36f2018c5630b5d00be31085470ee500b60d181a51099008e63c893880230bbc008401383ea07b419a401185c610b2007ca1b005e004c008800f006200cc513806b004616fc02589d5005a290c1a583b520f61df446789f313b100b60098011001e012c4ea8277004616fc0358033144e00b4018881913be27ac5ed8895143e10b4217830b1432273c5198a37147e288c1408239070a255251fc0130022003c025916d13a928ce01180130022003c2fc85f11386075c51f4a2f864e159c4a04a23805a00c413d4a1f8066289c01780312041149635e85250aa1286600780110026012c3a389d4942302c45f042778026003c008827680db1df44f9404b804600cc513802f0062207c1a44023801e00440098033144e012c1918993143e2764035802f0062464c52b83ff004628fc1a4834b22ee0ed441689f713fa32a444a806d085e293c0eb9152804700cc513802f00620d2c1da83492326295c1ff800f0022004c02583231326287c4ec806b004620b44fb89f113fa32a462c889500da21342178a4f0cda072c1c38877101239fc372899f1a5e268a011c033144e00bc018834b076a0d2400780110026008c52783872341008e0078011002600cc513804b0646264c50f89d90c56440451986370c72464c52b83ff00d62864508802300da27844ef89eb18f2316444a882b10963274426842f085a0b9c0d282c117d5287e017803112b70f741a549559386227e08283568e5b11542c0404b80260044007804b04ef46d48b589d4809701ac02541338b8e3712035c033144e0d6c791404b8066289c01780130022003c018804b1242249c49d89eb00da293c1a4834b070e0e241da899f1386) (ReplayFast.packedGroup 6 0x180454e866d0b7e02ac1c0881918be277a6ffc1511bfe2ac20d6c84d035a16b270ac3b506b627ca50ac281045a0d8c85c45b79c5a25f20a8c5f715a2054470d85bf0bea182c55a8aad0ac628544f08c791bae318422b85b69baf0f445dbc639105916de50a89eb112a054470d85f5156a16fc2b18bb715aa17dc5688dd7159a277c64b8c590b6e04743538a59013a285c70f8eb511122fa445688e51b8e076442582e706d210ca50ac1511c36182c5568dd7159a285470a4eb5879e296404e89e113be31e462c8c97105622b43c5878708022b04564884b19be1f045624e1f82a2386c2fa8ab50b7e375c56685b70bee2b4408e86a7013a285c47088a103b20da41e7919f13e627ac16088950869115e31b84570b01386e5db8ad51bae2b340458089011a25d448e91d89baf2edc56a81510bee2b442b780ad0152224c30686df0cda3ad41c48dc39016375a2dbc1510b6e2b34306880b0d7e20746eb45b7976e2b542018151015a02a40538e1b109a281467a8ca9142a2b1470f8ab5123a17d41b486df1ace16dc6e14eb58116022404690b91c9a0e2c550901319f9393605480a700ca052c0a480c101ed387e0a885630b8a470c6a58e1e942b285455a8e4b8b8a2ee250ac151015a029c2fa83691ace28545564e1b976e2b540a8808b0112023433d8ab5123a39ac2fa91da9bbf0da41ab4bb790de2eda6c1c0ad01522ad448e868d0dbd2ede0a886bf0c1a2b343058aad015a02ac70d4151953a39342e38d8302a2376c5664151976e2b540a8808b011202346ef4d8382a202b40548e4b0cda1b8c44985f715a205444f08c791c9619b405680a90dc618ac726856318c22a742e3858113be31f408285af0872160c06986bf0b3e15bc04e8a170c2a12ac41688290a0a0b1c0318d83129e0c94381845e9c97277c63e8e4d0ac604cc54e4bb782a202b405580a91c961b8c3368bb71c9a02b405481511c961b8c3368563153a171c75a4e4b82a2224c2fb8ad11c962b344478a9c9c9718ac7254d059a0a16020a8c15123cb21dc566425d86ce03541e6831b17f235720a8ca9d06de17dc56881510c6e18e47268563153a171c3538a59013a285c40c89e113be27a44f58c5917b631f465a8895020a37142d78a3f23ca0f3c03188a1114a2654890880122da122c12e808107f619fc1ab82f11095097604e8a59142e22848908325115223dc5f4910f178e0d5c0e6825d0489479640c89df18fa041451f8dc50bee2b4435389f3103227ac44a89df18b2027450b91e50582018c5f4899523ce19fc0e683fd0905479e52c809d07fe45d421751e594b2027421683fb07fe0ff444589950cfd38c606a833c8207040c33d85ac992f31f462c8c969b8f296404e840108062f1a0d9c227069505467268563153a171c2fb8ad1013a285c43b886f159a2b541c0888f1a9227844ef89eb019a034c6308c7918b21604416882911f6113c28282c70efa22245f488d902a206cc8f28ac51c62371a8f2ca59013a28645e391c788021f0442541b3820619ec01684030365393605680a9011602240468ab5123a393456685f3238d478e5028a031caa31e48e485809a0b113c68251d9a3b639aa8ebc4ed23b1393648e8ab5015a02a40458089011a39ac34186df0be22ab44088e149b7f0ef44154d65879e10b22fbc8750bed35761ff8c029aaf13b431045f78d7e478c2fb8acd1aae0dbc54e860b155a1e8c7264d57815a02a46b286e3011602240468d5d1aae475a6aec7a323c5355e05680a91aca1b8c6df883f0bee2b3456a866d0d7e16fc6ab8aa507ba3e2c5544d578bee2b3456086bf23ca355c55885fd1ab947962df8c529aaf17dc56686bf0b7e20642fb8acd0ac602b40548d650dc619b435f85bf18fa16b441f83b50e8e27a465a89e1122631842b185bf14b2027450b8aad0c162a7407f80d51aae161419e8a3708aa291c10a887f02fa226c026812e8bef201c35f85ff1562182455691e3015a02a46b286e30cda318c3c98ac108b22b543be80ad01562b242fb86eb0e1e317c4d24dbf9aca022c044808d1b7d478e6b2883aa3c3022c044808d1cd51d9656489e113be22bc62c884b17a20fc455483ab05061d948efc4d50c41476e05680a923b61b7a8eec0d51539476e34189751569471e8e386dea3b30a9c4c151d7a38e2ad28eac2c10859474e434883ea3a302b405384710999472e39d8acc9c9f05941d84ab9957224742e585c51c9d3b9e4898c7907aa3b9c19e51c78d0639aa82ad0550aa144064b485509c6b008c2174e3382ca189a713c25304f536fe6df8e6a9bbf224c8804ddd9282247c6014dd78152029c04491c49b6725fc4bac59f015a02a4044808d108a470c5628db30b8a174c2e585cf15622a7455e8aad0d7e312c56089750dbe205c70286a5154221d45688e311bae379406090dc9baf02a4053808b011202340a48143070a032485c831b079a46ba6d9ce27155a39347138aad23862b1471a80fb1bbe20644ef8c5918fa278463c8a59013a285c6d98ad11bae472c426884907e206b43d982f31bba1df44f98829076a060c7198ab10ac618dc04d8ebd978e0f3c5f44e33a0fe472c2cf808d09461ce42cb81051e562a7455480e31d7a260a6eec0ad01561fda6ebcdb315a238d407d8ddf1032277c62c89e118f202b4055862b10521df46eb8dc11091)) (q (ReplayFast.packedGroup 6 0xc6c726838b15420f3419a833701923e440a14cdd80d22ac40a88abd142b175c3178a14978b37d45504a15978a20621c1c3c3235d01a60348acd0706337c54e8cdd142a2b526b7c27f1b06094a66ec0691b352856046808b0112260c85c91e1079a0ffc6188cfc9307224c56080ab014e35ba034c151157a022c044808d1b1642e40348a9d0bca354c4f08c79179d223633a8cdc80d328541c18893158201a4110898301c60da4446406980d22b141c180ab014e367c1408893158204ec7154d9f9b3e0d6c446c08d011602246c590b906360f340a88abd111a27dc6548feb1e362472446c069158a224c5608dc30b3611c44464d9f9b3e0e0a6c5c38311262b041168d8b1c2b03bc702c3850691362e4498ac100d22b147158151157a2a742f2889315820e0c1168d8b0b1e0d2470a834a9b17224c5608bb5070528560348ac51c76224c560846b07062ed44498ac108d628542cd8593003a01a4562806501e618144464a1591262b0423580690706362c38b8e370c0a2a747148151157a370c50a89f69b8718ac4144d8b9c7e01a64068068942b32a4854406995aa0e0c4498ac10156029c0348aa9142a2b348f08f2b140631e46358aa51adf08b46b74c6b878620aa50acd8b155a0e0c4498ac102a22af405580a70116022404685e112ea0d6c50a4975877a27ca034c151157a2b546c58aad0706224c56080ab0152029c0458089011a01a44088ab50b92202456689750c2e046c6e182810282081c11680c921720d8c6354dc381160224046835b070a475c4f94069902205440458089011a1a8c0348e6a99bf181c1c58dc280d3224c560808d00d2337c7074d8b8706224c5608151157a022c044808d1cb2312c23891d1093e2b342df8605176a11f455a8a9d217242a44ef8c7d101a2b543388f488707224c5608151011602240468069154247645628d8b159a1d345568e0523a2127c66f85bf0c0a126454e84f10706278463c88290c5639ac310880d1e59362e55091d91b1547860a88abd0ce23d928edc3ff22c147664498ac10e861d145668e591559475e1e690b8a3970804119493392660f5a8e1c6050b2d44ee077859aa2470a9c3ba4ab982a22af42df85d7157246fc5585093803603da827c3f31b413c761c2860501de3bea781c48d227525fe217843505ca0c42449c97f158a224c8e54eb588f2134a72fc31b06a9224e4498e5e9ca33d6c5544e49820204b2722c809159925fe449897e9c3f0c6c7814e0d9c02212a6ffc62f105116de33885630c5e16dc2d54df185820b1c21a4def8a0e140435e4dad857e0c426c8c675212501ae1b9806a9a9f1704827489391262a8439f8ac5101236425f3ca0519ea4002449c0ad0156029c0458be70f66353c56687fb0fee21c43be8ad111262a941c3827f1b062024129489387fe224c4fb8bce9b0702ac053828103fe09fa6c0c28104fe07fc11a4d4f82a22af41b48d4f13be316467f8ab5102236b2252c44b0949353e0a88abd10321cec2e58d8115892f9e0a88abd015a029c5f38acd06d21b6c5028ca910321cec3a385bf0b962b1455684d1093e2ad25f3c3ff17ce212a605c79310752f9e5f38a049127248448a88930156029c1ae831b22c2353c6c1823915622ad413d8c0b1ccd360e05580a706ba0c6c8b08c0304722a741c5827e9a9f248448a80ab014e0d7418d9161047209ec13f82070716375454e4be799ea224c42286fd02a22af4044808d1016202455a86a3158a19c439e8aad1e3a2ac42b185c11b8a38343078a9c8d7f33d42fbca0519fd054635f91e502a22ac42fb8aad0bfa37fc05480ad0dbe2f9c046808915aa476c3528d4f093e39126a7c151156217dc55685fd1be12f9e0548dff015a054455885f7155a17f46a786de90db05f4217476597ce0c422fbc6bf23ca054455885f71ca22ad22fbcd830bee2b443b28aa910da2b541fc83bd02a22ac4353809d142e25d42e78601090627cc40c8a9d03a627844f58c79112a23ec216850705821bea436c76515521afc6ff8151156202b4054886d1d6a215456685cf0dbe360c5dc83f3064618044ef8a9d17b6300a3b2c6bf0eca470a6c1c151156202a4053835b07020dd454e8aa50c02380a3b2c765159a21dc35f47658bee2b446c18dff02a22ac405680a9011602240468765156a17a41b486df0cda21245028915195220642f38a9d2282032407790b91b8f0f34667c31b066d1d9635f85f715a2360c6ff815115621a9c52c809d0116022404689750b9e18043638a9d070220644f089df13d227ac63c8c59196a2254424884b199e19e41f884011b8e22b4735895f120e188460287651bde20b4283863b00ba448c0c0817d1a3e0c426f7c09d142e0ed41e883cf07562fa43c291d715911d960a88ab11bfe1afc3638c050c4217dc56889df18b2212c1f88601153a0e044f983b50eca475c1d54d838d7e47947248ac91c3e476455a8d8315aa1ed46f751d98d7e25d48e14e1f8d7e387c8e1c86f15a9387e0a88ab10c022a741c085bf0bd22ad440c89df18fa2f6c62c8e4915921ef43dd8a59013a0ffc7488e1f178d39263d986bf10ee2b3405680ab0e8e392275ac15115622ad42f48d829c3f296450b810506de442c1a98325064e21fa70dc01b02cd317e3be8ea28d7f02b40548dff0dc647843438ad502a22ac435f85ff159a) (q (ReplayFast.packedGroup 6 0x33d463c8e131b7a36bc2d58829105a332c22d817f091a1e2c82a5047a37a410e032827500a140ce15a8310a00f14d485a4ff994062f427e2c40906460d627c4c10d011d3ce64148e598db233f2728c2c9063139365e886d91b7d3916124827c9c87102471dc9411406214a6fecdfd1cc5384616b83aa9beb228447e82909bcf36fc6f0c6d91e5536e61918b0c9b6714342784d6b86ba35aa6d8c5631b3f45344144d8d965e085457a4d838c5218840c681669adf01c43354d5d818a059a694cad9161a337e1b383f32179330603280152205329e8218b7098eb0fac3148621031a145c3354c638bb2075c6f38d549897158c2e089ff100a123424589271c392fe630484c8978b2fe46014ad580ca005c00c801513b12b4626784d10a2211e2566c73f15f52b26027827e958b0c140454ac1953a2b82045c065011525263ff8948800b0cb40024abd86ce3572552c31b15491996032818900ed198633080730cc92ae6400916c92f717344bd420b8052082a523c029148d2ad601e8c74800b21140024ab18702433a556c35d1c852a961b08db8954329147e24a9d86e6465a52cc5c9200d224e1b88ca68bf71e9487d4529888214a229bc5471e7112962f49090887710ec88d4127900e049a0a8c2bb20d5045617e904681ef14f425240ad84023e22055c0c5022902a6267853709a5029e0328017002a00644d1409d81c6031a046c0651981022e00b8ff881132d745d38d4f16d901a600f823080cb01a4568808d011602242fd90b9154a2ab44498ac102a22af41ae831b15722b3403285bf1032278463089131c8a2ac404e85f9156a37842278e850c56029c6c18714814f023404580890bf642e44498ac1040e1c446d8409d8bf62ae41c88a9d011a022c04490b906ba2b3403285bf10322784489831b11262b0405580a701aa375410387170502113c04e8aa080cb2ae45668aa5155a02b405384d100ca127c6d98ab480cb2ae44498ac1154a2ab462580ad014e134c2278ac5011a022c04485fb21720d745668151157a2ac42eb881913c2244c268831b015602a4032890b14b20e442dd8143019203dc19c801b040e389a562c08d011602242fd90b906ba2b340a88abd1562175c40c89e115420e3c04e8e4d23b92ae60348ad11126318c5604a1791a225e2034c08d011602242fd90b911262b040a88abd00d20f343be8a170e2a2ac4103862f19b237b2393c62f0e4d296605580a7011635ba50bcaa5155a224c6698ac0930719bc2d5491d88e2166a04ec91318c2023404580890bf642e40a88abd14b2027450b85850b12200c31686311b1a0ce22fdc983159a24742fd891d06b6224c56080ab014e37d24c1c98315420d9448e4aa988123d6a48ecab9123a28146548e1110122b1455c89831542247450289211caa224c5608aa9089e367a554c89315822a945568e591562054455e823f1b06318c71d8ad110d618bc56a8581100645c248ecbc5159a2aa455a8ab911262b0440c89df17b6203c4088ad5158a35cc5648cdf191e2a846948ad11552247455a880f1022210456a8ac507ba0ffc11f8e509a532aa455a8bc5159a054455e8ab911262b045528aad00d220643be89e113be31845ed8c8f0e262a842278471156218bc2c0880f1022200c56a8ac5047e45c2554cbc5159a2ae45548d2915a13d963178e8495532f145668151157a2ae44498ac1011602240468e451562158c40c89e118c224ac6f0844f1d0a161431580c91cd63d9438a834b19be0ed41ee8dd31552189c1f9832320653d964498ac102a22af4388884107ba2aa46818da515a939164498ac1154a2ab42388d9e9a5320644f08c6100d21df45528aad11262b043898d2908e22ac255ccaa5155a224c5608151157a2ae45668e59156217047b24ab982a22af42f28ab9153934a64498ac102a22af4034862f0efa30347424c3b879a37b2552cd8311262b046948acd0e2a081c61d8ad100d2474450289151c8a209c5528ded86ba37b2722d1d11c8a280a8e8cd29178a2b32722cd29159a30ec5688c791a862a96552898315421d147228ac49f2303242c44e459c8a34a661d8d8302a202b405588151a5221e43fe4d299b0602b405587411a521fda61dc8931582318c5668f9118762b527f5c3ff047e45826d8cdb106693e464498ac118c62b340a88abd0bc2360c05680ab01160224046874d0fee2a843d98c8f21720dd440c8f2d93be38fe62c86da9c7702b405587fc9c6f0cd419e832101b538ae3c28bea9c5327bc1d54de191262b046cfcd830e25337e4498ac10efa1e6466f4d9b8b6231046634d8b803603ca6c1c89315821df43d18cdf80d22b4266ec5f909a51c9e8f188208bf70db4550406980d22ac40a88abd0bf61c9c4fb8ca919ba407c5664cdd8e4e27c462c8bc582a22af4403880b15aa33fc55a472782a22af40348dff156117ee2fd835b11262b0405580a70e4e2b341bf8bc48e4f260c1b28aa08bf7022c044808d21720d74046808b011242e40348ab102a22af431787270bb2170455a85fb13ee295a393c0691562054455e862f0e4e27dc414472799ba2b34046808b011242e40348ab102a22af4317889314b2285c66f8ab50ac620244038ac515aa0c6c33885b711d63de4393882099bf33746f045fb9242245466e8acd011a022c04490b900d202a40538a9d0bf6) (ReplayFast.packedGroup 6 0x94410252bd97022cc458d83bf15d14aee5ac86f116ad2ea65d18ba916114ae65948563164d4a8e9518b54a12b42545ce52b7971a1ed45c552b590de1b72920c38724814ace1c38344a5632e445cc873f16114abe5d38b6d0ce22e1a952d2a516c94ab65c0867116cd4aae6f48b8d0de22e2a954cb6f17123d945af52a796d619c45c24baf975e2e3a851cb8921462e92952c67116fd4a8e3178b7ea5434a849518adf0b9a2d4a951c5c10b8e2b92950cb63169e1764570529f87c201da94ec51108e94a660ae8195076107de0388193032e4a740cc862b002a00640fb9299132642bc40c529d8032005401f8cc10b7e050c4e185df0bca276c8fc89d683ef006400a819703324a6440c89e118c20634315816f00e600d44b78935234a0fc494e9269101e00844c3864d0c8e276c88b8e851032278463091870ac6277c63e8bdb18f220b44148d43079e141445288a1117a07dc00584391aff35fc06c529d80e206640c683b1055601cc8d283f113be31644f08c790c560064414884b109a1df43d9866d0ee613bc422807302ba189420e91a4a53730541a8529986b60d8c1a389c8a52f01dc2728f3aa52b1dd43ca8eed23af46ac8eb41bd838606f41d9529386061072203c1bd018a046a202c405080e2f1a934c01724d14a461f187ab10794a3e1ee8b38a51b452c6e9862698d3166c2c980c90b7e31a419b528ba296189c6e9859a98933cec7768c48a51336f45b04e45843e391268ac55f1a294a1e2fe91e8a50b0cac4745283844230a2940c5ef237d49fe2f7916301de165c28b8e8b186649f6114834ca2c703bc8b1527b893e1ce2924c867249149e61e18c6b24ef43841cd40f38b322a3407952758d8e1b0c2c9527389da1dca938c0d5235d49be2ef85db15b949ae1e6842ea0bf417c935526d85f21fe2935c1c70a8e0c1c934c0150032274a82fc547038e0c1c00b41d383a6417a933c7fb0fe60b5418c526591de2292931cca10fed498627691f2a4bf06440f0525d8032005400b8020a05b23ec1cd862b2059496e03b84730b25234646889fca4b318048fc8596a4af01543088146a4ab126c2de51e58d124792929c7cb24a30c543fb524f85da07cc3918244998b331435c51ad8ac627fa70bc7bd235935360758346884b0f74670834701d632e2210c5cb0ce218bc212882d0842467c4ef89e918b2384c213cd4d198d10863388421084e385c66344258c5e19c44fb89f113f632a462c8e13233e331c21286b6a49b177c6a9511b8c4a18840ae84e500ed28461e68011085a0cd415e8257048a446c10d472987fe1ca43798a10a1ab0f3449d89f7140a1b2c2178bcf1a860b048ba817d21a9492e49088eb0de63872774c3df1dd1474e32a91d2a23b1b9c88e86dca49334f491e9247907a20ec32e8c3294230f341ae831b109628145018a0b122a248463c889506a20d4c6a18bcf057a0cdc00981810a0e2842922c2cd0559490e1108716a483087c1a2523f907e20ec91ec7a91865322e52d86e919150a8e1518016a477072c78e5239908248de1f0923587be01da919c83f10760f84641523187be3a2a917c867233521f61a2887d06953a2643a8e8893731bac6c2877f137148b657d874916c934fe4258c9d1a7d48ae58d8b5716062ba478e8b44a3ab0b1c8ea522986ca0c9411d9170a44f280c912c92b1d2905a60b48077037e0f7c14d83aaa4471f243e58014a443038c8e1521fa43e2c043a18b8aa43f1cec3a48b02a3432e443a48b0880cb01948d051a380ca468a8d2c065234941660329058a36b01948da4e8980ca3a228cdc065233546a603291a8801f01940074dd980ca3762619c065186542de03290b699070194641511980ca4462775c0651dd51c96032872499570194655504d80ca413279ec0651e793d4e0328f529e77019479d401780ca005a00ac0650029006603280189d1701947454ca180ca328274cc0651d313bb60328eec9aa301946a84d3d80ca34f269bc0651a6d32e60328cb897e701945f94c2b80ca30aa028c06500a1014e032805280ef019403b4bed80ca2fb25ebc06517ad2fbe0328bee9e470ec41d581bf1e45462e2b1918b233d48762b285671829486e3e7849d0e714866032808b002a006400b80450e71485e3c98776a42b0194326864900ed484e0c89072a4230b5c11a520f80ca30cc41e920d85b20d2a041c0650032020a732c0650d361a74732520b80ca08b464787170a3241628d5c0652355482616b920783320fb2902d0c92407008c6df50558d6a41dc82a52018c5e398a8ffc06517ae1dd250fc7e1143d42ae0328019215547f60328c330f463a6a8fdc18d1ab93bbe0e38eeea3f30194329865700ed47de55c88a4a3eb17246a551f38ef21dcc18082a8a3e31d0c57a51ef80ca005c00a8019132547b61f983691c39464e0329193107547ae03287a31d361c928f4c06508e2421c3898717151a146c16c8076a3cf14f422584ee89d3007c27482aaa3cb019427280770c8e055c312411381f6044c5898d4f18822f426aec1bd1ab9478637087eb0dbd47760c781e0a3b3071c0df8624a3af05741d851d18e762c6a8cbc7b5163945b62af86dea23723c4476510388a22ae20fbcab906a20d4c4a080b103ee2f9287dc113011d433e0e180c6a16b0774372506b8c5e19c44f285c10ac628145018a091caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139c049543189ce00626b7c0751add5096a1885d7284951861d683b105fe0aaaa2fcac71516292486a8b9ea8bb0b5c1f7545b8032058c31454598faa218aa2bc3cd163d51563388b4ea8a7102489a53bb80aa4eeaa28cba527de2cd2a27d1ab27e9513611f8af8a897350c58e5427a64a0b2ca13513796062e6c1ff9136a8931f1c5e05447968e17845c15445808a01042de5443877a2ce2a20cb2515ee39ec5a2543f970e37845964c1f87be307aa1ec143072550ee14d83b2a8733eb459b8b4b17322db45c38b5d090e19c419191aca86f1a5434c8018a80b50145c15435968e1d2c58254338b86171c56e53779f364ddaa18cb3b0bc22d4aa17c50710554c4662c8c7d27c22d345b78b9b207e4c446a5542d87e62cbaa15c62f1bc14f869f08848a46b21042339234a847508c5a35429820a397aa13d1ab075550962ed8b40a8472d645ca8b6925c650862b18d4aa83f0dac01793a7003150760ca80c6874b189c1d28778a8371a740b289e3263550661238308a82f158c7c954158c421894285815d00ed4b4e969824d002d504e1ef8840a8230a6c102540f9736503658587451699502e6b98b44a8130a9c1d95407869604ec1a254058c5e2d62a01cacd16cd4b4e9698016a56b1a1c95a5401965e2bd439f8b309e4b026479253ff97fe0d629fed37b251a374c9fdc09725854ba65c58b0314b62c6a7d6cfad167a4ba45a753f9a7522d5a9fbd3b116d94ea69d48b98a7eb0d2c1a2838901e94fce73d8af8a7e32e145a48ba525822dac9538cc71882352a6f0cde111f54fbe47d86d917a139ee11f8e7aa7db20b41de8d4316194fae1de83cd16194fa60828f94a6df4dbc87f85d316794f9e1fc8b24a7cb18048df53e3973e2da45c1803316b14f8642693610f6a4f6a9efcbcf16194f7659b8b2d0c5e2c9a9edc3f916614a9e9538ba4a07f40fc5af534397a24d0c59653d981da165a9ebc07727ab03b492c402f89d600ba9e9cb2d0ce22ca29e8d1ef1e5649a29e7d25907254f3627586850c414f2e31286270d36374a9e4cb671b8a2ba29e3cb691b8a2baa9e2d33316d62d6c2e38aeca6674ccc5a785d315bd0bae1cf839b05d60a4a9e1c15700ed4f0600a815b277f4e5403b53bd989a28929ddc38f02814ee659483f31e3d4ede5ab8b4f16a647d459d53b580e2056c04882a8a7673df455d53b196c618bc5a752cba5962c329d7c921125908669328218a75b041c55a40c1818201029d5c39314c14ea63178b80a74f1dcc1808778a74b3cac59853a3848e08129d0cb19273f0d8c19b539d802a029c00b873b13414e6e5b68b5d164232345775399843a08129cbc1e520454e563ee82990ee94e4e0b0808ea7232e449c7c73b17314e361148344a71731ac58b53898a82374a9c3c2cd06954e167ea8398a7070f0c1cf538185461dd29bfc223257d4df614e8778a6f3055c0b0937900ed4dee31093710c4d4de6801808ea6ef4b0c1a5537596da2e646a58b4a9b730c6c6dc537396d22e0c9b08cc6a6e30704961536f95c2173c56e536d970a2bb42ec8b5aa6d72c942f08b2c8963052c53284b1028d4da65a4874b160d4d9e1fc8b2ea6cb348423b85170c414d8e1fc8b36a6c30fe4599535f8c9634b29aec01502cd4d6e3208d2ca6b34cb44168e631d0134a66948b16a6630bfc17c82dc874f11243bc92c917820e9c31481c726614d5e1b18b18a6ab0a7c3bc535396d219c45c15351883a4ca60e39328a037406c5b2534d92aa4ab28add34d22b610729a7c0ab0b794d3620e81c3038e16f29a5cb6d1642387c5775349820a391a9a3c1c319814d165f983df20994d0e4108b28a65f0ef49978d26a6832cd46938b1ea67f191c03b533d96ba158c5b6533996b24ce45af533b96b62cd45ce8b6b172e2c7c2b18dbd0de20c7486f533992aa2d5a99bc19703320d2a20fc097083d4cd6594810515b54cce2ef85c515c14cc62a38018a65f43841cc532d91f62cba936c30724d9107e04c841ea6572e1c2e58b6ca653025c0df8dd30c514c9e191918aa64b46ac1a553239e260052990c36f15cd26c64d88954a63f301498ed2f50c414c6e00a853f1c6528460098a10a6332d343a08b9aa4f30c7493c53178b9e171459d5311a6222d7a98ac50b089211d278fcf1f15f54c4e59a8b1f063a0e6a988cb4d0b862dba987d03915dd048e0918a1ca61b2c94598930b8e8a2bd2984c3751fad272e18e89caa60f2d6c59a8b9d16d62e5c58f831d0ac63dc63788f7112a94c165af8b3917422dbc5cd8b23174a0c74981c37526031bc48c552ff800e2ce297ec3b72311313e6278a28a5f72d7c59c8b2315e22e9418e8ab0a5f3026420b52f78f6a214a97acdd30892024a6c6cd8d1619465e8cb8b1aa5e72e7c5908b6d17322bbc3da8e1f17fe214a978c36316454b5e96b8f2aa5df111c25152ed973e1ed45cc52eb870a0d1a974c5d516c54b0e06192c2a5cf24bc40252e597262d3439e8b9aa5c72d1c2ed8b58a5c32cdc5908a5b16114b7e039807507d94b761e68b18a25744ac5c952db84460b722dac5b509454b665a5874117314b5e7d4903ca5ab0c0c969c2a104094b462098415002d4b3e5aa8b57259b1cfc57c52cb966a2c9c8c48adaa5930c1c17f8774a58f071c0df8622a58b2bd43a48b2ea58706240b352c197622d245b585c91709339e18e8ce6a57f) (ReplayFast.packedGroup 6 0x56d632095b4ab974cfc3124f118fb63c4271ed33f23ca1882062c0c51c7a18a42868624a947355c6b784ed1aae528c93053c1a7024f040484ff58c9a485488c8ff505961dd2a3bd477105147b619191ec87db2fb416683ec97f713945fd55c9966e2d745b68563064623a289ecb5d16da44f459055c79cf62e5a9a2c7a32689571620a9473011d4d164339344ab871e9c650815d291157065ab93a929f956fe31286e326bb06d40c3935cab7b08bc90a9468ab232cc41de9590ab77137403b55b98a1a18a2a26cb27289a3d6aadbcc7b27d956d6312859b037e4b0aad9d2c90eea02b438c541b97e61eac8ce52739cca1f54209927328ce506aa4cc4eb2b5e52645ea554589d65512abcc7932af156c62b58673182956be776946cab5b18ac3134887877a31e44958dbf07321df44434a6d86f229b28fbc48b23ed56ae5ae85c516d956a600b80191341569e9178bf30f560f7c6d3559bab362d0aa33c61b28cd569600e84f0ab4750145cf55a196fe2d94ac38ae6ab3f2e1c5b6958715dd5626ac48b68ab3b398c6a18b18ab372e2c5aa942116c9566659d8b3d161e565e2b19528ab2b2cc45948b252572352aac9c09701321f4c20b88629b534d7400c8da8ab230c8c1cd558fa6b24f7495194052b1b1dfc6df558b9cf62c02ac4cb8315d6561e0eb8a32ab0b01241885583966e2c84ac0c3b706ea0c7463453df9b7e4f7a0fbc01703ed55fe2098f53012155f64f08c791b7e278463c93dea15700548558749134155eeabd8624aae7005400c9572aaf74b0c2cd5579aaf255eaa0fc4ed283d55ee5f98da4aaf301c43e391ff059a369aa3cc07128f155ceab989d8aaef03ac975557596da4fdc47d8b28aae723ec4c95571882a4b4400c801513b553eea7d8b4aaadf043c020556d91f62cb2ab5c0ed238555a60d081d8aacf4dec2cd4d9d9b3a2552ab2c8031945558e5eb865117de20faab0c5970b26557e7d0928caabb17942ef8b52aab72c5c2f28ad8aab32c341bd8adaaaaf0a7c727555585fa080c12955538c0a164aaa8c64f1075553e1ba8b1aaa9b0fe41db831d29213bde0ae8ef723ad552e26e84e109515526305838501d6077c77d5547845201daaa2ca0129cd550e5c085cb16cd55065c085e515d154fe5aa85df15cd54f60c78191068d54ee56d88fb15dd54e66a8883aaa6f159c06c55358c0a46fa942cfc9250a2f926fac7b91be946de3ca91b6a99722845f488ad12d20744a65553380120ca40f79531873254be1cf83f7029d54b67769502aa570bfc1d65529863a23a2a93c2cd17d954960648daeaa470a5c1d5528b8c9634f4605883b197235440c5928aa22f006488b4f599dda1f2c7ac4c8999122782a90c8fd05d1547e1748d76aa3b38cc4ed551b83ae0362a8cc14d1395545e1db837508595456596831d162d544e59e8671168149ce7a9927313aa1e5c77684ed242a2272a88cf2b1619543e1c28aecaa1b0cc42c254d7aa0e535aa85c6330f1220a2a75c79729d554261ec938caa0f1e2c1e2882aaa0b444c4505503a8da540c00b5261803e4982a81c7cb2701540610e829d05b953fe2768a00a9fb23ec59854fb91f62c92a7cd33f223546de27291b6a9ef13940cb8076a9eb276c31789d6a19f51cc8678014a9e713b4a36917928b553c603b91ab032e0d32a77cd2500ed53b60ae8628a3af475c03b54eb87b20c5c14f822905b91ae64b486b8a4e73d4c93989d4a9d327dc86a804b8802012a0e7c06317d225b45e38551039d1ae65e3855103a21ae2a73d21522354b6e14e92daa9cb51e403b54e3a3565342a70c79509ca156c23686490a39537e05080a30865537600a90aaa9b7156c28e529fa9a23ba494f54d998662102a6bd03b1f0953564b38550a9a74ecc55785d7157553461d683ab02ba531aa67c78b299b0f3c41554cb8aa21af2a64c6750cee2f1c5f4863507a220b2a63c29f00ed21b64f5889513c231e41e8886d105935965f9911a861f0c3c6b24bb787aa2eda8e5c2cb2395012e6eb804aa30318e48c0882ca98b14ac8ca54c3879610baa60c60b297f06d4a5ec18703c152ee18d8940a9730ba43b454b78c8246328efc8af18f2398c8ef8c269aeb2c6c6ba8b8aa4df49bc56f85e7167552d659285db164d52ce2708090a9632cc43da8b32a95f03a42cd54ada95a08bc5f98ed6a95b0b5c3cc8227186613948f954ab845e2fcc42054a997a22c9aa53c6890c4952964de8a06a1ef1e8c32290f6a94718a40c69118a94318145de549f8b7e2eac5de8a74a93b03ac1a6549b8ae2416a8f8d1f1166152660c68628a92f1df4a485495a91248545d9549386c62c3aa3cc0f128f152464968a050732212c13bc28304ed523e1e1831d0731523632093e4a9170ffc5d25489a42a1892a43d483169552160ae83eea9072cec3178b40a8c7518c5e95345a68a20ea9a9c3df17e5325662c8c95255a25549a9548187660c240b18016a8ff33841178bf2a8fb46ac1d6547b97ea212aa3cd2150b3551de8ef875ea8eb1894310815d09c201da8efc62b23bd51ce0b28c0522520eb43149215267e0664286866aa0f7166c83d8592979b2f340494083802a020aa38c0170032005492e85cf139d45e63e59178a67f190c99f546f9c2208c2a36c4eb0f921dcaa35c78717c151a62c9859b01de185aa33d1292429519616b9214a8c7)) (q (ReplayFast.packedGroup 6 0x2d5c5a78b2722b20ef41ad887707e60c8c96692070abe1b743158c76a59b0e2c9664c7795be300c63b891ea2b31824903441b98ea21dc4118609083658fc5984d33a07e2d345b78af1090e45622f9c3f921c1106e63a88771046183430486a7240e17cc5c58d3315ce2d0c1f983670ac604141918487083517ce63a8877104618242f9860d240e16fca1c8ae916ce2d141de83f306ce0c8c2b18c0308b2247c490960718c231e44958941127618e42c28d852b22434c1cc86ef019a30e2a1cc877104618342f985bf2872201caeb86250c561b3cb18964b06ce23ec9f789fd0f6622543fd830b1ead592e50e8a5f1536592c57054398dd221dc411860d0be618246dc880728722c8c56c8b132b33158cb27543986ba0ef4374964301aa0cdc488873d2b31481ea1c8b569fdb434c7f6839a9a4b18a46b7850d240e34943354c75900e31d2b29cb55184e2d62b28c8eb21a931d64058c74a5cf43544908d6aa1c30dcc06a9065a0ca4352698c73d1a6131d663a90e1165a2e245c38b8116fe1ba41de8b5316c6158c312814d06464b9c74a564f8646250448f8abcac9b1cf45a0564b8ac61ba447d93ef1bc227dc3df87c10cf6395447588b10b020ca41959056ac734fe4b1c56418ac63dde7958f77140543868708b9917364fe49ed94fd13e231646639066a1c3202c870563dabfe2e42aebc0f5068e0d2496f95d6ac6f0b5c03b50e1a1c22cdc5ae8b91174e2db495786e92c6b158c9dbcf811e55438663a90e127ba4fdc7dac625029a50fa042ca31155e018c4b688a9121e22844698b5f27ee19c47958a0b112a28247098a031256281467a83f90b7e3ed4255860f25ae2b7c12a81d70d7610c42a8808506213ed69fb9487276e121c4018fb50b61438663a96470c4a05348709631167143868708a29154e58d459450e1877a23ec8708e94a87f18bc5af83f3064633fc1de8f2e81eb030c0c480f498eb18acb1b8c75170e29fc55d8b7f16a62cb45c4943f2ada1ba41de83f927de14c44fb89f10f8224a4191839b11d606ac2b18ceaac6f18ac405963898eb202c63a55ff8e7a2d2a608c80318220d1aa1ccdf316a940f655a85aa98eb18ac63a96472c6e4a84b23963d2c6131d6aff862b2c8e58dc63a83890716001a63ad03d1ade18ac63a9641000e50e402784d3099e15543f884a90502007c11a54399f5a50e2b20cd6f240e0d1c1a281970cd6146c286851323f618a49618097012a06d405681490ef21f7c3fb8271063157fe31596472c8258da560cac1174e2bc4591831d15392b06b24831d158257fab24cb132c5a2c82b20c62b2c81591eb1d8b26ac8b3334035530f974e4d8c98756438e7a2b72affcb6d255e2ff45774ac1a7da27dc4758563158140f631595ff101640f2b1fd613165d58be39f8af4a07b58e4b1f96392c5e40f45c38aff2ada3f8c73d562f87164a84b17503d800e0e2481e5641ac7658e4b1885bf2872183cb1e55ff904616fc40596392bfe58bcb1fca29154e2ca45938b39166e2cbcb198b2cac5f58e4b1f8b8716fe58bc5a9563fac7258c4b1d94391d9258f2b18d631174d58f6b1e8b6d255e34be57783231a5d58f62048de111f619c44fe8ae1112a0d9c85e5439ac7658e41919439172640fcb00cb4d0dd2116486f5439ac72544c5c886e92871544ea89873d2c0158ee5ae8b5f2c5a2d3aaffd5ff2c7158de5148aa72c6e2ca2b1ccb3117322e6c9568de0abff57fc5c38b7f16a62cb4b17cb632ada1ba42b1962eabff57fc307903d14522a9c5948b272c6f2ce459b9635965e58ce8358cfea07b4b5c81e8a5115262b3c5c88ba716122db495786e926c60c8c1b28c4aa07b40f4b18cb93207e23ec374962f8646453281ed03d2c5b19c46f052d796ba2d7c57c8b4f25ae2b7aaffd62d167257fc597562dabda3464b008b92ac53146cb14562b9dda19acb14c5130ff9589e58d8b190e7a2c3ab12c01d2bc618a2b11c18b0c4958868269551186540e65978b1917262d545bf8ae707f240e286fd0df0b01587e5ac8b691a9e2e0ab0ecb7f0e7e2bfa60ec323047e0d9460e561b90e24a445f9923ea47b48f441f56198b4a492ab0bc20f187148960a69224ac2b00544d056138e7a2c92b08c21506e2289a89ed13d15dd25de5af8b6f12ee2bc2b07c6410bfe164ab06c119018d582e16882d30695582627286430c4156a600a95a8ac0f36f466694fca07b2d8c57d8ae1207a32b473d52d78ce24b5a258c0ef0712181c25856058e962bea8acc32322b1580e4a28942ac034a946f05513a906544c6f04cfb890e33eaaffcb29164e2c9459693dd2bfd4d0e9b987b5268557fe33889e4abfb2d745938b5916aa2d7caf7877f1c994b369668b54abf7102459355f98a7a47eaafbcb6f0f6a2da2afad197164557ce5a387b5169957c695b8b92abdf2d643da8b5eabdb2d2caf5c745161157a659d874515f1579e3258caaaaa31eb4aa855b5ab6a218a8fdc62123f618a26d8c62f1b6149de19183bd1b7e0fcc93b4ffb9ff62daaaf2c22f0e31565e5818b050de22be457d959715e5578e2a084f0abc32da46018aeaabbf2e0c0eb8aeaabbb2cb4594958715b54be604b92f8abb7025c00e84e702ce18a2aecced70c4a575e16b95d5831601daae9c64510d232aa61cc42d085e0b840cf8c38aba32c643748b1aab9f2cc4ae6c7411649) (ReplayFast.packedGroup 6 0x2c4456f9647877e32b470f5643aaa21e8c3925435a86a2e3275bceb7169d02264058088ac332ffc7ca50c991f6008c86455edabda2e62985ce7b161146a65988ac1261536562b58d949e3f089c8d44de98a2e1c4a5e2c0d506c22f1220dcb330ce23e4a044c41b011237a478f880717323874af5cb4b158257aa78fc08910ee37a45908b6d16ba2e6420d88071c3a3c7c986d619201d3c7e1ae8b37076e158c78f8aef2bda44de306962c9bd3106c0448de9100e21dc70e8cf315824c3468ccac1281e2a6480e89212772346419191369a332a64b218d19203b0fe41de893b13ee28142168dbf10960c2c3be901cac872b743a28ad699e7183467954bd8e2a081c6f6545f943a297c54d835d21aa2484475872922c14d0e37194bd0c4537a60448de90835403e3c887130e2a4c548074f1f863a3504488891511d21bc45d0936128bd37a64038e1d10ee36e478f9343166229145438ac316ae2c6c5cd83bd07e643841ae90d51bd22ba448a80fb066e0324b21963e9e3f36e45a78b29146a2acc53b8b1316de0ef41f990e106ba435457089210c1a3c7cb16c38b10454d0eb16963f1d8e101c9a1964390ee1834411838b00aa050c0ef81dd1942059c389801d262a34d4310563f8c4a18a499f93152c731e9c3895343a9464d0a646c3f9191958b63c896192c121c4c38a847513de2f8aa51c35d06ce2b629a1cdb926862c9c59c8b0d04ba2b6a9a1c3bd26860fcc2b18fb518ee247c489905b1a822c727dacad915e2287452f8a9b15d63ed486a534394622abc5398b5f16220fcc56f81051bd1387643b86090abe208c37286dd208e077c99f87579856328416887fc8113106c3ab8b3717322d745c38b6d0b82158c0448807174e4abc9b18f2b19f628145a5892119ea16ac245848d0ac62b3c5498a510646455473d8e1d15de2c241ad822d1d92013c14090458fda323a044c75716ba2db42b18b99170e2a4c5288b3708361bf4590831d100e2e9c95793631e5628145018f7919ea23ac495863101121bcc37a89cb017241123abc7571a4b201cb1c4ac1870e482a3abc757100e34947d6841b23e62b045968b29167219c49a18c412b292b0620d8d250eae201c56040859f5a2d4c5a78b5f16760ef41fc8671268633ec9888a03100627c44cb892b2c8e40ec7dc90d301092b068f98fad158200cc5b18563064658b28f9c7910e261c5498a822f044e47ca019c62f006623ec4fb94a312421e4473d8c8f15f500ce31788fb13ee528c72a8791181a00ca3abcd25100e1d5c20d562d97124d0c5c1905b14051d5e7d68757165a2ca495c8b39164a0ffc67d4757800e2b043ab96198f221c4c38a9315045608848f95607a62a1c4ab02c6f1229957fe1138c28a80b4c549f9d3a7015a1de29d7c35d063a4fb484f8e4713ee19bcb0c4d258836201ca0293f31a4a2cb49ee8b3923c72ca433885c1257234c68f18cfc9a4b106c403940527e634c41c4920b1a4a0534aff8b8915fe0ef474a93af1cf557fe31783bd11f627dc4f894a31caa24a43c88713089e3a549544d259a4a1892698c807083650149f992e72bfe2d8c5c48563077a10241918c772c9e247c49086f118f234c45c155ff8c5e23ec4fe889519bd528e1919438a7e72c9c5a98b4f16be0fe46638a051242528c1c4920b27e5528e7388b26a80b201ca029497965a4f745948b3927da19c472c5405900e106c00385f30c1e0e2c0278ec915821d5c3c894a328da1c54254822b09a21f9c3f88775022a2b223abcdb9077a50e441593ed2aea18bca02856317120fcc37888eb0ead50e64fb89f118b24d0c81f8ba11f6b1bc44754ac196a62d3cb1d862b1f6917ce95092cd25ce2b04a8a85f2958318bca1c8ac10f221ffc389844f1cad17ce1de8a3d14fe2aec58b85f3171150e631793ed158227c43788c5926e62e82973cae515c22bc4317962ca59b2d4c5a78b5f16222b7c1fc843f1f52331a72bce5727d945660cd81b903cd39c61f98adf06ce2d4c5a78adf217a31d66568c768837202c20d8c75100e2e445cc95ff1cc321dc304882322b2411a6f4c32306ba4b9a6c9c92106463a5447583990d5605441218fc49a3727dc68cc92118ed32361de831d21c131de19183671b25111623e854b0991106e4058c75083631dc2228b2f25723234306838b22b22bd43a58b24991b2ca45988adb191a2c9430492cc991b171c22c84870e8a3a3c57a897d070e31846468b0c888b31d420d8c7706b634645c58b67077a0fcc1918563088a37a46018ae90716456468d4de9877a247c4908c79128237a44038b9b1a63525c415444596ce0d6c304860d168a2ba422c844516360e1c68d4d1998ea106c63b835b1a322d941f983230ac634c4730838b22b239c28abc745168539861ad8b650ac634c457385c7020a300c49289450b5e201c2439047168534c6304860d16862b9c24391571805346663a841b1a623464730838b22b24d6eb028b3c9cc33984966c807208d34663748c770ac634641c4838b1b72250448f9159240f1cf4a20515990ee157c68a86dd027a134c268844726b53466374835b100e411c68c9642a08f21dc2af86e50dba064c99f81e1012e02548238d338ffa1fec3cb87de9a6331d420d8c770d4e34c4304860d2c861ba41ad88071a3334cc20491591b720e1c68c51598ac61ba46ee4c779016))) (q (q (ReplayFast.packedGroup 6 0x3bde77b8076a19f0594867472980761ca28bac0a322e9252601e894899f7172467d532f863a4cba0b4c16902d914be116852e99f3123467c56618c8a59828afc02922bd3e7e2e58f9ea2ab158c8aa520f80ea483a8b4c63122d1574e34d9498a84f01d4a1353fd8b224ff2941c01f25050e0e18e83829ad70c6c6b544cb86ea132aab5c64d2ad53d660388f58a843170ca10557f8fba55fa9dac15d27694e0e18e9382a6374c6c6024bf98abe2fe2a29c39528a5531634395d2a6df192c2c944f789ee53128dcc81526dd16d62a185b489d30264274519589ee465282fc59123712186430905e9f8f11247e3406585b60192b2ac31d0c5e453469343f787ee074424150858142028c21a503d83a21ac481e4d018ce6074435b4ab181122eac55890852af21e4c6808a29154e2cc459a8b27165a2ca495c8b0d16723c6c338837513c2277c630891318b231f42d593052caa0c7c1908cc708062ad2b2ac73b165e1c543898207089e0cd47f08e84a60b10043e088509a03022455890852af21e4c5d59303000e34049828b1717120dd440c8ca92a994c169828b1b0e76595458c530586ea407c4f089df13d632a4489892b18b222546b18207260a1c54b359669acd22e6ab35c3751fba0edc18e83f91e562f448c58c9d29be29dc5d656698e762e4a982d54d17361ba438a8b929a032d4c5a78b1116be340478d5303975629345478b9716b62e145b58b1f174a4a9c2b1831d076e0fe47958a051406282467a88eb1256384c6a786f30dea4c4c8a986ab21023dd2842cab1011242145988b35164e2cb45948b33161a3c6c4f089df18c231648cc8b3910ce1cec59787a3209a20ec3158bf31d0a0b5c81351998ce23aba842cab101124214981808923322c6c58e86f126094d361888430a60b36e4b345199a33202245d583751032277c62c930507f23cac9a69372a60b02249828b6716de4cee433873b2c862d92982c31d23164c14955930190ce590a8ccc08917562e5c5b58b1f173a158c18e86f11282280c5238ba50f6a2f42523c089163e219c1ae8b97173a1bc458f831d16d6158c4a0897d2a52244449b83b715962a3c52683371b9e328c0678a47267618ac8cc90f9171d4666316831d076e0cdc0678ca31b9e158c52d8217041e3f4c450890917ca25fc24586ad0b55291e1038acb151e113c5239199171d4216558808916b62d5c5a98b4f16223c6c4ef8c59210a2d7c1fc9338a10b219c39d91eb16a92ac6044930110f62ac27ebc9e1153b31e46a1487b8ea62a7408e8089175659ac7eb8b85170e28f453f8abb17022d8c58b951506ea0ef45dd917d231627843798c791226350c6eb8d63066e18dc16280cf210a21eab38c79128d93f5e7eb8b1f164218bc9f689f72cdf32a4b36c369203d3f5eb36837510323f5c4f08b991226358c103873b19022e42b36c31d172e2dac5d185630c5e048472b89f7089e3fec3748f8d171d59ae5d58b5b16ba28c45578b53169e2c441ba83bd1e360c744f989e118f2244c4958d4320760cd419b8633058a222445088d9117e23f4a9980db2c0b02cc1754ab1953a02245589301966a2cdc59693dd16522c346a18c7b1e352ac608e808915624c04981cb8517022d8c5c18b172a2a4c0aadbd14d27d94c069808b1b16422c74589862f0de2158c9f6955993ee4c266dc88eaa6030c7498483751fae2e645b69301173d4c2618e8b9716d62e8c5ce85632c0a0482558cbab16b62d745ab8a31155e2d4c5a78b1116b20dd478d917d077a0c744f087850f0e31e4489905b20760cdc2b590a0953b02245588a9d1ce22d72558cbab166a2c9caac93dd25722b6c58680d51a912a7654e8b85170e2c5ca8a8ab115c92a769848a9d163e2c84447862f2b6d2a7618e8a9ca6132bb4577930915b12a7654e83b723122e8ab34cb1f1626599e1b4918a887f2d04587843f15b959963cc94058e26501438a5663876e37b2b2bc799295a1c52b2ac7130e2a11bc1158bf32bb13f561fc8bd11faa272ab11d2ab1281488e11692b29c832d8c570836712b125de5a78c7715bd106e5b78b3915e240fc1918fa718ed09b65988b2d16524ae420d4131845e1c52089c53d09a10226403808910e2588cb2180f98f2621c441e8c0b17e60b345f186452cc2202c1698f0d09521fd43e582d726be03e4764860f04a2208c2678131026e1de4102861d018e00fa07cc87118161e4c41e8bf3059a2f8c9af961b1b721914b30880b05a63c3425482d7076a194431580f92caa514c3bc861d000e1fd43d987fd17c6595c1ad881f099e09b4102803f2446031c07d964b12ee2c5c0898b2292ef25dc7209490acaf208c2638280ac47022443896571b5719146d5883b2c4632e2b2cc8712c85595e044961b10e2201cb2c96572cc2590c405965f9d925974955860f10460d6c6dc965f14522a9c5988b2714d62ca459c867107fe312ab30c64f0ca22fcc65c883d05a6596ab2fcec9000d5976b0e8b80acb3202cb2c565b8ffa3c342b056598112586c6dc880710e25954a2996432c3621c4b2b800712f725ec966565790e232aa4bdd2ab0c5619445f98cb9062e20f43fa8f0d076a0b5c3d987df060a09e41ad965716262c5c56c8b230ac619c44bd565792ee212c502891511d60cdc2b180d515c159565938b2d16524ae459c8adb0ce24552b25cb53169e) (ReplayFast.packedGroup 6 0x2a3c5658a4d0cda0d741f98c4a81f309dc33680f90d121a14343845703f62cc48f786e90de22cbc5998b27065a213e427901c954b2a9457841fb83f61914439965918164aaa0fdc8010d0e1a1434486a70cda07ec7208a451586029c5cd8b9905be4f6c6f08de7109a18dc31c8a0318f224ac869948f115224140a84e418cda1a9c34381fb065a1ba43788e41203b4074966930d26c22da49308b46a59b4d9c5b28b4324c321346209420a03b2e4c9868ba09c8319b434386850d12182437886e9065a21dc4118e41203a46b43be87911bce2e7a8d6c60910ee208c2af8d0d0ffa1c5400b82d104de08c280ec35b0dd220045c88abf1482407449087298e5245c2720d26917262e84427c7911a19115e13b80f90d0e19b422b8b5716ce2cc4b208b9a88af09dc07c86870d0a1a24336884f16524ae422b91ee92c7281426dc31b11d5115e59c8b27065a115c3228873107620fc16d83e70322136c592965911bb1cf459744db90e63fb222bc2df154e28a45358b371c822c9424385c3284246b467c897d19ea0c7c1908c61140a115c4268eaf0806222c5e3896310fe136c22888dca2734c245024e41966e0cb4686877d2ab22f3a427c27701f21a1c336884f1c813dd61c68822909f21cc322883f065a20ec16d83e7032205bc1da831d2cb21e4c7ba8fed109e40e659e873d16c9213e2b18943128225145019421169a57cc4274e578ac6250c4a089451406508472b4fed8c1244e27bac31d169e28c45398b5f16aa57bc1fc8853140a245449088eb06ba300c2b4856b10f5390613b80f90d0e1a14344866d063a1a9c0fd8e4115662dbc51a8a7716da37841fc83b70c6e18e47958a05140624544758c791256159c2b2857921a60e6419d88a503de220a769c127104539062b1831d1c82250c4748941128a27c450194211b7e4f443be8e571a1b21dc2af8d0c9caf3cac5a644439a822b9a136c3150fe907ee18e8aaf14622d7c5ae83b71bc20fe46f38f2b0a0e280c63c892b1fd903e613b866d04da1ffc40080f9150e2e045ab8a4516ce2cc42e083b7100e2e6c9ed8f2b22d228145018cf51256353c2d5839b0732110c84086ab03f63dd22f9ced3105903e640386e9065a03e45979659292e2cda07cc8070de21ba440087ff0be6596407c92aa8be70cb472b80070be63aec81c930d28722e7c0908b82a0732e445c992a32a2517ce19690390be6498272bcb27169e2d4c5af8007259a0fe475d8cfb167525263ff832d0b8218bc9f68e57213e27dc0158e5519ea25242d54f838ff639f43fa426d84ee09b45b38b570ac62cc433688071eee2e6a4bdc015003225ea75dc60f009e14e435181c503763aea6f9c0150032005c4e7497b802e276a43dc35d1bda0cdc1078f8284db09dc43d866d065a25ec59b88712cb22cbc403826d15b637ccb09426d965a2c9c5948b3910e20cb45fe862b181636e41364df3acb203e4b2f497b84ee37cc43d866d065a201c792800712f6390443896591d92514c07c93112cc224dc41d883f076e32e40c586270a7e1f7c73e87fb06160d742164e4196da59045d3497b863a0cb49309659000e21c4a2980f912f6106c41f8cfd076a281450588eb112a158c7205261a61e2e1a6f9c87b16ba5964403926110e20cb45aa80071d9237ca930c32d07e6592a43dc825065a21ec403949690f719b418e880710f62ac42b188eb2caa28147958b88956320949fb8de116dd21ee18e866d16be2abc5a78b53146237847958de707f218ac2838635140a280c4758c79125615ac67390d3029a228431388d30a7e053c0ce86a284ef21ec0448b97065a09dc3228ab10dd21bc45c78b9d206e3b5c74395d8956321ec13b8089156243dc5c74ab190f609dc0448b3516d62d6c5cb8645076e0c742b188750e7a23a45a489110abe350436e860b15d909de0448b9715621bc45ce86e9171e1bd43798ba3166a0edc43d831d16b62a3c5658a4d0f2242949308ba52a9a245413b86370c72524213bc3f927de09dc99752618f22022459a887b214a2e94aa6891516b62b2c5268a8f191a2bb4b38831d065a0acc4499261160e12a49868f058c16157c7825491914222945f288ef019e0cdc19d8371043542963c8886f0f8e218c3f987732b66157c98a4ab181122cd45d183b7063a2dac5ad856315962934474880513e22444497882b11f6375c55885070afa0cdc19d8371058a222445288d911de54cc852530791b21aaa558c0891746022459a83b716b62dac2b1831d11d227c4415877d11d621ec5cb832d15622e941fc9491260d2ac61db8563063a23a44f8882b11f6141c3158dd712223504576894112fa24dc3538acb149a291c5a48487284216bc0d78ab12cef0b146f64ab197d2238c0ec806e948f157c30592b490f702245cb8a470de22e743748b35065a2ac4b3b882510f559e606b86310b05291e0448b8516d62d6c2b18b352caa02241968a47174559de5d19665171d291e0448b3526062eac5c28b5b2af2291a6c9c4091b2541560139054a1c30f3487048a38f7a228a1fbc5cb07ed4e5e027939682d3006c0b44bc586362f12b3ac6a7000949fe1c2927eace721d49488a3b247d59ae28791e6a5370d4c08481072535286e1b98a1a975b14c45d641cf9efa073a81ec0a1207941567be905482f73df40bd44918b9612429cec0192739)) (q (ReplayFast.packedGroup 6 0x312e5c88b990dd2312c5d34461900e3e04230901d146a2acc53b93f700d72d9c5b18b651a861ba44fb89f11caa248462c806b06360ffc1ae8fc51dba0d4c4258c9d017a3dca80ec461100e3e042b18f7d16fe4a94222d2a30b82318c6a18ae713ee27ec72a8cf51c263d94acd85ab0d6a113c30784449efb158c7be8b8127f217046a189f713e2395488a8c59192e1ae67b29063198e116420086b89efb158c3748f7d147a29fc55d8fc4a003213442483f10f663d4a7e2c31b07fe0d74b284f7d8ce2170431785631a8627dc4f889fb1caa33d488a8c591c2622dc83193050d6a40f435b4461900e3e0440a8033169e2d5c5aa8f7d169e2d4c338884f07fe18ac2308c051aae1df4a7a8d192a053e065cd8b930dd22d7c5c4862f207e350c26d89f688c311845e74f7d96a657bc5ac83cd10421b646c2488189d653b4ad746b98ce2170431785631a8627dc4fd8e5519ea384c7b68f65192241747be88810d71312e5b68b8717322d745288a93159e4abc1ff835d0636312a6c9cad5002a029c4bd8019002e445c92e89a1126a25bcb194d19812a058c31286290a1a3c5c6b7866b0762065c8678c1d09e2007c1554c1d89da0a9c047484f969e2d4c5ae8b5f19fe1b646a1427782124eb2044c277161a02244278685083646a4592484f81121a145988b2f0836584a13bc84f04ee364c60e80890d0e2e6c3368b991bce1df43448685014e21dc6868cf31a31364e4399620983b0224343868510ee33cc20d8d192bd5106e43b86090abe208c8d191bc84ef213c04486870cda106c5ab8b671736158c13b8b990c8a21cc8c992ab276d09de5ab8b8b01121a1c5cd8b670ac61a2434280a715862914543866d1bc2379c31586370c721df43bf878b11422e54a81941f012202bc8ae82768837213cb0d80890d0e1a14344866d08362dbc5b68b6524ba379c795877d0efe281443b8b6912421f2c1368e7b15f5106e0448687183a19b42b1841b10021ba45c88b93157e29041de8de11bce0fe479586370c7228145018c791256434c45088d311fa364a20dcc1d01121a1c336963510ee33cc20d4c1dac360224344868512f61a1c5af866d16ba57f46f388770f961df41368d0d2bd1213e04486870d0a1a243368b1b162242e460e86e90de257444278b1c983b02243438b23162619b4b1a8b10850b18bc6308c7923923d92019c033170a07ec58f8b35172e2dac5ad8c1d254e0a1437486f1010a2e3c5ce965717450a1658f8b6b174a4a9c5cb8b5b0ac62eac1fc93f11e56280c5028cf50b562e146a78a091c26454c50588951caa395c5d182850f461c548fe94aa850b122c4958b5b0ac62a3c5658a4d171e3db44a0832b06522f9444188a111ae0ee4355839d056a0a1421881d115693dde1168f1f1b49307601981fb163e2e5c5b58c1d0dd21bc45c78b9d2cae2e5c3748b8f170a2cd45ad8ba30c5e23ec4fb8e5512423d94ae3844f176a2c1a60ec03303f62c7c60e8d2517453696140827d05ee094a697c1d706ce31dc6c38a329a4b219c9488bf3247a369260ec03316b62cd45c2862f11f627dc1918ffa95631dd4056871484ef2cc47c093a4806707ec0198b1b2c3634920ddc52320a900ce0fd8d2f037607ec01940858b821bd437986e90ffe0ef4317882d13ee27ec72a8cf51c263d946488daf2842417480086b5016213fc0064033811219b440382772c3602140198ab116d900ce3748f770de220043ff8fc5191e00cc5c48c1d15fd00cea2985c1006629445678a93174e2c247958cf906ca492c5024fc58efa1e445cf8de717413dde5c88b9328562dfa13bcb1104ee5964ae841bb811219b40dd8b5716ce2cc42b18807276e2e6a0ddc1fb037634be5868b29164e2cb45538a29011219b4b0d8b3727ba201c59c8cfd20d6478c59741bb83f634bc0dd4e7195ce37ae6e28deb18ed31fe6308c79128231fc6084e578b8218bc2b188fb13ee27ec72a8cf511d6384c6488f651b5e417486b832b0652454c35b8be503ae390645c80d89a5f022433688071a5e586c5918b132a22158c89c4d2f8cda34bc7208ebb1cae2e9c60e8b089caf514c72b83231562158c47588e913ee28144b88dbf109a4aa43be8c0d1725395e55885630dfa4edc5c4862f2c613906a298e4116da2e1c5d38b4b0ac633ea720cab10646395a697d2a11c822db46978ba69c834a849738ab10ac6252619196031b8909de5918b17164218bcb2441bb83f62c44403961b010b2d4c044827716aa02148f987912ce21c4c38a8c8f0d4611bc2328227045e4b5c0e281bb011e01dc1c4860f01be0512042cb5d16be19b47958a0512423c9473883891cf63c7c57c82531d7608b413c8085208a208a13bcb5d077a2d7c044866d169e3cac501892b18f228145188b53155e533c415963b2076141c45488a1120a234c1de892116be0fe45398a3116a650fc1918d930d560e646ca81f31f8907ee07c827703f61a1c59a8b5b16d6158c5cb866d12921ba437986f5171e43dc5d283f9076e0c745478acb149a2e8c6f38de11e56141c31c8a051406245463c892b21a652424a4cf77174907ee07c8b9703f61bc45ce86e9171e2cd45ad8b6b04ee19b419693031cca39045c28b3512922e8a720c799272a2fcc42a883a88af2f6c63e8d2322c216ac1208ab483f703e45ad8b8516d62cd413b8b97063a) (ReplayFast.packedGroup 6 0x10dc4e945b78ac64aac2e08a61139e34643178db118fe20a44be8999140627dc4fc905d1caa26f46488f6d1eca36bc22a80b50b6e2b4c5d08d01064a220c4b08c3d184e1edc3dc88b0987b136427b8c3c9a3317042b18a51174e4abc5498b9f19fe4bb467c8f93140a280c72a8cf5115e3db42d5875f0916136455c8960939f1704530856325563464798862f0ce2273c67e4d198b82158c5288ba7255e2b3c5498b9f19fe3e4c3c18781140a280c5048cf51c2616ac8a991f68b6f16dc390882094c3158c9558b7f17262e44af8862f139e2082393c32711050cfe40a803300d60e94403833e874b0a9c70592950f92005c0b183b1236e46aa19fc06b2c36219440a80331c160e9453081651d36346404b8e251c7e0394393881d067e555c1d683192c564762393ce0b1d36025c0b28e251c7e039406492a1236a0d1403a84e5076a4a5c71987b30c561c9c9674a61874a2054019806b1c16586c43289d309da34c41b580970c5635bca2d8233063219b477793372356145c507847d2c56207453080c9259e33c42e0965c99e3158c67843a5902a00cc0358e0b2c360e1ca758d9302ca3a6c04b8e2507464a8471f92b3236a03240ca83b50f2a139494b83a50f6618ac3938b5316be2d747008cfe8e4f36bc4b88e5518b227dc3934e9b82ca107400a931b075a0194a3643a382ca025c7128e3f0686393c77783a29c7f05940638f35219d3896070810d018d364e40a803300d6382cb0d886513a613b46988d93012e0dac2b1903f28b618ac5a98b5d1dde33fc1da8e009c171f2c15292949b2713b4035961b102a00cc698809706d6516c315866d1dde0ed48d58bfb0a2e1ecc507847d094e3aec95085ab12fa33d463c8a050e4f20b43934d3180321074ad7807329c5274e4e980910126023c6c94c4b88c2005c9688c4a867f05948d5833f09ca031c79a86289a33472c11982d71c9d268e5fd80768747059488d94730c520e8c27294ee90cb201c432499d8f4a3a6a432c815006601ac432899d134533ee2b1862f1ba1268e60389a3003e089c6158073266e0f6c0ae91d7075a0a8420e809709e24b1a4d1cc071346275a603c071045e30aa4ebd1ab00ee0574a3049a38f4a1c4c4eb8c070f4a268a603c50b08d2145ca8e49d78a1611a428b8e3313a5273e63f8a029347158c389850b08d2145c2378e331f5a27644eb94f51a61267640a803300d62194b388f8d0f2245e438a8227045e2674a7191ab00ee0e9c20e8eef011e0394867499d88de139423485171c66276c4eb89d3139e268c2b183ff19f52196b1083dd10ca136c4ce88350ca22fcca3f93f502ca393c649829726a21c6a4cec3dd19c2320c3d687af02ba475c64991250542301c20e44db8f3251fc38a406b900e136c5898b6700d62dbc4ce93f716da350c1e689f7122a346482a95f69a332db49fb8d43178338fc4f844db80d6411426d8b1b100e2e045cd96591c4a2e6226dc06b102a00cc26d9659178246a43d987b517061e44b38871522f21dcc3ba91170596058c60e92971a323bbc0e2941c9783201c82285c100d62f047be8b23079a44e44fb8e55122a3d947058dec9efb18bc2e085631a6319c46984e258ce218bc7be4bc1902a00cc03584db2cb21ecc822856316422e9c95792ed1de23e343c8967122f21c545e0877515aa11d44f78d191d760c6c7128aee89b7136c50290f70db646a64038b88a32744a415551398c5e295c3be903ca1ef201c87b84db140a208459150f780d6136c50289f7208a201c87b503d879a1c5481e8712a1ef59647368726a07b113c1038f6518ca37b24ced65900d51c9e5d392af1339136e822856300d6201c26d8b1716461704b2c87271641136e403904500d6136c035903d2089136e490856321ee0f3472a85630c5e3d942278f8d105a27c462c882117421bc426d503da07a59645c3503d9caa158c2e08c91207943de51e8a7f15761ca45c4503dacb233d4490903c8e530c6c1ae87291f8940f65678ba7255e40f2822c06b208a2d5a826cc7914ad2196432904d2aa248da822cb1116a6201c5af85f7100e59645ae83cd122a4114af790558f2252f2822cb53100e2d7cb2c8b5d104241148098af8a08b59645ae880716be20845018c791a8618cc7718bcf122a1bf482283cd2ced411612a897319ea19c45398aaf146220545f488a9114226d44e287510f1a121c8fa8cb30482365281ec5ab091a122c80ec31b07fe0d7494d4f8190764d4c41e49e3882a312a427c84f189656a4230c46102ca278a625c16328121ae2427c41325a2105400c96148d73025434e95c50c1f13b4a2d44618fba0a94abf84ed0ef51116209957080d72054019806b10e2506c8cd406b900e40744038c4b100e3e042228a35156629dc9fb806b169d11164038f81088a11842b186b916fe4a9495185c11a862ff44fb8ae71caa33d47b2959b0b56113c2aa860f08fa132235cc5630a3e1ae45c08a3d14fe2aec3748fc48d73158c31785c11a8627dc4f88e55222a316435c4461900e213c7c04445900e407440384610cda312c7c0844527ee3df672c8d42888b213c2b18f7d088a2dfa427cb5716aa1ba41e68b5314e62abc518884f063633fc1ff8fc5186218d450285690ad621ee48a887a88c3201c230901d9546289458d8b1316222c5c58c8b212c662c8a230c80708c2)))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c20e92d70aae3bf4323933f062e3c341678e29916a0eaa5f3c021012e2f9c3ef81631d1221dc8db8647267e0c5c3fa8c3d859e22d41d84be780422f9c3cb8e3c97cf008461e83f102c6025c43b913700a6293c3128e3d062e0a7c69987f507621b3c3d982d7104609ec1ad823917ce049e0938b2297cf2f9cb134d31946a2acc53b8b131a622b826c9c31b2c4d342e5b68b5d16422f145774c3d82c621dc89b8e8928e6045c0e481db2265293e0108877149e1a143448c3d1c524acc6c98d0b047a0be417f8cd10fea1e9c8eb4d0ba01e057407a8ca1284e01dc2ae8d0b19a1403e1d683b323560bd46684d938d1221dc7ba86c51b2608f47dac2f90ff538a661e8021149e1a24342887719e6403c9598d93047a0be43fd8cd10fea1b04650815d0c4e4c54278801f1f65364e7448d9302ba30aca2e8e289b2744cc1d986470542189c98a8fb2987b008452786890d0a3a2443b913700a630f496b831519a24b9c0ae924b00423a2452786890d0a21dc89b8053187a4b5c82b83150cda2a949668fb5047a4a4c136827f0efa364a7dac0211d12293c3368877226e014c61e86890d0a4b5c82b8aa5259a0c5466892e702ba49b43be83b305fa09fc6c9c35b1b2620044018fb514622abc5398fc516213ed618d8ad916362c4c58e81050b8e0cfa552cb5f16de2a945914d93a59a3ed41ff8d9319f93ed67da8b1324e22b827dac56307fe45547da8ae8a59b0ffc979526d90ee09b418083b2a0af1e448bc4a4f804221dc9668a4f0132155c20e905726063bf4323933f19423c348fac2c905a60eaa82bc55710ee44dc77e8647267e328418b8f0c9dfb1b8ca5f8624949f008496692cf1d123bf4981926d2566293c3218647267e383c8fa4a4f90ee30145279057044e08bc984530b980a0a8414b9309a8ea0242527d1ab07b61574527526da6063a2443b92d71eea58fc0ae8ca118561c4ca2e89ef262a0eac31086cf24d94c0e02a8e8910ee1834679963f02ba101c7638ca11856050c389945d13de4c541d58621047a107417c86d70ff53bf60108877226e014c61e92d7062a334497386471df94b9e18a8ca100ee09b41158ac504f54b5e56a925d12f649a44e1825d21714b3e43b8f8d0f224c54a798d3508ea157436e860d26854b3601081632c7d4ace6f980a724c31d14a6e524b876a411288cc29f22321de291ed315244758e4389850f00ed47f618d8d40a3ef007caff51f5845e513a8f9c0650e29478e016842ea36f058ca5351a98c1e058ca399409011d183e04a80970c1d44e6af78b56a24f29245458ac717d543de5208a83157e2faa6eac3611ba942fe5d390bf17fe33f2870d5c1173142fe9858b36a0af4fd40ae9044a0ab374c38d5045aa560ec27f5cb9916423fac5844a4b89da50dc3e58a4a9f031ff43f982fb06313df639e8b929ee31d145874ebb8ca232e2712c62f1c493a6e3bf8b1c9c7f20b441595a30efe4a8a6d2c31504fd08d611a8da49c4b59146a14e0b92da15426fecadd1b671cf45734d9395be2d7458883cd186135e611c820704f534c618d90e09a3332843894cfb87fe0d4a661c575066d31fe4ac8ad8987b0e1c7bb4be7863630fa5e0c6291b66189250dc5d914352b361ae90be94c30d746bc49d38d76330c75749cf8ca22fcc64189ba8043202c010423785ae08da45ac2db07dd219628c847a8d73558c7c045b788d21c4a1d3d64d16fd0cfe5f38eae852b18a40ae866a80d7312c35c925c8043201c19f8b6316ce2d3c5b7802116d257dc14a8b6d00d62d945e0920080d70cfc5a7829516da4fdc5b7802116d22d9c3788b6314ee2acc51a806b065a0ffc4aa8a0514063954490897318f228bc6ff882d1bae1e143c383b5114a228445e922315f608fc9148cb311063f2421c85870b02176406c4295ac3601aa010c33f16de2d9c03588150066586c9fb8b6d00422d941d28acd07fe2d9c5b286e9169e1d4c5b18a77156628d41ca8255070e53ac14a873d1bfe3ce459e89f713e219dc33a89a91242316442587c1116223141d388eb07460c9c19292a11106013c22a8da5040e1c3a1d3c3ff1006159c90e835922e20d9c08543a39caa23ac2c08327064a415a14ac6e90f121e2c1d18a051406395463c8a2f105a375c1da88a5114239fc1a288fd0192081c14a858711d6115455c4295918a24841ff88030aca220c120835922e222d41b382950102042a1d1c3ff1096327476e8cfd0f8253245e3808713fa2fa4487889503aa0f449a64021867e2054019806b2c3659c47c68791074a382c603871524ba058c1d38021074638941a08e3e874f11a41d394e2867f21944e792cf100e273c432806b2c360cfc95885b717162e6c4e98b948b6f4ac4b0e85b7071229843178c3d105227c462c8cff224d30f63bf8f3114922b1cb194a618b822e4c5c892a519f62b9a4e7c86500d6586c19f92ab100e273c5ab8a31155e2d4c5aa8b5f2bde2d645ae867110421dfc6fe8a05140618cc31a89a918f222bc39e882b299e594c1da88a525662534103843b0e1d273e432806b2c360cfc4e78b8b17362e545cc89d3a7f24ab43bf8f38939f01acb0d833f0ac60e1c43292ab102a00cc2db8a3d14fe2aec5bf8b8917062e1c1ff87b50efe212c7b88a03064e0c9463c88af105220ac6eb94cf0ebe18ac31b83b5114a135471992411106) (ReplayFast.packedGroup 6 0x320c03b884105ae1c528bec80f100e52942a786210132374c04a862528d255ec3ea80990826057498583ab116a0fbc78a885d862652022a7c6870d3621743248561242a1934403880d0d3a153c0418b49172e1f5418987f7194255c22a7c80d100e1a1c34d885d0c92158490a82b30c9a18aca528697258219b4a8e82df0faa0c4c8be87f71942153c5dc517d8d0e1a6c3ea84132605217642e94a50d0e1a7434d8697101a201caf7808317462cd4acd95b3251a11cc0a6856122fa1df493b55ef901a201c42e94a50d2e1a1c96095e92bd64ff4946846b08e61a7434d95130d0e1a6c2b0917d0efa3284388815b012257bc0c5834aabdf4b64abe881906b63d7c123831504f145f63ea88550fe542665228ac316ce2e0458d8b312a560c741ba8f1b22fa27844ef8ca90f0e1e144898c7d1d26222419b88bf213157ae2cd859326f6185c0769222abd32034adc55db8e7656a2aecc73b171956e6adc95c4aba31cec5ca55c5971657063a08b42ab731cec3a38b44a6870da49d083371d352176406880726862174acd55b38b36164c30b80ed1a31566e5a4957f972e55c639e8b8ea68755c442ec85d10aa1a1c34d8faf0fe61e94650815d2aae4d0aab8c69b0d0e203442a885d1f061a7473983152a2535d66ba8b94aac71f549ce55598e76029aaabc69b02ba06543139045283613c2aa8c7411695553618b828105b21fda968c01705424b441d555458e762e42a9ec385241554ae58d83c31731547634e869b2a27029ca88c7411be553ce16487f6a9df05845e054ed98ee2db2a5ec621013202546e9957a9f4b21a4af3454f93c227a463c8e1329f64d649d98a5115262e1c5b686b70d6a34040ea854f1f494b864898c7926b24b845c854ab9b7e4b12a52c86725154e2e9c58b2ca92f272c59b44a189420062a42c41328cd52062b087f6a8ff2e745c7877f17454e865c892dd274151d63a3874915ed51b65d18b1f159a515c8d75303a42a192430d82970626158498183ae9e972b5485c83cd1e95517e24c84c89abb47ec2788bc100e63572a27c24b0e7150fe0ea842ea8734c941ec82cb076150de00e81652b8a0464602858d018d045e20a8163022d3e6618d83cd1f3150ae89791c4a83b4dbc2c980f328ce51caa0dc69b0d3a00629fcc69b0fb655129d7c015003200fa897c1e5031e064c2cb4f999f32295a694c3f323dd1ac61de8dbf13fa44bc44a8027210a42f42178d29257a2b8452f86ad0d621abc9d753f181c6166243dc35d077a31ac8d7927713ee05cc43d53d1a6f6165a9e5c10526a131d663a8cdea75b2cdc5c38aef1642591c5b6512f9b7227dc4fe8915112a44bc69453619a421dea9a9c3872a114d461a98cad24d54d365bf8ae7165e34bc5b252e9a5d22cc29a1d3cb0b3504ce5948b27257204cc56d531b8fb21dea988c6290c420634aed530f82c61054967530d8f9a4862221c44316314c26a9e81e4a60701943fb52f392422982973d4a50ed14b5e5f98f16a59f02548c94e019c02212223dc51708f5464e8c983b2a59b202413652b3963249c65b28e1f15cd49b65b78b231c3e2bc2198c9a90e1e0cc4475444396aa3bf422151f5853e1e5c3ba4e0f82ca383c60251ad933a1894113866b032e4c92879d0f316b93c560398f14a1e72e1c2e08b6ca08f0a6c1d84e0fab72383a5e5c75f294a212a08bc11703d20722250c4a11795403e04c80972862188277ec31b163109b6403826c9bfb37f45744e61abe62d12714c877226d38763d98e0c84eb14f4264426d9016022207cd48107560ecc16994848113008440a8089004203e430488770abe208c13a826d083633cc342904684eb3ed434481b90dc909b6136802101f2182443b88231d12157c70e8e610d0a1a248de90f31d9209d496b87fb0ffa0c048208e289c3b21dc70e86850d1246b43d38ca1267e05747f68191075909b601080f910ee157c1368efd1cc21a247dac23d1f6a107277ece1d0d123bf2136c02101f2182443b88231d12157c1368efd1cc21a148de900f21e73dd409e8fed0c86186c8d2500f9d9209d496b87cb0ff53bf6b3887912359364e37887609a631a2488d4d0b895213225f3c56302652f3673a8bcd08ca024a136c689235103e6010881504da022607c8088949f0a0c184426d949e09b47394aa5909a1b6441546cf854a3a62362d63d173114568fa831884db008443b913700a61b3c33686850d12403c18a826d070e208c13f86c5060a1fea136c0211d1221dc89b86cf0cda1a14344900f062a014c5278be707e208f494982ff04da145413d877d05b201dc0ae83b1076a2a946858b5d16223adc5564d0b9a1634c46c9856322aa2ba4a2f8ad897cf3a2443b831517ce09b428a8efd22660ecc1529040a01f49746f9897b014e49a41ff94330ac6352c620884c8d9f008443b913700a63a243678095062a403c1c3827f05024a4c123822928e6024499f9474a01f1b3c18a8095004221dc89b8053149e3a24807823d252609b428a827b05b24cfc88d87b0a01f1b3c0108877226e014c744831517ce09b428a8e831dfb057403b88b52a453a0e8d2862497cf025404c8301158a0ecc1d5827b02ba5172367c02110ee44dc7448a4f17ce0e1c41186cf083a51cc7418229043e4cfca3a90f28d9f025c0b18625267e1b3c18b8d3297cf008443b91371d12)) (q (ReplayFast.packedGroup 6 0xb2416982d117c637240475311a8b24ad411b87c708ee50f432692151dda4e54801809909d64c44049877701d24e1e0569386a72b08dc23b92b5287a19347769215101a4e549ce54699aae188431284e502ae3bb49bc5459846e1f1c95a95e90f2259c47d787150eea1fdc056831513dd4e569ca8236a87b355c9b2957aa8271d1c5c552b5846e11dc7ecc7c71f4b47d4a734e7d97661892509c64b0f42504a23bc807046e1a6c34387c7101a11dc7328b9716921d1439e8b07171e0c543c88faf0fed11de11b8a1308ee14bea4087410e861e446478af688ef284c40386970d0e4b0411b880d168a11dc40c874d0e8e0d6c581852f171511dea52880d173208dc40386970d0e4b0434d87c7256a3e947ec8b310d3a029c5c08e7d142619b43a989e113be27ac6548c7912562f6c44a8e931b7e1df4a818091015e03a42cb861708ee2c0c1bf8b31077a0fcc1918f5b047656448698c39073139f611b86870d361f1c95a84ed283e506c3bd8e7d05ea4afe42a87faa13352047dccb9924ee2cc2509c2370d361a1c3e3880d100e4ad4a5286972582129c34e866d1fb2284c7dc95512a221d4c16f8741145a2aac59e8b41161e2c9478d8375076e0c744f089df195255f41fb8e9318f2244c4958c7d29f6358c19b8633058a425c4548889120a2364877814f27053ee65228a8715862d145b38b8116362e64598952b014e426478d877d13c2277c4f48ca91d26540c489892b18fa384c0488d6320f23ee405782c51142234ca998be49427507c509877d290242665b38b8116362e64abe8f1a9f4b08dc34d86870f8e203440392b50d2e1a74a348fa521314ad632692150c921864776856122fb53cc3bb5099abd65204702cb1b2b022cc223bc0ef25d6381496f822d08ed3f6634e869b1f4b1184a89454f845209ea11bc80f0a9e08dc320862118de05347d2880721322e8c5b5886f1fb24ad42ab8b351ba60ef419183f32b6a0e6c3ea892d26ba24843708c770c022bb284cc54f046e190431084d51f4a203495f943d291a46e44378fd90aba155c6e994792b6a01dc3d98c071772278445790992b8a309c8be8b94a87b4afc2a782370c821884637886f1fb2155c6e995b50faa4d74370860117654afe2a792b5046d30561fe8c14a56b31bc0b186410c4221bc7ec855d0aae13c4a1890e5882651627ecc86f18de190495a86e30c0252fa11bc80f046d153611787a70e350ac658f93131fb23c6211bc80d100e08dc95f82b10a9a4854603959a9393571c63b950f160d15362a788070c421894a3494bd27fa142c6908dd32712165c04b853521ca185a158c807046e4afc40689c916d64b045ce8ba3172e1bc45a4854f07d250f4315864d242a15340a686290e7a2e3c65089f50e8a2c1c18b822b0e360b746e98099056150f64038237101a2d242a786212afe56cc2858dd3271214d4a1e957180ee524e65087f705a230aaa1ec807101a08dc5a489c9257e2cd42a78625029a2e8cabf95b327fa165c30b862102b6061c97a840724ee4eec3be8e748a9b2cd458f831d077a2e145658a8f149a4d04adb89f113f615a42b589291c264e0c9898d01051a0a3c43f902f178e153435a52bf846e201c40689c9172e2d2495f862b0c9a4854a1e873d180e2e3aa1ecba3163e515c6a189f7122a37b4103873d18562e3a95fc237100e20345cb8b490a9e1884312815d257e56ccab849c98a9e219caf34237901e50f44e48807258208dca498ed9292d56766548bb8aa9f0c5c1148280a92f48543158c0726b1524e40682370c964b62a1ec2370c9627244068807258218ac70fd2d927da27dc65488192a9e1d04a4949c9846e192490a864d100e525c2c58591139246aca139439264a0d1c20a84070452079402a943c939308dca4b88072582192c32492150c56153c406959d07e20da49a188192b8611ac4f089df13ea31e45ed8e1f1392393e0b28e0f2c4a18a429a87f705920b4c7274e1f96da2c844ec8e1f14c2059457780fb01395676406854f28e60da49a188192b8611ac4f08c7913ea27644e4cd431391525e40392c1046e192c90a862b0a9e2034a4b959d2b8656f438d559da5822ee44f08c7927225204a8e556380a609eaa8ecb951cc62e2aa4bc80d292d4d0e1b493431031525e1b488192c724d0e4f08c79213235d4ace917d968e1cf45c65099a9022e6211bc80f046e201c8be854f0c4a18849a193fd1a424e246e9850b012e14d42cb861721324396603953d00ee0c640ad87f70e224dda84cc807046e4d0c9fe854f0c4234842cb8617023a5294960880d0c4a05342b78369103227846cb909921ca4f7e3a08b0ea1cb0da44898c792b9a36fc8728c36a1330da440c89e118f24fb44f58895172a2e0458d8b3121321ab40374d9796422cdc1f98b8716da525c6cb8f1aa687201ca529469046e57ac960859b0192560c1b48db91032278463c891326b24f7c4139342846f153c312862102ba08dc95fcd21263e505465089f4846f153c310862502ba488c40394a528d2153c310917d0c4a058ca18815d180a4b0440692bf046e3d2c26e853500ee39cc18b88570ff5520639d95c09beb36143bf8c270ece060c6fa4f4b802e3d2a95fc7d32ac508de2a786210c4a058c0ae8c05101a166c2c98fa1027604e4a8984dd0a6a518c03b829b2a9a0eac11b92bea607) (ReplayFast.packedGroup 6 0x2c7c59a8b8f2c222e8a78acf5f1e2a3d3c5d7522b8626092c861873905b212e43fb50c384963f9e027827a9e2b0c4c40c89e11fce4b842a5824b009e1fdc16c827a83c71a6c34e80f9002a08dc2a6846d251a056c03b831303c63f7c3ea93d109824afa42ecbb9234248ac4f0454d81f2153442e94af01d2485490695e490bb201c34b823701f21534ac08a750d361a7400a87d50cda529478a862b0c9a4854a428ca106261c6c3fb822b0a962174861909f93c227a463c8e1327da4d9278ac2370faa007400d81e30b36039c9bd8ca109e21c6c03a855b24a208c22a6c0f90d2e08dc2a694af01d2528430d945890bb2e1458f8b35213e2e8a2a6c69b0d3a03e400a854d290a18ac34b866d294a08dc40395812875153634d80f90d3a00540f188070d2e08dc07c885d14ea52942cd80c90e41078e00e94a502ca38cc20983ad1e2a13c207cc69d0d3608dc40381e308e2118c07c8e650116005cad480450e764d3405340f9846e078c236846308e203e434e869b0d2e19b4a5288070faa0244a1693fd0a9a18ac3269215062648343fb91451bca130c811943b94ea21ea2a6c69b0d3a08dc2368463012250b49fe8807251a54d47cd93772b220d1a0f1c0f90d3a1a6c11b947903c6506c0458017008a4ebc9a684cd0ab601dc2a6869b0d3a029c40395db1cc94d363e6873883c703e4a3c823703c64c366508cd283c703e411b94a10d2e201ca4f866d294a078c315948510f53f9e4f089e918f2384c9ac936490f721ec68dcb3517462dac5768d1b26b121ee5dc89e118f254ec9ac8897170d11de6978bb906d227844f48c79196a4d64acf41e381f2166c06494790d3a08dca5081e30d2e201ca4f866d294a12ac2b784770e434d346978bb906d227844f48c79196a5624acf958d2bb911de064832d08264ad44068477173a2e145d18b6b28fe2bb45cb94bd119252ac63e87211e9111de5dc836913d232d4ad0874905431cec23b40f98d3a1a6c11b880710f611c407c8e652b521cec98680a681f308dc43d846308e2201ca528697012203e4315864d242a186c2c88fe7054150a690f9035971e40d458342a1a28a0a8453a839122924b8448f89e117722cd4ae08b6aa2930c4c123821d04f13f9e209943a81f321ec946814d046e118c0488471100e529434b80f914ea3f9c6bac80d1aea41ee59a8ba328fe49da6bacd97177227844ef8c7917b635d439d92709fcf4a347d087d5046e1a7434d94a525a2057445a83ef062627767a6859681f321ec946823708c602447ef860501f24f42150c6051bca0514811804f071d03e611b86050faa1a7434d8697294a201c20992d102ba0a8445a83ef228a03e418982470fee0e3c26191c490f71a7434d86970cda08dc403887b1cca506c88b8017217229e402293af099e1334302854b0ab6270c2788d5313d2384c35a862b0c4e3f9c83d487b846e21ec8f48cd3133a58e42df86050efa328490a859b0192201ca5286972aae36e4a99958306d22ee44f989e9077a32d4aee487b846e452440692ab100e1a5c90a862b294a15bcaf389dd149a2a3c5ce8b1f166a2e3c5d18b6b28fe398c18e95b70ad215ac4fb8921063a31dc43d49dd901a0c4c3ea862b243e50f453a8391177250a44f0823918f227749ac83f1275950f6315943ca72f4e5c1c78144a87b0da46dc86050b320324a1e8b9125ba5712a1ed5b50e7650f2af3d4852291571658c90c7172156d639d8b9517321dfcada55c198ee2bb2a14cbb913c2277c5ed927118f250a4adec73b1ae9277613c89dd06114e8677e93a0ab6b2e64aa189f2a2931a5ca528237100e164c83d859b0c0a03248a48189208a20347028b1f166a2e8ca3f8aed06e60e0a702ce050b2616fc39d934cab67562c5975591843e0e4aac3c2db05b23722a76c04f23794f0e9e19488a4e349c458c4a1380ee284c0b347dd8d3a1a6c3ee8016a7f353b459b520d80ca48324f1d3f913c60052ac0c60527e150a65b68aef16420deca14557f872209e23eec7dd14d155f61ae8369163d55461b1836f15b134be5c28b3516d634bc5765533963e2e8ca2b835d235d54ae29e844b1781544e11b9511aaa639f2a87c4132a4528ae9858a2aa86f08dc2f58605003650daa7dc41502c644a2a2dc61d02c6516c00b8a78a97b075c1b38a32a957232c63c88af0ec20a0c75183aaa8b33cd406354498c0a47a2a1ed52b166130b61d68195226510ee21d8c2d232950b68d592d0a783140c27e86b4a73b2cdca948b20a72b2e7c3758b90a6cb1ad45c3444d8932113295ac80d255549c6a169270a45731e4a554ab180a2133242ec0e30b2b18142ca4477970248acac38b66846f217411b87c7256a2ac423b88070c8231bcb04886f17aa355ca3495b501064d943c893c090bb08dc3e392b510ba1e44b388faf0eea1c543fb82f5015921764038ab1046e11dcabc8ba30f8e4ad459a8b8f10ba025ca3493950c56193490a8649163e4d04776856113ee1fdc48a831714b62c1a42ec807156208dc3e3939d0c9a48543248eed2ba62174041539d846e11dc95a943ca623278c0414ab188ee08dc988864118de2f546ab862109ca1f1ca348fa5287a1e449e08ab0a62311dc11b87c7256a51649ca93110f2259c47c68c071de21c543ba944929124f040565395812e51a432692150c923bb480185610fee))) (q (q (ReplayFast.packedGroup 6 0x314a5081170c92485431580f9100e52948d594fb2a1e22d44078a7504ea059c3e981e284eb570caf241e394ea46aca87862b02ce15540f19325241a0b443fb41e394ea18ac064858d09a601449c6831706b61fdc3be81e317722e745c28b8f17462dac5768e6311a252f20f1c9e113d231e465a88292b3d059ea16801901062b54ad489d1177231ec7314117818a03e411b86210c4a54d408b81e327fa165c262880d27fa374c04b823708da11c4403816707260d1c5328f9a82cf374c04c809702ce056c97a821f26ed059e03b816704520c5c00d8e2683c7201c06282372a6a03e408b880f14ea5294238846d0c4a3a9419684ab0ade4c7ca0a91ab101a088c14d834b068a21f41d580c906b609541f881e3173a2e145c78ba316d62bb45cb8105297a232c46491df17b61c8c1ab4117818a08dca9a80f90c4a188440394a528f2164c2cd8ff30b7e032408b87d50fa609d4150c80702c6270c041911724ba52f465b8bb8822f03142cd80c90b2616fc11b8ff328f203e43109535100e529408b8275a4461c8208bc0c528f203e4310922301f203141ca859b0192164c2df82371fe651e4a5786252a6a3a9431084d5065a201ca5284ab0ade4ad408b8555201e1374406853d0126133403b91ab03d60144159938d04aa0d6c0f18a4d15962e745c28b8f17462dac5768b97297a232c63c88af1cc618cc6fa41e3903227a465a82a12b41045e3128163100e045c209921903c5045e3128163046e3fcca5795350c42201c40681e31456045c8d580510ab6552c26641e3ab5255640414117a61628ac18a9419296646aa062c117046e031423881e30c5609d40f180c50b16193408b93fd046e118c23880f9100e2034a14804f08ee025c2aa8f152bf2134223bcbc11aba3c540da902283c7078c23b42b185622e1223bc807046e03e4062880f14ea18940a6811708e252946ba41e3846e031408b93fd2385045e11b80c508c611c407c94a5100e045c9c487d50fa618843148e0f0b16058c8838f4a822f08dc062846d08e2201ca5280f9022e18ac32692150b2241ec0f18f15101e29d426383f1101a11dc5408b1e898f201c1c8823708da41ec90a846308e25294a3991290c3a203426386b10aaa152425e954d2851131e1c88091229250a20f1d4a5101e101c08d8c3d1c9d045e07c8237018a11c440394a50c4218946e9853d101a058c0ae8555101e101c08b8a751f42078c1f88477170a2c7c5d18b6b15da0d749154477977227844ef8c7917b64accade934a83c7505498f829b046e0eac16d82d313b9045e3028f1509a20324027921f163e51fc18d946c818b078c90a9639018a078c315811704e910165c28b1f166a2e8c576934100460efa13ad4a5100e36e44078a751e9e11dc43d8df9016605cc0d5814f151e2b2c5ce8b85163e2cd45c78ba316d62354375866f080a56dc2d28e46818b078c90a9639046e18140f186490c9a045c06280f9100e09d404b880d2852153402781e3242a201ca52862b022e50a418b8db9018a03e440784a9003e112c2cc82530c52032413f827b029a38cc1ad82071b2e4d644fb891519520ce4538881884eb08dc3028da904ea56046c142b1a8ae0ac457644bf8e76354c573411781f2045c11b95c319a5045e06280f9100e529426381e30c9a203c53a88b5097e1f4c08b86b0897f201c11b80f903c622d4263880f0c920314a52907b097d22d6a528237286e3e6225fca750722485432686b10aaa22d425f80f2916b0144266849d285112fe2aa83172a9a1fdc25f88b5059e152430e83b0a457075c18d93ca95032e8c5b5934915d9131e06280f9046e181426386491f3241ec5404f999c1e059413a8628950303e411b8807018a1814263864d0c5652947cc91070aaa203c26984c90236013c24e8f1501922a02883c0190106005c5e0944528b541ee0b1841523493e6630281e50d62155426984c9009e1274540880f071e032408d81449503487c71946b180323d2a263c6210c4a30140b1943104ea005c2788045275e156c54042758aaa09d2062c807294a03e411b8099012a078c315864d242a131c358801d018a2f040a692c31e2a203c53a96391e9f37e483d4f1583ca18149cb46b1898e078c326809501f2360c9118807046e078c04a80f9098e360c32681672a56203431594a5285215344078a751bf221ec5c28b1f166a2e8ca3f835d07e61ac26fccbb913c2277c63c8bdb2a764d649fc454d8c0a441a263c1e3242a0c4c326862b0faa201c11b94a5101a104c40796392a1e0ed4032945d0fee152c2a68a75072250742638281243e2e1458f8ba328fe37e4576454d8c0a16640648e3306d21534ada8bae9c672c7c5d1947f06ba3e622a6c3691032278448995b52741078ea8980f9900e08dc07c869b0d3a00542a687d51fbe078c71994850c5611c434b866d294a3c54a1d4e3388da4a3471993d102b601dc18995871e993c5607c81e301d208dc34d869d002a1f54a9a92150626483442a87f483c7201c11b80f90d361a7400a854d03c6521431584710d2e19b4a52943b03c619348a294a501f21a6c34e8015290a4854189854d0b22162c315823708e21f5434b866d100e3c549cb80fb10aa1fec2a584c3238a0d6c7a78b1f166a2e8c1f98e469e9f3d3c84fcbaf0e76550a7a7d09f10313c569158f15160e) (ReplayFast.packedGroup 6 0xc8418f81fd89162f920ddc8030ad6365419a83370412036c0eb897e82c32e043a08b40808701040b08d25101a1a5c5d582df0cda07f40218a4d151e2e145b58b9716922e8c317942112fa33d463c899b105a34041e7817a8087203434b847703fa05840208d250d2e20345d5866d00862eac5dc40438ac627844ef89e918c231e463e8e132846010c83793750c5e3d9441486b51b5e4f042578787037507f6020880d071d058634b880d00822eac336816100660ac40fe92d91c3e11dca4395a3275218bc2b184870de254544ff41fd82c21f5434d88671f060c54b2181fc82c3203434b866d00820e3c0628161170a2dac5cb8b491746515ca10862f0be5058634b880d08ee0104406838f1c96058402080c50cda1a5c406838f175627844ef8c7d080a010a23bcb670e822cf2202c6970cda158c142937482c32034acd8041018a20343368697071e2eac9a18369290e4fdc9d481611b965082062c413018a48ba1c7cb5b05633a845ab42a193c2277c63c8c7d20de55d2143c28728ea4da2143cb8f048f3ef45804237a58a2cd20fec04103fa08dc34b8bab0cda36e41c78247286a0a1c5c78b1925fa2b9a143ca990dd64d6c2b1918b12922bb2123c0550d2e0104308869d0d3647140f28187031e01cc0c992570c4e56946f24237966a08365978747164907f65ad81e796aa078e3a48af882cf2034136411782ce2ad45e38287022d059e2468c6122d2348c0838ab5178e07f410681179fa62fa427f86b4821b0c2c52740c597e6186c60f404397022d4c5a0942116c5010611b80410d0e21bca5b40418082485406287c70c9a3bb480194ff022e529402181e3021a023c1f68775015a3722086c1e3008608dc06287c7100e010490a864d1dda079c80194ff0c56045ca528083002a2b549d791ef11f6203c4fb8a79195220641ad837f2a9e5372021c041242a03143e3864d1dda400ca7f862b022e010c403823729c252947ec8167011e4de44068247101e0432123cb35013a0fcc202410d99a61dd41298369015a0b240b089e118f202741c8827927da2ea204ec10d0139059e0628043022e01047ec864d1dda18ac0b341e78aaa13ac8be41678f8e5294ae987751a5242e48f78ad505064cba020c0c500861f1ca34811717aa08dc0f3953513864c8c00b8d57100e020c022880f14f24974a528ad512de00d449a91170702059c0eb881913c227ac63c8895008247bcab98dbf207642f43198df117d20fd48174041846e079ca9a80c500861f1ca34811726462f5400b8d57100e020c4078a790c4a5384a73815d0542032402041e7818a2f5408b80430f8e51a485c880f24ba529456a9117100e020c312814d1e36278449581e323de34a467341e3818a010c7ec4117846e0314a7081170c9a11da0b0d09f1031045e02180c50f8e118404a823729c2201c6ab86252586045ca9a957b0b2e05840ad818b01220d1cac8834a822f0314230809500861894961823703c6045c2f5859683c7010c312814d018a355c2308095046e52944038b3517460fcc0f182b0822f08dc08b8807294a010c31280c51aae1f1c406846108e20254961814d29c2078c2cb8a75177205844ef815b17b6024493895030efa1cec7dc4117818a118404a957b00871a7434d86970cda201c11b80c50f8e010c08b8e652836486400a8cc1222e005c9d78f3314f2059c4e180ef0c0a44bc0a14167802e4ebc90c80a70702075c40c89e91c261aec2a584cd08e2576a08bc0c5022e031423080430d2e201c11b94e10f8e5294a9a8a7510aa131c07894790b2e13043f987fb1cde1df41858393101a0d1c5d483b502ce2cd45cb89ed160d059e7a389f282c33bb403b83131e99010e062804302c2045e90a86191eb1010e11b811708c611c4403869d0d3603147328015002e010cad44161846e0314a7087c710aa131cab580c50f8e08dca70880710aa131ca52816107d2045c23184710d3a1a5c53a81e70722059c40680912a061df42a48e6f062a091c261827e8a93217481a44c79dda01dc18987f4898b1fb417a877483c74884ab5952d0121058611b811708e21a7434d8807018a1f1ca52927308c2213c90c9558822f1a7434d8807018a1f1c08b81610c9a48543ee8ff50c323bb4a7f8f590eee399404593af015a0b2413d90aa82c3045c34b8807018a058453a880d1f1a078c2cd44779dda4efa0f1c0c91c0a34ba0b3c15b21a10586aa98236822f1a7434d86970cda201c11b80c5294a49cc2308c4b13c6506c88b93af14f201141b48819099a133c4f4854b0c0a384c6b489c281f30cdc57940c5818a045c32692150c9208dc0b384630b22010440394a508e218ac0f180f9018a045c32692150c9208dc0b384630b22010440394a508e2162c0b087cd27121f543e9862923f64d7453e8f1d06b62ea4407949713ee24849dc921f04eb272459a4161818a045c90a823702ce16440b08555241a582c3fb416181f2031408b864d242a192411b816708c616440208bc104ea02544068161036a023c78e822326fe49141a5427588c635742c88649242a19340f28da92046483418984c30fed010611b880723564c94a1c94fb068e08a4111816503ca0e4c01f80412045059e08b92150c9a03140b38ca12bc9059e40394a502ce08dc06294a1022e18ac0f1c80f14ea37e468d4167846e)) (q (ReplayFast.packedGroup 6 0x2a3c5268b8f28fe48046d889f7064e0c9467a83a30be622c455a8982822f167c4068041095e2eac14a832b03fa1f5419482a105de18bc08b885da15e2ee2339c04f1eed045e194859f05be28a45358aa7022e2ee4337867313c222c46308f65089e21747c68b3290bb2ee44f08c611eca18bc2b186f104ee440c82d42ef8ac62cb41918bb907e6278482d888717050a862b1859f05be2b3c5288a93170e2cdc191836907e6467c4f089df13d631844958bdb18fa225463b8e7706a617cc8c18241020e2ad4150866f115a229c17788d91142215635583968fbb0db41b1836f16122c843bbd53d15dd07f62cf8a31155e29cc5a98b5716ba2c9c1f98bb9077a0da48bb80c50de207f2195c80d052a167c02084af1756152419583292a8a1cec5978b7f0d370ef41b483f322ed15262a48bb88d2f010415842958b3e203402084af17560264021846108261a5c34d86b10e421c4c6e9851705291c8665087a502ba3a0a358c0990c4a18840ae869d9ba6488a34dc46105be010495584050e821cec5c88abf16fe290454192a304ef2ee44f48e1313c231e4630836904ee462c3378673064e0c945e3887f105a375c22983cf2995101676c840517311a5e0218413101a01045ab82b10e821d0c59d8af9133a3a0c0ae8611985608ac03b45f38ce646422a4c9e113be31e4ac793952b9112be02187d510ce12bc17c87f51d7632aa257c7d510ce218a1cbc3b9085a0ad41cb42ef914e22fc80f89e112263184030862d1a923d9c06c81ed1ac5010e403869d0d36010c00b941b002a445c34b925d008219b4732880d095e2b54a7a804105de25ea27fc32527820032177c0a70b82005c00a8045007e2ee44f089df13d2318463e8e131eca508435a844f05de37ca257c0430d361a7440680a71cca445c020869b0d3a25ec34b925d0b82005ca0d801512de24d43368d2521720d8c40c89df18fa41bc246848b008225ec2e08d2521720d8c40c89df17b60c6c94d8d29268a576a13bc5c10ac60da444b8d5b177235244f089df13d232a46308c7918fa384c7498f65105a425c35a80d909fa0f3c7bf4043900e010a042c56313c2277c4a08c7d0dea41bc13b90f08087010434b8bab101a0214336804308c200cc195c753018a068416f811706520a8401e848d0916392c4f089df13d231845ed8e131922534c8f642a185422ee2194ced921c1045e5968a6b154e2cc459b93dd177227844f482a118c2384c24684871eca340435a888b2782382a062cb4f16ba2c9c1de83f306d22ee4191886d13c2277c4f58c7912562f6c63e889521a60e641cd8f5b03e6420461c4085aaf2010e403869700822eac4068043018a00cc042811703433b64aba411780822d3c5948b671a4a2c4c1b48db9076e20641f9918913c2277c3a18ae112262f6cacb804f1ac6458418a8d78810b203434b8041018a00cc5d5866d022e06841958e4b065a27844ef89e9054231e463e8e1321c243c4a69832917062ccc5cf80851cad0ca6245848d18c2324401e8c790ac60b7c378894101760ca4ae4862f1eca20b49e0862f22a6340475e4329965a2e1cab68dbf0652375c31b946a865728c45578a7316a62d6495d8b57164e2d745dc81fd877a27844ef8ca918f224ac63e8e931b7e1e1c3c288a108ae25042d5832b065207f222bc8d3100615ac6ca828f2a6106860208117101a1a5c0628033175619b40dd85631c9627844ef8c7921c206845c18b33163a04845cf41a18de24e74257862f27d9045e4068697008203140198bab0faa0b7c33688671a4a06842b183691032277c08b8c7d14922b1c5ca8b33163a43c41f9810708ad045e020866d0faa1a5c5d5880d018a00cc4338d250342158c4f089df13d2384ca69838f0de212bc08b8c7d20de122c246856320ba31846488bdb09fe47b458644ff8de254a4263c73b165d12be58b952916590e3e4f08b1b16620c74b21962283432d4c5ab8b111e3627a4709873b16aa045e7d887a30a9636dc41d40c5808612ac34b880d00822eac16f866d018a045c5478acb173a2e145b58b9716b62e8c378862f0ac60e3c58f81a1171e48044fb89fb1caa33d47098f6d20de1ad4680848d1d590e3e3178b9716d62b2c5478a4d1a8627dc4fd8cf51ff6384c1c7906e822f01040628043101a1a5c5d5811716ce4fdc5b68d5b1626068423bc73b16c9045e02080c500861a5c4068bab0cda045c0d08bb905620b7c4f089df13d231e463e8e1320de4e44202848d18f2318439d8b7f2546375c7b2882d1a024f041e790f6880b4ea4a8e42b196ae1cec5aa41a18d3a1a6c4ce8c07285a275a08bc041018a1a5c4068bab0cda06ec72580410cda1a5c5d5880d018a06ec2b1804309560b7c4f089df13d2318463e8e13192241bc878905d29a60ac408b862f1eca1ad435b93c10a4615440d08bd8822f203434b80c5008219b45d581bb13c2318464889df18fa41bc2b1905d13d2384ca6982b121e22f6c02184ab05be2e7c5908b990de245a4246848b071e041c0848c17022d0e3e245848d06420c7c55a8be51a0207444b3862d23810ac663c856317022e0c58b8b8709162f3c82d8bb70f0e1e14190831f17c106ee5188aaf14e62d4c5ac92bb16ae2c445ae83cd06ea3c6c4f989e113be27ac65487870f0a244c63e88951d26222445488a1117e243c0dd88e90b56) (q (ReplayFast.packedGroup 6 0xa14019868721c90bbe01986871b550a164378033900e00ca0ddc9151bd9068699b93f48067203c01940c582c62f02035c7a70fed010eaae8adf0bae2b92019c041008600cc0dd8445008201ac0218bab0342203402083290ea6031420a82ef050a3422177c7c705dd10565c38b370fba1052222c04100d6010c0dd8753101a2eac0d0832911a203142638369082b158c40c89e113be27ac630892b17b631f444a8c91006227742f9832307e639dca6f918306a6090c1208bc7020e235442a9048818b2d4c5ae80c50d362c9a127c203049d045e103966280d755e40dd40438376045c021804100d61a04222931080d706ec08b804300821ae420a806b088b1f6c2758bd30c5235bc0ae89a2882b06ec021866b10be10542758c130ef51056335841500821ae408b81bb17562b5400a8019002e445ca7a841515aa01042228bb913c231847b2844f06d20fc44f588952306277c5ed85631a92005400b801912de00d449a876317b23e34427466b837619ac3ed8f1117aa01945fd94d08cd71ae402181bb0082045c3e381f7a3522b5474c829f223607dc5fd866a8d73010c0dd86818d72359442b8ee88067203401945a98e862bea2a4c1ff04a5147e3a18af8871f1bac14ac36313d907f645288a11106278c083910c837701045d5880d03762d6c1c78b8516d6147c4be8b9713ba2e743788033135e266448f8ba30c5e2b2c5478a4d0a922c7c0fe86fd0b5227dc72a8dbd089e301c38987170f4a0a522d4c6f10c5e20b44148dd7182e0f3c3c283fb04861ee45f4872f12d226d424385510ea21ad41b285a906ad07f65ce86f11746158c3178a8f149a2e3c0fe92010f7227dc4fc8e55074626f46de8961232a309a2a4cd4306363fec4fb451f974601045ad862f18c231e46de8829089e1df4389947e89ff1d0c57f4405aa7a2be20ddc041071e2eac40681bb03420ca413b84052b462174599440583422eac1958549065209dc3908a7c86572c9c1f9832a84ef2d7459b8a65173d06ee406804117560e3c08b8845037628d45598a77169e2d8c9fb8b6d16d22d9c5dc83690de227844ef89e913d631e45178bdb1c2622544168dd710520ed41e7877d0f0a229403188a1118a265413b925d0a3e1f4c20288ad0d020fec121889702160d5a202c1d11ae2233c35e427782c610541d641bb80822eac1c7880d037609dc1b484050e4213fa3b1c62f15391c861b4919f050a278227fd19f13c231e46308563008601045c18a2b09fe1c843158c05201e518c1138c290e2e267422790ad26491c868e48dbc89ff045c0218041222e4c3c0b1801f044e46b4614440586d2467c4ef8c7d00622f6c37e839500862b3c5c38b9f173210143a1874116122d2c39083f109fe18ac602946303d61d8c121916106ae2c8408287768ec71bf41b4919f13be31f40188acf170e1d0427f874316121bc42b185f313ba27846308c9113d622544f48cb517b622bc5e388bb11fe251c7e9959f0b0a46548ea8bcd2a7a1d8c590872322c113fe3788369233e27846308c9113d2384c4ef8bdb13ce26cc2b18d491b7a22ec12187b90e5e0d5c1a8848b0b52041c27f48bb86d2467c4f08c6113d622548c189df18fa158c2f989dd178e22ec5274bcd985e0ae42164a4fa33e27846308c9113be31f42b1918b145e0c9418d8ab51afd101608b804315aa4c3c0b1841507660eb4312820123e509de20292ab00820da48cf89e113ce277c6308c7913662f6c63e8c9100622f343a0873b171a2dfc55f92a3105a09dc6eb8829079e293a5e6d54508091a5e0ae95ba837701040218b5316ae2d741b48bb913c227a463c8cb50d2e1d0c3a08af91676307c39083f1179a18ac6029463044206ec588953d133a2b7c99280c9297906ee5ae8b53065a0f348bb81ba979b01046ad882916221df46474721a8e61c845e64c1f822e010c020844512f64c3c0b19129075a46b496b8624982f20b44148d01079e38aa527c785114a090c1fd87b9149d2f6663c8c610ac63db48a184551112229445f8ab906a6300c08380d895030b2c155438f901a01041c795a70065115e116838506890e3e406838f172a4c04aec438f901a0e3c99d8b66871f20340208bab2b4e115c1c783690de234946dc918a871f158c4338d2506d20e3c8cf4a7d97022cb4532c6f10646599a527c72f06a2122c55c4457808228c45398b5316ae4aec1b48d251622206418d89e113be27ac489892b17b62254ad38b2707e63d6c73d9529076e132c15e951704860c4422b890693bb12344ee4a2b97022c5c37889ed8636462a018c03d007200c453b49e3915a2f940838a3e93bb19bc83742a18192256a0b3cb4908b22e3a08bc04102ce045c1508e5c93af0ac44e4c5d713072e04468c73b16fd22d619184ae90f72c9c2eb8b2c8d6331e449584af877a40b2195ca31155e2d745938b59077a2ee4191836913c2277c43689f312562f6c3c2878718a20e6a150c2a10082045c257880f03432eac0d042a1822e025404c80430082118425782a1101e2eac9fb8b6d177227846ad8c790e762c4c416882916ca301c1da877d0e261ac4968851713ad0a864068117101e2d9a08bc2df008601042cf8bab095e203408b8b85172e00cc5ad8ba308c2104c0fe87210e2a1ac481e87131ade2c7c28b8295844e275a0fecba3173a1bc42b1862f1596) (ReplayFast.packedGroup 6 0x181c5b68ba70ce21a9c6d58549174e3fac49085f68a93181c2a44db19a022db45d386710d4e16fc879932b0b922e8c5a58dab1b6203244048db70a93013c764838b2856025c04a91bd0fe22b242a482809b6f2c8418d835d161236dc488833923d23e726dbcba717b620247f54db196da1a9c68085bf21e64cac5d185c9169636c41c585990b922d2c2388809256136c6404859908e24ac40278efb028e06dca154dab81de16646d5880917320e24077846308da276489883492356087c85f4dab871203bc91087a122620d2428b81992c6d34063538b6d15de173468048d18be2127c2de4653833219a2252c6531d61044665c80f10949043e2fc804f070a044408788d1008936a65af862f174d365e8b98323166d360e06985829aff480c7ab4d7981e2463a6bac51706964cdc2c886629ae328144294d698b8e37aa20dd1bd012e14e436e86e5032607820fac80b101218242af8877083607d404c91a324ce15142684d5d956e00cc5694d2f8a2e199a694c5ff21b9312e6258b889a4b2f640198bd4996f173465b4d1b80e2199a680cd0115dd34265728c77165932de65b8cfe9a032e9c9578cfd196f28144908cf519573b2c55e4c9196fa31461ff8aa4989700cc5b84c3d96c6158c5a94c2f8ce2331c620906e983f2a442d74c17a07e00cc55c423d87620eac0df823c98270fc41d58bfb87fe44d25f0cf5b266a0d5a5eccf31174d2f565b98b7b0efe2dda5e9ca9116c12f3675b8356978315747c04ab991e62d4254ed4531eb52a1604c831887530f6c1d44a7d942e04ba532c9a912421c3c12d835694570c6c5154a4f99fa0ffc9798a04948f2c8c6e38ba694570edc802806e8f43181c9f84485907e1e8451d4481890212145e449ed8d1649524f1c83d10760f7c51d49dda2ba1bdc3c649d18df225024dac3cd20c926be0e2869e899b126423284cc8d4711dc5b3469f8d3e00cc351497b91e622ec2c148f38ac62d82468c01f043e3c7c68380170236126c56848bb994e2dea45ac01d023514ee29d85470dc9225e05a817f17c1218e2388a8c90bf180c8f4414b81e20e24303921302952176404940e90af0c6417a82f907551f4e427871301320bec3e987f2909f1c4c78687fd0fa713047d745f390060c9c19285af0be62ad23bbd2cd16f91a1e12288f311ee21fc04385690cde12242d54681964649b4578892112763c62335ccfd0db24fb22a9c26d1655105e1e683ff1a86435480889fc865300cc59542ef86e60ffc55e82859242435213ac875231907ee0d18f5082cf2814654919e80db59bc502404182ce2d6a019c80700661a1c0369499065200cc3438285101a203c02082ef082e07ec58f8b3506462e8c5ad8b6b0ac62e5c1f98681123e571c13a8b0724162e3c374880511d624bc4fb84ae88c30d9c5764417865201b42309310865301b414280330d0e203419482ef00821f1c43190a5065638f499f84170c4a0be4964814d0ff61df42af909886571e5c54287f4865300cc34387c723ea53e213bc5531d6501b6019868704ee0a143e9886325f20a1401982770fa6155c0369267050a09dc3e980330aae19ac18b87fa82e3067c0b88ff084ef203c13b806d01060a141948b3506460bbc0208b5b16d6158c5ce880d172e1bc447589f7125a2e8c019868707e612ba13bc77700661a1c1429593101e09dc3bb832b16d2213c59948558e862c12427c32300822d642e283f317721a044f047dd95b647f458647db8c8e4cfc390c22b18551ac6603933e865709dc3bb828500da203402080330d0e0cac5a78b29077a0c8c1f9868106d224e44f0842f111e2ee40e58ae10bb6345459e468180661a1c358432b808200cc3438825065617143ed87b30b8a158c01986871772278463c892b115e477c3ee86f10d02416c390855f06461df4adf87fd165e1c54168933e8fbb00cc3438b3107e622d23edc0330d0e218c8a384170c521894994862b0c8e488c76c9358865725ec19593330b9e077468a8b3a8eef203c3bb828500da0ca43ed86b88cd700cc343866a8eef01b413b8285101a0ca43bb87db80661a1c2ab87d30fe61fec16a933f0dc6188431281872b751dde0198041014e49744bd8019002a005c37885630b8a0da44b78935006a2ee48c589e106360c9c6308c791bae1ddc45e8ab90916469c08289c301b236bc3a0862b148e37ca3bbcdd70ea227cc41483cf0c6e22923a8c7850f0e2292390c0330d0e51da35cc019002a005c4e8469b83b210ca34bcb590b8a2da213bc80f050a0bbc020880d0d2e09dc5cc469780da0a1417780330d0e0ca456a85570fa61fec3f982d50cd74cfc31086970c490ca601986870651111630586dc882b24044b0951e8653058ca7d95ca80db00cc3438285101a203c0208415065201b45ad8b9d16d62e5c59a85630de20c8c47488eb13e224b43ea886307e212ba036c415065200cc343828500822094335844516d21f542e2886306d23a0417c806c888b01040198687050a10544128329101a19ac22287d510c60be43fa87fb0efa157c34d85db0b8a2cf234dc69b16520da44ba469b97721a062b189e120b60c8cae6466b969e1f54431832b05f2173c3fd855f167511165ab8b67166217143ea886305f20da41de806d80da1fd220ac80d00820ca420a8ba31732203c13bc27716d91056a6280328653))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e9c6bf8b391c9e32a471e89f71b8538f63718e3d076a3bba727c819233e16fc5af91f90dcd38f637385bf13e532b63ca855d0fe509ae71c8315062e1f14124826904ce09ac656879314761dd43b987f3108604542849236995b2e941858369047238f45d38cad16722ee44f089df18f2244c5ed8e4f0efa1e5477687ef03b639745918e5714ae2dbc31590b70dc539760ed83db29e23bbc3714e579646291c72f80c901f604140a08af09c9f1f14713ce270ee538f63e28e3d0fe6157c5a685cf1c8f20445b74e3d8b7e3bb43f781db0dca1b9c85b81c523f2065c0a09332995b3d5c6568a9c9c731f145d287f50ff61e442af8e33972638ae3a38b4c9c4f47945be4e1fa3ca479a707c7d10f9e00524becedf0f7622c20b6c31b12fa05b4571497d95720c6c4028941123625f409983b723fa2b8a0b6d15502da406a705cab9108a3d749508987063633f450288eb0dd220240534e05966231dc5744df980662de26facfe72afd37ce1918b289ad3164c2cb846d01e201da645c0ef0c024242633c1dd0dbd311690a9534821f125c0874bef841e002451b833502fe42825f6d2152acd2f7e01c803b1cbd0bce42482f310992b562e9881893c71e64392c83b0e26145c392416d82da21cc36083b523fa246463388090ade09b459f80d51c7218ac605416d8ade202413688730c1220244118f6902d91b0641f865b1dd50b8e8158afc82db21cc605816d0c8a19544058ab882db21ccb3982e31b7221cc3c98c0b0cb2196c322883d14760b4c1668bed0f921f2c00a88072ce60d6c17181270ef210643fe84ef0d821b5c4a0801d123e05b40e489db81f633ea4c9c92111d61ba4ad9498796ca39c4597416b812e05acb0641a181321072053cae917362d9c5ab8df5170100d64388034811703c45eb40838b26165c28c8664806b0f7441f8083006a192c966408387ba20f441f851b0032006c0228eeb00ee4494061920e808b01c40cb8e7e806b0f7441e883f0a36006479182cf1d1601dc0d08197040239fa00cc3dd107a20fc6228c830f5e063499b822728c1005e5928b3d15ba35a459d401593b6267c04186a11772277c62c80150116005c00c8035008a029a4b7c78707a620aa49ac6370d731e144144045808a372c36d4035806a53744cf8743010512160838686806b00d44ed42e3890a278a01ac3ff006907de4c28507114218ec1628e30807f0dd486a4035933e020c1718ad517de07dc05387c117be277c62c8c9d109a27ac44a8bdb13c224ac01f86a10032005c00a896f126a00d41b486b913260c8c1de8411085e0e6c6758df302e11ae64cf808317be32a400c8017002a25bc49a803505c62b541b490d52172277c62c884d0cda322c35c803f222e53ac4c34df398fa2f6c601810510060c9c1928ab50b5d322e5ef89df18b20ffc4aa81f7014d0b8e5ef89eb112a277c62c803f222e267c041836907fe322c05389550d721e4c6f987b31cd621d432288430fea0ed41714df38032005c00a8bd11d12264a645c3ff03ed261ea7c898683ef2f7c4ef8c59002e006400a8045011638bc39c403f933e020c3508bb9191607dc4ef8c590f66211400c8017002a00fc0458987243210740538d730d721e4c3b9877509ca4a7c15480ad19830b2413d41f793be31643d986a7133e020c4228019002e005456a8879239a19b442389872432107405383691ae645dc35c83bd065607dc4c94c8b87fe2fbe4cf80830d4231745dc4bdf933e020c3508bb8890b2fbc2424a1390963ea436549c3863a322a4cfc80b002e006400a8045007e267c6f98deb222e497434f8df90c06201c2679269083a11b44c3912f1386284c98e49c38032005c00a803f198216448118cb71385284e00c8017002a25bc49a80350c4a165c0c480c92586284ca718bdf15a9276e4ed92689beb041435f8d4e93b320242a4499f8032005c00a803f1bf2202c4ec89c30c0e37d44cf8e291c09276640480a7101649744ec92609beb1d1440480a693b337e400c8017002a382c4ec88711be9382e4ed92691bf2006400b801512de24d401a8cb7222e21dc2ff8823070e42e4177c31b05dd32de3388cb69c0b0e2ca154df9a59a39aa6fad28b1cd537ae304913e9bcb19546054bdfa17229e61ff835d063626d24edc0331cd5275607681df028526868e9865505b62f7a350c5bf002e006400a8045007e275405386a101061cec3a08de48d43202c53c8df30b7e005c00c8015008a00fc3508ad113aa029c4d0873f133e13442af911724ba15242e689c28d4329e46f985bf002e006400a8045007e13442af9117099e27546608471100e09b44ed86a10b8216f492e4a7993aa029c00c8017002a1d144cf880b24ba17242e891171c52270a4eac0170032005453c880913a929e62df881114f13796ad48df3099e1344238855f13b6175c88b4a79802e006400a8045007e51c489f8a789b971ecc39c4db780e20a7c8ff45698ad21bdc4a041f7a9ce07da6d8c739102536ae5c38dcb140a33d46d5880b255e36c46db93749b57202c6d54dcb90162e1c5d38cff16d937265c3880b1a01293e3368a4e9b6f3f945b68ba719fe28247098a051a02181c6d8867107fe1c746d58b4b090e1d146cd8b0901f60e2c6db85971d7205126dbc803122a032407680ef16420d7419c82070e7a30ac5c84dab9a02) (ReplayFast.packedGroup 6 0x1a4473b4e7f8a8e1a7a6a6c3891a9939de34980149ce3150c0e280149cd71c4c38a93f313de3f1c2a087749ad3180c66f8b3916fa4d4c90a8d68992304b409780b101b91db63e487cb00291dae8f2836a8343025c0d041bf8f8e1f143c987910ed61f2c3e4801519221db40df4e5786463e9c7ad41bf837e0ec420c4c918372071c3d9877d00ca4b1c50f83b51cd62dec1f88c911176395a735c3b507e22dec41589f118b2212c732cb93174a397639d8b9a9923202c7ae8c911b55395e7068b7c9c9f1dd43bd850f09dd38f64b18cfc9c73071c00a4e31879a38c25fec0ed0332165a4f2c607071203bc0a3494993ca2d7c3018949164621c47694949870e00d44058b3916de21c44048ec910462e6c57885bf0c06182460b826d15823d745c986e9129127962b7877693c70ec41d581bf0839198696689e310e219824f1d2cd16e238f471c880b13c64b345b092cd0cc200d458a92cd0c562ff24f1ce3d259a18ac33080351c72202c55c8ec91012201c5be8b15167e2d845ba831b13ca3e4c5b989e316ed38f69668b509ba32d4c3158ec910162b7c9508b4f1572374271cc807259a42725fecbfd15c53756326826c9b6f17fc52b859720fe039e073808e9aaf0c6c6ea4c059aae30140474d659d8e30b2691cb9b161639ec59c4cc1854e0ec260ed6710f22415c8fa87730eea005494b8c1d180a35940cb90ce88171f04205884a995b11c49214ca5843a33049cc4c5589321f6623184c8861351445d1424d802a093415187d90611307e8dc8b6b15da17445a44887910e2bb42df85dd23d22d2440890fe94af47e492d48878bba16fc8f48811237120ce38a8713045e11cc03b476581e2195c2cb45dd90224f12021c04326d9121616c823284d749bc5768b5b0bba2d22133c829174d024654a93211031023e0478090812731f460f40918126024400a41db93c231e44148b7a813b2e940ed809d0efa1e4c5d3826b16720da413389e118f236fa135c09d0f262e9c77687950efa076c3e28ba504aa0da413389e118f22df40ae826b090a1dec1528833079a2c8ca718887083912163c98ba70efa2e243c887c517262e941b4826713c231e45be89df17b63bb40b78ad314aa1dbc94a8b230636295c8898ecf0c661d92135c09d1dda1e4c3be81db0f8a2e941b4826713c231e45be815d13d62254489879504d632943fd8c550ede401c2429295049641145918df5076a0c6c7544c55974e2e245be815d0ef60a9441983cd1646538c20e8c55012e3e0a652c09d1dda1e4c5d3877d03b62e941b4826713c231e45be815d0f2a09ac18a87ef090a20cc1e68b2329c63ed4443c1c70c5120cead68832890b1f143c9826713d622544f08c79174e3bb43be876f16fa13ac276815d252a005459183cd14ae10b431583f10c4a3d4c65286991e41099e5d288191022428a04ec26b0f8a2e943f987f506160da42428ba7110e099c04e488796722fec1918f57110e24e204ec7c504d61fd418b8077090a2e9c5d28369062a0c2c3f981db17121dd43b98535200e0054408815521462ee44f089eb112a31541d683b507b606540cc84351646075c3b18af116be181404e859d183a3f1a62ac3f1038606e42168433079a075c5918af1070a03ac76044858f8a09ac3fa83170fe6076c38e8ba50ee6142403b881121461212135ccad0f261f143b981db17122e944088b6f18aa401c3fb925306160c5c13580731c722c8c78d89eb112a36dc91b8841031a4694691841c9c7301cc61994d9266e065c13783469a473c6c4f588951a4636de59c8bfb2a2d348e03992371dde35945be426b995a1e4c3e281db0ee6315480387f7062e09aa62ac1db1022428c5b78ba5195a0da43c987c50eea2e2438e84851a462bc413583171b6e0b2c59c8bfb1fce0c8c11c8c549a471e4c3ba8d2310820b341354d2383ae1e4c3b9862b0a1a01dc18b8db70fee2ce42a58c7723621af2242cb6f06d22e24038848515e2041469188411d162fcc5af8f5d21d5348e03983b507ca48dc5fd8680890b01c40398b6f06d22e2412a8ad3152e29547138b231e3627844ef89eb12262f6c63e88951a4638e442083b5246e2ce454e904f0022004c2424e3997e62df2713c073186655da656c1db10f1099e284877283b71f140ed8267195a1e542ae87f69b873f8c6df4d3182ae189a656c1db0f8a32b436a86c90fd6155c3ba8b7d28d2355c9c08625276a005414c8076995b20445b78ba503b621d41338369174e1f143fb877d1dda1e5c70f881913c231e46e18dbf167232b46988b7c995b076c43a8ba7174a099c3e287f70efa0da44088b6f1dda1e5c70f881913c231e46df8b391b86244c65680150496290c152931b23ce112c77b84a3164637d418d83cd1d51387e2df85c50ba62d7c57891f927b132b64088b6f195a173c2e98b4d15e212747824cad8efa0da45d3881913c231e46e193cd16f9099e3f6826684d74a5c5be4267862e1f147138315002a3c245be41db8f8a2e9471c830b062e0c541b48cad00ee076c00a841d1022155c5b787f30efa1e4c5d38d7f167209ac70f89e118f238f4371854314862f3c1348267236a2c8a71ec1df24be52fc1d64e1f95aa393c0ef8af084d72e9c0c98dc318f6393a0edce39062e1f146568077174a0da4185826b148620445b78e1f03b61dcc3be87930fde)) (q (ReplayFast.packedGroup 6 0xe1c47a49499f462e224a1c809259a003c97687b5148a2b0c5438943170217fc69488770192208c1c38a79232d250e40487b520ce19c4404800f25da00ccaf8877f0f6a4b344a1891b232e0f346284943901232dc574491b870e181c07791bf25d651941a448f59a52583c320955e91cf119c04741139a42374c29a804f022521c6707873890cb34045c347ef87fe2c8a3eecb23174e2e241e6868081e72c8c5ec8bce803b007431492f501e5007600e809729dd198e5e783cd29463822330c19505ae0d0c1f34659a4663a2c3d7919c8b5b0c0c12844c38636105e1b8841688f705541d9444384da2d42215d5fb16bd0e365918b9316722c2c4e18b9a82db34f432a9539212105ae04b80950fbd04d61fc8b2a814f2bfc6638afa802f2c5c63f8b0c801f029c0078cb910e2005c41f81911aa248fc8cd87931d96202409a85970c0639ca09acdb910124aac4038bfb1016022455c88eb100a28144938d2308f63fb473940a7801e32e44388017107e06446a8923f23361eac3c98ecb1b72201c404880b17f64aac09a8089157223ac50280a712923fb423d40a7801e1e4c43880172336201c91f8db91d961eac41f8d51026a2024955880b01122ae44758a0517f6029c759847b16f9029e007879310e2005c8cd8807247e36e476587ab107e354409a88092556202c0448ab9100a249c48d88eb140a32e45fd8191076a110c010926d12ee11ec05385bf28664784589866d02d9029e55c94a3014d04d640485970c06166c40f860700a6420c00f8234818f031c04740f99c1e343c00a40a797f636e43be84430042029c402894311ce249c4a289ab24da25dc01880f9040e23ac496839907362014493893b04aa395c1a995e10472069c6be830b0fde10ac37180a10cda38ec4be88f5249d029e05384430dd62bac6a08b5881f31c3c6e78fda80431f745934017900e003c65c81970f563a2c5f98ecb0f2634dc032880b002e21c43308bfb1eba2ae43158ecb101203e49558db9026a23ac7d68a0508f605aa00bcecb001e1e4c3d58d3717e6202c7ae8e8b157200843f78cb9032e0194404838d068e468c40f8319013246f400b438d9eba2ae442b838c89532bec5b2873f16cd029e8308b18808b1cf459f403596720c745914021801e32e40cb87ab1d162fcc76587931a6e01943d488071012202c7ae8ab9004200d40228d4d068e03e400b801f00a2207c75a403590e200843fd87b3001e1eac7458bf310163b2c3c98d37100e202465c8197031a01943be84c315723d7476592ab0c5621c433081351b723eb4475894302d628144a2885308125652010c00f0f563a2c5f9880b15723b2c3c98d37100e3d7440492ab1972019431587a910e200842548fad0ac2026400b80350cc205ac6dc82ad11d6304c502847a806b202473940179f5a00d46a68987014e1cf400b44a9801e1eac7458bf310162ae476587931a6e201c7ae8809255632e40cb818d00ca1df44388555026a130c0228d4d068e007c028881f0952133a261c80b1572201c7ae8809071a0eb41d883f1050644ac40492ab100e11ec5028a0311d622bc18d8b1d2bea1d8223dc80710163d74404885316ee1ed45ba438da55636e44758805140a249c0f2cbfb109a348a0a0c40925ed04d63308ec912924a8407c8db911d6250c502894502664f2420492f7278d03e61c383468043202c55c8d37100e3d7440481970326063403288651a5a1304261801d003e208c022812700421984b168e0b16290086955838d028603ec08d81c3234a36e45fd8993128623a450289451222214cb0f87b525d1003e7658871107620f40cc88071012202c010800f0a2e01dc91b82cd05ae0b4c6dc8bfb0ffa1fd478687b3026a4a2c2c586550b223d747e380f91046596c3bc835b024e130c3ef885304f60254502838d03ca24844ed9022826b145c23d80890abe198a010c80b1012201c438883b107a06643158ecb004201d461096290cb2193c32e851315721fcc17d8ecf006a3e041c388230b7e05ac0a0930903d2025c09a87df27e60d220b5cb3912922e4c5af8b9b064658020a0c80710e220ec405864f10122dd401a88711076193c32c8f5d17f61ecc4298a050cba2ae476581411be6414c5b2414199ea39541c38035107619743278ab90cb23d74610883d033218ac2d68d4b0b5603ec23e8f6f028203246d78dd11675050617d834927e6087c13887df011e05040b54ecf90e206647c0866107cd00864058809100e21c441d883d03320ed47658077186648dc16682d705a636e43fe87f51e1a008432a86450abe2ae407c8d7d16e62dd43748805124e481a4c9cdb9122a264c9744d7d9c52558a07cc30504a61f7c00f8d7c804321c43fa87b31b72201c5fd880b10123b2cb2d80210cc63d7430188230b320d6c09380c910a6281448a892101f2276419b8ad9157a2c4a07ccdb925d2300407c4021901221c494580209d971e8c4388724860b0c1417b87f48fa7213c3e987149d83146c16c8eed19421ec275ecb050efe2c026c7c6551b1d3aee1c2949c9d7308fc61f4eb796262c54338803316453ace43991369d6303ac8044ead88d201da754c1c70d3d1f4e3e982d106313a9643a8a3b1f02210c2ae8c329aeb35d44204e99907a20fc3d78a3a81cb03940474e938f5e04c269ccd391f0139de25c929c8d23) (ReplayFast.packedGroup 6 0x1fdc185855308663d5c216956903f63cc41da8ddf064a08e4122921b04aa005418988569ed333dc1ff882506d201fc505889529be3c8c8ea8be911c628146548bb91ea23bdc4088ef50b8a174c7758ecb03b249ac7b78e9a9eb30c44219407f87fe3c8c64e807f00f201ec77d407f87fe0da403f8bb91ed227ac44a91d480ff0ffc64e8f231eb20ffc42588251ea23bdc67b807f05e20a1474d88111dea17142e98eeb1d963dbea468bd49ed33c8c7a88cf717d2238c450898d19fa0ffc64e884b06d22ee44ef89eb17b622547b4808105e20b9c6ef843303b2041433e4f6987fe32747918f599df63a447a54f519ea23d2c5dc89df18b2209467f8d249ea7173c7a54f518b963d2a7a7c55500293d2e4088ef49e632ccc3bf8b2e9e471e243c28b8c9e431a2c34780149df3172c77c4f119c1e023439c4ed38d321a5400a4d03a902504a5ffc7f51e1a1f7a410cb8b0efe2e522e4cbff1a0505ee40a88250b920e2c0bd45c99d7a2094a3f8b8b0b9208fc1c48e9b1a4a2afc5208a8307fe0a122e4c82528fe05ee767860702f6123643b882282f7202c77a8809100e57c44128bd9171604745c6878714822a0c77b92a5104228145048a0b124225cc7098895091a27641ff8ee90b92121c6cd8cb317aa04241218f1102f63802246cef5104a2e2c55f8a4115062e347698ebd047e32cc1ff848d091645c49148357064e21fc0848883178e1d4418691849e2b001c1944f11904a00cc5ec8abf14822a0c765862b2546181c2cb91bf019229e474d49d1864a2742784ce0f0fed3bde77b8b7e9df73bec5c6878b224d3bee3c3877f21ed3bde3bf8b82835b19ec0d64ef596d21dfc5b24eeb96b21dfc5aa4ee9968e1dfc5a14ed39da60d945844ed386ca3af2767c26d17a93a6e74d8b189d972bac3bf8ae69d9315543f94e3193ee32a46f2c81916f108de194823694d71e9c6694a3b90ea379250bc363063610424edc3ff007d1c1e383916e91bb174c4f9486b840e1ee2335c715106608bc11386568aa70ff40e684328653202419440ff81fe03342c28a1702550ca62a98329166219ac57a874510be2c92335c66b10162ca2335c66b070e2c341c58adb14522a9c535800f166e0bbc718466b91ba202c594886b10ee2ce45968cb70cd62b6a46ec8231016201c2ff860716522ce44ed8b2c86530ca44058b29001e2cdc59c855314522a9c53588dd165a17fc43b94011c52208c56d838705de2c3246ec80b165e2cc459c855311ba2c94b1786a7165215244edccb715b5237646e8b308cd72cac5148aa714d600cc136872b1672181c586800f166e19ac4ed8d288cd72c3459b8b3914522a9c5358b2d10162ca453c867101923ffc335472b923609b2360c8010e560d5232dc7c71816196c51d95270d813aae81b8eab1dad3ad62e28b289d6714c417388ac9297117c4a5855081a718e40698d489d2f467c4f08c790c6e2b1c28288289cc7375c49a88a10096385c4254e578cee00b435b4e3186522ce2705c8f7048938262f591e89c0718042cb907f01c512ce25684b30b0129f653e8582810b17140424bad9fba2eb2664c03322b50a161ae828493bb20946644003800627724bdc56f12f5374618d93509b932094ac74c2f8b8230ba44bc027112d366e3388d9a93b338a44ec4db7996e2df2515c35d145536ae1b98e309afb1734a5e44c585f6131213ac15f259d05963e28f3a81d3195413a408980660222047c0e9011d05660ac808e82bf057c04740df81be023a071c0e3011d0386070808e8237059404740c38186023a057c0af011d006e00d811a9ad32c0c3a68b449aa3072c36f4d4d900e2df2687c3ff174d34060aa94088caf195c6db4cd9844e0812664cdbf27b931fe6d48b8898a34d8c9a5476ba67e1daa0adc15b011d30d678f80e5068d3056276846b17d9300e2b185c5186a467a5f7c5630b8a325a563c5c50ac633248cf49ed88ca517a4f2c5f113d91e8640185d70b0506de076864d0b2d052e077838900aa052c0db880b096211cc8399637069106de4f283890c0e380c0db87a122c6046a4edc0c914f10a16142916091cf0d9418d88e69387168c55249878b4621324bec3e5068d250e5f78d9491cf08543db47b999b20cd23dbd0d5079a3bd2331d2150b26165c946846d0cc915ae0198b9b169a15ac42e45f381de45422b5c03315823df2079c71d006657c413680f30c0625f2079c00f00661c7413682552be215ac1ad838b070e3724afa85f31aba2e8454b8bd901e62bc43dc87b713fa075c18d83cd112a198c78c8435042e1f761fe8e97062117ce38e95f506b61ed45458ac714922bacaef83ff14f232dc93580c916d224e47338c790c56512a2b5c00f00661c74136880b1b5657dc3ee891b0ad61ed44a1456b8e3a09b448d80332be2202cafb92ab1aba2e84578856b1cc6361431583b50b26165c9469241271a03a447386648ad70d9c08285cd17421edc3dc8a550e3a27dc4fe892119ea22546b485f31cc223ac6018355221615ac60a47dd8066202c38e826d2be21f744ec897d8e7a39823eec033101657dc3ee8ba1128732dc57547dd8e3a09b4a5180332bea57c40078dab101609544a187b90f6e1dfc6ae8a970fba03cc57883fd13fa075c18d83cd010e2254331890f086a085c188497792922e0247ad2cd0bfe21dc41192cd0716))) (q (q (ReplayFast.packedGroup 6 0x19048db4cf781c61662677c01f0279311616b819500ed264e110822b00ee056ca44485d8ab211bc26947e5a06e1e649f987131f8e11bc2328099015a04f22a0c54110ba217c3bb4541901244aa277c38904da31140778cef20e50e365d387150e26081c23584730f7218ac5be928d036e046c0fac22500ed04f63ba87790a8213ba09bc8770abe264c09b80750a323e0209bc993026e07d430488771046157c1c68fed0dba04f40ee81df0a7237ac00a84471a1a328423c438d932604dc304887703ea33cc2af800f100e2024405826d0ca619a403881df1f021b941c687911a0e499c29d87de871b01c47c0847920820e3400f853701323c3c0d08514871b19b455c86a5012a3bbc933838d0f661f925fcc0750a363e024c9cbf910ee157c304882303ea134c09e86e50a8619b4373813719e6201c404880b04da3ccc0938ab90d4a007c04a81c703823ecc93387b30fbe1f9467b879523491f965fd89931ae104de0fa860910ee208c2af87e50b3204dc26947e590ee202c40481f50c12208c2af880708c611b46818deb026e04f469492590dca1f94683c099012a1a923f2d2670a7613bc69987df0fca0b243bc4d03921602642a2926683eb21dc30481f51ee933de2af88771a1a14543fe4ca5889e20449544c4181324bba081ce911882040a637c403039a49aa561ca87158629141ff88e698131f143ba4bd981ca031a5e2c6fd102a3d0439d809d17352b3656690450c4a189c29f8014959b058c604443d87a610f488f4a1386e20c3420087bd14252b2606d80092c09279624385d11e912766a7183a509ca1e543248627283e046a49fc93f10433a2c1f18820927f20d464180f107ca463a41ac71308e65362410ce8b045e0d2c745822f0cbe320c2c887188cb319644108e8b0c9620d41178d750e3120866708d791905205e3a18af28d432bcc4108b1f1e8a208458f8ad9159a2bcc58a803316461a2c65b8b170d42249c4f58749111e1d3458c8b1106be2c3a350cad9020a2c7c2e980331646205c3d987ef157a0d5c40182390d42277c63e88fd9d8a16ba410c809104209b458a482195e62c6c410873f1631208658d885f1ee1205e42287ef1096281465486a195b2223c588874916322ee43a6955b250e2c3a345c811162517ce1248ca48b770c1c9a344a5978a2b8a20dc8770bfe208a0bdc825094a51fc2dd88210aa6106c765817b127e3ba440589d91e9516ee4128553094a3b3ca3f441b904a1294a3f880b104a1294a3f8807083621dc77b8bd9196e3bd220dc825094a51fc49f8ee9100e2f6408e85530efa202c20d8ef5196e3bda20dc55f0c121ff441190430835129641280ab1a490c1621a830b0ff108d61c285f28157154c90f8369104202ac4ef8c59238e279c4d989e1115e154c9558cf71e461cec5c68abf256e1e1c4aa8eaf17a2100c11a88a11df6443c47e852b297232ca11ac93f1dd23c8c67b88210e762e343c38a83157e02ac4ef8c59238e278463c8eaf29923bdc2af866d104a0f446eb882d1dd618ac2fe86df17aa31bc78e94be83c300b47ac40ab8aa6487c0558eeb1772223c76588210aa64aac67b873b15062afc0f083851d363f142ba8a7883c302ac49f8ee91dd62ee42eb8ef70abe16fc4478ecb009e134c2e28ef51e0a125c23c807500e6154c08781e1028e424c11a41e181563bac5dc85c50b763bd2087c4970936013c2df810f028e052407081dd043e341c35040ab927e3ba42a9921f015620641ad838106ea3b2c74d86051a0502ae40b855310421cec95b8abf171a1d0c90f8845102a20940558879152a1e1c422893f1dd220842a98cf71e461df41ff8d730e6a282c5f48895121207845ff830b0d9610cc91d8e9a83c324fc774877d05be0c54182831115921b2c1c28e9a8157205c2df88210e762e342a9921f108a24fc774877d0abe3c7476585d31dea3d443b283ff1ae6282c44a80ab02d61a3c3fb830b062e10cc8fc8d508157208439d8b8d1ae6280c63c893f1dd216fc2af8ecb0ba63bd442281e11e62107400a868b13ca1b7c25280ab0c5651f49ac4f3199ee208439d8abf1e462e343c38553256e205c1ff873517d224246b98a0b112a1d0c90f88450efa0b7c18a83110fee10b47ab8301076a08f47984f518d4e15bc7a847d9892e1f6278ec93f1dd21a9c2b7804f1e3a3d4696e8b8d0f0e154c95b8abf19ee3c8c1ff8e0d0e6a1bea78ec0ef070a553c92c4d039e3a013c07792132a9e45448fc93e4927f154c41284ab127e340ca3f4ebd8806478a71ace35105924fe49f88210aa620945ea803317b21d1475e88f51dee32dc765873d02f53d2e39f8ebc927f202c77a48f1a3f2463242bc55f0ff920864108553904a01fc404947e80ff20946928f511dee20941b4877d07fe01fc4368bb910ae3ba42af85531d96204477a85c51dd61cd43d987f70616461449d89371242316467e85a317aa2984a468e9a8e6b0f444258e0d141605f449f455387fe0da403f886d11e101fe1ff836900fe28145058ca9112a215c77485530e6a23c656a8f4a8e6b02047a88ef70abe33dc1b494df1e4647545f488e30efa3b2c0ec843324d60c2c1868e9b0fee3af41c28f050e6a2b2242bcf531771154e7b4819d1c1e33dc1ff836900fe282c44a94df1e4647545f488e3114223c450289211ea23bdc38e877d0abe) (ReplayFast.packedGroup 6 0x5441ae83c082a331e463583c3105a141c05b82c500521f6c495831d111210fc46c8150873f02dc495948f03de02fa175cc79024231ac1e1882d0a0e02dc16280290fb624ac18e8a8f07f2523c67381ef02ee22a444488a1138a262417589411f9202fc12a8d7885d70b1438287590f1906a605b802918f231ac1e1882d0a0e0b143ed88a112060c741968941000e3f248714151928202fc00481ef02a20e6205fc0b718f231ac16283c3105a141c3ed80291152241445288ef11122364495831d0436361417580bf029e02040d48c3686ef0f0418e87db016e00a463c83c3105a31ac283843f12820b14353891317e60cda065c0b718f231ac16283c3105a141c01487db12260c745368379066e0f048b58bf3073d02de489831d07860cec01387db125631e4635882d0a0e060406586fd016e0ddc444916b11b225043ac84ae873f31e4635892b063a25042048759291d0dde18e8c791206048449590d306ee244c1e18a6a86ef10245d240b78196244c18e83c3067631e441681810c5631ac283877d0192373c09087db12560e542bc80b7081a0acc3c382bb21a60e7c0d4814d029e235c46988bd130a036c31d811d06f60ddc3538b9d16b62de45838c15211a1c5466986250442185c2dc80c6881b02dc2bc81810a0e009c44488bf1591032e489831d07860cec63c882d0302009c6e780cb0af202dc2068ac986c2036a206cc79078620b4635850712061f6c495831d117222fc469888922260aec8698b9302a30e7c206814e8197244c18e83c3067631e4416818118d6141c0138dcf02421f6c4a0815106f6032c5478b8f22ba54120a8c31d18f231ac0bd875312260f0c19d8dcf02420cb40a89357171d054663c83c3105a06046358507004e1f6c495831d2226444444488a911b222fc4828ac905d631e45db83c3105a31ac495831d0af2033c4a0814f0352523c6738d2702a130de877948e97e715e437d4bc9951e29345e44903920600cc090891318f231ac3be8b7317e62de2481c0330242244c63c8d7516f110fe16292651205048661b8809024200cc1a6891307860c74136843f0242181c57885ff171215bc63a8d1c986f04846a644af87320e7c0d48ff68887081c61d42e386c258647954121925631e45e783f90efa523c1418c370dfa05ec090880908860fe44958c79179e30dc37e817b189a0c742578d430c561df4a4782831012244c33683f907860c7419687751e561db45058689112a0b8c21fc43f0b2d0b8e1ca86030c0e0b8a626c31d18f2350c5e7877d12560fe4a478283186e1bf40bd862b12260f0c3ba87790f923f1c2cd843f81920d7419b42e3a57a1cf421f4121922631e41e1831d0ade04846a082e3181209b2171c91305c62dc47148ae2986f31e46a1892b07f2339c0bb8bcf0a0e1df418e90d30fb6244c1ae8c4d186e22a410389c50f1a1d4c38a817a9af331e46a1892b07f2339c0bb8bcf0a0e0014353863a9a4f02040a747db9aba1f6c5578d271596028c0508c7907860fe46a184310c5624dc62c8d79019228aa6bcce671566331c55d8d29156d349e02d805700f601f402c80791a4e43dc4898c791aeb31ac1b1870b186d349e4898c7918d61df45f9c36317e532263a08aa097e73edc61b47db98f2349c2b78ab70fb64b3456547db92260f0c18e87db0af24e7a3edc7db063a0f0c4898bf3019e4e7a5f9c31d128231e4635807b00f2015c4958bf311ae24040a7815127052fce18e894100b2244c1e188ef120629ae1b18dce92071c1487647db98f23574635807b00f2015c495891307860c741bc8409066e523c67380cf0af2053c4a088d9120605423d7c03314f519a603a80710cd10d3696688090c9a0d3401992150c82049c2e6c033001e15043018b89062e2e9c4058b6f0a922bc42e6810506ce31d40eb8b3926a62c8c6e883f122663e842cc846302360874a0882810472011c6c48e5e869b00cc1a692e48d63246c029954e824f15041c38126869b00cc3588b9b069a2e9c3258bf30ca23224136822b10d62e921a6c0330d622e6c1a6862b0fb62e943d78b23180e4cfc90a8b8916be407c4f08c791aea323c43547db80661504390826c8f5f00cc19688250d620d3431587af16be09b45d28de9171200cc3588b9b0fb621ae3a18b0a8f5f00cc3588b9b242a29ac390940c8d6300cc1a6862b10122e946bc8b890f5e2e9c3588b231bd20c6c1e68b5f0c9a21ac6154de996462e9c7eb901e9af300cc3208b5f10122e9499f834d0c5600ccb1c844f194b2b1c72346b180662e943588b89069a18ac5d38c07242a2d7c80f89e118c231e46ba8ca50e251ebe5f987af2c7135d63be88289ae3046c1d84721a42a19343904c898f5e320c38d434d806632241a68ba5194220246ea434d80660d349784c8980660d34591851b0e2a08ac90a92cd19122e9228dc54116160de45d2434d86b6146c1a6822f17e635c46ba80651bd10d368f9834c8a37065c6bc822f00ee146c6f44d7986b647cc1a24d759ae246ac03292090e2935c61ad8346991300cc19692f0939f30cc1a2834b06b6032464488188f5f2fcc0198645139e3a4c2a089cf25fe2fcc1ef87af0e2a0b2c1d88033174a273c5858bf30f5e27d408d84651ac134ceab780c69327264c38a4d3186d61a7c3104d25904244ea686c199032a34c427680c69a07)) (q (ReplayFast.packedGroup 6 0x17449f28a6717be31b46e345d184da106c1ad8d29019200ec01b8039007a297c35f8a6f0ba246cc09588031cb6232235fc87704da190469485ff0abe3fb40c7911c8b6700cc54b8a7f0d7e00cc54b8a7f0ce200e401e85b310062a5c01d803919fa0ffc9ff46f7902229dc2e285cb14e64a1c53f4681864a1c9a32bc5fd23f20d342cb86e700ee03b48ee434f80ae31f4878810718b22fbc42682f3069e41422e6c15b018d138e98b8b3d0bb62d3a0afceb7162d0556153829f02be055427180768a8302544f14525801e2de21bcc32917a22814501892102423142132c717088e30a2051c6371ed50286082835506ae200c0d88dc4804b015c01290db0099027e02b8025006e2faa02bc0571596028c55b826d014217fc04f40a19aba09941bc8ab3196e2aea04fc0571596201c569809f153e106c1c380a084cb028c02b8acb1536149413240a181422a8a292c0a300ae2b2c04f8a9f156e1cac5518d5d0c0e02862928acf079a02841ae83ff0a8216e68058e348a83149456783cd06ba421465d8dc68a4b015c0078aca86f3015c4058aca8147015c2e6407d86ba374203dc7b30fc6287c373866d0b7e315c42440798bd6218a02dc8210b3611cc619834a80b303ec46840579aba028c553837900f201ec02c807d00ae016c55083690812537c49d89371242316473c872317a10de60518aa7101a2b4c204881115660da4a6f8541127624dc4908c591f2a168c79540a380fa01ec03c805b00ae01641bc85b91542150405080a306d2149449d84328a4b14942df809f153e0da405089150e762afc8f48aaf0bae177c55d8a9b1d1254f45678aa3079a371c2be8e348b732044559880d15a60de41b4809f153e02842a085cb0ba6171455d8a9b155e3a240528acf154649ac6e889370b464092292caab0a4a15061b48d4529bd149603e807b00f2016c02b80590b9e2acc4088c88893f056403b437987fe35721b6c60124b203b452b40a581de38541149258813f01e403d805900fa015c02d80a51542027c3a18aca813f0d9404f426584da2ada04fc09f29be0ffc4038ad2813f01e403d805900fa015c02d80a51542028c04f893b126e23e462c873f157e201c569836d040e08fc132436d80f201ec02c807d00ae016c0528aa1190235cc89341a988c6164a052c05900fa016c03d805700f2195c2e690890352081c051809f06f226744048acb101a20445698ab306da029455d9287155e467c4f389df1122316413282390e721ecc707884910962f4433683f1154e2adc0b18e82814b028405285cb0ce2149435d4379893e2acc24c849d08fa06a42a0899d09e22024406873115962b4c1b6837918062abca24928714ea4ecc292ccbd10310de63368671156e2aec310855f267e0b4403541a990122b2c3a48abf10122b2c2928aa306f21a045678c2b0e2a1c5c3be874d155611c455785b913c231e43ed8aa7105620a41da862b03522ada2dcd19f0b711a064048acb00b201f402d807b00ae01e47c787048a4b1734292837f0d022062292c36d0dee14942dc47058e9243da37bc0a30e921d3455f8aab0e2a26743be87a3264a2b3c6bf8aa68a832024565837f0a822afc3c8874d155620446698ab3155e467c340c9eb1aba22541ff94de8caf43dc2a0c8090a8117b63c88c088b9b202456545b990222aca26dd03709b63a4c3cc871327e61f9428593151d16536226dc4db295915ae28687788a831d2456545258ba6171455780ef1535146e9c994a6895f080438a440d8a4a1ada1e0cb890bae2d7a1cfcb93071b032c5e28ba486ef21ac5cd4361853e0ec21a6c5fd19610bae03b91f9195d06a60ae8acc8197032c3bb41278e261c5423982210456195c03b40cb8196049c20d40cb8eee1504065800f174e06a4175880910162e6c2a48b4d06662c8c1e6835d06362df41a685930b2e4ff4064873d235e2e4c3be838c86670e2c0779073237e246c2cc8bfd1a5d0bae0d485410196003c5d38b8915e20bac404838710162df45b7856b18ea198ca848b3885d7032c0d48b7d069a55820d4cb7d0a82032c5c4834d0b2e03240d48b3927a21394276821115e2075c5158b2301e201dc40483870b9a1ac2108c00f123606dc07183e91dda01dc18b95008353032c1a6859703522bc40db8eed283e00bc8bc80e3133e0a9c0b191d9076506a61a680cb0b2e03242a0800f174e2e241b3880b16de35f446589131b8e2c8c078935313b2539c4309296819720243bb86070352032c59141a98eee180c2b58b7c81972e6c57885bf17122954569856f0bda180c68e8b4d0196265c49b8911119206a461d800f174d06a6578836117120cb42a08255152e2b4c0eb8d7d1af629641998681086a0fec3ee4151921e0c42065c487020a0d845ed8c7d1cbe3a3c88589e51e0656c205fcca10f4e4f52001c0291152271445082091f92033c4a08003042102de090832d1206032c5d280bf000e1a9c48983c3063a146c19b80b7161608247e88a6d152e00a43ed8c7918d620b42838181111245ac4c481a90c761bdca4840bf82a2095405b80290fb624ac63c83c3063a31ac41682c50a0e222421f88d912820e7c05f800903de54ba0a8c903019604845d2891318f20f0c196882d25e20f02065c15105d631e41e1882d12260cb4b3a8f5f000a032c1bb415198f20f0c416891304aa) (ReplayFast.packedGroup 6 0x2a34a3c80ed103652543f9866d0efa4eb41de8aa48e571e5c5008775200e53ca1d3c80b101202247d291f514d24a5c0ae8627159a06543b5438b90121cac1c583a717011cae405880920722d9a1c5c00f10121b1402b8031100e032c33888092556202c044817b1ce6095467e8a05140626a463c87dd0fb61cac1c58dbf105220ac194862b0c6a18cc1da92dd0b26113c089870f1a62081c01482c3013222844f1955504f20c5c15581eb04323654a5d47e399ea27946d947dd8c0e1f6e65b8dfc8ef73e84566447b87e221320dfc7790ef63bb40df847b0ed91dae2cd85970c0634823acc01f2105187e4c9822b044226bc30f807701ce031a28dc80705ae08f209ec80b101204f43ba87af0eda146c4fa876a82d720240b5876c8eaf328441946d7900e278c96a83aa8ca738a409b453b819636e45fd83290a762bcc0908ff88a773ae458d901317a101a643b8f7502d6202c40386530a761a9403446538dae064c5fc875700ed01a643b8f7502d6208c007853b0dca00543f183010e261c54329866900d234d2329c207100e032c315877723f20b5c11e83290b662c243a28b988b670d6c5138b1482d7183443b880b001e201c3d9809702d607742d986530dca1b843f187af0eb2320438989ef1f8e1de23d7c64101111d660078807019621dc370862b082e1d643bb44c380ae00c451a8b1315f6130c5b6477780ae00c45878b4b145a130c57b441780ae00c458c8efd14822c0420b8b908eb31cf4368cb1b16062b0c5cc46539026183402a81dd019619b434481c7038a07040a18c2d17f60ca44298a05122a2484a2086530f2239aa329d2e90e7a562a2d9c87719e50a1e4ee882883cb0794315821f044e07fc100801f243e20343ac8f4100fe20a44f88c5910223d7467e41e5843e089c40a81e50abe091a0f2c227043e07941434247a8ea091a2b5c7471695079600f820104464cfc10f82270c5647e469685b303ca1b4432984c90eee1f842b58cee8eef4cfc3bd966b0ee91d6690d87c51c9d194ea148f0116f6154c5bc882913ee32a45a88e4b1f0e2dca0f2c01f23f234b431587590cda1ddc0f2933f23f22fe47c080770ca61ec40c68cc08eef4cfc7808bf91f02341c3d887c524cd07965d481e513e220a43be8f808eb34cfc7c0862b0efa3b040c986e51a2a16fc54c81db1bc916ce111933f0402007c43787590f8e1dd472785b31dda019489695928eb321bc1118227043e34dc7c047318c162ac2393d1f922811c161918b348def4e945cd45d1974a2cd45cb8b8f0dd24eda0f2cc5917b607922d9c77b0a7e393a2d8cb351652300c59342b9898e2cc2136c99d04650516070956f028905d602b803112560c8c5e88f2b08123e5420784110a623dcc04380bd017224144a08e9507420ae4836407d9f762bfa01ecdf3082100ee1cc83a102ea1aaa01cc1c70d4900de3158ce0806300f45478031007600e46ef83ff0ba100c601e8a8f006200dc543892713d62ee43a48a830e9a1bdc537403194c600c452f803d151e0da401b8a87007600e453d8033152e0ffc6ef892713d62b5413640318ba200c453f803d151e00ec01c83ff1bbe24845028037150e33fc1364031806201f40528a6680fb00dc54387af152e204401e8a8f06d22f7c49389eb17b600c453b8f1b14fe01f453d8a9310ea4a2a221c60110d2268432a91d31916164c5fe8dd907cd0dbe3478e0e80630dbc0188a7286df00dc5438a73007a2a3c4088a77233e00f4398426d902229da018c037150e277c63e8811007a2a3c53b85c5006101f602b83ff122224dc4f8803b007228348ed8d43179e0c6c1ae83cd00fa24940be91d50a0e0cdc4a286fb0afa00c201ec03710122a1a01bc5b1151e17442218a5f06de16cc53f87050e762a0c01d803d0e8229bc01b8a8b196626cc5038d72806f09b453b85f10f2247a46478a7314ce177c01b4443888629fc1b485b3807600e45fb803d00761cec5418923124e26cc4f58cb310322a2c3a085d70f2229bc6698a728887110c38e803b007200f42d987410e861cec5378a631506013c39383ff06ae248c49089b3140a32cc54587911c5e1fca393c35b06c63ddc53345b38abe16ca01bc37b007600dc01c803d0e76354c54189e713d226cc65a8cb302562a2c06a879114e6334c2d944438b622a3c39d8a830e4e29cc2d88a8f0886299c01d80390e861ebc5318a9707fe377c49389eb111e54f452f47278b622a3c1368a77007600e4398873b15061c9c4ef8bdb1bbe0ffc4078a968e630da454747278b622a3c40c87410b7e1c9a221c4430ba11c9e8f48a6e88871c9c53f803d007616c454783750e762a0c5ef891f1246244c4d98cb315161e4443a871508862a4a393c03d007616c454783750e762a0c42286a710f22f7c18d891f1246249c48989b313d632cc80f8a8b14f629cc3258eaa8e0b1d0c53145d18f5e2a5a2d8d06904db09b453d435fa11e08ac745426d84da2a3c1af8a7f0b9600cc54b803d007219c42d8894513d21cec541803b130226cc6598a8b0f221d0c5318c8f1a26299a2d9c74114dd0d7e1368a8f00662a5c2cf803b007200f41af8a730b8a158c01891a70e861cec4c08a63150626cc6598a8b0f22323c2d9435f84da2a3c3a08a6f06be1cec54145b386ea299a136c71d0b6609b469480c90c82003c20d8a9306b6)))) (q (q (q (ReplayFast.packedGroup 6 0x15c018903087db015c0188f84874f015c37d438b8062015c7b343798062015c7b942ad80622212128c03110fd08de0188882844b00c45f242118062015c5e341bf8062015c458416b80ae00c4456413d8062015c44541278062015c45340878062015c043411980ae2222079c0571151018e02b80628117015c452408980ae2fa2041c057114100be0188f78803b015c01888a2802f202c4048089100e005c3d78d292c1e17fc00e928d27fa058c017808305b60b6416783ab011641fc06192930409022eb0788f50b5a504408d84631ce500be40588090112005cb0787af003a4a342ff8d29005e23d409b8e72805f062483f8a5713ea030a00ec0171016202404485ff2c1e1ebc00e879120fe11cc64081270cd627bc09e401d9016202404485ff003a38a420d86bf070e297200ec80b101202242ff960f003a06dc329816b1891007640588090112583c3d793cd121617fc0288deb14ba34843b2836b0eda3cea00bc8091016005c044885f003a12a4404880b002e03cc044885f09de00740178ae715d21cfc56b402f9012202c40380cb0112005c42f801d196e597200ec80b1012022400b8603003a00bc079808b070e208c08c8dd5242a56bc7769353271a08a41f682cd06921f9c5f185911a15046640588090112005c30180f3100e007401780cb09de217c2c9859708c603c404780771dda0a741d2924120064e641948bfb076a1ecc11c832317a230fc5028a03124225cc495835907360534312866d06ce2b845738ae90dd21cbc2d393b68117192ca6c808b00cd03ce00788091016201c044801701e604642a48865294600c402b88070196202c0df8a3d16c60bbc57241bf80ae00c41e6880701960ffc301885f0ade202c40481bf146a2b8453c81d70b7106fe02b8031079a0ffc18d8cff0ce232dc5028a03154a28745738ae9122a248463c87890f161ca47718943114104660658b13162e152465b8ad881e7202c404808901e6485400e88070c96001c194829f1baa18ac0658eed23ea06fc8bc8be30f661db411e86190c3a09440de83b528ba46a4a0883f1018e038c706886481e7202c4048089002e180c2cb801d10be201c007800706520e9c3b6816323b230b2017c649195d007600b8809005e202c044885f003a05ec3018663100e032c08c862b04220e1c9c683b5105e27c462c8cfd0db603cc956421182f62fd467e92ad254a587467f94028233202c40480890c06198c03a85930b2e4a3423193fd018646ac14d82230dad00be40588090112005c42f801d0c06198c0078807019600bc2a48007046e0464108862b0716164a108c17b1052130c4f88c5919fa4ab4338961c8233202c40480890c06201c04c85550342094428a912902321324231811b05363844a0841198aaa12542a2811b0fee0b64a08402f90162024044801710be00740bd8603100e032c01789f118b233f495692a50e7e0ffc42580a701e703cc4a4402f905220ac31583b527d61dec2cb401d802e003c40588090112217c4038b9917221cfc584854910c9005e10880170f4e084438982ad002e084438a822b00aa0894168822f00ea00bc4058809011211ac2c5859106f2031cb2d881d094e3cd400e8118894f202c7c4942a86f3202c4048089042211ac00b871504560894117880702363c52156c01704221c5411282d1005e202c40480890e264a3423580c30b2e206c4274017805e084440588090112485400b87150e264a34239846b00ee19940ad85970442206c3e94017842200bc1bc880b1012022490a800f0efa005c946847308d61c4404180770c0e056c0ae82ad0717374c69842ad900e032c19484091b720534405880901320ab41028865294608e493c95f5187d005e3be8211005e0de440588090112485400788070196166c2c980c90c0e39f47d0866d1e4a189c8a580150a1e13c40e3801f23260ca45fd93ad27c2528c9f58a0b0706225400b437990162024044921506f20e2c313928d0a1e53921c5c80b1012022490a8083103e3c7c1c594790b36488c0618d311e6e18821c5c4730e2241621bcc80b1012022438a82270e264a34235815b106500be108880b101202243c8871506f24854a0f802f1a62139403b838b01e2089c2e6815b135e52221c5c80b10120224108879106f248540178d3109ca507c38a861f00ee201c1188f1529ce0574754940886f308443c88715100e08ac11782cb044a0b5c5f18d711e29084640588090112201c1c585370f92129c1bc80750f2e15841088d3126aa1de49be832927e6555416682c90d62015400384b10696417c507808e8d631ff440e827884230e2c29b876d0f66003c40380cb10121dc4108816307660ec41f881c7076a18943158e0d0d8908461c585370ee2348427687c906f201d42b087970f961ecc007880b1012022440380cb065210245e88a0318f21cac2c985990c561ac4003821127da4eb2358c80b101202240478223040a09441c386b08e57201c40d881f0ffa0c5c16882d3068a001a1bcc38b0a6e1db43d9800f101620240448807019648541b584e51a421dc43b58077278651e407692990cda0ca41bc8f2b16262c3c58d87e3140914de1c5880b101202241d3872b242a1f6c69886210ee62fb43ac85368fb70e2c3959297101620240449215100e032c1d383290812003c8038d210ed6) (ReplayFast.packedGroup 6 0x165a2c8cf89018d163699895228a9f19743d4846d29b514ee3368db516f114960778385045a0d2228dcf812cb62a142b0441788e6105a0a8c08702a1143e0389492895f198438c44a596fe2b9c54a8dcc894710cc15f85ac882f1e9438d40bd86c60c6c3df87c113ee27c44908ca918b220648548a170e461c7c2e581bf1cbe23ac46280bd02150dae57485d316cd09f657385d316c909d68d5904484a7153c123420383060e9a0e2d2af018b2c846878b6d174e2e1c4268c5b1e3501fe0bd8828802f058c06286250c96105ca448033225201fc14f854105ae01941da83f10c56005c3ba87b3038a08143998e651c1a4e445d141c580fe058c0629489053e189401991290a8201943ba87b3002e192c20b83d905a60b5c1da81c307e218ac04a80c70b1a07144088cc904a637d45d48e0d225507160198c091025031603f81c7038a519c252836a80ff005c04b80c5038e519c1b584f100e6058c1d982750402080c141928d1dde1a6433680330b36164c2df807f0f6609f46c58605094636c213ec033076a105c6818163192603bc40988650aa620ac4fb89f1195231645dc8ba52916213203fc0331a06058c94685930b7e166c34c836b09aa0ed40e3866d082e12bc13e8c9301de204c432836900fe27ca13ec03302c64a342c9859b06d6135433684171b1604ec302813904fa091c257cba5173a135c9738848891b2e8c6c28b8e882f058c04b8417091a44a41d9921529120dac0e284a509e209d428784ae894b058c1d6912909ca50246868076891b12343c88be3283e0a7c90a448d803e105c0b192ce8837007c04a921505560dac2cd916709c248dc0ca83ee882f058c0e39489082e58e40b181c72912070c994846b0f2227d4063441782c6071c31294890b2258e21c4c11b0c4d0e1e017884c847b08f43ba43338e0a23a217fd0fb018d052e3c38785010502366fc92a680ab005404682ff19b1006e0ea81d1188e020a007c017001e2dec00d801716e2015440380cb19fe280c63c838902960e1c3038807002e032c51c8b151a86402c3f1414b870e181c007801b002e46fc89880ef066606642cc814b08da199a1c4c8070196015467f8a0318f2281472a83870036003c00b88bb105a350c1da8b1516a20e242e09525068d0e1e00d880700aa005c1c3801715c50e1e6db8b7086db472c3ba434f820e08dc0df423196ea352c59f41bd9a122d8a090ce0516cd01a61e5943e8037005c40a8525100e032c00b83ff14720d3c00d880b00d22ae45bd813702422c5209bc35d0cd6248439441218c1221dc09b83871045011611280828037005c4048b75002e006c32986d08037006c00b804516e5006e5608055003601a400b8807019604845bd81bd15c6097458a41bd94622b7c1778b1082432b0402a801b002e01a440388731d320ed45a880cb07fe129458a40559016005c5b0401b9c52183400d8389091900e60b58082803720247398877001e01543068069002e201c405880910460d6c00d8c291856320438a84370efa00e45fd81212bd900e60ef800f0c1a01a400b8807101606f40a181971aca47840d08038837b007c40588b5012a3b940de4121962a0c6c065832927d6048448f8a03193a46bc9dc80270f5e2dd200dc60d10ee208c1ad8017001e01a440489ef04621df43d2801b188a032476383b11b7257b49f591af162908c643b80690e260db41688f810462157400f8474803727bc103860d10ee208c0078055002e202c4048ca10f4e077c1188143003607140de86e1065218ac2d995ec86db21dc66889ef0c1a208c1ad800f00d2201c40487130fea11d43d9801f0462146c29d95ec80d3005c40485ff10ee105c42f841b0d0238a405f836d0e261c544fa846b05a2038c3fa80690b2d1a06434841b882e17fc3b28756882f005c4048b75082e106c34046d1802e2bf220dc38708351a0600b8afd026e1cfc8ab46538e8a2cfa20bc807001e032c40486810c5621a47148653082e1ddc36880170e8a2bf2434c6810c56201c00b80cb1016003c58a8bd31ca62dea340c8070196005c2ff85970192003c5bd8a390d01218e51a8b6d0fc62c4a340c7e316290d3e404801716e900c6018868080af00c41a740038062015c001486180ae2f2221fc057087d213e02b916a905f00c402b89da903f00c402b909a903b015c0188eb29037015c01888e6850b00c402b82848f6f015c01887b68ffb00c402b8e62890300c402b84808fcb00c402b8896807f015c018803e827f00c402b813e8d0f00c402b86868fc700c402b8a788fbb00c402b89b483ef015c0fb42ef80ae00c417741718062015c0b8408580ae021210cc057043107f6018805703f91f6e018805720911d4602b87508fa700c46ca47c98062015ca48400d806200323d7c05720390e8e01883a28ef7015c0188fc48e5300c402b87288ed700c402b8c8c8eb300c4942472f80ae00c4a6b472b8062015c50d46fb8062015ca7446d78062457a0e7c031039d1b1602b803119d5012e018805700951afe02b803129911ac602b80311a7d19ae02b803121a9198e01880571c2d187e02b906a8b73015c90e45ad80ae24ca2d3c03122e9082e01880570415162e02b80312241152602b8ab48a6f015c88745158062412a277c0311f91130e02b8fd28963015c0188bac895300c402b88de894f)) (q (ReplayFast.packedGroup 6 0xdd456388190a0a41344f04259801e2de43c4845b0c6e20a44fb8e550e762dd44088b610b8a4a220f8c81116c106c60848353036243aa0edc81913be325c74b803882570c6c40c89df17b6316420789e1122631e44a0843d176e0d541a9812b15c23a5c8d3853721d504ae40c89e9196a2784489831b01aa355c6a4812b04b207c20e7cb5d1ab62d6a0c4ccd30f2221a46568471176a47a430286030b7e4a1c7048717040e58e4669877d09561e8c6508873101a076c20d8f5d03120eb40e782af05c506260c6818912390abe1578b792aa2217a20dccd30f46203494391e90c0621a4650887302de11c45da8cad04aa18142df8e090e2e081cb1c877d09561c84a88891d0cda3c9406480e70556128420d81cf05c6304c6dc8883105620a4635938b078a18cc58f8b1315b20094aa8810505f90b8e5908b6d15de2e9c08282e283b7334c3d1880d194217ec4348cad08e22ed48f486050c0616fc9438e092c721c5c3be83f103b624740738499089a107c78884f3038e544220fc41f09d221fa0edc62b0c9a3d740ed880b1052220e4fb89f112423164426926c90e70654032891c90d347a430286030b7e4a1c70484710e2e081c669877d09561e8c2fd8ca10f2221a41138201101a21cc43fc87f0b360194896487f9f4231141d848778cda3d7490a951090e7001c97f93d3039d21a6669879119421e8c8f486050c0616fc9438e090efa11c47d980f128f2166c3158065031a0d1c1ad880d224a2de4ace89f710522db4577810516da2e1c5d381b9166d073e59a8b39161a2cdc5998b2915b62cb451481ce90bf2de400b881913e627841da8c7907562a22421c7c50fed208e027827b2186092400a80e30ca5117e22f8d3c902b165c2c980ed08e64c0a405cba31bb62bba404c4731a49201e7e695c688bf48c4917400b8f463e3c1178ea48003002c000845e87f720a44168dd7058e1414427424384860fec1a847f994722d4431b808883f727ac44a89df17b60ff40fd842e834710b40d1843489272d4431c863718f228e44a0843f105507c631c8637122631842c28339066e1c1c0f883d30926022a3f3c74716e51a6e4f5889513be31644f08c790096020c044884b103a238c34d47bf901a2df23d7c36907fe1acc8bf8cfc8d6728145058ca9112a2064359842e8eef021c4874733a3f2421a0e7d0a906f627844f489f31df231e47738e1307a61ef43dd85c9039d1ae60758c2a8c1b0e9460245ff93d2384c4ef8c591cad108e2af88750c161b9c0e581df19721fe4421830b0845172e115908e8b9318cc35c459d87fe0a122aac23712c1153605883528a4f01d45e0445f8c1a117a289c44f1f2111260a783e991aa084207ec0fd07720eec3ed41e9831e07a217ec3531b0e04aa11ac23503b109e63318082849f149c0b594d4846b049c47241b98b923e520a1c2fd049d044e2248712808b033c06b804480cf555413c4017802e20540a185cb1756019c0898235194206e211ac64d16e105a632e8e8b0c9648dc0b490468227005c40a81430b962ec45d5874919a62dfa033c067102a29d45d580ed002e050c2e58bb10e924c345bf4067902a005c0a185cb17562ec42df82350b39005e00b81430b9616fc5d8881517562bfc2aa8a75009e019c2ce80ed00ee02a62ad84d280cf205453a8bab002e2ec4236807701da16fc2aa8596802f050c2e58aff16e201d42aa881514ea2ec40278bab0b7e02a400b85391e25005e2df8bb1102a2eac53a855500ea02a403385131a6213b418b87970b2e038ca809503002e0fa2054d087015234c42788dd308961532054c04f015214e4089862080cf16fc5d88815175615548438a75009e17fc9b7806708c6038c39981131a6214e4310473380e22f5c14e9003107656bc60487e7237917fe0a185cb16e1155640a81430b962eac2aa85ff0c962dc22ffc1430c5620542898a71265617fc0198d43214627c41ff8e5318b2261a2f9c73b1701155640a81430b962eac90a8b708a27050c2e5881514ea2eac5d885bf0a262bfc0dac04f070a06d4a9a4513902a29d45d585bf177a050c2e5881517622eac11ac47103731d245bf4143902a29d45d58bb10b7e050c53891bf01de16642388b651f0e06de0278385036b3ac411a4143a3d22d947c38513028603240db4143a3d22d940a1873b16cd050e2cb8143242a2d820a1c04f08c647a41968555062e09ec10382d90596087490885f30f661f347078b6f1f120ffc0a1884b037206d450283af122a358c59445f38fee12e439c455588c6092c124804f09a200547c48143036a031a0dbc73316ce013c231846d036e01dc2aa85970be6038a2aac46d036e01dc8f484630eee4d7c5b044d1893a15542684777865a17fc019886316dd06de0db8b608e6747a423b4513a3d22d947c3804f0b262a342a684d30a2601dc39d8b67093217cc67b425f8e662df40078b7906fe20644f5889513be2f6c62c8403005a213421981af04be0d5a399c00f16f20dfc40c86a716fa277c62c8b610e661b148e38fce8e67003c5bc837f10321c668e68b7c8dc30f3c6f889f28da31cec5b94681801e3dea333c9ef28dd198604c80950d3d065e0cb897c8ca707747c48142822304446c7460d80c6253a304d5f716cd181e4ae808286bf41c403c8c8306bd17fe03a8d1a8b670e1493e45ad811e) (ReplayFast.packedGroup 6 0x31e444a84e9079a2c542a38b3f06aa2b8c4478b510da22bf42a9868f862a1df4221455396a2003c5bc88290c5641c429b4547801e2de43a08fce89d320ac216877d0616110e3fa86c90fed043619183bd1cf23d5c1cc82390219106eb398b1500de104e7448b2a8607110c55c4135826a003c5bc830310b6104c59f811f8abe39bc08f4413801e2de403d81350606216c3468b610fce003c5bc836908262cac17c8e9f167e173c3fa877d0f4625d45bd4303826a0c0c04c81c700f61a942748b7308361062274c00f16f21cec3a38b7524f62cfa20dc00f16f22df43368e8916f60da41f8884d140a32a440c8a0b112a245420d8b3f0e9a1d0457e82fb16e9106e0078b7907e22df43368135038e02643528e89109a280c63c8a0519522dec17c807b0abe3ed43fb86c30efa41c45e78b51162a223c1b7c35515c504d60e38691083901ee2a3873309d201ec57e800f16f21ecc3368849140a1d243a18ca916e62dd41b7825680f7003c5bc841b0f6619b43538a3900f62cac4248135140a280c5058ca918f222542a98b7b08921cd41de88fb1c9a10b43be91d50a0e0c2c1d38d6710ae2cfa2a9c07b165601bc1d4d673162901ee1ff807b0cda1ecc4288a051952154c3e28b7480f7106c33687b3001e2de41ff8851140a32a45058895140622bc63c891506d2151c5bb807b1d122dec40c82fb16e62f546c286eb0ec2383c1da828322c90bee0078b790e3a0da451c86fd050a2c54a9e8886850b0f34142831b142101ee0078b7906d221145ba87df05f60c040078b790f661cec3a08b73167e3a2442b8b7b0efa3284a3d8bcf0c562c5403d81870751154e0078b790e762dcc3e58f2104ad106e42c8b7d0f6619b4353800f16f228e44248a05140632a463c88af10ea2dec20d8b730e76533c5ba8e0f0f8a154c3478b7700fe20ac5b08c2709f2392c101441b801e2de443a8b7b0892206436182571e421f445ba87410e862cfc57e907116a2177c571835508362c52399c3071c711c8605b8ff889d32df43ea869089bf0c6c207449f8abe1fca0aac2a5053e055400a84df09d2127a372ce8916f51b460078b790e9a1d0c3a48b3f16ea06245b946738f120222301d67316f515b63688b748a9332142d6437f801e2de41bf838115fa029457144a18e822dd21fbc73b16e906d630281b484af003c5bc8b61089220648cf83f70b9e2d443d382568893003c1b48b7887ef003c5bc8b611032467c2df80170b9e2d443998b3e84af334c59f419f820e15220a8c3850ce501be1db831d072a003c5bc837500de2df409a817917a23cac64e8173085e10b4016881d05ce22e40938991033e27840a88913125619f419b84b1139607540eb856c833f003c5bc806f16fa0e5409a817917a20edc1ba8f2b193a05cc21682e7085e00b440c8721033e207c3a487430e9a467c5b98b75167e06245a84173876e0c7449d8939122a24ac19b839913960bb40d580b302e611220cfc00f16f201bc5be8395026a05e464e8f2b17a20edc1ba802d0e42067c49c842d103a0b9c4708907103e0c442e9805d03b1067e1db831d122624ac19b839913960494176817082f30edc18e8375140a280c5058915125622546b183370732272c21782bd085a09840bc82e1033e3ff2037c395001e2de4037866d07ee2dc4346869116c2180c18a811f901a3efc57e406f876e0c741ca800f16f20dd403783f30dca27844ef89eb02a207ec4898bdb112a358c19b8e79209e0af4216801104ae02c408f84a08dcb072c0078b7906ea20642df872116e221bc372855f167e202e3a085cf202d1c8635783f680df003c5bc806f127202dc5bd8867101a2dd439d874116e647ac59f4603801e2de41ba81511e3620645b885bf0b9e174c4378b3f15c6157c68b87fb0faa1a4485a801489e7462c5a842ad901a2dd20a8cb2b13c227ac44a89df17b6244c1db800f16f20dd418e82ad0c0620342798b7516e20fcc0fd82430e8619bc15e81510859196e48383108c07003c5bc837516560c741db89e112260cdc4f5889513be31644958b7d026a19ec216842f139605e42d380b3188513ce59589e1016e2dec43a89df17b6003c5bc8375101a196c5ba8b77209e1bc42d29528855b2cac4f080b716f6003c5bc8375063a0edc48983371ac627ac44a89df17b6316451c83f71e562dc45be88750cb62ddc2b48e79209e01bc63b81ed020e05e4ab482ad11c90fde59583f7001e2de459583b706ea167c2798819203e16fc2f08b51167e180c4888c591e561a1e4078b7c8c070c740078b79066e032486c853796e61cec7e744f3801e2de459583b706ea0c744f089df13d6244c5ed88951ac60cdc79383f31cf2413c15e842d077e095c00880b10943042c188890d118d0fde0078b790d4e0edc19683f306460da451c8b61002e3c6c1fb89e113be27ac4898bdb18fa22546b183371cf20af42168207212e08e40f6825700220c2c57e83110d0e37d4483871d0fa608c220dc00f16f228e440c85db167e20445ba8f050936106c5be841f905e24544908dc70aea1ca220dc55f10de1a347378d1503ba00521aac00f16f20d5457e804f10220e145ba8f770da10d560078fc284b3003c5bc8ed904b10b8e3a08b3e84b3003c5bc863704b2356c58a4259801e2de431b825910522dcc3be8c8f1f822bf2157c5c50c6e))) (q (q (ReplayFast.packedGroup 6 0x474224800f16f2000c5b8901f13c231e4414868115fa0e141e78a3907a21e24031896d011622f404189e91c26318441285d7089e116422a8b3f081a013c0e582e303d6002406c897b0bf2051424b84ce85c731e4414878909de1c0c3f28d4885ab003c5bc87bf07ed0ab607792ea84db4f0422e407b96fa01ec156425f90820ed4634407b80f62dec5be826d04bd09ce2aa84d884db0c6c378800f16f201bc5958375001e2de44078b6109e6219c22f425f80f62dec0378b2b16fa2ddc3e388670f26369c91b83e118423cea0f0c321046d01ee12f8b7d001e2de40018b71101a2dd403d8b7303c23c6c0c98b610bc2382459f41e196fa20345ba807b16e6097c0078b7913c231e45e7877d03c1097e412800f16f2000c5b88b511176095e2eb8d5a846308c433a8210846327844ef8c7918b2007442441e580062dc40078b790bc2005c8388b3e83c3334c17141a78f0e0f144f9419fa5022b8a0c9c00f16f2112440c4169819203bc6be8ae2826b197c0b441298892000c5b8800f16f22d8400b8c98823f003c40940cf9022005a055c67713be31645ed80a1881e1ac2042c1cd020204a2040c17b1b7d01ee007873b16f1000e0018b150c06000c58a807b07fe003c5bc8369010a02ac40c89eb112a277c5ed8c5913c231e42b786a71472375c4258cfd193a02841e780810b3e3a4474b83030d360336178889e8103003c5bc80850ade0da40018b15015620644f08c7913be31644f5889500f60ffc6eb80a1079e327467e88450d4e28e45b0825f04b2020c044898d121219f404081e0814310bc415842d105a47543fc85a680f72df403d8b3f001e047c5bc407b96fa59cc5bd886f001e2de41b48085015620644f08c7918c215bc03d855f0d0e2d84479880d16ea02843158669158e461c4168829089e03241da877d068e0d2c0f280cd1a2a0e4c1378856819b157c369819304e609b403b40a18956003c5bc8369010a20644f48cb513be31f45ed807b0d4e28e436e86e30c16072c5718a9114662f9c06691a7147e04b424586c123160c940188251131e226c33f804d047e0282055c085001e2de42ed8b3f0b8a2d842ef836e80b30fcc1db831b13c2277c489892b17b6328c6b58e79066e004c1cd80cf034e053c4a088d70aca08da001c06f16561b940078b7906d2021403d8a39000617142ed8b61167e1a1c1ff882f083e24845ba805914c1000e1e6831b001e2de41b480850ade20646ad89f313c218e431b89131b8e37b42bc82c50006124a042c00f16f2021459f80ab16fa047e40684a081d3179c68f40ab8156106c5bd40ab87fe003c5bc8369010a2cfc5a88a3901d204d44f08ca918f200fc58a80ab033e20a43be8747023e1c545b941a586960d1c11693ce833f0f3c1da8b51010a2cfc3538a39040613d403b80f10696047e0078b790e8e1b445b9822d15f902ae0078b7907fe0da40428b3f16a21a9c51c811f015504d60078b791016206208fc9e113d604d463c889523aa20aa074c0e9023e18ac03882b3001e2de41ff8369010a2cfc5a886a714721d1c5b98ca1026a206412b85bf0bce45044fa907f01c62b8a09ac9e110da31e4a1783a681d3003c5bc8085167e03a45a8411f801e2de40428b3f16a202ac074c3b5079a2c543f38071194208bc647887c8157003c5bc83ff06d220b44fb89fd0e8e1b443a08915195222545b98afd16ea0bec40c4085810a2dd4007813516f102165a8807b0abe03a45bd80ab010a2df443787cd0fe623c416a87fa8157003c5a88b7903123d8a049c6d115f90216007881116c22de451c83ff010a277c6548c5917b620bc4258b150f6602945718bd30ba62af46ef880304723b140494085810a003c5bc836910222d8451c881915aa168c57180a5162a4bcc417408583122dcc0078b7906d220445b08a3919fa28145018ca918f22b5457180a5162a0c6c0d287b680f7003c5bc866d06aa2d840428b7d1a0e01ec224811f0abe067c5ba823116e60d3440c919f15aa1d242df8b5115c62bf40528f05009e2c542a18e7109a60f344ea8fc707fe05940558aa4869b19b40428718860711240078b7916c228e447985c51bae076a118d1cd04ad067e336808516fa0d540cf41a9835216b20cfc00f16f233f4502873b1952095c5b9413596a217f439d91e916e5047e0428b7d0cda003c5bc844906aa2d8459f85cf239d01ee0078b7916f601ec1ba83a880f701ec5bd808516fa19b408f89df18b23cac209407b96f6003c5bc808516fa0d545b0807b0cda17142e785d316a22cfc5718e8921ea2cac795806f14162c5444a837f0845047e0078de4810b0d545b0800f16f20da408f8b3f0b9e20640078b7906aa2d8408f8b3f0b9e04d458a83690d4e28e44f089df18f2244c63e819f16f6021461d8dc71ab62f3c0c08507058a0e9a0cfc00f16f20d545b0811f167e173c336880d16ea08c44f2830315c5047e0078b7910de047c3484135801e2de41b4869106aa04d403d967316f6067c274825716e61cec156419f810a2d440078b790d261a44595880d16ea0b8c437855f069a195c8d5950e810b003c5bc83690d220b7c1aa8b610cda28e47258c0321d604244068b75010a0c940cf44e993d622544ef8bdb13c224ac1f9810c86ab106c5bd8449001e2de43468b7d1e4201ec33683ff19fa28145018a0b1952) (ReplayFast.packedGroup 6 0x104e76e82f302d50fde3178e5910590066007862f149a515c1e794e307e221346178a05141239547098f6527821ad4256852300310f5e1e881d51bf50f1639d95408773165c2cd85eb21050ab6156928087531bb437781fc86ff013c30591bc86eb003c1b4846086df003c5d18b9d13722e3a0aac77502aa1dca06fc0df018d0d7e09e89cc86ab53fc4d141c7838e070c31494f7018d0d367698880855b458c28b82ad1c2a49fc8d5920886732c3459b8d5b019d02f6065873b017a2e6a194c3231f4e413a181c3f91f550bee325800285bb080454042d58066032a15fd521196509663268002806700cc0014231913a000a10dc11b000506660cc83ee84130824128419f804e00a419e40cf86522cd2065c0cb174902f6067881881270dd48bd406f862e0b7202dc59b00b611cc38894d8803302248804003801e2de40498b1500de2dec00180bd1ab5000e0078b7901262c540378b7b079a006400187af16e102f60018b71001e2de400b8093162a01bc5bd80191a8620440cf80bd16e907c61e683751ab620644f986350c66277c654878718b219ac0448edd080208c20f2c84b0d6638320cfc093162a01bc5bd83cd001e2de400c800316e20ffc3d78e0c82531e4466980e98ee6401c3f9406f801e2de40948b750e7600640498b1501d2277c62c86db00062dc400c8b7300de19c40078b7901262c5407489df18b23b740948b75238e22340df88c502d6241c47689eb112a2f6c4f0891306ea211c18d91db14c2300415e82410622086c219833903ae388a037c12916ea024c58a80e913be31640378b2b003221344248eaf07e21ecc5bb90010f261dd48a78155075a3bc491b412980320ffc00c8093162a03a44ef800316e2316466381f081d3003c5bc837500062dc480f8f1b10322d445b085e10da22cfc57e881106be15b2049c00f16f2000c5b8809315c617941c08c53003231641ff800316e2006476e809315c601bc426884b193a04a40748b7a8253000c5b881d7001e2de41c085e5003228e440c91771c6227a44f583cf1c26225421982e70d7e37bc76840e980062dc40eb800f16f20e042f2832d104a20644f489eb196a384c44a8433085e0b9c40e82bf120e24c44b383d700be05fc0c186bd0aa203a4188409380de2cac1968019001e2de4001811d07fe024c41283dd025219641568f628253003c5bc836900de00640018b7114722d442eb966d13be27ac62c8bdb112a3b7467e8cff1096327409481691a9218c4356862d09461eba0b4c169117202d406c817f287d02d605a854c82d323040b58e2305e20d5a094c803025105162eb8d490f4204a62b383788127003c5bc836900320ffc196800316e228e45bd812901262d4445d85d72cda285471882590bfe277c4368145105a31641e78c9d02d1024e00c83ff025201bc595928122c6145c8d582ad012505a63fe884e828b2dec00188bb028a20b2037c00f16f20da40b48b7b001e2de40018b7100de2c540cf85d70bc217945a88b3f15c606d4a9a8afd10423d820cfc19f001e2de40018b7102d22dec00c83f9103227844ef89e913d617fc62c8bdb1c2622545e88cc703ca0b5400442e387f2169c21488d501120ad486642d58f660fe40018b7103ae10cc35e830b0a961e8c3fb41e5801e2de400c800316e220644ef8c591e562f444f58895033e17fc1fc8b7303ca075c4ac843307720b9c40e89070e920c420f2c0190006003c5bc8b711032277c62c83f9198e2f445ed819f0bfe2784004cc9d064605d40048378833f18ac0078b7900062dc40378b1500320fe40f2884d140a32a480f881916a217940cf801683cb003c5bc800316e206dc1dd83b90c5601bc58a83f9108a28e47ae86770cea1aa4356881913be27a44f58c59196a22545e8843305ce207410888b9120e130c5a8928115c6324429b90712b0a2cfa0dbc3f90d6645fc795416980320fe40078b7900062dc4224807b877a45dc42686b31bc100660b481e500322dec22482d516e601ec58a800f16f2000c5b88193036e2b8a0c9c5e51a8a337a0b4c1e500f62c5416a8b7316fa000c5b8880d101e2dd45b0819313d232d40b4807b162a0b545b9801916f607945be8b2b101a2dd40c989e118f20b8c1da91ab105a11cc6cc42e3869608b404941e580322dec224800f16f201ec58a82d516e62df40018b7114722d4445d85d7203e27844ef8c6118f22f6c63e8dd7105a20a41da83cf03ca03241a3834b045a0e4c08e82e30b021414041808b117a036405a80b1101e162c51f8b6083cb003c5bc844900062dc480f89e118c2175c407897a836f149404941938892003c5bc800316e2407c0c98b510b7e17842f281e50e862cfc57181b715f9006603d8b1505aa2dcc00c8b2b05f630cc3d684f507ca0ed40078b7900062dc451c830315c60e0400d800f16f2000c5b8901f10662d42181c07b162a0b545b9801916560bec61984f5076a003c5bc800316e228e44048b5106d259b400dc32307e627844ef89eb12562f6c44a904f07320e6c217842d056a02e400d42fb9c322df200cc07b162a0b545b98b7d10ce0062171c80f15710b0e63089a70b0216243ff856701b222fc08c82c3058e1c3a0a2c11d001e2de40018b7116a2175c51c8449194e407c1e783d113c2318463c88290f12022c45e81450b0254dc2c44145962a)) (q (ReplayFast.packedGroup 6 0x282c48a889510ce03bc42c4867876a04341ba895890c318849b8800290bf3f7c6e993fb0c4914ee06582fb10820ed42cd85971016033c1fc853a90173f7c2858d2127121894a6c8f4d031639a229dc2fb000614ec0a69227109915b617d8841076a1bf4670923707c2202c0868851011a215c1aa880f10be166c2cb8d2108ce188400191450b6a058c10d84070ada0924438485f819603242aa885b9936216608d861f199d215e3028cae90a31b94411c3551022203a405c5551015204e8c986610c49203e39e80b29017046c214811d05f6032c78c893718b22134336853b0c4a142c5d9480983aa074401c480786ba046a3fcc431051a0c423f3c62b107230423eccce31bc51f5608d86a708c3206440884608f9f0754206465f845601ba1b2cb170236175c2f0865e85b30da41b28448843b3c1424e804f0abe315418b882305b208743fb80e30ca6383a3e6c1df0c8e1b7a3d3c60102d90ea63ff83a887af18d41eb470790021c1a038c0710f4d1f1e34d8a468b8f4e8403940ff8b8e03fa0aad12302a91efe05281b48c4f01c488c40038c4e000a310c6210005189631280028d334e4c001415b82b6000a30cc6190005139e27380028c93192400146518ca2000a30ec61d0005055e0ab80028c37186c001415d82ba000a0b1c1630005138627080028c9f193c00146958d32000a344c68900051a1634280028d071a0c00146478c8e000a322c6450005190e32180028c83190400144eb89d6000a276c6950005137626e800289cb13b400144df89ca000a1d4c801075107de0cf81f6826f0ffc09b410f870a043a1b1c36309bd129625280728f4f387c0654731904a38fa397d50b0e5d196615c80ce89fb0dcc63740ff8ace03fa069c5df01a505b643a816c8123024403944c9856205921b3c1eb27c50bae2fe82ea80b7208402d408589fa252a022c3670109009e013804484331cc4264413f87ba1962015c02b027d00a6014821884ef182c13b47a180ea50e2006c02b00191e767c382c28e6b0d746e3443f805210fa399c5eb0fb11c663e78ec884fb09f4039470599da108a372c65d22090dae1b580b28da71e74098409d80660272368d32b074905860b084288d9321ec06746c3ab560e92360c36908351af6a23841a8d6752d406746a9a5c6106a352d36b019d1a6e97880ca8d2746841d246919e82032a346cf4308911a1e2238e768d03344421146238c46000a33fced3000518a6314800287130e240014669a9f2000a32fd0c11621195e1fd87f2877303c41dc40dfaade037a326c3b72709003e00790948c97003c40341a5801e06920e7c00f039d187e007957c811b003c046453b801e14ea30bc00f1bf11236007848c8667003c1994615801e4eaa309c00f0e09183e00788608ba3003c2e845b1801e16c226bc00f09ad0c260078308813b003c04e460d801e307a2eec00f0bb909ae007826a8c07003c4434043801e010a2f3c00f1be9010600780408b9b003ca3f45ad801e571a2c5c00f1ff515b600793ba8aab003ca454553801e515a2a6c00f175d151e00793128a6f003c5d444f3801e4f12274c00f2595133e00792fa8947003c43e44a1801e428a249c00f258111860078a7088bf003c761445d801e29d222cc00f1a750e4e00783928893003c5834429801e2e12211c00f1499107e00786128837003c5ce4391801e0e421fdc00f10f10e960078ba286ab003c5a4434d801e185a161c00f16d507ae0078baa838f003c30a4199801e2eea0b2c00f16b5046e0078b1e821b003c57640b3801e2e5a039c00f171d019610f93a28033003c0198b8517462d6c065862f003201cc4088b9700ca2cd41848de107f20ef447d85310f821abc33b89f713e227f40b589211252225448387052b8e10c4819839880cb003c00c80730086000c0078b8517462d6c3178033019602cca2b882d13e23164086806529163872086c66d1da6292c800884d054a046c1f883b281670e940598a4b0236038469940b3874a0194306876d1ade0592039c00f170a2e8c5ad862f0066032c039866d000602cc3d9876d061246a40b183f10c52189470684e50ee235bc8eb94568167003c0198b8517462d6c00c80730196000c33b86750cda18bc52682c313ee27c44fe8e55122a2484494889500ca2cd418483f9077a06640e3814d0c52189408684e51ade07ac03b816f016608441768705073102ce46a8515029e02cc2c141c7801e2cd4382839a821b003c0658b3507f22e8c643862918e218942728d6f00ee03942e690fb2ade00541ba8419021906660078ba3166a0ef401980cb07f22c7cabe84b080cb0d540328c05069a071c6b78199075901968918f3d054e47d40ae83b100ca446a0e3cc05069a35bc0cc81c686ab18341d28d6f069a18a427294e32356071a1a6c15d06aa046a0e3cc87208a31c40e380148587003c5c280330196000c336801917462d6c3178a4d1a8623ec4168b1f019e0f3c30683a5183a35bc5c7950b0d7e0b7c1a6801502cb46a40b1860f038d01ce01980cb19fa003c5ad862f07ae29343a98a03141231e47098d43105220b46f186b5079e14044278709058500660078b8517462d6c3178033019629343a98bab16d602342b183d71bc2033c00183f7079e006403984f509ca020c0b28b9719f2104c5028a030c3e395463c83fb1ec9) (q (ReplayFast.packedGroup 6 0x338430944d98fb216020c6c0850086059408684c308920df401980cb0852075c40181010836108c059818d1b3a25541638a05140628245058e5518f2384c44a8def08660c3426c88790911136631786bf1bc5063601980cb016604040398521045e021402181650852200c20d84230efa0fc41fc80cf031a0e9460684d8831b3384649818d07d114860808d5f00e513663c387850c5e16044b88c611caa31644cc89f7202a012c4aa44c3820201cc3be8c8f087112de91b82fb108111fe32883e887af04fc1ee80df868e0d1407a82dc810b02140b2810100e6106c3be861306360c94193811b0a4a03bc09f83a50f0e1e1466983550066032c1fd83d722c6124c06f43d788e64c941cec22f0a35037e21484230586023467f83d7140a022c67a9079046d02163be810100e602142b781eb085217541aa86130636046c7538715180e2674113807702b2037a1acc61f02a20b62042c801020210a420d84230efa021401980cb06b20e9423f862b0a0e18c442088110166003c244855505760ed44aa8a03141624ac45788950ed2475426a8003029a0e7406783dd0c3d11fe080803301960214039841b0aaa11fc4b88c590967255440880b288ff200c6824457850648dc1d541538196200c2148423063a0c840a98489140a3954b3c438b907a193c91b43598066032c0428803020210a420d8423104a1e1c3c2862f08fe0e541ac831f0642350c4fb89f113f6395462c8e132cf23b740a9901508020e2a1acc4290c5e032c039841b02362044059800f0aaa0d647068449076a115a1acc0cb0aaa0c9411f835912a911fe06583091022003a042c2d508fe0c6c08d8101058610a42fb83a5011a0b0c40184290efa184c67080850c56332c25b8996810b33d42d585231caa338431585810966435c042448f8a02141c2828ccb19c63a12244c063138e1e3a23fc08d058610a420d84230f0e1e141eb80630232022c4b688bf08fe0f341fb82d488ff18bc1eb811d08460c9c01880d91b5e33c4630847f091226642a886b488730c6c08d4359900628145018e5512e631e42c18581196620b421c87e4851716fc021908708bd065e26a8620828310dc112410182020c6c0a0418590f602ca0a9c32d0846212c76e8c9d1106100c3de880901062354261880701ae0f2c0a98185127105063be841b0f021e0c37e85cd0c2e14fc0a081010aaa033c065811b19c2065c1ac895b01921df4670862b100610a41458a0512aa331c20ac7f90165100e42587bd04f10d661ad80cf02360f741a0809505ba100c0c683e90196509c114841d05be0d62201c18d04460fa21acc327064a112431588030ade10a4211861d043610dc018825112d6022c13c81d5140a28245058e551c2622543a5842f06aa10343f281eb0b0e125c60d41978282033c37e85cd0efa338431583dd0c2e14fc08085550ade0d141a3819705ba03d41ac83e98c9e01da16ec3b1208a0b721acc327064a0d1c06483451006032c21484230596088c4f180e105be10dc1288279140a0a2e72a87090b0d09e676e813d993a084204ac09505ba150204fc4030802318c04f867507d2054a04fc0d506e6075c201840118c6355453e867512f2027c1e588aa8203185c2aa853f110a158c1618617019609e400780b30282033c20d86fd0b9a1e0c3c084290efa040433a8853140a280c4908973115e04f41ac835119661cf439f80fb06b611f41aa844906ea187c2fc804f0292338475891450b7904f606584290cea15942b3800f0166106c211824109de08dc04189010c620ba4611852103aa3312080c563058615942b386eb0f0610a4211813d0cee214c50188af0202090411b8414820310a433b8853140a24840ce835906a21cf439f80fb02020d6c1aa8449021a17e4027908a827b108c2dc89b10ac615943c086eb19661cf4385848f12a6255c4a38515027a13641458c23116626fa442c617019609e4059841b0dd623ac502855512a909e629f856f0836185c06587830f021bac214842310220b0c04681eb0ac623ac4cd8a051d22454c13c8848900f046c211884b193a220c3de88090106201ca6148839dba198c42546078e9611220a0c53f0836185c3c187810282032c21486750cee21a420d86eb08460fe443f80b3001e25545028a0311d6403449588af0ace181c146828f0c1d181e1cc8d770776181a43fc8110119050620d86170a7e050443f80ca8c9b10243268cfc910306ec502487f8dd64edc43ec5630ff32044161414188361e043c186170a7e21a406586eb0852108c059800f028210245018a0b1c7624ac44a873f0e1621f428a84ef1212020c1dd81d50ff20e6243ec28f048222ca43dc73f089121e63188d8290d30e54309453f8dfa17340b2841b0c2e032c3be82fb10820ed42b680cf07f214ec0598955140624ac29f859b0b2e202c001814d0a8e30cc2368867901e0d5229fc0cb019e0fe420d80b312aa280c49583b510c2217c2c988670c4a14fc43485eb10e71cf41aa48698cda16fc06583f9083602cc4aa8a0b112a10a4330880f0fbe0d54302810d03ae10c446789d290cf033c1da814d1d2914ee06580cf07f20bec42083b50dfa10a429d886110d218940a688110586331c5018a0b125622542a380ef10cd21a629f886910221a7a434c0c90196033c1fc83b508521a541618cc7140a) (ReplayFast.packedGroup 6 0x17ec38a8c8f1c0e20cc603822708920b64047816f015e1c9c0d292590ea20b0c30691ab021a22f408280cf0c26012406e83f305f904063be802f010a3e5c1d2811b0c3e0b5418d84230efa0ffc7db87b6810b00bc3be808480bf00bc3be805f010b3e5c2e6405fa50e00ba01cc347069608b41c9402f85aa0404042841b0072059402f802f019e04fc3be8073031a1c4c227887f10220b0c2b18dbd051625c209fc429084618bc1d283f9027e24ac4088a0319fe0b0a017c02f0236017c01c816508521df443e824f0c5618bc67083a4849f0404039805f0efa1c4c2278039031a0594042841b0b0225c4408808d0515063640881ea805f017c080841b010a00e40c68449102205942148423058602340f58563091e0a2c4b88997122259e414b8e85037600bc35a907510920bcc12784ad0eaa27fa14bc4230c5e224c244428b98b223a43aa884884c7194403b41bb8852108c161808d070d063602f810100e61df4647811b04aa00e442280850aaa20440b2842908460b0c04681eb0ac645a4663802f091e38f4502862f031a10fc0dd40b98fa2092c18a87390fee1a1c389405f807205944228085020201cc214841b0efa02cc00780b900be02640a983a507f618bc14583150576098a145c42902ca2114007841b016602640398153074a0a5c31783fb17fe0c5c155828b05770ed42aa8e0c852f39d4039428b908a278a131cbff0fea0c1c18083aa82a71bc404f8e7501a219b433f8eaf062a280c457811302a61944327883900ee08ac14b806e82a72104001923709aa14243b487f705060c1c1d941138c36086c42085b7246d034673a80d102ba086c08987130c22145c31040d18c4a18a4328864f022613c4af180770a6a01ae18b806a80bf040404280390172003c05981650836033c12a86f1108a01cc21484230efa03445e88825140a280c505900d11d624ac457889500be0ed41db82c70776210408d86510c9e08b403b806f09120a0c27d405f8812159c1cc839b051a0aec14784ef046e241c4e088d706221e3c218805f03a2053a09fc8250efa18ac283863110820ed41cc82bb091103461d2862f061102e600780b3010a025622488450aaa08fc04a409f871648ca04cc2c3011a505a04ac2d9187d016e3a284488073040420d80850072027c02d80b3001e35cc50588951412280c457892b140a24840868073108a10a4211877d0aaa02540678e7b0892149408d861f1faa45845308069076e090c8ea8f270172090421683990eb6334c244831106aa1404483848102d619d42994095908a155437883a500e610a4211877d027e046c30f806923aa3004244844909ea13ec91b82831082197c745405b813e043401c83a5020201cc422877d0312016c7c785fb246e1c4c420846b1d16204416882cb13c602541d58e8d01323c4202dc2fb019e016c08d83b707f210a43be88411d0e3e3c1038c45177e0b0c4408cc680b703bc02d409f80720e9408080730efa027c08d88211069027e2148845013e03442aa8f1881b713d422b84fa81a300e406880cf0836040421181530319027e20d810100e600e421481d7023a108c49b893d18b2384c1ff8955013e02cc0c6818908be37ba04fc37303ae3eac04f40d188360dcc21481d707f20edc181809f9b3a105201cc10100e6211404284290836108c3be88250f0e1e141fd80390c56209c31a808b010603cc45e890f013e075c06d811b01a20df41e580b281b70474145842906e6036c064859b08e20d5487481d71232244c70989391b2213f478c8221880205aa06dc3730852075c19b8919122632d449c812f04c625fa04fc073021a027c08d8cd3108a20941fd856f084617ec38a87132cb611ac168851b044202bc06d87e28073106c3c28787020201cc2b7808508461df401c810d013e046c2a98d4313ee24541b884490bf61c543088713040e08840b7846b067602bc6dd808a86e30dc47db87b8813f334c1aa8845104a0fec29280d108921d140594039908a20941fd841b0f0a1e1c0808073010a10a43be809f00720344059839d0e8a323c224439d99a60d521bec11d06e903460c48c8f073900e60eb84230236154c1b98dfb1c6a431c33b86750802034401c409f823a1362042c10100e6106c3be8085021a00cc06584c30892027c21c84b706fa1366669845e86fb0ffc196856f06fa10a40eb8073084621a4067813f02a60e943c38e3507a2022c0418063117a220c4b68a05141223347098c910092103225bc439065a027c2b78085021a130c224837d0066032c08080730852106c211862b0a0e0a2c25b80cf07f2148449b84d918b201244aa8355031202ca290c37d03ae37c485e842f0776122226cc1d7127624dc4668c59025e220c0c088b9192112de0808073010a10e404f810d098611241be80330852106c3be813f074a0fec41384b7016606241cec7150bf60e7225bc0cb03ae0f2e2aa8d9c831b0f241e5848882a71df427a8785096e0e9204fc085021a130c224837d006610a40eb810108360594021818d0236001c06a8153013e1404283850519c9054e16282c719ae37c204fc0cb08523894190880308461224318809f02a506360808073010a010c0b284c3006610a408681d710061df4290822f031a1c4c22784d9074a0fec3178f810b02152c65f44d9900610a443f84d90c56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2676a862082db19540b685fd10ea157c88e86e7031e165a119cfa10a6505b632a801f10ea3a240b682330196043408d82c3020a293c16d416d8bd205b2119c60d17f6007c30f881913be31645ed84ad24d907fe7d084c2838306540c581b98a66166a00fc033003e30cc0dc879f0cba137c310800303821db43b941b9803e30cc32e81ff096606e49409673092603bc25784f507ba0ed41a482330b361ea440586210cda20645fd89df18b2142467e8a5500362ce2119c65d097608cc2cb41ff8066007c619850103fe137c2a741ff83fe140400f8c330f3e0f7432e84af07ca137c43086210006166c2cb81c10a220d3470d867f24a618520ffc50103fe007a183c30715e107fe619865d07ba137c43081fe8a03007c1ee8bfb18660ed40dc83492ce61404372845d1032277c4f58c5917b622540de850b15e23e7c5b7450b998e42ec57045018372007c1ee8c330cba12bcb398501102256e2280c34d0977142c2cb4307967231dc5b741ff8cba166c2808519248d007e17d830705f6007c293893f037220fc42085230b2e166c3f0846309760d2c299815b043e07fc39c921e8a67000c7ef86248a4f0bec078852399722102290ccb919c1142e430885f0b25007e17d801e8a1321345c444e78696088c1a582290c29007e00f83078f26210200fc033003d04462738306803f59cc088893f108232e4078850b0f56007a088c11103724a0449f845f069221042848cb91a422044b3482311032277c62c828b27c114262cd80f1197112ce0778508895f30cc1ee87ad08e60ee6257859a85ab152403b423389be21820dcc2330ea60d2451d92490f26032c2aa82d505f603bc2148ce110822efc30980cf076a0b0c67f81b9140a280c5058107124224ac44a83511d2a0e64217842d03e6075415a8c3885ab49242aa80cb046628ec21487930692043417d8ce129b2210430980cf076a256449c892b0736053426f800284670b54b3982fb08520ee41618cb7021a24fc91f84b30f5632e441b9535003f03bc8df859b2106007c7138233280d12ce21483b9058632dc08680ef108a24fc0398ce129b214241aa853b101d0ee649f834908520ffc20d84b3247e282c44a8073250204340eb842f076a210465c87eb07721ccc41145178eda485a285c34d0b2d1426236859486930dd449f80ef05b249fc3df83e31d16166c69083690066032c1a4840700050f8e1f185b288cf0da4046434986b60dd428482d9191649fc0778369011a33f4501892b019e41cc1da8c331d2a19740a6859b08ce0d2410f80c68a130f7483945018b2e166c363850b0c4113f603b8e8b0b2e065442044fb819e184c72144d986aa1cf4039444d88c61132261cd210b3512de31f8119131112b616d866d10990b6e41d883f05b618843128c212ba9116622c8774891f137c3bc448989ca1dca240c0770ca2210223ad22500050406164810088d34e9c00a86890c410cee27586270675115e77186350bc50bce3eb82f2889743142a18620882b10543b9443f8daa189221bc77323ea105626f80768593381c16443f38e76429a1e5c109020e183a1cec66d0f990e2e0ab8624870f1ce4862862086fb013c66e41978c56065a1b8c4eb0c410cee127832989d60c1e34286208603295c076872685fb137c31042f98f6647fa179c4eb0ee50b2673a82bb8436189214bc2f9060e110a145c66d0c41093e321864700ed08063448685002904c60b186890c49017e2ab86850dc5002e005802f00be3a242e6405f8262187c01985550836032c005805f02ca00bc37e82011d120e92100c11b0636108c3c387850aa619ac2ce87e3122a403400980d70f9104c601782010c86191c0988076840308043be802f0016093c2e6805f23561c4c237850b08d2000c8fb821a84031df4017800b049e1734019813104020eac2a083b1034201540ae821b00ee13842ae84690a390806098877d005e002c12785cd0e2a1c4c10082dd04d70574756821a82631df4017800b049e04c42e6424f8c8a338211dc2c90626278a0fec1570c4504fe3a283548203581c31040ff80ee0b5c61540e588961b32042c66d0c49002e005861f0236033c1f9841b010a17341d286fd016e24e4501803301bb0e9421180cb0cd6255448a8284810b00bc3be88750c8a20ea024c71500e5002e017800b2ce61732005c77d0e2a08b422480cf0836002c1f980b30b5a2484502803312aa032a005c22d05b2089c11780cf0c26017c0b2802f0836002c06e804906aa20344ce80cb00ee039440882c30ac6021407d815b018d012620d805f02ca033c309822d045e00bc00580dd074a0ef43c287870efa1c4c16c8449044e108c255804908ea0384293886f01961fe41f985630b86021407d8109018e053474a892d125639544908cf5201a24e4914918303f903761d2877d0e260b6422483f3084610dc234881100ee0b0c406816f0ac6032c0a58085020e04241128663047630fa042d04f065224843aa8a0517a10126255877d0e26113c017822d00160e9416c8449045e033c02f81650836108c0868049010a10dc234881100ee0b0c0b78563020a03fc0a583290df20892042c00b0726575c135810d0e264c5416c80cf07e6184c23a8d3525be00e406482fd020a0b0c341862280bf00bc20d84230efa15bc02f8355010a3e5c1d28101065a) (ReplayFast.packedGroup 6 0x2ce426d9037022e2c8a0b3cb6707fe059c42542d1886636b421742a59242184c4758cfb0dde0a92166c3752a920b62152c6ed07950a86ab484328503328c632918283ff137c28e41e186d239e20c5c56300ad05b63448014829b056c312413b8d4e207a09ac369007b00f4097c67b021243aa07fcbd70829038e0d88edf01870d7c3e1405b806206fa01ac22f0541007e019803519aa007c07f811b01c6033c1db831d02da00d402d879901960bec0618ed701663a1c1dc846b025e04d422480b307f216b404a8139923e1ecc4959028826b1e6430890371cea056c9f98625200e494c33f412f8196033c1fc811b076e1e641aa84290586124c2438303198e366c0868a0301f624ac00385470c22053473a80ed018d038e09c805b81fe032c00f811b0016106c02d80cf07f2038c059800f0de23f545e5814d09aa0bec00140e380b6030c01a405b81fe032c1aa80350f46038c0b6803501fe02cc007812f0836054c02d412f88361bc400584290586466450188af05f61d143af844909aa381c73a838881ff00cc01a87a319a600d4097801f02da187c09a80ff263104d617d88190b7e205422f40ff803e05b4097813505f600d43d1884102763a1c41d89df18b203fc33686950cfe13b49f0876d0ac213143fb40ff9d0e18940c580fe8277187c00b881913c2277c4958c5902763cacae741b9863e078209ac135006a1e8c00f861f05f621041da923708e6166c2c980c90b7e368c103841682af4f7c58d4135806a007c3d1812f16361d04860412f806a030c071c0350f46381c7c785fb0312007c91b88411d1604d44dd82d10596204433385411d1a068478840c38f46381c7c785fb03120bec420930305ae07040c584fd18121f1431285b5022a1ce201ac03301c604bc0618b93003e00d434d8b2316720edc0b680bd13c2244c19b80c902ae17ac17d859682af007c01a869b16462ce41db816d017a278448983370192032c04989eb112a27a470992ff04aa2e245b784a11e4e0edc52a856f104a0bec2cb860515e2075c1df8d6d03fe25fc1fa866f0eed030e07182810bd6007c0dc811b025e033c1db83f905f6165c06480c30cda216a061c2fb1fe6118c2f5859709761b94312814d2586030c33281571faa0a7417c4281803e06e408d812f019e0edc1fc816d0852038c04682c31e563eac502810d122a181400f811b019e0edc17d85970192216212fc73b166106e612f80e3037217ac17d85970a16281448a801f0c3e032409782811c422cbc39d881116610a061f98b1884bf038c0dc82fb1fe6118c2f58597025e12ec372801f102218940a692c3018619940ab829d0a4636e45fd91ff076a1ecc32c8f2f17a106e600f816d0c3e005c40c89e1025e277c62c892b05f606e2119c4e5089906e667e813b8cda057c9e9862507f25462097c0e3025e04e4119412f803e05b4140869b172602f44f5889513d2384c0718b6f019605b400b8b8914aa007c591856f104a0bec09781b915e2075c09d83f10996097c78c42818272038c14082338bd6007c17d81b904650a0615280e30502282c44a8a091c2605b40468429003e046c211856f104a0bec0dc810d08ba0dcc0eb813b07e23c64034825e850305b40468280854b038c00f82fb027206e415285eb04673fcc1198596854b05b4071801f0c3e005c097881913be3164140c47b0275097e1e481fe8373181442b8597246e03b4291413b82720bec00f813b246e0f8423688570b363e846c5881282770bec291815d075904e617d8508825f0bec00f866d0c4a057429183df246e11b443b40e38272007c07182fb027619b4097861f1b722fec0dc811b019e0edc7958c31140a043448a8ecd177d04be09c816d01c6007c17d813b0d2a19fc12f866d104a06e42118355023601cc00584d708520a045028a091352233470982a508be04bc08642a585f62efc076852310a248da097c56f06e6075c35d84b5025e032483b859b03fe113c10b870e85031554426425f85f60a9428b879309be48e20ffc6b71fd212da0dcc01f02da187c07182fb027619b40dc81ff0b7e117c2cb80ed0192148c1da8cfd140a245466741ff81c6007c17d813b0cda187c8e741b9963206563a38b0e82770d2431286210bde07fa071c0e3037204e671980ca81c70bec071816d0926007c3c98841076a06541f38e69059a0b5c256859b0b2603241a6813902760a040038d8d019e2c3430f8da283730bec071816d003e12ec1a6825f06aa046c03980cf011a0edc1fc8f2b101e280c29d892b1972151c076814d0371097e0b680e305f612ec1a68493003e187c40c89df18b2097c2cd8d210a231884285c66d19f9097e00f816d0c3e0bec25d858f01da32e467e82fb02be4f4c18e825e81c70bec07185098f26210491b850189be000c259c15502c61db2071c0e302da01cc2578cb90ad9038e719801f02da124c30f881913be038c2cd8d210c4219b481240e382da12bc291923707be32e48cd801f096614246908533246a18840b180e30cc2005473f85430926187c40c89df0a02091a284c4b30b2604ec09c84930c3e20644ef82471b021fc43f4851d218a1384071850189860ffc64a44c384921ce2259c34d1f4214cc2c944af82ba14cc2cd859301da0d320cac1950316166c690800282db00cc3d3816c895b34843bc43e58d06)) (q (ReplayFast.packedGroup 6 0x19d44e8894104a20c8ca588ce10c5619443278d490b02114c03b845102820acc550415f821601b4956966d025b316c6b9410b97020da462b8d728127011c01780131f1e081c049810b0c3e20644f089df18b22f6c408861f19fa3b7448986710cea057c1ff8a2f0636355c1bc884a8217024c3d18713089e323c40882d91032277c5ed8c5913c233f463083b90ce22bec1ff9229080614542c089410c5633846f940938f461c4c2278013003e0ffc1b4881913c2277c62c8bdb19fa212c64e87bd01262c5c14a80bb942e1b12049c093102230f2049cc610b022504315832319c22cb2023c01f16be004c5a983ff06d220644ef8c59267233fc770402f808e032c20d807309ae004c00f802f02ca10a421180930166003c09685d90b8215541c480bb0e7e28145018a0b0aca159c2b989a9124222bc44a870f1b2607bc15b8515046e1b5c461890106ba29848b0810b1e4e0ba205dc0bb037104b602380cb0836004c01784d70126003c059819900e6007c0b285670ac6200c06580130852108c2aa8389012a1cfc5028a031412282c4d48921115e384c44a8d9303f20474096811b0c3e29848b0824304821454461890902160744168412d8ace108c196812d019e0a2414786d70a2a1c3c4b4873d08b615dc3e7802a83f3200c211810d06ea075c61f824305a2090428a89088333011c0658093001e135c0cc81b98236032c4b183888333004c02380cb005e106c26b80930166003c05dc0cb00e6007c1c4873f140a280c22488eb115e184c6c983dd025a0a0c1d8815d01ea148427383e8813310a421182c3011a026419f919919f202ec5028a031caa33d44578f6d20de364c3af848b03f209ca049c01f00260634023801f02ca21f4049417f8e960d52049c047002600bc20d84d701262044039801f02ca004c214817f0586032c039801f02ca33f45028a0319ea23ac457906f08fa032c0098429003e05946a780bb0e3a108c3098be7064a0f74086812d08921d2c29487670ebe0a0c3d991bb0a824a4c39c417f8236032c2aa861f063625044748939140625c448882bd1eda201a049c3df008f004c00f809316be2e24023966c828307540bf840d086a10bc4b382e502d5011e0498b93008e3972096c3dd070a4bac212834501d6193caa340479022007c0498b5f17262e8437589e1145e0da40098b890bae305c5b7894113a20a5407c8b23048a1d1c3488b4d16de305c4f48cb513be31f44f08c6117122d7c52a825503322bc420f81d7020a04b42d78047009a11f45688141113106661c287e70849024e0cc80930026007c0dc4373844a39042c241b985624734b36898280db01b467e41998126007c00980db86d233f45028ca9031a2062049c1990126007c15880db07fe3174b3640dba55657c4ae888470cee19d433887bd0cc622e448383692cda27844ef89eb17b622543a482d103aa075c35680da8127204404940db945e0f8418d8378812706643388b69203619c451a801f169e2d9400980170cee19d41f3861f02be407c4f089df18c2244c4578c5907960fcc5e8884b27a60fc420081bf02d6036c04180930f06200c0dc845506e50fce30f901f13d622544f48cb513be2f6c4f0891318c2057c3388a35002e19dc33a87bd108e198c0938907118e1d1c3a4872b05a21ab4831810b14c10f9e00f8671169e2d941f9901f07ce3cb21f9c01308cd0f9e33a86770f7a198c48388b9108e0cb4338801f169e407c4f089df13d62f6c44a874905a207540eb86ad07c3318451780d9028906660098b7f0be620440098b8316fe06642f94245a47e4a4423f419980262dfc0cc80131e5a005c122419980262d8c33d86790f7a198c423808711ee004c00b8199127632a4122c467103106664838013003e066402e87490622119c8c24199920e238438e8b630dd62d4c3a484670332462c16889df064a07645ed8245020a377a17ec64f05f90f7e009887e87975594b3c43c98e0a28921dcc68114690e262aa884a813f48cc04f865119050dce4d38c6112825434387435fa7b62cc458d86b110960b9ca8b42f99226330c4a042db8b8a1a8a146cb27162244e41fc81792951017e58c874915e5004e17c88750c8a43e402f801f02ca032c26b80130166003c744828d019e191443a85632c9e13ec26c810d0cda157c222428d85b60b0a009c05f00e6135c065841b0aaa007c0b2871d1d121fe430980cf0ac625044748805123e244449796730236187c1db8a6123b63f7452d89cb0732004c355828d17e2235a02fc05f05b721d4322868305b50bee8e88b1880bf017c17cc8750c8a302a09ac9e113be24ac62c8bdb0db632746dc861f05f204d420780c285f32c9c6398b1080bf017c3d188750e49017e00f805f16be2e4c5b78ba10dd60da474480f9a64e2ce202fc2f90abe21d400f96730c3e017c17d89df18b2191474493e10cda03e217dc4c905f6467c30442fb85f6132207cc6dd0dc65304312405face60be47448bfb00be03e2181cb590dd62d520c8c79d16c903e63228db90abe21d400f883f10760ed465c81910dc61b9c336860b19fa1a840bc84e880bf0be42af88750c8a20fc41d8cb90322017c371868901f10bee8cf847702cd0be67199673003e187c271881913be316467e866d10ea191416d42d78c3e0dd4a9e82d883ff156423781fe822f) (ReplayFast.packedGroup 6 0x33c039802f01661ba4309855508461e4c33686af0cea19dc17e80951866536449d8a050ca210cc5e8807706161ecc96d848901c20f8c1b6834a806f0024065801b006a033c039802f01661ba43098555003e0594009842908461d4c01b884d276e28145018a09141615942b389211256384c44a8a9d1f2a090c8a98241046e235c480803b0d560e5c14940378012032c00d8035019e01cc01780b30dd2184c1968555003e0594009842908461e4c3a9866d0cea19dc17e94d90c56194403b82b3012a24b449d899b140a00dc20586e902d6084445c88d511fe020c22d90df0ace16e40a78aa90742247c87789a718c21c3c253951b1bdd025649088eb0b722a72034c64f0a01012617e82630c490026009801f001207ac40889c90026007c00481eb10221322004c01b00120e7a01bc1d5077610ba004c01b0ea6004c00f8009009201a45fd84c90c3e260c6dc881913be2f6c62c89e107921b6c76e8c9d006e1c7c4a085b906a1024e33a8677024e021c463890f05a2075c3568e231a9101a600d80090c3e20644ef8c5907fe1e4c425884d0f6619b424491230576194421b4049803e002430f881900361e4c3a9871d0f8a1dd4141804917f6204409a404980361e4c3e2877309be12242598a23224610dc91b83ad193e194415d4009802600bc00f84c9130659b44f089df18b233f4009801f005e006c01a84c917f6260c3a98037098e1b6c3c9866d05fa53643288077056619dc33a91c702d6241c33883692cda1d0c4ef89eb06222f6c44a843303ae0022023c8030e5a00c201bcb312cda0da419180ab1f1500d63c984b307ba33841d886510c9e531a017c01b0f26004c3e282f3229e12243ba84df1866536432886190c3a03fc21b829d05960a6420c834b002a038406081e90391006e00d841b005e004c00f8047031a02cc378842902ca17541aa80cb001e07ac021803706b228145018915006a046c18d82f9012a0edc06880ce806b006c009801f008e032c017818d001e02cc02180352a7a184c04a4047803600bc3d186fd006e281448a8047019e184c034811b0c3e0edc19a8207009101a600d841b0196007c0b28037140a011c309900d019e00bc505889519ea248472a85550026108c3d1832d191e112416c85ad2452413c3898811089e0b0c04691831956158c0838372808f00bc00d80cb006e281449089151caa280c2aa801f02ca004c01a811b0c3e476c18d8047089208fc059809310fa2502023c31b013e1e8c37e8e7502be034408981bb03323afa01ac02f003600dc5048e13003e059400984290f46338401a862b021a0f5c6f183930cda057a01bc01b0196004c214838919fe1fe4007401b803e004c00d83c1008e00bc02181eb102200dc3648bfb00d2175c5c08d730e8605e457f953d162d01a65ab828d0e861012023cb590bae2e0a01bc02f0f46004c00f801b03d6204401b85d712ee2e040a984fe806f00bc3d18013003e006c0f5881122722d5c0a9851e806b1e8c67086510c9e01dc11786b912b5006e009801b1706007c5ac8ba107fe1b04b3689e113be27ac62c8bdb112a331c01a8b330db6327476e83231dbe00240b580c30e86075c48382d0806b006c0098ba1003e2d645c183ff2cda277c62c8cc716d22784489802f10222e5401a8b1d01a2215201ac01b003e03e45ac401b806e1bc400d90cb006a006c01b86f1008e00bc034861f103227844ef892b18b21b6c3ae881116363ca41db8b3080d32fec2cf86f90de220043d18013191e0b6440c89e113be31844958c5917b61b6c64e87bd0eba20440858a451e522cc476e817501fa33ea01ac0370ffe011c01787a3006a187c40c89e118c2244c0348093164501a6009802f0f46011c01b87ff006a187c40c89eb112a277c5ed8c5913c2244c1e4801b0df21bc44008811021633f458d83ff1dba19d42078069057a12a200dc037008e00bc3d18013028229545c48b6f06d259b47c7871313c2081c2278913158e18ac3168841076a447c00d928f1645050601b8047005e1e8c389844f02822ee45fd88010ffe1e8c00989e113be31844958c590b021b6c67e862b0eba4f4c42083b5073105063ff87a3002600d430f881913c2277c630891318b20164049c7ff0f463e3c3898207089e447c7f0858080b32c5c75b8cfc806b33841b4862b0ca2193c6a4803500ed00de023802f0026024c52a8b8906d259b401b81411646047c0dc8059167106e65cd966d13c2244c43580d1813e1e8c0688e750cfe044c8228199876a20e46f68533181d057e3d180d0828300dc0098b892cda277c5ed802f0f4603e46478d2281f300bc3d18ce10c5619443278077045e409c4e7403780262e24b3689e1122631841b4802f0f46007c7c78713040e113c01b8b231bda0ed4420862b194900de4088c1716de160401b80f88127004c049810b0282187c40c89df18b233f433b86750792011c0af859f103227ac44a89df17b631644f0891318c20ffc5178d7310962c6c3de831b22c201a415e83790fb607b46ab41418026024c08580472cda277c62c8cfd0026024c08580472cda004c049810b005e011c0af859f0f4627ac44a89df17b6278433b867507fe0da46b98a2f1096220c2018a450f7a241c0a088030a2a0de491481d705a105063de8a4513c228bc1b489eb112a27a47098c610cee))) (q (q (ReplayFast.packedGroup 6 0x2e445c980271716290404a855f243e00042f880d30bbe2b9c0278f0509a6125c69684790a3204d448f8729028315d43f14135800a2e4463c80b701822cbc929806681a7001400085f1004e025406a921f0abe2e44069861f009e3c1440c84d3092e2784696847918f202dc28c8b2f0a020302069c005172203ec3158d5a80030014013809501aa487c2af84ab17222e2c5b285c50002182c30f804f1e0a53b440c84d30a7a14e424a89e11a5a11e463c80b70182188c28c84b3165d00060028b650b8a158c5c88ae7097e0dec06989e11d2e318463c891311b604d437986f5000104d614a8b6481f71a0c2f8855f01f31b7ca5f8624800310f400040d5804e56e404a80270abe0354305861f01ee487c39d804f1736291441784d3122a32a4227881918761cd438587010aea0cc206ac095004e03dc39d8ae91736291406a87e281ef00149c7409585f6009e019881101ee032c0b2811b00e602541618563004e16fc2e183550abe04d43e280fb01f104d600283a50846135c3bd4027800a03dc0b282c30ac6032c08d8073074a108c30f831b0aaa1f74335877b0f6e395488a86ed042e028c01340f98892001406583a50846155440d40f78066204407c85bf01ee2c445af8b55012a138c2af81350f8a03ec0f14135800a2d3c5ae8a31060605ec1e683ff0ef6168455240f981ee2d7c588861f103232a40028b5d146220ba07bc811000a03dc2e280f90c3e1b0c5b28b6f146a218c18d83cd105e15f42ba87b90e0223aa07bc81101f2187c07b813517262d9474b8295025e20644f089df18c231e44898c5917b62fbc8c0843d06c643da09ac0f701f2187c1e4881913c2277c6308c7917b631f48898bb702662dbc60b80a306360a540d883a88267045c40c412b9032277c63e8c59035a076a08bcca9105d03fe654882f071903de0028b910ad603dc3e280950c16157c07e80fb809e3c14269849907d63a7423c40f981f62c6407b809501f2277c4088c7d17b631645128b231626006c0d6861f031619b40ca8b230f8a1d4c38e860b0abe1f343f78eed086e212c3588db91dbd03de07b80ff102200142e286a70d2e1b0c5b28b6f0efe2f3c4fb89f11242316450b836302270ffc40f40ff8c3e204407f80f702f6041e1e689f281ff001407b8b6d272a0a5207ec0050d2503de59180f701f7171434540f781f22044589801b01ed03e630f881881ef00145908b1d163228944f089df18f2316463e8bef035a533c3fe40958066204404a40df9e162d52055c74715b90266002856a812b001404a83a50236059408680cb04ba0b0a04ac0050156026400280ab0c3e13cc04a8a41172203dc5c94095812a037c04e8f3e81bf0014055861f09e6037c1e4881913c2277c63c891317b631f45db911301f2035418d8d5710c61c048c540f995c23a5c09783a90529037e00284f316da2bbc0828d0f17ba2ee2055c0950c3e13cc56c8b13003604148d3881908fa277c5ed87ef148608e46ef4095800a02ac04a809994622d7c56f8b5d05de2d3a04ac61f09e6037c04c8b931742305c57886eb012902660bd861f13e60f2440c83d307aa278463c807f0c6e020c04c80f795ce2d942b181050255026604c8aeb071e2b8204cc81913c2244c63080d5146e13bc2c287070131037e0028b91272a2bbc99e809586360252068c639005503060028b9102f62f3a055c00509e6187c40c89e9196a048c4ef8c5913c231e45908b19163a2c8c5888ad91626006ca678103013f2fbc3fe4099812a034c18f8321005502562ef80d50e19024e0f58098801b1feca278f4e80030004006406f81ca08c2034caf50e9a2c92033c67f0075015e31586248093158c62c8edd00ad00ee1b8862502c6005201bcc7d18b23cac09940358c42189407b934e803f08e423e8dca80372c442b18b12800b00cc00240138726037a004c51f16ad001600d80090f26004c00f803509b600dc08d861f0196033c1db80051cea599481b8713133a081c11584650c22373c0ad8911009231647f74037803e006c3c98009006a136c0098037000e40dc73a822b2cca1c4c232899d0c22056c024866d17f600ec5af8b89022e3064b36403b8c3e33f4502817919520d9440c40378026187c6dc8bfb003e2ce43648a29164e2cb4b3689df18b22f6c8b88353198e2ca44088b310e86090c67e802facda27ac44a86750cee16e40494009801201cc00f81650196006c3c987530aaa00bc08d861f063600dc01a80cf076e21343268a051406282c14189151256225422c8ded19460af474a8a2f2c2d00d600d879300d2006c3c984b3006a00ec9648c9e807748dc1d7829f090100de004802f02360c6c30f855500e6007c0b280cb002610a4211801b0cda023433a867700ce204405986e9006a033c32583b7012a24b449d8a05073210b45e882ed056a207432d40358f2612cc91b8361009100be00485550196006c3c9802f006a033c01b835b05b200ec32784df10820ed4033884d08ea280a033c66d05f900ee3c98c3329b2194403b83170452019c03740378012032c00d8035019e01cc01780b30dd2184c2aa801f02ca004c2148423006e16fc02185d506aa00ec42693b7140a282c4908895153a3e5473d8243048203ec2248515070a013c484814903960b4201dc009002610a400f8165006e010c065801b006a) (ReplayFast.packedGroup 6 0x190414540ff80be041c07280491716000407f89e1243e2064a4085bf04fa157c78294ed0a8614f4320862080bb31e46a18bcf0a0e277c62c8a191d22471c108895f12ca1e3402e863a820f001402f8b9125ba03943538b9300922e2c58c859f020e57c49558b8d02f603044fc89f113fa26f462c88950ebe471c7578ebd029314ac3624107800a000402f8b9125ba03945c98049171603fc49c8a03238e3af42cf86a70c821a0c40f8625012a4d9a07fc0050ea6017c58c8b91148231e44898d43179e141c2e38c3b03020b1442740e5800a017c5c892dd16322dfc5c980e5000a2dfc0838b9081cb00140728b9080bf00cc002805f00921cec5cc8b8116362e6c1e680ff020f280c1ff917719f903fe0028b99079a039663c87af1a8502c632487950a01017e019873b0162017c024800116362e6c072893913c22064adc85bf0abe1904083868301fd041e320855f0b7e0daca76868501ff1b7c1ff81cb24d503960248b1b079a291435380010ade31e405b8d8522262f3c6a18b31172a1df43c4862b074e04c40b7876d086d02c60028049271d017e90f80498066001402480e5174e017c058809d102205ec250810681cb01245c98e2b000a00040248ba710222dbc058809d029206e40bd8af127d62372058cf410093017c07280b1009220445bf8b65254a473478d4049800a2e4496e805f000219040a98b43009220644f989e10efa05ec05b80ff165d01262e7804882a700040dc81b08163039402f81530162204400b81c482ab20641e48ca9007d031e11987c50e3210dc0aa912304b2189407389af018d04969e98cfc8163000402f8641024a04c470781b9016203fc4088eed046213ac86280151e221b3a058c00102f607142df80b10d0605b2058c60d063604741e68bcf155a46bc4fb89f10162248462c83ff19fa212c64e81af0b460de20e2c8190792045a0dcc0010c8204c470781490bfa157c07c8685002a092c18a944f1a560e4413f84bd24e90496353800100be4fac0d881250f8a2fec6dc81b90cda1a243428aa50d1e00520ddc315088506e632086211a4231a2092c17b105627cc4f889fd18b222543a38b2527ce2d1c1c1927917a249ac64e87bd024a05c20d8c1490bfa157c5fd80f90cda1a243428aa5002a1df4929817a81f3190407c415382a6066600288110389054e00280e5000215ac002814910222bbc5b685d31032277c5ed80051a1e4d2a030c00514a22cdc9b1831d076e05e45e88f2b193a05cca8b8ebd085e0b9c40e89070622017403082bd13160b8a072c00500be1c740728a411722054c5e7819593ee27f448a889502bf0ffc1424153800a2e440a983fb0315054e002815317210396002800100be1c742b7815f07f603f40c5881101c9062e3be817b030b1f140bac77506561fd417a831882bf20440af416d8c820d220afc05f01fa054c3a48afb079a27cc1ff89c31559054e3be817b048e053e3e287750abe127c3fb84c51ca103fe3e282f30912288c891816d057503963a380171032278463c882b1052060c88989e91c26277c63e8c59134e1d245108afb15fe0394a85808312a203fc38787ff0dda124207fc20f0e020cbc3e9894081cb060c2818203011619c44a690d704d9017e02f8b23163200043f78747161e03fc072814f140a32a4230414f90220162072c005164215bc35386411022157c2fe8b1318aa052456c8ad513c2039471641498bfa157c027821d09a611b49eb40e5800a289459089e113be21b463c8c59299e36fc67e884b074e2c3433687b309ea0aec31086250986057479e80e481ff001459080010efa05ec40880ff162e016462d87d481ff1f143b984df05e619042af884324a60c5c00a80770d120e2a050c40908220282024c81116c9000601980050092000421483a5023605943178d4313e2316400c80cb01fe003c1c440ff800a012400083a50aa6059440880d7800a032c21483a5011a0fda06ac005170e2e9c62c8edd14a24abc0c58b6c8093187c000804916aa03540c68f0681ab00140248b5d162228c440c8ca9006620bc5af4049800a000406a804917224a8c12b8b7e8093000406a80490bae312c00285d7147a2e1c0f5881117021ba418d80d70fc5012601980011032278463c80d5009203dc39d8e6d17010126000881913c231e406a8049179e05ec40c89e118c220441dc80fe80930524000881913c2244c9de8811000a2e1c5d3881913be4abc0248b6c8293000418d80d4826b285457f40d5800a00cc5908b1716322c8c210873b214e2c4a000c61f0001028e00283a517861c3a013c18500e5000601380a3000201cc05986e902ca0354002811b074a154c06b8337218e24442b888e881af15f42ba914d1a85028e019861f014503464d48e550e1e03442c140a3800a009c000807301661ba40b2811b074a0354051878b07a6085c19a8917122224544d588e913ee1c3c2bb883081470354000802700e6001405980cb0dd2059408d83a50846028c06b87e3000a167c06583a50d4e15e46a189f713e215544908c590822090c40f40d7800a046c1d288e913e224442a9882b0e160cd2051c005074a032c05986e908460b0c2c5856319f223a44b880a30df50356000843881a70f5431c80d7218d00060008027056100060198027000256e204ac15d1dda12ca000c00501aa)) (q (ReplayFast.packedGroup 6 0x5c40c89e113be32a463c8c590792016400e82ca8093001c024818d018a039e0d7828b1ab62c8a062c049000e039c06280e99022001a073c81101ce2c442108b1281cf06340e240498002001c2fd81890c2201240d78b23013a2d341e685e113e620643be89e10e2602dc1078b388093000400385fb0c2209640c482550092078c030818102ba178431288190cda4732024c001000e17ec30882590312204400b881913be31640248129095d012600b881913be31644f08c7901d202dc092402f8bda27bc6404007809200bc00380e703d2046c065842901660594067862f0aa600646a1841b0016003c4fc86f128f638044de83f10cda364c3af828309aa0eac10e862081cf0124073802f00fa0124017800902c2175c09f402f809200bc0f480cb0852059431780190016003c2aa947a805f012401780e7835e2e241458b230782356a017c049005e2e0458b81b1147a04cc51e81b116a602a60a08136805f000402486fd0152039c09f81b91032277c62c815504aa00ba0aaccff02d900be40c89df18b2471c0f181f917b6167c14e884d06360d440178a60827f20644f48e1313be31644f08c7918c2000437e862f142a22dc2ff882d202a0b1c09f8b1b1bae471c3fe816b109e22e42828def0b0216240eb9536827f1d8c4f040e7903227ac44a89df18b227844898c79162207245188b57039e2f3c771888d079a07c48e38edd0c6605ac42788b90dc20b140eb8e368153175c58881c914622d5c1e683ff0b3a1c8c0f240498092000408d80a9023e11240598001016b382409f40a98852032c03c80cf023e07b406581e91c1202a4005800f179e27c462c838881531e447c68e0708e6039a03cc1e9016e0fe45018cc701690076771801c809301e41bb8079000e00048f88049002e20644ef807d18b2005c09480a904e2291458d81f1172904a60f68128809301e403e8079000e47c40008159103205542f2847100922b5c3a18ae882b307b44ef8c59025238240ac81b91ae607ba0acc9df18b2278463c8ca905920f24165940b0e82056458d42cb905e2c72164c6bd0bc2502a094c1290f661f2c424884b0cda0fc401d80b1012a4692138c743160a466457d421784b201da0b0c1b90e8603920accee3172a00764b785c9003a020a0aac8190bc243f434640c584da031203cc079023d02a60dc826d1d5e07ba03cc1ed000201e4054815681d32c5c0f18b0d27d606dc9f640a9800207b403c80a9018f0a440dc40a9800207b403c9319000207b403c8161018e02a403c847308d6039c10b807908e611ac073965b062e083c03b40e78f2203a43088e750eda056407382fe8153012422f8bb913be316467e866d015232840ae82590c4902a673a8e0701521c6a063cbfb0d4a0552054c2070456031a03cc4710bd641c403c8ca10b96423c03b80a904e258a2148c7410301085e650820f82ba096429940c78436083c12c80c6841f117c2cd82c9019219fc9258da2809317bc0244161816e278440c81610bc22d3406e8b44818f192403b4049951a3462000c03305220124063811b03d200042a9842303d201cc065820f019e155418d82170cd6002c26b88eb155a2a942d287f88523012405980cb023601cc0f48423063615542ce87b70e461c2c42586d9179d085e21181e90fc603243e291f51022496410ac2c305de0432107c31d016e0fe449c8a03109a1b2c42587b71d7a20741738215042e196a063c03303da01240f485530196046c0398001041e0a445018c79016e0b2c41580cf08361df440880c6852300040248073019607b410788110521083e0f485530852046c211856f01661cfc1078a051406282c48a8c79112a444ca858ee310560bec08c870b121222fc19a833d12fe0c8483e420f841e0a460468cfc841f10a476e80b3111a1cfc39e86e903d2154c08d856f0b3e02d417e8bcf13ee26a4182841b001e255461289b9080210ec108870f11fe085c1078290860b046c214859f016a033c2248cfd0cda02c404a862504b23bb403b9129062e0fc471787f485fb167c05a80cf03d2108c005870b05fa19b404a86250c560c6c3dc40c7818e0c0e3e280e8816b3b740f48423063a02dc5e883f91e56247c49c8531077e1f7405a837885fb1e243c5877d1dba223498288490826202410887b301060bec22b89fd0a96225418242fba226542c77180888443198c77f816a803b3b7400e8849109619d411040dd816e247c39087231551001600280dc85d3001432b4019800a0062172c00506dd0b8e0028338839f00140e742cb800a1232062c00501890af60028c7e856b0014432429d800a343a149c0050611099e0028266851f00143e3428d800a4cf2145c0051b510a2600286d0850b001489e427f800a1b0a139c0052b4509b600292ae84c70014976425d800a14da12bc00527510946002939a848b00141b34241800a4d8a11bc0051b2d08ce0029132843b001478b41f9800a29420f7c005173d07b600283fa83d300141d241e3800a2c820eac00515dd07260028b5c837300145cc41b1800a2e1a0d7c005174d06060028b4a82db00145b64153800a0fba083c0050f6103fe0028b9081cb001458440c1800a2cda02fc78b0ce5012601980050092017c5c58b19172200045c980e501fe57c49558b8d02f603044fc89f1137a31643af8eaf09aa) (ReplayFast.packedGroup 6 0x280c40c869707f2545c2178bd10f7a327418581710f6637dc93c404994522c9c594804b1665008e408801d8092008c0f484230236032c0598165003a0b0c2b18136803b008c0f485530166032c08d801d000e1a9c000859f0d06031c20d800b001e1bc45e7803b13f224e450189bd1d7a212c424875f0802052201dcc79115e20a40cb875e8047007402480070002008c5cd8b5f035e295459183cd00762dbc15785c5233e356c4f989eb0c5618e444a804d01762e82026c77d0dfa1d4c19d846922f2213c26f84e5002a0acc8ea868900ee0fc468082ba80772c8c00380010d0600ec48f89e10e8220649268743169a16fc5788b0b0abe1f34782804f1942126c42e8077062e08ac3fb85e704722b148b0816307e208ca01dc683035e2c8c63c8d430c56189404a8ba112262c8c147831b0af2416a011c0490046289458881e3163600ec589801b0b8a467c4f089df13d6318463c8c5918fa22548c081ad238e076c1e789f30fde475201dc02303c62c6c0248b11003a001c0008683018e465c58e812d0e8220644478743161e16fc56c8af30abe1f34782804f06fa1fbc650849b10ba374c02680770c520ed411581630b1a0052011c049000e000401d802300ba29140dc8b9516ae2d9c1e6804b9d2e17148cf89f313c2277c654878718f22fbc025803e80bb01740e4816d017607ba02ec05d01ba206407485bf09e602a427140bb8de20a5202ec6a714622d3c5ac805d10321d0c2df84f315f24c5c054c55f01a63c1402786850a8a21743e6806b00ed01761e689e113be27ac63c8c59112a2f3c6a1896f1432471c7488507010e0e9c487817d0e8625fa011c04900021bf402e8b5703722914054881907fe19ac3f189150afa057c0118d42815306e4522811680bb00ec024805d0392098c0f78291000e1a0c000855f0be204b4926874303aa03943e6804f053a217418d8077017630fa02ec007007600741ca8049024e0174054874110322d1c1e686f12816280c18d82f88153167c099405d800e012401d8127028220641e685f10abe1a0c05487b500b902a652480a88283001c024801d0076049c2cf839502671a9c4f08c79176e27ac44a89df18b2279c4d988af122632a467e83cd179e471c75e819f103e1b1416588470a5614b4378896f02960afc3b44127a2722d641e68ea10d06157c2f8805d87fe01360998e0c80770074024800700021e4419d80c722f2005401d8b6703722d5c2e28d5b0c5604c201dc00700021e4400e833b22f200540ce80c7009200ec0e4816d051a09fc8cf8cf913c2277c4f48c6118b232d48e3812702d6262444c8291000e000419d825d095609fc0e486a704aa034c02681d5050a09440e985030c7900ee19d87530dfa017401d84e301ba206201dc6fd0ea60cec02e803b028101763538b4f00ba20643a184f3262e034c57c414181ba03a68cf85a881bb27846548c61077220ba01dc55f0f220cec92980150d12034c279881913c231e46a1862b0075034e2af837e80bb01744f040c78f22025434186250c56190c323824f086e0a7c3d9823d07660ed41f88e0d0c22097200ec049000e000400e8b9b16be06bc0658b23167202dc48f89e10e822d342af84cf233e1d0c3058b6f16161a0c02787cd10ba01dc73c80bb84560c5c11c8fe6803b012400386a7003a046c0598165019e07a405b8a0312720f0c18e842301a61dac1fc8bd11d7a10bc64e87c10469007602480bb01ba031c0ab84e30039037605d8049000e157c06e81e3039205b40608241233e0edc0bc89e11e562f44489892b096103769f580dd144a2c4458d8b0d1626006c1fc85c5233e21b44f989df13d6316444a840b23aa04aa06ed3eb0d4e000406e80b71272278450188190b7e13cc1fc8f2b17a210b433687b306161f3493140dda7d64ae45988a2916522c9c74b85c5233e0b8c67c89f313c2277c4f58ca90c721bec16282c11226316444a86e11b56068c8e38234817703a406e8157000e03a406e859f0d4e050405d95ce8283012407480dd01ae0002074c1e300c2095412e40dd80924fac06e8b1101d22c6a099cd9d025318ac6a840e9800e205c0008b0d0be2157c341859f0d4e36e4073888f15b20df43e6846f0c21039e1fc89df03f63164205881e81bb4fac003859f0d4e04cc07391f1016e037449c8a03172a2c0c9ed8a130251039e09980070b3e0124353800101ce03a405dc0b7140602ec9f0413fa97e1b7a05dc0b71406247c18e8bfb193a103c05d40e98be21a0c0744133a7d61d4c09991f1016e24e450180dd1d7a0d7a099c04901ce00043a980070be21a0c07480b7123e24e450180dd142e0d7a094cebd103d03a62af8b27249a267456d87cd0c21039e4f08ca91226313c41740d78f225012024c00700920002062c7430e822bda024c11f0c824a1c2f491410d0600d402480c513ea0c0201ac6410bd21a0c01a40c59942063c8f040498c8217a43418e030069007640c89e1016e573a003c01d0852032c08d842303d2001c38e80010dfa01240b2862f032a350a03cc0d702c9012600e84290196046c21181e9000201e4067855506361edc1038c810e2e083c615401d803a2e2400381b1162e28f44088017026500760038049031a039c003801d033101260248001000e06240cc801d00b33584585401d8002001c024802f01d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec353802f0dfa1d4c6748b03017231645ed80b70db6327407140b9966229144f8893729fa01b46df830f01ad007608f8bfb00f600d42cf8683003a1d043a180e713e224dc4ef8819017e280c05c86b30d52398459d93ef0646526a05ccbfb005e17c42af8101077a02e447d410180022c9c57a888f02a22b6a05fc6db12aa1f0474080be81cf31645ed86db0e460784a58401d800201ec3418bfb006a00bc3c88ce9020228144908ca901ce20643a1852f0b7e177c369855f003a2b5c3e6807682031a0c2cf86a70db633f464e87b30f8212243ba87730d8a137c275819d002a0a8c14c824f029a01da03dc03500f62ce45c482bd21622d7a03dc03500f62fec3a1810102122be457a90b315fd0426000802f02a2010c40c89e118f20a1c3be8049991e000201ac02f02124a1c98c8001021219049f2802f250e00d4306881913be2f6c62c80c519d22fec09086db12aa57dca58804915d50426000802f02122e6c59c8b8903261d0c578852516150426017807b17f604047048471002e3e3440c89df18b225549b94101800201ec3a08b25168214bc1de8e6103c901ee59893db00f62e02076c3b9146103a63ab8000818b03146b440e796ae10aca2640dd81ea1892026c345000100be0169669000201340178b8b16ca487c06e8819233e09f42a680a516a903769b38a41165e27844ef89eb018e31e462c8895265a36fc4aa91d501af141c427402f809a1cec5228b3127b62d9c1de921f2b7200bc5ab85c5233e120c4f989df13d6031c02f8c59112a169c216402f80020ef45b38a450ade1efc0178ae906d61a9c56a8d5913e6031c3c58789074d031e1fc886c817f3af409d40a9800217f40d4406f840620aa036c639078d0136026859f005a2fec0378b8b17262cbc5aa83bd0646487cadc806d16fe039c0008b551032223c05d8ae680db45dc036406f9cba00b45fd804d04be1cecadc80a90be2157c03740bb821e3c12037c6a7077a167c341806f13e224dca7e80b9825210ba054cb57148a2e042eb80a880df10241918c5917b601bc79540b7966210241918c5917b61bdc037c40f193a01ba054c81913d2384c4ef8c5913c231e463089eb0e762cc45c08b572a0e2854317903b1db64054a85808901061c2438586ff04221cbc2c0884b100613bc17682f1116501be20886c480c30004114821f23f20b52026c001009a19049f280fb2b710136016921f05720004adc81b5009a1cec0178b9a809b2dfc0c98ae6805f0ef45c08ae9036e4322016c1b90e7603fa011c32d000100863178428803b190c3cd81fe80371a0c3344011805a3922003c13106520052000c61f00660002002cca11de601da000c0070002007400d81e90846046c06580051022008410a40058036046c000801d03d2033c05b8a031272247c1e180cb0e3a1bf440882c308123e5455481090db6001464e80110185006e000801d000e006c01080230d12058c01781310c52190406e402f82c61a2404b80010abe04c43218647049e3284314802f00a2053c26684f0805f0c5c115884320a9008e0108e0f004600bc3208647049e328405d80d7002900be01180531c1e013400a80c7072201740178061017e05740e0904480c31894310815d0d3901761258da4809b155c342805d0c4a17ec0ae95708047383c2af80a90abe383c0268051099a2674017850f00ee057411880230c4901360c48e0f009a005405c944f0f2232843d2806e809b486c342811104920aea010c04d00421a240b18061026218a406ec647247901860ee81630d12025c2af860b13da1f3436f8ca10c86093c030884309e218a2010c04d1c1e008405d8015018e191c1278ca101af0c4c3fa86d50fed031e70780150096204402e80bf02ba08c486287391e22050c1d940bf9942110c14b831305ea054c1d540bb8aae1a1402e80a98a1e093a030c2d304750176312862102ba48f2025ce0f1022012c00a824b017221c465090c50c8e08c2025c5570d0a012c035824e80970404312815d19410086707804d0abe182c4f68021133a143c017824f00ee1f3411880238d0a13c2010c60b0abe3c14027849d09a6005412580b9062a1c442f3401b800e000400d81af16462ce405b89e100462dbc56a919f15e201345af401b803a001c35380010dfa008451281e3161a20449f583f9003615bc0c4804d0c1a20644f989e113d621b463c889527da475428383a680370fe458981e3144a2c4474b85c5233e27cc4f089df13d621b46308c79112a006c8ea884e80932b544ef8bdb27d1006e63e8c5903c6069c5898a251622006c74b8bef230206b40ed83ed007f1ef44254021803a1c740038001004600840fc816d0182090403083b702f23cac5e88e91063a32740b99517085e0c3440e85a70d62238401f81d50ba620644f089130ad2373c8848208807f05b4353811d009a07640e4827f050100860118007003a1a9c00093eb00920084306881913e627844ef8ca90efa31e448980b718b231f49f68c4f16522c9456d803f0e2a3a4420082071dce0cd40fb8803013605aa010d3eb00020624279881913c2244c05b80208093012c02684e31032278405b80d7009101362fd86410c0202fc2cb87151c0603b40fa404b823a1a9c2af81890c16012c3c882f3029e210c05c8317002a093c3448c668097012405b893913c2) (ReplayFast.packedGroup 6 0x20443d9823904da093c1c340718002007405681210bf601dc07882590b3611ac08d81c1036500de0178069003a06240e481af018207e438e8323102205b413f919f025e462c7c589e113be19e462c8bdb006e103c7ca85690df20d3a034c02f01fe026401781af01fe030400e871d00d20724408816d051a467c4ef8c5917b60c8c01b86eb11d101a601780c1003a01a4036c0e3015101a60d78811051209b47c5402f806601c401780f9003a01b408380dd103227cc4ef8bdb018e20644f08c79005e36fc03440c780020ed40908c8f176a08b45fd8ca1262a09940638871102208e475d8be0820f00bc14394251a8d01b60008071005e03e400e80ad02421df46478713262a040412780dd103227844ef892b18b22f6c5fd851114aa2ce45d08b5f034e0ef43c283231b420e6c0838c7900d9041e08c9306820307b469c851a81f3000400e8071005e048405685fb00ee03c412c859b0b2e11ac2df881913c231e408d82270366317c38a40d78ac604aa05ccb3b0e9a2be2056c1210f8a17b46408f8d022a02b44088c410e7101c6038802f003a02e406b89e11032037640884e281af05ec63c80d7105502e6038817b005e02e405f89f301af0ef410640bf8002005c30680a18c824f92042d2a30e8e520a038c02f048e000400e8033005e0274038881109c6035c40c89df18b233f4336807b0efa3bb44f98647076a1894abb8187038e478203dc7c505e61dcc3ba8489218a130c521824b022a005418b832b0d3210fc421407180021f140388eed0f2e03c412c859b21064d842238115148501c600088110f8a1dcc3ba8489218a130c521808f04964e1c08a403786460282017c033000202143be801d01f201c42ee881913c231e4414862b13be2f6c4f983b5005e0e4c4088307006e19b406e834680e3000403d855f01f200bc00e80851022182c08b877d017e32844f681df01d61f34323866d00e227cc1da819b0366056a038c1071bce01c45b740bf817e041c0808dbf13ee248482785a30321045e0008eed01d6077c3c8877d083200743e686470cda1a2434286e70fda09342428101204227ca080c1071bce1a42042c001003a03e408085dd1032277c5ed8c59005e0e4c028807b029e157c40880bf060e267409084cd1e3e33f403b824f02b60212080c01d00f600bc0a780f90abe2044305811702020486603800082032fec0bd80bf0202041c3158d7f0d220c2c6e0947a817f05ec05f4117800201ec305801d102200bc0a780f90abe045c4ce87130e2a27b403b8227049e046e0ad8532822f05ec1278101017f27cc74080bf2885040600e81010dbe077470787f7061635fc083ceb5164d040633686890d0a383c00a87f705ee0c2c39c8d7f08fa16c2017c0f900f60074080877d005e00f42ee881913e627844ef83b51d0231e462c8bdb1052045c000862b17f620445da8be1060e08e4426921b0cda00e46e980f50c4500f6000855f0c1654f41c2804f2a9e134c28c8106805f0004080877d01f22fec03d801d0e3a1d4c408809d1dda55242ee802f10321b6c4ef8bdb17c20bc43588e91007a2d3a080c00101f201ec00e8c8f020205ec08785dd13e63a0408bc01d01f2177440c89df17b6204405f8306821f00042af860b070a013c7828e4509a2126407380e10ca5040607c807b0abe007404e8843062e04042ee881913be316467e866d0213093c42183170f8a0bcc3b980e709be0e2c03b41018002157c421831724a60e140278e450552302207cc01d00f60404054c0010abe17f4320876501524f942c982eb04460e4c07c846d0946416434482d31e11040600e80e300f500be5028a03195231e440c8dbf005d039e70792510029038e000855f0bfa029432080f90eca02a4344806105d609247078205062e0b3c22140c7849e1a240fe40bf9032278463080ed13be31e46df8c59164e2ca45978e91299e027a03dc033000200745fd807b0172005c40c89e113be27ac6308c7918b222540768287018e1df406b8c8f0e26301c4ce80bf089e01dc954824502de32741de814b1d7a088206bc0171032278463c82870efa277c62c80c713d622545fd81ed003a37243e287f506163d5203dc01d031202e400b881913c2277c63c8c59018e020400080b9002e20644ef8c59018e27a465a8bdb003a06245fd80d7036a02740de8123198e01ea06bc0171032277c62c80c713c231e40f6801d031636fa063c125167102fe3e285ed0f223e340a1873909720ba205cc811003902de5728dff15bd01ee00b881913be2f6c62c89e118f22dbc5b18b651be6541c76d950b20761024207808902790076019801c805f2b6c2e98b28803b000400e81af005e01ec0e4825d19d2098c36d8a051952223ca9e81d480f7000400e81af018206e4017825d19d2149413181d50db628143a0892103024fa4704816c806b2d5c2ef8ae8803b00040178035003a2e6c52a8b3916be2fec3a18b0b19d22e8403d8741111e2d340a88af080f71bc419183bd13c2277c4368c791256416c5ed8dbf073215947ad814b03e61d6200ec035003a2cc45ab80b9172a01ec5b381671c963a5c2e2812f0f761ef406381a7154101ee00e8b31077a00d45ab8bfb00f61a9c2cf8683016e27c449b89df29fa10bc6b388190c56072c5a285bf22d902e6000801d16620c8c01a8b5717f6)) (q (ReplayFast.packedGroup 6 0x27844ef89e918f2316463e8cb5024601d4047817b00fe27cc31580fb0d46158c5f781ad01221cec5c683cf0ff9024601a802d06d220644ef8c592cd20184158807513c231e4047807f0c5656e400d80fb0d46158c63e81ad13d232d409180bc811f029400e4075806a0da4016881913c231e403082b1021e01d403f4035805a01840aa873b006901d6b34802d2b7201960f6810680c300cc1b495b900360074003817b00c202442af85fd00ca2ee44f989e113be0ed463c8c5900fe04ec315873b173633f4336813f02c1019600d827d0e760daa030c0072b72487c00e85eb0122157c0a0873305d6018403a8133011e007414d812500ca278a048c09113c2277c63c8c5902761cec5228b9b172a2e0467e803f2a16533c35f409180362ee41e2809082271ecc11c88fc8073006c5708039022505ce00d8aeb16d20ffc08280391096377c17886b082e3006c00e816702df17ec0908393025a01dc0788126814305343c880a503da0612022c64909c2188201cc01b039a0ff4022842f076a032401c40678f2245e40a68095014a0284033867f0c521434096416996be0ffc99c416781c2012420b8ca101e204ca0a8c1510b3500fe200803e814b0294092809506c202920b0d045040218920afd1950ebd056e10d824b02220052058d2a519f9001e00e8007016105660b1921b10e24b4c24c821a82af03ec1f24035803600d20aac01b2a7d02c60588095025a0ec48e5812e82a702c404a812d208a0ec4033829f042d04ee5c58b931ae62e32003c01d0036001c09d80b1012a04b403b83ad01e209648ac41518c92096409980f700ed000616680008027004c000403980720002032c0650001053667480008297094c000405580aa00020a4c1b30001051e0da8000828b30d400041438da60002047c08f000105063b28000827b47dc0004029a8fa0002011c023005104eea758000826f509c0004135a66e0002099d325000104be2518000825b46ac000412ba0e60002078c0f1000104a61a58000824f0d1c00040d980460362092c3d9000104661ed8000822b0d0c00040f98682000207bc22f000103be113800081d708a400040e1845a000206ec21f000103561c28000803700cc00d40a183da02548bc8175047a19fc3b8862880370004050801d0036048407080dd23ee000e06a824f0e26000c135853281c3006c00e80690142048406a810081bb000460380ef0bf646ac0d240d580021e4465083db02ba03ac0d99124817b31645b38b57172a158c64b87fd0f0e5332050c01d0036028402bc12100ae029612780028143006c00e800103da54f402b879101b60254753817501c216443b640578002267460391ab00ee057407581b328c1006e00d80fd0036015c12340998142000202bc0570036026434883691032278463c801d008e487c40880a5105201fc3be814e814b0da440c89e118c203b44ef8c5918f20074315800302f627cc0f380a5013f31641b48749160a2beca67809e814b2d945c683cf013f04bc04f40038006000204cc01b003a011c90f88110131026e3be814f02f502660f385c52459000e04a800280af006c12381ed003600740238369243e062c0c6881913c231e441492a30e9204d457c4037806e2bea023c00101de1814a9a859904b219242318077264a088c10d87a08037006c07f80470132030407b40478132000401181b1035e007408e81b503920da414e901f13c2277c4f58c6118b22f6c06a889519fa3b74663884b193a2044336816904c6051404a80568037011c00d8e3300020074003817b014a0da4adc80dd102220644f989e113be0f441e78c6118f2316463e80ed00fe037c31b808300e21d1c67e8b8d16ca19ec2b1809b044101c662c8b3d168e3a445f78220800f0004a758095049e000e001800709be09d200dc001003a011c0528385009e0304305855f2a923c14aa784d300ee111c12783eb003602f40698f3301f20aec203821f028e0d1406483b5000205ec027860b0abe134c22780c1014a0ac403886a30ac61614666882a817b1a0c31040718002030405282b100e20b6a00dc001070a013caa7954900ee030400d809501f2034a023c047017a0216a12811506d2021408bc81918f601fa08ad42503da0da404295b910320c0c4f0877d1c59036e0008095022902f60008385003a00bc83980bf076a46ac058817b06d227ca023c001003a047425581b501b629545c982bd16be0f045c48369017a27844ef89e918c231e45ed8e1304ce375c8a1882d00fe1e2402f808b076a02544618969008e0eb4206870307e207442b185672031036e0008385009e553c0da81ed003a045c06d810702f60464408805d1c8a0aac4f183b50e6227cc4f88467204904660878ed900fd041e000801d012a045400e8095020e0ec482283ad193e107431481c30ee213943b780bb086d036e00081b516a60ac4408945501b5045e0c689d6822b0a9c66091ab0f2a123a087d2a30e76095a083c001003a0ed48d5855b003a02543ca84df0a021fcc314862b0f6619b470040f98c861a1426e8622818f029400040c1800255240878eed007902ee5ec800080e302ec000401d86d20072034d53d000100de57f842115f100be1568000803b00cc017801d00d200dc0c08121035e030403881c91ace176c4ef8f8b18b22f6c3368bd1046e) (ReplayFast.packedGroup 6 0xb600280a50031009e0028007001215bc00680b300e61ba406580270d4e029420d800b001e15541c4947b1796280c27c8c79299e01ba013c0050196003400d82c3004e043465b8428804f0014039804710cd006e002802d000a009c00282550036043421481d7001a02cc03986e906ea155401b8153003100de00280070012032c059841b0016003c6ce895528f6060c1e78a03141618cc07988af112a243c3b0843305c20b4200dc005003600b600680b300e61ba40658555004b001400380b30d06029420d800b001e00764aa803b1405006e0028073016621ec00280070852032c2aa802f02ca0064317800b001e51ea006c005004e001406780b300e61ba4065801b02ca0074086800d2b320b0a006c005003a033c00880b300e6003443980050abe03ec315824f05261e5c18b8dc0803b001400380090036059406580cf07f20ef405980730dd2007416185630c260ccc2e8858b13e219ec33c892d140a36fc6eb83990db6017c1768210803b001400d800d016601cc2fa868310e6157c782804f09a6111c1f58d2d0c41006e00680c7023e005e32085e902ad003600280cf002202cc0398019001a21ea008c005000e032c005800f1c99003600280cb085201cc0068005000e002408680cf07f2184c1ba8cdf240a432449d89370a0e1e2c31a892118b202241218278801b0014039814710e500260028422800f07a4002c033003600140048603000e06bc0ea8381102205b414e8171020a0a34006881880130024003800501fa03fc3a38181053a06bc00d81d501c620440e485dd02da0a344478105001b277c62c8bdb18fa212c0898dde80130014003801b10220ad2003c0330012003402c801b1e8e005c00280070c06009404786a7103227a465a812313d622544ef8bdb18b2278463c80110e3a00744088013076a05cc6eb882b007e1e1c06b8038804b006c0068f47000a001c301881913c231e40048121002204043be87911052204403040178022003405c40098012001c4ce801d025a0044006801b00250026003800d00110046003800d003605bc00e400780660034002801b0d22001c0bd80110bba079c7a389f31032045c4f089df030620446308c7918b203b404f83cf16ca2e3401f80d68023003400d8f47000e05ec3488247000a2044054801713e620641da89df025e31648e580b118261d240534007801a1a44002801b1022001c2ee8f47011e206401b89e90e92384c95192a509490036002880d001a0384615801d00921e940998167003603d408c814d02420044941946080230074006800500921df400d86031772278463c882901c21e940998c2b026a05340b3881101220182006c0330036001400685dd008605ec00880df005a0e04447811713e627a431b8639079e32d44088123010638cc016888f13be316403883ff0e8e212c5c6806b16c90046021817b0036001400685dd04aa1c7425583751772045c4f989e113be27a40c189a718b22f6c65a812300a2018435380650c6e0f3c0318083004a26544db874f00222e8460b86eb13a228bc011802b0e1d004600d8bdb18b20ffc67e884b193a01d4008867d019a05aa03acaeb15c201ae748866280cb006c1ba80050e3a2b7c5af8b59169e0ffc01f8e91157a2f3464e8087064a382a030c01b06ea00142ee8bb913d232d409189df18fa31644f08c7913e60af413980b7276232dc7488105079e2d4c61e8a3f0ff90146408800480870034002801d013a02940328084805b006c0558ae6801b001400d800710220dd40068117002e038c306400d80360074002800706ea05ec408856f0c56003402980bf177227cc4f483b503060f3c65a80290246058c0ae802d0d4e0e9c27a8077062e052c124815a805b001400e80070052058c7078811003607b41a683490cc21a7c2a18f0f13c6130c18b82aa801b006c1ba8005003a038c0f6801713e60ed401481631c1e00342cb81270252166c260826f0ff50036002801d01e2003407580dd00ee086c270844c801b001400e81631c1e01340ac873704d20032014d045075a327c3124005806600b400d801d000a07540dc81af0e8603940b3814d0392098c14e8c5d111d002600d801d02861e444ce8ea7025a01dc1c98144800b01ac03080c500363d1c016801d00a200a40048013003a04b432180048013007400480c5005a006c03e8043203e27846308c79105a20a41da877d1d4e01d400d801d019203d42c482dd1f9500a600e81430f22025406d80a5133a3a9c8bc81ed005201dc18c817501763c342dd4051803a0024062802d0c5618bc03e80a501220014094814905ba057410d8ca11d4d00162af801b00a200740968125000a1e9442e80ef1d4e3e0436382ba8123006c00e80f502c20454002406b805a0384030801b003a024403580bd0c8604cc82f8716817b038400d801d017a04a407a8160817b00740708119185501ae0168061012200740a680e10036157c00281290e2e03d482283ad0a66068412787df00d5001600e812502320012048c01b00c2010c016814d01c22ee44f089df18c231e462c8169012220b41da81290a261c5a048c0610036010c5dc89df18b205a413982bd0c5e042a03ac1490252086c07b946080c300b400e8167018a11c40a8803581e203a2016c033006a0da40168061056256e400d96691032))) (q (q (ReplayFast.packedGroup 5 0xd40188a05140631e451789d1299e0342018c0050012001c2aa80cb193a3a4401681bf010600c48a694ce806b081c10592d3015d00be00280070012135c20d855502ca0b0c2b180cb00e600bc22a857b28f63ce46cf87bd0f7619ec02d402f800a001c26b841b0aaa0b0c0658073005201fc79c89f70b462992014c005000e00242aa82c302ca18dc31c80290e1e096c1098261007a020c471802d140a282c490889505420d5a016c005019601ac1c44029800a001c2aa82c3019626944d68c59112a0e2464e8e91061e1ef401e8210804f001400384d7019e184c8a68080804b0014003800d0182182c2af8033019602940a780cf1dda0e746f34021800e0014214800d002e00cc00c81650c5e01fc4f88c5913f6384c00ec811000e00140b284290c5e032c161808d00f207ac21340178066005c2fd812100ee00d412c859b08d6007408d81c10291007600680170312006e05080ac802f00cc0028021003a006c039800d002e01b41aa80530c0e0014006806d0c8204c470780a50016009c01280dd0986112c9694025800a15540658025043600a2013c00d0c82044400a83150496017413d887101f2111c2cd4025800e0ed40968aa50cda011415d4021800a032c00d810d001a10a465b87f8803b001400380090196006c08680730ade033c00e86a7077a00441618c77123e31e44958dbf299e23ec74a878902ee0e9a00ec007000a10a4067801b021a003463a87f8803700cc04c8005003a006c2248073008e05fa00ec007000a006c06580cf07f20ef40f6800d031621fc552401b8132001c00280d5019600340a381ed025600bc2aa83b5011a2a943be830300150046408800d80660032007c12d075a057407a813700ed003608f8007000a003406580b30022019c20d800b001e1bc400d81650aaa51ec01280208037001400680110166059c05a8448802300140678011000e001406580cf07f20ef400680b30f22053422482d90c2616b411f8139187d003600280b300e621ec00280b3019601cc00d8027001a00b420d800b001e00dc16181650ac61ba401c810d09e6040c67c803b003a084201dc005000e05942b18cf90016106c03986e9128e00ec01e807f13ee27e472a89bd02be36f201ec007001218dc31c80888077001c002800b083601cc37494cf079e27e44f882e5137a316415b875f1d5e13dc051401d800e0b7c2008201003900e600280b3001a009c016800b003601cc065800f0e7a0d5420d80370abe03540698f05009e182c13b803d0aaa0e2404b86850a8a111c69687f71416471415d830b112a072c06e8431076a013201bc005058605942b186e90125) (ReplayFast.packedGroup 4 0xc9400f8027005a198c1128a0517961104873401f800a155406589f713e2248467a8c5906ae16bc00f8388804700140038165299e009c011802b19b600b2018c0071b864fa2017c005000e00842af800d0efa002c04d82f301ce210c34483170211009e0038009299e375c49a8082802b001400380210066032c039801702ca003438e811d00220b0c2b1801506aa01042e18555004e1d4c3e280a5004a033c22482d9005e0a0c3ba877d24ee379c72681ab0cf20bb4061402f800e001406783bd0c26294c1cc830d125a24ac1528a031939009e00280070aaa05942b180cb00e6106c00584d7005218dc31c8027299e27dc4f88e5511d631642c28327005a22e406c4027800a00240b285630116020c45e802d140a280c72a8a2f01b21612012c005000e00cc16180cb001a1c743a980a5019e184c1de80250efa49dc6df8de71c9a06ac4f88679018624a41768398804b029400687c500f606ec1004015800e001400b816500220b0c2b18033023a008435380cb00e6003406084490136155416c80250836135c013802f002a00a600280070012135c20d81650ac601cc03f947b1e7227dc3de87bb0cf60e8c0df4015800a001c16c84490abe003400b81650586158c01986a70c5618dc31c80290afe04c422784550432127424c801505be)) (q (ReplayFast.packedGroup 3 0x20ac6df83b5019e0574007813128c2068402a401d802a00240068791029a053a00cc007000a00240068121133a01dc00a855f0196182c02b80690f9a033c3368de70efa053c00540158066001c00280170032002c0b284290c5e20a44fd8e1313e2316400e800c8013001c0028073002e059400680330196008400a810d0bba004416185630aaa0dd4082800906aa009420d800b09ae00a46ee86370c720c9c1928607000a005c0b28563001a095400f8022804b00141aa80250c0d0026002800900220b0c00a810d020a0dd401985550196005c00685dd02ca158c081802100e600bc01880cf014a106c26b8ddd064e) (q (ReplayFast.packedGroup 2 0x3c0058019000604c416b810d00960414009801f1d4500660028007001e002c20d8555002e059400882c30ac6032c0678613077a36fc72689f713e223ac494875d0731003e000800d00360022000c007000a00240068121002a093c00b816500220b0c2b1899d00ee000400c810d0c06041400e800b003e) (ReplayFast.packedGroup 1 0x660014003801702ca00441618563002a00240068121049e00041aa813d0b86))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458773 : (runProg 6 (evenMask 217) (s2458773,get4 s2458773 0) p2458773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h32 h45 h52 h58 h59 h61 h64 h120 h122 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458773 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2927 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z3881,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1543 32),Z2262⟩,⟨⟨(R u7 Z295 7),Z3320,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1003 u116 116),Z3964,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1749,(R Z2408 u45 45)⟩,⟨⟨(R u27 Z480 27),Z3521,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1152 71),Z4041,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),(R u52 Z2545 52)⟩,⟨⟨(R u6 Z651 6),Z3721,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u32 Z1394 32),Z4141,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R Z2138 u58 58),Z2759⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3097,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3905,Z875,Z875⟩,(R u32 Z1588 32),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3372,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3982,Z1041,Z1041⟩,Z1784,Z2432⟩,⟨⟨Z534,Z3575,Z534,Z534⟩,⟨(R u57 Z1226 57),Z4061,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1962 7),(R u52 Z2600 52)⟩,⟨⟨(R u7 Z691 7),Z3771,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1454 u61 61),Z4161,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2171,Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z913 27),Z3925,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1653 1),Z2356⟩,⟨⟨(R u65 Z396 65),Z3422,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z4002,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1836,Z2463⟩,⟨⟨Z574,Z3620,Z574,Z574⟩,⟨Z1309,Z4105,Z1309,Z1309⟩,(R u71 Z2000 71),(R u52 Z2655 52)⟩,⟨⟨(R u71 Z727 71),Z3810,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2224,Z2824⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3257,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u52 Z964 52),Z3944,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1718,Z2376⟩,⟨⟨Z450,Z3469,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4022,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1883,Z2484⟩,⟨⟨Z619,Z3665,Z619,Z619⟩,⟨(R u27 Z1378 27),(R Z4123 u45 45),(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2059,(R Z2722 u61 61)⟩,⟨⟨(R Z786 u96 96),Z3859,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1517,Z2240,(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u123 (R u121 Z3027 121) 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3885,Z847,Z847⟩,(R u27 Z1547 27),Z2266⟩,⟨⟨(R u71 Z301 71),Z3327,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z3968,Z1013,Z1013⟩,Z1757,Z2412⟩,⟨⟨(R u27 Z493 27),Z3546,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1158,Z4046,Z1158,Z1158⟩,(R u70 Z1935 70),(R u52 Z2553 52)⟩,⟨⟨(R u70 Z664 70),Z3746,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1417,Z4146,Z1417,Z1417⟩,(R Z2143 u58 58),Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3911,Z882,Z882⟩,(R u32 Z1601 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3378,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3988,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1798,Z2436⟩,⟨⟨Z550,Z3589,Z550,Z550⟩,⟨(R u57 Z1234 57),Z4080,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1971 7),Z2607⟩,⟨⟨(R u7 Z700 7),Z3778,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1475 u89 89),Z2188,(R u120 Z2793 120)⟩⟩,⟨⟨⟨Z161,(R (R (R Z3232 u59 59) u61 61) u64 64),Z161,Z161⟩,⟨Z928,Z3929,Z928,Z928⟩,(R u65 Z1673 65),Z2360⟩,⟨⟨Z421,Z3432,Z421,Z421⟩,⟨(R u70 Z1086 70),Z4006,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1846 u116 116),Z2469⟩,⟨⟨Z578,Z3632,Z578,Z578⟩,⟨(R (R Z1319 u89 89) u122 122),Z4110,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2005,(R u52 Z2662 52)⟩,⟨⟨Z735,Z3823,Z735,Z735⟩,(R u32 Z1492 32),Z2228,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3293,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z3948,Z982,Z982⟩,Z1725,Z2380⟩,⟨⟨Z457,Z3481,Z457,Z457⟩,⟨(R u7 Z1122 7),Z4026,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1890,(R u57 Z2490 57)⟩,⟨⟨(R Z628 u69 69),Z3690,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u32 (R u27 Z1382 27) 32),Z4127,(R u32 (R u27 Z1382 27) 32),(R u32 (R u27 Z1382 27) 32)⟩,(R u57 Z2078 57),(R Z2726 u61 61)⟩,⟨⟨(R Z791 u96 96),Z3863,(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1529 u96 96),Z2250,(R u120 Z2894 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u123 (R u121 Z3039 121) 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3897,Z856,Z856⟩,(R u27 Z1553 27),Z2270⟩,⟨⟨(R u71 Z309 71),Z3335,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3974,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1769,Z2416⟩,⟨⟨Z507,Z3563,Z507,Z507⟩,⟨(R Z1186 u56 56),Z4052,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1944 70),Z2586⟩,⟨⟨(R u70 Z673 70),Z3754,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1424 u91 91) u96 96),Z4151,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,Z2161,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z3917,Z892,Z892⟩,(R (R u32 Z1611 32) u64 64),Z2342⟩,⟨⟨(R u1 Z370 1),Z3385,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z3994,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1803,Z2444⟩,⟨⟨Z561,Z3598,Z561,Z561⟩,⟨Z1277,Z4084,Z1277,Z1277⟩,(R u7 Z1978 7),(R u123 Z2637 123)⟩,⟨⟨(R u7 Z706 7),Z3787,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1479 u89 89) u125 125),(R Z2195 u59 59),Z2804⟩⟩,⟨⟨⟨Z188,(R (R Z3236 u59 59) u64 64),Z188,Z188⟩,⟨(R Z949 u91 91),Z3935,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1695,Z2365⟩,⟨⟨Z433,Z3439,Z433,Z433⟩,⟨(R u70 Z1095 70),Z4012,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1850 u116 116),Z2473⟩,⟨⟨(R (R Z605 u5 5) u45 45),Z3642,(R (R Z605 u5 5) u45 45),(R (R Z605 u5 5) u45 45)⟩,⟨(R (R u27 Z1344 27) u59 59),(R Z4114 u45 45),(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R Z2034 u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u32 Z749 32),Z3833,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1497 32),Z2232,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z3301 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,Z3956,Z989,Z989⟩,Z1733,Z2388⟩,⟨⟨Z466,Z3498,Z466,Z466⟩,⟨(R u7 Z1129 7),Z4031,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z635 6),Z3707,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 Z1386 32),(R Z4132 u45 45),(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2118,Z2742⟩,⟨⟨(R u1 Z802 1),Z3873,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,Z2254,(R u120 Z2905 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3901,Z866,Z866⟩,(R (R Z1582 u91 91) u96 96),Z2304⟩,⟨⟨(R u71 Z313 71),Z3351,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z3978,Z1034,Z1034⟩,Z1775,Z2421⟩,⟨⟨(R Z525 u91 91),Z3569,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1210 u96 96),Z4056,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1950 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3759,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1450 u61 61),Z4156,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2167 u105 105) u122 122),Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3200,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,(R Z3921 u45 45),Z898,Z898⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨(R u1 Z379 1),Z3412,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1065 6),(R Z3998 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1826,(R Z2459 u64 64)⟩,⟨⟨Z568,Z3615,Z568,Z568⟩,⟨(R Z1293 u58 58),Z4089,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1993 71),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u71 Z720 71),Z3801,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1483 32),(R u123 Z2215 123),Z2819⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3245,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,Z3940,Z954,Z954⟩,Z1707,Z2369⟩,⟨⟨Z442,Z3446,Z442,Z442⟩,⟨(R u70 Z1102 70),Z4016,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1874 u5 5) u45 45),Z2477⟩,⟨⟨Z612,Z3654,Z612,Z612⟩,⟨(R (R u27 Z1348 27) u59 59),Z4118,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2048,Z2707⟩,⟨⟨Z761,Z3840,Z761,Z761⟩,Z1512,Z2236,Z2845⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3313 u96 96),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z999 u116 116),Z3960,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1744,Z2399⟩,⟨⟨Z473,Z3510,Z473,Z473⟩,⟨(R u71 Z1144 71),Z4037,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1914 6),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z644 6),Z3715,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,(R Z4137 u45 45),Z1390,Z1390⟩,Z2124,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z809 1),Z3877,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1538 32),Z2258,(R u120 Z2909 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2928 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z830 65),Z3882,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1544 32),Z2263⟩,⟨⟨(R u7 Z296 7),Z3321,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3965,Z1004,Z1004⟩,Z1751,Z2409⟩,⟨⟨Z481,Z3522,Z481,Z481⟩,⟨(R u71 Z1153 71),Z4042,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1923 6),Z2547⟩,⟨⟨(R u6 Z653 6),Z3722,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4142,Z1395,Z1395⟩,(R Z2140 u58 58),Z2760⟩⟩,⟨⟨⟨Z35,(R (R Z3104 u116 116) u122 122),Z35,Z35⟩,⟨Z876,Z3906,Z876,Z876⟩,(R u32 Z1590 32),(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3373,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3983,Z1043,Z1043⟩,Z1794,Z2433⟩,⟨⟨Z537,Z3577,Z537,Z537⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4062,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1965 7),(R u52 Z2601 52)⟩,⟨⟨(R u7 Z694 7),Z3773,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1456,Z4165,Z1456,Z1456⟩,Z2177,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z916 27),Z3926,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u1 Z1656 1),Z2357⟩,⟨⟨(R u65 Z399 65),Z3424,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z4003,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1838,Z2464⟩,⟨⟨Z575,Z3623,Z575,Z575⟩,⟨Z1312,Z4106,Z1312,Z1312⟩,(R u71 Z2002 71),(R u52 Z2656 52)⟩,⟨⟨(R u71 Z729 71),Z3811,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,Z2225,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3261 u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u52 Z970 52),Z3945,(R u52 Z970 52),(R u52 Z970 52)⟩,Z1721,Z2377⟩,⟨⟨Z451,Z3470,Z451,Z451⟩,⟨(R u7 Z1116 7),(R Z4023 u45 45),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1884,Z2485⟩,⟨⟨Z622,Z3670,Z622,Z622⟩,⟨(R u27 Z1379 27),Z4124,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u57 Z2067 57),Z2723⟩,⟨⟨Z787,Z3860,Z787,Z787⟩,Z1525,Z2241,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u123 (R u121 Z3028 121) 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3886,Z849,Z849⟩,Z1549,Z2267⟩,⟨⟨(R u71 Z302 71),Z3328,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1017,Z3969,Z1017,Z1017⟩,Z1760,Z2413⟩,⟨⟨Z496,Z3547,Z496,Z496⟩,⟨Z1163,Z4047,Z1163,Z1163⟩,(R u70 Z1938 70),(R u52 Z2554 52)⟩,⟨⟨(R u70 Z667 70),Z3749,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1421,Z4147,Z1421,Z1421⟩,Z2154,Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3912,Z884,Z884⟩,(R u32 Z1608 32),Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3380,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3991,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1799,Z2437⟩,⟨⟨Z551,Z3591,Z551,Z551⟩,⟨(R u57 Z1235 57),(R Z4081 u45 45),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1973 7),Z2610⟩,⟨⟨(R u7 Z701 7),Z3780,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1476 u89 89) u125 125),(R Z2191 u59 59),(R u120 Z2794 120)⟩⟩,⟨⟨⟨Z162,(R (R (R Z3233 u59 59) u61 61) u64 64),Z162,Z162⟩,⟨Z931,Z3930,Z931,Z931⟩,(R u65 Z1679 65),Z2361⟩,⟨⟨Z424,Z3433,Z424,Z424⟩,⟨(R u70 Z1089 70),Z4009,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1847,Z2470⟩,⟨⟨Z579,Z3633,Z579,Z579⟩,⟨(R (R Z1320 u89 89) u122 122),Z4111,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2011,(R u52 Z2663 52)⟩,⟨⟨Z739,Z3824,Z739,Z739⟩,(R u32 Z1493 32),Z2229,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z3295 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z983,Z3951,Z983,Z983⟩,Z1727,Z2381⟩,⟨⟨Z459,Z3486,Z459,Z459⟩,⟨(R u7 Z1124 7),Z4027,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1892,(R u57 Z2493 57)⟩,⟨⟨(R Z630 u69 69),Z3691,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1383 27),Z4129,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u57 Z2080 57),Z2729⟩,⟨⟨Z792,Z3864,Z792,Z792⟩,(R Z1530 u96 96),Z2251,(R u120 Z2899 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u123 (R Z3050 u91 91) 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3898,Z858,Z858⟩,Z1575,Z2272⟩,⟨⟨(R u71 Z310 71),Z3337,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3975,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1772,Z2418⟩,⟨⟨Z513,Z3564,Z513,Z513⟩,⟨(R u120 Z1193 120),Z4053,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1946 70),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3756,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1426 u91 91) u96 96),Z4152,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,(R (R Z2164 u105 105) u122 122),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z3918,Z894,Z894⟩,(R (R u32 Z1612 32) u64 64),Z2343⟩,⟨⟨(R u1 Z373 1),Z3386,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z3995,Z1057,Z1057⟩,Z1804,Z2448⟩,⟨⟨Z563,Z3602,Z563,Z563⟩,⟨Z1286,Z4085,Z1286,Z1286⟩,Z1979,(R u123 Z2638 123)⟩,⟨⟨Z709,Z3789,Z709,Z709⟩,(R (R Z1480 u89 89) u125 125),(R Z2196 u59 59),Z2806⟩⟩,⟨⟨⟨Z189,(R (R Z3237 u59 59) u61 61),Z189,Z189⟩,⟨(R Z950 u91 91),Z3936,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1698,Z2366⟩,⟨⟨Z434,Z3441,Z434,Z434⟩,⟨(R u70 Z1097 70),Z4013,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1851 u116 116),Z2474⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3644,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4115,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z2042,Z2700⟩,⟨⟨(R u32 Z751 32),Z3835,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1499,Z2233,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3302,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z991,Z3957,Z991,Z991⟩,Z1736,Z2389⟩,⟨⟨Z468,Z3500,Z468,Z468⟩,⟨(R u7 Z1130 7),Z4032,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1902 u69 69),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 Z1387 32),(R Z4133 u45 45),(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2119,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3874,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 (R u27 Z1535 27) 32),Z2255,(R u120 (R Z2906 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 Z3084 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3902,Z868,Z868⟩,(R (R Z1583 u91 91) u96 96),Z2306⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3352,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z3979,Z1035,Z1035⟩,Z1777,Z2422⟩,⟨⟨(R Z526 u91 91),Z3570,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4057,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1951 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z682,Z3760,Z682,Z682⟩,⟨(R Z1451 u61 61),Z4157,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2168 u105 105) u122 122),Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z900 27),(R Z3922 u45 45),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1647 1),(R Z2351 u45 45)⟩,⟨⟨(R u1 Z382 1),Z3413,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1067 6),Z3999,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1827,(R Z2460 u64 64)⟩,⟨⟨Z569,Z3616,Z569,Z569⟩,⟨(R Z1294 u58 58),Z4102,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1994 71),(R u52 Z2649 52)⟩,⟨⟨(R u71 Z721 71),Z3803,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1484 32),(R u123 Z2216 123),Z2820⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3247,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u52 Z955 52),Z3941,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1710,Z2371⟩,⟨⟨Z443,Z3452,Z443,Z443⟩,⟨(R u70 Z1103 70),Z4018,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1876 u5 5) u45 45),Z2481⟩,⟨⟨Z613,Z3656,Z613,Z613⟩,⟨Z1375,Z4120,Z1375,Z1375⟩,(R u120 Z2049 120),Z2710⟩,⟨⟨Z769,Z3841,Z769,Z769⟩,Z1513,Z2237,Z2846⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3317,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1000 u116 116),(R Z3961 u45 45),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1745,Z2401⟩,⟨⟨Z474,Z3512,Z474,Z474⟩,⟨(R u71 Z1146 71),Z4038,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1915 6),Z2511⟩,⟨⟨(R u6 Z647 6),Z3716,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1391,(R Z4138 u45 45),Z1391,Z1391⟩,Z2128,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3878,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 (R u27 Z1539 27) 32),Z2259,(R u120 (R Z2910 u116 116) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3883,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u27 Z1545 27),Z2264⟩,⟨⟨(R u7 Z297 7),Z3323,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1006,Z3966,Z1006,Z1006⟩,Z1752,Z2410⟩,⟨⟨(R u27 Z484 27),Z3524,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1155 71),Z4043,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1924 6),Z2548⟩,⟨⟨Z656,Z3742,Z656,Z656⟩,⟨Z1415,Z4144,Z1415,Z1415⟩,(R Z2141 u58 58),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3158,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3907,Z878,Z878⟩,(R u32 Z1593 32),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3375,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3984,Z1045,Z1045⟩,Z1795,Z2434⟩,⟨⟨Z540,Z3578,Z540,Z540⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4078,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1967 7),(R u52 Z2604 52)⟩,⟨⟨(R u7 Z695 7),Z3775,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1462,Z4166,Z1462,Z1462⟩,Z2183,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3211,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3927,Z921,Z921⟩,Z1661,Z2358⟩,⟨⟨(R u65 Z405 65),Z3425,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z4004,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1840,Z2466⟩,⟨⟨Z576,Z3627,Z576,Z576⟩,⟨(R (R Z1317 u89 89) u122 122),Z4107,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z2003 71),(R u52 Z2657 52)⟩,⟨⟨(R u71 Z730 71),Z3816,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,Z2226,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3291,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z972,Z3946,Z972,Z972⟩,Z1722,Z2378⟩,⟨⟨Z453,Z3472,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4024,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1886,Z2486⟩,⟨⟨Z625,Z3686,Z625,Z625⟩,⟨(R u32 (R u27 Z1380 27) 32),Z4125,(R u32 (R u27 Z1380 27) 32),(R u32 (R u27 Z1380 27) 32)⟩,(R u57 Z2072 57),(R Z2724 u61 61)⟩,⟨⟨(R Z789 u96 96),Z3861,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1526,Z2242,(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u123 (R u121 Z3036 121) 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z850,Z3895,Z850,Z850⟩,Z1550,Z2268⟩,⟨⟨(R u71 Z303 71),Z3331,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z3970,Z1019,Z1019⟩,Z1763,Z2414⟩,⟨⟨Z501,Z3548,Z501,Z501⟩,⟨(R u32 Z1168 32),Z4049,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1940 70),(R u52 Z2557 52)⟩,⟨⟨(R u70 Z668 70),Z3750,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1422 u91 91) u96 96),Z4148,(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,Z2156,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z3915,Z886,Z886⟩,(R (R u32 Z1609 32) u64 64),Z2340⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3382,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z3992,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1800,Z2439⟩,⟨⟨Z552,Z3593,Z552,Z552⟩,⟨Z1269,Z4082,Z1269,Z1269⟩,(R u7 Z1976 7),Z2613⟩,⟨⟨(R u7 Z703 7),Z3783,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1477 u89 89) u125 125),(R Z2193 u59 59),Z2796⟩⟩,⟨⟨⟨Z164,(R (R (R Z3234 u59 59) u61 61) u64 64),Z164,Z164⟩,⟨Z937,Z3933,Z937,Z937⟩,(R (R Z1687 u105 105) u113 113),Z2362⟩,⟨⟨Z425,Z3434,Z425,Z425⟩,⟨(R u70 Z1091 70),Z4010,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1848 u116 116),Z2471⟩,⟨⟨Z580,Z3635,Z580,Z580⟩,⟨(R Z1321 u122 122),Z4112,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2016,(R u52 Z2667 52)⟩,⟨⟨(R u32 Z745 32),Z3825,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1494 32),Z2230,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3296,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z985,Z3952,Z985,Z985⟩,Z1730,Z2382⟩,⟨⟨Z460,Z3488,Z460,Z460⟩,⟨(R u7 Z1126 7),Z4029,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,(R u57 Z2496 57)⟩,⟨⟨(R Z631 u69 69),Z3696,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u27 Z1384 27),Z4130,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R Z2086 u45 45),Z2730⟩,⟨⟨(R u1 Z795 1),Z3866,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1531 u96 96),Z2252,(R u120 Z2900 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3899,Z860,Z860⟩,Z1576,Z2273⟩,⟨⟨(R u71 Z311 71),Z3339,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1028 u5 5),Z3976,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1773,Z2419⟩,⟨⟨(R Z521 u91 91),Z3566,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u120 Z1196 120),(R Z4054 u45 45),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1947 70),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3757,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1428,Z4153,Z1428,Z1428⟩,(R Z2165 u105 105),(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z88,Z3198,Z88,Z88⟩,⟨Z896,Z3919,Z896,Z896⟩,(R (R u32 Z1613 32) u64 64),Z2345⟩,⟨⟨(R u1 Z376 1),Z3388,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z3996,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u52 Z1818 52),(R Z2456 u64 64)⟩,⟨⟨Z566,Z3613,Z566,Z566⟩,⟨(R Z1291 u58 58),Z4087,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1988 71),Z2639⟩,⟨⟨(R u71 Z714 71),Z3794,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2201,Z2817⟩⟩,⟨⟨⟨Z190,(R u123 Z3243 123),Z190,Z190⟩,⟨Z951,Z3937,Z951,Z951⟩,Z1701,Z2367⟩,⟨⟨Z437,Z3443,Z437,Z437⟩,⟨(R u70 Z1099 70),Z4014,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1852,Z2475⟩,⟨⟨Z609,Z3647,Z609,Z609⟩,⟨(R (R u27 Z1346 27) u59 59),Z4116,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u120 Z2043 120),Z2701⟩,⟨⟨(R u32 Z755 32),Z3837,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1500,Z2234,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3304 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,Z3958,Z994,Z994⟩,Z1741,Z2390⟩,⟨⟨Z469,Z3501,Z469,Z469⟩,⟨(R u71 Z1139 71),Z4034,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1905,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z641 6),Z3710,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u32 Z1388 32),(R Z4134 u45 45),(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2121,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3875,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1536 32),Z2256,(R u120 (R Z2907 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 Z3085 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3903,Z872,Z872⟩,(R (R Z1585 u91 91) u96 96),Z2311⟩,⟨⟨Z315,Z3353,Z315,Z315⟩,⟨Z1037,Z3980,Z1037,Z1037⟩,Z1778,Z2424⟩,⟨⟨Z527,Z3572,Z527,Z527⟩,⟨(R u57 Z1223 57),Z4058,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1952,Z2594⟩,⟨⟨Z686,Z3762,Z686,Z686⟩,⟨(R Z1452 u61 61),Z4159,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2169 u122 122),Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z903 27),Z3923,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1649 1),(R Z2353 u45 45)⟩,⟨⟨(R u1 Z383 1),Z3415,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z4000,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1829,(R Z2461 u64 64)⟩,⟨⟨Z570,Z3618,Z570,Z570⟩,⟨(R Z1295 u58 58),Z4103,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1997 71),(R u52 Z2650 52)⟩,⟨⟨(R u71 Z723 71),Z3806,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1485 32),(R Z2218 u105 105),Z2821⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u123 Z3254 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z957,Z3942,Z957,Z957⟩,Z1715,Z2372⟩,⟨⟨Z446,Z3458,Z446,Z446⟩,⟨Z1105,Z4020,Z1105,Z1105⟩,Z1880,Z2482⟩,⟨⟨Z616,Z3661,Z616,Z616⟩,⟨(R u32 (R u27 Z1376 27) 32),Z4121,(R u32 (R u27 Z1376 27) 32),(R u32 (R u27 Z1376 27) 32)⟩,(R u120 Z2051 120),Z2713⟩,⟨⟨Z772,Z3854,Z772,Z772⟩,Z1514,Z2238,Z2847⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3318,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1001 u116 116),(R Z3962 u45 45),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1746,(R Z2404 u45 45)⟩,⟨⟨(R u27 Z477 27),Z3517,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1148 71),(R Z4039 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1918 6),Z2541⟩,⟨⟨(R u6 Z648 6),Z3718,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u32 Z1392 32),(R Z4139 u45 45),(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2130,Z2753⟩,⟨⟨Z814,Z3879,Z814,Z814⟩,(R u32 (R u27 Z1540 27) 32),Z2260,(R u120 (R Z2911 u116 116) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u123 (R u121 Z3026 121) 123),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3884,Z845,Z845⟩,(R u27 Z1546 27),Z2265⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3324,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1011,Z3967,Z1011,Z1011⟩,Z1754,Z2411⟩,⟨⟨(R u27 Z490 27),Z3545,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1156 71),Z4045,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1925 6),Z2551⟩,⟨⟨(R u70 Z661 70),Z3743,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1416,Z4145,Z1416,Z1416⟩,(R Z2142 u58 58),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3178,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z3908,Z880,Z880⟩,(R u32 Z1599 32),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3376,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3987,Z1048,Z1048⟩,Z1797,Z2435⟩,⟨⟨Z548,Z3579,Z548,Z548⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4079,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1968 7),Z2606⟩,⟨⟨(R u7 Z697 7),Z3776,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1468,Z4167,Z1468,Z1468⟩,Z2185,(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z141,Z3231,Z141,Z141⟩,⟨Z925,Z3928,Z925,Z925⟩,(R u65 Z1670 65),Z2359⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3427,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z4005,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1843,Z2467⟩,⟨⟨Z577,Z3629,Z577,Z577⟩,⟨(R (R Z1318 u89 89) u122 122),Z4108,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z2004 71),(R u52 Z2661 52)⟩,⟨⟨(R u71 Z732 71),Z3817,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,Z2227,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z3292 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z3947,Z978,Z978⟩,Z1724,Z2379⟩,⟨⟨Z454,Z3479,Z454,Z454⟩,⟨(R u7 Z1120 7),Z4025,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1889,Z2487⟩,⟨⟨(R Z627 u69 69),Z3689,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u32 (R u27 Z1381 27) 32),Z4126,(R u32 (R u27 Z1381 27) 32),(R u32 (R u27 Z1381 27) 32)⟩,(R u57 Z2074 57),(R Z2725 u61 61)⟩,⟨⟨(R Z790 u96 96),Z3862,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1528 u96 96),Z2243,(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u123 (R u121 Z3037 121) 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3896,Z854,Z854⟩,(R u27 Z1552 27),Z2269⟩,⟨⟨(R u71 Z308 71),Z3333,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z3973,Z1022,Z1022⟩,Z1768,Z2415⟩,⟨⟨Z504,Z3550,Z504,Z504⟩,⟨(R u32 Z1174 32),Z4051,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1941 70),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3753,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1423 u91 91) u96 96),Z4150,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,Z2158,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3182 u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3916,Z889,Z889⟩,(R (R u32 Z1610 32) u64 64),Z2341⟩,⟨⟨Z368,Z3384,Z368,Z368⟩,⟨(R Z1055 u69 69),Z3993,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1801,Z2442⟩,⟨⟨Z553,Z3596,Z553,Z553⟩,⟨Z1274,Z4083,Z1274,Z1274⟩,(R u7 Z1977 7),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3786,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R Z2194 u59 59),Z2797⟩⟩,⟨⟨⟨Z187,(R (R Z3235 u61 61) u64 64),Z187,Z187⟩,⟨(R Z945 u91 91),Z3934,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1693,Z2363⟩,⟨⟨Z431,Z3437,Z431,Z431⟩,⟨(R u70 Z1093 70),Z4011,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1849 u116 116),Z2472⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3641,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u27 Z1334 27),Z4113,(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z2022,(R (R u52 Z2670 52) u56 56)⟩,⟨⟨Z746,Z3830,Z746,Z746⟩,(R u32 Z1496 32),Z2231,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z3298 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z988,Z3955,Z988,Z988⟩,Z1731,Z2387⟩,⟨⟨Z463,Z3491,Z463,Z463⟩,⟨(R u7 Z1127 7),Z4030,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z633,Z3701,Z633,Z633⟩,⟨(R u27 Z1385 27),Z4131,(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2117,Z2736⟩,⟨⟨(R u1 Z798 1),Z3868,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1533 u96 96),Z2253,(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u52 Z3072 52),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3900,Z863,Z863⟩,(R (R Z1581 u91 91) u96 96),Z2274⟩,⟨⟨(R u71 Z312 71),Z3341,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z3977,Z1032,Z1032⟩,Z1774,Z2420⟩,⟨⟨(R Z524 u91 91),Z3568,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u120 Z1202 120),Z4055,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1949 70),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3758,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1449,Z4155,Z1449,Z1449⟩,(R (R Z2166 u105 105) u122 122),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3199,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3920,Z897,Z897⟩,Z1640,Z2346⟩,⟨⟨(R u1 Z377 1),Z3390,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),(R Z3997 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1821,(R Z2458 u64 64)⟩,⟨⟨Z567,Z3614,Z567,Z567⟩,⟨(R Z1292 u58 58),Z4088,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1991 71),(R u123 Z2640 123)⟩,⟨⟨(R u71 Z717 71),Z3800,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1482 32),(R u123 Z2213 123),Z2818⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u123 Z3244 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z3938,Z952,Z952⟩,Z1704,Z2368⟩,⟨⟨Z440,Z3445,Z440,Z440⟩,⟨(R u70 Z1100 70),Z4015,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1864,Z2476⟩,⟨⟨Z610,Z3651,Z610,Z610⟩,⟨(R (R u27 Z1347 27) u59 59),Z4117,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u120 Z2045 120),Z2704⟩,⟨⟨(R u32 Z758 32),Z3839,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1506,Z2235,Z2844⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z3307 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3959,Z998,Z998⟩,Z1742,Z2392⟩,⟨⟨Z472,Z3505,Z472,Z472⟩,⟨(R u71 Z1142 71),Z4036,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1912 6),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z642 6),Z3713,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1389,(R Z4135 u45 45),Z1389,Z1389⟩,Z2122,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z808 1),Z3876,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1537 32),Z2257,(R u120 (R Z2908 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u123 Z3088 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3904,Z873,Z873⟩,(R Z1586 u91 91),Z2317⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3355,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3981,Z1039,Z1039⟩,Z1780,Z2430⟩,⟨⟨Z528,Z3574,Z528,Z528⟩,⟨(R u57 Z1225 57),Z4060,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1958,(R u52 Z2595 52)⟩,⟨⟨(R u7 Z688 7),Z3763,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1453 u61 61),Z4160,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2170,Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z907 27),Z3924,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1650 1),(R Z2354 u45 45)⟩,⟨⟨(R u1 Z386 1),Z3417,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z4001,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1834,Z2462⟩,⟨⟨Z572,Z3619,Z572,Z572⟩,⟨Z1307,(R Z4104 u45 45),Z1307,Z1307⟩,(R u71 Z1999 71),(R u52 Z2651 52)⟩,⟨⟨(R u71 Z726 71),Z3809,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,Z2223,Z2823⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 Z3255 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u52 Z958 52),Z3943,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1716,Z2374⟩,⟨⟨Z448,Z3467,Z448,Z448⟩,⟨Z1110,Z4021,Z1110,Z1110⟩,Z1881,Z2483⟩,⟨⟨Z618,Z3663,Z618,Z618⟩,⟨(R u27 Z1377 27),Z4122,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u120 Z2054 120),(R Z2721 u61 61)⟩,⟨⟨Z778,Z3858,Z778,Z778⟩,Z1516,Z2239,Z2858⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3319,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1002 u116 116),Z3963,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1748,(R Z2406 u45 45)⟩,⟨⟨Z478,Z3519,Z478,Z478⟩,⟨(R u71 Z1150 71),Z4040,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1920 6),(R u52 Z2542 52)⟩,⟨⟨(R u6 Z650 6),Z3719,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1393 32),Z4140,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2135,Z2758⟩,⟨⟨(R u65 Z821 65),Z3880,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 (R u27 Z1541 27) 32),Z2261,(R u57 Z2926 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458773 ok2458773)
