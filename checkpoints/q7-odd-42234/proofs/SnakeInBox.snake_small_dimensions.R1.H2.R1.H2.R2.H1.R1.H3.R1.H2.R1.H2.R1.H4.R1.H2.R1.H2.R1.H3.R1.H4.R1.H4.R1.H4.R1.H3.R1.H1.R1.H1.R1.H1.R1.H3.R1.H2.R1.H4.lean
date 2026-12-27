import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458539 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2023635) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 3424633) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9150449853405433594008) (lf 6241820693)) (node (node (lf 1302673) (lf 17249067257) (lf 1302673) (lf 1302673)) (node (lf 89464347826474012186542088) (lf 11274616839) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9298023808194401697964) (lf 121510733455517)) (node (node (lf 87421443301523) (lf 3359011) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 10201251864) (lf 16040468655) (lf 16040468655)) (lf 141300197728417) (lf 128108474425541)) (node (node (lf 12684861595) (lf 3227973) (lf 12684861595) (lf 12684861595)) (node (lf 1499191) (lf 119860995244116) (lf 1499191) (lf 1499191)) (lf 58829979639883) (lf 61030076801099))) (node (node (node (lf 1597603) (lf 141303956300009) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 3408255) (lf 125906229436579) (lf 125906229436579)) (lf 105016045559963) (lf 6376054807)) (node (node (lf 1204243) (lf 3162371) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 15301640199) (lf 1400875) (lf 1400875)) (lf 69823216705567) (lf 69825364418639)) (node (node (lf 3825410069) (lf 3178801) (lf 3825410069) (lf 3825410069)) (node (lf 11879702697) (lf 126455112319016) (lf 11879702697) (lf 11879702697)) (lf 6644392003) (lf 13208364209916567142438)) (node (node (lf 6375596059) (lf 3490135) (lf 6375596059) (lf 6375596059)) (node (lf 9076653869361651925142) (lf 128657491050586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1053955576194228418) (lf 8389435469))) (node (node (node (lf 1237127) (lf 8255266907) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 11275378728) (lf 56628003266595) (lf 56628003266595)) (lf 68723839311931) (lf 104576584825608357357961290)) (node (node (lf 14161240211) (lf 3227913) (lf 14161240211) (lf 14161240211)) (node (lf 1053937981860438178) (lf 12080021521) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200551866543) (lf 14899970208)) (node (node (lf 1269787) (lf 3359031) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 139650057355316) (lf 3959840787) (lf 3959840787)) (lf 14295802051) (lf 66527500738601)) (node (node (lf 1318945) (lf 3391845) (lf 1318945) (lf 1318945)) (node (lf 35737953542169) (lf 138555109113976) (lf 35737953542169) (lf 35737953542169)) (lf 7449731143) (lf 16040943823))) (node (node (node (lf 1679505) (lf 1720444884831944766) (lf 1679505) (lf 1679505)) (node (lf 6715398561535624495238) (lf 15301910628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557187757) (lf 1810525)) (node (node (lf 99516339658901) (lf 3195157) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992677) (lf 15435874321) (lf 12684992677) (lf 12684992677)) (lf 11806208975238511067168) (lf 15772459235)) (node (node (lf 120409073868947) (lf 3162431) (lf 120409073868947) (lf 120409073868947)) (node (lf 29140480991253) (lf 125356808634426) (lf 29140480991253) (lf 29140480991253)) (lf 15503777987) (lf 15638241449)) (node (node (lf 6644080675) (lf 3309933) (lf 6644080675) (lf 6644080675)) (lf 136902151184567) (lf 5839151123) (lf 16040927409)))) (node (node (node (node (lf 286739) (lf 1728691) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 3539321) (lf 55528894275619) (lf 55528894275619)) (lf 1531963) (lf 121510330785989)) (node (node (lf 1433735) (lf 17249067201) (lf 1433735) (lf 1433735)) (node (lf 97318121824393) (lf 12214255623) (lf 97318121824393) (lf 97318121824393)) (lf 9298023808193998979228) (lf 16980353237)) (node (node (lf 711652314142883974) (lf 3309861) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819226791) (lf 128653061865496) (lf 12819226791) (lf 12819226791)) (lf 9445602264933595545760) (lf 127558718603428)) (node (node (lf 14832378013) (lf 3227975) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579666835947542) (lf 136353669906516) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 12175328519692063703115) (lf 131407411765419))) (node (node (node (lf 172037) (lf 1153058410315186360) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 3539327) (lf 125906229502117) (lf 125906229502117)) (lf 105015911276715) (lf 47834326425623)) (node (node (lf 5570207763) (lf 3227907) (lf 5570207763) (lf 5570207763)) (node (lf 10994520702001000833058) (lf 15704342535) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691405495) (lf 17114587355)) (node (node (lf 101715094462613) (lf 3309873) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953460909) (lf 139649252048936) (lf 12953460909) (lf 12953460909)) (lf 14161584323) (lf 131407143297191)) (node (node (lf 86441664369572614550798358) (lf 3359067) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (lf 630859) (lf 1639378440795291692))) (node (node (node (lf 9739988966106397196292) (lf 8389369917) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811084653856798556166) (lf 12214902838) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 68723570860077) (lf 104576584825607806998102042)) (node (node (lf 46732801122323) (lf 3260685) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 12482723857) (lf 3020251173) (lf 3020251173)) (lf 7084410014100092207262) (lf 17181671584)) (node (node (lf 50031738707987) (lf 3506487) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170915) (lf 12214517814) (lf 12148170915) (lf 12148170915)) (lf 125908377182403) (lf 15638257893)) (node (node (lf 106113677910173) (lf 3359079) (lf 106113677910173) (lf 106113677910173)) (lf 66524279119897) (lf 16040714443) (lf 16040911023))) (node (node (node (lf 1679517) (lf 141304358953151) (lf 1679517) (lf 1679517)) (node (lf 8486322024707295297670) (lf 15704563818) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 103916399665309) (lf 68725718605901)) (node (node (lf 6641530511650192507012) (lf 3227927) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719399) (lf 16643981329) (lf 3288719399) (lf 3288719399)) (lf 141300197744829) (lf 15504007363)) (node (node (lf 2214830107) (lf 3375425) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 138550948364346) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13356277897) (lf 2040041)) (node (node (lf 3422904355) (lf 3309935) (lf 3422904355) (lf 3422904355)) (lf 106115288703145) (lf 14295916739) (lf 15973810352)))) (node (node (node (node (lf 1204357) (lf 16712130743) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 3391869) (lf 55528894341157) (lf 55528894341157)) (lf 34638576115755) (lf 120960574963908)) (node (node (lf 1695919) (lf 141304224751809) (lf 1695919) (lf 1695919)) (node (lf 101716705222793) (lf 12885426183) (lf 101716705222793) (lf 101716705222793)) (lf 69823350956091) (lf 139103053717709)) (node (node (lf 1253401) (lf 3408169) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 98967321215016) (lf 1450033) (lf 1450033)) (lf 1597507) (lf 1892455)) (node (node (lf 8117414157133615939732) (lf 3375445) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015777091735) (lf 15301640278) (lf 105015777091735) (lf 105015777091735)) (lf 120410282221763) (lf 130857655943338))) (node (node (node (lf 1220741) (lf 140754200363192) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 1106053) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 855787295844221082) (lf 5839167513)) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102815948431523) (lf 16912449543) (lf 102815948431523) (lf 102815948431523)) (lf 106115691372719) (lf 140202699612367)) (node (node (lf 101715094446217) (lf 3277107) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691421747) (lf 116560312827956) (lf 3691421747) (lf 3691421747)) (lf 14161633475) (lf 8781695141208057757862)) (node (node (lf 14966595743) (lf 3539291) (lf 14966595743) (lf 14966595743)) (node (lf 66524279136309) (lf 139653278580836) (lf 66524279136309) (lf 66524279136309)) (lf 14832738507) (lf 69826438324303))) (node (node (node (lf 237585) (lf 140754468700348) (lf 237585) (lf 237585)) (node (lf 127004935774371) (lf 12885991488) (lf 127004935774371) (lf 127004935774371)) (lf 68723839311925) (lf 122610245066907)) (node (node (lf 83417800140907063963435012) (lf 3211535) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 401453) (lf 14227767313) (lf 401453) (lf 401453)) (lf 9371810785588483047582) (lf 6778806339)) (node (node (lf 102815008792731) (lf 3359035) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282388627) (lf 128655075131446) (lf 12282388627) (lf 12282388627)) (lf 125908377247941) (lf 16712016103)) (node (node (lf 106113677893785) (lf 3506535) (lf 106113677893785) (lf 106113677893785)) (lf 66524279021593) (lf 1071978770998051014) (lf 131407411994831))) (node (node (node (lf 385041) (lf 140204310257855) (lf 385041) (lf 385041)) (node (lf 57727112241189) (lf 16912523388) (lf 57727112241189) (lf 57727112241189)) (lf 106115557138605) (lf 12839352759550854397980)) (node (node (lf 30238247673875) (lf 3195163) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243499) (lf 17046683665) (lf 4228243499) (lf 4228243499)) (lf 106115691323553) (lf 8634112179769926238370)) (node (node (lf 2214830101) (lf 3522881) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447589) (lf 119859653066816) (lf 103916265447589) (lf 103916265447589)) (lf 127556637982856) (lf 1925227)) (node (node (lf 11476967587) (lf 3391859) (lf 11476967587) (lf 11476967587)) (lf 136901614280873) (lf 981901281160872082) (lf 1007715)))) (node (node (node (node (lf 1335431) (lf 1144050661371723958) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3506557) (lf 99517145063587) (lf 99517145063587)) (lf 94905178124558541550600218) (lf 990909030104334484)) (node (node (lf 401425) (lf 2105593) (lf 401425) (lf 401425)) (node (lf 8560081976655523119240) (lf 704519) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823350956079) (lf 69825364451415)) (node (node (lf 18143619768329) (lf 3195179) (lf 18143619768329) (lf 18143619768329)) (node (lf 11215908654132681342992) (lf 116559507521576) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6644342851) (lf 61029808136231)) (node (node (lf 4228128799) (lf 3359063) (lf 4228128799) (lf 4228128799)) (node (lf 105015642742935) (lf 16912449622) (lf 105015642742935) (lf 105015642742935)) (lf 129206509461699) (lf 7181475917))) (node (node (node (lf 188423) (lf 8389615675) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 1187973) (lf 56627600613411) (lf 56627600613411)) (lf 1548349) (lf 1794139)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 10200743953) (lf 129204361715875) (lf 129204361715875)) (lf 140200686117023) (lf 14967087265)) (node (node (lf 828750302635278484) (lf 3424565) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (lf 55531042086981) (lf 1908841)) (node (node (lf 12819095703) (lf 3318163) (lf 12819095703) (lf 12819095703)) (node (lf 31339772715033) (lf 139653412798566) (lf 31339772715033) (lf 31339772715033)) (lf 5302214727) (lf 13503516619794991923246))) (node (node (node (lf 630813) (lf 2089087) (lf 630813) (lf 630813)) (node (lf 100617059360931) (lf 1089622) (lf 100617059360931) (lf 100617059360931)) (lf 68723570810909) (lf 999920078253867162)) (node (node (lf 117108257235091) (lf 3326223) (lf 117108257235091) (lf 117108257235091)) (node (lf 11611234469) (lf 14630469649) (lf 11611234469) (lf 11611234469)) (lf 96716463925156082222497824) (lf 6913024035)) (node (node (lf 120409073885339) (lf 3522875) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286643) (lf 105565599039546) (lf 33538930286643) (lf 33538930286643)) (lf 56630687883331) (lf 136904835915945)) (node (node (lf 7084274890716363292816) (lf 3391851) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 101717107974297) (lf 5704933443) (lf 140203773452495))) (node (node (node (lf 385055) (lf 1153061708313116862) (lf 385055) (lf 385055)) (node (lf 57727649128485) (lf 1105937) (lf 57727649128485) (lf 57727649128485)) (lf 139101174472861) (lf 16980353243)) (node (node (lf 47832446984211) (lf 3522847) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449600047) (lf 100065759117336) (lf 7449600047) (lf 7449600047)) (lf 106115557171361) (lf 6778806309)) (node (node (lf 6241361941) (lf 3457347) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163571348) (lf 136352327729216) (lf 846777897163571348) (lf 846777897163571348)) (lf 1663051) (lf 7449960491)) (node (node (lf 12013854883) (lf 3539315) (lf 12013854883) (lf 12013854883)) (lf 136902151184537) (lf 5704933397) (lf 811059))))) (node (node (node (node (node (lf 286725) (lf 2023603) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 3449251) (lf 1351717) (lf 1351717)) (lf 9150418326558640242840) (lf 5704818709)) (node (node (lf 1433745) (lf 17249067257) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678582280) (lf 11275395112) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9298023808194401697948) (lf 139103053766861)) (node (node (lf 100615582834835) (lf 3178789) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 119856968712216) (lf 11745452199) (lf 11745452199)) (lf 106115288670369) (lf 125909316706469)) (node (node (lf 14832345243) (lf 3342661) (lf 14832345243) (lf 14832345243)) (node (lf 34638307680295) (lf 125358553464916) (lf 34638307680295) (lf 34638307680295)) (lf 58829979607107) (lf 61030076801067))) (node (node (node (lf 873787397950718084) (lf 141303956299961) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 3441023) (lf 99517413531813) (lf 99517413531813)) (lf 103916399648939) (lf 5839052823)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 15301927012) (lf 58827831877675) (lf 58827831877675)) (lf 69823216672815) (lf 69825364418591)) (node (node (lf 84626873552489231146975240) (lf 3211569) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953460911) (lf 128654135607336) (lf 12953460911) (lf 12953460911)) (lf 97322144410151951708749891) (lf 13208364209366475784230)) (node (node (lf 4228112407) (lf 3539287) (lf 4228112407) (lf 4228112407)) (node (lf 9076626847213796245654) (lf 136354072559706) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1053962173398212802) (lf 8389435437))) (node (node (node (lf 1368199) (lf 8255266875) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 12080021509) (lf 56628540137507) (lf 56628540137507)) (lf 33539064504365) (lf 104576584825608357357961242)) (node (node (lf 7748434236364146507923) (lf 3178765) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053944579064430763) (lf 12080783412) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200551866527) (lf 140752388325536)) (node (node (lf 50031738724379) (lf 3408183) (lf 50031738724379) (lf 50031738724379)) (node (lf 92484965266054652776169490) (lf 102266795671606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 15369543875) (lf 1621361843598311524)) (node (node (lf 35736342749209) (lf 3424613) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524816023605) (lf 139654620758136) (lf 66524816023605) (lf 66524816023605)) (lf 7449862223) (lf 16040943791))) (node (node (node (lf 1286277) (lf 1720444884026638398) (lf 1286277) (lf 1286277)) (node (lf 8486285992611741450374) (lf 15435874309) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557187741) (lf 51133398294605)) (node (node (lf 117108525703317) (lf 3227925) (lf 117108525703317) (lf 117108525703317)) (node (lf 846773498580123812) (lf 15436226662) (lf 846773498580123812) (lf 846773498580123812)) (lf 11806208974138999439392) (lf 15369789635)) (node (node (lf 837756402579759250) (lf 3277119) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782372) (lf 126456320278586) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15503843527) (lf 16712016101)) (node (node (lf 2886000675) (lf 3342701) (lf 2886000675) (lf 2886000675)) (lf 101717107875993) (lf 6107586627) (lf 17248886961)))) (node (node (node (node (lf 548883) (lf 135255098540210) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (lf 34638710399019) (lf 121510330785941)) (node (node (lf 1695879) (lf 17249067201) (lf 1695879) (lf 1695879)) (node (lf 101716705222821) (lf 12214919222) (lf 101716705222821) (lf 101716705222821)) (lf 1564735) (lf 14832803997)) (node (node (lf 819738705199775878) (lf 3162407) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16040452263) (lf 136349643374616) (lf 16040452263) (lf 16040452263)) (lf 9445602264933595480224) (lf 1044961022799544484)) (node (node (lf 12684861589) (lf 3162443) (lf 12684861589) (lf 12684861589)) (node (lf 11437233557518980268054) (lf 138552693194836) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 113813212455107) (lf 129207851638955))) (node (node (node (lf 303109) (lf 140754200477880) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 57349) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911276699) (lf 52232641372183)) (node (node (lf 3422740499) (lf 3260675) (lf 3422740499) (lf 3422740499)) (node (lf 10994736874783114616866) (lf 15704580202) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691405487) (lf 14967070879)) (node (node (lf 101715094462601) (lf 3162419) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953460905) (lf 100067638165556) (lf 12953460905) (lf 12953460905)) (lf 15235326147) (lf 135805189808295)) (node (node (lf 10805829787) (lf 3391835) (lf 10805829787) (lf 10805829787)) (node (lf 35737953558581) (lf 128658162139236) (lf 35737953558581) (lf 35737953558581)) (lf 630853) (lf 1957999))) (node (node (node (lf 9740061023700435124228) (lf 1711436586065559612) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 12482723845) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 68723570860061) (lf 122610379350219)) (node (node (lf 29139004497941) (lf 3293453) (lf 29139004497941) (lf 29139004497941)) (node (lf 368683) (lf 12483436602) (lf 368683) (lf 368683)) (lf 9371810785588751548590) (lf 1859683)) (node (node (lf 10404224882845128286226) (lf 3522871) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148170899) (lf 119858981978166) (lf 12148170899) (lf 12148170899)) (lf 14295867589) (lf 136904835916005)) (node (node (lf 106113677910169) (lf 3408231) (lf 106113677910169) (lf 106113677910169)) (lf 35737953443865) (lf 14966972615) (lf 17114718415))) (node (node (node (lf 1679533) (lf 141304358887647) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 16643981317) (lf 1384489) (lf 1384489)) (lf 139100906021045) (lf 68725718605853)) (node (node (lf 7822122132367603810436) (lf 3277079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228259887) (lf 16644186232) (lf 4228259887) (lf 4228259887)) (lf 106115691389105) (lf 15504007331)) (node (node (lf 1946378261) (lf 3408193) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 139650460008506) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15637979273) (lf 16712016041)) (node (node (lf 6644129827) (lf 3342703) (lf 6644129827) (lf 6644129827)) (lf 106115288703129) (lf 14295916691) (lf 17181819056)))) (node (node (node (node (lf 1335429) (lf 17114783975) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 3416479) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576115739) (lf 990909030104334484)) (node (node (lf 927837191354318982) (lf 2105597) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521225897) (lf 12886007872) (lf 128105521225897) (lf 128105521225897)) (lf 35738356211759) (lf 139103053717661)) (node (node (lf 18143619768341) (lf 3457321) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416622121) (lf 100066832859176) (lf 35737416622121) (lf 35737416622121)) (lf 4765294659) (lf 61029942616103)) (node (node (lf 1302559) (lf 3391829) (lf 1302559) (lf 1302559)) (node (lf 135802505339063) (lf 15435874390) (lf 135802505339063) (lf 135802505339063)) (lf 129206375243971) (lf 129207784521898))) (node (node (node (lf 1351813) (lf 8523849851) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 139269) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 855787295844155546) (lf 8120885273)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 16912539772) (lf 129204227498147) (lf 129204227498147)) (lf 106115691372703) (lf 140202699612319)) (node (node (lf 101715631349897) (lf 3309875) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959857203) (lf 12080300084) (lf 3959857203) (lf 3959857203)) (lf 8338874188302428700867) (lf 9076843046387410583718)) (node (node (lf 10671579287) (lf 3277149) (lf 10671579287) (lf 10671579287)) (node (lf 35737953558569) (lf 128658296356966) (lf 35737953558569) (lf 35737953558569)) (lf 14832738501) (lf 69826438324271))) (node (node (node (lf 368657) (lf 140754468700348) (lf 368657) (lf 368657)) (node (lf 100617059377319) (lf 14227767301) (lf 100617059377319) (lf 100617059377319)) (lf 68723839311917) (lf 122610245001371)) (node (node (lf 83418980732527781374738436) (lf 3244303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 368677) (lf 14228267092) (lf 368677) (lf 368677)) (lf 9371806279240076607646) (lf 6778806307)) (node (node (lf 120407194837147) (lf 3391803) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824099) (lf 136351656640566) (lf 12550824099) (lf 12550824099)) (lf 8412670172895966150788) (lf 1908967)) (node (node (lf 10805813401) (lf 3539303) (lf 10805813401) (lf 10805813401)) (lf 94300641436780481776779288) (lf 1728595) (lf 131407411994799))) (node (node (node (lf 647185) (lf 1153061708850118878) (lf 647185) (lf 647185)) (node (lf 26940786663433) (lf 17046683653) (lf 26940786663433) (lf 26940786663433)) (lf 106115557138589) (lf 12839492372788570325020)) (node (node (lf 47830836387863) (lf 3244315) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468971) (lf 17046839422) (lf 7449468971) (lf 7449468971)) (lf 141300197744817) (lf 1876069)) (node (node (lf 4093911069) (lf 3547567) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447573) (lf 125357211287616) (lf 103916265447573) (lf 103916265447573)) (lf 127556637982856) (lf 7449960547)) (node (node (lf 12013838499) (lf 3424627) (lf 12013838499) (lf 12013838499)) (lf 136901614280857) (lf 1744981) (lf 1007699)))) (node (node (node (node (lf 1597575) (lf 2039929) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 3539325) (lf 125905424130211) (lf 125905424130211)) (lf 94905178115550791936065562) (lf 120960574849172)) (node (node (lf 1187977) (lf 17249018049) (lf 1187977) (lf 1187977)) (node (lf 8560118005452542083208) (lf 1106006) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823350956063) (lf 52232909938719)) (node (node (lf 2214797335) (lf 3244331) (lf 2214797335) (lf 2214797335)) (node (lf 106114751783085) (lf 11274993704) (lf 106114751783085) (lf 106114751783085)) (lf 5033746499) (lf 13208364209916567371846)) (node (node (lf 6375612447) (lf 3408215) (lf 6375612447) (lf 6375612447)) (node (lf 135802505322663) (lf 17046683734) (lf 135802505322663) (lf 135802505322663)) (lf 129207314800843) (lf 7181475885))) (node (node (node (lf 319495) (lf 8523833451) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 10200743941) (lf 30239724216359) (lf 30239724216359)) (lf 35738222026805) (lf 52233044189211)) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 129205167055019) (lf 10201735192) (lf 129205167055019) (lf 129205167055019)) (lf 105015911309487) (lf 17248805025)) (node (node (lf 828746454143238280) (lf 3473717) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3691405347) (lf 128654940913716) (lf 3691405347) (lf 3691405347)) (lf 11953868503918561476612) (lf 66527500755045)) (node (node (lf 14966579351) (lf 3342687) (lf 14966579351) (lf 14966579351)) (node (lf 66524279136297) (lf 136355146301546) (lf 66524279136297) (lf 66524279136297)) (lf 6375989323) (lf 13503584176538449985582))) (node (node (node (lf 9887797121271134814212) (lf 69826438225983) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338427555) (lf 14630469637) (lf 127005338427555) (lf 127005338427555)) (lf 95507501207548606221221916) (lf 999920078253801626)) (node (node (lf 99516339626131) (lf 3490067) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992683) (lf 14630920282) (lf 12684992683) (lf 12684992683)) (lf 11806208975238779568176) (lf 7181459523)) (node (node (lf 102815008776339) (lf 3178813) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638579237) (lf 116560715481146) (lf 31339638579237) (lf 31339638579237)) (lf 56630687948871) (lf 15638257833)) (node (node (lf 1335331) (lf 3457387) (lf 1335331) (lf 1335331)) (lf 136901614297269) (lf 5704933395) (lf 140203773452463))) (node (node (node (lf 647199) (lf 1148553160883421374) (lf 647199) (lf 647199)) (node (lf 89462576903014139050622984) (lf 1187975) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 139100905971885) (lf 14832853149)) (node (node (lf 47832447049751) (lf 3178785) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 102264782405656) (lf 11879702699) (lf 11879702699)) (lf 141300197728441) (lf 7047258149)) (node (node (lf 6241624093) (lf 3490115) (lf 6241624093) (lf 6241624093)) (node (lf 828761849185206420) (lf 138551351017536) (lf 828761849185206420) (lf 828761849185206420)) (lf 58829979623499) (lf 7181459531)) (node (node (lf 15235080355) (lf 3252619) (lf 15235080355) (lf 15235080355)) (lf 136901614182553) (lf 51132995624981) (lf 679987))))) (node (node (node (node (node (lf 548869) (lf 1859795) (lf 548869) (lf 548869)) (node (lf 29139809902627) (lf 3473785) (lf 29139809902627) (lf 29139809902627)) (lf 9150449853405433495704) (lf 51132995510293)) (node (node (lf 1695889) (lf 141304358969537) (lf 1695889) (lf 1695889)) (node (lf 89464347826477860678565896) (lf 12080021511) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9298023808194401632412) (lf 139103053766813)) (node (node (lf 100615985504407) (lf 3195173) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226795) (lf 125354526933016) (lf 12819226795) (lf 12819226795)) (lf 7121298999747529801888) (lf 128108474179749)) (node (node (lf 10805813397) (lf 3162439) (lf 10805813397) (lf 10805813397)) (node (lf 30239992635415) (lf 126458065109076) (lf 30239992635415) (lf 30239992635415)) (lf 12175256455500821782594) (lf 109412288176132714901618730))) (node (node (node (lf 1089541) (lf 136905775456441) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 3473791) (lf 125905692598437) (lf 125905692598437)) (lf 103916399648923) (lf 52232641470535)) (node (node (lf 1812111379) (lf 3195139) (lf 1812111379) (lf 1812111379)) (node (lf 58827831894059) (lf 15435874311) (lf 58827831894059) (lf 58827831894059)) (lf 69823216672799) (lf 12913148743045081579550)) (node (node (lf 88520954929301) (lf 3244337) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 136350717116456) (lf 106114751766697) (lf 106114751766697)) (lf 13356277955) (lf 131407143526599)) (node (node (lf 6375596055) (lf 3227993) (lf 6375596055) (lf 6375596055)) (node (lf 9076653869361651826838) (lf 138553095848026) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5167996997) (lf 1639368545190641708))) (node (node (node (lf 1630343) (lf 8255135803) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 12080685108) (lf 56628540203047) (lf 56628540203047)) (lf 33539064504349) (lf 104576584825608357357895706)) (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 12214255633) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 140200551833775) (lf 140752388325536)) (node (node (lf 50029859659795) (lf 3424567) (lf 50029859659795) (lf 50029859659795)) (node (lf 12282405043) (lf 105565330604086) (lf 12282405043) (lf 12282405043)) (lf 117111747289283) (lf 1621353597059760168)) (node (node (lf 35736342732825) (lf 3457381) (lf 35736342732825) (lf 35736342732825)) (node (lf 31339638497305) (lf 139654889193596) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 17114718439))) (node (node (node (lf 1417349) (lf 14093884496544365527102) (lf 1417349) (lf 1417349)) (node (lf 8486322021408760414342) (lf 15436128358) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 139101174472891) (lf 68725718605909)) (node (node (lf 117110136316053) (lf 3277077) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 15704342545) (lf 1433647) (lf 1433647)) (lf 106115691421873) (lf 15369789603)) (node (node (lf 981871590655615122) (lf 3309887) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782356) (lf 128655343566906) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1035941177349128326) (lf 136904835899561)) (node (node (lf 3422871587) (lf 3162479) (lf 3422871587) (lf 3422871587)) (lf 136901614297257) (lf 6107586579) (lf 17181819112)))) (node (node (node (node (lf 548899) (lf 17114800375) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 3219847) (lf 55528357437477) (lf 55528357437477)) (lf 34638710399003) (lf 117112149942421)) (node (node (lf 1433759) (lf 17249050873) (lf 1433759) (lf 1433759)) (node (lf 128104984289445) (lf 12482723847) (lf 128104984289445) (lf 128104984289445)) (lf 35738356244535) (lf 16980353229)) (node (node (lf 819742003801809030) (lf 3227943) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16040583343) (lf 138548666662936) (lf 16040583343) (lf 16040583343)) (lf 9445602264933327044768) (lf 125909249589412)) (node (node (lf 14832345237) (lf 3195211) (lf 14832345237) (lf 14832345237)) (node (lf 11437260579666835849238) (lf 139652204838996) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 120410416455883) (lf 130857656139978))) (node (node (node (lf 565253) (lf 136905708339384) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 1105925) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015911211163) (lf 12617996332616565440534)) (node (node (lf 3422773267) (lf 3293443) (lf 3422773267) (lf 3422773267)) (node (lf 102816082665643) (lf 16643981319) (lf 102816082665643) (lf 102816082665643)) (lf 106115691405471) (lf 17114587343)) (node (node (lf 88520954912905) (lf 3195187) (lf 88520954912905) (lf 88520954912905)) (node (lf 7084346957107568115856) (lf 102266661453876) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13624729795) (lf 9076870068535266394310)) (node (node (lf 10805829783) (lf 3440987) (lf 10805829783) (lf 10805829783)) (node (lf 31339772813353) (lf 136354743648356) (lf 31339772813353) (lf 31339772813353)) (lf 761933) (lf 69826438324327))) (node (node (node (lf 11342651529) (lf 17181941980) (lf 11342651529) (lf 11342651529)) (node (lf 96218610196643) (lf 12483338298) (lf 96218610196643) (lf 96218610196643)) (lf 35738221977645) (lf 122610379350171)) (node (node (lf 46732801155093) (lf 3326221) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703013) (lf 12885426193) (lf 3288703013) (lf 3288703013)) (lf 9371810785588751548574) (lf 6913040483)) (node (node (lf 10404368998033204142098) (lf 3211577) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550856883) (lf 125356540198966) (lf 12550856883) (lf 12550856883)) (lf 15369609413) (lf 15638257893)) (node (node (lf 10805829785) (lf 3424615) (lf 10805829785) (lf 10805829785)) (lf 66524816023593) (lf 16040714439) (lf 17114718383))) (node (node (node (lf 918828892453732484) (lf 141304358756543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 16644087928) (lf 26940786663461) (lf 26940786663461)) (lf 139100906021037) (lf 68725718556749)) (node (node (lf 7822230220957683957892) (lf 3490073) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449485359) (lf 16912449553) (lf 7449485359) (lf 7449485359)) (lf 106115691389089) (lf 15772442819)) (node (node (lf 4093878299) (lf 3440961) (lf 4093878299) (lf 4093878299)) (node (lf 103915996995733) (lf 116561118134336) (lf 103915996995733) (lf 103915996995733)) (lf 15570878660) (lf 1908905)) (node (node (lf 87650737709102135901454371) (lf 3482023) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 136902151184565) (lf 14698569923) (lf 140753462165680)))) (node (node (node (node (lf 1597573) (lf 17114783927) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 3441021) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 94905178124558541550665770) (lf 120960574963860)) (node (node (lf 139273) (lf 17249050817) (lf 139273) (lf 139273)) (node (lf 6789194545579406164104) (lf 14227767303) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356211743) (lf 9298154428528259072156)) (node (node (lf 13745439023113) (lf 3522857) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416605737) (lf 102265856147496) (lf 35737416605737) (lf 35737416605737)) (lf 5033730115) (lf 57731273252903)) (node (node (lf 2214846491) (lf 3424597) (lf 2214846491) (lf 2214846491)) (node (lf 101717107859607) (lf 15704342614) (lf 101717107859607) (lf 101717107859607)) (lf 129207314784459) (lf 1071985919098699946))) (node (node (node (lf 1613957) (lf 8389615723) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 1187845) (lf 1368103) (lf 1368103)) (lf 846779546229620890) (lf 8120868889)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 17046683655) (lf 129205167038635) (lf 129205167038635)) (lf 140200686117047) (lf 1144036915530023070)) (node (node (lf 6789122479188201341064) (lf 3375413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187619) (lf 119858847760436) (lf 3557187619) (lf 3557187619)) (lf 1613893) (lf 9076870068535266164902)) (node (node (lf 12819095707) (lf 3342685) (lf 12819095707) (lf 12819095707)) (node (lf 35737953558553) (lf 136354877866086) (lf 35737953558553) (lf 35737953558553)) (lf 120960038027460) (lf 69826438291535))) (node (node (node (lf 630801) (lf 16980345020) (lf 630801) (lf 630801)) (node (lf 127005338443943) (lf 14228168788) (lf 127005338443943) (lf 127005338443943)) (lf 68723839311901) (lf 120410684874907)) (node (node (lf 86321931657363) (lf 3260687) (lf 86321931657363) (lf 86321931657363)) (node (lf 499757) (lf 704529) (lf 499757) (lf 499757)) (lf 1581121) (lf 7181492323)) (node (node (lf 102814874558611) (lf 3440955) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824083) (lf 138550679928886) (lf 12550824083) (lf 12550824083)) (lf 1630279) (lf 15638257833)) (node (node (lf 12953329821) (lf 3211625) (lf 12953329821) (lf 12953329821)) (lf 106115288719541) (lf 5839167571) (lf 140203773485263))) (node (node (node (lf 385031) (lf 1153061708850118846) (lf 385031) (lf 385031)) (node (lf 57727649128487) (lf 17046741118) (lf 57727649128487) (lf 57727649128487)) (lf 139101174472885) (lf 14832853205)) (node (node (lf 47832447000599) (lf 3277083) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 92369177608216) (lf 4228243495) (lf 4228243495)) (lf 141300197744801) (lf 7047258211)) (node (node (lf 6241394717) (lf 3391811) (lf 6241394717) (lf 6241394717)) (node (lf 103915996881045) (lf 126456722931776) (lf 103915996881045) (lf 103915996881045)) (lf 15570878600) (lf 8255299691)) (node (node (lf 15235063971) (lf 3473779) (lf 15235063971) (lf 15235063971)) (lf 106115288604825) (lf 6241820755) (lf 1007667)))) (node (node (node (node (lf 1335443) (lf 8121032761) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 3359103) (lf 99517413499043) (lf 99517413499043)) (lf 94905178124557991190806554) (lf 5839151175)) (node (node (lf 1319057) (lf 17249018049) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123400) (lf 14630469639) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 69823216705591) (lf 69825364451407)) (node (node (lf 18143619751945) (lf 3260715) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702701) (lf 119858042454056) (lf 11879702701) (lf 11879702701)) (lf 5570617411) (lf 13208364209916567371814)) (node (node (lf 2080595991) (lf 3424599) (lf 2080595991) (lf 2080595991)) (node (lf 7010591510958326464662) (lf 125358956118106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 129207314768067) (lf 8389484621))) (node (node (node (lf 581639) (lf 8523833435) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 10201636888) (lf 56628003282983) (lf 56628003282983)) (lf 35738222026797) (lf 51133398278171)) (node (node (lf 14161207443) (lf 3178761) (lf 14161207443) (lf 14161207443)) (node (lf 129205167022243) (lf 11274616849) (lf 129205167022243) (lf 129205167022243)) (lf 105015911309471) (lf 17248788641)) (node (node (lf 828750302635278472) (lf 3506485) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3691405331) (lf 136351522422836) (lf 3691405331) (lf 3691405331)) (lf 11953940561512599404548) (lf 57731273498665)) (node (node (lf 14966841503) (lf 3514795) (lf 14966841503) (lf 14966841503)) (node (lf 66524279136281) (lf 138554169589866) (lf 66524279136281) (lf 66524279136281)) (lf 7449731147) (lf 16040943847))) (node (node (node (lf 1286289) (lf 1720444884832075870) (lf 1286289) (lf 1286289)) (node (lf 127005875298467) (lf 14630821978) (lf 127005875298467) (lf 127005875298467)) (lf 95509714830349899919622172) (lf 990912328639266970)) (node (node (lf 117108525670547) (lf 3522835) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686309) (lf 15301640209) (lf 11879686309) (lf 11879686309)) (lf 11806208975238779568160) (lf 7181459491)) (node (node (lf 120407194820755) (lf 3195197) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638579221) (lf 12482953274) (lf 31339638579221) (lf 31339638579221)) (lf 12027664488512300269574) (lf 16712016101)) (node (node (lf 2617548835) (lf 3178861) (lf 2617548835) (lf 2617548835)) (lf 106115288719529) (lf 6107619411) (lf 9372022478413690945710))) (node (node (node (lf 647215) (lf 17249067261) (lf 647215) (lf 647215)) (node (lf 89464347826477860678582308) (lf 10200743943) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 139100905971869) (lf 121510733455565)) (node (node (lf 84022336846697872777953286) (lf 3211553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702695) (lf 105563317338136) (lf 11879702695) (lf 11879702695)) (lf 106115557105825) (lf 6778560549)) (node (node (lf 10805813403) (lf 3178821) (lf 10805813403) (lf 10805813403)) (node (lf 846776247694688404) (lf 139650862661696) (lf 846776247694688404) (lf 846776247694688404)) (lf 50033081278531) (lf 7181459499)) (node (node (lf 12013887651) (lf 3375481) (lf 12013887651) (lf 12013887651)) (lf 7084382990303170461848) (lf 46734814781461) (lf 1666398938913718322))))) (node (node (node (node (node (lf 286727) (lf 1859763) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 3506553) (lf 55528088969251) (lf 55528088969251)) (lf 9150449853405299277976) (lf 12544200348022960848916)) (node (node (lf 1302663) (lf 2105599) (lf 1302663) (lf 1302663)) (node (lf 101716168335525) (lf 12080701492) (lf 101716168335525) (lf 101716168335525)) (lf 9298010295745849426076) (lf 14832804045)) (node (node (lf 100615985488019) (lf 3227941) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452267) (lf 126454038577176) (lf 16040452267) (lf 16040452267)) (lf 9445602264933595545776) (lf 127558718603460)) (node (node (lf 12684894365) (lf 3211591) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579666835947558) (lf 128657088397396) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 12175328513094859710530) (lf 131407411962059))) (node (node (node (lf 73733) (lf 140754200477928) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 3506559) (lf 125906229469349) (lf 125906229469349)) (lf 103916399583387) (lf 52232641470487)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 58827831861283) (lf 15436144742) (lf 58827831861283) (lf 58827831861283)) (lf 96111964126363120197550110) (lf 14967070927)) (node (node (lf 84122774184073) (lf 3260721) (lf 84122774184073) (lf 84122774184073)) (node (lf 11879686313) (lf 138549740404776) (lf 11879686313) (lf 11879686313)) (lf 13624713411) (lf 127008828350631)) (node (node (lf 6375858207) (lf 3277145) (lf 6375858207) (lf 6375858207)) (node (lf 9076653868811560468630) (lf 139652607492186) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241755211) (lf 1639378441197944876))) (node (node (node (lf 1122313) (lf 2072701) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 12214255621) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 68723570860085) (lf 104576584816600607743361050)) (node (node (lf 29138736029715) (lf 3244301) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 12215001142) (lf 1417261) (lf 1417261)) (lf 140200551833759) (lf 17181687968)) (node (node (lf 50031738740763) (lf 3473719) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550840499) (lf 116560447045686) (lf 12550840499) (lf 12550840499)) (lf 125907840311491) (lf 1621361843598295080)) (node (node (lf 10625473221738958618640) (lf 3539301) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 66524279119913) (lf 14966972619) (lf 16040911055))) (node (node (node (lf 1417373) (lf 141304358953183) (lf 1417373) (lf 1417373)) (node (lf 8486322024707362447494) (lf 15704342533) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 103916399665325) (lf 51133398294557)) (node (node (lf 117110136348821) (lf 3162391) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719403) (lf 15704662122) (lf 3288719403) (lf 3288719403)) (lf 106115691421857) (lf 15772475619)) (node (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 136351925076026) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15637995717) (lf 15638241449)) (node (node (lf 6644097059) (lf 3285391) (lf 6644097059) (lf 6644097059)) (lf 136901614297241) (lf 14698586323) (lf 140753462165680)))) (node (node (node (node (lf 9518817198302440767492) (lf 16712130791) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 3375485) (lf 55528894308389) (lf 55528894308389)) (lf 33539064487963) (lf 121510330671253)) (node (node (lf 1695903) (lf 17249050873) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 12483354682) (lf 128105521160357) (lf 128105521160357)) (lf 35738356244511) (lf 16980353181)) (node (node (lf 819742003734659206) (lf 3309863) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8781505959783715651750) (lf 139648178307096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9445602263833815416992) (lf 127558718357668)) (node (node (lf 14832607389) (lf 3342667) (lf 14832607389) (lf 14832607389)) (node (lf 105015777091751) (lf 14630469718) (lf 105015777091751) (lf 105015777091751)) (lf 129206509478091) (lf 130857656139946))) (node (node (node (lf 1122437) (lf 1153058410315186360) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 1089543) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 855787295844221098) (lf 8120885333)) (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (node (lf 129204361732267) (lf 16644104312) (lf 129204361732267) (lf 129204361732267)) (lf 140200686117051) (lf 17114587295)) (node (node (lf 101715631349909) (lf 3227955) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466419) (lf 105565196386356) (lf 1466419) (lf 1466419)) (lf 15235342531) (lf 9076870068535266394278)) (node (node (lf 12819112095) (lf 3490139) (lf 12819112095) (lf 12819112095)) (node (lf 31339772813337) (lf 138553766936676) (lf 31339772813337) (lf 31339772813337)) (lf 13758980293) (lf 61030076833839))) (node (node (node (lf 6198790635083801870468) (lf 17181941948) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 12885426181) (lf 100616656707747) (lf 100616656707747)) (lf 35738221977629) (lf 121510733373595)) (node (node (lf 46732801187861) (lf 3162383) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094042157) (lf 12886089792) (lf 4094042157) (lf 4094042157)) (lf 9371810785588751483038) (lf 7181475939)) (node (node (lf 87421711769747) (lf 3277113) (lf 87421711769747) (lf 87421711769747)) (node (lf 12282388643) (lf 126456051843126) (lf 12282388643) (lf 12282388643)) (lf 15369674949) (lf 128108608659625)) (node (node (lf 12953329823) (lf 3457383) (lf 12953329823) (lf 12953329823)) (lf 66524816023577) (lf 16040845519) (lf 140203773485287))) (node (node (node (lf 253969) (lf 140204310388927) (lf 253969) (lf 253969)) (node (lf 31338833174565) (lf 16912449541) (lf 31338833174565) (lf 31338833174565)) (lf 139100906021021) (lf 68725718556701)) (node (node (lf 1237015) (lf 3162395) (lf 1237015) (lf 1237015)) (node (lf 3154468903) (lf 16912621692) (lf 3154468903) (lf 3154468903)) (lf 141300197744825) (lf 15772442787)) (node (node (lf 6241361947) (lf 3473729) (lf 6241361947) (lf 6241361947)) (node (lf 99517816152213) (lf 12885606464) (lf 99517816152213) (lf 99517816152213)) (lf 13289160840) (lf 16712016041)) (node (node (lf 11208532131) (lf 3359091) (lf 11208532131) (lf 11208532131)) (lf 101716973658265) (lf 14698569875) (lf 17181769904)))) (node (node (node (node (lf 1204359) (lf 16577781943) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 3473789) (lf 95119098552483) (lf 95119098552483)) (lf 94905178124558541550665754) (lf 117112082825364)) (node (node (lf 270353) (lf 17249050817) (lf 270353) (lf 270353)) (node (lf 8560118009301034123428) (lf 14228185172) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823350956087) (lf 1826911)) (node (node (lf 1677910037) (lf 3162411) (lf 1677910037) (lf 1677910037)) (node (lf 11215841098488869093392) (lf 105564391079976) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5570601027) (lf 61029808365607)) (node (node (lf 2214846487) (lf 3473749) (lf 2214846487) (lf 2214846487)) (node (lf 105015642841239) (lf 16643981398) (lf 105015642841239) (lf 105015642841239)) (lf 120410416439491) (lf 8389484645))) (node (node (node (lf 73735) (lf 8389615707) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 1089553) (lf 30239321546787) (lf 30239321546787)) (lf 855786745484361882) (lf 189121772027928)) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 102816082649251) (lf 17046757502) (lf 102816082649251) (lf 102816082649251)) (lf 140200686117039) (lf 17248805085)) (node (node (lf 720660063086346376) (lf 3391797) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187603) (lf 125356405981236) (lf 3557187603) (lf 3557187603)) (lf 55531042021443) (lf 9076870067985174806694)) (node (node (lf 14966579355) (lf 3277151) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023607) (lf 138553901154406) (lf 66524816023607) (lf 66524816023607)) (lf 1695823) (lf 69826438291503))) (node (node (node (lf 368669) (lf 140754468700348) (lf 368669) (lf 368669)) (node (lf 127005875314855) (lf 704517) (lf 127005875314855) (lf 127005875314855)) (lf 68723570810925) (lf 999920078253867210)) (node (node (lf 99516071190675) (lf 3293455) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686315) (lf 1187926) (lf 11879686315) (lf 11879686315)) (lf 35738356260913) (lf 6913024067)) (node (node (lf 120407060603027) (lf 3506491) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482805) (lf 139650191573046) (lf 1482805) (lf 1482805)) (lf 56630151012419) (lf 16712016103)) (node (node (lf 12953329817) (lf 3228009) (lf 12953329817) (lf 12953329817)) (lf 101717107974313) (lf 6107603027) (lf 140203773485231))) (node (node (node (lf 647175) (lf 1153061708849987774) (lf 647175) (lf 647175)) (node (lf 57728185999399) (lf 139271) (lf 57728185999399) (lf 57728185999399)) (lf 139101174472877) (lf 14832853197)) (node (node (lf 47830836371475) (lf 3490079) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449468967) (lf 98966247473176) (lf 7449468967) (lf 7449468967)) (lf 106115557171377) (lf 57731139264549)) (node (node (lf 4093878293) (lf 3424579) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163571364) (lf 128655746220096) (lf 846777897163571364) (lf 846777897163571364)) (lf 15570862216) (lf 7449960523)) (node (node (lf 11476983971) (lf 3506547) (lf 11476983971) (lf 11476983971)) (lf 136902151184553) (lf 5704933445) (lf 811091)))) (node (node (node (node (lf 1597587) (lf 206716307046456) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 3383707) (lf 125905692565667) (lf 125905692565667)) (lf 105016045559979) (lf 6376054855)) (node (node (lf 1450129) (lf 2105537) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034107016) (lf 14630838362) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823216705583) (lf 69825364451359)) (node (node (lf 2214797333) (lf 3309867) (lf 2214797333) (lf 2214797333)) (node (lf 106114751783081) (lf 125355600674856) (lf 106114751783081) (lf 106114751783081)) (lf 5570650179) (lf 13208337187768711561254)) (node (node (lf 4228112411) (lf 3473751) (lf 4228112411) (lf 4228112411)) (node (lf 9076653869361651925158) (lf 126458467762266) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 981897982156300482) (lf 8389484589))) (node (node (node (lf 1122439) (lf 8523833403) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 11274616837) (lf 56628540153895) (lf 56628540153895)) (lf 35738222026781) (lf 52232909905947)) (node (node (lf 12013756563) (lf 3211529) (lf 12013756563) (lf 12013756563)) (node (lf 837765199746654370) (lf 11275477032) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551866551) (lf 17181688028)) (node (node (lf 828750302635262088) (lf 3522869) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959840803) (lf 138550545711156) (lf 3959840803) (lf 3959840803)) (lf 13758931139) (lf 66527500754985)) (node (node (lf 8191210140627843104918) (lf 3375461) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953542185) (lf 139653681234026) (lf 35737953542185) (lf 35737953542185)) (lf 6375989319) (lf 17114718443))) (node (node (node (lf 1417361) (lf 1720444884832075838) (lf 1417361) (lf 1417361)) (node (lf 127005875364007) (lf 15301640197) (lf 127005875364007) (lf 127005875364007)) (lf 106115557187765) (lf 999919527894007962)) (node (node (lf 117110136283283) (lf 3178773) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685025453) (lf 15302008932) (lf 12685025453) (lf 12685025453)) (lf 11806208975238779502624) (lf 15504023779)) (node (node (lf 120409073901723) (lf 3277117) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661834773) (lf 119859250413626) (lf 33538661834773) (lf 33538661834773)) (lf 13893165251) (lf 1908965)) (node (node (lf 2885984291) (lf 3195245) (lf 2885984291) (lf 2885984291)) (lf 106115288719513) (lf 5839151171) (lf 17248936169))) (node (node (node (lf 9961593105864873607174) (lf 17249067261) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347790445215167578120) (lf 10201653272) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7084401006900703232156) (lf 139103053766869)) (node (node (lf 84023517438318590189256710) (lf 3277089) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819243183) (lf 116558433779736) (lf 12819243183) (lf 12819243183)) (lf 141300197728433) (lf 13134550210374361710628)) (node (node (lf 10537361557) (lf 3195205) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 14227783764) (lf 846777897163456660) (lf 846777897163456660)) (lf 58829174300739) (lf 7181262891)) (node (node (lf 15235113123) (lf 3408249) (lf 15235113123) (lf 15235113123)) (lf 9150449853405433594024) (lf 6241820741) (lf 2023651))))))
set_option maxRecDepth 524288 in
private def p2458539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x120e29385af0aa512062418067090134be0f7839506f534b62f38658990f22544278c8708f122ee419884b141e22ec50e8bea9a570f74631c257053911e623c8c629a531f2412d872e9a4f0f741cf4d239a463496346884c9a472134427868f18c530c6618859e9a4316cc2a94d1f8f921fb268ec6df0e151a16426884f08ee1a0e34286829a371f2c3f64d19896a21da68bc3f51a2b075c09e4d1388ea0de2688c5630e5934363e287e499e71d4c3974ce181ca04e249fc93f19e6207a669c83d10c133363f783010fc9329e10d8ca18dca1c2264cc62f14a531f6529862f14ad31ce2a7861a9867334c5334a3585c201b24e2c49710bd22c636582350e5d2086535882111620ea44e2882b102220345238a73107e20cc5258a6f18e6290c1d58c8d149d28b61f9882a938b29ac410888114e620cc4478a6e904329ac45888210ed20ea44184821916229ac41089c51022291c1d58ca6938b271465383bf19c127161d4882c926f3154507482191620ea45358ccd1476290c49b88011022203c4068821146a291c5398a53194e295c2ea83a9199a28ec0778a2d005a00a41d98621147e331c50e804d111e22ec09e8a6f13221af46198606926f22c453583a91a1122c65358d0d116122d621c884e916332645218ccd147600ac01488b1126e20444078a4714c60cc41b3893b116a2714418873919b21d8c52f4937999a28ec64c8a43105622c6015802907ce0fe41fd8a47149e28fc1988367126e22c44888ca1104e203c4068a6314e608fc24b8c7c9a1f1ef43f24ca18056009c39c8ca09a1b22645354d0b902234263b4882c9a0f31741b54cc7892e21824ceca031339266650f8998994f22745274c99999a28ec44c83f3105620c4408880f148e298c3b78ca71931328665082809867199452d813d0d76195c2ba85770a4e17142b24a35900628d401280e518660de4170837a99331ce43b18757198e3262682cd0514c5331e5318cc714bd341666c8a5e92c701fc25388d513ce258a681c7ff18c92576506895c9a0311ec4274cff8dc2202a67ec67910a533ee113876119f31b843844cf787d23272636c3e918d933d6344885699e722e45044cf1868e117c1bb49bb87d20cac28248d9937622be03f88af11b133be408882a99db111c20b4ceb900e1e3a674c7b510b933366668a5699cf11ac42a4cc7998e336248ac8b9122933963af87e899c731544df4ce18ede28fa66fcbe31095337649a836699b701b42a8870c99b300b40158c4e97c72f8c49c4cd78d9a1c6a66ac6cd0e3d334e3cb8a5e993712a464d4cd184ae1cba667c34d097e10c2666c0f5148e18cc5358ccb913233264088cb0998f27044884cc58fb221ca661c309012533063ae8826997f1d444134cbd87b620aa65dccb712d5256e4ad845c993300ac01387390ede326265cc3ed105532de5098936996b1db43f749c194262702476c9bd11d932ce654881e99631da44134caf8f5a1c8a656c6871957152c30849419282287c4b448b391662802477ca0b11dd32a65008a0312d9329e11f8a3e994b06f42684ca390c2170c42f48f1941a23c2650c23f0ea2298a64fcc5710c13276195850c99370d341d04c99850228fa632c22718c9325e449884c992b15440364c938882212a489c8b51225324634488d0991f1ff449a8a1f13dd3236232884e8a8b15143084c8b926a22ec50e885c99131f1443a4c878d222132642c84b190727fc640ca13142131fe440882698fb00ac014833106ce0e1c63dcbf3126931e62578bee98ef22c44e54c75868a0f541d04c4d989a244a639c46b109d31c636f8c6f844e1c22636c32b0a1d31a62f38c6898d710ec20a4c698cea1962633c8b9127d31963b0870898c711dc0364c61913e1fba62fc34507ae0e8a4cbc9c513da265a4c9ca1313253176608893a98b71ffc3844c598a9e1c3a62bc9fd18ab287c50e4c53939227f2628c80706ed313e36686fe989b27b4502490d93f624324a8c8bb12a1312e015802906cd31261f0882a988f1d7c622c54f0aed310e344884c98830fb444d8828931327ec4c44c3f8daa1ff261ec6df17a9307660e89369877175c5294c399132209a61bc8f5123b279c48e4c358666111c1b149c9943e2722619c8031002185430b8379031e16cc0364c318b622132614c5cd185130be15e8794985b080c1be4c2b901e202a614c30d0125309e406888110e530963678784884b20242128658984721f443b4c218f9621f44394c1f9382307650989fe983703ec07c8be898330e1c38e8c17928e273e4f689ce982b10c40de86589827058432c4c11916a2712607c0f50711303611f8386981710c44018874981322c449b8364980f1dbc41346838d0601b2602c87d109d300e29a8616980308d4101820091a321f442648c591a2229e02d88a711892286450800e97ff1bb42ce879297fb1bb4377802297f7033c5fcc00f00b6228450588c297ef0e1c5fac9fd17e7287c4a04bf188da21525f7c34708be10c25f6c80710062f7a5f5c49d10bd2fa6121824517cf003c03f88a5141a23425f2c8d100fd2f8e4598a1497c314ac293878c97bf095c3994bdd84061c325edc5490e192f662a7870a97af08641bd4bd58a9e1c1a5e9c0e50c2d2f461e18b44979f2d145e6c3cd16252f2e2a7861097932f1c5a283c316552f1e1d883b7165d) (q (ReplayFast.packedGroup 6 0x22940074e4d9c9a0fdc5c483f51c5d39563198b7e99d733ac217498193f62602729c7ff0e0d394606283649c9b2dfc7288aff1ca639324bfca0d12fd394e44f8e4e9ca30cac44f81d70a19393e3b788309c9b18cc5c440ed816a05fc0764135809a04d2725c5550ae907e60fc81f7085d392640386e10dca0b042174e478ece20b2722c04d0aed390e16c842e9c831eac43d4e3f8f2e2e1a71ec2430db21c7271dc54d0e1d38e63d6885c9c6f0af42174e358a6a1bfa719c5430e0d38c61138cf09a2f013468b4e2f96fe18cc57f47658eca20a2716c32b0fcd20be3b7882e9c5717745c04e29913e1fb2713c54d0e0d3896181878e9c470f0c1d88b6d09522d1a4c2ca0b1309388612b839e9c3f0ce424e84169c3b2fac42f84cd89222d12265c25d074d0e96266808d09950e761d288030739334640b8cd09c37129470cc6a310c1356e37588171ab5385e25e8c289c2b0c1c1604e13983a0d8a349c6930d2201b2347c68d0d1e01b2274c4fb09d20e7a708c06900d611fa707c1bd099d383639d881f18a61c7a705c37b06ee062c0754e09896604141d04e0796ca11045bb4e05806a1c2a701c3b31c030ce424683869bff27c43fe4dfd8daa3062661c043198537ee3e684c110e937e619087cd0fd937de01880350c2d37d63ae870e9be7131c43b4df185be11fa6f7c2ff0fd537b61998331168537ae55780929bd31b343678bb2919f282c4674de78a4e16826f2cdd915d62b5c6cdcd9b0f01279650589e49bc70ccc1b14997932e1bfa6f0c13d027e02cc0874c7f901a31fa6efc6611925377615e87929bb71ef43f44dd9817602746ebc8990d8d265650189949bab16743c64dd38f9e21ca4e1ca031385374624b8dc49b9f226c65f4dc5866234d41d58dc49b9b1d744164dcb8d9a1cf46bc4bfd8106017c51c8a7b17f937263ef878c9b8f1b543d68d709b8b28544a28388929725cc4a54dc38dc21c1a6e0c83b10bd36fe3c5843697fb07fc5fe82c0817f02fc0b14daf810201741a6835102c535a63fa885e8f0302ec04e805d00c21e0456986951b5e35a457547818d121e026dec87d1b771f1440988729b73315c42e4db79aea218265fc80f197d36b6407875710591e0605d809d0d8e1e0445ac89f11322b3c45a8aea8f0302ec04e86c711322bac3c0873915de36b456f873b15c6284604f87970fd21ef45734781817602743638adb15de20dc3308ad711322bac40f89ff1426221c5088af3109610e43c04db584a21cba6d9cc931906207a6d8c48b073d22d61e188b49b5b01740308dad0d2a1d7c69b4d778916125c2488d769aeb315c40f47818d3217744ff8a0113fa284c5018a1f1356288c41e87810c86218419781410916104c6ba4daf911e1b1a45ac8b5158536b605d809d1b5136ae3af8bd49b53224c3634da78922217a2f8c01d004217c260dc38918360e1a469c8d300fd369636f8da38e921c1a6d0c75f0fdd367e44a87ea9b3b10e421a4d9b8cea36663178ad29b271d2c6c8c6df0e11359e41c8447109522d61db83cf116a2b1c55d810301ca359a05dc6b70175324e41c8c929a6f026c62240bb9b2202ec04f87eb15de1efc5738d931a6d365e11f838a9b2b18cc55d4d938f2e1d7c56f40bb8d1202ea6c8c0bb010a020433a86b49b1f1eac3f54d478d9a351a6c6c9c9141d362e63383629b130d1c2184d87926e212a6c2c93710b9360e19883629b0305043214d7f869a10ba6bec48b10e9300e0628c029af70ffc07284049af3083c37f4d7795962b1c1a684309aeb10c45654d73819a0d9a6b8c23f0e3931de11f87fd0e3a31dc4f84d6f892e331c6b6c3871ad7288c4a2ca031289287651189cd940627323c0c83d135227bc50e86410ffa21742bc86cb0f021eac3c68ae69acb1b9c3c64d61868a1b7c40548b5813a026c1d483cf027a2aea05dcad315ae3584569809b0176027445a813d157618c456b4d638872212a45ac0bb15ae2b4c04e809b010a29ec02e8a390d6e22d43188abb026e03b400f8d63104e203c2b285749ac7026c0428a7b00c228e43b185530eae15942b74c4f841e0daa45bc20f189d22d61f98d62821b22d41b240bb95a62b5c6b08ad30d2e1adc0868ad71ac62b0c04e809b00ba28e405d810307ce03b409f40bb81de2b4c56b85d5013a026c0408a7b00c228e4563810f0662007400f80b3017202ec09f83a907f60fe455f8acf1aca252445b89a10c5a15542ba87630aa615ba6b2c08300be0e2c1c4823f0916125c2468ae315e62b2c4078875086e1f3c160410d813a026c0408a7b1aca35a45758cbd021a0fcc09f4d698c5e2b5a6b3c09d0136020453d8109021e0f6409f4d6595ae020453d80b3021e358465ec8111979358e3188aba9ac318bc5754d5f8bde058a6aec25d0e6d356e12e87329ab328a44b8c4dd117322e44b84d578f5a1c6a6aac3390711354e3d6871c9aa30f542874d4f8f561c726a6c5df1141352e07a848d0711352644988569a8f08fc38f4d458cfe21326a1c7ab0fd1229650688a4918b231403f4d4186620e2269fc7850b5216124e2c83b0f5a271269ec43b09b934ee1e1833308760d8a69cc75b0e59230e461805a9a6f027c3f748a3866e228645188a09a6b11444254d33819a0d92698c07f0f72235c4dc89e885470a8c15386430c82050c0a485830af62fe24c5ca0b1315) (ReplayFast.packedGroup 6 0x3b4e0a48bf89da3238c4634adb95b6006c00b8019135d3b3e199897a9d873b0c0a54ecd907e21145d34ecb91d2234a764c34f04c53b1e7478ec592f62882761c8f117c93b0676083cd07862c42760cb17078e2cba75fcebf07760f1c5954ebf96220ec45894a1f8876287a75ec83f107a2d7a75dc339070d3ae615787909d6f172c2ba4eb5891a110426d4eb393ae1e5c4f74eb181ce11cc1bc4eaf9d5e2c4c1e88af89d5f0ef41dd8af49d5b2d443cb8b4c9d5706dc0b24ea997621d045944ea7860e0c2c100425b84b61cda752cbad1d471e5c5dd4ea1857a1e3a74fc5c70f193a763a9872c9d3720e441a8b649d33172c2b24e91906e20d45d04d538daa354a266c4cd1d213a5e248849d168913364308e8f09993a560db81629d272efc3cb8bb09d232d646638b429c0b00cc7024e8f893a2182746cb63169e0ce424e84149a8f2ec45948bb91a8e2d5a745c03300620dea6ffc6ef0692202a55bc83910662daa559c5e90dda202a557c1bb02112aae2a5856e954f15042b74aa38376043a54fc6e90e5907d61a4880b03ea0dda54dca9b16260ed457a4a9b87960ecc57c4a97969a29745954a93960603d45a54a8f8c2e06343084a8b906e20e45af4a8785ae1e3a541c06902c529fe02280430e6d29ee3668a79847e29c64bd871f14d318a41c54a0d83e2283252ec20f186928e65a683e7160928c61bd837905c208b250fc333077e083c1b14a138b3a14ca506c2d90455282e44b8d22804729640114a0394aa280a4fdca5113f527e652489f893ef29c44fb49f594da27d24f9ca7513e527be53489ee93db29144f649e7947a279a4efca6513bd275e53089d6937b29044de49b9949a26e24d7ca5d135d132e40b84ca812728e404949ab947226aa4b3ca3712cd00fe017803e809f00bc0274027812a009a025c0950095009e01b8026809700dc02540939462024a00dc01b0125006600c8092802f005c04940239536008a501ca97004527ee549802293f32a2c01149f79566008a4facaaf004527ce55b802293df2aac01149ed950e008a4f3ca7f0045277e553802293af2a8c01149bd9506008a4dcca8f004526be54f8022935729ec011496794f2008a044c0890045021e0438022808b011401140438086008a01fc03f0045022e045802280830104011405b92ce016a03fc9b900fd003e4dc800e9193279c46448ad93ce22b2455c9e71155249e4f3892691b727ec46d48a993f622a24d4c9fb13ad26964fd89a4920f27ec48348e993f623a2471c9fb11c523064fd88c091ef283447b49a1941a277a4c6ca0d131924665068918920b283448248e1941a238246eca0b11b925865058960922f282c48b490b9416242a473ca0b11cd24c650189309203280c480497b942637fa495ca13125525e650989aa92a7284c4a9492f943e24ba0f6ca1f03d925ce50f89a8835325cc0d440b192e602c24acc97312b123e64de88f891ab26f446a48cd937a23324bbc9bd135d25d64de89a08a4727b429147fd93f21ff2499c9f70ff924c64f987fc925f27bc3fe492d93ea1ff2291c9790a4524ae4ba8522920325dc29148f992f6148a1a1c931068523de496834291bb24ac1a148db925e0d0a46bc933068507b648081ec835323e40d448d591ee06a2058c8dd0161233646d80b080ff235c03f48c991aa01fa02dc8cd00b5231e463805a915b232402d400f915a003a455c8ab001d22a6454800e985f1bbc61742a390860a8a5f4c03b17d11a1644a86849c1b1b347064e6f8dc239ba697c34f1a5d32be36a8cae9c430fec7274c899026322270bc0451c2d132e1a784ca991b205c6464e09902e38826b0c3df1c1134a640b8d6097d71bac69440ff807203fa18cc09906310c5e04c8316838f025c0e340d38052034a2aec83f17d5084e0158212842b00ac10a40fd807203f2124c03b0491091e01d8246849700ec125453d807a157229dc02d0a790126016853a804f009c024404b804e012a068c02901a13936419885e9c630fa47184d21806a34822b2c0450ac903a601880e881d700c4075432d813e0cb20ecc09d03b1013e01f804e98530114614410980820422085c0410215099e021826684c3010c130410f8082043a119c03304650996021826484d3010c13442638086098a2a9c0350aa508c60198230845b00cc116422f806608ba115c033045503b601880ec9bcf16bc6f34483806a120a646c34d1c4131b603584889403225464644f59c462e245008e231712393425484ad09de13d45bf8a970c6631b2744c59b0cad3a0e25488189c4722746f0c3f71c9d31b657f804d1bc130fe0eb86c893e3284c4f88c3e940331b4726832b095e2e342458d8f1c46207c5008a031446217c4198b8b08ca3a0a711c7390fdd31b672684a9168e388c1de8b3115fe117c0eb8c6c9d0f166c3c64e858f561f9a741c85f107a33f45c04e818b361b9c3e8878c9cff1d644164e7d809a15d24edc9ed13b539ee026813e905f203c4174e7986c624e650189389cef1a645c049d99426276273ac17d0a1139ce40988749ce30ab41874e6f8f1a16bc3834e6d901e20b2735c1b7086139a62ee8b7e9ccf0ad421748cf919e01fa732c58f0f19398e22c884a9cc30be417b83869cbf032c22c83649cbb05e41b248cb80b626e44654e5b831a1b0272cc52d0f19395e3668b82914b))) (q (ReplayFast.packedGroup 6 0x3df48104f0b878e124424e848b08723c2c1078741103e27fc2218333196e0d9c0628fdd1f372e947bec69917313c2e21c844315de2ebc67a8e548817102c5768c4315a135264ff881e881712442058d491def2e2c5698a5514162db26a4c491093a122c2048d4918862d545bd889f1dee2c340eb83df0a1a0b7c243868b0d913bde1e3893f175e2bbc67ac11119e9310e4498c429a93124424e848b1a92110c72acb5516f62c3444f8fde9a9318cc77b4cf5809e311a206c3290fd5102e1e38491093a122c21c8cf51a92102c459881f0e7e1d0480b8e5508193bde2218b989a9329bc2218a5299eb2ac454a8443912633d2206cb8b15fe2d1c5b688931fbd102e41f8a2310ba1eac21c83c709221274205881f0e721cfc3a0901717162e145c188931ded102e41f8a2310ba26b4205840d0886111424f84a1066627fc4fe8cb71a923c2c7be8edd115e27ac2d387f70bca178c452820503da3c143dc857b0b5a1912785c83f144621743d589ad081a10e43da87b10b7a192432285d30cc23e6c062861517162e145c388930dce3c2a7cdc439078e0ccc1b3820f202e2e145c38f9b1705405e80c901a9a9310e480f9017203e40544ff8cb708720f1c1998367041e3524810cba51f7e2eba80bc0c5202d407e5c58b81203b224c7f0501b976e3f0c5d750199126213a80bd0151fba35245d250158d1219d45d25013a022105260ecc1d06c940460ef82c90555403e0f08214a01b2c64805c62f16353d2e7a58be4a01305bc7b75007819222a2802d00116953fee41f895514463fea801c6d71261400644e8c489fff1a8c5cb4ffd8d422e5a7fdc4150ef2217a7fcca0f12e619027fbc62f15293fd64ac8a1a9fe722cc40f4ff18d322c6a7f7c6cf12613fb60eb86c29a670f046994fdd8bce19d430a48d991b21a9279dcec510bd348e79d8d229bb322746ec8fdc9c0b227405d8763104e1ffc7028a0a9fd718bc58c4fe9806e00ec550820f05013f9e7a0820f15b93f9657f8fdf83ae0f7c2844fdd94161b847ef40bb81763f727f1c031006a2954344861a8177027405d86c89fc319e44264fdf806600d438648cd8bae0ccc064814911993f7604e86c69fb7233c7ecc8bd004d3f5e0138fd5850a0a0417483189e9f0ccc2228f4e9fa70f1c1df8b789fa318bc5b64fcf943e2e727e6c63316dd3efe33a8fbe9f97112c4254fc985da0bdc1414fc7847e3aea7e2c6d904721c727cdc6e70e9a3e6c3c74f318ffe3cc27e1c74d18793f061d48dcc9f7f179c5e54fbd8db61e927ddc6db11513ee606286189f6f028c07f4fb58a9e185c402870c9f670bac1414f8f8bce19fc30a4f5b9f1e071a0f5c1eb1eb53d4649c83649e97083c7a88f4a9f6316bc32e4faf9902250a5f1cbe31acd3eb61e28d329f572f8c1b24fa990220f9c6844fa7933a18b27d2c0c51ee93e8e1a8834f13f53e8624888609f3f3a5432e4f919f22195a7cec8e301a53e6e50687089f3317745cb4f9797761b3c5d648b78c222f2c29a88b717593e561a786ef10153e4e15084148b4f190c2d386489f2306dc32e4f8f919223fa7c6c17f016a03a27c5c73f047e207c5fa8eba9f0f0ccc7c34f898f563e027c3c4451cb93e162d688a69f0708141b34f8185421e3a7bfc449059610527bec4a1093e2f92773c3391dcd3dee3af870897ef1cfc11f8bf7103d3de65618017003600644f6463b93fe27f44a98c55082e18ec4304f77926e21827bac6610c29365e0778d969ee71b3439e86fe9e470ccc7914f7191e205327b7c671115a26ca7b6c01913793dae00c89f49da33b440694f698ed220c27b3c75f1a393d9619487ee9ec71eb45da4f6190ba33a43d58bb5102e1d4c37387e70e5e1e3c17e832904ba0afa7afc3e11ebb20446e64f5b8efa0aaa7accb891eaf179c30a4f55840a2fe27a9c5490c213d4606483689e9f033c1b44f4d931a2f927a5c6d30da222927a4c5d90bb622927a3c1f7057d3d162ea8b9a9e872df42468b569e83025404c82849e7f050432c4f3d85da0bdc13e45198a3225ea765c3891cc23b2c07f4f3b9892292261bc14d186e0aaa79cc6cf17293b5e76b8b449bb337644264f378bb21b6c4984f3599760d92799c6ef1e630acc3c74927814a053447a8927062d3cbe19984451e5b033c1b24f2b8036005c0214f298dc21c32793c6df0e921c22792c477109d24fe1078741127e378a791c365018a1852790c5c71bcd3c7e3de872c9dff0f1c1998efe9e3b0d9c2fec7f70bfa1bfa785c78d1e16214a78dcc7b143d3c662ec85db11413c5e5b9874b16e93c560668af49e2717944544f1189220f346db4f0b8af23c2a787c7a700b6278a786cae1154a2312601c20f18053c2e33086449807270465b86ff18060d9a784c6db1e0f178c4bd4f05847a08e45f34f038f5a36e66dc881e9e030f1c40f4eff88863bf610583629df71a4c4264ef98b0e262c4614ef78dbe2d1c5b688170fce1cbc384832904ba08aa151c955135a0a8c20a4ef583de1c22779c8b914513bc63ae87089ddf1d2c40788269ddb12746064e538a9e1d8c72988269dd70fe44184ee991c623ca773c49d07113b9636a87ad12f63b8e510885c9dc31eac3f24edf8a9e1d8c3834edd8942127c4624edb900e0e82624c811189120a63a888289db30ce47624ed7902220ac1f083e715f93b5640883e71055) (q (ReplayFast.packedGroup 6 0x16ec8158589128620dc4bd5035973603d45e28b7d08a209ac19883a915e22ad45398363126a24f465b8bf311da25ac67a83890f461e8424a8fdb009640bc819c8a717ca16dc5cd8631171a15043f78565052215d2817c0cb038a048a7edc451117e23044538925038a0c5c2714c0997721b343798b5706622bc455a8b29047e083c39e8f73137e271c4e48bf3122a351c38e838b0502156c73080fb01ea3f6a023c81116ae0cc44078bb9104a208c3ff83a9008e2f1481a83fb07f22ca45be823f181211441b1893b1226273c3838bb10d9a1cf413e871d1d0b0c44742410d83021222023c811101e209441187ff075204345948c0917722d5c11f8331109e1c1c21c8bb106c61cf449d8913139e0a040238d46821b20445ab8b9b1046200c40083a907ee0fec0868b7c9813080c1079036821b0cc41ab8af314ea2c3c07a902f18122dac08689430712122c81990398c622e32086cb0f205e32dc0864c098662123421d83891812250a81bc70b176140d64008b0f205e2e6c4088b5701ea0cc41ab880f17720ea45e29035126a18c45f98b8d07160e2430b8a8f047e122c7c68b2907ee40dc5be848d16d540de4018431086e0b6c244503590222d5c19888250ffe0ea41b38365040611443858b7d17620fdc1078b28808f15540238572a067185c3088f8d0d2640c621882db086d40be06280cd0c2e2e32816c2ef03c60aa2815c38919ea125446750298ff20d8a813c1b103b13be62d280488a4325e44bd86430c8e14843bd869d0b523be280dc6d3066a24c278fc6e71e3d3f96369833512f53b8601e88a71b093a961f58cf09b0b16fc0d38be499eb0e2417a838a992b031c19b83649863185430b818f192922de3a0881e8817006400d8040824f10242058847024e120444f8447093a122c6c28c31127e22dc5a94c319b0a10242058847024e120444f8447093a122c5a688b7916e30c467a48b79b0a10242058847024e120475288b69b0b10242058847024e120444f849d091636147708b5318622c2a770cd850816049c80d8409108e120444f883f0ebe3f945078c550c5e2c040eb86c70d2e3b8442e501b878e36142058127093a122c80d502383ae04fa80dc409108e120444f8fe5142a24e461a82031ec22d1c6188afe9ec31d7c62c4d858812102c42381270902227c05d8111009e3d8431a8a6d1b093f7e34e8ce89ec310242058847024e120444f80bb0222013c6238a551b09049e093840b088e124424e848b20463a947b0893f1fbd3d865b9889f20353a962238491093a20fc19984090c6a3eb45358aad15d22d4c5bc8bad126a319c44f8c551436359c75286610cda19bc3d186bf1dba1a5c7b05023824e124424e848b2046409c7efcb79113e3f7a813c491202e0f1c2058447107e0ccc7f28a15127230d41b285f912621b2c812c2031ef53f9644f80bb1ace198436481d7147a3f92811c12708161244088863514da2bac5bc8fe5809e361267acb0b160a24fe1e3893e99931ef439741278816111c248848b19923f4c74b8b7916da24fc5b98cf515fa1d7c623854f024e19846b38a150e1e24e41018c34824f153c5e5861b100220240988127074133d62488447127e2dcc5b68acf19e9361644f80bb107e1d7c2bb854d0fca1fbc3d5832900da075436486c70cc21a5c6c28d669993227c2058447092212742458cc9116e406c811893f1fbd22de44f80bb0816111c24e848b02220f140279025116e3f943308a151acd40965c4893f17053f961e2893914ba2eb472ac633172122de1e2889f017620fc80c86bf0d921a5c0ea81cf1caa24ec49a8c6718223154504885d0f561f943f587390ea60ca440f8bb500da22dc55585e91d31395634b83c50222111c41f833314ba0d9454b80c51fba186c30a8541100a174c2f586b5155e275c2e785c709961e345d48ee51755332644f849d0916332472a8fe49fbf2d4c7ef8b0aa0470ea41e3850903ae2c2a80cc031006a186a7f2cfe5168d39563af889f0176311c017804f03ae1fbc36483290d161a1c0364cc9913e02ec088804f081639546338a1b1ace19846644f7d8e7e207a664c89f01761d7c2ba86c90fde1f9466485cd039e0c8c19480190455395644f80bb0222013c1e2840b186a080c44f875f0aea332679387ef0fca1c2419185cd0dc21f72205c40b1992226424e8b55092231245bd4da38fde348e16e8708999322646918cc91d2d31761b38c5d1ee5348e44c80bb093a348a645c5511b4511de34e885c8817124441f8333081611dc5368aeb17822de44499019087211e434686bf0d921a5c27e81d70fd62c2c3d58c8b1f5933764978cdc88ef124424e848b0812395431a847716aa2dec586889f1863075c1ef850d08ff0b7c243818f0d9111de1e384390c6a24fc248847f112602ec5b98a61160a11dc0eb868f0d9111fe44980bb06660f1c21c86350922127441f8409192e1a3433c818f20462dc423f85d705b60b847938b750e7e207c4ff8f7d12f62ddc3658f290f261e3c2e485271861408e23c802f0062292451e902183ae0f7c09f501f89fa1b2280dcb73169a3f7c58250178c5e2dba7beccb712f60d8c36a82031e4e2dd272ac491093a122c80c86351ca93c2e5ce869917213bde2eb8642881712442058a6d15d62f045c48c8716f1102e248840b1dee0f1c785893f1886) (ReplayFast.packedGroup 6 0x125c4dc8a750862220c75588769bb3296401a80310c3618c452a495f900232c2058c0b114da1da4765470b8e161ffc413488587f2045e44d8f688163045c81c8031006602c4522845f06f902c6524888514ea045c00a8013002237644de80b112be29827b3c4390cc2212a68ec7b1119d257e01a803312be3d9c532495f8762148440f8a05139e00d400a8013002200cc11f8d5312bd148601a80330e721cfc68e40b1802a004c00880b113ee11940088013002a225c4fb40b1841e1d041d88331081228dc0128833103e27fc4fe8a09138232dc62a8bf30f460d9c1b184590f42230c46388ef13023ca429080cd018e052c05887f70dfe145c0244f29894a0e240d288608a430ec410783310e82207c4ff8cb706c611641b3840911de3ca42909043814a052a290c8330762207c4ff87a3004a0cc465b836308b228dc3d088c711c60d9c8218a37006a00c400a8013004a004450180d3015214844d7867511213ca61d8820f06621d0440f89ff196e21241b140b1866228bc012897b1fca1b4445080f1018e02c2777c3f520453b2e01a802f0aed376601a802f002600cc195876d053238a42b8830b0e5209a24afcf2913dd22462f3861888bb1174456895e822f045c4488015002600444fa89f720923f8a526c035005e1ce42bb48bb9fc226ba448c0110026005408b89f7110a29d45248a4d107e127419c88bb0026004400a906f13da41fc76589e7112225ec4a19055071122460098011002a224477789ef1bb22984366904d997e2992777c6cf0daa29847778a649d970fe481148bba0e23f8a08bca4d110a292408b8a45117641a453648bb9492221408b8a4514ea41ac81c8035006200540098011006622ec4fe881f0e720dec76583e9100a26f4385874114c13b2e81c8031002a004c008803306f637dc1f5904d14a922ee41f849d06720054009801118aa2fcc74783890c42008a08bca75107e127419c8a37145e0094223907f022e0d9449a893918aa2fcc4a88a151c9a3a3c65183891cc2105c7bf8d67034a233c2d6816f1185045e223883f093a0ce451b8a2f2102359c45d8a15141e251462a895107123a3c65184170146045c0ce86211d95420600a80130022198430090191405408e018802f204541fe018802f07520ebc8118a3c910b41fc8408884a0db14542c2488591120044009801520da22144fa887520b7200482d50838c662962442c80d110a21d2840c4b709721ab4049507fa0da222c0098011002a41f483f880d13ea416e82d8a58a0ff222c439507d900221ca83dc8ad12be116a836c0150026004483680229a3b34745324e05802a004c00887ff102638144ef50778d66195a836d06d002a004c008907713ea12e444586af10ee200482dc0350062005400980110c5e416a702c0350066381283cc70b14c141de25c880d110a41d63578876a0d340e4018803320d1358e6b1837ca0db1f348365073903e24bc4fe5071802a004c00885d5004541b63e58092983308fc8368c18a0df40e4018803308ea0df2835d03907520ec4835506da0720ea41d6906b9d162912834c3ed06f5419e22f842e912f225c427411b823613720b9c4e102e6136a832c0150026004436786cd13de1f3c53250638f56218a830c423057d4086018802f2041417e108844d06c541762518e6110bd416e30b8a02a0b30aec3c7505793ce415607a8022823707040778031005e046c09b8a3ca08f125c1c34e058e7638126d3c83f1b4d40e600a80130022202481c9046a0a720cc69a5051841e3812827c6ad1841413631a89e6a073005400980112072412e4fa90498c5e008a823cdf71405411646489b70c5e1a92821c62f14b1410631989e6a07f1cb439987c904c140f636886d3114131761078c5ca0771e8c36886d317f140e64019037913232c281ac20f206532e644e8cb8a0673bc45304fdb8a723bee29b8bf89c0b1c345304cf5925e283a604c5c70cb928d60da84c8904b08fc36b838b01f222a2411c0e506f111f63b48576821b15642ad8be6809711ec23e806c808f203c4088b9b104a208c3ff83a915e629d402385350096043458783fb18122ec42a688f9909e2134384818f146904360258047101e2ee44088b571736208c1d4810d16fa03d419888f920722ec43668af314ea35145d385dd19ea2dac427846d1df533d62468ecd071224f64a587fc821b2e6c408804b008e14d440783a907ee30247028bb08097011c5cd804b1762043458788f98c62153c5c6410d8ffe012c5d888250e12080c5e2881116ae0cc41ab880f1772200c1d483fb07f22ca45068b7d047e11441b1893517e60e1c245848d16d610dc21782e10219012e5e283a91022203c5cd80470a6a30241fb8b7d16ae0fec58780f5066211445dc8823104a40d447c8365126a2fcc67a8cb712d608441358af114e61e847ed83a91022203c5cd80470a6a3024135804b127940be2928564927b20445ab83a9101e2e6c023853518120fdc5be83fb161e03d4198845106ca24d45f98389092a33d449e88ed104a208c5788ab514e640bc3d0903291f3084410480f50d9a0cc45788ab514e6032c06388f91292274467a83890f421bec24a88c7114e22a45f285df0ab21c6c2de85c30a46267c31648f981ea2bc455a8a7312ea1b343cb87a100b6231c461898f1152177c2ac862d11f2)))) (q (q (ReplayFast.packedGroup 6 0x944258a15141e286c4598c551172148443084dd14da1a5c0e08dd6804b00bc5229039006200cc1be843906f602c45288a4900c629d424b80110026005429c87f50e1619840128a6d07e20fcc44c8cbf137a279c4ef823f0d7e1a5c6638a59144603d44a2838c804b00440098015005e29145248539067226e423589f70cc2406452a866d0cde02c4528806314ea125c3fa870b146e28bc012852113fa282462a88b910be328c43084dd09b60bb40cd82d11189018e0088013002a00bc5228a490a720ce44dc846b13ee1fe438580b100c6046c330901914aa19944d786a91ac610e444189f50a42281450489cf117229942458383110e32246b7887913be38146a74883901a220c51688770d86130c0ec4a658d5229926b1c02f148a40e4018803306f9299638580b114a213740e088870d8511ae81c8031006611ac1be4a4d81ea0e3208dc5390fea00bc5229039006200cc6b1870b005e29140588a51149240e40188033142a286c4a288b3117214845368a4d06fa299421c811b071940ce32987908a7302c45288a490a72125c53a8887002a004c0088539149a27d452480b114a2125c53a905b1add37de41a89f0949b29240588a51092e29d440688831add14e629c870b805e291481c83a91d1514e60178a450162294481c8031002a004c00880332066250c4a38945129627044c989cf12da28242908a6d06f60df41f883f3087226f44f384dd09b60c4c18a81c3038a299444c8a4d197e277c3858a610d9a14e44af8a028a7328dc51780250e3e1c742e08be5114e14e47b982070b5a3d2408f86068e1700d4019875d0e15257e4af8df68a4340e40188033005e29141bd80150026004440f852114820fbc7b4cf6913cd40ce5248015002600441c4903312da22cc82689f5005e291481c8031002a004c008803306f6415451e83ef137a207c290c7410a42298282aca49002a004c0089054a09b29241c4802f148a40e4018801500260044019837b07e6415a81ac665106e212a819ca49071200bc52280b114a240e4018803306fa10e408d4a65805e2914524903900620054009801100660dec1f889bd047e29947f1c899197d3bf62268efc859b11341b182cd09b53d2e3aa872e9d9720dc69a4dd9857610da26cc5bf0e3500be0088015002600bc0114093907a217a032c30d09a100be6ec8a3d14920cc400a8013002200cc83c907107f626f426c8a75101a220c6b7802f10e6024c3659065206500be6ec8a3d20f2004426c8a7500ca220c018802f154604dc35c884c9adf02c45288a492072018c00a80130022122c246887710ea26e435686af0d523b2a60cc2bb098210da049c883101a209c39c88730f5630648264065a0f2136453a8883101a0d5c058806500c60054009801113ee12247a58d6f107220d441b89b913de26bc354887310ee1f543eb84c301253d2e0588a51149240e4031801500260044245848d137221dc21886a91d5535be0588a5108a241e426c8a751106005400980111bb228f483883fb137a3f8c52a85d514920cc41d58031005e35bc26e81c1026e03bc5518dc50cc21b0a6b7c451006625b449c893106c61b2c81a44d989b2005400980111bb228f483c907107f626f47f18a550baa292419880b114a20eac1ab806500c6125c6b789f7091220cc840885f1946386c7a5906b070d3d2e51b8a2f17ca26844198451004a250c6408cb712f6212c1b187731e960b4c33687a4a0d7005400980111bb228f483883fb137a292411f8237146e28bc0588a511066125c8408ca31c3601fc4f48be510be114419883ab006200bc012838920d603e409b88a5038213744b68f370f714206228849706620eac5118a2920ff24e44a288b906c60e1c1368cfc9eef20cc33286991eee414a6b7c0b114a2292424b8015002600446ec8a3d20f241c41fd89bd1fc629542ea8331075600cc4478d6f135e20f465f89df047e0e1c4a1897b0d961b348194d6fa0f222ee4478fe089b3005400980111bb228f483c907107f626f45248331016229441d58493062608ec1c3894512da136453a8cfd13ee223c45d8011002600540588a5114920eac6ec8a3d20e20fec4de8331047620f434c8d6e99fb114426d44d9949202c4528849307560cc400a80130022376451e907920e20fec4de823b070e25144b6831305ca00c4017880d1106136409b810f154606e443b44d99106203481c806500c6005400980110382073426c80930872114421d86ad13ee26e44398cfd0faa05941608434a0f33f8c52a80150026004431789f49eab082c7aa4f2d889e3cb269ec3ab091a34f2835ca49066202c452883ab20720054009801101de043c0d983890372123421889b8a0a300d4017876d0aed3f8e00a8013002217cc7f189f7203219d44d788370bba37dc6ec8a3d20e2406433080b114a211445248331075600d400a8013002200cc402906b14da337c1b183fb20a226f2838c031005e004409d813f035a043a837ca15109541ae4028451006a00cc69a8a15127222cc4988363103e1ce437b9078a0d3218465188d89bb3005400980111bb2420c4fa4f698c66008a765ceab01260c1c21b4dd994b237643188fe29bb302c45288011002600544fb806500c60d5c2448a4914b203d481c80350062376433086311406185c7ee8801135e20dc6e2848b091a) (q (ReplayFast.packedGroup 6 0xd145368acf003a14e2858c0cd075e0d92736c0e507de0dea3a5c74b1cd93bae44d8eeaa15f07c41164d55891a3552856c3ef01ca39ea855c4dd09c60bac18b50a98f7e22242578874a14f0cc41c54cf390261f1467950a5919e428e3db8e4d05ea2baa850c7a11189427e49a8362a13b007c074509b943a218a84cc5d5125d425e6c3885ea12b11f48178574a1030b4416a84e29ad308b41bb4aeb8d9a1c7255dc1ef0459274e1e688b681770ecc24b86cd0e7a08fc38e89d3139e252c5128d69208d017605d805d11322baa02ecabb00b93e3e0ba84dc9f07114419883649d9311546f2c66f109536be29a86069b3742046634d9987ce20b26cac3b7071935de1d08ec90739346640a8d189a6f07dc21b4d2b941a3bc2609c0cd06d52ff61ee8e0897bf17bc6094af384420df2577c7b71c992b9e511885c95c703ac1be4adf892e303a56bc59d0cad2b4e3a78bde959f0dec0598a6c8a5f14bc2b24acb85a2136a428c87f10a12b0e0b08434957f27fc4fe897918aa19043bb885c80bb2bcc02e8ad69577221c05d4a1188720daa290c52109b926ae2958552916b058432e4781943a217a39ac97b1286303a1a1c5dd1d8a28b202fc5e71015017602f8ae30c5e2b4c05d834315be379402e87391126284457743438e9a34da04fc3351f0502764558342810b04fc09e80b3021d02063ff873480c3205c405405f90b2027404080850c5e2b4c02f8adf1f7e1ad43c086c080bf017c05d405d90b20214040809d0d821ad4030862f0c662b4c55d85e7113e0174561809b81ca185202ecacf10b20214040809d0d821ad42f389ff196e270404f809b078601745778f8f0c22031406c85350a8226ac0418203041e2afc3ad82510531020e37f87f906cd018604f809d0136020c0408085103e0ea4317863315a62aec09f813d01ca03647bc810f07860f1c5678abf0eb634aa02fc05f116a366202fcd9b13fa31544498aef1066216402f8ac3013a020404286c10d2e1ad442e87ab0f5a01845734ac78aea40bc2bb40618e221bcc04d808500c22b1c2b78be10aa6179c30a80e51b292b1e2b2852f1cb1017e44f805d11262bba02ec35713fa31544ff8c81159e216404e808100be017404288471066414c3cb84890cc22b9c36086970d6a331c42e8861158e1eac24584911aee2b2c6d78653085e05845fe878c916b1cec40f88b50175424e1ea8378a1230d1c1a28b45211f11045a14a698ff629a2846c8b909b514e61d185390741422e1a383772113119c234806ca10f21ec3ff878ea10b0aec217830d0f1d420e4018431086e063c16d806ca0f30fc41f9804ea0e325dc513506b8dca1c32789c5e31e2541961a38822a0c305f40b2505b909a1a3c236884e9d871924320819f02de3b0a828c9c3127240a437f504b8eaa09543974961888e115c25389611185408e25c8876a0432b1c00c8017003627e280cc32b0fdd3f1e42f8ca303360bb45f24f69913e1b2251dca3b1572232a795c05b13c61e92727c6f9205130262f38c091a592abe05e8aae9c272aec00c801b002e279a705c33107560e1a66dc80910020e7c1d181b90211321e5c98fc716b9012e21c84e280230044025440b8022102a47cc01111f130c60088c30989300447954be38022336a044c0110111021e008808680830044020408b8022022a021c01100850116008804494ff004453f469380221a4a347c0110d1d29b60088e0a94c300446434479802211e2342c0110d091a0e008868280db00440364a59907a1a6442e4a518b5e167a522c2db20c129060c08162947b0b6415f4a0b830605924d7c3b10662384c40f48838dce205c39b43db8022282a106c6e70f7a1cc2103c6cd0066046c7828be504fa0b44453411b847a3cf438e4033841a081c5fc402584120cd41b3401587ba0e72009c3e51c9d00460128015002600440198a4502360f6c1ec8f6913e9046e441803380660ea408d8a3d204629441df89ae8237046c5368025002a004c00883c1200227ea08dc015002600441e183c713f6046c5204033802a004c008803320962964685802494b300cc0128015002600441f389e70c62008a019ca5914c200cc5284a61804a00540098011113e31244fa8633204228f2019c033135f4144520495f97c630d2019c011002a004c5019019006629844af89f50e82207c4ff8c81135d257e00880150026280c44c895ea0af1b9c3e99058a0ab211434c8f10a09b21f443a503983660422777c1b302c93b2e3aa8cd09d171134108836a935f005400980110cc219d434489ae9c4b198469a41a9828e123c0d44e05862a083413e4dd788aa19ac4254d6f8d3e21826b1c79713ed032e22c80cb06d529d63508ce894ab29541314a65839e1432441c883148929561858e2494931eb46e04a3786221fa2517c49b118928b641e869910c126be4fb8ecb135d220e81c8e8a8e17195c2e7878c833706640cd886085d321ec3ef8876806b1d7c3874033806a00cc38782e90ec629b229cc30904c51486640896a88d70cdc4bd4383906a212a174c015002600440198a590c5e3d84501411b94b218cc7778a3c80c70bd403140b183ca07741b1406385d2136a018c33d0bb625ea017c0a317f100960178a45207200c4019837d087202c45288a4900c629d424b80110026005429c8339137211ac4fb87f50e16) (ReplayFast.packedGroup 6 0x459615e878f1bba1f542cf516388c61184036515d8e9a29fa86bc46f08da01b2860c57b118941968608b9b0bce2e3c41e90650b4627f462a8a05139e27fc6408809100a3f7c5cc90a5087210bc245885f0f56435a852c83d15aa2a6452b879710962e543d187a10cd61e3c46187ab0f7a217c42e8b93034e1a7439d90a4a18343045cc887d11a2213c2368692a183419486090d7900a1e5c3c78b94a13f0ddc6bd837ca0cb17ac2f48023057a2e543cb8b991fbf224c82d45a3a0ca17ac2f480230bce2e3c40488010ba620148ae873922c22e4c8b28b4917b21cbc39991670b9a45ac5c888b716363f7c3e287bd00322e6c5ca85a3107a1b3c84f82010562435c21884d70356458a86bc797173211bc349806d21ae45b62a58576a13f080c0f88219085e2ccc21c8331125e427a8b5d15d22d345847e18b9297b345845c987390bd617a4011880503de094458d874117b1459e2459165169245748b08b930e7217ac2f480230bce2e3c4048801100a1cbc39987ab185212b426181b516de2e6c41e885f144624e48b38201057a0ac45ca916917b32f645c851698ba61b3c49883310f2e2ccc5cc869319cd459e10181f1086a10e46c18b330432088458d8741172145968ae916117261ce42f585e900462004402825d1ab61cbc70b915d0e7217ac2f4802322c22e4c6ad880504ba200439785cd0bce2024265916503e210bc21b81811ddd4596404880504023a9c158840b037606b48b1d13b0d81458639c85eb0bd2008c402873f0e762c6c5c8821b17b1457640f9065a2ba2d241d89065166545761d485eb0bd2008c404880122ba2ccc1e383c316362dbc127915f89520e7a8aec3a90bd617a40118809100245741d1839f19b612a40728b6f22860f3458d515d875207bc1278cf122b72c6c8acc3cd16dd41961d483b7077a2dbc580845f20c934c642f8ca31a612b2e16a8acaa2af0ecc19d8237208d45563e087c3002d454e8a986ed0dde26f28a9c78d0f260c1c3e08e6aa2a3036430a514fa29e2c7c39f8ba8a29f1cec3a08b20a0f32ebc3a08b2680bb017483c508380ba420a845c05d2115416e02e905a8023017400848f980ba23e2618c05d18612f8e02e8be28033017400c401780ba005a00dc05d00351a4e02e86929c2f017470b468f80ba1a3a530c05d14c10f6e02e83da88f3017423c468580ba1a12341c05d0d05013e02e804e98530174614406d80ba01b28a6c2d520f5282e00e81f1086a06d4505514b86c60d9c37f81770b56231a8a4c21105aa0d8a8a3c7530f8e158c040514580ba1a0433e806ca28720242f485eb06f608640204f6b80ba006c7b54deb80ba1ac43598deaa283229445383351df944fe3178b9aa1931ffc5ea508980ba42227b6c2e1031e1212470c8e111f939ae02e801b1ed9256e02e881707461ccc864872e89af06f473542cf875a08fc39e86cd041e1bfc4df89c713922fcc48a8c6715d61c7c1c3838b023609f41b183670b82068c16784d702ee233c4ad513d9006201c3998a9f0616098289dc05d0d0e1a2c0365139a26e2f1441b8ba6a26f20cc41e8ba4a26b1e4c3c68307057d44ce02e8019002e006c4dc512d8f1a44b43c851318ffe21bc3c64c1b876e306a897c7bf0f1a1e4443a912d8dde0c1415f512b80ba389c47c4e7f901e39fa894c7070e1e15dc372804d045514b62e2852d0b3d449e01085990581449602e859500da19ec0a98658a1b306cc86c512384060b8a890c18503b1447e3a6872ea23b0ad43c7511b85fe1fa288cc6331665445e3d68b3aa18b1db48625115862205ca889c90b1205444611f82430425443e0eb86c6a21b245c46150438c8e19040d09042a2171ab4884c7cb10e5441e25c84b71ef1441602e840d0d1d440e0e686c6a12b4254880c05d0522013a87fc101010d43f60e786c2a1f70b5c19650f9815a052a87bc251053543d612f872ea1e71274878c97b21df288443250ed85c210ba0f4c1e90555438e8718606a1d71a8c43081a30c5943a649b8fa0a1cf1eb405d50e598aa25cc430885d0c820be42de8d30a1c718c406850e180ba1da408b86bf07f20fdc027847d0aea149469050df8f2e2cea86ecb2d06722caa54bca971625436e1d583bf1625436605c81628817017400b840aa1af15a42da50d583161222869c3050f1d433e26290cea1a31f5443950cf8fae21d2866c05d0032006c00b89f6a19715942ba50c9837230a2863c04d053d4316026829ca1870c2c624c05d189143063cb87bf1729412e0218041074d29ee39e8a7a92c311444b0412786ae049a56fc3b515bd1cc602e817f00d90206040873092c311644b0412784d6049a31dc83f0c7500ce0158032821b00f40864f7f90723dfa772c83b1dc93c1601d8f049e1b298c7864e1d907e38727d0c83f1f413bf61df8efc9e1321047844e9f8b9e3a7a6abc6d51aad3f7e3e4904a9e8f20f47ef4d85807a361212dc6eb04b53a3e41f8e8e9c3f20fc70f4ddd8dde377277cc5151df1011e406804683d70b2c0f54a4586063d1a0fec1fd148928f60f88a3ca17f017400c80170036277a688c05d0032005c00d89fa94ff344453f5039817240e253fc05d002e006c00c8a7ea17b06ec1d34cc380ba330a624c019189142ee40883e71b99214e2328852a1730f5425a839ea16f127475d50b588a2360e1d58d82a167))) (q (q (ReplayFast.packedGroup 6 0x2e428b3c06d22cb1f8c171516188e611c403650a5a14a1962889c5e71a5a429632b81590b2a01b2813c45100c6136c1b182cd04da3e161249113042900be41984970e2e1b5c01742d188a220cc4b68a15144633f426e8d3505a23f1c0ba8f849d57136c720ccbb06c5214634488509a5f1dbc1f2882c9a4f349c57e83b715f1349e1e783bd16892f6636490270d7d2f5e421884116bd282e3b48c7e8d23213c4268691002100be22883ab0662217c5118a21145224e44a28c8111720e1c1c48d35059a0d9405881790b5a00ba161c2db0585182e50f86cd191d168e110870c89d3179c5c785a316ba310c5cc8e41173613a43058a0b17ae34bc5b78b490916349c8b08eab1665182e2748a09117227f462a8a05139e27fc6408e411736310c5cc85a316ba206c2f585e90046179c5c78ad51532295c404880522ca2dbc5ec81f703de182c24e8b49049e2c6c0938b3307aa0ddc758843908e242945f18b908c1717ac2f4802314ae2a6456a85e7171e168c5ae8c43173239045cd84e913fe32044fe8c55141222e48b28b6f17b207bc11a8bf3108a202443091611d761a5c5998b49113e0f541bd860b0d7d459642284410922324c26e84db0cd219ac56588a71f8d2f6627489fd17e631544ff8e411736179c5c785a316ba211456a8a99101220042e9880517b21eac6938b490672127479483871cc225ec38b8b931a621cbc36787491721349e27489fd18aa39045cd8c431732179c5c785a316ba211440d85eb10122004693848b10c21a5c44f916116660f548878cdaa2c327fc6408447066618ec6b34d2793fe32045cd839f1a4e0f5458d8b33088e0ccc6b381270c752f665cd881b10be15742458b49073e349c1ea8b1b024e2cca274cc43173213a440f88010e7245845c9880517b21cbc3de8b9522d244663cb8b9089d3282c5b78d2f09160ea47208b9b0bce2e3c2d18b5d108a20242748a0f18aa218434b889f0d7e1b1c30581d709ce2c041bc83c9223113a65058b6f18862e642d18b5d09d22ccc1e48d671602198483ac89f187d13a65eb8b4914162dbc69785eb0752310c5cc85e7171e168c5ae8845101220047558cdb104610e427484e71096419633086c89d572f5c5a483a90bd617a4011880903de093c1bd8b1b01ca0f445804d2f97ae2d241d485eb0bd2008c4048801073e0e841278b1b078e0f445998b0101ca34ba5ebc3a90bd617a4011880907620ef41dd8b3316022c6c0728bd69c8339042f585e900463006444880118021f343e58019097241d2720c8871c81282e2f585e900460f0c1e68b33163608645054e4198862e645b785a316ba11042f38b8f108a17ac2f4802303b62b5454c8a570ba639045ca8eab0cc2212c507897320ca1a5c35686af0c86190400c8147029216042c182e517cd419640285d30b462d742f38b8f108a310c5cc8b6f0bd617a40118e41172a3aac30484410cc2212c5078a1511664194400887710e60c3426387cb003141965a483b70672207c49787390d9e1c1c5c84eab9002419443b8873061a1f2c7558018a0cb1ab435780191ddf1f346f788749d5706bc3614e418f7e201483e878f0d5a1abc15cc2b900313006400907d10ea06f435684b70031282e40483a9079e0dec0728b008e6f1f6c43a45a38bce2e3c56a8a9914ae20142d189ff13fa320462a90651722282c5cd883d0e6e10e4600848b083e217c65188611fbe1eac34f8b99109616b4335878f172a1e7c3d988c49803168c4ff89fd18aa41945c88a0b17361cdc21c85e7171e20f450289cf190217ac2f4802315aa295c40488051802059c2378181173210dc42582bd03e216b45ca87091e4e1e7c39c87611726229c58d87ad1aa6355c524885d047a3612600c5a313fe27f462a90651722282c5cd87370872179c5c7883d190217ac2f480231012300421b8fdf02ca3aac5cc81ab109619843604c01900a390239bcb9b0bd617a401185e7101220044028737180210bc720c1f105622f8a600cb8f107a122c42f87ab180210d40da81648e6f179c5c78b9b107a17ac2f480231012200440280670e6e122c42f88610f561a5c89d8c01086a05f43604c01857a07dc5ca8a4922cd1cde2f38b8f107a17ac2f4802310122004402842f086207e415b82bd030605440be8b9500321b042e786970b96217439b87ad1725282e8328b910bd617a401185e7101220047778c0122d601b4505842f08620adc0a880190f961ab443d4a0ba0ca2e4477788090bce17ac2f48023180245ac03685a313fe32dc4fe848b097e130c25784c1169200645b787cb1c82080c1108a0b166623446c18451173139065f985eb0bd2008c2f38b8f101220042e988051c820af40fb8b95108245945998331125e1b548b3d11f1725459640480e706f9390621a820102fe08d48b74c01a0ca2e4477785a313fa2fcc4ff8cb70bd617a40118809100a10e48448b331c82122c25f841f095e2d245b78d831802382a720d06517223bbc2d18a05139e17ac2f485e7101220044028e41031e061c44386c89c83008c0369165043e0b6c5ca87091e4e080421b8739172608d475586d51c821c72777c5eb0bd2008c2f3880910022014034806b19162f8c5c9820303de07c4110916122ce2ccc21c89af169212fc1d38eef086d45be1be8e0b166545ae03382b122cf10bc21a84c302c9) (ReplayFast.packedGroup 6 0x17bc04551dda3ba491600d801724873acc8664a838036005c5418552a483139c364523994822152536ca6d05fe0c3491c523fa47e20fc41d8b64a47f2dac4218bbea473224c3f5486d90da2132536c48304b648f432e8a6d0cad48a62779238a2cf02d48b34e939d362da44218bbc94db02342b582ff061a14d43f587530eda1da49138739091621b48fd92290d2e0e9474991ed24420d1443086bb0406288c459881f075248fc09e8a31016a29b291fc0b90212459c09f523d8bda17bc044523989da1b2290fcb8b242718bc5cc4e93a3f63b048f6881f13fe27f44e08cb718aa217c8fa920319c72da459f8b7b143e2c9a615d16917050e6e034806b0909096e1cd825b246e00649098ce3243e30aa671c6e50e0a4792615d2130736096c91b80190982472421088550bce379c32b869702b20d4c20484bb05fe0c14245853519c630ac91c87390ed63a4a91dcb7308a22cda749d1fd059e3a4c430922f1446270c90152398a9601b4891c21d05c5338e909825b2392108442a85e70736379c32b869702b248dc00c84bb098212ac17f830509161ce43a991fb2472026c39c85350a961db4036912319c548e68fe91ed193e48c2909c39b04b648dc9098018a46f06f40da8d2ca46b075403651f7a3ee2eea909d213243f1bbc90d5213811a096c2f3801d2426472212dc75f04b547961a983091f3f0adc100425b9f3e0e6c01085350aa6120c035856704b61d4c3b481bd003212ec26084ab056e330c1a991e519ce487c100876d046548ce5cb8631161548c6693881ea43f201442a84210cb947963b68739091637748fd91fd0d2e0d4c91082030402201432e842123da218451188b323fe207c1d4837684b737741a9848b23ca196c32b815f085a2014400801919860c3425584c10402096c1018769243d48be58f8ba917562d345248a1d1b8d487e8fe87390eda48728fed1eb23f948768fd8de9243e1bfc4df8c1118aa2724502921510c248b490e861f170e355c5c2522d9636274c5b752159652274c5be4f9f8042007490a88050e02154c24180691f3e195a90ac75f242948ae55b883f16d1489631a8afaa4370c3486952158736159c01085350aa6120c90b8069242a007400c8163061a196c3c6921b0cba200412d8769192e080c2458739244a48a655b91fda3fa2f12912cde923f6489490f5227913e1faa912c6970dfe26fc62a8861244744fc5c652219bd21a5c39c921f0dfe26fc6088c55140a21845948b7d13a62f0a90fcb831722487631791faa43700740b1865b00320bfc186921990da1faa90ad215242f06f40da865aa42b007400c8cc302c60c1432e88090401484e8b38614a4232d843cb8b64a41f0d3c90480e7043a01b28b3c17f02c520ae44d882a8737459c1cd808f003a30240b1817f1ead33b61998cec84cf202c100881504cd459e3af9166a41b1b5438e520b970e1b545c25209a2c2481e1ea8376a40b2d742ea8b5aa2cf0e6c0478483003a00842a9806902c6459a8eec6b10cb5459e353865a873702441a991dd1812179c21691670dca1c143b087490735459e3b49166a40737a4900c6ff0f2e2cec1078b22a2cf1a9c8b351ff9d7e207a8fec83310762ef28f9c4ef09d61faa8f7c3eb1045459e8ee8c09084221548f98159085a179c24585350e72195c2c6859b00da1d4c3b686bf113e459c101821d19c737a48f691fb1d8247bc5d78bbd19c62eda8f7cde9103e27fc4fe89c118aa1bfc8fa91eea3f72eec8fccbad23ef1e5c5e04ce38dfe338c5244f639ec62eea8facbab0f5a2ea28f9c6b123e3221c35f51dd8ebe1a9c24191dd0fbe1afa8f7d1eb10bd47b67498bc4859f2ebc5588aed176e2c9c5aa8b3f06620b3a615c6eb185537a66f48bab0daa2ea21cdc20104ce0e6c40551eb906620d45df51e9849e08028f3c83310c1479632d842110a9478e1e191e186622fda8efc63515f933164098cc4a3bb159c2e851db8cea1afc44f8fdd22421b028eccbe9070d475e03685950f1947560dc81b3086d474e5db8665173d474644f910e98a71cec5758c53103d2b5e2f68ad68f5f08f43d7871ca34300648d051cf8b661b228e6c4b10a19472e1958755053947262f38c091bce19728bad17506f9471e3e087c3081547163f587e505f60b5c3b0832ca2df01b48b0916ea1ef086487b51c38c5e2d228e0c7cf10f546fe403837aa37b089c3a78708a377088c1bf51b98dbe1d3c3974ed382863b4a8dbc78f1d5946d67568b54a36744645ca515d8dbe45728d8c103080d46be1ef839ca35b1f3482651ab8a921b8c38351a98eb615845f651a7971638fe71f8b829e971f147a551a588a21372569c6df15a5468e254843097fb256c5fe51a1802e006c4f9519f8b9e06f41868018a33b12cc661834507aa12c420583a2a3371f1c3e4840aa3330c443f55197920e231a8cac7971751464e3e2888910f146462ce9134a11b423450d518f868a0f5c704518d8036005c00c80229e7f324c20b86611e7d462e0278574a31301b42a88610a30f1e5c59351858e5e097c53f5183a27618528c0c22106f545fe6418c92a2fb13141cf517b897e21ea892c6ab224945e63e1917786421fa27c2c1dd05de0b247c2517586960d244f951738f221e340ff82be9a3b1ecc68e51719bf621d43e5840aa2df03841bc516b84ae205c1d151698c5e)) (q (ReplayFast.packedGroup 6 0x2d52954cead093a4842953c62712f54a965b48bb7177a2d543d6855ca51b4a4432b928d09054a8e4a98cb7152e3acc70f528b96c212445b951db8136195c94591daa5432da42488b7aa53f1eb46d3529d96ca12445bb529b841e2cfa94cc67f1a414a5e19187ea9a2b1ac43598d14a52b005c0b152938d52221c35f92918cea348274fcb6917822c9c5aa8b7b0776123474f528d8cae1dbc945c08f1bcd4a1e3cb8e8398562eb2703cdef10961e5c70345d18d4e17420c1c769030521b61a3928c83074a2c2a1818288432d341d88b368307060c2a0928a84b70ad43c94183830619e412d418384b61d4c0c1928b0a4e1494948876d0a5617b400f86610a6a1ce4436865f0cf610b45ff84208857174400d4421885610844058e83101647f424591fb103248749438203246d21b6945886d04b54a4626084c300361ac4947c7cb0ba13ce679c8b90a517096c33a928aa51b0d4c11749e7868e279a945c25b25131d7c69052879d82207c4ff89fd19023154919862f17362dbc599905317314a160dc840a9f1720e47598f8b1acd4a0e5b38d6716794a061dd8bf6a4d3202c6ff834b010d49665948b411f5a2c3a929c67b00d948ce5c39233171948de1be837707b203aa919ca491709134e04784d2a42f0f5c92e44ef96ba03d457d41838ebe060a276c4ed09de1b1a904c3452411479e31a862f16014546445910ea25b48cc5c4504187b249727d8c34524b13e2e7fa84149d67111c2208b2e95373b0454d8b789d3f2da45aa8bb717823e2c5934def96c2324c5b9418384b619d40c14d9b861a37ba269c09109a53456866801b0032005c759418384b634840c1886d837a49bc17f830d0d6e1faa380cb8708df18bc5ca428f97162e643178bc08307120c12d8d210bda007c32f8183036a058a12dc46f0a9e21b4237870124360a3c12d8d15037a49e43b18543209134564368d1508dd279e844837c88df0a3c90b85e713ce2154236846f08423ec403649e79d3e485c91b828f2082366c93c825b09161ce42b5854100461da44f989f71066010404586970bce3dac4308a231166207c31983a913ce026c09e8f7903ae0f0c6884e9f8d5241026cdd0410d2e485c2f3828f081221b412d848b0a6a0c3425584c1060a12ec90d90571d3e44b440381610b2a10d48a890890c2a0374036846d0ed21ce43b682cf23ce2f0c59e8b2516f22d4c4198d9aa3cf48c44fe8c5523ce49065cd91138c662c3a820d217246e179c147886d04b62b5c5ef91131a5a022404582b50842008c3b4876d1ed61afc8b2822f01364102914c3b7103d485e147886d04b6120c90b88b51d123a7c89685cf00361da4824512d8f1a1e44402842d0cb93a7e1868be101113a2632b865b100a10b43c9428f851e153c436828f0e02486c12d8e891d3e1d8c0de801700364122744c86d051e3456380921b04b62b5c3b18c09209217bc7448016981306d404385ef0cb10a3e147825b10da44b491b85e71a2a005c9298c089a2b0a3c12d886d225a48dc92084d3099e15ac2a0808b0082463491490011ed618cc68a89e6a483096c436912d246e1aa43b7c5e724a61962147c25b10da44b491b85e7061a0c1417f921b25022f843ff88070b2a02248a8861522ce037c06e8d2d00da1aa4147876f045e0b8c9208bd9111e49a2920c89d24810a3e2f38615192e0bfc186828f244e0e92147c0b301be0bfc182830909620e8c934828f080d44b6241921725022a0c92386571d3e173c4d5806b22592a0e2418a83003619742a9880500d644d2940c30d1d7244b293fc54d00d949f650e8a48a4f72f7c92f8656a4f3005c2e388b58bde22d2824c9f52092280a93bc0b1204d49d65e1925b103d49ce353801b002e49c68c6862f140521b63af886ca4df1a9c00d4c879692321c58d526d9d82207a935cb67167a0ccc20b526981be037424082e300d9499e5ae92658c662bea931c3330876105a930cb8d173618bc5e1524396ee29245ba4f5781221322436c25b10da179c91b8f5723920584210885524be195c92184ab24c1490e43685e71eae096c8e4816124be195c2108855246e498c92184d10a820222924c7ad10c9490e26092492485498e25d92618d4e490e00d9242a4bf379c293808aa4bb0d141bd5117a22e2ce292dcb5707622d0292cc3d51461495e8e491671fb949568ca8bb2a4a7459c30a5251977a492e3d68bb6a48b0fbc1bc4f5790da47240da91671ead48f6232885490db325c43651dd845e0b8a6cfc811069a202a436c25b10da367c3b491dd0906485c24592450e7248f434b86a7002e3dac8108a6d0eda0eec7355245a3ba120c90b848b09521ce491e86970d4e005c6888f6b0eda29b41e68e6aa47b120c5ef86570bda488675989f6a3bb120c90b92492489367e436848304b6122c25584c1060a0bfc91e865d0cae05842108159011221546cf4bd197a22d4c1d58b7897a32f1c5e84d9f8a6a14fc03682e3040647f43b487530eda4882536d1fd23da218451188b3103e47ea436c483242e096c53691dd10da134c267924b1506491c32b85cf1b3d493e1a28d129b3f22546cf84e510ad21b6241921724922a0c436865aa3bb120c90b91dd09a6133c9258a83248e49363538656a497120c32e8801101217b42f78041008648a41d151dd8906492454191dca4931ac432b92478bda) (ReplayFast.packedGroup 6 0x37a41a38203045a2aec0f8842f08be0dc474191ed0dfe26fc6088c55140a358c32b869710ba4ab45dd8b7713a62c8a6b1c801073e4b8a557c0bf03061c1467388b50ebe154c3b691f1209201a42b38347155e3da444f845f03ae1afc21780eb0d4e0dfc2819227060e1f72557d1f125c222d41a38e8323da2abc32b86a72096358c4f7504b80323e7c12c92e2955f47c48f688b51d060d1c40092e3246e2abc82552e3a3f64aee69b862f21cf2e4c58d8b6f172a439c5a44d37970a2c645b68b8721ce2d1a557c3472576194469b8aaea5774b8432d86bf084e1f7c10085d1257541266ee9048a5c3057c355865aa5bf2e1496ec62f17253e7e7cf8018a5b70f346dc4ae3868e117c7528ae2a3e31aa48f8525f8f7e475a382c3470b5e120c8448705085e36244f381610e620ad4158925ea5b3097c1cf51678bce4aac8e48de7011e459a954d2a902114b5e5d48b2116ea287c59c4faf9f5e324a05fc769017d43a68748c92a5ab2adc42552d3992624dc6d34eb3956e212c7598b6b165a414c5ac517fa2fe4b3a968d2cb16b54b3e40f83cd2019380e11f8e02a43b3acc90e8b2ca59b04142054c878c5e321a965c62f16b94b2607a8ee6a58f28742ae4129873e04a41d352c582ea138a961c861253a1eb495952c186f613dc1be52bf87520dfa95ecfd116dd02e605c8040a57709646244f439e862daa95cc89f21f94ace5b1849116e94aa60dd92a8a55f125c5ac52a98366196a7a2cf4517194a9603680e323051c2e2cd870aa54717bc824529996820f0c5be52959a2244cc7d091a0a5270d141eb8376a4d30b7c243524d80da039c8c1524b8b36493291ac6590cba1ac46f3512da25a38be8f38e2e8557106c20b82f1055527ee41c89faa0ef1acc047818305d2200483b86590b5e379c3df815ca43b11445ac52058f7e21e28a0cc4b148539d68a08be48303060473a4c8796ba2d245b7848d190d02fe3af80be8427465c10951c786722d4a60ecc1d103d02ce0598040a3833fcc8d8cb3322ab18cc57b50dd8f1a0c1c3c94ff387620f2457c4fa394423a3a788cb631d1e2d3a6f6c2170529093612682009af7204c8e04d7790f61dbc32b4d2d84460dda551d24b23f51dbe2e48de6817f4a5405f42b996b2125c5a140bf954602fc40285e71a42154c241806b0f1a1e4c6e491350f823c4415c40bfa52202fc3b78a83839e3da23b7c76d0edd27ee223841a8edf4a4c55181830e7227ec3d587c322aa1f0486191c7003246844de89f5150648ac3b786971b720ea41dd839d204127ee55180bf13f6152c44f8f69081a48d254dc6ef05721e3a4fdc553090601ac3c687910dde4ad415f40bfa5221db405f456b9f2216540ae83ff8d5634b20aec15302ba48740364265874e0e7c8d88040817f4a4c55187530ad635dc05f82651f22120c3c386151af61aac32c817f016a43640d5813d103249a40744265817e2a8c132854b1bda1852132c4831f2102fe6bb8aa30ea602fc3d587c322aa1f0400c8e6b217e3dac688902113ae0f3411f8c52817f2a8c3a992931aee3a7c2b581830e7202fc2a586150ede4aac34b859b13f64abc377878b1fe64a94132806d063a0c3a05fce9f156e154c24180690cae1974955878d0d2e050405f90d90d961bbc86e926107fe363c266813b1446288454d8931254648126bbcaa303064aa42a586151aee37b43ef8f118d561afa6f6c6ab2531307e60f8f729aef2a8c94987531f46060c95486152556166c2a587390ede1a5c78889fb255e12043ff86ef0f1637b4117806d22ca0b8c3648bd9063a04940978d769e231f0c8aa91a11cd644cc7b58f111a214abe3c789fb05724abc15792a521994abe03682bf01ba02224fdc0e701be01b479989f313f626f44dc89f51e2348ac78852ab8cae495c32e4d658f7a3592954c553090601a403586570cba06dc74a80bf21b200748aa91350f221ffc52283a6a54b005c73591331ed63de44eb8eb3127d4a6632c876f0e6202d490ecf33010d43762a9848300d60e6c32e822d22ce0df27f9c0690aa6185407180e701ba2a6c6c789df13f626f44dc89f513f212345fb4fa3868a0d3c1a88fa313da27dc4de89d71372110449f89f49bdb01a42a9861501c6039c06e84072561363e6f690dc9547060c29a873925263fcc40088090bce17bc6908553090615ac3a9876d192e2a8a557c80910020e9c1cf83d9155d2a8e03492990d2e363c55191fb23da48fc95792a5255647fc1d4813d03ae0e6c74f837704064aa490e4d8f8d2e47b435586a7256247ec1d4923f249636e444f8f692572363a958c3a1073e010412c840aa533196c0b181ab0d813fce7f99295a532325a946c49d168d495e0db91669fe74a4c0c18739251a1a5c94886ab0ad61d4c3b68ff323f647b495992ab255e0ea404281d71d3e4ac46154ff3a3f64a44355925725221aac35391ed1bce154c32e806b00d21a5c91f8e9521b2459c94a801d045a4aec44f83230fd61eac861885d1fe60e7295dc39b24960ea41bf8ec09fe7288c1d48ff2a573140c191840b0741492e91f8a6d103e4a7494589fd18aa1e5c925885ca56f1f2495ac323244d4ace8fd92ab1d5e026c75f52b19d5a1e5c1dd8b22a55f48fc8fd92a51d5e207a956c7ad0f2e2eda5e3cbc717a22caa952c9fd18aa4a949548860a55729b49548b69093a))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec036831d0fd61f24183852b0d5247f432681830a6a1ce4818843308ce458c16791ec8c97150c551452b954614ac05f864b21ba2902605c541154702fc2d986750ebe154a520c6a70d56006a2b5c3230a1502fe3b480be859f10246f4832f069a0b3c91792011a6e439c84c89be89f321743d6856a817f02fc29385ed09f2195a433c797254113e605f85270bda007c27c88670cba3e4491c473790261cda433c6a9030602fc27c85270a5611942a185ed0cba007c74a817d00ce3e4452092ab0d2e008429a873917e21d4c3b691ed045a47ec55192bf10cd2fc644f86a70a160c8c00d4bcfa586217227cc0bf0a7e13e25e3cb31041e2c6227cc0bf0a4e17b432e815917e21aa427c4ae785fa0b8a328d089085d13e605f85270a5611942f68f910cba13e43a9865094db2d4c24b8b7893db2dcc6638b4c8ca305644f684270a86194429f90888ca31ce429a87e30fbe060c328853f22c519468f691fb23fa1a5c83b86510d4e006c4fcc253061d27b60c189ed0a8647ec1a3842f0a7e008403682ad0a8249ca4f6c76d13d927de86f8b3e93db150c010822f0a7e01b48b282ad24dd26f61078b248ca72f3c1db83bb162d13e63a980bf0a4e17b432e8f9102b2060c27c83470a7e01b4844842f055a0b5c378801a89f302fc29385ed0cba3e4429584650a8647f40ac86970a6a1ce429f85410eda01b49308653004208bc27c801b055a0c7417144f98d2e173c20684f890db0c9c03646f18b9e1faa329d16309f119468f691fb23fa2f1c40f8a6d1b7227f482487ad18aa15ae5bb8cc716a1135e3178b8c88cb17b47c8870b0847437400d42b7901a22046fd41ffa1be2cda05fc7690eda135c0c180bf03fe0adc231875f0ea6194437887390845118e6ee86530e09108e21c84230ffe201c21288b513ea27b40218041137a275c1d3820f135e27e2212c8070ca636fa211c53510da16bc24190d708461efc212878f08ca0ad4231806c884721b43298697084610dc15a82bb0f1201b423184650ad649e226bc1ff017e060c4ef876d09ad277e1a98e3689af0adc0ff80bf0306277c403842f0862135c15a82bb02c205644fa806d0a9649ca4efc7530ebe0adc0ff8651017e1bc40c1873910aa14d44ef87bf084a1e3423286531112302a4efc6970a6a277c2d78653086210cc1aa82b508ca01b40ea8f6893bf22d47c8878d22a627d44f689f313ee1eac970442386aa0d3421189f513e627dc75f878f10664882436c65d084e1e4a382c3531c851096359835502c2306493c42b78eda1d7c37881ff017e194485282b50cb2057c32b859b0ea6060c29a8739084a10bc675886d056d10965ef842508c20b8423286ef1d423a9c00c446593ea27b44eb89df137a49b41078c1e856f1f8417141ff8eda07fc05f86510e0a3c8432e81590ea60adc3af86f10e72215434b8535087211b4232806d0a9649844338b3d17762c945d68ae71769219e6f4926d13fe2704433883b17562cec6bc8b2290cf49b44ff89c11bd24b8c6b191170dfe083c12ccb210f5a2c8a0ffc76d056e1d7c37880bf0ca21c147908f910ea649ec1a981830e72096421781f9141a07fc3538f9e84b347b48fe86970a6a096427ccd6320ee47da12ccf210cba05647c88353081214d4230823300da152c27c87ff06a62064353825889f3007421c86a71ed213e495882cf250e4b6a382c753056e02fc93d83530ebe194420486f1030614d439c86570cb24b943b6848302be0564158842f087211b4170846123fa47b436081d90e0a47ec93690771a2a08d495187ff10cd41de93689ff138237a46b1920125361bfa68acde923da27fc50289c1139e34546a9871f0c3e2e5268acbb724062ea2433c80b0c2a07ec0944705a45e0b3c3cb92da856f1db405f865124f61d7c3a986f10306219c468923502b20d4c68a87cd056e10bc6bb8489063a0c3c3f581fb0e0935de3e68889252d219e05f83530ca2060c6bb92e50ffe0ac4876886695c718d45874867817e19441a9880b20ee4b9c358886715c54b9e1a9865725ca379c158809104cd4b9632b86590b5e056403652e39d8236e293dc7530ca202fc37881830e7249ec34b8f21116a27d44f689df13de4b8c35489f30f5a20ec6dc52e38082010c1d483b1073a27e25f8cbf100d94b8641983c71b714b6e5dd8bab16762c8c5a8820f135d4a8e15882008ca31da405f8fdf0ca12b9e1078fd30f5a20ec8288ae68ca3060c05f875f0bce154c03586f10eda08cc034856709064a8c9708650a5374a6c59346519012201432852a38bce4a8a956c89f0d7d41265ba8497169d19463288489113e1afc3538ae28ca34b844048805086207e43288f9f0d7e1f7c2e84e43857a10da378c0bf03060d1c37890490b66183c8a290891c86279a917cb4d16e6125c91752a9868e117c8f74ead9d5a125c944cb730f2e2dda910c7ab1b71412e2a889e6a09302fc37885e70306339c30a80e701be153c2a58347211201b421782b1056a4882378d2890ed21d4c3784e8397822c9c5db8b7b0f5a4b6a6b1cbad163e2dcc8fa92da95c700647cf8ea7155f0bf43f54259803209647cf470590ce202a378c75f0aa601ac03480bf19ce060c38288b5068e14d439c92e10eda47c48248d63155e1ffc40286f115c6195c0fd8e8323da1a9c97192b1074e0f649544d63a3fa) (q (ReplayFast.packedGroup 6 0xf1c40f82cf13fe270465b86ff112216ac5c385371e5a2ddc44a809f058e3bfc341885316c9027e1e387a713ba278446580cf013e228c1b34a11841e0f1c40f89ff13821bfc29b8a05139e244c08d8cb71f8a28443fa91491b7d3cb610783c7103e27fc4e086ff0a6e16ac50289cf1226046c50488b913fa315465b8f490f6a081c24d8acb1f721e9c3fa89e11e5a232a103c3c7119e27743d3805722920cdc1034fb995961e9c4ee89e1119e232c0cd844f09b93d2610783c7103e27fc4e086ff0a6e28144e78913023632dc7e28a110fea3bf46dfd14b200e0d9a508c3c7103e28144e78fc50e361c744fe8c5513fe36e442f85bf034e36147828f4908d517463af80e90e7217443428b3916420f1c40f89ff196e4b5c7ef8b62912319fc4488855018a284247bc1ab02fa0762309c8930d7d1746074868501d21d7c39c85d10bce19fc16786108ba349b450289cf1aa627f462a8a4905ea1eb441d92e31aae16fc01d891313fe276465b89c11d8237a431c8c2b19b217445608b11165e2cc46c28dc71f8a12443cc8919131a3d244bd858591ee002c2c287850f3640b22e8c2f5034e16fc01d879b0ba22af458b8b19119e01fc24b87991186243c0678025048d17463cd82f50b7e20ec7f38127041e1742096d02d0f0903a63af873923fa04b426a80e915622bb45db8baf177a2c9c9288b3f078e207c6dc8c53140a27f411e823f139e31547dc8d5681d304b426a91fd0ebe37a439c8e830be636fc5728bab17662cec591820f078e1e8440f82cf13fe28144e08cb71226273c9008a5d02362d9428987ab0bce227c33a8a831ed2489c35f861303aa075c191927901d1465633a86be8a27207c4fe8c55140a273c6dc871b1c9a3614289897f009136fe8ca8dbf070247f46f487970f5a2b745508b1f166e0f1c40f8db9140a27f44e78c551aae1ebc7dcca490b7e069c09389629d071c043cb8c2a9b7f46548ff8a05139e37a43d6879719332c7c6b88b4c825b47f43af8de90e7218e46df926d13fe28144e089d9139e04b45768bb7175e2ef49508b7b1d0649446a98d572536102424c879b0b7e17466c286ff0f3224644c68513205a1614612412d8e721d7c93689ff196e32044e08ec11bd232642f3812d17562ddc59d8b230ba24804228820f0cc214d47dc836a825b326439c875f23fa49b450289cf232a1eb46ab92e30aaa1a5c2f38c690cea1b040d5817d059e07642b7812d0c2532663af873924da27fc6408ec1138232dc97691fd1b7e37a464c52ed9bd22eac5bb8b3b16462e1c2e8920108a2083c302c60506d532668ca926d140a273c4ff86390f5a354c6ab92e305ea16fc0d392bb193218944bd81e50f2e2b7459b833702194bae3088b8ca5d346741d052e7879a0f3c57a52e596c61eb45b252e1a5c20b8437082210022165489a4c5f98be1b8c05952e184521a0c42a52c396b6369c5b652bf93b62892081c10300814aee56a8a9911b14ac63178b5aa51f1b5c38d4bd38bce2f4a943c21b0e192f7665b8bdca35f179c07391ae9c87179c7214bdd97ba30d293dc955144610547c4885ea4e7111c1998414904b1b64412526f878e0f4457b4fb3847a3eca929c5e70cea026a91cd16323470d348d14a6d94da2f0a4d5c4c3097e130400b848b0982130c81090bf1ed639ac4d58f78a46f251470551098d62442291ac7cb0fd5480e2bc8784a3ef12f425d801895870d5456151e399ce08a434151e1a43606f487351afa28a18628bfc16117be40c484c5165a1321b0a280c6bf0a021b028a9c3eb22dd43b61aa89f4a1cf005c7b550df8f86416284cc67724a541de2cd87c10f193a5e25491ae8ad712ac2b54e95919e248418c4e718bce0b3c721c6750c2107b61028335047207b26dfcec124da27f44598c551b7d372e6c48435060a0b026e4c40d00d936fe921885f222e34545248ae1154a298c1688bb69a2b2b945548a6705a22ef2605cbb7164e2f045bd8b5523c62cfa4d5c3bb23c110ae2f6801b02be197a167c753017d058e5a4862f168d02fe05f867902c5060e5da8b25175a372c59e41638ed2302c3af80bf0b66154c2f6801f09060b3c32f867b0856060c0b181ab0acf221c3634183830602fc2d98c0b0ebe154c2f682cf0ace10ac241865f02be4a3c443801b0f9a21e2215c0bf0b66302c3af85530bda0b3c33d84830cbe007c4d586610856058c0d586c71b921ce43b6889f1a2a47ea215cc0b059e10ac295d1d1225910ae60580bf0b661d7c3b689ab0906154c2f682cf0cf601b412d865f02be008400f85670cc2060c29a873923da36fc8448347085e0b64295842b0fbe1b1c0ec8e431ce20f641cf4e71a3f64aec9174e43a46e20626dfc28f1b7e47ea71bcb7908a22cf26dfd2bd24da27fc4e08c812406414c59b452b8a56098a6bcce971e85358e425828e9a2b34541474d3797862d9c9698b789a2b4b448bf92bc983f00649384bf1963208fc5a345d1977e2cec8298b76885717b432f815f08561744738801a95cf18bc5c2442b863a10aa328c9e7068e0b643284aa385b61e4a325d16308650b3e3b482ce8a570c0c57342cf817e19e405f85b30cf601b435c86b715462904605852b0cc2060c18e87eb0f56192c16786a923fa1aac34b828f23da21745108c811c0e4b5421c8bf0859f302c05f85b30c961db45518a410d6e) (ReplayFast.packedGroup 6 0x3364451873101d21aac3538989094e28bc6dc8ce910c2281c3d58b8b16da1e843d1889f1b92059c76e88a716b62f940ac84a524722d1a517c83316f6433444f8a118f864a5a503cdb90f5618bc5b792b52319262656885d18c5e2b52253c81f13fa31547d08a05139e1cc436688a313fe270466c84a717162dfc5ad88330f421e8c53a8db910c2331c3d5848b09362d1c5f2834d114e059c03682b5206640c2253c4d50d9a207c50289cf114627fc4e08cd90ee2129c3fa922b10663cb48668b3f057642241a385d1085e2fdc25d8b54894f13543668a05139e228c4ff89c119b227f462a877110c226243d18a0681d31d7c39c881f141222e45028913013e144c01180e9094e28445c58b6d106648841394a118e721b3440f8a05139e228c4ff89c119b2144c517883316f623641398b3f0f562842517c7390a2636e4509c7ab04e6405a448c431085e056409140e98a261ce40748890894f1ce440f89fd18aa3e8450289cf0e621b3445189ff1382336428984a717162d6c41987a10f4636e46748861198e1eac245849b168e2f941a688a702ce01b47999031056a05845ff8a02894f135439c86cd103e28144e788a313fe270466c85130ee2284c3d18a07094d284e39c881f0a26262441992129313135450289cf0e621b3445189ff138233644fe8c550ee233a44308989140f17447968b3e931332043d084108047407401192de92cf3cf472682eb05ea09f24b2cf670d89144e16785128047008c80648678dda284a011c8670d2e027c39c802313a6207c1e88207113e0694476c6770d7d081e5b6862f2459069644f827323a21b1c3e087c3039e384a011c75f10ce1a5c04f8a051412244c45c80bf040e0d5c28981a50046487a46cc739113e458413987ab0fc21f043e18d71219a2d540e78d508e6308f43db8aea8ba3122c9508347211210bc4ef8431056a08b4398837c894f282445c8aca84df18d458640238a261ce4011826e834b03a41e683d1159a474455c40e98132025439c8f410506080c11f8ac5068a03a49048acc81d3026404b84a709c1008e3d089fd18aa1ce450289cf214620cc36688a30d2e18e42e8885f19461eac3179045033609cc8ac869704e606944ff87390d9a28144e788a3141222e450388ed13fa2fcc31c80e900462dba139c89f081a079603681d522c9048e15a806c804727043d187390d9a228c66c8c811d92138426e88a7118611044c381e51e3225ec46e80a70142002c29e871f04e6048c5ae8b0100464264036867f83a61b02011c2b51e662ffc01145138b2a19dc2da44a78132025c245849109c62b2421c842f13be10c415a816121322b5c4b3426f93fe1e844fe8c55140a273c85189c10f46336436686970c7209bc25383cd07a22db48e88afe894f20cc4fe8c5510be1eac6518ad1140a273c4518b7f0d462f94453816708d62db444f840d213219fa235ca09117227fc64084551f1e212a137cad110661b3450289cf114627fc4e08cd910b6069c5758d711f8a1c6c2df8d8511b201fc4bf8559021a18944b2804912f63dcc1a0826f094e2b444ff89c10f46336450488b919023b8402484551ee6358c13692c4840f1ce43668a05139e228c4ff89c119b2244c65b8771112211ac59f8b8b25360f1c508811b0dfe1ed42d58537040e1a8c5cc446b8e721b3450289cf114611ac28948a3807a00ec38f446b906627f462a86390ba2328c3178b330d9a27fc4e087a10f46336450289cf1902083c2c286ff114e230c4638537130e079478c846b1151174636689fd18aa28144e790a310b6069c575871b00761742448cac1078e3f9a289c9fd18aa1ce450289cf214620cc4ff89c119b2244c65b88b30d9a1a5c5988a95178e2b441e38a5d0f421bfc5ad85130f56216c1688b6d113e489c20683112132459413e90a517be075c281823519b62fc2433c75f185519fe03685950b6918ae3178b828ba316fc822458588b2379204fc09f0e0202fc721451d85b242ba208cec9145d079600682390a7a1c7a074c23f0e3e0e3431581a511b1027e3af809f17521e5c80e8bb6813f20ec04f875f1bd21ce43d680e90822079442e8db9144622cc3cb8b270d0a2c5c1e7858515e9079655e8a81230e1a1458b81e5079e2bd428e8585a59e179c33f809a8a3b1eb44fe8c551b4e3f7c58a41e58f5a20ec40f8c5313fe28144fe89cf18aa355c52489c50b7e12640d3807f11a6243c4c482470a3a07944bd44119bd210441e683d10b0a1a1457e8b6f0c5e494c5b6458587a21e5c5869253243d10463d6883b06ae18e440f8c531b7227fc50289fd1382273c62a8cd91aae17443428411159a369c7ef8ac8882329240d385bf13b208e411f823d00761eb441d8d8511a610444c48da70a3a16144bd45d1903e27f462a8a49140a273c6ab89ff138233643d68c53047208fc11e883b1b720d5c2e884d510a610460d385bf13b208fc11e803b00fe234c4b28989094e1474208897a8ba318e442981a70b7e276401d883b1b0a234c4c4851d12f617442c2c7990b0914762df86250a3a14f2208c34108223c1428d8c2490a71e5c57645d18812219a2c2c98d12321612074c75f163e1eb441d809f0e7230ac07483d1160a02fc5e940e98bce36e434b867523b6184204fc75f1bd21ce407488470ba22b945548a6717562ecc59d8b23041e))) (q (ReplayFast.packedGroup 6 0x1e3490d8b530a260a842ce88710672105433089591436212a103c683040e30aa139c8431e91081e10386850d0609cc92f870094e327f45f98a05139e27fc1dd823f067229c23bac48b10f11a0e011820711121dd2174c3c714b9081e9158c2b14f2081c8d782e90d0648ac92f4a79a45609cc38046839a021a0c67347758d524652174c0230d520ba4011820704e637a439c876d0eea47c4330870114f626ae25f91fe8eeb008c236c8d10d0611b460242e980461aa439c876d24da28144e78023235e351410382731bd229e43d587cb13560ba440a92790eea32645d44a79a2f649e493689fd17e628144e789ff1d8237a43ba8ba9163e2ebc5c88b37169a20d41988a788eeb37a493689fd17e628144e789ff1d821dd253dd26d13fa2fcc50289cf13fe320476092390eeb1e5c5db8b3f17322d5459383311ae21dd453d5279977a2cec5bb845125b50e1638f8385125d45ee40a917aa4bf1e5c1475239975e20d45b98d35166d081e0118207240319e44684c219842205474fc08f01221f2c2648878840f46bc13980230e723a4c354922b0eda47c433082071d3e20548849200840f381c50a88b3259e081c5b9522b80461aa48d79194a443131443a5201902a21cc17487cd098e43328ffc81505d14786354867b03aa1b128edc1e50111433e40a90ce8a2701a4035851288cb1bb42ce8464a35f221c01144258ffe1094174513180ce46ba289d25f0a2601b2897c4b90d6621e2433c5ed10cd21c64008871102a478432c45138ffe1654897427380461efc354851304e6221c3df86a910e620543ff907d10f244c490d878f0b3a47848ed8658a3c3057421684c8a3b7426416b87ea95870ad45618bff13e546460cb81c69ab3356452451879f1a47228bfcb070c662e4a561c2b51585456618181f704d13b8e41f8ee31d9f20fc767514b926217545cb429585c20b7c14a514981c63f72891cb3121db18bc59950af96ea0f0c59c50a5907e124421d833324f541161d88d40a0670af4100501b8dde080280bc3c315ed061e0c2818706f1401e05480d28047008c05f8e4324c13ffe11a8c529ffb0d4c951448f80120cfc0ef84150836123c0a64fb98ab224aa7b5c35308693d9e18284309e930ccc4974d5f8cae357c32d4f2d855a10ba75cc7c31d713c768b184ab0a153bee4e08cb71e3a25ea744c01d01d538e641d8e389ceb10ec1e184da9cd72d741998b329bcb05d485540238eda008a6eacb2d1f422cba448d163112136fe57582f510bd2296452865e9ac7119c111834706ed336e377907719b600626a8c0210dda464266dc7c3153533661fa81d70a1d30962ca8ddc97f7063403649f5891610da480c6ed0b3a41dc86f842a8307119c19382b504460b8a011d01d00461d7c5d68bc11d4639c40c1446383ca27d43768dd483cb1bbc750418383ca1d7c0118bb512022fec5c48b3d178220cc5d68b25172e175423187a30f42060a231c86108c6049c5b34183967a2eb45da86cd15d22ab45358a231442270c80d89311902060c19b85851df5118e289916310ba21843d5848b244e09cc2318891064629048764bfb8ebe008c5928bad167a083c5e08bb50e722de471b8fd30f462e245e08ae9155a29ac5cb85d50f4220cc3668bfb144633a42534bfb9272414480d893106d614dc19b8bfa97ef37744ef8bd38b2a458a517c35522fd240634b8b25175a144c480889f04e61f043e190e71427073c363490197122cf45e08ae9155a29ac39c8b791c6e3f4c5cb86a10d4617543d087a3041e20cc36684a712722734828893106d61cc429b8337019e39d2253c833142a0b44208c499082107961678e4303c907a63da855b0e350796011875f175a2ed43668b2503d2129c44f8b6703ca1aac3538a1121cd07962899161113e1ce40f2827306521eac3e087c321ce073c6a88b53258e35c20f4cb890ee22f0441986cd164a2ba45568a6b0e7218e45bc87a303d2129c5b38fa121d21e845118a210cde273402d88c7131e2e5c48085890b721ed438d49018d9a17544bd8341067e22a429b85591201281e25e84bb21cd129e2899089094e281c35586a721ce478415d86ef0dda2b0c4fa41e98a2607a2452cddd02c227d20f4cbc117121a5c3d1877110662ba45568a6b0e72281c5b3849108822294337866d114e284c5118a21139a1cc47fe81e8942712444198ae9155a328c42f87b71ffe2f920f4c9530f46232c453891f17ca068420c81e9082d22965b384410ee220cc3668ae9155a29ac31c92d525a6285450785c30f6e1e845cb86a30baa2f94497898d06820cfc2c488a5021a14dc4804a07a112129c1a38a0717be2b5c74489f50b361bbc15e90df086a057c7b54a07a1320ad45ff8ac3086a27d43278ddc91b30acc89146058bce039c30a40239ce2008a253c347211222420d2c09701321382011c02325bd03a630286fe80474074011409f802e39aa011c75f18564034011809f0a2603a41d483cd07760f1c1e888d9034a1aac35384a691b32db45988aff113e45840eb8f690a1e0ca484c44a7a02e227c317912d16922ccc8c681d70962458428441a58a261b340d28a0513fa273c62a88d91066217425387ab04e62db246cc51316f6236459f44a78a26284c42e41a58a26069410340e9813e1d7c28986cd00461ce440f89ff140a27f44e089cf18aa) (q (ReplayFast.packedGroup 6 0x8e24787f1004605fa6a8c89f06461f0c3f340238d52008c35586a721ce227c51cc3230fdd05fe3f8848f0d522d9c5c48b970baa2ed434b817f0d9a1b5c36c901d17862de4248843b06662ab45748a6b178243a47d085ad0cde288c510893912a63dfc725417f978605fc5bc47f1891e1aac3538d5122661a9c98088bb0ff21fc435486a70d561a5c31c8f891472298c57090bf17722dd45db82e5256643a4430866d0cde28844a98f7f084a232c48f81ea947318e434b86a91f121a9c35586cb06ae22643b48831263e28e4145c8990ed220c466687ef0e12006416e828b045528e61d486cd0ff22ebc5b98add1542297c9768e8514722514017c02f208d4c7e66691a09aa3123c35386ab1aa244ce66691329aa322ec6a8531d911e2132852d0a5104d4c6e413883110220ff26a8c48f0d561a9c35486971aa24c06442876925c7388c94ac04f158d354619986391f12354456a8b9b14ae2a645b78b99107e43a4248843b0cda19bc7d08a23144224e449889530bb617642fd8f7f082a0da446381df1151429602388309aa317541998d51107225ec5109295199b22643b48ccca0130c043f7452b864214aa7c4c33316da2b445298b8d171610ec41f90e909223e842d68a2112a64022501c0170036280a74dc7cd10e9280e00c8a029aa32dec5cc92e3178914ae3b587e68a270c9411290c6891f123c96d852a891f407496d8bb5091e1b545dd86cd175a1b6436b86cb17822d9c5bc843b06662e245568ae914d649ec49685131786429449c8d510cda19bc7254d5189224b4c7c48e9a8a274b6c5b3927b125a2f0c852893917122ba45358aad25da2c2c2898333058e3bf46a88b250aca39f2725c8c3118e228448380c906ca0da41df8214925b221c3df87e4891f4b6c5b38bc110722de421d8333172e2e242ea8bb515d229ac93d8639125e1ff44968a0f126a25644e78d331616324c76485ad0c020d941b483a9077e080c1698b25115a231c02688f5120e0a6c2478235042a1bec725871e8d07205434188769d370d5c74d4343907a0d0a8ecc75f2255357640b8d5c9a03224c680868f109943961c480fb01f247627e3c83d21c910464198410854721041514e8590663a12538c73f14e100be01d802e9f1702647e34e9b86663e2a703ce9b1c0d049e42c81269d2b026474a4dcb868e372a882c89f2209428e39d90a28d771aec5084c2190fa3082398c73d0e6119460358650a2cf183c8b34c09837a30227cfc3531f3d1ebe36a87aea27b008489e51e1911647828edc7d723b532663578c98a5b3205c96c41ed8db207b24fdc33313f533b641c8cec9e97204c7a54d5d8dd6357288fc6df223d35e62048d78a49f13549804871911221c2811c6e520452f461ab8bd0a3030f549274ad3902e2b4a893c349230134be4088d2ea0db024489345a58b4a41b2645c6df191541860d5906094a3149c52850c787ea431a98cc0970132138a98bc0a505554c565cd8b6b161e2df47a28b57067224f46a54c5198a21c2297cd2f916b54c4e1b2827312694c4644e8830a61f089c9494d4d8bc23532986c22119414c2e40883e110594c26711918aa60f1eb46fb8a211b813a16248844112da288c26d8e8510bd4c161f98830a6072cc43188af6a5b74b6c93d8da2a5db12449765301a5ea0ed457b4da39132209c35f87ff1b46426297fc2dd0fdd4bf686e8a3d0f254bee1f98dcca1c32274870529191324a4441852ed88820ccc9764d4b86720ed46a552db9132438496d52f996ba18c457d52dba5b649ec948d2f911321b1c35f813308fa15d42929290a5f349ec84ac8990d8e1afc0c481d9011e42543f752db91324b6a97bc6cd1286251c4a2897b139e288c2ef85e103d2335470d8be8a5eb0eac1d78afca0133dfc8048416a5e72dbc3188afca5e30ce449e8e02a5df24c416852ed878203347a8cf5105a14b8e2ea817f9f423b3c51040eb816a05fc0754d999022366296dd27b10614b3e1f68830a58f0eb41e28af886130c2413452a3971a2e6c3188b0ea0d708848355297816628c2946c2dd05be0df26afc06900d6165433b8bf11abd49ee3b482069ad735ac1c6527983de010a939d28d16b5445e88b8b40a4bf47d45d85239970e1eb45c6522b835e1b1a90bc2dd05c2142a53cc7d514f21ffc43951ff875a2cf28f8c0f507720e2a8d7c955082d41de25b84b921cd408e10f870c9eaf089c90b4f4996ee0edc5a84ea3811e3d5a61bc4db09ba0b9c0ca8c369b1b2cdc3668b389933222c8114c1f8036005c60f4bf1a132449432b4a7b9b1a2baa53cc7d51d0d28be3c782db090924060d781b902792296192850482bb16540ae46858d0a2ed2438c7cd096e21e2103c75f040d210e2618a2f010d144e370907688db1634036446396b62fc475d8b46884b20e493942078046144c23682070046144c2318deb23f60aec3e684c121be10943c84463840e008c2898bc1175a21c451788430fbe118c75148718046081c28984c10986439c5e08bad1d4641dc402859b12022292289c5132402008a289c207175a008c5e08513111221c4354884290e322245e084b9096e439c88487ff20ee3a8a421c8790f7e3a8a289c023110e1aa41038bc1175a144c75146859c062d4a341c815098e131488490e68a271efc5b38bc116f2110441c887910e6122c3ff88150f1e) (ReplayFast.packedGroup 6 0x3f849bc8b89172e17545dd8dbb176a2f046fb89430d52352c8818b0a94071aa44438a030d6249ec71787cb22ca21e2717d37f0d52221c5018e9f102a4422501d3a1110e4de43548a031d2638bc5b74e93910e280c9bc8fd10d524de4717d10f1c5d280e900937f110e4de43ed8dbb14061acc60f4a038d52211c7498a0316ba2e4c5a48441067212349d18df70ba64e0a9d1c3b712d613740e086c6a7071aa49c14a03a6f21aa43178a03220638ba6ddc8871b754e869bc870088db1aa4236537f8fb6221c6dd92db26fe081c99f539f8f3a1e7c4634dbb8d5236ea4f7c01b002e00644f7539d962e0f4457e53418efa10526f9cdf305ba1faa900d20127394cfe3e587e488db426432b846d0cb14b6e35484c302be4b6c9a088010cee1962458c97b11620e1a3edc6a9110e1f6c93d87cd267e21e29ced379243d1f6e40987db10e537ce3ff82ce8d6720543598df2a7371f3491053999272360a774cee901a14e5e36f87490e593a1e3ff8e86a72b05340ef841aa40b2224902539383ee09829c8c23f05054e3e365897aa71b053420d538b8dd628c2236c15908d94e2616c82c0a6bb0d149ae51b984ae46e29aec10526b946f636f91bca70f18bc54c5385970a2db45a38b830e7648a29c1cc8112a63cfe2208f3e9e23013478853818e1208940364bcd876e2f3221ec43d114d4dfe8c693790c5e280a910c81524414df658c937b887624fa5f4c5e10ff60edc5f490e4a68f0c449a353798d52221c8ca5377a29e207a9bac943214d4dce3e587e8a6e309549b7c04d05314db61f1804d26594dae4ff926c9fcf2b047f38abc93f30c844fc5369809a2b1a9b3cbaf19ae2eda9b2c401052d2f265e88bc916793cb62608f2ca6c72ef43678bae8faf12dc3eb8878a6c310ac873415d95ae195c0ae8658a6bf1ffc90d535d87b20e825f4c49517d14d6e5cc93598c662c3214fc32704460a7a9abc9f318de4c6a934c50924d21432650c21f19414d561928505050e0b8a671ccb71902381c6718baea6a70c9c3f4535188a230729a7c34713ce119c16c8434984f1f1461342c5858a477296bc38912824692662d2d716c51ac63588cc48e6f12dc39b534d84ae0f949a5c95b1c114d261f98daca6370cb43f45309928a350295fd2bf0f094c16046808706aa4a425f5cbeb0031361e4198d8710b94bbe5bd849716a94b8e2e585cf0e594a562c8865ca5234bbc21b513d86020bf4397509586060c1c3974e219dd64c226f0cfe300c9368e39487e898db01a46364d2b8b9217146ae42b1856210d2476c5ed0bde23b2295c52b198630a439748ed8086011439947f1966e0cc45a6464d8ac244f2295c73321861cb2276c5c90b8a1cb2032ca0b00c90a2e44c8e2080cb206c03287f10a5501960328117110a1da41f692e30d4e4384276828a852322746f08eeb25290a2e44e8763104e200c3ff8de111da458c695842e80cb22643b48831104e2044032828b0c524c14353909480cb0194355922a85171da444c88270ffe20c414592910d4e2b1c326876905221fba145c7691b461a9c355828a80cb019499f84d08c9b4c6c09986c90cee19348414ec586623b128b2c6a70fda0ca42789164a68f0a8418750598ffe41629a2c2fd0fcd425e4199096a6870cb416b82df085d4d0640090830cb1011e0238b40a67f0bfc3f64f1d86020bec3c7431b86363c7299ec6e104b54cee49a8d82a1630cc4858533984b6426299bc19b09b94cd62578876a47348e45c253338f2e4cc65338aa915ca2312997ca5f15422b744624d73875e35ca996c3212657094c14e4f679ece10d2994c7ef0fca0c041964a1d9b8228746a9532796121e5c58244f989f2412443052af87123b9c95753258bf20d923b2c3e50ec949f693e8d56a6470eac1d98b109a830eac6a05321897612f462483a2a63f0b848424d6d9ada217a7d5cfab1095491e2cd92470cb94c5619e88a893e708a438448b5916a27ca980c3472112422c1bc822901c201b28f1c6e123c60b3e38682cf0e114bbe81882c0a51f15649474e4790220f94723402f86620eac01788baa5b71acc8edc4c310ed411e19889309f1322e4270442b898610aa421cf8906aa058460c442b82be1c1404686b3108616742154f898fae0aec8ed86ed0b3a1e52763c85d0f56079245dc8330662125c1d592ee8a5714ac96d86a7260114ae2958b2d25b61a9c3b486288a573b1c29592db0d4e1d74314c89910620174563452b9d8e14ac5ba862911762eda314cb8517524b6c3548bb9107e2e4c2ea86ab0d4e42fc5708a63154a1a5c87486610cda19bc3cb87a311862ecc44c8cdb08ca022465e80a1207a18a2295cec711764b6c35486a70d561a5c7c48b9b16de2e645c8918d1f421e5c5118899172a25143e1852b197a2c6c7018b489f134b6c35491331f121a5c82387f90d9a1b545b98baf17622b7452f90e909223e84336866f1442254c7bf8f2aa26720e441f8bc4a08f3e2496d86a90d4e1aac34b8899197a175482385d51d363334810504791322df45ab931506724c144bd876b1286380c5944f89a5b61aac3538ccd14053b1e96d86ab0d4e33347bc4e9b907e0ce47634deb91123e248848deb20ee3a6a7c4c88910ee442483b4f11844e4c3476cc29f05360bf41344e858eba20c2314cb63169e3b64788448f87da045a0bfc6290e3d)))) (q (q (ReplayFast.packedGroup 6 0x2f0a39bc88b0e6d47869b79364a3972d7419c8b48a31b27c4510516596ea1cfc58b514d98aa2fcc74786271dcd44f60268d10a25f07bc130512b8ea63432205c0e5081544268a2809a982f371c60b90209da30824004802506c605dc76850e7807200ec8538a8885f3217417c8860993b0fd464e50d58ece2f52868c0170d5a4342865cb5714b22d22863c3ed262142fe370912a91f316cc47c508f898e005a7e7cb711f9e2c7283fcea310ea173c43b408b81221342044c0910b3d021e0458089010e005a83ec5dd16dd418628e837688bb0d9c1b1817705aa1172810c3bb047e42da7eccce90f6a16fc39049f1908227c27d9c87f20b53de64fe8bf3047e0eec50289cf0e7e1c743fc838b070e068c36b87211f8a244c07a80f9021a22847ec8fb29c2716a43234dcd87860b42688c76d0ae930b6195876d1c51275e195889f196908363aa820c8c17217c7798cfc88570ccc305409f866210aa022c06b265100fe4978a0f1a69006e24b83ab06622b7a00cc8431b99005e04f80190036005c022803f13731da42ba460d81c6074c09b440b8d12185204fd0e70032006c00b927120fa41fc87382070032006c00b8045007e15bc04f8e130c66463204fc53515b642fc00d8019002e00fc2058c2d2196183409b813b0ebe1db42a581d703a641841d489d7013e344403690c70036006400b89ff13fa27045f98f73041e3de41ec934f2042380c4dc4c2d8a6a423c00c801b002e00fc20586610d12183c3b690cd026e04ec04f883703ae0ea48c68d110bba1d7c4eb881f190a1b344ff843908a227044bd8f791ee60cbc61650cb8a6a006c00c801701363de43af876d13ae027c1e3820f1ee6304450290c7903e423e39c907f8032006c00b8045007e15d283ec0190036005c022803f20ef1d4c2ba503f9dd622749678f8ca057177c36d897a9d0b16cc36247638d0e1b02314c04f0aed124e563808f1d6e076635f86c70312076202ec80f0ec622643148e8500ba1f942e685748427230c815849306620cec1c6823b04253f462748614990b321440f4aa3831e1bb45514fbd831e1bb43868aa38b66149c551806c9ac70fa46b148b588ca22d27adcad900462bc27a8c83716ae008c5a54f4598aa331a21ec43f08793d0e1888d431b4d3cd678f87bd0a5a1e3276cc7770c813a4e8a3840a9d0f1ba4292903e9cff331c5a44e1d9e8a008c0924d79968a423c5aa41259c3a04945bf42b99e8635e415c4e2f973a2e943cb8ba095272a4c5c74e2b9696125c5b84e1d824a38aa6f9cb7b0cca2db26f5cd791d75374e89e8d1e98930cc46244dbba06243542184da38d4e1afa6afc833109616a40b6914c9a5b331c24b93091445312621d8f351a7930a670e82b910bd0ac61a982b0938f34b40364915845201b208ac331137e271c5f9891518ce429c140811506cd309e44d8cb0911f223c82d4c1fa07a3ef25ffcfe5066a1e945f8c6dd12f52b7e2288f509377152c30d49018dce1d649a644ed89da1682282c4b318510b662b085430ae104d602683f517e20cac8e590c71892072c09a82d905c224049aa4135809a040419583f52396431c128850500da08c409a92790ae7150c6d2413587ea035409a450580d608c42a68da30ae104060808d1683a3074473d431f8abe15ba080c76d020104962eb85d5171d0406080804d024a023c18f802121950c7e1fa8125039639ec0808105009a06e476c8375137504961fa812503ae39ea092c10107ea013406b80e1024a2b7c05985050ae6157c205810f063e4caa282c0b30a7e458403683250a0904061fa804d0eb62fc4080840b0ac639f2080c75b07ea013487b8101010e15842ba4bf184aa0c7c14e450597e20a74282839904d12fc6048808d063e0a74661850495bf043c543c219049e0a6a53cc01f021d04d608081cb0269280e4638f131edd24de2e786c690871d8c86447db865a0bec17f842e8faf175c5d346b38d6639fc03246b387f64a8a354c4cd126e3aca236c451092e414c168907f143510ae1e0849715be06664a282d0832f06640cb838884cf488c011c0230d524de4613806480471aa423680230faa3a1c44388728047210c21586a908da221c35893790fb61acc0118b3d1002357c40187ff20ee1f5c13390e6908710ac354846d110e1ac49bc87db1fc21acc0118b3d102a2d4c5b38339178220e493d88010ffe2e245cb85d5176a2de4246938312861a145928c6f175a1b343fe893112b2285479f47db910e1aa43ed846c876b0ed458546b3885611b44219360885711b4354888714f211b444386a926f210ac3eb87bf0d6510ae236888708561aa440a87db8f7e21ca215c6a90d6210ac93d87bf10e641f443c87ff0fb62fc490d84c88fb72a1c3f342678d522fc40e787d70d624de48b0850b0a120c9416e82d725820fac1338bff016603ac0df46b3a25e307a358c8131ba51a0e6378ac088574de4421842b183d11b63548a030d66221c35887cb0d0621e4236927b22ca3a8a236ca03110e1acc88487cb100211b46f98fe123f505a60ca81691eb51ace50187db21ce221c96d8b670d662d4c19c8fe117824de45dd8b89172e17546dd927b176a008c36a8df7167a272c7178b791bd641dc0e7912f0ffe33dc3d58b251ae21cf45d68e2713e647840364e2f94061f6c873888725b62d9c3598b530672) (q (ReplayFast.packedGroup 6 0x44ec3084ff59fea10929fecf931942036279fc041029e030a60fc6150bd603625fcc02917f12ade41c8f3e8d532adc3544199875606625f4c5df17d12afe41d8abe800b001460f41158772045296bc33125ad099606f8264904b1fe441248b5804622d2561c0231585492641d924898930eac62453eb9036049a743c0211d0d4a5e1a59296a31f20fc8c74c178e7e305a609c3c118254c160ad9304a75b0d249f551a9868a4eb2884c5e72211184e34486129bb30d346ec45eb8bd23d4a1a8d1a901bd05962f4835081bf0d3c0b2408781be021a0aac155010d053e0a7808682b7056c04340d581aa021a06cc0d9010d035e06b808682c3058404340c18182021a05bc0b7010d0d462f58086816b02d4043416586a2021a05ec0bd010d02860508086803f007c0b2410b803e042a00ec01d02c9042600e8108821f007408753fb898e330a9fccaff160640d458653f7963a199458c53f59be62dc29f9c635160d4fc60e086c098e7038c3458c72a7df2e2c41b8b80a5df4bbc5e253d9a7b22caa9f6cb710bae2db28edd1db002d434686784c721a14fae1108200a3a7474c5c253e9891614220abc157010d4f9e98680db06f144ce8998ab716d14f9610d824ca33f1c148cf8c2e86ab0d4c1aa45a78c92169c2c341fb8ffe201c1d181fb0a713f6607290409f4f3e9c5114c0386621b341d6873d18053a5639e823f1222250c4e58a2104fa3ca43988fd91d2906660cc8e0aa7c30ecc19893e097f3190c320816b0a2a2fe29f1ca2110c101ee03c807b0f714f8610793dca6770cc4107892f26754f7e257850899bf337c1b153dd85a2114473c452b837a14aa8c3c79724bd0fee3b58899106237841fd83f1230d4f6e9518080a183430457c8b2b07822d129eccb2f092e2d028c3cfdd1c8619d48c346b380461aca9ebd3d7004622348fe53d7911a4bd674892f5177911b619883bf08d94f56332895ea5eb21045d2524f82a210da860d24f25ea2cba2c0c58121814f4e246932aa2e306ec8b853d1973e175c5c253cf963a175c58c488d8ed22232939d27317194f3616f87eaa7972e0c5ad8b19170a2cc42158b6ca793023c04687dca09f413c9a2939b211d4f1e5b8849116bd4f165168b328187030c0435345a35a4e9461141078972142a020c10700812f5e5eb8b65108a2e823ebc7d71719492624e9248911b2234426868d111a2134427818f00da0b7c3f748f991f22132846c30b268937be5b98b61251637bc220908ca787075c44f850e9c4f1d7c71350b3868a12d440a839f1aee4e9443c91930f96430c13181cf03de482485986870d894eee9cd93baa7830c8c25b850c89ff1fa427f87e496472c8c3cb8b1ea77f2c441e48ec11d7e0ea444f8af503ae473483a900d22760ca428684b3002e1bc436353bd8f56425a7f7cfef1645473619191cca777205468c8c9927750186373806092af10744ab8646a7771ab400b53b9a0e219029dbc54700d94ed616e832c86970d241a58086a767301423d93aea75b03849d653b191264ca29d7c68f11a14eb61ec83788f53278c3d440db81b6021a9d2c6ad27494eae0758378a75324541bb53a78dc23bc29d2c6af002d255e4bb895686ab0d5404353a38b964e860dd8016a33738248b581b92336095c3aa9147270745dc00b537f913242929bcc8cf26df248485541b18fbe1b240d886bea6cb1f043e18016a6c33a2c1b3802506d60cdc2278fda835b06bc0d683a68117023c0454829901e20a29aac76d23c14d361a38434a6570ce449e8ebaa5d71e3c2e487929d8b3b1466352db837a005a609c45118250dce402908906e618542d986169bb312ec6ec5287811e02442674bed97da45aa0dac435085e06d4268476590221d928cec4c30982005a06ec0dd010d35ce30886150a963e348b1843097bf0cc46b94ad795ae2f7c04340ed81da36ea701cbb916fa2d5c5948e0316d53dae15e8f6aa31f1edc24f885e9e0f1b5c783510b910e200488551898bd617a404388050a9e4a1a892c5610a8215b269bcd3717813e4e89d91889e6b06b43604deb9f8644b24e3c0e70d16185244bc475112d23b640183768f2b12b4217472f895a005a2f7c5ef0bda021a395cebd10b914b640b919d231d0a261f48eb122c2271a106c1530cb9010e5e18deb00861d546ed4043913e224c19380430d7a083403681d3248108363de86e7041a20043c6852d173508363aa87bd0dce08346644043864e1ef4373804300da1d54144872f10021e345cd85b10a5b16bc31792ea85130c9c3de86e7008601b43aa820d85121e342d7857680870c9c9678b5716fa0edc5e287550f7a1b9c0348043011e14b43c7878d057a0834144872b1e3e20048928a510ae108363aa87bd0dce0834397880125b514b6193831116fa4b3c5ab8b6b156e0ae419c84411d6a23b44b5823512a63e4c3ca404386420c449678b5716fa0edc5e2801700862dac4768235228d010e19080171d024b3c26880690eaa1ef437381e51e6a1e3429685c70b320834021815521061b026f5c7551a1d23b675a89411bd51cae39588ec8f2b1d543de86e7041a1cbc40092db0f2923b6373852d11da4b6a988d163095a142a96dd1250a594b3e40b82570eaa3322960cb890cca2e8a951c7c90f8e005a93ccb2b16223afc11f8e0ca4e3158c74e4cc98dce3322900cbc11b0e) (ReplayFast.packedGroup 6 0x185471281fe898f47ac42391ed06220284403882b1646131c267911b1db607fc31983d9264d131e19682df05ae4d0c21a848b02c228b47174433858a158c1f284c6858b0f9416285610866131e4dc90bb009d10ce42391fb0ea646cc8929430858b10cc1f282c5009e4c9c8d988471372462a1f3ce09264d0b163a98d5b01be0f9416280d707b228c2162d0770e4e1d4c6ad80df2366211c1f2882b1646205c26383a1074e0f7c1f3825f090247ec00b81cd0ada15d40988ce313fe18bc45b8e3f02ca152c06181b7029e1b1c360806d110e198416291ed062237ba671d21d108e320467186610d821aac0db8e2f018640d40b28e3e898f12c42635321a546330c040472781be205c393932107411c9e3a98d5b01be205c39383a704be4c1400b4727871e12f49ed443381be41dc8d9884707ca20ac5918753102e511c85d91fb0e4e0f641ef81ff098e132c1d380a104be1ca400b87e50fd2221c188832d23da47ac16b82df2236056c219511ba512114488d8797127e2d9288dd28908a22eac5508a5f15ba2d849458def0f3a0b441998cfd12723aac4b58f8720563d52263c847217647ec1f28753223612f45eb848b251207fc228884710562c8c0e681bd098e1b048f686611d66321484b8a0f0e8225445d58b610ef21092393c84701be42ec8fd907707ca20ac5918753102e0e841d184b10e5209743938cc327f61fa429581cd097a47b48f583110d8204e433080d71bde48743a08c84a88f4c9c8d98847288d462e31991faa0ef46cc423875320ee158c2b0918b264e511e3198fe323f5511669086bea317205c0828beb020541de1f2918b020a013c83b518b8ea6356c1f2881725462a7c081918a87cb46cc42381b907ca47ec1f18633264d382631991b28373095c8a383510ea638248b581b92237005c951911aa46b222491a54439b9e0fcc7119441809e226c3b489b9052248be2e687e49f531ce480c914e87e7206c7d4828b1646211c8fd8ba9236a48bc11f83f907e607fca1f8a0b23d950fe5b98847236a2b7452f8aa11d5a0662a1ec5dd172148be42391fb108e36b46848811101a47b444c828b110a20c439c922ea87750dc0e7889f0fde1b24a1cc329227550de44f8d0ba5461f925f8c33b17e133be95187e8997b2abc5d587a326612abe3cf8797265d20ae41591b3075232f4685882b155e33bc8fd8b23077646d41a2862f1c7e208ca1ac0e5286711c48b0854b2276186aa18c62f1c7d43363cb87a315ca23145d94cef9a16221465e4aaf9056342c59181ff078e47ec44d83a9075a33bc8da482b9a160ea45938aaf167e0eb41e391b523f620444154aaf964e342c65e8aaf236a0eec76ac88523f52abe685889f075232f46858ed523f650c45578105219a430e0eb91cc955f12c49748817073a2abc046826303de3f6490f4aaf89620e748618aaf219912c625884b3002d4ba61a292e8a86332f46858ed523f60d14a18840d22a6487c3438c3ea863173c8874ed591363b52685c3a928622c9c6858b7aa8630ea459194311a162dcaa18cb2307521e5c5bb8d0b879a0ecc8fd8d0b236932f665e8b23264e0f2c9449431236a32f49938b2307a240048fd4cbda86246d45938b0d078a0f2c1e88b3f16f647ec44d8cbca86350c459383b9161950c659183b9264d50be44f91610a12141c0ea942d865201b2a15d3a510f150a63a987e49ce722243e284af1ce506cea1481b3003950a605c81b3003d3b6e3ff8eda820f073c0835427a3a250966bb93a4a8470c9c65a44d999d21ed426c542192b60e7aa0fc75b040d50763a78206a81b0ec41988f289cbb0cc41d884591cba321297dc4971b994be634f849b10c14bde0eb889f1939465622890349ecb3d9489d50bb87ce36b224ac4951c43070c2704d6b8372042202ecfe300b924066ff80868d5307bc115461d8872137a08bc3511201017608b861d00ca2d7c5ad888d281a2da43328d6b2176282c4428b6b0d52017497d4d6b95f61874a0f4ccb8eba30e230ec8991ca6045a277cc6f1eae4c341f6c6e3010d045e5058ccb16862d744468b6916d6292c5648a8d1132045c3b58e23051620c45ac8afb07e2027c596411796c22c546658b5d022e288c44c92f919962d74446941116d62d845b183ed05721334516919487db22643b4883107522d0c11f873d16ba2234a088a4b1592221471090c709de15545968d8f25ee429a08bcb63168608fc39e888d28221b344e68cd50c3e188c30e8d6b1262045c1f68d8e9ad72d8c5a1823f16d62d6415c84cd076635aa97cd41d25f1507e5ad863116b950765ae941d1f522d0aa0ecb6316c22d6c0328b5f14162dac34c888516b23af42eb86cd1d8a2cb4a0dc3f30ed2506644c88308fe708243f98fe4a82f075c1ef850ca82b1db46fc54138ebe1f9291fc1af1b513f86a088fe117af48fc5eb541196d244cc0118a8a9fc33f845b5887f90fe4f327f0c8931fc23af29e6c7bf109a1a3c9e6884ea81f095c40b8351074d170e2e182ed119d50363b48b5d18fe1a645b5504f902a413aa05cec90f3a230c2088d1d10bd46565af869723294dbe0ba936ea8131edca0348c58f42428c4624e1989363862a03c49910bd48fe011923ea1a30cdc06483668fe71fcc3fb87fb1df5433e86890cf280b4e9443b54039b7a1d546fc93a4a8031ba437580b2a7ff))) (q (q (ReplayFast.packedGroup 6 0x4b46574197856e4a2464e81c50e762eac41983e713fa31544ff8c811c721a5c42384551d92212c71f86610cd61b0471785e718d2065c47b41c584d6327415b928910660f9c4fe8c552812282445c8a05139e01d46f4843311461364756849b1a2a32f4993805700a211540e293789d5b327415b928910660f9c4fe8c552812282445c8c33086606942358acb114e32f4491819b0a3d345668a826b1daa07fc15b886d1d593b561f389fd18aa0adc9448a05139e20cc03a8de9193a13644519409141222e44ff8c81116630cc21984511a6a4c646e6849b197a233c02b936e9a2b0f9c4fe8c5511660adc9448c9d108e0f8c1f791b51d5a07fc4e28d14950f20ac9bb43e787ce3a0a501c2b72512211c1d483b7078646d40ff886d809a2a1c73e85770a4a035c081813a87cf3b5403a914f0e720f9c27485e90c664c9c0268e7d0aee2b1c74c854b0c12173436087e903a621b21f3c81d193a1cec03a914f0e720f9c0cbcbab0be60adc02685770a82152c7a6923b032e0f8c7e580e301b201b412783272189065e15b923b03fe2eac3cf807523ea2b745509289193a37a46198433108e46d4756943f1176425c0cb824314053f2e73e8859056e4a2464e80751cf607040e98d5900da3ab49a9936d1f5317343ee4f4d81ca0fbc14f91829dab0adc9448847103e0ea441583cf07861db499381ff009a039414f813b2276450c04d42f78e3e0bdc38d4e6389364cda4b2c3d910451486290884a856f25940ff8847020e47ec15b82c527ae327403a8769110a282c613930b264e47b44008e23236646d4591882b01ea08fc8538943128a300c511925f10b925964238107091e47ea15bc847020e47ec2478e3f108e041c8fd807500ca38bc2eb866527ae37a40ff896523da0adc02e8d67066633d215bc80d11360adc9d2933492cb2164423810723f6398c71189649cc7211c0838ed492cb211c08391fb00ea226c0278769199a43843f28eb70fb90b16423810723f61a5c870884712ca47b408391fb27ae135464e80751bd2510c80087970f4646d47118aa9164620ac16289718662083c74a897b0ba6300a4b2c847020e1c7650591fa898f036409d4107820e509403a889f1f52211c4eb882b103e27f462a8971009e041c34b881b23da47ac42e87ab244e1f942068323040e38bc2638e3f22761b2454181d5002e01b42e58aaa820f211c38e802325ea25c4993889f00ea3ea44eb882b103e27fc640810706523d32083c871113e48d400b81cf12ca041a38ec89f1036135464e80751bd2211c8f691eb13ae2c8c415914f103e27fc50289fd1902273c62a88a309b241dc194840d0fde1eac1038db910be1c746b88e2f1cc608f46f780510cd63f2c4b1507792e24c9c44f8f4d9aba18d471f4e639036069c34f885f1c5e1eac10387e49c4b1e7c71c8a491dc2355a6f7c0751bd232744518c33086632f486687af1755357689d86be99c719ac7314c9d80ea49524b8c89f221e509403a889f03ae3ea434b89711c7e211c8f691eb191e20ac6dc87ab0d92103489d4c8f913e075c1958c9d0de206f46cd8016898f175c3328433108e31544b9885d10c20be477b86410f56067c2de8c2d197a20ac26349718c5e46ca458c7ab099f35dca1542c5891e07fa0b9c331191e42c203ac84700ea47ec44c884700ea32fc8fd4075908e0b148da84cf251201d48f687c51026242c908848d099e4a24423807523da1f14409890b2422110416291b50672008c71792f5076e05cc4b6896b128a22cc64089532452381c20b87390c7a22c20b9d289110e211c01192f51c5e05cc4859211076e30cc21981a51596229c47e82490e72207c4ff89fd19022fcc70388491aaa13748c880f52365242e44387279bf612569d288728493221c3f24173876e11ac22a866b2452212c39c8a1b0fce22e488a4075899e4a2442382c5236a0edc4198ead00ea11ac91487391c124c9c8d9862f1c7e065c3d587e9062205cc4b68969128a31546638a2d0c4238bc6a0925303fd065e22a8e4d212e28a40ba897080eb133c1628ead2512211c8da8075144628a445988b924521ce40cb8e0900f230cc2679289108e0b148da83b7034a10cc56588a711fa4c9c0e384e1234a0c4418981ff0fd22c8c1f78e7d0e5243120cbc72703264a8c61984cf25120b147568847236a0edc03a8a29117206942198acb114e23f4461890b144622cc9148739128a1c443f48311092a138475a84db2322065c90884391b2a0cbc19d82350492451c1358017063a1f6a393cc33099e4a241628ead108e46d41db8075145222e40d284331596229c49188fd1186288c4598a2112f225144198cbd00ee46cc31786330d4238fc99381c709c213748d28317109207fc45b915724a62eac6a68e2f0b02190228fc31709c101d626782c51d5a20cc2198ca300ea01bc0388cbc80eb133c1628ead251220cc651843300ea32f470c91b280eb133c1628ead1c9a4a2442391b5186601d417b819903fe46cc3178633145a38fc99392531c5d133e3a9943b1d05131e028866b190a05b432286430a3e16f43bb858715523d32219c7a10f3a2eaa1f2c75504ae0202162c817108e1d4c1f291b320ee0b1404780910f8e50a493885631aba2a7c40287e9086647eca1b888725120cb48f582dd098e2884640862f0c6638fc99380d91fb2) (ReplayFast.packedGroup 6 0x19844bd832b1eea2b6431e8f1312360aaa7bac465283e036412782969ea71b34791c63d12f51d2e65b805500a201c4039805300de174499782e9157a20e41998f2315b21d2c1d88ac515aa17744bd86cd0d9e2b849678ae48e973c8c56c8cb700aa0144038807300a601bc2e8932f10720ccc61a86f90e9625ea791c11715a2320441c84470bce3dd44254bdd818a0da410182cf0e1e1b848b345d1990220e422385d11096198408b8ad115b2179c40d8bdd078e0f2455e8ab9283a3d4c8a493fd1fb92f7608b8ad10ba22b646408839088e212c33085e70eaf32dc79145d18ba21d2e2ee8ad48ba320e4199897b0d96045c56885d1022e2b442a78bdc8ba30f1c86a8abc822f32046b385f3196e199456c85d115d201944078117019a2ae43a58ccb15b91d2e65b828b157a297450f83ad159a2b143ab930a822f17cc032807300e201bc02a809700a2014c223833306ca0da41d490c715721d2c997820f157a0fec3ac81171dd62b146248acca18f17cc03283c519c22af4562811707f5403e37c900e8a33431c69a45178a2e14620f6c2a703d9462e3358c84a2af0c8c44f81d71b3614328a2c06b00ce1a528a1c02308fe19d4359509d8a82427430b404788fe0fc4023511b9566021a88ac441190943861ec80ea9beb445401190e108fe01948a282250a9e37d2870c02321c1445601190e10dbe008c23f9099044a0b3a870d0e11785440623f8b29078e2f0a870c02321c219d45c650e1804644fa86ec445055543361a29206912312ac86e85951121431e330861aa1771d3410350a58a7a16e42df8640a0ef1b4c19f892e841b17bc0c7818b041a16740615023902e4b6496683a087ff19d40af83fe9feb036430b4fcb80421bbc6664e258f3a38927c0c2e1031601b23c0c49714591cc639887b709321e027a6c6650d3243a2777c54d0aed39de73b8b7e9dc31b8467c92fd0e0e29442a68543012228f46664ed59daa2df2750c8051d42059276ac76911364292326c3450c9a0d2a756c9470f1d38fe10f806c98630394618447f8ed211fa704c68717b10dce1a386ef06e6021c1be447f808a431c5a0876926fd0fe61fc81d70a1a11fc2844ccd8f1e1e4c2e4859e997f1994658c6991b0d124e21784bd08fb12ec00b4133997e2b1a022c769113201142498769113220c423e86c90d7e04cc0e68eb7199a005a23ec47d0ed222644468fe300ca1a54033932888fb124c3b48899106232c44008e090c2e04c423e4e09913232c440087ff0ed23f8c2498831141615042a58e09137204c40998fdd23061b1c71f8e838122023435a4e3f8fca24dc2cf87ef0fba0b5c3c94e09a45e40ba249c8990ed2013c7f184929c0f035c0614def810e0de26f0c141018506a624d81c3234903ce07981a899c3111c8584c158f7a1e3a452c6f310363aa439d80431771115e22b8f670cb219742e3801688af057c60a429588ae0b4c81442538962005c45282530529182e1f58ce086270efc18984990f66182a23bd2f9119e347423b4dd79f1a36ea6cfc63315f930c668482291862185c1bc854906953426684837a9b33034c004931680bf3784407805e97b7080c7b94947a12a43ec3f446938dc62f6a23dc69308f6251a1f6c6e507d9251e3498229128e0df4684c80717b60d2a4a3c6930452183c386902307d90ff69d291da80330ff46d68b3326062c445958b39047e013c1fe8af7165e4c8c00c8b370e7a342440693d9166603d41c68947139e3354695c5551371345633588c6997b1f349d24c9d969619945a34c69861a4a12619c5dd0e692eae7c08424964721cc91093a4950f01d45d74a03a58e2bdc1dc8b2a8edf43d4a15471d960603345c043f3847e4f4a15bcff51acd07fe373834d1b3e415c0b28ddd057a34ac8fb801723aa132a03ac847032e47ec3b793271406211c0cb91fb0e3a47b403a876f264e0fcc3cb8ae515520adc9448c33092e2a1c0ff93e105162c8a543c847032e47ec3b7941b264d280e3b48d9923691c7642381970e391dbe423819723f62264219c847032e47ec08882b700ea0f9e3b487ef1062440424941979c124c9c741884700ea0adc9448197150e282445c89ff190220ac09691ed00464bd444383e703fe114469a86610d7e1b249d281c10f9a466427143e7908e04b48f6888707ce198404d86bf10023bbc9d243e781ca211c09691ed110e01d415b8197150e28144e7891313fe32048a7882b1646008c97a8c9d1bd232147038439068e0df44b28203236a35c411f87ab233209f20cbc76d108e04b48f688871bf2508c3f293a50f96357400b8e3f108e04b48f688870c6a1b1c0e69326825b0adc944881b193a01d46f4884710660f9c4ff8a0513fa32044e78c55025a1ce4103876d09b238bc59192f91bae37ba096c3e7141222e44fe8c55140a273c41982b72512327403a8de9108e04b4591882b229e065c26c8def0936066c72684e1038b1eac51b419780ea04b48a7884710560f9c50488b9140a273c4ff8c8110660adc9448c9d1bd21154764884b1c7e198433581751c5e179c27183110fd21eac6dc871b0d2e155432b876f0ad904b615b9289025a0f3c5019326825b327415b928910660f9c4fe8c55281228144e789ff13b201d46f48c330866071439d8bab15ba47d43cf8a491c72369c24d8197118632f477089170b76)) (q (ReplayFast.packedGroup 6 0x45c4a9833316a612342128ced054e240a14ac1e10bfa29dc44387bf105107862fe8a77190220e4223884b0b5a221c08b8953196e0ccc1e18d3b12f6312c1b28f87052a393c0f086cb118e3cac3b88df70db61df403a84150836122c24680a511522a9454488130f8a1d243b745fd94ee320441c8447109616b44438023022e254c1998a4f15222dc44bd86cb152e14ac5bb878f054217f43ba84148bfb0ccc223883912a6221c6408a77152e045c42585ad149e2a440118b7112f614ac5bb85fd108e4fd433086ad0d5e2a6c52881650c2114ae41c86dd0f3e14aa54bc7bf0f8a2ddc6fb8b7494ef008c53b907d16e129de6408839088e212c2d68023024a045c4a98cb7066629dc96083c31a76312c1b28f8705a617ec7b788c7152a1aca53bc5f30046049453b8c811072111c42585ad022e254c65b8333078634ec6258f8705a63dbc46385dd15321aca53bcf991745284e3668b90940730040b2474b8e962e8a4f7caad14d62f9a481caad14d62e8c784879d1da521c63a48074905f21d443984b7274920a6414882d902a2c8a414c12512a620e41998b5312f612343658baa8ebb221c3ae84b9096e005c9d2923509e21b1a3aec887284a21c490288790f961d744f747658ffe21da3aec88714251d663b08e2c8e972e5c5da85dd1bed1c766fb8bb48a57254c784877d0a551ace31e8f1303be27ea2fec7910f1a0a843ff8d7d082914ae769841a824b282c09244df85a6465c8074125824a11fc3b5937e817f02fc0928c81088e282c5d39035171902fe092802308fe1acc092802308fe02fc3ac880f228632dc22383330bce20b205fc1250046450c65b8447066601942f386150c22031405f8365105a20445ab83ab1da90bbe971852a85930a840fb8db10829049626f8cb711320b240928b730eba20c41d48c3504061c72092c1251fc6137c1648b75113232dc41c844706661b344bd82ef162e29741e283ad1dad0bbe44c83570516004c8608b6f06ca17740628fdd16e10b260928fe3022e254c65b8839088e0ccc1ab90011c4622141fc8c3506ca080c0628fdd0592297438e8b9d0bfa2a8454b8e1f093a0bbc212471d8eba316c66545fd9e0e3c245d493a717650bbe65b90011c4622141fc8365014a05ac10280c50406312c7aa88a912361e7480882ef05e60e1c4a28a2310ca18fc4bd86cb1de23f7478542c9996e111c19983f906ca30d4625811712a620e45898af515022c8458e8e1f093a031c78384250592077c76988a112061e8410a43f986ae280c58983af15e90fde03c814c824b0fdc0928dcf00c90fde092806509be32dc223833316da0fdc3a8889910620ea41b28a5d019a2c5c1458afc87ef01944078711196e111c5b98f170dbe1c241018fc11bc5049626f8c81108e04949fa8d66824b049465b844707f217f43a583a907ee30d410187651b261c723b2c44706660d9461a835714ba3c545e3474b824a2274414471d990240d45c143f9913a32dc1fc85fd8ea23baa1fccb81088e0ccc581871d1f5a0d9458e83a9105d049626f8cb7088e0ccc1fc812517022e745b8889d0bfa2c0c6708fad16961d9458e45fd8eba3baa092c3f909be32dc19985fd16da2e0c5c2875d1ebe2d1c7758aff024a0ebc4f88c35170e080c9d345fd9902111c81a43f987f2298c5c28aa5173e4f443cb87a10f46045c4a98cb71072111c1998ecf1fca1b4437c8ed305563d3c88643f989be20e422383330d9a25ec9f683f9170217f471193ce8bfb32dc4e0820f0e7a17f41b443f99902359c44d85d712a632dc41c8447108e0ccc1ab84090c7a105c711848b178e4fdc1fc8de3078a2bfa26fc953190220e4199849120a6109467682a109be1bcc03a874b146629dc5c280650d9a3c8c5c04a778666320482989530922109415084df0de601d43a58cb7143e33b40b785ad1efe045c53b8639156e28fc7b74ab78922254c64084df0de601d453b83330bce2adc8298661084a0a8465b84470ed630e4416c82d0c2a0ea47284c398ffe1e3c355936494ef320482989530922109415084df0de601d4519866119da135461c8a770ffe20043c787930f8229443084c398de632dc41c833306ae10247e78f53198929de3b58c388e97135465b8c81088e0ccc2f98d33206a1d2c0328a338dce30523a5ccb71902111c4238fcf05164fe226fcc8120a6254c2488ced02de16b41998f7f022e32dc223884709be312c61a83651196080c4f087a50ee201d4793874b0be617ec032930723a51d2e640833312a612447bf90530b5a045c676816f196e137c62588cb13c21e94212877d00b626d42e8cc8120a6254c2488ced02de16b441c833312f618f433844df87520efc26f90db1eba2c7a26fc3c107560a2c57c8e471609045e2e88ae9022e282c57841178e962b3408b8ad10ba22ba404c8097196e111c24884df12d231545198abd14ee03146248d2f158929de56a8a2d1fba2b62519c49100e601c40378055012e01440298447143e0efc56e8c3504064e9c79393311ab23c323a5c11715a217445748cb711361d2c61a8e23157a083c7298adc8e9740045628885075e2ae22e8ccb7088e0ccc3a580c506ca0f2455c83c3159a0ec4562805500a201c4039805300de174499783690412080c1d482e9157a206c08b8ad114ee28cc4a98c811072212c3cb81970df2) (ReplayFast.packedGroup 6 0x49403b8839088e212c2d680c705a600ac08b895306662ab45bc8491084a33b40ef816f119622b446189e1136602bc4bd8f190ba10f4e88f8074815f0b4c37c877d0f4901de092849f155a01dc063802b022e254c6408839088e212c16985ad015e0f4c21281df0bf6083c795877d0d67031c0158c811072111c42585ad05a6045c461833303c225ec78c8f6e8bf7320441c8447109616b406382d30056045c4638125155a0ccc26f86b300f225ea1e9c0c70056320441c8447109616b4169811700ee127c05788ad129e2394092811109aa32dc199849d024e137c1e9836512f617ec80340af92a632dc41c8447108e0ccc1ab840902ce05bc7c384170752227c0eb848b24d101e60638c8105a620e4223884b0b5a045c01588cb123e231c48388ad11ea254c19982150f2e0aac057814d00f2067c3ba471d97ba3f72007c2d30056254c41c87970df20aac4bd891f0bc2177c0074077818e049408b8839088e0ccc03b849f0eae2c2c101820f175a32dc1e28c951cbe1dbc3ce871c8edf083c1058aad00563d545cb902b1e551d5e24f812513ae2c9238eccf91775127e65b8c811072111c4258121093e18ee7c383f6893f0d5c4eb93be87ef20e41998117018e00ac6408447109616b426f897b0ba60b4c65b83650bf63dbc20d8757152904860638c8105a620e4223884b0b5a00ac08b8953196e0ccc17493eb078e33b41b28f871e560fdc2fd812080ef031c0158117196e320441c844706661ce424f884b0b5a0b4c03b82e927d60f1c7c3881f1e5622cc7fd4077824a01dc53e8af50836507c581441b818e32041698839088e212c2d6802b022e1acc68a4077818e32041698839088e212c2d6802b022e32dc19983c90c6a397c20d8f6f118e01dc359449f818e00ac092811712a620e42238333155a127c5d1863b164a1d843aa8bad176a08441048f070d9a25ec3d08f131da6246c3cb82aa8c770494063820f0ebe2eb224fd0bb283e26f45d6441b818e32041698839088e212c2d687390056049408b8cb706660f2472f881f1ede281431d89cf0942049c76e849f09be228c54087551e190b2e2e787e4859305948c141218c7a3dba063ccb70666111c1b480291bc6045c4a98c811072212c2d68179018e1bcc09082c9115a3cac47a88e505960f244bd877d082a106c0cf80a50ede0532165c117190220e4223884b0b5a32dc19983690052031c379817905923cac0908007024a254c5e1871d16a625ec24e82ca8e3b0ccc0928121022e320441c8447109616b465b83690052031c379817905923cac38e88290f9e2c2c0668fc3171120a600381251786045c6408839088e212c2d68cb706660da401480c70de605e41648f2b0242378c1d48491077e4c1c59281b917691f3e0888381000e04945e18c811072111c42585ad196e0ccc1b4802902f2045c16488a7129a031c3798f2b0242378c1e983f7824a254c41c833312f6049c165c77d08490b2665b8333088e0da464088391096180465b8333088e0da441c89530596106c0a08f7f09161e7c09080c7018a378c1d4835707ee0f1c69d83b1079225ec9df86cb05922d1497b8ff285930b2457f8b6d0daf0cac44f941685931d8416487090e0e086c2a480df0186040c0208b0915fa10869b2889f0fc90fde0928b89018e04943cf8bbb03d71b846d54121996e0ccc2238369190220e442581790cc203146f18125022e254c2fd80a902420b2c7bf841b033e18f40a688f311c6034c1e48f591745048605485fb0ba605e433085ad018a00a445688e501a60f2430a8b88818f32dc199844706d2320441c884b02f200a46f180c70bf602a40f5812101a507ae6408839088e212c2d68007022e254c19988df11ca23bc45687a305963dfc5d8841b094218f40a640c7996e0ccc2238369190220e442581790b5a00a46f18125022e25ec0f583c9018e2ab481d8bac83d720e4199897b190201d43b88cb7088e0da442581790b5a00a46f18007024a045c4a9835707ee2eb45508bb11e560f1c21082cb1efe4efc967841b1752029436c86d71156003c47a88e5123e07ac3b7d03501a50fde6408839088e212c0bc85ad0052045c4a983330f463f9445688cb11ea239448f8d99055619941fb42c9900a2004404816504360b248f442cf8dc20b3a1fbcc8110721614223884b12a60ccc2fd80c912f605340cf83f683d7127c25081eb27190fde2128ced07ee07aa359cc811072111c425866b0b5a045c4a983330d661dba3bad01108491dbe26f897a8ebb222c40987cf105d1d2e3178b8e83c3045c6408839088e212c335876f273d001e0118117196e320441c84470666212c2d681e10eba1dc43cf80750e961dd46258c3506ca3e1c9cf805b13c620a4003882d153a40d454a482d90720ccc3b78b810bf603247dd897a800f1e7c2d68839000e2ffc3b785fb170120a60f0875d0ee201d43a5877514061d5a3bac88706ae0ea41e393bf06561d8491a87e70f9a005c25c8a648eaf32042238839109619843ab476f8b5a045c4a98839088e0ccc29586b312f51d2e64081e10eba1dc403a8839088e212c3308023024a32dc1998829110e0ea414a8b53075e2c2c0eb8fed0bfb4f049d24295910e4eea0f0c023024a0ccc2fe81e1052a2eec3cf876f0eea1f143a54829986a080c793874a8eeb221c416476f824a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec1018f27155d1a4634886b315da1be408b834715920d1456286b315da223457484fb0132025c24684e112da22cc4e98deb15b91f3e2a086108d233f8c3598aed0d2244b2359c11700be014c039805500e20144037933104d619343a48aae8c0b045c13587390c9913ee08b826115d20ea46d64261878e0eec56083451589045e029805500de01c4039805104c24cbc3028ae90e82045c10184fb0d651e2e31a868915a113ee3c58aed04c2181457481170406014c02a806f00e201cc028932f0e8218ec1dd83cd158a2b3427d91808f17014c02a806f00e201cc0288261265e017c999460580be014c02a806f00e201cc0288261265e014c039805500e2014403793310f2e18123bac63115a911ee90b822a84c309847e18988822f11ec57481170eaf2b0438ec3c700a601cc02a807100a201bc793932f041e1d0431d447b88f618164468aec88f7014c039805500e20144037805f266209ee039807100de01540288d93155d045e08b82619fc62ba20ffc88d15d107f69a48ae8822f045c1d484fb06f5045e27d81170e721d046c88adc822f017c08b8aed06fa10e423a8acd19664c6208bc05300e60154038805100de4cc43cb811680bf09ac3a9805f03fa07fc574864d04c22b5423f863315720faca19882284c3262457441ff901e31020fec6e71fc62ba40fe8add1b5626220fec099159a3f8c57483cd012a1d043a989d3140a244c1418235199218144098af080bf1c7402f81179e4e2b7202fc1fd14662b0413586f300be203c5748741078e1dbc6268fe680bf11ec57687530dce09ac6649095046a07dc130827b00be2b3422881fe80bf11ec5768753199208d413d8911022e2b241a68913140a1b9c25491a30ede2ba402f83e11136326c0d9c181036507fe489896f077e4c620feca330e3a2b043a986e700e601c4037805500a2014c21c8f27265e1d5c0ff909503f907fe16d84390ea61b9c13587571992425452281f704c21d4c23d8aed08721d5c664823504f6244c502891119021b9c3b78ae900be2b6481a81ff15a11dbe1e388b68eaf083c407881715d22b143a089ae84f7083c04c809504f60efc1e383c5159a2ba44428ab88e3b09ac5068a328df3225456646b395820f1c31dc81f189a3d0223dc63b15ba1d4c4468ae90d661be4673847b13111be667c8ee123c64b82359c26b0ea618ec56e86e719f2283460a463b8ea6223457487411a1e21f444a8af1159a18161e687530132025404b881f140a282448988b90506138411a84971992205c56245fb85b61a3a2f4c5e9131114ae2a0861689f72b5423fc62f0c662b440728ab884cf2a7452c8a9883932f149289366815f275c057415d808e4982057cb29015e2dac0238bc303921b9c3de878f02ba2d04506853d0e721c24754415d83921b9c3de878f1d0211fc1338f33055e17bc00b86ab02b9099e0e486e70f7a11fc8eb860504cd0726594847f015e2dac0238bc31772081c39f853d168214ac13385e70392165495584fa8393119403691612262039c8ba81c919b6153c11644fb88ca0d2c7c88cdb26ca44d43c886e1057e0bec28e8a310fce13ec8ba41c980da45840a981c9032114ae0238bc3015e2dac5948bb90e7e14f45a0847f065214ac13345d18dc227ca29ec005078e3522295c5e700d611948b088d909bf021c30a449f868a424a23fc67504cd10967e2823919aa170429e43f7839e4d9491342e987d64f0a133c04704ce2f0a057c0af06a61bbc5fb8ddd112212b42cd91a083c3166c0f090df002d02be1fb85ef05d242641aa8161015e2f4c22b441b856a10d21fbc46115850ba6376859d26721192102c3e919e1078637686ef02c2201c3c5859522c610d20efc1df0cd619a446541df909611543d088ca824b2004656412180da44ec65540c787e25062023c47f11321dac4138047106102be6ee88b480ef227c3af854f0fde0ca48944005888e0ccc65b8125000e031c101800f178601dc594910105d20d945d880c5000a3cbc7da8b8c800b02bc65b84470666001c0078077024a2f0c59482e91762031c1028eff156a00ac101811712f220e40028121118e3c4c4bd852b1e55048631c889f22020d9406283570cd216a47da8b8d0fae49643208697221d001665b8007001e01dc0928bc316520ba45d880c704062e9c002879d059e2efa002c007001e32dc0928bc300ee2ca45d38447066644041b280c5018e3bfc55a8117107200147ee8b8c800b00ac46589e11186081478c80c912f600147aa40af824a001c0078bc300ee32dc223833322020d940638b29040a3bfc1748ab50056045c640883916fa212c2d68179115a3cac4d981e10d6619c436d8e4a80ef001c092800f17860d5c135807713ae4a641fb40798a6a186a03bc007001e04945e18953196e320441c844706660d5c425816f1f0e105c1e4929924b6122c36b8b0e801f320441c807704d6003c2c2807880ef02bc6408839088e01dc4258cb706ae3b04090863a801f02bc6408839088e049403b884b018e254c65b8333081209ac03c816f1f0e19ac20b89fb07862dc40ef8b6d1522507c5b7800f0e3a4a2a03ccc8100ee20e4223884b0b5a031c169802b022e254c19988ad09be23d44bd842509421244548841b00f200249ca4425990220e4223884b018e254c2128ced03be18f403c40af9902) (q (ReplayFast.packedGroup 6 0x13ee23f848b00e601c4037805500a2014c78684fb159a017c55e807300e201bc02a805100a60b24997873b09df045c56280b309dd13ee23f8117103612bc40c44b595720fd4862447f8166017c55e809900e601c40378055012e0144029847f09f63c34192851312da288c2708acd096a2b445308aed1c9a14b63d58c2c896b025c04c80b30a2625b42708acd0c6a12d455c451380be2af4192876d0ffe045c56280b3012e24e4459881f0e762b748648ad10c6a2ae47ef8c65096a2bb45608acd106611447c186010a4113ee56a881315e211fc4018117158a02cc02f8abd012e18cc3178ab915a23f7c97b813f15da2b3456091a525ae20cc4b486211e8913be9148ca9034912d602f92f7157911fe02f8abd022e2b1419284970887275c56643259006045c56280b300be2af4039807100de0154028805315e23d6c4098ad51e1a18cc31785dd15722b4409f812515820cc4164932f0e761b341928aed106e41ca192d0d710a10b263b390c884ff0554036411795aa18bc568827f159a045c56080b30592282445c931903e610e42218aec8593017c55e8ad50c662ae402683e30c5e2b4408b80b3103e1ce41648ae104ae3f0c631829b05ba08c4375835126950b2639c805f157a2b543198ab9009a18bc568873b188a2b7213fcad504fe017c55e86330c5e2ae45688c7323121d9c2898f9284ff0b2408b880901be0c9402f8abd04fe0e5c68b4325957218d45688541151e4272164c2c904ff017c55e86d704fd0b26029805500de01c40398051265e045c56080b3095212d42588ac915e20b24786873b0d9a35240028ecf15da0c943538ad50bba2b62192c89f23a21afc3c58ab88593017c55e83dd2335045e08b827f84fe2ae208bc34500be045c55e413f83fa04fa162c76109dd09ee3e3852c84c320cc44f832b13fa315442f885d091633dc0e79365058a094e3b087ee83fb39b410c8164827f03947368223230502ce02f8abd01662b341e783b707862ae45628ac1068a045e56a862f08fe2b44736821904460b22059cad50752017c55e86330c5e2ae45688101009a075c68b8ac1027e0ec40718ac5020a045c05985e903fa44ec18f825283fb017c55e804d1a2e075c09f80e3022e1842059c1170166093c0fe806d0ec62aac2bb875b1d3107f61928dec822f152c2a0806d01660c941278dec80bf045c574805f04c20f1c1dd83cd07a22b045628acd15722b54317847f15a20256a19896480bf017c13d8ab880ef0d348af405f83fa045c574807715da01bc038805300e6014402a805f1e1a1cfc40f89fd18aa20cc04a88610d2e025c04c8a0911721384302409580de01c4029807300a2015402f8f0d0132025408b8ae90e7e07f403b8aed103e281448982830d221c6411f8ac5046a282445c89fd133218ec101848b10b613ec5668ad507be18bc1ce8ad101de18b42ee8ad90cea41d2348c06f00e2014c039805100aa017c7868099012a045c574873f03fa01dc576881f140a244c141823f158a08d450488b913fa315431d8203106639346dc869704f62ae427d8605a3a22b3227dc48b09224c640f98ac908722b041a383d911da0e7a13dc11704fe2ba203bc0771a022b0203bc06f00e2014c039805100aa017c786811715d21cfc135835704f628144898fe706ae3f7c564901d15b207f4037807100a601cc028805500be3c3408b8ae90e7e09fc55c8ad520aa18bc566807715a109fe3198ad484f7045c574806f00e2014c039805100aa017c7be8f0c83fb045c574827b159a0f34037807100a601cc028805500be3c3439f881f022e2ba413d8acd079a2bc40fe8aed141222e46028439263109ee0fe83db15d908be1ea822f216507f608b8ae915e201bc038805300e6014402a805f1e1a1cfc0fe881f07520eec1e683d1158a2b3455c8889045f346486193a483fb2bc4037807100a601cc028805500be3c3408b8ae90e7e026404a8a05122607f4560827b07760f341e88ac5159a2ae4117823515aa09fc31782031fb22b4213dc1fd1582282445c8a0512262bc4037807100a601cc028805500be3c3408b8ae90e7e026404a8097050608d411f8ac5068a20541178acd2632138421c844109162b241cf83a7199e0f6481c422f902a0d1485c41fd941222e4502891315e201bc038805300e6014402a805f1e1a045c574873f013202541e3853d045e0a0c5648ac5046a12fc1a68815074e07cc566888922e24cd20f9c4512631045e08b8acd03e607f2117c06f00e2014c039805100aa017c7868099012a0eb49c841fd9582226c037807100a601cc028805500be3c348008ac5075a08fc4428c2715722b54400863101ea2b448538e531286300c99741f3822e123c566411789aa09ac022405f80e601c4037805500a2014c02f9331022e0cbc27d81fd158208bc56681f315d222345768451263209ec4b682031cf107ce0f98f2703fa2b041178acd09f6045c19782030c0a2bb42288e412631181608b81f30e92201c383889311f107ce0fe8ac1022e09ac0f9422f83fa2b0408b826b1b9e2ba430281f38e3a07cc117460583fa373c574811704d61d2430281f304560b7463046058eae07f634881fd022e0d145628347159213ec04c80970c0a1acc566848d19661382359c6b3112e2bb2359c60500be13ec029807300aa01c4028806f2662) (ReplayFast.packedGroup 6 0x18b434b876d23a249b2124c7111036081c54e85dd0e7200ec01c803d0c5e18cc54a8a7d0ebe2a8466a89d1139e25d4502862d0d2e04ec54091d113a62a4209dc0e5215a04fc02683ef039a0d2c1a28a79027507fe40281f38dca1b8c7fa41e1900a1c1c55041a5953218bc7e18a94826b0cec98a41178a2a25fc4c685870f2e14ea059c8012276049430a86c900da038c89040998ea6347c17f8c88812f001c4b589ff103e39d439c83110fd901ce5458845174901c615e82b502b605442c9806c80df023404784930369017e3a98d0e80a322345d1401380a22ba45058af100e6017c55e807115a2388c44c9419159a209c00983f1100201ba039c05115d2017c3b58abc80e31dd40288ae900be2af41458ab880df2b14560806f15da114441980970756125c0388fa50a4101c60378aed08a20eac98c8cbb1f0501be02881fe80a70eac96b405180be2af422180990e720144029824915e1014e0298aed026a08d408b8ac50166125424b883312da25a44a28c55071a331c3108ad480ab204c1fe40538132017c55e87391126275c56687e500a3014c02a806f00e201cc0288513265e026439d8ae10f561f143de81a4813302cc40f81e10132282445c8495159a27fc4fe8bf3096a07cc5008aec83e7014c02a806f00e201cc0288513265e078499940998166014c02a806f00e201cc0288513265e207c4ff89fd17e6078425a9331141222e45788325159a13bc24581f30f2e1f1404c8aec83e704d40599319087207e408b915904d210bc4018347235a07ca192caf100a60154037807100e60144289932f026a08d405988891ce612bc7868c530f560c9443a44b580a60154037807100e60144289932f26621b3c09a8235022e2b140598ac917ae0ce470090b712f62b347ad85d715a2298442941e18166014c02a806f00e201cc0288513265e207c4fe8bf3026a08d408b8ac50bd23c3462987ab0d062b340f08ac9216e3aec5788f5b0916222425a887483c3014c02a806f00e201cc0288513265e02cc09a82350bd23c3462987ab022e07840f2830883c31a0c566805300aa01bc038807300a2144c99780b3026a08d42f48f0d18a61eac08b81e504d241648548af114022bb4419805300aa01bc038807300a2144c99780b3026a08d42f48f0d18a61eac08b81e504d202340488683159a456440f89ff19021a4421c878f190a2014330879103c2294456c8611206a2b42348c05300aa01bc038807300a2144c99780b3026a08d42f48f0d18a61eac08b915919d51a0e029805500de01c403980510a264cbc0598135046a17a47868c530f56045c8ac881f141222e44fe8bf3158a380498c84ef159210e42458cea83e72b040f98aec8bd302cc40f8a09117227f45f98135046a045c56285e90d062b34700849515920ff4578468380be2af43aa863b865618163de8e288bd31ef402f8abd10262bc424a8c2d1599026609a8235022e2b140598099012e204c826848b09c23aec56684af1591144e2f48acd00be2af43b08135046a045c56280b30132025c2898af10c0a122c270896d128a38047058ac91582340c1fe45138bd22b3402f8abd0ec2045c562807300e201bc02a805100a6144c24a8ac112d231bc6388c550dc23c344e293308c0b221c846942b274a1f143b28ef504d117a602f8abd0ec2227c02f90191579144e09a8235022e2b1424a8497246e25b224ac117158a02cc04c8097092e13820d2caf1034a4cc223fd2a3270504d6029807300aa01c4028806f00be2af423f8ae10eb604d46649331092a2bc4289889f11262b3457681a50f56447c0cb451380a601cc02a807100a201bc02f8abd08fe2b843ad813519924cc424a8af10a261eac22181a5822e2b140598497034a3bcc6e0451380be2af423f8ae10eb61f92264c1cd0d9112563ad88870f8a37e424a447f88fe04d402f8abd0eda2b3408b8ac50166144c576889309922bc424b81a509de25a439d8c5515ba271485f8ae489932b3402f8abd0eda144c5768893022e4d146fc83fd09924e9491f45138166017c55e851312da25ac4b489451166320462a881f0bd22bc44438df907fa4e945648ddf0d7d17a639d8add022e2b1402f8abd092e27147268ae50e261b84705868287fb221c4858dfb0f960ff2289c117158a02cc04c809709c23ad4245849715922bc44438dfb280913ee8c48bca88ff017c4eb8abc85931d9c1138c50826b01cc038806f00aa0144029847f026a3c341648af11eb612d6564884515aa17740118117158a0ce4059805f157a12d440f89ff13e225ec57286cd15ba1d9c77044b595aa1ce439d8add0c5e432456842c988fe2b2409a806f00e2014c039805100aa3c3408b8ac5016612741648acd034a13bc4b68969128a315470087130ab90b2623f8ac900de01c4029807300a2015409a8f0d05922b4402f8abd065618d425a42c980be2af408b8ac5093a1db4059807300e201bc02a805100a60b24997873b09de207c56689fd065631546a1855c826b045c562847f1592204c578849d15aa02cc09a8acd034a25b44b4894518aa3b9c3108fa0826b017c55e875b15aa18cc55c9147026911fe4c4847f0916200c08b8ac50166017c55e809900e601c4037805500a2014c27d8ad50c662ae4164875b027e4cbc56091471fbe0cc409a8aed159a114427786fb1d55))) (q (ReplayFast.packedGroup 6 0x1ffc3b48edf08160f9c03a87e50f820a42221c81116922d1c3188af908170a2c442804486f7173c35a436d8cea0192197c013006e295c5998b1b16de2e642368b488587117c3ca409d806e0272140cbcd222909261248bb484cf0e8c6b5839e84ab2054867424996ce2de459292f116a507d68e38b6683971db42b641a597862d9c5da8bad16a61b3474d407380e650420c0d3e910c100e60d28038820f222401183eb08be0d1c63c84af020e06040e5801f003a035c1bc41a587d6065a083c45f27bd02560729433012900e644f83eb034a225c12481f5020e455c61f85b103ae473c363806b007213fc2b6893727461ad409c82550f7a14bc74c8021226909561b6837505864f242b087250e52080406b403983ea0fac8ab81a5112e092461f868703ae1b1c34b85b100d644e401c87390ea609548b993650fc206f428641f587d6455c44b824903ae1b1c61f868700d60694080881b08be142425680170b9e50a43f288190ebe07d212ac2550c5e2e345c28f03170d09565cd8b931e062e520fac45f07d63a9411685f103e909268b08095034a075c1f58f69020e45141a39152834b47441f586a70d56455c00b4095812a47ba01dc8331ea100e601d81d7007206948f7876322c100e601c83bb0076058c0eb80e523de182c23881bb14f2460c08780bc834b00e41dd8162832f222c0eb85fd221d00ee01c83bb012a058a01cc03906960d1c404810116260fac0eb8095163200ec21c916108e611d41b68b27027243640cb8b29034a2c7433b9294834b0d1c58a9035141e31547f88e8e832f200c64c8a7880770d1c1f5803b020f075c44f91d122ae14249d284d3012f06f435a409586962024072852a807700ec1a5403982022c4c01c900c807b15e43c8403b85d247441918a40807304041f580e5255247bc58d8d1306f62c5421c82e122c22c9c41c83392212152c58e86170c36177440281650cc216c4110884b25fa2c7c7f78a14806f00dc1d48039152209245568197154a2a643198a7d03ae00ec54283c707622a04544875b1a2e39ec40b835104ae50044ad8128807709245568a990c6629f401b80391522099c072810115020eec5448345012900de1338197154a3f0c0d28a81012e28144898249155a00ec01b8aa10e820a0c188803d156200e45488249155a065c55281070ea6181204bc0971502069601c89d71521025e04b873904922ab41338197154a1d0461e8aa0812f092440f8aac80a70d2c9f3403d80722a445308266807300f41248aad032e2a9401c894b1412274c0d28aa080730924556828115120edc0cb8aa5007600e46ca8d55092e2a3402a8ab4807b2a0401e8249155a125453e403d84922ab41408a89076e099c01d8039007a014c5428097156204fc04d832f068e19841c58faf1519025e0298a85007a102c1334053812e2ad41408a89092e092455683b721ce25145118bf304ce2a645168053153a2ac44498d44812f0924556828115120edc87389430662099c0cb8aa50f8a110c12a8c9100aa221ca158ab1151a122c04b4443832e2a940118a9d10261d547a58cc90d962aa4420897b0bba2a6201ec249155a0a0454483b704ce065c5528039007a20142e9880909d205942f381fd04a22a7454290e7129225d4316869919e62ad2140ca9904922ab42218a81079a065c55282670c6629f47e1826704922ab401d8037154222dc3a08a0512263fa41408a8504063f6224ac6331531110e0cb8aa504ae1d6c1a884430ac6158424a84b514fa0f8c81181030dd6256a25aca99049218cc55644959532065c552835104922ab424a916a88872a640cb8aa50eb6095c1248aad102e1ccc6ad80810dd2110c5f6849587c618cc53e4443832e2a9402092a287e3205c6b08325a5464612164c6df0c9a389c4f9915284cf2a541249387155908be445822e8493065c7f18aa480a7004c24b8833153224d44b48a0f007228ac696905306620eac22880530d3205d456585ad06ca18047b74197832e2a620f9c3e905921d841138e3b22c107863c782bd145d065e0f08ab5032e22040cb81e1156a20341248826832f2ab40cb873b15421cfc54082490c5e2a5462c854f231208945478f9283c3065c1928a9d0bba00ec01c803d0d3218b44cf89cf195e2aa40f08aad0e762a843708dab1fed078601e8325153a177401c86990c5a26745118267049207ca0cbc325153a1774124803b007200f40cb8aad03c218b44cf89cf0e4207ce3d588990fc9078634c8a0b008d065e1928a9d0bba092401c803d270e2a543198a7d07e227444ba862d0d322ad40f0819719222ac20cbc92d032d078612486f30a9e07840f98bd487e3092401d803d19aa1c7c55086cb17a90c96192901d15610c961928aad1fee19d42f38023156a0fc43d68aa924960c9455682490e2200ec01e8fbf15422b1c39d8cd5139e28143198a7d01360134542876f15010fc633a85e7064a2ab40118ab5106600ec01e8fbf15421cec66b8e0d139e289442e86330d2e29f48e8809b15220f0c542432584921c440328fdd018a19d42f3888d2832226455883a9104e2044544818501363bac5428a9121ce31ec7c141859132019433a8fdd0d92368c0c2829117b1092612487691559092639c8711007600e401e881b040e2a742ee82490c6629f43af8aa119aa27444e78975140a) (q (ReplayFast.packedGroup 6 0x2e7439e897f9fc62e7a4b8c0472272223c75e483596e21dd45ce87d5163a296c5a58e2b115d1f5644c8019180d07ee37286df03f51dd644c8019198112fe423913925ea2a2c26184c1002e1f542db8837097e2d2c2578b710916296c41a91370fea0064409886917462e7c5c79281163a1dd44b88b9c92eb18bc9f749718ec21f923bac3b70e7648a450289fd139e2fcc1c483870eea03ec122928f092a27ac3dd496f868e419a4b1c4e9121a091a4b0c1cd21fe04da4a7c5c305150d3e02d898284cf0d3c133494d82ca18620fdc6e3020607ea4a4c34512c924b61f791ba923f0394618912702c907f640481fc922b03941f782271a110e5606f83950185242e69187e89213245490444c5898a423a481c16909b9168e40285a302c9231e06f880a911b37545a047a980b61ea2442c6ef0f25220637186e501ad210e40b91b89043089c1eb8e3b2115204610c8204901f3954582480da1123d9a3fcc17b0bd108360af808d206210c4948820d09111dae15e901a8c9b17bc0b0865c891f07d4497440b8f3e1e7414543f99d7e2c948ff8b52860b005c661830527590f9e1108ea487771e8c764828a85231fe44fe8bf30776226c3268e6109d104d629584e8817f395c5c2406594262e4a00cc135003222740328f250d1d019698e8019826a221400c826b026a203ca20401987ce04d403280190522203402383f91cee2e2c5988b1909ea017405f8fa287f304d47118b1b0c62221457a43e7891e04d21d7c9ad142a288c32186411d1e22020efc3ab05a225140174135901e226420583e68267144c1454115896a0a2a089c1c109c100664218019018f031c2478044818f1dac06340198816045489d888d101a0a44023880f0032298c5db8b9316722c1c04f811316e9006608a913b0032044e7118329009e22643b489b91c5217340994019822a198489d82c702262234148880d008e203c00c86cd1b1a297c5d78b73013e2c1200cc8112182045489d8661111a203403291390522011c4078803003204d45978afd0d32177419887351262122c15c89ad1b0240c200cc88d1132077ca11801883bf125c19881df06862a4a0efc4971ba22082089c88d101a019489c8291008e2e445cc8b3316020ebc0ef8b6f092e1c546e88451022614820efc291075e1b34446880d00ca44e402384d51c46231c58d4115911a203403291390522011c408880f1002184430a8535018a077c1fc8b9317222dbc59988851c462c0458d823f041e1cf408a8f7287f3102c4078811101a011c1488065111a44e440086110a6a185406281df026a17747c683f916ea2cbc5b990c115fa0cc436680f512061ff21fcc8010c2a3e344078811101a011c1488065111a44e43088535018a077c09a85dd113223e44018e23009e0fe459c8af7162203d41dc823f1212252c1c5838d1b1e122c6b943f9809e17741488811101e0fe448f8b0701ea242a48fc81107f20a44198804f101a01944469139121603d457a8b05041e1b3466e490b920624264d18d2b0c59240e1488331101a011c4018c6712960d941c48ee70872122c218805c826b01941488811101e20045ce8b9f16e22cd44428e2307f22a4c58e823f026923e634b86be83bf223438a81df1f361a6452d801b16691c5652b8b9900362cca0efc49709aa22340ef882110c234b45118a21166a2ce45218d8d166e270c4a2899d190217743d1862d0026242438a840b21820e3238ac71522221bfa410cbb7175e2e9459f86cd0bba0cc449e8d4083bf03d440d8821092e22344308a2303be006c2058af683bf2edc5d78ba5167e1b342ee9046826b300c9ba4037806e04d2009c01303bd237e00989ee91a7004c79548cf806e004c97d48cb80263892464c037002641a223bc037002611da463c03712e1160600980370b01170e00980370b85231601b8e94918700dc00989629177004c01b88c4916b00dc0098bf8915f004c01b93e0833300dc0098198915b004c01b93dc915700dc009940a887b004c21e48a980263b42453c013006e3d52451c013006e4d82450c0370026428244dc03700263de244bc013006e3732109c0370026084a44ac03700263f6a00dc0370026006a448c03700262b7a440c0131abd1176009845c813f004c01b809e82d300dc009816890a7004c5f4485180264e7a416c01321c920a601b8d4c904f00dc0098e4a904b004c78747e7802600dc45d402f806e004c01747d7806e004c976478b802641ea3bac0370026306a253c0370026129a208c037002610423b1c013006e34c23abc03700263b4a168c013006e0b42390c03720791c7601b80131a391be601b80131f8d1b5e01b80131d851ace01b8f128d23004c4b04683806e3e2a019c037002600ca326c0371049182e0098d84821b004c0864605806e3c622fec013006e3b722f4c0131edd14be01b88aa8547004c01b82a28a5700dc4544513806e2282277c03700262f92274c0370026234a25ac013006e233a24ac037002622ba23ac0370026232203fc037002601fa236c0131159110e00988ca80b7004c02d43fb8026231a1b6c013114d0a2e00988c2830b004c7824065901e0194721836d030a47247ee8e71207e0fec0224185901e110c145876b0309110e205880f00ca390c1b68801249640bc02789b885232044148888d16a90a4644c8443101e) (ReplayFast.packedGroup 6 0x13549e381951b4e10ec1e18fa11946053426d82ed09ba066c40f8279119224fc39f862f173a2e7c7e18b80829b10ec199896d12d624e44a98365082a498c17981a1014a05ac0a6427980a22e8c1388ba7081213549e387d5032a328c7d08da708760f0c0cd827912d6136c2e182ed11f6248446483170c66015c0e3427988760ccc65b895306ca1054931811f05e605a20cac43b06660f0c5118a21145224e44598953117234ec1b2881f082a498c26e82cd09b609e40b882e7032a249a138c40900a22e8c1e18271110e4e945c7852f0acf207c39c86270642026458e873f173d09c613881c10acd09c621d840900a22e8c1e184d5158a207c39c8271151e2e94002896b09c60c443138b8e84e301445d183c3158a207c39c840906ae13545a58d3d189221b44b6896b018a03bc49c8945000a34ec7008ba5040608d4138887d1b7a2c745cf873b173a1c3c8ec93550a86201440386e50eca0c8451a80c2958b102426a89ff1412001445c8ba51a7a2a3c5a5462780a22e8c31988871606346c3f687cd274a440c00b452f8a5e189c5624ac992420c5a562c05117460f0c5af8333087627fc65b8365141222e44fe8c5512a613545d387d5278e1a8c26d84dd24c605c434180a51ee1189e5af89ff000a2e94449869713fa2fcc0288ba3078613545478dbd279a2d2c5cf8ba11aaa1b5431382728a5f2d7c4ff8005174a01445d183c3066610ec65b83651a76282445c89fd17e6315452d8fa1174e224c9e68ac317422f5c5a5902b1c02355469e8d4b03ba03e40b891910a5e23fa561c87d209d2a3e40a8c2318421312545ca8f15152b0636c852a957b1cec5ce4ab980a22e8c40f922907860f3c5a58b3516060d3409f83be956f18bc5c04ab587b62e92558cb9d00462ec2557c35320652ab6951915c92b74a8c88f43998732256a554c1bb1e692a963a987bd0dce449488e878f057a03760b286110c2a152c06e806c89bf059426f4aa1809a0a649b88251002e2a7606c896092c71b3466a82f712c52a4e3348a92908b204c88f42a390820a8a01ec8450ffa24cc4ac8977082a1904150803c854724c41514a9b9e361a1243bc4c510ed2a66793874904524ec254bcb890bae27c254ad2e727390d3e58e8023165100060058001069d2a4e41b89ad1c252a4661d86b2951f211c89c8e91110e1efc0f04a8d80a22e8c544c63517012a1636f8a330f7a251a540c3cd0e7e08fc40f8bf51b29215622a92c4877f1d2c5c040e983ae0f6422f84a9113e142203cc881237d011603c8045176901e6135835709aa453c03c8cb726d501e6135914f1752083c1df8661116e2a044ff8bb7138201e45c2889310ae10e481480e880f3215421c902906d601e437f4a81877e22dc4ff8cb71382083c3308a6308a21e8c1b1902906d60cd419b86ff018a05e444a85350c362e12022c4d5008912e625b84b91502005c2789234950312dc44393a50d8d29f6401882e94f30ca498846299aee4e946ae86c70652073c91a801689f71d7c2a784fb0aee089402744fb8ebe153c89d84fb0c5129de44087088cc715ec331864094cb0cac66c404b91261b240e087eb10ae0c440254759913e1d62520cec709f125c64b887909457125c0cc4a13a5f23d1c25a4a0b892e2d1a501c6eb0dd2035c9c540a381460e224fac2bb13e928063c790fb0fd504f60e68105027927be3eb863114ad278601680290c0d0d3e1a7853a93a31ef403a49bd8282468a4dcc0a502d6052a0a6c14d11e213ba4d1cf1f00e9267e295891a8033006481b498982b610c24bfd2f905f213ba3b5c24f0ed5227644e81c692e3166c00b49418e421bfa44ec47511fd226602486fe911f3d5c29c486d9a7a25046aa430386064e4a41ac1ef04c520c637185270e0d0d261a48af29037246427740c98192033c09947e193fe27f47838bf310591f567668ebd16d5074607181d08f870f741a8825717f901e606280788eeb110c1b68929117e3f5a0ffc54f03fe36aa1fac8050c2907461fa81d08ed31eac66b426984d245643e1878e8ea30e2c3118cd48e4f110c49445198ac615d2263c45106d640a41b180c50dfe1fd429a8518853b01341f1916d00da15dc2a0829d049e040c263429d85360b7414e44f78e762e4225fc3e31cf50eb63b6886c83c344e497a8727097e06ce82c942a818f1bbc0f040518ed231fc0d9805d008e1f5458e8775173a206c52d8051174a0eb45b893c7018e2cd41078333077e22b21d6c019075a32e459a43ad92fe06cc02e881b00a22e9422387d5163a1dd45ce84d512e2011c1d69004836706cc022c7d5008906ce0d9889d09aa10e40638b35133e223c5d28971008e1f5458e8775173a006441a84f70fc21f940f28751173e0eb4191826300ee2d2a1d6c20f06620eb41b18cb70f4623123f0c89d0fc220c241ac89d0ed21fba0d9c047111e2e940638b35036620d44cf87d50eea0f844d18047111e2e940638b35036620d444c899f26ca1ef425681cf173e142c188898893471dd43ea899f018e011c4478ba5166a06cc41a83e1244e0c444bf8989818e2cd43ea8b1d03662d2c1d6833113121dd45ce820f12e21b3411f827d1222270477d897b1ee62e042e9853527fd0f860358329056a3f2c8ee41b391321f54022801907c2326c25481b32345267e44787751c5d26263ea8b1d0eea)))) (q (q (ReplayFast.packedGroup 6 0x9c490c837b0122025a1dfc051174644dc6db437b837a122c138869701722dc40288ba3274a2b6c7078ba709a2172c2978b9d06f60f4c58e83cd077e22da1e9c0b916e22e9c34b8ab9077f27f462a88611fbe44e21bdc05117461d0439d8b1d07ca2e7a138c5cf09e609c465e8ba684e30f4c1388b1d06f602e45b8805117460f3442c87ab0d2e0efc6dc8fdf0fa90efe58e80b900a22e8c39c87410e7e2e745cf8f2725fe4ca21bdc0b916e201445d183cd0f561a5c89b83bf1b7109c605c8b7107a61eac34b827116be1cac9e38a2911720dec5d281d10882136c281c31119690dee05c8b7104e22d7c0a68d01166909c605c87ab0d2e09c45a58e2b10c6288c459850306f6189c3de8b9e86f70f4c1388b4b0d2e1eac05c8b711c56218c51188b30a061ce451488b91272173c1bd905b174a38bc0288ba30e220edc52d86f30dbe06646378b34833311440cc833124ed140e0288ba3017248a45b8437b90b21f741808cb484e301445d188590f561a5c1a68503226e07446dc82710c524f241bd462984ae205c85e92a284e3189c5cf881704e1189e0288ba30a0b1cec1304503a0b60f4e43583d3112644e21e9c86b174e1eac34b80511746217451188b311262e940e8881f0a5e2e7439d83d289e70c3496d44f18bc225ea269c3df069a408a091c12319990f860de85cf002d02e60288ba313ae2c7405c83bf8e8209862978b9c817313c41df8ba513ae227c1308b3509e627fc0028b5f0172134c89d832908c21fbc3af83e100e902e61df8ba5151601445d18261166a275c58e83c701721eac8e894270d2e36e45d344f380a22e8c1308b3513ae3c0458e44f1913e30fc05c84d30c523da435f81cf06f5134e5468b02877f01445d1889f077e30fc5818a6115110efe0288ba30d120efa1e9c9d1173d0b36195825284ff0cc482e4279834e0bd495d40b984c22cd40288ba304f209fc5d282cd01721d6458e84f117421b842698b9f0e7e0f4c4ff800516be277c675878d141a01c4218835517c21c32278c0b90eb22c740288ba309a62e7c39f83d309a62e7c13c80b90eb22c7413f8ba51516227c1308b3509aa01445d189ff140a27f400289cf18aa13942678ba689cb1cfc3d786d509b2371c5248e39034e230a269c0b9113e032e3a487e481732e7426982cd04fe2e940e8889f04f2098459a8c2d163a083c27289ff140a27f465b8005122631545f9879716be2e844ef84f1174e259c3d087a3256a032c285831104fa08d44ef87e519d61d4c5cf823f16960d348d180710f1a1ffc37680b9074d032e0288ba304fe2e946168a8b03a2227c13c8261166a296c0eb81d5039e2c0c00b80cb0fd61034a1485b706da140c036826309de163ca06878d16961ffc403839e89e3227c508942a89cb098459a80510ede2e8a269c05117461d046168b1c87a70744028881f17450b3621c827f174a2a2c0e8889f00a22e8c3f287eb0e7213f48328c8484ff09fc44f84790d1a407c3f5427f913e0f4a038c2bb056a01c400b858f20da09fa13cc279244d09ee255872e84f3139417f84f30916098459a82790d2e4e945d3827b09522d7c3ea83d3174a00149f1427b84f20bfc9d281bd0d6a2e3c5d3869706562c7427284f30916098459a80511746134c13d8b9d059a2e941e9d10510ad0b365458c9f0edd09ee5d38fdf2272218462b862684f313c427986c684c3227c0e88051174609845d393bb169609e458e827b173e1cfc11f881f140a27f44e78bf3059a50941e944eb8c662c0a1e9c879240a1eac9068ba0859b122c2578ebb16bd09ee13c889f04c22e9c9dd8ab50eba1f14409850504f60c8ca1584eb09ca0ddc89783d284f709845d3875d0f8a227c55a88710fd909e655a81f300ea09845d3832b0f7e489a130cab503a201445d18279169609ec40f82cd0656098491342cd956a09e41668b4a84f70f5444f805117461ce413d8b1d0e7e1d045cf8b9d0dbe205c7138dd3155a1d2e259942e84f701445d1832b0e9609ec5cf81f31579208e0288ba30e7e1d045cf8fc317391f663d0836c84f301445d18381007209e4581474b8e7238a239bc0eb23450b76409888b0e6e326416e882e8a0b204c4458a7d0e6e326416ec7d9002d0b363a583d5068a3ac41668823093e0ddc0278885241e01b404382dd0a82489c2b78505285d28d623688fe910b1a1c1ea854503de07c41108b9d0f2e2e841338687100218442d78884859b50d41668b02937703944dd41d183a21a945c089b716e20ea40288ba3012a2c0c1de83d116962c74273c34502130a243438095113e3da435f81cf146a139c2a2824f02120e722a2c1650a8a137a51ac32b0a0e1bc425849b780a22e8c1e683b7079e2c745a58b03068a04fa130c7ab04c1249e36684d9117507460288ba3166a0f0c1e383b107922c74581874b16962dc40e8886d8eda0a723e9c48b25ed1d2e5c086a580a21d2c5d14079844e01e4632462780a22e8c58e86331606189c1d483c7166a247c55b462780a22e8c317881f17021cfc7e18b9e8a5f2e3c0288ba30c6618bc58181ff17010b9e1f787671e210b360288ba304f318cc5c742718b9e095c3e993a1074d053621d840900a22e8c1e184d504e22e9c3ea93c7032a369c7d08ca3029a137426d819b05da11d44db82790a5e1a9213cc051174609c45d384090faa) (q (ReplayFast.packedGroup 6 0x44cc38181610dda193c0af8423004644cc38181610dda193c0ac85cd0b651c0e32780231bba44ca2d9c8670b66096c03646a580320a3a25dc2bb097627e2338c04d0eda008c9d286c70d7e15dc0c485b310da1a52314c0191b3e2de2313c339127a3552310c02300950dbe1b7911a8c27201c501457b828e10622b7c1f12711159e40d82a88a9f11544bc81330c8114be7e180748a2f1c545b745058b621e32279c59f14a216c430c44f1831e1222275c6ef155d1386732806c88673d1c4bf43e58666051c49891ae87a700a4015836a80bb01745b34047808e2f0a099c5830af604ca1dfd0850f261e3c0da85c909250eee1e1905e874b043419b84f0872b16ac4124317848e078c0068d3e8147029c051401187b20d1400891a927510bae1f68703209509b637286df0ffe220408183d9111d084e19b852a83c3128c57741d988be0d1c1be837907d208b20e8c6ed0f1906be038878c82ff1c742ae414d8f563ffa08cca352321012e352804a817328f479340b3a1121544386822106ea2532044c3d9123d01463d085e880972e0402580b916e201445d18a5b01662e7c08c8b4b076e184c5d28a8b029a2e9c71581e113fe27f450488b31902315445c8897138a393459a8ba10f5605fc33086872276212c649843916be0d1c15a911d036a1e44376808882ff02e40258613174a2dc413086c10382137422081e516bd05360258613174a221c35f8d5d0d8e05343e687cb0f7e005c0d781cd0eca2c0c6d58432829b012c44386c70382198454580b916e221e424581af0a420764220845116be2cd41a380e5251a1faa096c1e5210e0ad489d80dd82ca1f3c06e411981662e7c5c08119173a1d7c2a78577025a208c58e804d09f63162096c75f0a9e370c5d086d50ada15540e880511746207c50289cf0e36355c3d58ba7110e504a08cc04b1702184c5d28a8b03a201445d180b9070202cc5cf8b7114b61cec366881f13fe28144fe8a09139e315445c8119025a32143d187a10cc217a435f846b02ea215444382eb174e136424d93c7092213a403f8981125242ac0a6820f04da2cd4575826110b63b1a0a6ccb71902270426386ff0092002c00688d70a2d04b605c805100962e043098ba515162e8c0598b9f0e761b3408c81d1103e27fc4e0838116e2296c21c844108aa114c2288b5f166a1e84145805b130604b437f80490016003446e8516825b0d344b28b0300a22e8c0258613174a02e40e8873b103e282445c89fd18aa28144e786cd15162dc452d820306ee4a4c1be8b1d009e039c09685770ade26ac2aa8ba70e3e0bdc26c826d1142126c710412d8a82152c1b9812282331bcc03a40b39702012c7e180b30c2604649678e2e8233012c5c08613174a1d4c05c80b3102e3f0c1388ba702321ef43738eac823301440968ba281671d4c08c8b810096184c5d2814d01662e9c4438d0c829b014405c804b1702184c5d2848b17462dc45a583b71f862e7458e8271116e2e9c1d289fd18aa393403a87ab154a1b9c88e913a823301445d180b916e22d2c1db8b811f862e745c7871114b6053458e882302fe2e9445b8a0513fa2824545891318aa2fcc45c8271174e38ac70d885f0f4611ac65187ab0f421e5c3f4846d0ec60c4447f8f3d1f9213840e38119042509c6443912a82ff012c309414d809605343098ba4829b02cc5d388870f8a37e4a1540b381722d2c71580b300a202e45d18b71171e296c3198621160604ec59a9309119d02ce05c8b711f862e74028884717460edc5c78a5b077e18cc581813b166a0cc404bc6fb1159012e05c8b7100a22e8c5c780b3174e012c0a68b9f0ea614bc5ce80970c66274c5818b1d1cfa01342e5857714a23594096409781722dc434b80b3174e012c545814d173e14bc3a980511d06025c4fe8c551f42331c5af8b4b069a205c3528b81224a05fc2e593a3002e132c1d383a1281e06dc1388165072909c606c8087080d05fe40b875300a22e8c78f812c829b012c54580b916e202cc5d38e83171e025c138869702fe07844fe8c551f4238646748b5f05f20d340a6826b26860c5c6728b9c862f01445d1869700962a2c05c8b7101662e9c0f089fd18aa33a45c78e1902fe0be40a6873f1f422d7c1388e391742079425a89ff196e32044e081d114b61e843d183bb11422e0422a884b0cc2098459a820f098d09860b287cf09bd07860e880511746141440f417f83a2211c0288ba31c5614141df414d892a26d403f8929029a2cd458e805117462e3c1eb83ad09d505360258a8b03a202e45b8805117462e3c228862f04c21cec40f8c8514121e8445c87a30ce20c5c42a404b974a02e45b88051174602cc5d38b8f04e21a5c3178b811fbe40545af8fa1029a28a459a88b9136e012a059c3d3169602cc59a833100a22e8c05c8b71076e221c9d28b8f04e2505404c8b1d173e08fc39f83e5140a27f44e78bf31c02429c5af83fd20b22e847ef86d5174a07840bf892e87cb01445d193a5110e02645cf9415163a1cfc05c8b7107a648a45a540b380a22e8c05c8b7107a62d2c1db8887274a2e3c04b82711a022e9454580b306f6159a059c6a5170202e435793a516be0d1c1fe8887024a02cc8448f2c86f7282445c89fd17e627fc4a9848d06f50f4e44393a504e248821bdc3390882380475a8415046a4d1a04bc37b05fe) (ReplayFast.packedGroup 6 0x1c6498b2b0cc232748db809b138e0abc704806c8313221ca1582e50076008c0258859076e06244ff8a0506f632044e78a4b16c21b3439d9415162a08fc6b887a31c1a17043dd801313d106261db937724520c8439c87ec82330064443942b00762ed45db8b4f16ea2d8c1db837b282a4dda01ec0190046012c0c487bf110e00f402a8b930bba0ff43ff911d233a081c5da81af17522dd40968b4f176e298c260803b0f461e840f2878f0f1a1fac50087e5083e16642c78293051a1ce4050806d11da48a40b38b3913fe0a2c198872112f500f60c48207110e1efc12d8b75110e081c0968ea3007a4e949158016807b1efc443803d0d2e4d7c439403d803206243df8887025a096c5da8b4f076e2d8c5db84410046012c5c985dd0672298c01d848b24361b2c9c787fd007a189c39a896b12b219ac334811884b71b9c35890d32749062600c8207110e04b40d7802300961c440c4919d279a00ec12d8b5303ea2e5c5bc8b67175a1774366897b0492250c6a5828f1615096e3df888704b61ce43f2425b8f7e06bc0968887040e122c0c4919d279a00ec011804b04b6292c5b48b5d16862d645b085dd076e1b34914846b13fe28144fe897b139e0cec19e87a30f420a2c3f285130eda156458a83851501096e0968887040e122c0c4919d279a0a645a491cb04b64a043308b1b0d7e50549d24299835e04b44438207091606248ce93cd0046012c2ee82990cc2221c35f8d9b27490a6601d871105320ce41678b730d9a25ec4a18629051e194c6068b16859f0ce401d8711076e44545d786cd07e61cd4593828f16190a6601d8b55168a35e46428281041a0a3e3b6936884b700ec5cc8b6f076e445212ac1430515046622084dd1efe0462106c0191a4e2d4c1da8b788313221c35681890d7d01964ff871106621f84032897a83131ab44438207025a3a7c7ef87bf10e61ffc88e913b041a0624363420d8f7e008c2828694840f12e444387bf099d06be44387bf282504b64438254824700648fd40af803244b2038c81507f900ee01d92f5004647f201dc03b22721efc038407386aa2622038c03b227201cc03880af0dda0832057c0af00e200ec039913906aa30649d240af803200ec0258837178201cc05780d50dda02d440280712272081c3c885c709e6487a06ac1af0f1d01c601d913900e21ffc1474071803200ec0258837227201c40398bc1025a487a038c0190f1e00ec03980af0f1a01c415d804b106e44e48bd8b5504b62ebc5e0848b098612bc214801716f616642c783b702460a64400881317322edc39d80d51296282491440d58fea0e2460780ef01aa2c3214cc03b22720a3e43988872271096e00c803b009620dc5e0913900e6096c370878f015e1e3403882b517320a642d7828f10f6420c06e8974851f00ec370828f0f1e0b3c00c803b015e1b843c68073009620dc14c852706aa0c245e04299803200ec37080730f1e0a64214804b106e0a3c0578bc1059e0c2667f8165243d0b3e89c88692389035606a80c28533006401d804b106e0a3c5bd8bc1227201cc12d917b16aa0edc370878f015e1e3403887f510f635ec4008803176e1c34383843104061ce421c89af24522cfc4fe9089044e0dd45f98593164e365c061428f84b600ec89c8073095e481212dc03b00e644e4370820d8f1e081e15d93a4836712544f540c7910e06cc1fe40af80760794039403b804644cc01d80af02c20af4377878f0076008c89980af02c20d540af81590846377432a86ef184a1c2c0368017263e3a9a057c03b0846119201dc25b004644cc1aa803b086a3dac15a85ef2132115a01dc28f004644cc1848833015e031c0119133051e07940119133051e0c2441980af18da0f841aa83ff15ae491c01d8dd9002e06f40dd820c807700649238ad70bde008c4198b4116fa011c21c83550c721fd401d820700da062c06180ef0376005c15d8437091635044a1894b196e28241b19275040622941678ab0840f006401d92470bde008c4198b4116fa011c1aa86390fea0ad481882df05c21e3c2458c0919861b9c370820717722ec494088a5069e4d4414b8299018a100409580c287ff17bc011830910662d04899828f015e0f84023843906aa1fd42788df50bda0ad48188bb1018a1e4424588a50186166c40f80ef23aa27f400b8bf31bb2411401d40af804602ba1f0c023061220cc02383e1015e4a621f0c023051e44cc22f80c686130064147802322660d545e0864d16f60c241e783c3076e2c3459f8b5507c20ffc2f78e068613008c326828f22660c24063c467211211a42ca80c70b6519361478023226611848b18595185e16ca184c28f004644cc1aa83091bb20f842f783ff018636ec20f84bd12e10ffe00c802322660a3c1f08bc102064d6a1f0cc2f0e0a166c8fb4309851e008c899835525de0c2400c8bc11fba487a184c01918da2cfc5e084390fea03140c58f811b76307403680c7083e1ce416f878f0dce0c248f08c0a851f008c899835507c2166c3c38789086e486c00b83ff051d17b601180471bea2d045d888a518390a3e00c8023051e20cc0ae43e1804644cc1f0865f1bba17ba1f0c02322660d541f0919f0b67426432643e1856a40c41868793100a0f8432f425b804644cc2ce85ed0cba4264376825a8847008c899864f0e060584376878d0046))) (q (q (ReplayFast.packedGroup 6 0x12de9ae80ae813309c400384b7166e27dc310887104922ce425b8b370e76026440f89ff167618844f885b31fbe2cb22d9c4091586363a04cc249013213cc56185b2896f2ce404c8249000e12dc43585b310f22cc427dc1ff09f63d8243cc099167e48741248b2f165a001c59d86d50c422104332875b1b66363c39f8b110c6a18a457b486b910e2cb40038b3b0daa18844208099165e2b0c60293af1656310c16f8b310bae4bc465a8b10896f12dc4358b3090eb25e44208bf113e20cf4099811890d70ff43ff8daa896f43b412442dd8c5e2cc204cc2950132275c5884099849212dc43582dd11161cfc59c8099274a464a435d1c125ee0fe225bc249096e470416e8739220e222c99f44b7896e4e948a842dd9656222c1248a4313ae2c4443589ff05ba363c02a84af16722ccc458889a85bb18840038b3b166617744f882dd167121c62ee8b3290d7207c124475b8bae33d481a43b3979a0a4c1d9834e8c27330c4ad453f86664c4a1c8c53f0ad90c8636f861283731d4c1a28231102e0e8c1cf83910dbe1ba40dc92968463205c375825d2841043e5b782cf0e1618cc7e18afd227a013409d85770a96085c89d806d03a6183407184bf0d8206ec9d1810f064208c43ad4217a27a158c0269125064e2a8410b87e901b225849514869800e01d2326c4f31d82193459783c915fa1db4026913d158e17342af8e9926a61c2c14e913b0cfd20de0e9867b0d811d3614e86750cfd1ad633c884c8d2b179c33a865687631cf41d84013906e004a001c335000504663fd811887331d2454243738dda0dca079c1c301e50b263a682c881ab079406a439790820e621c8c391072d09b6371826c8c7318e435a465d8c721a5200ec6390039007e31c801e8be318e42f8459f8c72167a025c65d0095195e32b804a8cb31964025416182c2012a0abc1570095165e2cb804a8cfb19f402546818d02012a0a9c153009505660ac804a82bf057c02545918b22012a355c6ab00951a9e353804a8cf719ec02546798cf2012a33bc677009519d633a804a8b37166c025458d8b1a012a2cec59d009516562ca804a8bdf17bc02545e78bce012a425c8470076212a212c847007634d20efc49703bd0ec600684248007000c454438593920e1208cc7f5023109fe1d8827e907320f44bf428190720a0223bc83b08ed219e443940290c700b4451485b97ae2f3a219c83d08651a6e41e8a1289cf0fa427340f38d3603ca164c75d05910fc63a983f083530f040d44845a4f20922419d385049920be3428d46904731f418446638ec24e021ccc5d70cc50e5e1cb8398819300a406448218ebe20823cac0df1e7d045e2d5811680df1e54037481d907a4be21d6c3d90759206e01588a6903300b444a475b8eb64dc2407c06b269d1f86916825a8ed74854023426d869609b21a9c3530ed5134e25884d28a331d4c28c43058dca0c123e1c75b0f850eae1d58f8285870d1c1614493869a124a3eac3d525d11f3e3e394288f7f1b949f24789902e43d23c3c7c724e10b663a682d8863701ac18d475d87de01e23acc7c510891d4640781888e5f45fc0d0416382c60a4a395c2d3201d1c8637293ac8087001c021470ba57a0b3a381cf49055d1ac683c828c8d0b3aa40234671a77e0d3a32fc62f0611196e40a917c8c9b2cbc1e48afd1d8213cc1d4813d809a04f43264655a54617b2326c257009a1932327c65b009519361a8875b22d64cb474946058cbe012a2d9c5b3165e0f3c57b8ec109e6181431491168c0b2ccc59790af1d8213cc02583cf15ee18145a086298eda4db444386708c0b2cec52c8a23139a013430285551a21181640e8d568b672cbc2d983cf15ee3b0493d804d1cfa2b1c2bb86a70b8a17349a990990cb61b040be806d0a9a01d22f6c75519a2201c8cd45b3967e0a341e18b7a8b3320fc430458f84861812007ce8f001e288200cc0191ec5147e00c8a9a8a0b006454b44f380322f221fcc01907f113c600c91f8891f006424741f5803207d2267c01911bd069600c81a4898300647cb44b9803234da021c0190085119600c920088af00646f544298032281a211c0190d09107e00c914a880f00645364405803238da201c01917a1100600c926a87ff006494143f38032427a132c01904c90f8600c8fd2824f006409343b5803210121bdc019080d0d3e00c8b248613006453542cf80322de2157c01917750a6600c8402852700645a9428d80322f0212dc019172d093600c8b888493006459e420780322c2a0d7c0191031068600c8bb4831300645d6412d8432093208cc6410c8e068487c40c79596147a01ed14f24d9008e00c8bc116d22ebc9bd8b26800f00640d787bf0046012c0968887040e21fc01d803d018e50ac6448119000e2de45ac8b73168a2dbc19c86cd0e7617744bd8943139650543298b17047e1d42003c7bf035e04b4443820710fe00f40638c89023250ac01d8023009606240038b6917322d545d785dd076e1b341f99415164d001e003818980321efc0d7812d110e081c43f803d018e322408c942b0076008c0258b97175a177436694150491001e00c87bf035e04b4443820710fe00f40638c89023221d4401877103122d345a4873b000e27fc317881f24622d1c5e4813f0ca5001e09687bf10fe00f40638b43035e221c43a88010ffe50ac10380231902) (ReplayFast.packedGroup 6 0x13c3af854d28261fbc2b883230b9a005a290c89f06523682246c1670146227c03a80f90e9250dc0e7848d14f201b2246c0a300ea03e4099c749286e12b40e7808d113e3c9c6d2856f0a8e3a141aa81b7086d032e44f80750f56032c00c40a38126015402388a5049a199415780750bae210407c840906120b3c20383b3014600643bb8da50a6a04cc2058ec908aa2854290899502e2181a099c7b310821c7423b869f2771028e20382cf008e19943cf85d710820a4c184848d212e37040d08455144628846d2840b132a25144bc8bf10a6a23bc30380a30266410a049c09304b514fe3b0889f20311236023879f05260c241678407212e370422a8a21081623bc43a409380ea1d8402a8047114a093433282af0f3e175c42080f905260c2434c848d0a7e068436a8557049231947188ca70dc60b3c20380a121e2024c84b833b0a9e28822abc6990bae0c2419881df0c6243c416787d3040d14fe0238699049a19942eb8841052646f412483310c62081c28286410ef643c424592f7080d141612686650f3a1e7c2eb8841135a265479b89310dba03242ab448d80aa011c452824d0cca01d42eb82af10820a4c00c87730eee46f43208249208e26b202ac075110e0154083c7ab2825015607c83fd0ffe221c452807505260abc02a83310492340c2468887095e2fbc22f810712de03ac1a486511c2a504a246c293066209241c5c75f13e64ca202ac05503421b541fe825b049a175c42082930a0a24bc4a189cb126a0b4c167848d0492340c1a783b3047e1c8c311838a891b0ff43ff8293204a42d20a3c631040d03e645280f9028e0b4e6bb93a5054747440574147808e0a8c146812301f207d402e8bd7114a0a4c15782d3091a1d24a1b81470db61b743b9877d0dbe1d2424e853f0ab9155e12688d70c0d14fe1268309144628844ca8953083a10540b688490e0e102c29a851302ff0294303414783260c243fe893112b2288c0a3849d083a10540b6817f08151236169805d0526011c24e82af05460a340fa930703410b4e452887904990a96447834e828f24c4511814685470f6c07c41478ef215720a1c5d70f52199c0a1814712aa26b420e877f0c8d085636e80c8828f175c79b89310dba1df43bd875712ad03e607c84f304920a4c02e82cf091a229412682af028e048c14686f3000a25ac51081990c42175c00289430f3e1bcc21d8293091a0c2470582350eb2068421186d5048609cc29f8935019e085485a4199851a0b3c1498309008e0b4452489390331051e44986b500ba0b3c07c8249087613cc149848d03ea2f5c452824d055e0c242eb82a3028e068436a8505091e0f9429f89310c4e4cac4e58935018a033c4aa80ef048a090c6c18401082a080c16981410ef20a943cc86fb01920a2c38d855709690a960c48761194e1c2440288070dc6030a0a3c2a304d6229412685d700ba0b3c07c8249087613cc149848d03ea2f5c15783090e22219c02382a51d9e09cc498932b144224d44aa8d83082a0b4c7c28799028d0a9602e82cf01f2092421d8293091a07d45eb82af09821df4793841504064e644aa42a3914a09342eb805d059e03e4124843b052612340fa8bd7055e0d3c15182a503423c9c1018d83126a25449a08272854b1b5497842a3869e09342eb805d059e10ec5eb82930312130499d40f981f234040914147882e10540a381430ef20a9414588650d3a12d207cc29300ba0b3c24681f517ae229412682af061203e479381a110261b541a7876118ca34046818ca70e1e201440386e3051a14d422087c90c42221c83f86650bae0a8c24789310d2e26444aa876510e6181c20b8c6911091f2616782af03421b54246804710f6292207cc227069e088411482cf03ea01745eb88a5049a0abc409874915320a3407c834b08821f242f786652652221c3ad87730971204e14982cf091a068421186d525e225142eb8a230c42292402347c9859e089c1d9822104520a4c02e848d03ea2f5c452824d055e0c2436f8a99051a1e7c3ce844101f209c4713804700da059c06d836d11fa096c2ea88df01de03d48c880c30a4219940ab40f9851a369416783b3069e0a4c24683090a22151c3e4806d04b6204c0b385d5008e102c46f80f901f6144c38e82371ad9237e6aa8627128a1dcc511855c91af14d46d24215842a241c42848b18916142c28381d7053122a66f3864e914f1a6412d48a589f6310c09148a19c4e27cc8b7488186f20df411383b48f931b7c3a48e870e0d1d3e1aa801717d6425445045678e9e1f248bb43e785260d3c1d483b907f2081c22f834726020de44408e2687230d3c0d08293047e0064157883b149235b451183a907720fe44e6820708be0d1c6e38caf07ce4c041bc87390aaa0e4406b4317847e47c2120c6d51076354c71e81e904820c5a178c2f10acd228e2088a489143058421b46938d26021a447c7390e92223a44dc9731db122569a68f670add223e6e381a0911702342b7806e910b03146f0487f878a081a43dc41f144521e62ea825a90e307d4879486b8cae495c02545ed8d660fea201c2490752100c1f085ed069d191641d87b10f661ddc3228115828e050c08a457b90761de42bd871c8dd321044bc86e90b061902374c97912f63bdc19f87568b67221c64487cf09890c8637586e9068a0f64081916b0641)) (q (ReplayFast.packedGroup 6 0x2b0c44986790d1e1a3482d804710820b1c02e869909220044124843b0666050c0a883970efa26c44ac84148023004405740d18196093412d85d50cc200541678031055e0c24091818909822b0c33c868f0f321e6c02388410d3205447ef805d09221ba41998341067e288443287790f661ec432289ad136226544ac80d1083215ec12a40d18baa10fc21e83fb103213bc471860701e603420a8c841126226b4321864102821ddc878848b092201741a6903082671c843df837a825f09241148f2681f319dc33d806c814715d42e68ac6802b028c126801501971a240654015802a4ab2065c4fb0245028e2f982a3002b227c01880150246028c44f88570d1e1ae488283290b9e12c428540a39a4a11e200ac75f0062227c1658015014628e400b40a3913e1abc9e49412802b227c36f9437102e0bbc0e781bb18ea132c00a847b0e11005612b801481271d24a1b403786460c1c3f54031806200dc04980a30ebe032c33b867b285a3182065c75f113e03c4a0987ef0602005c35385c90cae4c342f740a3806e03e4018809307b60a3444f8621008e032c14982af04920cc409980a30cee19ec8b1806d0652318439c87490ec206841a7823f116237f2051c293049200c43108047006e024c157883b114a09340519075040e42c449d89cf01e204bca1b81a10daa21e40b9412f8ec20a92078c89f0d5643f2058c6a70d89028e0188621008e0a4c05184a50946122c124803701f2024c1ed828d113e0abc184843908b2102c25a85b70162075c2b5801702be1aac21888090cb102c644f80b1002e14fc0e782990a1102c6191850704a60a62051c0f9006e024c01883db051a04cc14982490662188402380cb055e1e7c41d88a5049a0c24051812f087211646e08d6d0816288c4a289cd1e6e0e2407780b1040e2f7c07881dd0a2502c644f8621008e0a4c15781d714ca0d3c1c8888f286e057c35580b08267227c16683f8825f0cc41ed828d0f3a1e7c31080471076028c1b2812f10f20cc479d412f8db60852051c621008e20ec2048309127624d44ed8c5517e621941c383890d2e03bc051892f0daa06843a4943702be073c058c4ad037d028e2e987f70bb6176432b85790f0a40b40f1899e812700dc01880f9024619e491e403781f200dc7ef8122806f0a4c01b84f30062188420382af008e03e4452824d0de6024c1248331059e20ec184879f0f3a10141688a2b003624e479b80b1019e209a01bc0310c42101c16782af008e20ec07c88a5049a0a4c18483470146048c14680370cc219dc33d908900da08a4793837d06ee068400c80c50752425c0a884550ff6102c2c78d6c806f2294126887901f200c40518123068e04bc01b80c506fa0d2411481f1112904be15780f90062028c146879f024618841a38407008e1024452824d05260c2421c9089026607dc6d2906b0b6a04bc0d080190bde1644983909702c20cec33784370cb2102c652891705ca0aa20fbc621080e011c15785af0a8e07dc0b082210e424c3479382350e72068400c8a1c83ef0d1c31084370096193c40285ef194a08848f24133a112188402382a1084e04bc2d7804b0c9e20142f786ab0d4e08840fb8f9e825f0abc41d8da50b6a068400c85790daa4afc524403781f200c4051828d0246188420382af008e20ec452824d05260c24099866f10a208ec15081f91b4a41ac0d080190bde1b549838a49006e288428889d9025e1e142bc804a83f30abc051828d0c4208ec1a38407050604bc7b38d8901163294454412f868e10b40ac816102be1b9411083491d1207e47cf8377025e1a9c36042838c42011c14983090a221b8c29485270a4a00dc632804b260e0c0c0af81a10e924f6a11dc3470c42101c0238293061210bc037843501160c140b08511006e4c1c0d087491b4a1494990413381f200c40518123068e18840a88133085e01bc21a808b060a07c60ac816100da16442a385b48267054407c80310146048c1a382a102663c9c6d281f1112a05649db8160826700c4310828d080e0b3c1578047107622941268293061204ca0a8c0f90062028c146862102460d1c20382cf055e011c41d88a5049a0a4c184805504520b8c79382a10267068400c86d5260e292484b833b067a288c5108455132a276420586070f0a262c289857f0b49028e33c8ce6806303e401880939fbe0a3202ac2d7063a06d2018c8a5049a175c07c840905260abc18480750f3e199402a804701260d3c051889f091a102c4778521006207540e79437034208fc43a89cb195e15543f7856d065249fa018c2af0526229407c8409049a175c03a879f0cca01540238093069e1234184840b11de148405188410a9e50dc0c9813312f2096c34c86430c82052c3bd80308267244405182af0526229407c8409049a175c03a879f0cca01540238093069e1234184840b11de14842a7943703261c4442889a91182227c3cb884107ce1d0c3f783110266081c01382c923a20a0c124869704760cc42c085050c8104ce44f87ef065250dc088804f05b20d5409984ad22c601b40a884308a9f0abc14984090bae1994023834f0a42227c2ab91630ad6504c49b87dc8a430c243a4888f034221d44e5448d80aa028c049807502ce1234290806d0a9e1d7c2abc89f0fde1f9419193c9002e173c2e68e850ad9153e44f81cf03ae) (ReplayFast.packedGroup 6 0x89433793070ab2102c1a0833f0a2508ee3b0825b1042101465f8657194e20c40ee42258ec2369c5118a21139a00146578249046a31bc7ab8d03194e317a10ac0110d7d07760b08658826731941c540cb8196048a095c011192e048c09588051ef600c400a801102860abc64b828d0f3e1e74099809103e2011c00c883b0ba60684167856f042a05942f7824d0cca096c0ee84b919621a6452c8249087228849a689791b01085610181f1008e0b3c0ed821b04420d3c124840507c2085410fc4fb049908562db86d5061204bc49c89cd06d61c6c064855904b504ce2db809103e2325c146804700320abc41d880503420b3c18487390e121c1c101856f0a5204cc05e8ca1194e088419682490fd2173c27d8e27049a01b40978939182619fc1034133900a1ce4384809103e2011c4048801059e04cc41a81ef04b60a1c63281650bde0e84124824d03ef122c7bb4133900a1ce438385290e1207c4023880910020b3c1d383a309164a1c42f8a21190204cc27d8e27049a07dc2f88ca104421a9c036883706f507de40485ef0182367481a4133900a319410d824902ca17bc8ca824c8257050c01881f1008e0064157883b002a087c449828d0256005c3ee81330ebe0a340f880471012200440287090ade089402e888b23aa0b840fb8214844b20141678da7144200149ab8248826707c40238805091610a442f805d14420014124875f26ad04ae09582ff061a3392095c809100220143af87070a5208943f482fb05fa0e9c1cf80bd026604ac563422590122004183830b074e0e7c05e81330256028a10fc1430062087c3af90092825087e0f887dd282507c6400888722164e6c26294048287005415780cb0076048c14686df0e92095412989f3043e10140f885d302ca17bc126825b0cca050c138804683e3032c091803103e21b7c14c8da483e3032c09182550dbe1d24018801504be023c1468817272e1f140238283049a08940f886aa844b00c400a80110196048c3a482550dbe097c12989f3044a0a3411d808d0ade023c6d28de7050609341a7824907c2080c249865727aa0172141c6df102e46ac46342538196048c27d80cb024600c400a86df0e92095412f82830f8a011c40b8011054620241528729035a094c17786c0854b093401880150196048c36f874904aa097c047828d1ab607c42f742a38062032c09186df0e9209546d2881705322b4c3998d290d510a6640b8525118d0a0e36f874904be0234765931a84bf4a8c7658789276a1fa212ac0cb1e4e048a0f8c1f104b508ee065812304763c9a129c8170e522aa41d3423b8196048c018815100620054065812304b60b8427d824d051a023c046856f042a34a411085b30bde011c0f8c66503e10856047848109120d34214924e83ef0dc41d041518e921b7c076c8170649032e64b8011802203b444987cf01da19e4344824d0d1e0abc06580470cc2005416781a10032229c36a82c7061205447ef805c82a3175c41d849110ca28844bc83970dd103b600880150062048c07680910f8e1b7c3a488430fd2242c19640ed819600540918047002200c400c81510d7a0abc0d086d50196011c00c828d0f3a1e7c00a8123002216dc33082cf00620c2427d875f049a12e4097834d132a07dc33b80f9042a09242028465212e122c24d80ed0476126495d84bf028d08ee41d85b701220b3c184834f06264d0c95d84b50fd2175420585cd019e36bc2b642158cc208a438789e704b614d406285d50c0d07de33084b9049a1d7c023883b0b6e024403385d7126207dc410832d0fd217342ba856d009e15340fcc3d9260107de1468047059e4b4c41d8249080a414c19b833508ca425c50b869f0932276c17884cf0b061e120a8c28d008e024433084fb09720d3412d875f28261fbc2e6815100ce32c49948821080905463af866101f2508c16b82df268615b421a848b0a86058484b86e513e61012097ca151446228a065c0110062221c56187cb2826048a008c0cb002100d63a492ff1e4d004601a8031025e205c0088ac3274a1f14091825f223d00461578031002a0b3c01a869703ee04bc40b824d04b6175433080470c7206f40f8868f002213040a88fdf00ba0ccc25b824883e30abc420824d002a0b3c01881f1051907de33081f6825f00d435b86970cc200541678031025e07de310867901f207dc023412f855e068436a824d04b6175434b8015059e0c2442080d1008e18e400c93c90fca1d7c09181890f321e6c7ef805d09221ba487740d180622b0c9d281230f9a504a01ac031006a011c443881510ed019e03580670cb900d606580d100220a3401d825b049a198400a82cf00620e0415781f10cee03e401a90530706324c124843921220174114842913ce0ddc8709030806b00c400a82cf055e00ec14681f103ee1a8435188590baa28545078995006a017425c8773003209cc09740358baa0c241a684292062057c00b82e5055a12d4249840b05c2422412480cf0c0e14d401a41f7851a2164874805d069a10a4818815f002e0ab418e8493087211943d5801904be0c3a0f8c5d506121a64874805d0852077412481430872115420581f1144225e432181411b1107c617c847682871a6465881430705077634c845120a632c40a1c89b141d0046379824d04b617543308015059e00c41578309108e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc808891d11d510f641e869910ca1eac3b687e4870f019400043019a02224c7ef86e1109e213421e8e1106021a3a1c2c83d18aa2fcc16d8c2919462074a0492af070e13a412187190e2e1c4c548838489031ef4373878f087b224c42685fb109d0b6e62a8bf3103a044e82e876280cb224c0898d0100ca3f7c370884f109a3844347867905b60c0617092eb0f263ef42cf40659a0209d44498c4306020ecc7ef92231a0227fc65b8c4304ea363c8a082b913fa31541e38ca3085a0cfc5168b7f16922e4c2eb806487674ddc40f80af0e72013405187e48603044c68082750ee2310c38887bd0dce1e3c15082c905720ecc4ff8cb706022df40218bb116d62d0450f8b2886030f1c18043b39126207c39c8d0e860327fc4fe8a0912a631545f988b91852328c95e8d8f04ea0c041d981b305da417426d8b2b08762d0a180cb5b18d62cc2164c6e70f7a224c82b87e50eaa2802089c2c91886044c91142c99a0209d2089c43d05923f7c5eb82b91126310c3af94130fde1eac9e48311060230a400b8a290b9e22e438581131b5110f616480359886224c0579413006a4a8c34784c88593310c91188931886340413a92bd059210f44fe848118aa19e47ef88f910b5120641e827513fa315427c830d0d321a7452b8b7f16922e4c2eb849700c910f621e88328593310c6808fdf078e0ae46c78481085a0b24246862f06862e1c3678b82891b1f845c8448991ee1962240cc4308f31d4c44984791a150b264ff89fd12a6315416484cc88f31d4c057804d227a07342bb85611a421b2221fc15f0d56196221ec81f086f18bc27b92dc885b19e464b42c998aa0b241864427876e2d5a20ed15b0e160f347f544138a9a104a20cc83d0d3a16e43204417821a13bc056898d0b4d104e2ca85b487f30edc70043e79bb2005a1e5c6ab002d0f1e41f8fe087874aec4648fa11fc10ece1e183b707650f0e5a48b43107e38621d9c62f16ba472c41f8f28874f0af403941b383661ee20eec5ef03b90e8e248843b06660d8c75589350622315483187e884270cd410943a1977241246694397800e00021c8c3330d661d5c48d90dd07f50e2e2aa8768871317142cf43839cfe2dba1bdc595009609de13b815f26c90b265eb869916de2e545ae8f3908761244139863f05910cfe599869911190c9632683cf202d0c761018e34862712f40df430f8786193209bc0ef039a04da186d3d927890c2e0258f210cb10c1e3fa87fb0c8d0c16261801e81fb165c07e42ff8a8a01b217ecab312020df2133c80102ca07f4127826685f70ecc32982ce85e341d4a1c941685c7097413342d78ff6104c32142cd852621c402e42c99cd6105c5ae42ad88da26ca154c59b0cad0a9e37086ef1ad10a9633b80f922c20ca41fb850e852f1db414b42a3900e1bbc3768dee853316543c9428792a63c2433485e50c7a0fec29582a708390a0e06a8bee84ef07440f2816084eb13cc4eb83f883a316740e8425f8dd636d212ac59b04f5094e35990030a55086e10d825109d508f62cd933d1bba050a11dd0570dce07943c6859b0b3a165413d80170473458c03942158dce1f4410a42258f1a44742ca806c82a7054c32c421f809a1d9c73d8eb71cb508562cd878c828703e42f7812b8b3603f6353865681a3056402540ab8cea179c5e5407d86ae0f1c338403196aa01c45b4401183ae02ba004c07d0daa16fc2dd8d57195e1e1481681e30882124412383cb04ea136a000c0cb043e002400080468013002444380d08003096c01880150022050c0658c97051a17cc0048697055e1e743cf803b0de60684167830900320a0c71c8a2119023b24428800113520d3c3a38d570aaa44f4057400184b606843af86f3059e0e04184823b015615543188000815701741358e3914460b3c5108c811d9224e42ea8ee50f3a1e7c3798381061215b42ba854d009e0444000855903f2092420283e1066a032419b881b06d5000671c8a2119023b2420588e7144626742ea8ee50c5a0004055849b01f900260a182af00620054008812b0196325c0d082cf0702085444380470032089427d824d00760a34023834f0476017412d879d0f3e1bcc0d086d506121d7c11c85550ab2156c2b6812f0a6a150c4ca841f047a29245108c811d92214447180090a560cdc050930d049100262ea81db00120cd40ee866521c508f602e8047051a1e743cf83090932126c20884b5141e102c62a825f14b2076c0ee42398612068401d828d0f3e1e7412d80470506175436a8caf047a08e4129812f083e000424d825504ed094e023830900760a343cf879d050632bc11c85d50d42094c77280ab04ee0002141c9cf139a289453a812e84ef011c24d84990baa0a343cf803b0daa0c2412f840b11ba12d4289845114ea1a842bf8a211b0e17fc495425f808e126c146803b0cde11547648cb108ca285c35089db0cae0bc490142558baa1e743cf800b0156029c129812f096a26544be840b0a7619bc303425394ea1a847d340018f3a1e7c524927d144628845148995139a320445c8caf1d9209d413b8239081633f426d88dd1092029c00086068477096c0d086d5061211042488da71446288451489cd190222e427d824d083e3b241a0833f0816144c9478559195e09d413b84da844b011c12d828d059e0c2427d824d0baa08ec02e84b90922) (q (ReplayFast.packedGroup 6 0xd40668b8300c22e1405f8b8b16620c9400188691719000e01a873b1716294c40f89ff196e1e843d184810ff6068c1458b7f0c66000c414448180761cec40f89fd18aa28144e784d913fe25ec1988337006a00ec5a3873b1716207c4ff8fe5000a2d6c5298797170e28144e789fd18aa428c64087a313321e8465b8b7f015e0f1c2409053190a2db421c82772345120601d8a530cc217a43fc817920ea313c5b68e19021a258a1e3c03b1fca428c64087a30f4200144bc869919c628b414588bb0dae144c28d90ea864b2cc419283c6834700ec22c8c8502f23072066c0cd000e01d407f40cda2d243b4066832500c203fc0d1873b25b90c96187807d04df323c8e841a3a27e00ec40f89ff140a27f445989c1139e315468287a3094a4b7436687a109b2129c317870b1636227c0eb8c2d126e0a3a07fc0350d490336876806101fe09d413781a3229e1cec5838bb914c62d3c066801b13ae2dd20d1c26f15c600ec0d1881f13fe28144fe89c11902273c62a8bf31a0a1e8c2c2940d0c6a249c58340ff95c609bc07f873b27e503fe1c081a3064a275c07f41a38076207c4ff8a0513fa22cc4e08c810fe6273c62a8d050f4616142528635160e2bd436684d90f42428c51d84a7121e2bf41238d4f185901860d1839700c111e601a8293008e0a34184848080c3068c1248189015e1d4c03080010dce1ef425b80350526011c1468309069e0f743858407115d018601a81a3049a096c3a985d5008e0a340578711102e11e43b886e70f7a018478f87890cca1a642b08a7f01be064c6b08405206a1be45074481880e22bc16744798002068e138848d166212045c68b83015e04443a984790dce1ef40d184b7809a15dc241878c834700d401d8b8b1662294c58c8bc70e821dbc29e89ff140a27f44598b5b190232dc4898c5513321e8c3d0896703462d1c72e88cf0ee9068e01a803b17161e8c3de86e716fe294c1c0881700c23a74054869919c628b40f285550ac218b41fd81a30d22028447180d3189d123601a803b0c5e43b4240848d0f7a1a945c88b9b14ae129458d92cf185a058c38585170662114446786010bf2337c49886f71909129601d8741041e1dbc4ff89c1190232dc3f987a30b0a1e84868828b10322502251cb6f119e2d22030c8170f7a1b9c3a98e9d1992158412e80df0bde0182246c0350c5e1c0488c86a489030c3c13a83db00f904f61f1813c88f300d48d3426f806a09ba21ec7bd047510ee01a8a86885b057c078903101f10f763de889f28510f6e3a9889f0656095c3e183dd185a0f2439293da807700ec01ac3db00690fde1fb850a80230044364442b84f6005c0e7850887cb3bfc41243c9839e12cc28643c795fe0f2459843b3855219640af8016831f200c1aa85611a7103fe93786708153175c7344035806a02a407f887d180a23440c78fdf1be236821c3c14b0c9106567838ac112f503fe01a800701fe00020b9c211089a360a07fc035158600d400380ff02e62f5c0548d8f1bd200d404c830f10b2310c70e80af12f6250c0ca828f190e4f2a0cac0350d5a30820b9cfb3006903fe138803481534ecc01a402d96da2e145a380ff182e1d7458c402b805a00a401580831485019632f8a56806b310c01a82cf008e09340328173031212047ef8d01049201741998491078e0684366889304b6107c2ea8a2308560d3c21e842c80cb000401acc432446310c3858065006a02a40ca862f02e634044498c43070e2ccc18783b2870f019401a80a9032a3f7c21683c71a021dc44ff89fd141232dc4a98c551172207416494091e8e13bc48c833f25961244199843b202634ea164d2b316c62ce43b1885f05da39d20cac481006902a60b98d010ee2310c5b68b31061e2e0c0ca8b85017e1cec40f89ff13fa282465b895318aa22e40544195988605cc5c18d0116622db416492cf26fa2d6a0b9c89302e502a67ef83c716b61244199843b1a763e847678acb24c610541b28209015218fc0b58c36819332dc992897a806b00d46219222806b310c385889301921ad401a8fdf070e34042eb862f032a39ac5c9918d17290e1e06480351fbe224c6218b5b170a48e424892c3144628a445988b902d22c646808b310a0639d20b4c3cd1ef903260648c430e1503267ef842d0192310c0b483871bd2175c41e8195144624c43178e6a870f2e0c5c28b3124721cec1878d75258505a67ef842d019201946218169032a288c459862f091a0c061d680ae832b216c34c8b9516ba4a7c5c9416997062e1491c873b2586288c45989d3103e2c641e783ad15fd03fe5eb8b5b166248e42488195258503260328c431a021c2c2168fdf01fe0c047608169251612440648b2c86030e1c1808168870f0ea409e832482d3175c5eb862f16663ce47358b5d08763b3c31a893112d628844aa8e7509ba369c651926305da05a207fcc4316b6124407f430189224b2a064c46f107a1b3c8058741041e22dc4ff879b0f32270465b87f30dfe14dc0648862848b0ea41928ec122d6041432a40ff97062dfc5168a231166274c23c8b1880cb224c0328047080e0e1c07f8173909a0c0433c40ff85263404124833104ea1dc4621824d059e224c0c4848103421b347ef805d078e10ec28f834f085a175c49887fd27a6189c0b983e512aa288c63382450802105421e8de30292) (ReplayFast.packedGroup 6 0xd450488b913fa31545bd826b02f6113c0ba84dd21564bbc24c8921259e11dc5de402b80be00ac09a8bb082a7015c10583151dfa0dac2718337038e23840694135806a00ec5d78a5f0e22000c03a8771026a1ce45c885dd0d3208ec5b9923b02d6054c2d685a91ff210920b5cddb16e62c7c163820b065a0e8c82b8b6082a700ec34c85dd11a61e94671866b13ba283c65889e500f61be209ac035175e01d43de86e714be000c40f88b30f1e08ec5b988cf169a205c131402b80be000c0158685006a2f1459488b713fe32044e08cb7041e08ec041c4c716f900ae02f80030be609f404180750dce00ac3a086f50f7a2c5c51f8b1b0bba1f9c0cb8b12805700ec3d087a30e22207c4ff89fd141222cc4e08c81196e25e40028c551172338c015844306da0a2c49488fd11de04d422882d1103a1264277869d1b7216f40a990ab038e32540a586490bba2c6a0a9c03b041e313c1b189b90ff6192209ac03b0f461e8440f89ff1902338c1fd8981088624a448789fd17e63154502891313822c5c125827f046d020e01a827d00be000c2f98a6f0d622c9c94d8b7b103e008c4ff8a05141210244e08cb712f2244c45c8083014e00d45bd8acb026a4bba041c03b00b216ac2d685a90dfe020c3fb86d30da2410c32388f3014a14aa09ac035102e2dec59386b1058e1e6c5658e0504662ef4245823509d61b9c3de88831cb20992053c0350076207c4fe8c55103a282445c89ff12f232dc4e08a6f02a605ec2278e4f189e0d8c37f80a702d605c43fd8335060e1374321851509321a7409a417b806a00ec40e8a6f104a0a2c38e940708ed054e01a8a6f02f6054a13ec23b000508de01d87a3103e27fc6408ce30f42110c494831907f62604487836d0f2e27f45f98c55140a244c4e0820f049609f44d7940d046e212427786b30d3a1be2125c20f12ce0c6413e824b001a1b4c44c423b913e1d4c7b2818083ef1d4c2bb417b82f205ec1b54153855a19ca02fc05f03ee054a10bc5e70eaa013410b85770a964a920a9c035167e000c03a86e70f7a1e342ca82150bce1d5433a8ddb22f20c9c00b806d0d56054a0fbc1f704760a6c01a8b3703ee08ec9ec805f0eaa2d0459f800300ea1bd43de8b33068618cc6c78af703ca415c0268519002e449454e429b9682207c4fe8c55061908ee01a805f0eaa2cfc089c63b00e9017e01a803b166e2c4445b89fd18aa07dc5958b4114862cfc02f8113165e4f643d18cc710be328c235869700761eac00185e717e6315438880750f2e1e84373828b13ca1ee4172905d1b1e089434083b28227017c59b8b11116e27f40fb8b41006a00ec5f98c5516562cdc59f871100ea1e5c3de823b165a363c24e8f290225017e59b8b11116e27f462a81f71682017c18641f7806a2cfc0fb92cf00e907de01a8b3f00be07dc03a42638ea6251a0fbc7bd0dce065e40b81958ea63ab20c0c75320ea2a0c02792a30a3238a4091c323002d017e01a889f167e017c03a40c98076398a03bc03b0bae0652030c03b124d00fe01a9212800700d401d803f04ea000c0c4806103421b341268249051a0c2403b80c9059e10141f083c1069e081c3b68629009a44f420f828f008e15dc4aa8a150b6e3adc2af85c50eb613c43d190531a42193c157866d028209dc2088400819301dc01f83a900060934124818900c2275c1a783c50192065c10340c98076011c44f83a903421b34107873d078a081c8e881d70d2e096c20f85d5144624bc4df89350dfe180c1b48439030101de01a803f04ea000c0c48061049a0924199835b06b2017403b82cf07c20f041a782070eda013489e828f0aee028c2e2853526a618a402381f7006a06240d086cd051a048c37f8ddd1822050c50b903480ef000c124803f04ea093403089d706660174254889f06ba1fec1d4818903421b341a7873d078a081c61f91d103ae455c284835f22c614d42d880771bba000203bc26300ee3a5c3ff8801274614cc081403f80060e5c030800303120684366824d0536032439e834f13ae00d401d8249051a0b3c202803f06ca3eac49a85f5125d00fe01d86010bf200fa064c03500760a6c001804700c206240d086cd049a092414680c90a6a17dc30185ff12f624bc4e58a0f126a414c1b382cf041e0d3c616838b0395032601a803b05360184001818903421b341268249051a02bc192834f0eda013489e89d70aee155420284830a4a1d6c09180c91a42154c4e5806b0e3645e43d5917303ca17bc1bd432580761b341078f7318ba26fc2fc892e8537000c03081890536092402381f7806a068439e834f0e720cc4149833300ba0934146800113ae0b3c057804d227a0f8c12d828f0146157c2e281e526a61e34081814303ee3b6a14dc249008e0a6c01a8335066e0c2412685370a2622f410989250bfe180c14687a30dfa206422c836b127624e44898a1520a60b3c4eb834f1faa009c08880ae853700d4124824d03421b34192833105261fec14687a30f4202bc1af82cf080a0a6c68386fe853700d402381a10d9a0a341848203041e0d3c3b6804d227a0f8c14d828f0aaa08d42db871f139a129a1afd07513ae19841a78607041e265a192c03b006a0a34300836106be414483742f5878a068e4eb834e819f00ec22c866f019e3eaa066c03b0f6e36fa05fcd571aa6292417a810c8007))) (q (q (ReplayFast.packedGroup 6 0x10fc13b837b02ce05e49b28659044a01b400d86a7100e40c423e8b4e80f7008c59c8b7514c6000c2f98b93007632043d187a119c611b447288f5002627a41fd836d196e11447278797000a25e434c85dd12f60cdc109807b0df60dac31980d280f700ec40f8db913fa01ec62a814b107215f4324404580761cec40f89fd18aa28144e780450896462a022c03b0f461cec36684d90f4222ec2fe8d6e8087275c0134025806a008c5db86cd0e762f1459f802704d6000c40f8a0513fa273c62a80cd0086011401a8b7b0ee21cec40f89ff196e270459f8a6f004a2e6401d86cd0e76207c4fe8c55140a273c26c80cd1c32020a012c0350d9a1cec5378335041200941dd83630dfe05dc1ca408380761cec40f89fd17e628144e789ff0d9a0e9470689630662214c4bd4045806a09ac5db873b0d9a207c4fe8c55178a28144e780cd008600d45db873b103e27f462a80450cea30b45419364808b00d45cc852d14b1010e01a803b176e2f1440f89fd18aa28144e789ff14de49445de81c91b72217c0d3860b131a2e6401d84d909d224344ec8a5904820e92013c131023a010c011914f00064ddc4ff89c1190232dc0228b29041e020c9bb89ff13822ca48a7800516d63414502891309aa05ac5cd803b041e32043d087a319c60db445f89231faa18cc013404580860474098802326ee27fc640914f1382341450488b913fa266462a8a05139e000c0b8804500761b3426c80cd030200ec64087a316362c5c70c9053117612d45648854830332dc64089c1041e3dcc2638535031e2dba022cb751642011482941718076453c9bb89ff138234144fe899918aa28144e78913000a05c436684d903022c5458d817b02d5060601d937713fe453c502891313fa31544e08d0502e21b344e784d9032a00ec4e0820f1ee614d43d08c810f4625e42f9818119c6018414583fb0d3e26144c0886107623be40cf86b30c9106564ff89c1041e3dcc29a914f1a0a27f44cc8c55140a273c0c7c17b030319d42f3861082f700ec36685dd12f60cdc1e3417189aa00142f98b2116c6083c4b3823702d504c608e80430046453c0018d8d167204c40b88b3282e700ec40f89fd18aa1a6c1458455231505c601d8b2d1682207c50289cf13fa315426c90a30f46290c0b88b2f1c3222ec0b3845508d6321424593d90cc219ac1a685e704ee0dec818806c82e327f462a89ff00762cb4521816b145a17744bd81711656211470d833d067604320b8c48b113e0bc48aa416b913e179c33a843f0d7e3da435386bb002d04c6204804300462ce48a78b41103e27fc3d18a09117227f462a87a11902290c00185f3166604c45978eb3243a0cfc2488f8f0bd104c640f89fd16222fcc8108b2b18aa455444f91d105e21a5c2458598823b01d402140a7a3a241d4178913b09620ca43784043806a008c5e2929b164e2cfc8a780030be64ddc4ff8a0513fa28244e08cb71226273c62a88b9014e00ec01a8771176e2c9c94d8f730b561b3426c80cd167e17cc0218b7b023a38645cc411d892a278c3d3844d062a42047458153023a0a12021c035167e2c9c5db929b1ee616ac3b8804316d229bc26a845d06622d54254803517320cc45aa889f05e24d62021c03514de010c1f240a7806a00ec5db89c11ee616ac3668bc509b20334537925103922ef46dc885f1ae23f143cd81a727d6230c1d280a7257500c601d803500622ef2011c271004500c64ff89fd12f609cc198803081ab17745cc4043888a24fa015c0351731008e01a8023178a010c01a8003005619d40118bc50302043a011c02301aa00ac09880030eaa085c09a86ab0d4e005c8bc8074826b19d42f384890d8104c60158023000600d410b935a804703540118035021e2eba011c0d50056008c087c07500bf1b9c3de878f0ea61fa478e90fa804700d45cc803500762dec358881f13fa31545f9805f004627fc001867502624d8c0878b5525de0cc466392a72089043e01a86b1103e27fc4e08b7b00464a6c001834d021d04c63de821503a2415c0f283cb03b9043e01a88170d62043c29a86ff0d964d8c3de8194821f1d4c89281f70c36013c098823101b103564eb802b000619d40c0402b80be00ac06a8bb1021e2dcc5c885dd0d3204d440f8751006a2ebc52f826b0e221d144ea813d120a2d343f884970fce1cac4564135807627f462a843b259e27b2087c02b01aa00d40898bae81ab00d401580d5178a010e021807481ab00ec09a805f02e2207c39c816b0056043c2288003224a17cc03a87970f461e8437d92cf0f7a376c18880d5141e25a449a8ce309c60f4c1b1836b07f60cdc08f8f9c81ab00ec3888c5517e6207406a8a2d0ec609fc5a440d5806a1b9c388848b0572125c24c818f01aa432c0d984310f1a16dc636859e82e304d4015805f13fe27f4459816b000a25e465b8c81000601d43cb92cf02e200a452783ab148d05c601d87550f46338c62a91250e2201d43d092cf088611b44f488f502e21a6425141718076217417c84cd07063b1c03d87b90bba02842de838682d704d401581138eaa044a09ac02b00be275c01d803516f604d437a8b990bba1a647628b55027a4d6209ac03516f61c4440f89ff13fa32dc62a881d02d604d40b88b98826b16b409a417193fa177434c8abf0df105ae01a879b02e62ef49678b54826b) (ReplayFast.packedGroup 6 0x19fa120c84b071628545078335066e24e4828897306f60daa11bc6ed0b3d08462f386750421084e0118000842310fc13b812b07cd08261998005092225ac510859919fa07b445680c90b860bb410782111591049e54190750d7e013c31c85cb154e049a0f1c7c1244d010e01180430001044e2548d7e8087008c02380230006010c0c780cd822608ea021c02303120684366877104b61354124818f00061e8c3d080430d321774066820913ae0d3c10781e3049608cc1c1838b12ee0a4c21c89bd0391078e1a7820f04b6177434c818f06120cc419a8337052612a411b81e304260fec22c845d142a283c49c905112e60dec6274237913e44ec194846107ed082612d85dd031e1e843d181a10d9a0c2433088490cd60fec4eb834f041e078c1098d8b0481078e2888127913e1afc7b48a8320ea3a640ea9365009e2aac6e440cd8bba1a643668249031e0c2402e820906663b8c33583430f6a17f2021c023031e06243d087a30d9a092400185f30cea010c02e8333000a272c51081e9019a275c1a7820f14ba049c4af89350b32078c11b86250e3d078e0c7824900ba111c19983090bd23e1c0b7893512a208dc4fd82f10bbe17840f184a1099d0826124818f061201741ff833312be28545078209048e25442f182cc88d71a7c2cc4391a59e0002164c797055d00ee01d82c885b700ec16d42d780760b5a166c03b0721094e01d82cc80cf00ec1294035806a019a20bc03b082d0a1e01d8286801300ec0044199806a0662232c0350c51117601d8ce2889f00ec3ad444d806a197213fc03b04fd111601d8c32887700ec520441f807631da20ac03b09c9100601a8dd6875f00ec1d743f58076123a1f2c0350e290f4e01d9076865f00d419743c7807642921e2c03b20b90eee01d940c876300ec39a43ab80764bc21d2c03510550e8e01d84d8874300ec398439b806a3db21cac03b28110e2e01d8cde870f00ec70c4383807623121bdc03b11690da601a92ee86cf00ec4554363806a12e21b0c03b26550d7e01a846486bb00ec642435b806a37ca1acc03b18510cfe01a9362867b00ec7d5433b807629c2192c03b083d0c6601a8a2e862b00ec4f6430d807611aa183c03b1a7d0be601d858485ef00d492842f180761002172c03b1b710aae01d82aa858f00d495042ad806a0e6a14dc03b20850a4601d86d6851b00ec764428580761a0a139c03b1e51099601d8a7484c700ec77b42558076328a125c03b1265091e01d8930848300ec3fe4237807624ba119c03b12f5089601d8e8c842f00ec6e242158076331a105c03b10b907b601d885e839300ec32141a7807619020cfc03b0c8d066e01a8bbc832f00ec4304195806a2d520c7c0350519060601a8b7a82f700d45864171806a2e2a098c035176d047e01a8bc4823b00d424340ef8076105206cc0350909035601a8bae80f700d4593403d806a2da2012c7a30fb1008e01a8025175e21a401a8025175e01d401d8025172201ec5d88023000603544cd89ff144200f43a8913d009a0a3c2aa85cb0b8a1a5434c85dd13da18b443680ef0c19035601a8771004a2e4403d8b73175e2ec40118ba9166e000c6408005084a2d843308057103e00f439c8751227a013414780a30abe17140f2878d01b20fd202bc03b190210942d689fd1412315445c8a751c32502427784b5134223ec3d28057210218cc0e340839122047c8d2407b8046020c40f89ff0076009403d8b910bba2ec434c80231752297c001881f1b7227f43da8c55145a275c58f80d5169a1fc470d829112f50356245889f05e21d4203dc02500462cdc001807b0107275c8a7407b806a00ec33a889f175e2ec440f89ff000a2d84021925f11f236e2021c5e704ee010c12a804a8087009c13b91630c9610c415a835500da1674340804a806329a470640278cfa0dea012c025000e01d402180250006008c0138031006a221c5cc8633161a1db4026941501461fb49d283271ab900c601a862101aa001c366873b013200c49364043804a001c03a89d7006a009401180992536010c4ff9376808700d45938007177a135401386cd196e1e6c3cc9377006a2ef4537862113fa00c43fd836308ba11140f685ec804f00d44348bb6804b00d401d8025004e008c00185f3008601ec39d881f13fe27046408cb71a0a1e8c0418b4116fa00148f6842516d61e84330811d0bce09dc2f4843f0cb239749b286a716ae12ec00b411d80761cec40f89ff19021e843d1826b19c6004c1fd890f173600ec39d881f140a273c4ff86cd0bba3f944bd83310426156470682f7048d020e01d873b103e27f462a89ff04d6020c2f38675018e2cbc002879716b22ddc21f82770cb2012c34b86a70b3a218400b835513e9031e01d873b103e27f462a8a05139e03343d087a3141222e408e819b093611ac39380c6823b00ec39d86cd09b20334030807f08aa24a46f28c84810700ec39d881f13fa315450289cf0d9a136406689ff0f421e8c4cc8173165e05ec5b7407b80860094013802300062ce45dc807b12d627fc40f8739010619d45ba872f051e1a9c3a686c1209207048d240838046010c0128bb900f627fc40f87391442009c0018bb917261cbc34c804d051e0e8414e8eb70d1619fa03dc02316722dd453180030be6320400287970f46414c5b18bb30f42198403d85e70bd2)) (q (ReplayFast.packedGroup 6 0xb3c2488a2d04b502e600d82490342011c3af84fb049a084404fc4210001020e9b2840c80ff006c27d80ff003613ec891801b09f6488c00d84fb0ebe002403f84fb0ebe227c05791d1059618e2033c81f06ba28144fe844b139e31548c788ca80cb0014510918f00ca13a2031c1110c6a018a032c9a511d2111c1998fb70c6e233422786d900cd018e002896b06662db45298aff0922020a004c01b001201940c783090492011c031810b017e034412d82cf040e023c0af809f05260d34214903101f203f2031c0650492006c0048063031e0174002896b008e1d247e1825b049a03ec3308631040e02e416783630922071467e40fb9f8609343558047031e04bc10389ef25720b3a031c0650492006c00492a3031e01740028a2112d6250c22380470e921b7c38886f304b605d4149849d25923b9c85b820701f602e416783590332095403181b282eb205c8c2412f831e0014510896b008e02e416784911f42469434b93f080cb006c0048065017e04ba07ec15f0d561d2436f843f0c9e20042f785311c4e13b410d805e81a302fc95187490dbe03f40e380d081fb20043c3820881a34a8c3a486df01fa013c16c8e270186242c036815901a206a432c40fd82ea451c35380fd04a2077205fc10b017e07340af86ab011e1d242b986c106aa19dc07c9031097a01546ed85a10c0a32842f7420990022fac2f741c7921603e202ac2df00a902fe95187490dbe15cc0bc80bf1002389c48580c301f201b441b80d103531a9c2d040bf8dbe1e1c05f4179a27a158c0bac567002d042e1078093039e1aac256815f085a06fc1aa834d0215038e3a48d0a817f1d2436f86130e9d0196004801b00ca2e6c319862f161e038c5c640658012006c0328fc322450196004801b00ca00ac05f81718c6605ea05fc0e301fd01960048065017e006a097c4570035038e64585e70cea18547938c1f01c638fa05fc7491f8601fe968800512d6288438584911e8639d2032c07f00ca03fa05cc89f23a241d435580f92546103203fc06503520824032cfc30035015e3a48a331aa202e2004c01b01a605c4004818f0612092402381a1049a084c167825b0baa077c1498001069a1b8413b823d21be10a400b90310e0a03e42f7843e8013034c91180d32246034c00d821300ae4b7c07f807f0e16002417680bf015d002622889ff140a27f450488b3190227644e78c551172019417c8425072a032446785ad08de1eb43cf8e3911962144205812f088611b439f890d122e24a447f8009038e42aa03fca5316da2dfc5c3807f02d202bc58c80bf8ebe0a3c89e804d0d4e1734777883726a601b203fc45113fe28144fe8a09190232dc4e78c55117210943cf8265072a0e1c2d6807f0bd224a40bc817506ca42ac19a83370e7e02fa02bc0d325be006c0b8821301a603fc3798771047a015c37090df04ee09fc17682910481015e5b68b7f00ae05a4057828f1631090611e80170d560902148c2ed05220b42176c81f0c5e1cfc58d42d19166019438588cf23850a466ec80170d560734082831284ff08f414780ae848309dc4ff88b3190201949798897084a122c33087050bde0eca02bc05713fd084e0698171015e083e44f91d103ae41d435386ab01f20c6c00b402396322e1c39f802282e3034c0ae80d302e209240d0824d00ba0844107801a8423063c0028a2112d6111c1998309059e033c3eb84911b4e032426e82550f6e2272107c15b002905c6069801b0ebe083c108803f807e05c2108d123243a4b44002896b14421c2c2488da7038a136a107c20f01fd056e44f875f084236840e786ab0652056a107c1a92246082600292d08353227c51080af23a241d434b80f904161eac206415b81f21b1206ecb5916c605a458a40d389f6006a066c27f07761c7425a869d0415030e5198a0d1e4d025e20a8af4808705c40028b5a8047207c50289fd139e315420a401b8046006c00380ca8037025c0218739004609240c780030186101400d80cd0351006e184818f0312011c167820900ba006c14940cd80460e42061c023031e033400140978046010c02382490312063c18480c305260cc406982cf080e025a069c023008606840c4873d0345030e0018023008606240d0873d069e275c000818f080a0924023834f01a601740d086cd0422096c2ee869902b6092c06140d3831e0c24223820913ae0b3a021c0430046063c20282cf008e09240c483090006082402e80d301ba0a4c23c834f0eaa006e0008309031e006c0628a2b046a1b9c3de8cc9223a20048c140dd81a6008c02180dd0353017c00040dd80460e44069c02300860b3c02382490312063c18481a10d9a096c0698293080e0cc40ef82d10bbe25144e681e91059034e011804700860c240c7818904920b3c20282090426096c0d086cd00ba000c2f982110d3217740ad80dd069e083c1d087a30f420904335802507f610cc4718a23145224e44e682471172313c0f4833701a606a4277415b80ba011c0c786612276212c1af82b5142a283c3d587b50f6e1e441238c5512e615e419b8291032d037601180030612063c0c48249059e1014104805d04260bb4061c211069a037404784bd1552100430d85410a96167c6ee816502b6030a06ec76d26ca07943f4832701b90bb61258002859b4474270424b8eda0134147829d1d6e) (ReplayFast.packedGroup 6 0x2b9a068c13b0e5d006e00d872e802300445cd84d70022000c5cd80952225004639d881f13fe270468280d101a6000c022807507aa227c152801081bf19bc225884a81a71cec40f89ff1382341402289fd18aa01d42f3867501a6000c03a85e70cea04ac1ea80bd285e0c8c2ca80170d561a52069c48b0962065c34b82a881a32d749588003019f025493240c1893a0ce462a8bf301823a3a066c003170a18d4062c039160d03061e282550181030e0018b5b0c6a00e457d40c184e64aea05fc441103e36cc4fe8a09061a19b462a88b90f463e846d380c9129e136a05ec003113e0f541e4807501734d943f540a78006088c10c913b05fd026650488b913fa31544ff8c8101321104649849109b61374335866915960db414240998006026402284e716e5026600184e716e901fe0b78e1e80fb000c1f482a300fa200c47682890b2a4bf203ec00307d20a8c195880b1bfe0d2c134859d25fa0a5a039c003068a3e5455980871f61018e1ab8002807719a4335828b0eae00ea021c4611ccd00ee48b82aa805f19dc2094029894211aa00ac6330055003e21f812b002d001635184a10b31000e0028003002a003c002801504ea000c12283511d810056001800504ea0f6c338801524de21fc1244015800a09d400183db005e09f2007c4030f7a0002001c01500060924002820707820bd41674003802a09240028275001e0f841a78073002a001413a8249001e0f84001834e801f001413a83a9001e00a40fd801500021d7c83a84fb03ae10840ad8105006a04e47138bfa802b00ec00a91b08077001413a803b1d8201cc002803b1d8209d4001c0030eda0a74345824a80770054599802909f60b72014c003000a09d400dc89f014d0056002807d13ae0c3a007c89f0656001413a92f703ae12c449b922680134d943f4400580120e5c0024009801209c400240098036002427d80fe8013034c05780050c42001c04c800901a600a400a801b001e0ff43ff803a802b1c2c22880a902c61c04198801513fe32044f89035170900ee7138887051e198c35681d30d8d003e01480d3000a221c0048099000e1884007828f0d5a3a7a014c0d30012001404c80070c42006c0388073001f4874385800f13fe037419980158e024b7c36a8169089e2c62007cc81206a010a004c00501a60b4a002c00f02ba0054031800f001200140c78249059e093412d84071eed001600a8063001e0014004803f015e1c4400d86f30052199438581630c5e125c1f28b33065e085c0628179009a04da014c0a916622dfc5b68a53168e00a4198869914561f9c24b8939042a079c7799026802b003c0ae800f015e018c004800f000a006c29f80c3002a03fc0eb889f0152058c3808f6923a2198434b80b90c5e295c599833100fe033c4a18a21007502e60548b3116fe0cc403f8a2114b21eaca14407f92f208cc3bd81a680c7003c057807f00c6001400d87490172205c36f83990ae603b408284bd09964c1205cc6df19a22b4c1f18e17191901fe007807f015d02de163809f945a00aa03fc009001e018c002807f003615cc06f88170e921b7c40585f1016e02f4060870702a207344b081390ad21ccc396838f0f5606fc34b820b02b901fe5108c81008603fc3328eb28087010c598406380360014017800f015d00be44f81d707be038c04784b3020a0f2428481390652062c269811c801f006c7e180058012006c007818f0492011c00282cf080a0004370825b0d32177427d824d0cca32fc8ca87ab141e1e344b98579034d001600780050036034c126825b028e227c8e881d70a7e00bc0db8001095a1d7c382847b0e1e15342a18238805f1d7c04f400f801e002400d84fb224613ec91184fb01fe13ec96f84fb0e1600bc031919519060bb2031cb7f0c66018a017c4fb015201fc8ca8a15015e18bc4a2807314ae00bc5a4407f89f602a452981df168e02bc039c75f051e44f402683e30b9a3bbc9a9806d03a6087a032c17309de16ac2d488f10536181a031cb6d14a62c64228873f02d20d744ff89fd141219a465b8c5511720e5440e815302e500ee066840a80532db452988cf168d003e00d80d1003613ec07f801b09f60014004800f25be12b400d853f039e1d7c44f802905da27fc64090350872142ca0983292792277c039822b0a861c3a014c4fb113e2dfc58c86990e7e504c3d582e4801f13ec96f875f084213ec44f84d50812003c4eb82ed140a27f44e78c55020e29645ca84151635003e26a840909ea008a002c009001e063c124804700ba001451080bf001e011c03f8009039e227c02e818f049200144a183330342023c00d84fb049a096c318820720ea47441478035037606f41a78eed05260f7c09c8509031a0472007c01b01a2003c00d84fb007d003e05c800f001248740148b2f0922006c3af84fb1662199481a92d314361eac45c8a3709b500a605c800f00fe064c00480051442487400d84fb00c600ec01486991f421c2a01dc005144225ac199921d170a2dd4959803b0cca113c6d38783056d00a60028a210666463c7a38475134e18dc3329035067a285450c802900c9003e00d800f01a313ec911400f801e034c891400f80fe006c05c84fb01fe111c19981cf113e2a0c3638661015e1a5c0dd833d001e03140b183df027102e606992d080ff01fc05c805c817f)))) (q (q (ReplayFast.packedGroup 6 0xc60188045805a13ec0574031800600b4017c051007100b643480048053000c07281f11fb225241709182800b001405f80fe80231d84064400580060044034800500522ee45b58b7d088200b45ab82b906724a045948cfb177e1b542278b8d122a2c3c2228b9a805b2df427d8b8d0cca36cc39c873f01922ca2014c01100d2001401782b900522d8c5ba8b4f08820ce427d8b850cca40d422792d3141e254416d8783044900a6034802f05720044002802d00fe011422080310052207c0608a0f12d240d46498a53168e2e1c9198acb0cd60ce45108287260d00c6001807f08821bcc3b88cfb006205a45898b19067240d41c28a0e808b00140348011005e0ae4016807f008a09ac061407f80062d645a28b6d0672175c9409307162e33ec5bb402d800601a401782b90022001403f802d03d600a440f87390182283c649866123564c3426f402d800601fc002802d01562454933407f800601a401782b9000a2d645a2833925022c5c48a80679f9a2bf2017c005005e13ec96f402f802201a4002802f017e019c03f8029103e05a439c80c904b22c6433292d28193000c1138f5714ee02ba03fc003000a01a4008802f017e019c5ad8045044e3d5c3b08a772449019e0018b59149e2ddc5b6835b00ce1cfc58b875d23bd00a624889ff13fa282403f8c8118aa22e46498f47149200a48c78acb0b5a4cc2055c01100d2292c5b280dd162a281439f89cf0f3e1e743d78172805f000c0088069000a1bcc3b88cfb005a00bc022803102d201de1768b188063124422089ff141201fc64088b9206a324c5298030808b00440348a4b16b6037458a86650bae27fc4fe88b30e7e0d744c98c5508a611547a3881d072a05cc23a8a930b5623d40bf814a805f2d645278b6d162e0d6c2eb873f06ba207c224844b13fe27f445988d318aa2a4c7a38029231e0524207807709d100b60f58004802302ac91180ab25be000c0348045057202ac0028011005e1cfc06089fd015e1c04061875d05da00b2017c02f0023000c02281af015601a40028cfb018a1eac1ac8a23128a22cc1768010818b000c37081d10696202c2f782211ef5030e0018b5b162a18d41738afa818331545f983591492490c38992e507f22d42022c0ab25be011439f80ab201a02c61808002808b0014004802f903e27f462a8a05139e01a400286f30162011442d861f1aad0026001875f0dc200bc6e185d10e12150c036822101b617bc0a18795002e3c7400440b180d20014379881f140a27f44e78c5510b6011436a8d5314920e8c13c4045a53a2d945bb8a67008902ae0558004802b00540bd40698006001405f80b100a7000c1ea81f30ebe014402780c100d211cc029942f0a8612c42af85708183000c0f98051009e1d7c44f8909282636842a683230ae2370c7d440bf89f6001205bc003113e0d141ea8eb11212154434385a320d618642da83ed010e162c38684b106ea142428381cf024502c601c80ae8133000c44f83d500d2075433d942f016212c2028c00307aa1d7c1a2826d114100465c2927308c500160088005026200f408f80d503021cec40f89fd18aa3e846d380b70d2e1eac17b80ff0006179c33a86950b3a1654926861512023cc40434005800a2e6c26b8005176200445dc873b103e27fc4e08b6b16fa36cc4fe8bf30cc2014203ec0030136006c09086ef11b22f6456387df063101460018bb90e761b345cd8633161e04ec0728e030c360c748204005800600440028ba916e62d845c88a5f251601148a7862f0ea204ec5c14045903e36cc4fe8a0900fe315445c8a4900632b2c2d688d2800b00440028a6316c62dd49598b930062453c57380d1000500c640f8db3017e27f403f8c550f4628b4028400580221b3439d881f13fe28144fe8a09138232044e78c55117234143d190a3074600c4968804500fa001403080df00fe2db2018c00300221cec40f89fd18aa1b3450289cf0746428c4ff89c10f46341450488b9006201142f3807d000a0184225835d0cc2026c6cf807f89220c3203ecb6f0882124406483c28063000c008873b103e27f462a8a05139e428c4ff89c10f4634143d08b5d16b20e1c0b980610bce11541ae866101364992008c011026200f408f80d500561b3439d8031032a0ce440f89ff13fa45341194031802203fc001801101aa04c439d86cd0056047c01e881f13fe27f44bc8c550062177434c8a2d14b208cc17b84e705ae227c33081268063000c008802b0bce19d404d81708023000c0088031172218cc01c8b048063004403f8bb914e62e6c5b58b570d9a1cec19c881f0c5e27fc4fe833b171a32044a9823317e62ca43d185d30bc217742ef8031048620a4295891b0f2e01d43d0807d051610e4425816f055501fe00880c1019a01fc06080110e76207c4ff89c11a0a0114061407f8182004406680c100221b3439d881f13fe28144fe89c11902254c4e78c551a0a1e8c1d180c30132001445d844b01be212c03f8b468183000c00880c1172618cc06240c18006030439d881f13fe27046828045019e2d72060c0030bce19d400881af00ea37fc00d409981822d2200dc261000500460088b910c56000c0088b6100360264273914e81332ec45c8869914be207c17280990f5647d444f840d2276049a00dc0030022179c33a809b0ea100460088b930036) (q (ReplayFast.packedGroup 6 0x2a601680050152107400180a9000a00b43298345008a0ea40728fd9129228c410e8abb0736036432d8187274a1b02054c005005a02a407180de815311940224099970a1cec5c1402d808a001404c802d052a3aba016c003005a00e204cc53f000a09bc04c804510d202a2071c8690089026604c80af005b00b4022409181222db205fcb1907a22bfa058c0030d0e3f0c555801b0bd63a6411085012199029e13780ae8133000c002834507520422022c0050132029c02282b90162194c10680df0eaa03ec001813f01ca07f404d88030696460c30b8661125a149421c93bd153d02de00181d7285e01b463480e10271026600180a7000a0264022889f06561d543f740a9832a0ef40bd40a7808a00141d480a7017e2a5405480030e924c3419080ed0ae6073408280d7027102a600280a7008a02fc54a800306420d1440b83a90ea603b411881cd020a04e406b85611e3e0e92053c0a7015e014402240a7808a00141ed80b701520e92022c005008a029c15c80e3000a03ee0b183b70e15038e00180df01620834329813f03fa2454072834b0136460c30b8661125a10e45519097230e1c0a06fc181076e0652058c42716f9029e02280050752029c54a8089083902461e68b188113000c1a280e512923f640448a31055a0b841cd81ef230601b440085e703a60e7c36080911c1d029e0018045000a029c0c083cf075a05ea053c0a7016103761d68002814f000c1a28045000a04fc16280dd014e1cec58283cf16e5029e0018005008a0d1409f80dd000600141d482c504ce0d1409f875101a2036c053876d024219841bb832708720a5c3f492d5046a1eac53d40dd960e0f3c5ba40db8006099c06882610242029c1278327052d03360c083cd00f5014e2738002808b014c002804502f60f444eb807a808b0114029c003000a275c04c800513ae014c02783a9015e0086001802122761a1c238942f2412127c258821d0c1e0c7c04340218006227c35f801b00423a645559161241e127a029c00300a602544eb922320ea00bc0eb889f0d8e1a5c0028003012a00d4330889f0752075c8e68345074a030c2d880cd0a1212cc9b290610f21033621c8d870f5645ca061c003012a00d41a29161285e113415384b101c24bac28e837e80a7000c4eb800500a6026601c8eae80a700141d4805301b602f400bc003019a02641a2889f06460ca406180f900da1b0c07884fd002e16349d5864e81b7000c33a85e70036184430a854b241d0336001889f03ae473406186c50cee03e48b0832905d1030e35383ca8157000c2ca92fd10d64972034c75f1c6500f63e087e8800b0014138803c8057000c01580ff0c6625240bd403d80d200f40028fc301fd00f6034803f018601a408f80db058e00f40028079032a0ce40158343067e02ac02f40c380d203fc06d800500f2030c06640db80d200fc03f800481a3271c001404180060f5402084b30a11010600188170e921b7c38391610a8e13fc3e38041254502a600183d5068a3ac43de889f012a02a495b840d1f620afc03680870b261e42064d1bd000502a640b82e280d3001413880c9015e001403480d100be1d4c05480750183000c36f89f28153000c002806901a2017c06480c105721d4c03a86df1c4e3694793857300da088406d80a901ba198438581630e024b44220833919262854507824712a21df407740dd8006074c06b86c101220cb43f492a321fe053c09c837103210246048808d0c71036e07c85ef02ae0c2a068c003000a46f4068807481a7000c3a983ef009a44f487b85190ac211fc06b896081a3032400280af00061d4c6ed832722f20fbc02690f7057e28ca067c003227626ec03640c9800a01a4064805f0a5d03360018753224a0d2c2f38675138e006c04d8121043a04d41f986ab05be33ba064c0051f8602ac03a40c380061d4c892834b027e179c09a89c70d56048495193528157000c3a9912506961ef405580030dce0d2c128825f04322004092820105664932060c00500f202bc0018005068a205c3a9832107b203b411881cd020a04e406b85610ae6268a03cc003017e0d1440b875300f2013c0fb85750a32030489d86090c1e4a3440587250fd103060018345102e1d4c00d86eb04ba2fac0d68aa90d820bbc26540bf8006095c1eb81b88157006c043913b251a376a03cc0031f860d143a9813d00f101a6001800500d200e4057807f93ae08ea034c00500d2000c1ea86df02a2389c3a5407981ca0f641188a3080d301d40018753068a0f5411888170dce3c7c3c380ed0ac2010602087d480a3000c1a2832107e100b60018101045d00a640a8050800b00b400a802d026201e403d806903020014003819b0daa00f43108029032a0eac2ee802a805300a407f4079805a005400183ef00f2001400183ef110e1db489e804d282a15dc292829f274a3574a224069805a0054022c003012a03fa016c02d008900c60018345044e0b146378f57261e0f5c56782ad03163b6c03684c5064e4dca016c003005a00c43ae84fb25be1cfc806403180620112028c00307b20d147ec894901ca08841cd853902ca18642a481028063000c018802d000a001c310875d110e13ec028806916c62dd45c28665050101a6002862101521c043858163245227fc4f891cb06724ac2028c00304da04ca017c02f0005) (ReplayFast.packedGroup 6 0x26409c84ad074d031e00280a502d6227c093913b0652010c0f1827a817b0264089851d027500a60148067802602ba01cc32b03c610aa018c4ab0576053a014c075000e01d40098005022e00a41d48039017a0832014c03104d6004c40f89ff13fa270462a8d050072057c09e80672482031c014415f80261cba09ec0750267001408b8059017b44ec06d40678026019a01cc075000a045c1958155027a055c0af80bd035d00c603a8039000900a65c886990629004e0098005110e0ff43ff8029026600c2001c2a7000505d644a800282e741ac00141338266000a0b8c2a5000505b617e800282d30a0c00141638546000a0b0c881000504b6096800282bf0dbc001415d99f6000a0acc2eb000502ce059800282af076400140e981d2000a04ac09500050556408800282a724240014151925a000a0a7c96f0005052624f800282872084001413f858a000a04ec13f0005018e031809c827b0814001413ba19a000a09cc2c3000504de2e88002826b07f4001412f87da000a094c373000504964a48002824750bc001411f98f2000a043c0870005035e06b8002823b0d2c001411ba69a000a08ccd630005045e0c18002821719440014109a48a000a04dc09b0005041e1f980028207454c0014101a112000a07fd08b000503f6986800281f7018c46d40f99d62000a076cdff0005039e518800281cb38c400140e39b12000a070c3d50005037e0738002819f039400140cd868a000a060c377000502a61be8002814b0d1c001409f88ce000a04cc45f00050246114800280f708840014077844e000a037c219000501861f4800280b30f5c001405587b2000a025c3ef000500fe1f5800280630014009803f006203fa01fc00307fa2004443834701ca460c328928d10de1faa018c8690027004c01881ff007d01165058b6c8063004c0ff922300060014014801300b2011401881ff0eba1bcc02a804a80b3000c3af875d0dbe03042b98e27211201b4070834902aa01643de8dca80b3000c36f8e2721121d7c06080651b95015601486530222459402a80610c5e01641768b9280cb000c37090df0ba24c6a02cc0630cca175c002840913fe27f44598993190225e462a89e1206a0a3440e82d500b101868b2849720921cfc589405596321cfc5c2404b80060114009875d00520014018865303fe1bcc40f89ff13fa320462a882300aa40d402581630e160b5424b881d00be09541b3870080ab2db45a3878116fd012e031881f13fa31544ff89791902264c45980290222001420485d70cca278481a82d500962074146805500b309541b388d3152616ac2d48607053602947744055903e27fc640828d13fa315440e903505aa175c332899313c225e40028409093241247a380648097018c4ff8c81206a0b542eb8665132627844fe8c5512f222cc0028409168a2dd403783af03c23d1c02c869f09de257422d4045802607fc911800300aa001400980450eba00a401886530ebe07fc02592df0e7e01da022c75f0dbe0304022800f81f2003a02ac003000a004c3ae80290062194c3af81ff103e012e0018a09117227f462a80050052194c1a381630e16125c0f687ab0fd20c4402a84db08721f6a022c0030ebe389c4f9908900da056407083491b9500c6001826d1c4e07e2009c01301fe00a400980d50062033403d88b713fa315408f8005008a01441b4809e8057000c33a85e70135004e0188029000a1024015804b002601845398bb10ed62df45c689ff140a175c332862f190225e44e787a3051a043c3d08025177220bc23689870d9a23d41e382330a360462030c029021e0182037c06305aa00142048b6d16ea2d143c585d703c23d1c1d7817702da1a7c303819f022e13ba009c003006200a40258653005600140728091229e4ddc03789ff140a29cc5d88b2916fa2d5c5dc89c11902244c4e786cd0f4635c441780130b8227a404c86870f2e279c3dd82030235026600180e51376186c4f3853517b502460188029021d01be0018653000a0d1c9bb89fd18aa024489d868b0d0e01d423382b5085e06d4037843501163ae400f859e8123001400d8fd10d3210ea025c02b006200140258051244601860148091229e107438592df10464ddc1ae8455140a27f416a89cf18aa20740308c2a8123453c332835b0cd2294c58c8b8301222e143d183a102e501460018fd912920b8423480ce8057000c002807504ee003c33b80f921120ad49a6400f80060d1c13b802b001d012e0018753102e0c8407684bd26b9011600180e50bce026c30b86810cfa150403689e7043a05844074031800600141a3813f0062488c0018005068e04fc3b6804d0aee44f42928d2100061db40268577227a149406983ad000a0d1c09f802901f61c2c74c81630146207c36084970fd228240e083111f1100e60018347030609dc01580f9001f17bc025800f0b2a2032018c00301a600141a3813f005f10dc04c402b800609dc015402d800608641a9402b857a3dac3778299211100a601780290006001422f802b007100a6001800504de0fac22f8347007212a402880750086277c11682a706f223b452a8128800b0014022802d00522a5410680a90ec200c206cc693000502a60718029005a00140c083cf02f500a606c8005005a1074002802d01b2194c05480450b6600a206cc0030eba))) (q (q (ReplayFast.packedGroup 6 0xd3c00180150312008412685e70cea04ac56380d117b21f8c03e401f800a001c00c834f00ba000c1678189008e044400f805504b602241268f4d0043001c008800504b617540d086cd008e1e8416783a100ba00543b8802106c643a464987b50d46285450b8a0f092a0c941e9898f0682043426785890a6e148a010c005000e00440d080470f42096c1d087a30cde0db401086a30d4213ba010c011000e00140d0873d0d9a011c3d087a30cde0a2c4c5825b0baa00543b88fa1144628842ff89c3139a0c947b981e9068200cc2c48fb8803f001c00282cf03420d3c1d0849108820a4c17d84230176250c4a287b512a625b44818e1e803300640578005000e004400c824d008e000c167805d092211040d081890d9a096c2ea80dd03ea0fd40d28325141e1a8c350895514460a340778359004a0bcc2774019800e001400182cf00ba011c00f825b0bba1a6487481a50cc2006200fc0150bce19d400d80ed035e006602c80da8027033c09a809d0136460c08e861715460542001c0050312011c0d08013113e0084011834f0e7a007c126825b0d32000c1578019028e00141a78099007e075c07485090526122c84d8dc6800702bc0188099014a227c01f8c3f23a210ac01a85cf0b8e000c3c6401f800a004c0108023003e06bc00080a5113e049c559913b0226020a011c00500720002010c005000e004400981a103121b34023805d0042093433285d713ae096c34c8015015e008c0fa8253064a1ed43db89ad0f461e8408a82628047227c61f803501c2033401193650f82358408284b3016e1ffc1ce85b1148a1e4a011c89f01c2075c8e680c30b6245ca010c00500ba004c0d081890d9a011c04a820704b617744eb834f003e0a4c0fa849d07720ec200fc095009e03840104017800a0b240034013800a00740028013049a227c0d081890d9a011c02e8017052607d424e801f069e1cf411f825b0baa107c1b0801907520ee40b89075040d007e00980a6802f0014009800101c2227c0b880f1002e02e2009c0050026007600780008027001412d8095040e19d444f804703420174009829303ea007415788f92492288c4a283170345007600981af0cea179c076801a8027001400080e100a619d42f3807302561ffc25880130245005600280008027179c33e80aa802300141844007831e001600a80070026115c03a8013015e001c0218004800f004c00380ae80171b8c034400789f60044005802f000d004600380d50e7604c2005c86900ea002c003914f000a029408b8011035e2acc89d801b0dde0af409681b502021e3c2a587c10aca072a008c0070266453a005c007229e0014052811902aa01840b280f90241001e009800b08ae019c00380110016004c00280a500e200744028159025e058430c8687020100760028011009201c400380130c42002c052802302c2007c06f807700d6130c06c801d056200da035c049000e001400880710016004c011801f00ee02940b080df085e456406c8ffd006f01b42a881728047040434380b2803f0014005801100e2004c1da806b0c4202940b0810701be01ec00f8175060a02d200fc621014a10bc21882c1016a023400f4007800a0044257814f023e026400980a5000e008c07580a91aee15ba011c0111112001c00284af029e047c310800b004605f40d5801d003e00dc16080870215008e04c80a50a1615ac1948e490ade02a406f8be280230244011800b012e002c0098a950022083204bc013000a03940518eae8123008c005801301222a5409f820c8123008c1d4800b0026001405280e501f2013c75780b102a5008e005801308ae008a022c0c90dbe28cc3a487bd0606370c21e878d010239bc5f083888047004c8f38023103e27f462a8a05139e27fc4ec800b00260014052809701222e145c68a5316da2dfc91c920b170e01141ca8d531aae09941c38a59251e1d7c0a182350aaa12540278b190ae2263c0c28543060e028415086e500f60802048c4fb001501ae035809101fd01165c680452465025e033804983d6002a011c81f0016001426a80e50046012431a80968147001404c80130e6e0522024c0490015008e0058013000a039402784d50092311c011409793fa315450289cf002600142048b0f160e025c5844049802602bc00280e5018d003e007809f009100e644f80310132018401c4049814a09dc20d800e8017002c00ac0130029002e03a8013015e001400580438dce1ef488e913b0053079400d40278dce1ef488e816903ca09ec0ab80df0599002e434800b00e9008e0098005081202fc5c680231709002e00980af000a004c014804f0086002c05e86610091002e00280430052009c0098a9526ee27fc4e08979009e0294005835d0872012489d82b5077e124c21a86cb100a1bb4377816302521f040a080b504061e4430b85790a6a067c37f943c80170e0400280430052009c0098a9526ee057c4ff89c11a0a002a024c01b03ca4d940d880a2801719ac3348661138217cc009800508121d4400d86cd03b61e8c1fd89810d6608cc07d800b00921bfc10181e5029a13aa013c0a50bce009c13b8101023610c428e810701820e4c0b640bd8052004c1da8a95000a02941ae843902c642140da851d020d010e0148005017a02940d78ab302264d940f2808701ce055c8f980428227) (ReplayFast.packedGroup 5 0x8d42aa80810f7a0b22005c007000a002c0c4800f059100460038005001606240018797004e0aba005c005000e00440238009040e06242f9805d00160b3c2208491001a0a4c12d8d4b12862514640895314461e8c6498e1f145a1e840b785e8801b01e4001400b80fe000a004c005072e001400080090056025400187bd003d00260028007002200ac04a8047059e062402e84410922002414981f504b61a641a1878121d21b3c36886d314421e8c4a9803a8013002404a80550111002600280130001000e0028397000a011c0018009001a005c126800b04b6000400280070022057437087710d320b3c33285d70de61d7c713813700ca01b43d58167197e29642298a2111a625e42d481a6801b00140038009008e017400b824d0cca002c16788a721d1002e00280010006005c370875f1c4e002c09b811d020602ba004c005003a0014001804700ba0034167801502ba0d3c00c87ab1b4e288c4a280090845006600a8003018a00240d74017800a000c0f58000801b0014000815b000700140038011008e06840c486cd00060b3c00c840904b6008c2ee86990036093433280170ee200a41a7873d0f460e843d08021001a288c510899d190225e41468263034e009402d84ef131e06742c385590c5900360038011000a199412d86990bba068410a8387145a10cc2748411131a2854507832512e6098c0d380ad0b0e003407d4029800e00440028003059e006c0c4825b008e008c34c824d0cca005c0d0801908121b343b68029197e296421c845308aa288c51087a108da0c944bc917911ea098c0a080ad01c6052c0c980af01ba1342014c01b0f5602bc002825b008e008c34c81890eda000c16780170032029402580dd051e44f40268293080e023c722852503ca0854042803d01ae28a40e08311021222e430e401b800a008c00c800303420004008800504b6011c34c85dd08120b3c0c486cd0ee2006c1a7873d074200a452c80bb144628845138293139a091c4bc8fc5251e1c6c0f48063082e01440a280f70936081c0e188d48053001412d80470d3217743d580290cc244ec04f82b5023633ac0a0848b039241c4516401f819e00b489d8687013e447415a810b024a007a016cea10135006e002825b014a011c08b809d2276081c0148a591446251400d802d00de13ac149820d080e08d452640298f5600a2011c005003a0062010cf470f6a288c51089cd12f2106438d401f8f22022c11b4019800a001c0088003059e06840c486cd008e01742488019069e1cf43d183a1003e081c12d80210d3228b48748a2314521e8433589cd01e60db40f484ee8043001400c801f009e)) (q (ReplayFast.packedGroup 2 0x57402f4009800a002c00480008017227c00180070e9203f404981cf008100260038003008a015a003c0070012000c057800b000a000c1ee80ca8017034c087400980063f0c0028397000e001400482070312000c0238011059e002c0068293041a101c12d86990bba03d43c08a23128a26743a9838d0c5a) (ReplayFast.packedGroup 0 0xa000400480070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458539 : (runProg 6 (evenMask 217) (s2458539,get4 s2458539 0) p2458539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h100 h107 h112 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458539 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2937 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z840,Z3860,Z840,Z840⟩,Z1424,(R u44 Z2130 44)⟩,⟨⟨(R u71 Z301 71),(R u120 Z3295 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z975,Z3945,Z975,Z975⟩,Z1529,Z2362⟩,⟨⟨Z501,Z3477,Z501,Z501⟩,⟨(R u71 Z1146 71),(R Z4022 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1629,Z2570⟩,⟨⟨(R u70 Z667 70),Z3635,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1322,Z4114,Z1322,Z1322⟩,Z1866,Z2712⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3083,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z3882,Z880,Z880⟩,Z1457,(R u44 Z2177 44)⟩,⟨⟨Z368,Z3317,Z368,Z368⟩,⟨Z1004,Z3965,Z1004,Z1004⟩,Z1550,Z2399⟩,⟨⟨(R u44 Z543 44),Z3545,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u120 Z1196 120),Z4042,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u1 Z1659 1),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3722,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1371,Z4135,Z1371,Z1371⟩,(R Z1901 u69 69),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3122 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z3906,Z911,Z911⟩,Z1485,Z2297⟩,⟨⟨(R u65 Z412 65),Z3353,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1053 u69 69),Z3983,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1575,(R u112 (R (R Z2483 u104 104) u108 108) 112)⟩,⟨⟨Z580,Z3572,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4062,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1721 100),Z2662⟩,⟨⟨Z739,Z3776,Z739,Z739⟩,⟨Z1387,Z4165,Z1387,Z1387⟩,(R u7 Z1977 7),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3234 u59 59) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z945,Z3926,Z945,Z945⟩,Z1509,Z2329⟩,⟨⟨Z459,Z3413,Z459,Z459⟩,⟨(R u70 Z1100 70),Z4003,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1612 u64 64),(R u121 Z2519 121)⟩,⟨⟨Z625,Z3606,Z625,Z625⟩,⟨Z1277,Z4083,Z1277,Z1277⟩,(R u100 Z1775 100),(R u120 Z2686 120)⟩,⟨⟨(R u1 Z802 1),Z3816,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1408,(R u57 Z2080 57),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2944 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3864,Z854,Z854⟩,Z1428,Z2148⟩,⟨⟨(R u71 Z309 71),(R u120 Z3299 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z983,Z3949,Z983,Z983⟩,Z1533,(R u112 Z2367 112)⟩,⟨⟨(R Z522 u107 107),Z3495,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u71 Z1153 71),Z4027,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1636,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3645,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1345 u59 59),Z4120,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1876 u5 5),Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3100 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z3886,Z889,Z889⟩,Z1465,Z2185⟩,⟨⟨(R u1 Z377 1),Z3321,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1025 u5 5),Z3969,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1561,(R u112 Z2411 112)⟩,⟨⟨Z556,Z3550,Z556,Z556⟩,⟨(R u120 Z1204 120),Z4047,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u65 Z1675 65),Z2639⟩,⟨⟨Z709,Z3733,Z709,Z709⟩,⟨Z1375,Z4147,Z1375,Z1375⟩,(R u54 (R u6 Z1915 6) 54),(R (R u54 Z2779 54) u56 56)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u54 Z3178 54),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z921,Z3910,Z921,Z921⟩,Z1490,Z2302⟩,⟨⟨Z431,Z3376,Z431,Z431⟩,⟨(R u6 Z1063 6),Z3987,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1581,(R u112 (R (R Z2487 u104 104) u108 108) 112)⟩,⟨⟨Z599,Z3578,Z599,Z599⟩,⟨(R u121 Z1251 121),(R Z4067 u107 107),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1727,(R u120 Z2674 120)⟩,⟨⟨Z768,Z3784,Z768,Z768⟩,Z1391,(R u71 Z2000 71),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3244,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z950,Z3930,Z950,Z950⟩,Z1513,Z2337⟩,⟨⟨Z468,Z3425,Z468,Z468⟩,⟨(R u7 Z1116 7),Z4009,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1617,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z635 6),Z3614,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z4088,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u100 Z1829 100),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u1 Z809 1),Z3824,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1412,(R u121 Z2098 121),(R u120 (R (R Z2908 u104 104) u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3029 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z3874,Z863,Z863⟩,Z1439,(R (R Z2164 u108 108) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3303,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z994,Z3953,Z994,Z994⟩,Z1538,Z2372⟩,⟨⟨Z527,Z3509,Z527,Z527⟩,⟨Z1163,Z4032,Z1163,Z1163⟩,Z1640,Z2594⟩,⟨⟨Z682,Z3707,Z682,Z682⟩,⟨Z1354,(R Z4125 u107 107),Z1354,Z1354⟩,Z1883,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3104 u108 108) u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z3898,Z896,Z896⟩,(R Z1477 u125 125),(R u44 Z2227 44)⟩,⟨⟨Z391,Z3331,Z391,Z391⟩,⟨Z1035,Z3975,Z1035,Z1035⟩,Z1565,Z2422⟩,⟨⟨Z567,Z3559,Z567,Z567⟩,⟨(R u57 Z1220 57),Z4052,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u65 Z1684 65),Z2643⟩,⟨⟨(R u71 Z721 71),Z3741,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1379,Z4152,Z1379,Z1379⟩,(R u70 Z1940 70),Z2820⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3207 u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z928,Z3914,Z928,Z928⟩,Z1494,Z2315⟩,⟨⟨Z442,Z3384,Z442,Z442⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3993,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1585,(R u57 Z2496 57)⟩,⟨⟨Z609,Z3589,Z609,Z609⟩,⟨(R u121 Z1258 121),Z4072,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1736,(R u120 Z2678 120)⟩,⟨⟨Z777,Z3791,Z777,Z777⟩,Z1395,(R Z2005 u104 104),Z2844⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3256,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z955,Z3936,Z955,Z955⟩,Z1518,(R Z2351 u48 48)⟩,⟨⟨Z477,Z3443,Z477,Z477⟩,⟨(R u7 Z1124 7),Z4013,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1621,Z2537⟩,⟨⟨(R u6 Z644 6),Z3619,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1306,Z4093,Z1306,Z1306⟩,(R (R u100 Z1848 100) u104 104),Z2700⟩,⟨⟨(R u65 Z824 65),Z3835,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1416,(R Z2112 u107 107),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3050 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3878,Z873,Z873⟩,Z1452,(R Z2168 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u120 (R u112 Z3307 112) 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1000,(R Z3959 u107 107),Z1000,Z1000⟩,Z1543,Z2394⟩,⟨⟨Z532,Z3519,Z532,Z532⟩,⟨(R Z1187 u56 56),Z4037,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u1 Z1650 1),Z2613⟩,⟨⟨(R u7 Z694 7),Z3716,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1365,(R Z4130 u107 107),Z1365,Z1365⟩,Z1890,(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3112 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3902,Z902,Z902⟩,Z1481,Z2276⟩,⟨⟨(R u65 Z405 65),Z3339,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z3979,Z1043,Z1043⟩,Z1570,(R u112 Z2465 112)⟩,⟨⟨(R Z576 u108 108),Z3566,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1229 57),Z4057,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1710,Z2647⟩,⟨⟨(R u71 Z729 71),Z3756,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1383,Z4157,Z1383,Z1383⟩,(R u7 Z1971 7),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3211,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z935,(R Z3920 u107 107),Z935,Z935⟩,Z1500,(R Z2325 u125 125)⟩,⟨⟨Z451,Z3390,Z451,Z451⟩,⟨(R u70 Z1089 70),Z3997,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1608,(R u57 Z2503 57)⟩,⟨⟨Z616,Z3596,Z616,Z616⟩,⟨Z1270,Z4077,Z1270,Z1270⟩,Z1760,Z2682⟩,⟨⟨Z786,Z3803,Z786,Z786⟩,Z1404,(R u57 Z2072 57),Z2849⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3261 u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z964,Z3941,Z964,Z964⟩,Z1523,(R u112 Z2358 112)⟩,⟨⟨Z490,Z3467,Z490,Z490⟩,⟨(R u7 Z1130 7),Z4017,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1625,(R u54 Z2548 54)⟩,⟨⟨(R u6 Z651 6),Z3627,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1318 u122 122),Z4099,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1852,(R u54 Z2704 54)⟩,⟨⟨(R u65 Z832 65),Z3841,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1420,(R u44 Z2121 44),(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2938 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3861,Z845,Z845⟩,Z1425,(R u44 Z2132 44)⟩,⟨⟨(R u71 Z302 71),(R u112 Z3296 112),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z976,Z3946,Z976,Z976⟩,Z1530,Z2363⟩,⟨⟨Z503,Z3488,Z503,Z503⟩,⟨(R u71 Z1148 71),Z4023,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1630,Z2577⟩,⟨⟨(R u70 Z668 70),Z3641,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1333,Z4116,Z1333,Z1333⟩,Z1869,Z2713⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3085,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z3883,Z882,Z882⟩,Z1459,(R u44 Z2179 44)⟩,⟨⟨(R u1 Z370 1),Z3318,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1013,Z3966,Z1013,Z1013⟩,Z1552,Z2401⟩,⟨⟨Z548,Z3546,Z548,Z548⟩,⟨(R u120 Z1198 120),Z4043,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1661,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z703 7),Z3724,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1372,Z4137,Z1372,Z1372⟩,(R Z1904 u69 69),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3123 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z3907,Z913,Z913⟩,Z1486,Z2299⟩,⟨⟨Z417,Z3372,Z417,Z417⟩,⟨(R Z1054 u69 69),Z3984,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1576,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z590,Z3574,Z590,Z590⟩,⟨Z1237,Z4063,Z1237,Z1237⟩,(R u100 Z1722 100),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨Z745,Z3778,Z745,Z745⟩,⟨Z1388,Z4166,Z1388,Z1388⟩,(R u7 Z1978 7),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3236 u59 59) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z947,Z3927,Z947,Z947⟩,Z1510,Z2334⟩,⟨⟨Z460,Z3415,Z460,Z460⟩,⟨(R Z1105 u118 118),Z4004,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1613 u64 64),(R u121 Z2522 121)⟩,⟨⟨(R Z627 u69 69),Z3610,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1291 u58 58),Z4084,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u100 Z1778 100),(R u100 Z2687 100)⟩,⟨⟨(R u1 Z804 1),Z3817,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1409,(R u57 Z2081 57),(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z3866,Z856,Z856⟩,Z1430,Z2150⟩,⟨⟨(R u71 Z310 71),(R u112 Z3300 112),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z988,Z3950,Z988,Z988⟩,Z1534,(R u112 Z2368 112)⟩,⟨⟨(R Z524 u107 107),Z3498,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u71 Z1155 71),Z4029,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1637,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3661,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1346 u59 59),Z4121,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1879,Z2745⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3101 u108 108) u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z3895,Z892,Z892⟩,Z1466,Z2188⟩,⟨⟨(R u1 Z382 1),Z3323,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1027 u5 5),Z3970,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1562,(R u112 Z2412 112)⟩,⟨⟨Z561,Z3553,Z561,Z561⟩,⟨(R u120 Z1207 120),Z4048,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u65 Z1676 65),Z2640⟩,⟨⟨(R u71 Z714 71),Z3735,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1376,Z4148,Z1376,Z1376⟩,(R u54 (R u6 Z1924 6) 54),Z2806⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3181 u58 58) u64 64),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z924,Z3911,Z924,Z924⟩,Z1491,Z2304⟩,⟨⟨Z433,Z3378,Z433,Z433⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3988,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1582,Z2488⟩,⟨⟨(R Z601 u5 5),Z3579,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1252 121),Z4068,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1730 100),Z2675⟩,⟨⟨Z771,Z3786,Z771,Z771⟩,Z1392,(R u71 Z2002 71),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3245,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z3933,Z951,Z951⟩,Z1514,Z2339⟩,⟨⟨Z469,Z3427,Z469,Z469⟩,⟨(R u7 Z1118 7),Z4010,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1618,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z638 6),Z3615,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z4089,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u100 Z1841 100),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z811 1),Z3825,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1413,(R u121 Z2100 121),(R u120 (R (R Z2909 u104 104) u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3036 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z3875,Z866,Z866⟩,Z1440,(R Z2165 u108 108)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 (R u112 Z3304 112) 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z995,Z3954,Z995,Z995⟩,Z1539,Z2374⟩,⟨⟨Z528,Z3512,Z528,Z528⟩,⟨Z1168,Z4033,Z1168,Z1168⟩,(R u1 Z1644 1),Z2601⟩,⟨⟨Z686,Z3708,Z686,Z686⟩,⟨Z1355,(R Z4126 u107 107),Z1355,Z1355⟩,Z1884,(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3106 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,Z3899,Z897,Z897⟩,(R Z1478 u125 125),(R u44 Z2233 44)⟩,⟨⟨(R u65 Z396 65),Z3333,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z3976,Z1037,Z1037⟩,Z1566,Z2424⟩,⟨⟨Z570,Z3560,Z570,Z570⟩,⟨(R u57 Z1223 57),(R Z4053 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1687,Z2644⟩,⟨⟨(R u71 Z723 71),Z3746,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1380,Z4153,Z1380,Z1380⟩,(R u70 Z1949 70),Z2821⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3208 u118 118) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z929,Z3917,Z929,Z929⟩,Z1496,Z2317⟩,⟨⟨Z443,Z3385,Z443,Z443⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3994,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1586,(R u57 Z2497 57)⟩,⟨⟨Z610,Z3591,Z610,Z610⟩,⟨(R u121 Z1260 121),Z4074,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1744,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u112 Z778 112),Z3792,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1400,Z2064,Z2845⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3258 u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z957,Z3937,Z957,Z957⟩,Z1519,(R Z2355 u48 48)⟩,⟨⟨Z481,Z3445,Z481,Z481⟩,⟨(R u7 Z1126 7),Z4014,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1622,Z2541⟩,⟨⟨(R u6 Z647 6),Z3620,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1307,Z4095,Z1307,Z1307⟩,(R (R u100 Z1849 100) u108 108),(R u54 Z2701 54)⟩,⟨⟨(R u65 Z826 65),Z3837,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1417,Z2117,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3879,Z875,Z875⟩,Z1453,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u120 Z3308 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1001,(R Z3960 u107 107),Z1001,Z1001⟩,Z1544,Z2395⟩,⟨⟨(R u44 Z534 44),Z3521,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1191,(R Z4038 u107 107),Z1191,Z1191⟩,(R u1 Z1653 1),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z695 7),Z3718,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1366,(R Z4131 u107 107),Z1366,Z1366⟩,Z1892,(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3116 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3903,Z903,Z903⟩,Z1482,Z2280⟩,⟨⟨(R u65 Z408 65),Z3341,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1045,Z3980,Z1045,Z1045⟩,Z1571,(R u112 Z2471 112)⟩,⟨⟨(R Z577 u108 108),Z3568,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1231 57),Z4058,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1715 u36 36),Z2649⟩,⟨⟨(R u71 Z730 71),Z3757,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1384,Z4159,Z1384,Z1384⟩,(R u7 Z1973 7),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3231,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z937,Z3921,Z937,Z937⟩,Z1502,(R Z2326 u125 125)⟩,⟨⟨Z453,Z3408,Z453,Z453⟩,⟨(R u70 Z1091 70),Z3998,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1609 u64 64),(R u57 Z2505 57)⟩,⟨⟨Z618,Z3598,Z618,Z618⟩,⟨Z1271,Z4079,Z1271,Z1271⟩,Z1763,(R u100 Z2683 100)⟩,⟨⟨Z792,Z3806,Z792,Z792⟩,Z1405,(R u57 Z2074 57),Z2850⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3263 u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z972,Z3942,Z972,Z972⟩,Z1525,(R u112 Z2359 112)⟩,⟨⟨Z493,Z3469,Z493,Z493⟩,⟨(R u71 Z1139 71),Z4018,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1626,(R u54 Z2554 54)⟩,⟨⟨(R u6 Z653 6),Z3629,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1319 u122 122),Z4100,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1860,(R u54 Z2706 54)⟩,⟨⟨(R u65 Z834 65),Z3854,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1421,Z2124,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2942 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z847,Z3862,Z847,Z847⟩,Z1426,Z2135⟩,⟨⟨(R u71 Z303 71),Z3297,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z977,Z3947,Z977,Z977⟩,Z1531,Z2365⟩,⟨⟨Z506,Z3489,Z506,Z506⟩,⟨(R u71 Z1150 71),Z4025,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1634,Z2583⟩,⟨⟨(R u70 Z670 70),Z3642,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1336,Z4117,Z1336,Z1336⟩,(R Z1874 u5 5),Z2726⟩⟩,⟨⟨⟨Z35,Z3087,Z35,Z35⟩,⟨Z884,Z3884,Z884,Z884⟩,Z1460,Z2181⟩,⟨⟨(R u1 Z373 1),Z3319,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1019,Z3967,Z1019,Z1019⟩,Z1553,(R Z2404 u48 48)⟩,⟨⟨Z554,Z3547,Z554,Z554⟩,⟨Z1200,Z4045,Z1200,Z1200⟩,(R u65 Z1670 65),Z2632⟩,⟨⟨(R u7 Z704 7),Z3727,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1373,Z4138,Z1373,Z1373⟩,(R u6 Z1912 6),(R (R u54 Z2776 54) u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3124 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z3908,Z916,Z916⟩,Z1487,Z2300⟩,⟨⟨Z421,Z3373,Z421,Z421⟩,⟨(R Z1056 u69 69),Z3985,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1578,(R u112 (R Z2485 u104 104) 112)⟩,⟨⟨Z593,Z3575,Z593,Z593⟩,⟨(R u121 Z1246 121),Z4064,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1724,(R (R Z2670 u36 36) u56 56)⟩,⟨⟨Z751,Z3780,Z751,Z751⟩,⟨Z1389,Z4167,Z1389,Z1389⟩,(R u71 Z1997 71),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3237 u59 59),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z948,Z3928,Z948,Z948⟩,Z1511,Z2335⟩,⟨⟨Z463,Z3417,Z463,Z463⟩,⟨Z1110,Z4005,Z1110,Z1110⟩,Z1615,(R u121 Z2523 121)⟩,⟨⟨(R Z628 u69 69),Z3611,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1292 u58 58),Z4085,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1798 u107 107),Z2688⟩,⟨⟨(R u1 Z806 1),Z3818,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1410,(R u57 Z2083 57),(R u120 (R (R Z2906 u104 104) u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3026 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z3868,Z858,Z858⟩,Z1431,Z2152⟩,⟨⟨(R u71 Z311 71),(R u120 Z3301 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z990,Z3951,Z990,Z990⟩,Z1535,(R u112 Z2369 112)⟩,⟨⟨(R Z525 u107 107),Z3501,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u71 Z1156 71),Z4030,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1638,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3663,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1347 u59 59),Z4122,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1880,(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3102 u108 108) u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z3896,Z894,Z894⟩,Z1468,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z385 1),Z3325,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1032,Z3973,Z1032,Z1032⟩,Z1563,(R u112 Z2416 112)⟩,⟨⟨Z564,Z3555,Z564,Z564⟩,⟨Z1210,Z4049,Z1210,Z1210⟩,(R u65 Z1679 65),Z2641⟩,⟨⟨(R u71 Z717 71),Z3737,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1377,Z4150,Z1377,Z1377⟩,(R u54 (R u6 Z1925 6) 54),Z2817⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z925,Z3912,Z925,Z925⟩,Z1492,Z2306⟩,⟨⟨Z437,Z3380,Z437,Z437⟩,⟨(R u6 Z1069 6),Z3989,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1583,(R u57 Z2490 57)⟩,⟨⟨(R Z602 u5 5),Z3582,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1255 121),Z4070,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1731 100),(R u100 Z2676 100)⟩,⟨⟨(R u112 Z772 112),Z3787,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1393,(R u71 Z2003 71),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3247,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z3934,Z952,Z952⟩,Z1516,Z2346⟩,⟨⟨Z472,Z3437,Z472,Z472⟩,⟨(R u7 Z1120 7),Z4011,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1619,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z641 6),Z3616,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1301,Z4091,Z1301,Z1301⟩,(R (R (R u100 Z1846 100) u104 104) u108 108),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z814,Z3830,Z814,Z814⟩,Z1414,(R u121 Z2107 121),(R u120 (R Z2910 u104 104) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3038 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z3876,Z868,Z868⟩,Z1450,(R (R Z2166 u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z3305 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z998,Z3957,Z998,Z998⟩,Z1540,Z2380⟩,⟨⟨Z529,Z3515,Z529,Z529⟩,⟨Z1174,Z4034,Z1174,Z1174⟩,(R u1 Z1647 1),Z2604⟩,⟨⟨(R u7 Z688 7),Z3710,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1356,(R Z4127 u107 107),Z1356,Z1356⟩,Z1886,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3110 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3900,Z898,Z898⟩,(R Z1479 u125 125),(R u44 Z2239 44)⟩,⟨⟨(R u65 Z399 65),Z3335,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z3977,Z1039,Z1039⟩,Z1567,(R Z2434 u107 107)⟩,⟨⟨Z574,Z3563,Z574,Z574⟩,⟨(R u57 Z1225 57),Z4054,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1693,Z2645⟩,⟨⟨(R u71 Z726 71),Z3749,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1381,Z4155,Z1381,Z1381⟩,(R (R Z1952 u104 104) u118 118),Z2823⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z931,Z3918,Z931,Z931⟩,Z1497,Z2320⟩,⟨⟨Z448,Z3386,Z448,Z448⟩,⟨(R u54 (R u6 Z1077 6) 54),(R Z3995 u107 107),(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1587,(R u57 Z2499 57)⟩,⟨⟨Z612,Z3593,Z612,Z612⟩,⟨(R u121 Z1261 121),Z4075,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1746,(R u120 Z2680 120)⟩,⟨⟨(R u112 Z781 112),Z3794,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1402,(R u57 Z2067 57),Z2846⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3259 u125 125),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z958,Z3938,Z958,Z958⟩,Z1520,(R u112 Z2356 112)⟩,⟨⟨Z484,Z3446,Z484,Z484⟩,⟨(R u7 Z1127 7),Z4015,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1623,(R u54 Z2542 54)⟩,⟨⟨(R u6 Z648 6),Z3623,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1312,Z4096,Z1312,Z1312⟩,(R (R (R u100 Z1850 100) u104 104) u108 108),(R u54 Z2702 54)⟩,⟨⟨(R u65 Z828 65),Z3839,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1418,(R u44 Z2118 44),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u44 Z3072 44),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3880,Z876,Z876⟩,Z1454,(R u44 Z2172 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u112 Z3309 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1002,Z3961,Z1002,Z1002⟩,Z1547,Z2396⟩,⟨⟨Z538,Z3522,Z538,Z538⟩,⟨(R u120 Z1193 120),Z4039,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u1 Z1655 1),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3719,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1369,Z4133,Z1369,Z1369⟩,Z1895,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3117 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3904,Z905,Z905⟩,Z1483,Z2283⟩,⟨⟨(R u65 Z409 65),Z3351,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1048,Z3981,Z1048,Z1048⟩,Z1572,(R u112 Z2477 112)⟩,⟨⟨(R Z578 u108 108),Z3569,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1232 57),Z4060,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1716 u36 36),Z2651⟩,⟨⟨(R u71 Z732 71),Z3763,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1385,Z4160,Z1385,Z1385⟩,(R u7 Z1974 7),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3232 u59 59) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z939,Z3922,Z939,Z939⟩,Z1505,(R Z2327 u125 125)⟩,⟨⟨Z454,Z3410,Z454,Z454⟩,⟨(R u70 Z1095 70),Z4001,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1610 u64 64),(R u57 Z2506 57)⟩,⟨⟨Z619,Z3599,Z619,Z619⟩,⟨Z1272,(R Z4080 u107 107),Z1272,Z1272⟩,(R Z1768 u36 36),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z795 1),Z3810,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1406,(R u57 Z2076 57),Z2858⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u120 Z3292 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z973,Z3943,Z973,Z973⟩,Z1526,Z2360⟩,⟨⟨Z495,Z3470,Z495,Z495⟩,⟨(R u71 Z1142 71),Z4019,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1627,(R u54 Z2560 54)⟩,⟨⟨(R u70 Z661 70),Z3632,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1320 u122 122),Z4101,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1863,(R u54 Z2707 54)⟩,⟨⟨(R u65 Z835 65),Z3858,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1422,Z2126,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z2943 121),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z849,Z3863,Z849,Z849⟩,Z1427,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z308 71),(R u120 (R u112 Z3298 112) 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z979,Z3948,Z979,Z979⟩,Z1532,(R u112 Z2366 112)⟩,⟨⟨Z512,Z3491,Z512,Z512⟩,⟨(R u71 Z1152 71),Z4026,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1635,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3644,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1344 u59 59),Z4118,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1875 u5 5),Z2738⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3099 u108 108) u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z3885,Z886,Z886⟩,Z1462,Z2183⟩,⟨⟨(R u1 Z376 1),Z3320,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1022,Z3968,Z1022,Z1022⟩,Z1555,(R u112 Z2410 112)⟩,⟨⟨Z555,Z3548,Z555,Z555⟩,⟨(R u120 Z1202 120),Z4046,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u65 Z1673 65),Z2636⟩,⟨⟨(R u7 Z706 7),Z3729,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1374,Z4139,Z1374,Z1374⟩,(R u6 Z1914 6),(R (R u54 Z2777 54) u56 56)⟩⟩,⟨⟨⟨Z141,Z3158,Z141,Z141⟩,⟨Z919,Z3909,Z919,Z919⟩,Z1488,Z2301⟩,⟨⟨Z424,Z3375,Z424,Z424⟩,⟨Z1057,Z3986,Z1057,Z1057⟩,Z1579,(R u112 (R (R Z2486 u104 104) u108 108) 112)⟩,⟨⟨Z596,Z3577,Z596,Z596⟩,⟨(R u121 Z1249 121),Z4066,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1725,(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R Z761 u48 48),Z3783,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1390,(R u71 Z1999 71),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3243,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z949,Z3929,Z949,Z949⟩,Z1512,Z2336⟩,⟨⟨Z466,Z3422,Z466,Z466⟩,⟨(R u7 Z1113 7),Z4006,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1616,(R u121 Z2525 121)⟩,⟨⟨Z633,Z3613,Z633,Z633⟩,⟨(R Z1293 u58 58),Z4087,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u100 Z1828 100),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z808 1),Z3823,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1411,(R u121 Z2096 121),(R u120 (R Z2907 u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z3027 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z3873,Z860,Z860⟩,Z1434,Z2161⟩,⟨⟨(R u71 Z312 71),(R u112 Z3302 112),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3952,Z992,Z992⟩,Z1537,(R u112 Z2371 112)⟩,⟨⟨(R Z526 u107 107),Z3505,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1158,Z4031,Z1158,Z1158⟩,Z1639,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3670,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1353,(R Z4123 u107 107),Z1353,Z1353⟩,Z1881,(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3103 u108 108),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z895,Z3897,Z895,Z895⟩,(R Z1476 u125 125),(R u44 Z2226 44)⟩,⟨⟨(R u1 Z386 1),Z3328,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1034,Z3974,Z1034,Z1034⟩,Z1564,(R u112 Z2418 112)⟩,⟨⟨Z565,Z3557,Z565,Z565⟩,⟨Z1216,Z4050,Z1216,Z1216⟩,(R u65 Z1682 65),Z2642⟩,⟨⟨(R u71 Z720 71),Z3739,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1378,Z4151,Z1378,Z1378⟩,(R u70 Z1938 70),Z2819⟩⟩,⟨⟨⟨Z188,(R (R (R Z3206 u118 118) u122 122) u125 125),Z188,Z188⟩,⟨Z926,Z3913,Z926,Z926⟩,Z1493,Z2311⟩,⟨⟨Z440,Z3382,Z440,Z440⟩,⟨(R u6 Z1071 6),Z3990,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1584,(R u57 Z2493 57)⟩,⟨⟨Z607,Z3585,Z607,Z607⟩,⟨(R u121 Z1257 121),Z4071,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u100 Z1733 100),Z2677⟩,⟨⟨(R u112 Z775 112),Z3789,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1394,(R u71 Z2004 71),Z2843⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3255,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z953,Z3935,Z953,Z953⟩,Z1517,Z2348⟩,⟨⟨Z474,Z3441,Z474,Z474⟩,⟨(R u7 Z1122 7),Z4012,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1620,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z642 6),Z3617,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1303,(R Z4092 u107 107),Z1303,Z1303⟩,(R (R (R u100 Z1847 100) u104 104) u108 108),(R u100 Z2693 100)⟩,⟨⟨(R u65 Z821 65),Z3833,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1415,(R u121 Z2109 121),(R u120 (R (R Z2911 u104 104) u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3040 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3877,Z872,Z872⟩,Z1451,(R (R Z2167 u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u112 Z3306 112),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z999,Z3958,Z999,Z999⟩,Z1541,Z2382⟩,⟨⟨(R u44 Z531 44),Z3517,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1186 u56 56),Z4035,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u1 Z1649 1),Z2607⟩,⟨⟨(R u7 Z691 7),Z3712,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1360,(R Z4129 u107 107),Z1360,Z1360⟩,Z1889,(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3111 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3901,Z900,Z900⟩,(R Z1480 u125 125),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨⟨(R u65 Z403 65),Z3337,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1041,Z3978,Z1041,Z1041⟩,Z1569,(R u112 Z2464 112)⟩,⟨⟨(R Z575 u108 108),Z3564,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1226 57),Z4056,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1701,Z2646⟩,⟨⟨(R u71 Z727 71),Z3754,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1382,Z4156,Z1382,Z1382⟩,Z1958,Z2824⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3210 u118 118) u122 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z933,(R Z3919 u107 107),Z933,Z933⟩,Z1499,(R Z2323 u125 125)⟩,⟨⟨Z450,Z3388,Z450,Z450⟩,⟨(R u70 Z1086 70),(R Z3996 u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1589,(R u57 Z2502 57)⟩,⟨⟨Z613,Z3595,Z613,Z613⟩,⟨Z1269,Z4076,Z1269,Z1269⟩,Z1758,(R u100 Z2681 100)⟩,⟨⟨(R u112 Z784 112),Z3795,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1403,(R u57 Z2070 57),Z2847⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z3260 u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z960,Z3939,Z960,Z960⟩,Z1522,(R u112 Z2357 112)⟩,⟨⟨Z487,Z3465,Z487,Z487⟩,⟨(R u7 Z1129 7),Z4016,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1624,Z2545⟩,⟨⟨(R u6 Z650 6),Z3625,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1317 u122 122),Z4097,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R (R (R u100 Z1851 100) u104 104) u108 108),(R u54 Z2703 54)⟩,⟨⟨(R u65 Z830 65),Z3840,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1419,(R u44 Z2119 44),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3881,Z878,Z878⟩,Z1456,(R u44 Z2175 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u120 (R u112 Z3310 112) 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1003,Z3962,Z1003,Z1003⟩,Z1549,Z2398⟩,⟨⟨(R u44 Z540 44),Z3524,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1194,Z4041,Z1194,Z1194⟩,(R u1 Z1658 1),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3721,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1370,Z4134,Z1370,Z1370⟩,(R Z1900 u69 69),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3118 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3905,Z907,Z907⟩,Z1484,Z2289⟩,⟨⟨(R u65 Z411 65),Z3352,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1051 u69 69),Z3982,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1573,(R u112 (R (R Z2482 u104 104) u108 108) 112)⟩,⟨⟨(R Z579 u108 108),Z3570,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1234 57),Z4061,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1720 100),Z2656⟩,⟨⟨Z735,Z3775,Z735,Z735⟩,⟨Z1386,Z4161,Z1386,Z1386⟩,(R u7 Z1976 7),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3233 u59 59) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z942,Z3925,Z942,Z942⟩,Z1508,(R Z2328 u125 125)⟩,⟨⟨Z457,Z3412,Z457,Z457⟩,⟨(R u70 Z1097 70),Z4002,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1611 u64 64),(R u121 Z2516 121)⟩,⟨⟨Z622,Z3602,Z622,Z622⟩,⟨Z1275,Z4081,Z1275,Z1275⟩,(R u100 Z1773 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u1 Z798 1),Z3811,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1407,(R u57 Z2078 57),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u112 Z3293 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z974,Z3944,Z974,Z974⟩,Z1528,Z2361⟩,⟨⟨Z496,Z3472,Z496,Z496⟩,⟨(R u71 Z1144 71),Z4021,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1628,(R Z2565 u58 58)⟩,⟨⟨(R u70 Z664 70),Z3633,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1321 u122 122),(R Z4113 u107 107),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1864,(R u54 Z2710 54)⟩,⟨⟨(R u65 Z837 65),Z3859,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1423,(R u44 Z2128 44),(R u121 Z2936 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458539 ok2458539)
