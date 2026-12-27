import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (lf 828759099600830600) (lf 58829979607107) (lf 59930565189709)) (node (node (lf 1302663) (lf 1105937) (lf 1302663) (lf 1302663)) (lf 31339638579221) (lf 5839151171) (lf 68726792364093)) (node (node (lf 7895918115861830975622) (lf 116558433779736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11584834534455804051498) (lf 51133398294605) (lf 3277077)) (node (node (lf 6375596059) (lf 819272) (lf 6375596059) (lf 6375596059)) (lf 141300197744801) (lf 9371954918370892693662) (lf 3457353))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (lf 3020251173) (lf 7315497035) (lf 61030076833871)) (node (node (lf 1812111379) (lf 1106020) (lf 1812111379) (lf 1812111379)) (lf 103366442524820) (lf 119311307415701) (lf 210015244501054)) (node (node (lf 119309428007063) (lf 119858847760436) (lf 119309428007063) (lf 119309428007063)) (lf 106115557187741) (lf 123709890977949) (lf 3522851)) (node (node (lf 53328528777241) (lf 123159664394326) (lf 53328528777241) (lf 53328528777241)) (lf 6644342851) (lf 123709890961569) (lf 3473749))) (node (node (node (lf 1368199) (lf 12080021509) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 5436465223) (lf 16040960177)) (node (node (lf 46732801122323) (lf 12215001142) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579116744491030) (lf 119311441649815) (lf 3162371)) (node (node (lf 837756402579759250) (lf 12214648886) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576148511) (lf 53332690034775) (lf 3359031)) (node (node (lf 2886000675) (lf 128657893703776) (lf 2886000675) (lf 2886000675)) (lf 55531042086981) (lf 7181459523) (lf 3408225))) (node (node (node (lf 1679493) (lf 15033171973) (lf 1679493) (lf 1679493)) (lf 12953460909) (lf 8781650092566125297862) (lf 25233924152)) (node (node (lf 47830433718291) (lf 1187940) (lf 47830433718291) (lf 47830433718291)) (lf 12416639157) (lf 51133398278171) (lf 3227913)) (node (node (lf 10805813403) (lf 139650460008506) (lf 10805813403) (lf 10805813403)) (lf 140200686117023) (lf 123710025195735) (lf 3162431)) (node (node (lf 810742502000967812) (lf 16912449656) (lf 810742502000967812) (lf 810742502000967812)) (lf 56630687948871) (lf 13208364209366475784230) (lf 3391851)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (lf 58827831861283) (lf 113813212455107) (lf 68726792429645)) (node (node (lf 1695903) (lf 12214919222) (lf 1695903) (lf 1695903)) (lf 33538930286629) (lf 102157552558725185994768402) (lf 1711436585126035516)) (node (node (lf 31337759301653) (lf 10201366552) (lf 31337759301653) (lf 31337759301653)) (lf 11584834533905444192282) (lf 68725718605853) (lf 3490073)) (node (node (lf 10805829787) (lf 16912449608) (lf 10805829787) (lf 10805829787)) (lf 106115557105825) (lf 1585320401457348640) (lf 3244363))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (lf 7315234853) (lf 6241755205) (lf 69826438291535)) (node (node (lf 3422740499) (lf 15704580202) (lf 3422740499) (lf 3422740499)) (lf 1499191) (lf 120960574849172) (lf 17114718431)) (node (node (lf 7969822186296669536392) (lf 128654940913716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115557138605) (lf 123709890928845) (lf 3211559)) (node (node (lf 123708011454623) (lf 14362280022) (lf 123708011454623) (lf 123708011454623)) (lf 13356277955) (lf 8302034753247350751392) (lf 3424599))) (node (node (node (lf 9740205138888510980100) (lf 12482723845) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702699) (lf 7449731147) (lf 1941713)) (node (node (lf 46732801187861) (lf 1573009) (lf 46732801187861) (lf 46732801187861)) (lf 101167352037526) (lf 122060220711062) (lf 3227907)) (node (node (lf 1286173) (lf 139650191573046) (lf 1286173) (lf 1286173)) (lf 69823216672815) (lf 69825498701911) (lf 3522871)) (node (node (lf 87650737709102135901454371) (lf 835684) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 112163408068740) (lf 55531981545509) (lf 3375461))) (node (node (node (lf 918828892453732484) (lf 835589) (lf 918828892453732484) (lf 918828892453732484)) (lf 3691421747) (lf 12396576851988690042896) (lf 25233924152)) (node (node (lf 47832446984211) (lf 15704662122) (lf 47832446984211) (lf 47832446984211)) (lf 12416639129) (lf 12765570287955625001034) (lf 3260685)) (node (node (lf 12684894365) (lf 14631305306) (lf 12684894365) (lf 12684894365)) (lf 9371810785588751548590) (lf 123710025162959) (lf 3350935)) (node (lf 56628540203047) (lf 44535120453701) (lf 59930565173323) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 129206509461699) (lf 16980484331)) (node (node (lf 139273) (lf 1105992) (lf 139273) (lf 139273)) (lf 11363464596172608782372) (lf 46734814781461) (lf 16980484285)) (node (node (lf 18143619751945) (lf 138548666662936) (lf 18143619751945) (lf 18143619751945)) (lf 68723570860085) (lf 68725987057741) (lf 3277083)) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (lf 9445602264933595545760) (lf 123710025212121) (lf 3342673))) (node (node (node (lf 1613957) (lf 1089543) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 15906480331) (lf 13503584176538181550126)) (node (node (lf 82814444134824463330082835) (lf 16912539772) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638307680295) (lf 52232641470487) (lf 17249067233)) (node (node (lf 32437673631771) (lf 102266795671606) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472861) (lf 139103322218653) (lf 3195179)) (node (node (lf 7084274890716363292816) (lf 14630551642) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1613893) (lf 9445746396616225063072) (lf 3391835))) (node (node (node (lf 630801) (lf 589829) (lf 630801) (lf 630801)) (lf 16040452267) (lf 14027448519) (lf 2105553)) (node (node (lf 99516339658901) (lf 14228267092) (lf 99516339658901) (lf 99516339658901)) (lf 31339772813337) (lf 123709622493337) (lf 3350935)) (node (node (lf 6241361947) (lf 117660227125306) (lf 6241361947) (lf 6241361947)) (lf 106115691405495) (lf 52232909938767) (lf 3309881)) (node (node (lf 93469629776035) (lf 17046683748) (lf 93469629776035) (lf 93469629776035)) (lf 1630279) (lf 1603336999258325028) (lf 3506533))) (node (node (node (lf 253959) (lf 983045) (lf 253959) (lf 253959)) (lf 3959873587) (lf 15101206735) (lf 2072763)) (node (node (lf 84023517546408279781031942) (lf 16912621692) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953526425) (lf 12765570287405265141786) (lf 3211535)) (node (node (lf 14832607389) (lf 15705047146) (lf 14832607389) (lf 14832607389)) (lf 106115691421881) (lf 140202833862815) (lf 3457347)) (node (lf 12282355879) (lf 1477224663142154308) (lf 61030076801067) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 1053944579064430763) (lf 1679437) (lf 16980484269)) (node (node (lf 1319057) (lf 14630838362) (lf 1319057) (lf 1319057)) (lf 11363464596172608667668) (lf 12544200348022960848916) (lf 2089087)) (node (node (lf 10330428900450345598984) (lf 12886376500) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723570810909) (lf 105180088500219139439820828) (lf 3277089)) (node (node (lf 14966841503) (lf 14228062292) (lf 14966841503) (lf 14966841503)) (lf 1597507) (lf 123710025113761) (lf 3342675))) (node (node (node (lf 319495) (lf 1089553) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 15906480325) (lf 17114718415)) (node (node (lf 84672462880915) (lf 10201735192) (lf 84672462880915) (lf 84672462880915)) (lf 11437260579666835947558) (lf 1540278906820018198) (lf 17249050817)) (node (node (lf 10404224882845128286226) (lf 117659958689846) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9298023808194401632412) (lf 9298167940976811278492) (lf 3391797)) (node (node (lf 2617548835) (lf 138553095848026) (lf 2617548835) (lf 2617548835)) (lf 55531042021443) (lf 6778806307) (lf 3342685))) (node (node (node (lf 1417361) (lf 14362001413) (lf 1417361) (lf 1417361)) (lf 8781505959783715651750) (lf 14966972619) (lf 811059)) (node (node (lf 6641530511650192507012) (lf 14630920282) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1405154423445291032) (lf 123159866671256) (lf 3514795)) (node (node (lf 4093878293) (lf 12483084346) (lf 4093878293) (lf 4093878293)) (lf 106115691372719) (lf 69825364451359) (lf 3506491)) (node (node (lf 10773132750418740527108) (lf 17046683750) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 47834058006599) (lf 1612349146651181126) (lf 3457383))) (node (node (node (lf 9961593105864873607174) (lf 17046683653) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840787) (lf 6107603027) (lf 1925339)) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (lf 34638576115755) (lf 53332555817045) (lf 3326223)) (node (node (lf 4228128799) (lf 14227767368) (lf 4228128799) (lf 4228128799)) (lf 106115691389105) (lf 140202699579599) (lf 3211591)) (node (lf 1450151) (lf 1663051) (lf 13355938164155175485482) (lf 3424627))))) (node (node (node (node (node (lf 286727) (lf 3375481) (lf 286727) (lf 286727)) (lf 1400875) (lf 12175256455500821782594) (lf 59930565189677)) (node (node (lf 1433735) (lf 10200743943) (lf 1433735) (lf 1433735)) (lf 33538661834789) (lf 5839151123) (lf 208915598770268)) (node (node (lf 7896026202252887867526) (lf 117657945423896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11584834534455804051482) (lf 68725718605909) (lf 3211543)) (node (node (lf 4228112407) (lf 835656) (lf 4228112407) (lf 4228112407)) (lf 106115557171377) (lf 9371950412022486253726) (lf 3490121))) (node (node (node (lf 73733) (lf 3359103) (lf 73733) (lf 73733)) (lf 4094009387) (lf 5436448837) (lf 61030076833839)) (node (node (lf 3422724115) (lf 835591) (lf 3422724115) (lf 3422724115)) (lf 101167217803412) (lf 120960776315076) (lf 1720444884026638398)) (node (node (lf 119307817394325) (lf 123157382692916) (lf 119307817394325) (lf 119307817394325)) (lf 139101174472891) (lf 121510733455565) (lf 3178789)) (node (node (lf 10625473221738958618640) (lf 14362116182) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 5033746499) (lf 123709890896033) (lf 3490133))) (node (node (node (lf 1630343) (lf 12080685108) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 6376005711) (lf 1958097)) (node (node (lf 29139004497941) (lf 12482723857) (lf 29139004497941) (lf 29139004497941)) (lf 105015642742935) (lf 122060287959238) (lf 3187075)) (node (node (lf 981871590655615122) (lf 128655075131446) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705591) (lf 53332690034767) (lf 3408183)) (node (node (lf 3422871587) (lf 15033368672) (lf 3422871587) (lf 3422871587)) (lf 97926090784102505085681668) (lf 7181459491) (lf 3440993))) (node (node (node (lf 1417373) (lf 15033475168) (lf 1417373) (lf 1417373)) (lf 1450157) (lf 1712209) (lf 25233924152)) (node (node (lf 30238650343447) (lf 835601) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974297) (lf 52232909905995) (lf 3178765)) (node (node (lf 10537361557) (lf 1572936) (lf 10537361557) (lf 10537361557)) (lf 105015911309487) (lf 123710025195727) (lf 3211583)) (node (node (lf 1368103) (lf 17046683768) (lf 1368103) (lf 1368103)) (lf 98530627489893313900199942) (lf 1925227) (lf 3441003)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994520702001000833058) (lf 120410416455883) (lf 68726792429613)) (node (node (lf 1695919) (lf 12483354682) (lf 1695919) (lf 1695919)) (lf 33538930286613) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 18143619768329) (lf 10201382936) (lf 18143619768329) (lf 18143619768329)) (lf 855787295844155546) (lf 53332555767885) (lf 3162395)) (node (node (lf 10805829783) (lf 17046683720) (lf 10805829783) (lf 10805829783)) (lf 141300197728417) (lf 12986944728738600452128) (lf 3342667))) (node (node (node (lf 1122437) (lf 3473791) (lf 1122437) (lf 1122437)) (lf 7315365933) (lf 7315497029) (lf 69826438291503)) (node (node (lf 5570224147) (lf 983047) (lf 5570224147) (lf 5570224147)) (lf 34638441930791) (lf 990910679573102740) (lf 17114587327)) (node (node (lf 7969822190145161576584) (lf 12080578612) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557138589) (lf 139103322218709) (lf 3227943)) (node (node (lf 106113677893785) (lf 138552827412566) (lf 106113677893785) (lf 106113677893785)) (lf 13624713411) (lf 9445746397716005191840) (lf 3473751))) (node (node (node (lf 684626317392527492) (lf 12483338298) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819243183) (lf 6375989319) (lf 1941681)) (node (node (lf 83417800140907063963435012) (lf 589841) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 855785096552431766) (lf 123709622509781) (lf 3252619)) (node (node (lf 2214830107) (lf 12886425658) (lf 2214830107) (lf 2214830107)) (lf 69823216672799) (lf 53332690001951) (lf 3178809)) (node (node (lf 11208532131) (lf 15704342628) (lf 11208532131) (lf 11208532131)) (lf 116561454579844) (lf 59930162274341) (lf 3391845))) (node (node (node (lf 253969) (lf 1089638) (lf 253969) (lf 253969)) (lf 3959857203) (lf 12396644407632502292496) (lf 2089213)) (node (node (lf 47832447049751) (lf 983057) (lf 47832447049751) (lf 47832447049751)) (lf 12953526453) (lf 12765570287955625000986) (lf 3293453)) (node (node (lf 14832378013) (lf 15033958496) (lf 14832378013) (lf 14832378013)) (lf 9371810785588751548574) (lf 140202833862871) (lf 3547567)) (node (lf 10846928735012479320070) (lf 40136939708425) (lf 59930565173291) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 981897982156300482) (lf 15906726093)) (node (node (lf 270353) (lf 14227767303) (lf 270353) (lf 270353)) (lf 11363464596172608782356) (lf 1531274456545771588) (lf 16980353213)) (node (node (lf 31338296188949) (lf 139648178307096) (lf 31338296188949) (lf 31338296188949)) (lf 68723570860077) (lf 68725987057693) (lf 3440925)) (node (node (lf 12819095707) (lf 14227898452) (lf 12819095707) (lf 12819095707)) (lf 9445602264933595480224) (lf 123710025212113) (lf 3162451))) (node (node (node (lf 1105927) (lf 1106053) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 14027432133) (lf 17114718443)) (node (node (lf 10134659219) (lf 17046683655) (lf 10134659219) (lf 10134659219)) (lf 34638307680279) (lf 47834326425623) (lf 17249067201)) (node (node (lf 50031738724379) (lf 12886392886) (lf 50031738724379) (lf 50031738724379)) (lf 139100905971885) (lf 139103053717709) (lf 3244331)) (node (node (lf 8264866511433774596240) (lf 14630568026) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 46734143692867) (lf 6913040483) (lf 3440987))) (node (node (node (lf 630813) (lf 1089608) (lf 630813) (lf 630813)) (lf 12819226791) (lf 14966989007) (lf 1712305)) (node (node (lf 117108525703317) (lf 14362001425) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136309) (lf 123159866687700) (lf 3416479)) (node (node (lf 2214830101) (lf 119859250413626) (lf 2214830101) (lf 2214830101)) (lf 106115691405487) (lf 69825364451415) (lf 3359035)) (node (node (lf 1351717) (lf 15704342630) (lf 1351717) (lf 1351717)) (lf 43435608825923) (lf 13134568224772871192612) (lf 3359079))) (node (node (node (lf 647175) (lf 1089656) (lf 647175) (lf 647175)) (lf 3691405347) (lf 15101206733) (lf 2089195)) (node (node (lf 100615582834835) (lf 17046683665) (lf 100615582834835) (lf 100615582834835)) (lf 1531963) (lf 14967087323) (lf 3244303)) (node (node (lf 1302559) (lf 1572984) (lf 1302559) (lf 1302559)) (lf 106115691421873) (lf 122610245099727) (lf 3195205)) (node (lf 819750800901554310) (lf 1477220814650114056) (lf 13355938164705535475786) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 1053944578930204834) (lf 5436448843) (lf 1135037413930401964)) (node (node (lf 1450129) (lf 15033171975) (lf 1450129) (lf 1450129)) (lf 103915996881045) (lf 1531274456545656852) (lf 69826438225983)) (node (node (lf 88520954929301) (lf 12080185396) (lf 88520954929301) (lf 88520954929301)) (lf 11658617006051033448476) (lf 123709890978005) (lf 3293473)) (node (node (lf 8191210140627843104918) (lf 138552693194836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4765294659) (lf 141302345490593) (lf 3375445))) (node (node (node (lf 581639) (lf 1187973) (lf 581639) (lf 581639)) (lf 1433647) (lf 15906611405) (lf 17114718383)) (node (node (lf 1220629) (lf 12080021521) (lf 1220629) (lf 1220629)) (lf 11437260579666835947542) (lf 1540282755446259734) (lf 141304224555201)) (node (node (lf 10404368998033204142098) (lf 119858981978166) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9298010295745849426076) (lf 9298154428528259072156) (lf 3424565)) (node (node (lf 2885984291) (lf 139652607492186) (lf 2885984291) (lf 2885984291)) (lf 46734412161093) (lf 7181492323) (lf 3318163))) (node (node (node (lf 1679505) (lf 14362386518) (lf 1679505) (lf 1679505)) (lf 12953460911) (lf 14966972615) (lf 679987)) (node (node (lf 7822122132367603810436) (lf 15033171985) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1405189058262908952) (lf 1794139) (lf 3383707)) (node (node (lf 6241361941) (lf 128655343566906) (lf 6241361941) (lf 6241361941)) (lf 106115691372703) (lf 69825364418639) (lf 3522875)) (node (node (lf 10773348923200854310916) (lf 15704457322) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 56630151028807) (lf 1612349146651181094) (lf 3506535))) (node (node (node (lf 1302673) (lf 17046741118) (lf 1302673) (lf 1302673)) (lf 1482805) (lf 5704933443) (lf 1925307)) (node (node (lf 118209782145171) (lf 102264782405656) (lf 118209782145171) (lf 118209782145171)) (lf 34638576115739) (lf 53332555817037) (lf 3391763)) (node (node (lf 6375612447) (lf 14362001480) (lf 6375612447) (lf 6375612447)) (lf 106115691389089) (lf 140202699579551) (lf 3227975)) (node (lf 1515687) (lf 58829979623499) (lf 1071986469458493610) (lf 3473779))))) (node (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (lf 58827831877675) (lf 12175328513094859710530) (lf 68726792478797)) (node (node (lf 1695879) (lf 10201653272) (lf 1695879) (lf 1695879)) (lf 33538661834773) (lf 6107586627) (lf 208915598770236)) (node (node (lf 1253401) (lf 119856968712216) (lf 1253401) (lf 1253401)) (lf 11584834534455803985946) (lf 51133398294557) (lf 3227927)) (node (node (lf 6375596055) (lf 15704342600) (lf 6375596055) (lf 6375596055)) (lf 106115557171361) (lf 1843297) (lf 3162443))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (lf 7315234859) (lf 6241787981) (lf 69826438324303)) (node (node (lf 5570207763) (lf 1106022) (lf 5570207763) (lf 5570207763)) (lf 103366241058964) (lf 120960776315028) (lf 1720444884026638398)) (node (node (lf 6789122479188201341064) (lf 12080414772) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399665309) (lf 139103053766869) (lf 3195173)) (node (node (lf 10625756950164884652048) (lf 14362132566) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5570617411) (lf 123709622460577) (lf 3359063))) (node (node (node (lf 1122313) (lf 12214255621) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 7449747535) (lf 16040730801)) (node (node (lf 46731190542357) (lf 12483436602) (lf 46731190542357) (lf 46731190542357)) (lf 104465954168998) (lf 122060287959190) (lf 3195139)) (node (node (lf 981886983952629915) (lf 12214796342) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216705583) (lf 69825498701915) (lf 3424567)) (node (node (lf 3422904355) (lf 138553498501216) (lf 3422904355) (lf 3422904355)) (lf 97926681079912863791333380) (lf 59930162520133) (lf 3490145))) (node (node (node (lf 1679517) (lf 819205) (lf 1679517) (lf 1679517)) (lf 12953460909) (lf 53331750412361) (lf 25233924152)) (node (node (lf 47830836387863) (lf 1187942) (lf 47830836387863) (lf 47830836387863)) (lf 12953526455) (lf 52232909905947) (lf 3195149)) (node (node (lf 12684861595) (lf 14228652116) (lf 12684861595) (lf 12684861595)) (lf 140200551833775) (lf 140202833862875) (lf 3277119)) (node (node (lf 56628003266595) (lf 139654889193596) (lf 56628003266595) (lf 56628003266595)) (lf 118211393151171) (lf 61030211084363) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (lf 10994736874783114616866) (lf 129206509478091) (lf 13429720636300764741676)) (node (node (lf 927837191354318982) (lf 1572871) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339638464533) (lf 51132995625029) (lf 17249050861)) (node (node (lf 31338296188951) (lf 128653061865496) (lf 31338296188951) (lf 31338296188951)) (lf 1548349) (lf 68725987057749) (lf 3195163)) (node (node (lf 12819112095) (lf 117661971955796) (lf 12819112095) (lf 12819112095)) (lf 7121298999747529801888) (lf 1585320401457250336) (lf 3178833))) (node (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 7315628109) (lf 13503516619794991923246)) (node (node (lf 3422773267) (lf 1106040) (lf 3422773267) (lf 3422773267)) (lf 34638441930775) (lf 1761367) (lf 140203773386943)) (node (node (lf 7969822190145161560200) (lf 138550545711156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139101174472885) (lf 123709890928797) (lf 3309863)) (node (node (lf 123708011454621) (lf 139652339056726) (lf 123708011454621) (lf 123708011454621)) (lf 13624729795) (lf 9445746397716005126304) (lf 3490135))) (node (node (node (lf 237585) (lf 1572869) (lf 237585) (lf 237585)) (lf 11745452199) (lf 7449731143) (lf 17248919761)) (node (node (lf 83418980732527781374738436) (lf 1187912) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 104465886920854) (lf 119311441764505) (lf 3260675)) (node (node (lf 1946378261) (lf 12482838586) (lf 1946378261) (lf 1946378261)) (lf 11732412989545260630046) (lf 69825498701903) (lf 3211577)) (node (node (lf 11476967587) (lf 983140) (lf 11476967587) (lf 11476967587)) (lf 954875284410613892) (lf 1603340847750594628) (lf 3424613))) (node (node (node (lf 385041) (lf 15704342533) (lf 385041) (lf 385041)) (lf 3557187619) (lf 123709085573325) (lf 2072811)) (node (node (lf 84022336846697872777953286) (lf 1187960) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115288703129) (lf 12765570287955624935450) (lf 3326221)) (node (node (lf 12684861589) (lf 1572964) (lf 12684861589) (lf 12684861589)) (lf 9371810785588751483038) (lf 123710025162911) (lf 3359043)) (node (lf 10847144907794593103878) (lf 44535120453641) (lf 59930564976683) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (lf 837765199746654370) (lf 1053955576194228418) (lf 15906726061)) (node (node (lf 663569) (lf 14228185172) (lf 663569) (lf 663569)) (lf 11363446580124630417428) (lf 1531274456545771540) (lf 139104127525053)) (node (node (lf 10330428900450345598996) (lf 100067638165556) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68723570860061) (lf 68725718556749) (lf 3490077)) (node (node (lf 12819095703) (lf 14227914836) (lf 12819095703) (lf 12819095703)) (lf 9445602264933327044768) (lf 141302345490653) (lf 3227987))) (node (node (node (lf 73735) (lf 139269) (lf 73735) (lf 73735)) (lf 15906218149) (lf 14832771277) (lf 16040943823)) (node (node (lf 10403094675) (lf 17046757502) (lf 10403094675) (lf 10403094675)) (lf 30239992635415) (lf 1540282755446358086) (lf 141304358772929)) (node (node (lf 50031738740763) (lf 12214403126) (lf 50031738740763) (lf 50031738740763)) (lf 139100905971869) (lf 139103053717661) (lf 3309867)) (node (node (lf 8265006124671624773776) (lf 128657491050586) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 55530236715075) (lf 7181475939) (lf 3490139))) (node (node (node (lf 9887797121271134814212) (lf 14227767301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452263) (lf 16040730831) (lf 1153052362329948336)) (node (node (lf 117110136316053) (lf 14362484822) (lf 117110136316053) (lf 117110136316053)) (lf 66524279136281) (lf 119311374647448) (lf 3449251)) (node (node (lf 4093911069) (lf 123157785346106) (lf 4093911069) (lf 4093911069)) (lf 106115691405471) (lf 52232909938719) (lf 3391803)) (node (node (lf 55528894275619) (lf 983142) (lf 55528894275619) (lf 55528894275619)) (lf 47833655337027) (lf 1603340847750348836) (lf 3408231))) (node (node (node (lf 385055) (lf 16912449541) (lf 385055) (lf 385055)) (lf 3691405331) (lf 1008921229322190992) (lf 2089179)) (node (node (lf 100615985504407) (lf 17046839422) (lf 100615985504407) (lf 100615985504407)) (lf 34638710399019) (lf 999920078253801626) (lf 3260687)) (node (node (lf 2214846491) (lf 16913006716) (lf 2214846491) (lf 2214846491)) (lf 106115691421857) (lf 140202699612375) (lf 3227973)) (node (lf 11208532105) (lf 1477224663142154248) (lf 13355938164705535475754) (lf 3359091)))) (node (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (lf 1053944579064422562) (lf 5167996997) (lf 1957999)) (node (node (lf 1712273) (lf 15033491552) (lf 1712273) (lf 1712273)) (lf 846777897163456660) (lf 121510599237829) (lf 210015244632158)) (node (node (lf 84122774184073) (lf 116560312827956) (lf 84122774184073) (lf 84122774184073)) (lf 106115557187765) (lf 123709890977997) (lf 3359011)) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (lf 5033730115) (lf 123709890961617) (lf 3391829))) (node (node (node (lf 1122439) (lf 10200743941) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 8707854109071898132676) (lf 1144045712696787118)) (node (node (lf 29138736029715) (lf 12080783412) (lf 29138736029715) (lf 29138736029715)) (lf 11437233557518980268054) (lf 12617996332616565440534) (lf 17248821441)) (node (node (lf 10404369013426501156891) (lf 123157516910646) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1564735) (lf 9298167940976408625308) (lf 3473717)) (node (node (lf 3422855203) (lf 15033204832) (lf 3422855203) (lf 3422855203)) (lf 55530505183301) (lf 6913024067) (lf 3342687))) (node (node (node (lf 1286277) (lf 14630469637) (lf 1286277) (lf 1286277)) (lf 1450159) (lf 16040714439) (lf 203416228479026)) (node (node (lf 1237015) (lf 15033573472) (lf 1237015) (lf 1237015)) (lf 1405189058262892568) (lf 52233044189259) (lf 3178761)) (node (node (lf 6241624093) (lf 12483231802) (lf 6241624093) (lf 6241624093)) (lf 140200686117047) (lf 69825364418591) (lf 3178813)) (node (node (lf 12148056227) (lf 138554169589866) (lf 12148056227) (lf 12148056227)) (lf 56630687899719) (lf 1612345298024710182) (lf 3539303))) (node (node (node (lf 1433745) (lf 139271) (lf 1433745) (lf 1433745)) (lf 33538930286643) (lf 5704933395) (lf 1794235)) (node (node (lf 118209782210711) (lf 12886147096) (lf 118209782210711) (lf 118209782210711)) (lf 34638576050203) (lf 68725987057755) (lf 3178773)) (node (node (lf 2080595991) (lf 14630469704) (lf 2080595991) (lf 2080595991)) (lf 141300197744825) (lf 8265145767599913156766) (lf 3375433)) (node (lf 1450149) (lf 50033081278531) (lf 1941613) (lf 3506547))))) (node (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (lf 58827831894059) (lf 12175328519692063703115) (lf 68726792478765)) (node (node (lf 1433759) (lf 12080701492) (lf 1433759) (lf 1433759)) (lf 29140480991253) (lf 6107586579) (lf 208915598639164)) (node (node (lf 18143619768341) (lf 123155503644696) (lf 18143619768341) (lf 18143619768341)) (lf 11584825526706189451290) (lf 68725718605901) (lf 3277079)) (node (node (lf 6375858207) (lf 983112) (lf 6375858207) (lf 6375858207)) (lf 141300197728441) (lf 1585320401457348688) (lf 3195211))) (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (lf 4094009381) (lf 7315529805) (lf 69826438324271)) (node (node (lf 1812127763) (lf 15704342535) (lf 1812127763) (lf 1812127763)) (lf 846777897163456660) (lf 118761551593620) (lf 17249067247)) (node (node (lf 7969822190145161576596) (lf 12080431156) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100906021045) (lf 121510733455517) (lf 3227941)) (node (node (lf 106113677910169) (lf 128657222615126) (lf 106113677910169) (lf 106113677910169)) (lf 97322144410151951708749891) (lf 9445746397716005191888) (lf 3408215))) (node (node (node (lf 9739988966106397196292) (lf 12214902838) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449600047) (lf 5302214727) (lf 2105581)) (node (node (lf 46732801155093) (lf 1572881) (lf 46732801155093) (lf 46732801155093)) (lf 104465954168982) (lf 118761685827734) (lf 3219847)) (node (node (lf 981886983818403986) (lf 138550679928886) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216705567) (lf 53332690034719) (lf 3506487)) (node (node (lf 6644129827) (lf 139653010145376) (lf 6644129827) (lf 6644129827)) (lf 117111747289283) (lf 59930162520101) (lf 3514795))) (node (node (node (lf 1679533) (lf 1089636) (lf 1679533) (lf 1679533)) (lf 1581233) (lf 53331750395977) (lf 25233924152)) (node (node (lf 47832447000599) (lf 15704342545) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719513) (lf 50033349713947) (lf 3244301)) (node (node (lf 10805813397) (lf 14362869846) (lf 10805813397) (lf 10805813397)) (lf 140200551833759) (lf 123710025195679) (lf 3309887)) (node (lf 56628540137507) (lf 113263053914246) (lf 61030211084331) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (lf 10994736881380318609451) (lf 120410282221763) (lf 13429788191944845393964)) (node (node (lf 1187857) (lf 1572999) (lf 1187857) (lf 1187857)) (lf 33538661720085) (lf 51132995624981) (lf 16980484317)) (node (node (lf 31337759301641) (lf 10201530392) (lf 31337759301641) (lf 31337759301641)) (lf 33539064504349) (lf 53332555767837) (lf 3244315)) (node (node (lf 14966595743) (lf 119860995244116) (lf 14966595743) (lf 14966595743)) (lf 9445602264933595545776) (lf 1585320401323032608) (lf 3211601))) (node (node (node (lf 1351813) (lf 1105925) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 13758980293) (lf 13503584176538449985582)) (node (node (lf 5570256915) (lf 16912449543) (lf 5570256915) (lf 5570256915)) (lf 31339772698647) (lf 52232641470535) (lf 1153061708313116862)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 139103322218701) (lf 3162411)) (node (node (lf 123708011454617) (lf 123159932829786) (lf 123708011454617) (lf 123708011454617)) (lf 111063963566275) (lf 9445746397715736690848) (lf 3359067))) (node (node (node (lf 368657) (lf 1572997) (lf 368657) (lf 368657)) (lf 12819226795) (lf 7449862223) (lf 15906513073)) (node (node (lf 117110136283283) (lf 14227767313) (lf 117110136283283) (lf 117110136283283)) (lf 1515577) (lf 123709622509721) (lf 3293443)) (node (node (lf 4093878299) (lf 116560715481146) (lf 4093878299) (lf 4093878299)) (lf 11732696719070564040734) (lf 69825498701855) (lf 3277113)) (node (node (lf 11476983971) (lf 16912449636) (lf 11476983971) (lf 11476983971)) (lf 116561924366468) (lf 1603340847750594596) (lf 3457381))) (node (node (node (lf 647185) (lf 15704563818) (lf 647185) (lf 647185)) (lf 3557187603) (lf 14027448525) (lf 2072795)) (node (node (lf 84023517438318590189256710) (lf 16912449553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12416622745) (lf 12765561280206010400794) (lf 3162383)) (node (node (lf 14832345237) (lf 1572966) (lf 14832345237) (lf 14832345237)) (lf 9371806279240076607646) (lf 140202833862863) (lf 3424579)) (node (lf 12282290339) (lf 44535120437257) (lf 61030076801099) (lf 3309935)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (lf 1053937981860438178) (lf 1053962173263995074) (lf 16980484301)) (node (node (lf 1187977) (lf 14362402902) (lf 1187977) (lf 1187977)) (lf 11363464594523139899412) (lf 1531270608053633044) (lf 1153060608667254972)) (node (node (lf 10330428896601853558792) (lf 102266661453876) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723570810925) (lf 68725718556701) (lf 3211553)) (node (node (lf 14966579351) (lf 128657088397396) (lf 14966579351) (lf 14966579351)) (lf 9445602263833815416992) (lf 123710025179297) (lf 3277139))) (node (node (node (lf 188423) (lf 1187845) (lf 188423) (lf 188423)) (lf 15906349229) (lf 14832738501) (lf 16040943791)) (node (node (lf 10403111059) (lf 10200743953) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 1540282755446358038) (lf 17249050849)) (node (node (lf 50031738707987) (lf 116560447045686) (lf 50031738707987) (lf 50031738707987)) (lf 7084401006900703232156) (lf 8265136760400524181660) (lf 3375413)) (node (node (lf 1335331) (lf 14630715482) (lf 1335331) (lf 1335331)) (lf 55530505150531) (lf 6778806339) (lf 3277149))) (node (node (node (lf 1286289) (lf 14228168788) (lf 1286289) (lf 1286289)) (lf 16040583343) (lf 13893198023) (lf 811091)) (node (node (lf 117110136348821) (lf 14630469649) (lf 117110136348821) (lf 117110136348821)) (lf 66524279119897) (lf 123159866687640) (lf 3482023)) (node (node (lf 6241394717) (lf 12483067962) (lf 6241394717) (lf 6241394717)) (lf 140200686117051) (lf 69825364451407) (lf 3440955)) (node (node (lf 55528894341157) (lf 16912449638) (lf 55528894341157) (lf 55528894341157)) (lf 56629748359235) (lf 61029808365607) (lf 3424615))) (node (node (node (lf 647199) (lf 16912523388) (lf 647199) (lf 647199)) (lf 3959840803) (lf 5839167571) (lf 2089147)) (node (node (lf 118208171548823) (lf 98966247473176) (lf 118208171548823) (lf 118208171548823)) (lf 33539064487963) (lf 1810525) (lf 3293455)) (node (node (lf 2214846487) (lf 17047224446) (lf 2214846487) (lf 2214846487)) (lf 141300197744829) (lf 122610245099679) (lf 3342661)) (node (lf 1368229) (lf 1477224663142137864) (lf 13355929156955920744490) (lf 3391859)))) (node (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 6241755211) (lf 69826438324327)) (node (node (lf 1543675923) (lf 819207) (lf 1543675923) (lf 1543675923)) (lf 103366442524836) (lf 121510599237781) (lf 210015244632126)) (node (node (lf 119307817394327) (lf 117659824472116) (lf 119307817394327) (lf 119307817394327)) (lf 106115557187757) (lf 139103322218715) (lf 3457315)) (node (node (lf 53328528793625) (lf 119861129461846) (lf 53328528793625) (lf 53328528793625)) (lf 5570601027) (lf 141302345474265) (lf 3424597))) (node (node (node (lf 1237127) (lf 10201636888) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 1695823) (lf 16040960209)) (node (node (lf 46730922074131) (lf 12214255633) (lf 46730922074131) (lf 46730922074131)) (lf 11437260579666835849238) (lf 122610110881943) (lf 1157564759124213952)) (node (node (lf 120407194837147) (lf 12214632502) (lf 120407194837147) (lf 120407194837147)) (lf 34638576148527) (lf 1826911) (lf 3506485)) (node (node (lf 6644080675) (lf 15033221216) (lf 6644080675) (lf 6644080675)) (lf 55531042054213) (lf 6913024035) (lf 3375457))) (node (node (node (lf 1417349) (lf 14630821978) (lf 1417349) (lf 1417349)) (lf 12953460911) (lf 16040845519) (lf 3080313)) (node (node (lf 30238247673875) (lf 819217) (lf 30238247673875) (lf 30238247673875)) (lf 106115288719541) (lf 52233044189211) (lf 3211529)) (node (node (lf 85837127663781805736280084) (lf 138550948364346) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200686117039) (lf 105784551419033653416149022) (lf 3277117)) (node (node (lf 12148121765) (lf 139653681234026) (lf 12148121765) (lf 12148121765)) (lf 56630687883331) (lf 1612349146650951718) (lf 3359083))) (node (node (node (lf 1695889) (lf 1187847) (lf 1695889) (lf 1695889)) (lf 31339638579237) (lf 6107619411) (lf 2072701)) (node (node (lf 6715326495144419672198) (lf 10201137176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 32439015923739) (lf 53332555816989) (lf 3227925)) (node (node (lf 4228112411) (lf 15033172040) (lf 4228112411) (lf 4228112411)) (lf 106115691323553) (lf 9371954918371161129118) (lf 3408201)) (node (lf 1515685) (lf 58829979639883) (lf 68726792478821) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17625b8cae90e6d2c065808a2696df11dc24a4b6d95ca23925b3cb010b9d27ae32e89eb0cc92d8e5b18b670f971f2c5b5c6d3100a2da632f88ec96cf23a408b8b658b6a173a24fc05b00ae127c29b4b6391d217fc47886cb0bfa23a42ff88f10cd6027404d807f00fa18f432a4a6196560efc5304b618c3e17625afc5490d39045e08b88ec96bb039c5adc271057527b64f687cc822f045c3698b2896b30f742ee4b57864623125aac61f0bb52d4e16f839696a30ef42e64b4f89021b0a5a6c5ff0d152d2e04e809900fe01ec35b85ad0cd619bc2c14b498d6e1a5a5a3c6b90d2d2d161d884a8968717fc3424b418cd623d259fc47b08fa280a59ec5b50c020f042e64b3b81760a8a59bc87f106e023c05f80c514052826138865c822f045c47246c590261b123e9ca0900f11cae07384b88d971ae446446c784d20aea08bc1d311d216d408b88ed0cbe200c36d87d310462cdc45e81d503ae2ae447a861f0fee1f8443f8837011e176c2ec88cd07ae0f6c34e869f0486061c03c86f10de61b1c36586c50e621e1c395800b03d609bc1a1865d0416121c59cc5f90bea10842014b3791d22cdc2da809b012e08040f188ed0cbe200c36d87d30bb6187c47a8ab98d66232208bc8e9013a026c03f807d022e17f42ff865511e219ac31e46d9813602641698b2511910fae0618292822f1f2c0e988e90b6a026c04b85cd11da045c167820103c60fac2ed8ab90fa50fae474809d0136016c02c83ea822f23a42da81d311da027404d809700b6016433288030db61f4c08b820103c60fac2ed411791d216d446683bf11a223b4332880d0db21c2440186db0fa61d041da809d0136016c02c811707d7187430f865511ea19ac30d41178bb2176c1ee83eb07b6235426688b9022e230417288c8822f2cd408b88bd166f0bac4644b3590fe20dc04780df01c6284a08bc26910fe20dc04782bb0232045c0bc80bd14252cce1ee88cc96631b8c02a4b2f85ae198a4f7c9ef100d2cb6063849496570efc2e64b29900a197a502c6bd11911b0e3618a04964f0f7425a4b25963a2302591c80d14ca1252590c2cf163f206c36ac6d5100e198a58ec35d07292c6e1df85cd0f9e124a58cc0790c5a1bdc3dd87ee962f081410484eb09d204cc09b840107f6280a3c2c8110f090f361d5842f079929b61988a6c962b0b941624b13835a14c42d54b1184d209ac498867712912c3e3358b0d8cde278c2a289b696170cb41504b09899a131a583c5690b4d2c1629484a2946b28d442a4b0384ce0e3a580ca1b0cbd2bfe54f865e95fb1fcc3c04afb86862af257cc86d0bfe219257bca5d10092bd652e849a95272a4c42c4af383c60b22578c68315df295c40a4aed8db6208c55e4aeb947e12d23d4c8090f512ba641287a495cf28a43e44adf95be21a23b2c079069a1bd43f6876495cb0f742ec4ae385ca2afa570c87110d2197c40286d30f962b7e52588649553110c5544add85d62a1a56dc32d14e70bac5394a8f805200945474ad9863a0a7a3dec2eb15111be63de86d180f21b4437c4ad786220c0a56ac65b092d2b4e1d483e695a318a434e4acf94ae1f22566cac70d0d2b2e5308a26949700a40138a4a93f7185c4fd4ac986ba29e2563c9ed0e752b162d985d895870f74560c5b30bb92afe1a882c6957b15243504abb90462ae636d8ab79006197a55aca570f7d2ace129808c95631e8c34386d9103d2abe2ab86250d492ab636c880d0cc52aae2a6858d1553111434e4aa790321ce2552c56109892a8e40c87ca95431f1c3844a9f8daa201a385c8110e152a76350844f0d3d2a6e03c813b0de22a66409870c952f10241d74a95896a113434e4a938052009423b849695230f1c2514a8f8a1a126a546c1cd042d2a2e13383929513099c1c64a8784ce0e52542c68715072014540c819102d29fe36988170d0d28d60148025146929f62a286a094f714fc2624a7985be0b1a53bc4cb0ad6131253ac577099128c6518874094e7099c1cb4a718da629be402866294db0cbc0344a6b8cca201440c8739052929a617082c894cf125c532c6d90f45298e2e88a61892e1f3e3e787f30f41297e3d1873f8f8e1cfa52ec8190f39296e36b873c94b3200c52bc825104529462d98a5094ab1764529ca291005294601480270ba2286c3324a4f89fa1a1a526c3db0bb1292e2d985d0949311c42d64a479462208a522c8010e551d4e36d87529487009c01282948f071b643c14a4187c212d422785d8947f1ea440488288ef720043bd4a3d8b76197251dc3dd07e528e623f855107c212d251bc2df145928d623c84969467202c3324a318db628be40186649433286439c4a2d865a0e5a515c26b06220a42514c8250fa5289e1df85d0944b16cc2e74a23865201a2510c4790cb9287e2da85ff0be51f7e41287de943b16d42fc4a1b8f96286640c8804942f241c0638922942b1fcc3ec4a1383ce07a44f9c9f3001528461dc85cc8daf1b5c3e74a0f81ce0aea506c3bf0925282e3d286db0f35280600581d7140128263788a0780aa1b1c3724a058d82002a501c00b1403015436088110dc527fe40189fd904a1d024fcc9f90ddd27ee30c806893f320443c649f78bba26fa4fac3430d3d27ce03c86c510261bc24f8c6f100f127be34189ed8daa206a4f5c7f5104a200a4f4c0f9098d279e49982d31231) (ReplayFast.packedGroup 6 0x198c47884f7171e23d44028819102e1a1c1868807101220a429e805b0296281435f88e50b2a22f42be8bc48b2b026c04c82df071a0cf45df453d971e23d4478809d0136026427b853d0cc5016e5c788f511e213dc5e0805b0cc6027404d80990a7b201440388191012205c41486830d0e17f418686550c3a1a7c19e8b7a80b72f044608575013a026402b805b0b2a0b5429e88b9099e16ba5e4cb1f0d052f1e19e8b20978323045c788f502962f041a18bc58cfa23125e1c1550b112f0647288c111922e3c47a814b00ae016c35e853d0b2a1984403880910522efe34f861f0cf223a25d9c66f02951d263b58748972728542ec4b8f8cea052a386c1e316291b2e178838c829715d404e809900ae016c0a586cb0a6e1c3429d4b8b87ba2db625a85d916bb28543d546cb8d962d723d2ca590d391b2e36587a496bb23b447287a50a56237446c8b410a8a29c4592cabb0d3929c604e809b0c3a187c32a861111d129565ca869c8f4b15d40a5805700b61e9251bc595171e2302516c61d0d3d1e9604e80990a7228142d747a388fe2c9a3cec65f15ee124a386c6b70b5d05d61e884c28297236402b805b09ee052c2cf817511aa132c26788ed11a214ec46688b908f21efc38688e08e7f1e8c39f82928e1b0efc249849f94e21e720bac8ed11b2015c02d81750aa623d424f866b0a751bce3798078893f23640ba855311ea052c2cf857509a214ac46688b9093e2324332880b10061fcc41287d90e821c34357861d170a2db2386c33d06ba0d5c4608b5d11891b664f7865e8da70f7425c45ef94aa197a17dca830cbd05d60a588d908fe167c43f808f09ee05d447a86d90cc62014403880310322024412879d0f621fdc41487a509d213ac34e86a1096a12dc123844d03060e8c05380790de2204c386878705f6234429586d311e10bee5b78493029a107409c840505f617bc32e46d982ea23d40a584f70db214ac4688b8b11991efe16a82d71192230451b88bc8db30b3c0a5859f09ee23c45d988c88ccf0374092417582ea052c2cf82cf0db222f4516849f8296167c02b805b0a7613444648b25117105d646c847f0cca200c41287a5096a1efc466414b91b2026404b805700b6237429b8539093e052c0ba8125059e23b426688d5119a11fc2a08667100620943d28adb896a1efe1ee88e482eb05d4476469588fe15045bc4175968222e446e854502ea20244038b2f117a026446486b915b505d604e809b013220a434e86a10c3a0cf446486b90d29052e06e866b11ea2e4c2a2887f011e13dc08284cd11aa11fc25b87a70f4a1eb440c88250f8e1ec43df882d09d616242c38abd0d3a052c0ba8aa9048e2ef603c86f50fda1c640d14b938cd623d42a28b92976f187432a4b938d9623d447688b9176e2e4c45e4bb7813a026c04c8b2f100e232440488290d3a1a8430e833d0d2b1a5432a4b6b956a16225adc80d0b1e1f163e387c49643037415d482388fe2de236dc6ad0b111a2618686868afb0c44343457590462ae42be88230aea235427b868911911ab657487be8d1323c404e809b01322edc4608bbd0db60e541cb86ad061a19542fe868916d6205a36dc09b01320b3c17688ed11722c8407386870cc60c3440183930db60cf41ab874116b623125dec8f1013a026c04c805900ae22f45de86ad06ae1954462833b0bfa0c441cb868b164223b25dec09b0132016402b8bb997720e4a5ddc8e90c6619525dbc09b0132016402b835d176e0e525dcc67706752ede1c9867705be0cea5c2c63311ca16ec474457d8aea2e1403f807b0a4a14ac2be48238aea2e1403f807b0b02146c2c146d3813a026c3308803100a1b6c3698823102e1a745dac6830c3a2eae2fe8654974b0cf4186838c8b2b026404b82cf05a60b5445e88b9099a035409645758aea23d45d288f10a7e13dc03f807b17560b3c46485951767026c04c8395072e0cf418686a117632bbc3434bab9756198c4764baf8d062eb6577869c975715d45d288f111ea14fc27b809d013601fc03d8803100a1b6c3698823102e1a74341861d0bfa19542cac59509e615fa5d4c35111892e9e54087c0974b2e1403f807b0a4a14ac2bf4ba38b7617625b9c3d116e52e3605d8b8c974303e45844b8d8762129a2bac05b0aea015c2b5866b0a712e1602d8057170a2e342b585750a6d2e3602d8057171a13cc29b4b9f8c3a1a725cec5fd0b992e365c688ec973720a43a2c8090e892e5641487d790121f5a5c6cb850ac2236446884790b222e345ca88bd11922e6c4608269173a200c36d87f50cba23942dd866d11d12e764688b850ac2236423c8b95117a16444648b9b11820b4c3324b9b89ee2e3c5cd8b9711712e6e04c8097173303e4173812a972f031c591cb230cc92e3e04c8097059e0b5c5c74b958b2a2e345c9c6930ce223245c8c09b013201f403d8a3706de0e4a516c09b01320b3c51688c8971f22e407c812a946f026c04c8a36971b2e1402d80570a7a158429d4b8b91c2282c4724b898f5a1f1c3a34b878f4e20643fb4a0b88ee0f741df84b51416124a5c2c07f00f6016c02b84f30a7619ac2c14b258136026416782d516491a5634a839297070c741b74b818afa19d42c04b7f85e223225becae910052dee1c988c896f3039c25b4aad955a1eb25b8cb7105252dde186829096eb11dc2494b738c3a)) (q (ReplayFast.packedGroup 6 0xe9a37dc76d074d072638f81c88def1c840e446f58e3a07220afc71502bd1bb6389815e81631bec05840798dee01e2374c6f500f1015637680548dcf1b9c02a46cf8dd20152005c6cf00151b36366800a8d931b240054b918b6a2882573c5b315cd284e01c8a1296270b5c5cb46c1804e1b02569c5b317c128f61968b9081eb0b9c07a48938d762c4a077c03701dd068e04981a2834b024c0d240cd804a03320ecc02703b1076e01381da81e300dc07840ed806e03b20f6c03903d907ae01c81ea87c700ec1f143c580520f121e1c0290785011e011804688d702542354469812a11a2024c0230091032e01280ca902f08b4608480780862b4a1f3c04307cd0f2e01883ca88eb027423a40d9805a036206dc02d01b506c604c81b0809700f402541b3813206ca07fc03f01fd040601f8100820700fc08141b5813206d20f9c04103e50f2601883c8879f00c41e741e1805e07823fbc09918011f962178bca8fc32f745ed43cd80620f32360c5b30b7a16fc00581db0d82204439147818b5a169c0d784d48e8320643fb8a3c8217042c1ab899d067a1d0434f88291012201c3c047d983560e5a3c0c65f13311d064ca810b06ae2fcc4ce473b85a2283a384c7f30fc90e161c286628de3291c5af46ef90121cea372c8190fc1138e617862500f21bc440986e51856181c3028054870b3034402421188fe2632085c7810e8226644bc86ef05e22404175891d17f624dc5978807101220a44028819102e0b3c5fc8bef11a2215c34e853f02162644108830d06420e1418f868700d213dc15bc4730b5908465fd893712f226645fc86ef059e0bc448082eb123a099c3a0810b13222cbc403880910521a7c1a5869d101a1f1c384880b0fe61f6440288190fee1f841348bef112a234442b8393033a06b40d482b70422265439c89930cfa265c50f898f09c628f215bc269112a233c42a889311a22e8c4cb89950b7628f42ed85d9074a0adc1ed8a13017a04525d1c6370c6a0232108c65508e611c40ff8069011a084411c47818ce2266a3a0cbf517f11ce6309861500d11bbe5f78bfb126e266444a88d110ae1bbc4c88267071e0e54186831d06460c8418f81af123a266c034804b04d20b4c3308473100a202c40c87f3102e1ce43ec8685052217f40e986550402264c4ca861d03c6171c2ed46ef93322fe45f78bfb126e233c42a889311a2215c32f8805100e206440488170e721f0c4148267071e0e54186831d06460c8418f819d123a266c034826905a630d41488685083208a46138c2f0d3e2aac61146e3979a01e2088c3dd1745042e371865f100a206440b8c2f04d2201c4048829184e200c41287410f86202c3f987810e72233c42a88930dde1a7c34e83490a9a01e437888130dca1c946188c370d0e0c5c02a84270856163c1fb810b02220af414a81b903b51bbe134865f100e20244148c27100620943a087c310161fcc3c0880510321ce440b8c350dde1534222844d0b0e0fd4340811105251bbe1348c29185e233c42a889300f21bc440986e518651b8e32f8807101220a461388051032205c4678855112630ac37188110dde30e434f869d0692153403c4c3990aa233c32f88051032205c61586e310221bbc1348807101220a46138803104a1d044498c2900f218a44ca4c378a221a0402a822905212fbe4cc86bd0d72266c32f88051032205c5f74c358cbe201440c8817185e200c412874104d20b4c6148807101220a461387c3119e21544498aab00f21bc440986e5185630ce4c98c318c12182c02a4c2f8a2630b618c868698571a143418319062e144402a4c29848e091415c4c2786962fc62a786a097df264c5f785ff17e12fbe4c8868309fa2fba612c0c306320a4a611c3490fa530860ad82928dd701543dd86ea983f154c60ec47f0969306e32b85cc983313f44c74c17835a0e4a362c6c50015305602a83c30dce1dd6400877498270c3405d82928ee7204c3b94c11839a0782607c4fd0d05303640c88170d09302e0f385bf0bb530262a28c078c3e1a724fcc46913f201e2602c5451649300e29f869c980306240b081b297f72fec4cc4bff861a1a125fec1f907292fee32f880b0fe61f6417282c503c6265433b899d17ea176c2dd8bf0882310441d74bf98cee26725fbc47f131d2fd64ca8bf38c3e2fc633d899697df19f44c74bed83c603741654beb84e20d0c181436b93ea24ca1b4c36b010e0da25bec3dd0cbe2df425d4bc390361f0c2898bc30d0d2fa61a5855d0d412f9e50c829097cb14d4299806897c714bc2988068866f0194033833697c3198452985dc97bf0a8c14f816d01b503d61ad80f5058d2f7633a867d12c12f6e4dd867712a52c6e2d98b1a97b3206423c8bd78fee1972559c04115652f560168031094d2f4e23c8a0c97270efc5c94bd1911e02325e7c26b04d224c2510c3bf1442173436b87fa970f16cc2da89d2941328245c38b78979b20443774bcb87561052573c5d915ce17325e2c65d170e12d25e0c02d006212a2383c07901da1bd43f68706977f09ac1484b9389261f3c2e84b8f8bfe1a0a5bdc1e30bb91e7e404879e8f9b1f3c2e6459590121f3229ecb931055016e47688d51766197c29e805b171e23d4478814b09ee201440c88170d0e0c34403880910520b3c04d809911920e341a888c50afa22f42ca88e48a7b) (ReplayFast.packedGroup 6 0x15d42d84ceb835e133c5cc4ce9813202742d74ce78a561292672c03b006e12e2671c0550f213246135830f192133862ec86570969337e2898cdd862a1a1a66dc7c31786119c5984cd984521a1266bc3130d0932ee13882bb17ea11f404f80a719762c8a5d3c3ab085e0f222c5cba70b1533565d3858e9947328c2be4cd387ba0fc2370c6e10dcd333e1ea8cce986b328461a45eb899a12920e3c1c70bd52b1e563857c99a32b1c149453d8c520f6c29e8ad0999f120425a4ccd92de301c4b84ccb98a2234a664c3110afa30bc34285110c162cc2663c4770969105622b8414995714346554cc389fe330a662c9db0b6a2732661c13309d53306275841f09e132fe2c684250b1132f60668294984309ac6104a9b84d60a4c18183010182060454d4c21861e308265dc3090606088c1208c5d13e10fae135830f07d532e61898685044a0c0265bc347068a27c265ac46507b20fd261dc271187532ce3508345068e1a1c341858718ee0c4c21387d2996303742624caf917a004c00b80150fd930662868c1889bf2014401875514ae0c0c26f86a0995b13f42a2857d15de1a8220dc41b0b0d05f60be80a7027532ae58f857c995319e44ef4ca7830605e408c47b78a321b3c3db4ca5802a1fea64dc9451936243a651c81f0f8a1622233c51108cd03b625d84b5015603b2650c09f090612da5f0ca0717c227c264fc61f13a93276232858c993714fc2a48c5113512f862a68c77155214445f0858c8bd717ac1064c9981f204a264bc483014e12da64ac00500121222649c1790b1117c62f8820c9923032414b4c8f88fa030424a4c8d942a1c8254ac55b1529322e22684b495d7156c5758ad098ef153463b4c898b6a24a2643c5b90b6e1b12642c54918e1320e30f89c0990311ec23e86c498ff073c10a4a7b81ba29ea63ec477135931ee3b687c90b9d31e61468a2687430e843cc4bf5857630a45fa80ee98ef2aa42c343e987d2163263ac5b5134d31ce1df849a98e311dc25b4c6f88ee1dba636c26b061e03241494c6b831e0e4a634c01700260102633c5f5084217e254dc241153531961df891a98c71e342344c038c3a300a630c5bd0b7e27ca62fc50117993176287850b140d316e14a84918cae12442e84a5b94b60a5262cc47b08fa1b0a506c47909f22832093c0f9024d315e24386c898ab0d1c3504c5391c6228c3e94b8d95462a9c2e88b8d052931462668c4f81f21312626c5c1189712143cc4c4988c61952623c4cd09451e963d2866088cf119c2c34c4585ce310e07c82c69883121c242813513e530fe3c28b30987b28fc34e4c3b86860aea61cc8270d3930de1a383450fa52bb65768802986b03343668700986704dc5014c31885a2cc2615c66d12e1308e2268b1898231fbc3164c0d812a024c2c64c018cda277a46cc8d9002e004c00a87ae97f709ac3cc4bf98ed61f7c58b85f497472e8c09c4bf58e0a1bca5f9c88117df1e644134be183461b3c38c4bdb8cda26d25ebc50b179b0f042494bcb9242150448f4ba3953227c25cbc47f096d2e265c48b97135e154c4d04b978a8a15244cf4b89938e26b42a089ba961f2c3c4e14b6384e20ae25aac9c309fa26da45ac0d706560a82458c0e7097522b64a185ff127d22a60c781b288b3116c22c83ae914b018402e853917812286021803f098d22762dd8b549133270427e89b4912b22544a54897868624ca44ac8811265223e447889193be17fc4e8488f93be22144e8488b96c62382444cb870bfe1732443c7f50f6a22162da85cc91030d0c3504877805e00b4151485f832e040241dcb89057920ce48280e7127520be253816f0945209607d82c690331ebc27e87fc902f01940a0481389660af200fc85b003d204642b88109013213c4044801908e20023ffc8770ffd1ff643187fc8ff721cc3fd47f990f61fe23fac86f0fe91fce42987f28fdb210c3f647c7907e1f1a3ddc86b0f751ed643387b48f63212c3d847af90be1eba046c83b01191eb641c87ac807b00ac01e4033906200ca3b4c0210ed1012e0178816809300ac0254035812200d2023c091009100d601a8046809300d4024408d9066023200bc0170119005600a808c8027004c046401f912e007a408c895003d2026447801e9003222400f47ff9162007a3fec89d003d1fee456801e8ff322d400f47f59152007a3f9c891003d1fb6443801e8f8f221400f47bb914a007a3dac8a1003d1ec6445801e8f5f226400f47ad9102007a041c083003d0206040801e8087010c00f40418082007a01ec03d003d00ce019801e8ed320bc00f4085810a007a01fc03f003d01563b4805480f31eec03c400b8f76002a38dc7bb0e351ba63f686e88d9f1fb436746cd8fda1b3238ac8010e291b2640086c88e4f2004393470590021c1237fc8010dfd1b8640086e08f0f204c3c3473190261cc2392c8130e491c7e408871e8ec320443b0472f90221cba3b7c8090edd1c4e40487128f3320645eb40b1903202c23cbc8190f611d5640c87548edb20943b646fb904a1bea37ac8250de91dae41287ae8def1dac37b475b8ed61d6a0afc7c702bd1e563e387b48f271f1c3d643a78fe60e9a0e4c7f3039119763ff865c8ee31ff432e476f8ff219723b6c7f50cb91c863fd865c89131e5c244471f8f26122238ec79909111c563ca8488874f1dc41d347138ede))) (q (q (ReplayFast.packedGroup 6 0xb4c13488390022003c010800d0cc22014405880315462a045538afd142a295c4fe86870d0634bc18c85fd0c1217fc5988a071aba195423187bb0b661e642ce829503aa172c1f88839106200841ed83d70d8602ac15d8d211ad516762d9872f13fa09a44188021014a0a3c2e883b50d86079c37a82b9047e083a2c8c08d0022003c00686710ffd00c6018802d1ab5066e35c8b02811b211c030884b011a066c41f887b0022003c00687fb0ffe35cc3f682d30b2216744318a31035e003c00680111ae61fb4169834304e200b401582bb01ba0bc4092459d868620e441880210cc62014401875514ae27f455e8bf10d3e2a7465d4591801e00340088d730fda0b4c43d834304e200b401588110b22218c1788a310576037409484cd0cc62bb442d4591801a0044007881109a233b20cdc011001e00343fd87ff0b2220440cd88630a562f022c8c87b001a003c00887ff0ff60b546b987ed068609c40638a310572219c5358839106200440078021001a06e40eb866510a61eec40283bf0b662a8c52e8aa7092e126c2e68c6d18b230c20cdc87b006200b4008800f001a35cc3f68b2f1006295c440854503350e0e2d98bc4811b212c046884700c20e0c421802d005e14ee17582a28707161443d8011001e00346bd87fb06220d0c1388839106200841c28663100a200c5408aa70eaa295c2be8cb90d3e220454e84df184210b454d87b6847b00b40158d18811b212c4238011001e0034431808d0fda21cc6b88d76811b018443d884b108e0d0c1388839106200b4008800f0042003401782a3054a1fec167830d0cc620144018a810eaa295c4fe868719be32e41808c27153a0ae42888b31047a1b8a030c0610d560232090c2d31955040e1ce8402811b1acc4238011001e003408180610cd61fec6b8853f00be00b401786770ce619d4425821b0f5e09c429d884305460a9417683830f8e04842b7856b0ae2023442d825908fe039c5bc81e310750486006800f00221ffc43188a51032048442b453b8cee212c4238011001e003433587fb1ae21ffc6a3867700be0174335827b0676212c006800f00221ffc188884704e201843fd8d710a7e15bc2b58571011a216c29d885716e220fc0d7825f072514ee018802d095216445ea4417805a00ac1ba83710249066e6ad87ae80c3040c4238011001e0034030866b0ffd0186007800d0022066c3f68d7b1af2218c33f86b30d5e0d7c1b0808d06ae212c19e800f001a00440cd87ed00ba01843398675082e1ebc2ce883f035e14ec524459d84d216740a388568b3b00c401684a917aa132c42d859d08fe039c23082bb07a235243a3414788f2051a6bcc00f001a00440cd87ed1af235ee16988729af31acc35783571096003c006801103361fb44398d778b0a351e58f86a89927152c6494d2581d612da354c8630022003c0068cab0afa2044353c4f71781066e016802f05460a940cd83710d5d0e1e367875f0635066e016802f05460e1c1524103908e0044007800d0cd619dc33a87ff1096040c43188a51032215c0908872828f031c6924121805a00bc6b88663195620144218a810d120a92081c67500ba003433b81470d521a9c3358d4706c2211c03081a9033635dc08181210a7714ec2688bd4824316b42d581210c8a0e526bbc677109609c40068011001e19d43d7867310de19ac3ff8d7710ae214c3dd85bb10ce17fc5104d7789962f526bac76d100535ce016802f065a0a926b8c2cf05a621dc4214bf1868e2fc26b7c47909291096211842516e935b60ae815916dd35ae1a589f09ad3096c12c4d6786220e126b2c1f106b20b2a6b1ca071ac327c46afc34918521a7a6accc770d3a1a8441c883100421a6c1238bc31ab216226aec8390022003c010800d0c3a1a7c34e87bb069234ac5624d5b8a4a12a22e2ca810d0629743cc85c5092535660bc87d29aaf06bc1ca4d478c76351a6aacc591aa71c8c0ec4d518b6e16e43614d4f88fa11ec5004d4d8cd621ea39fc73f09353266016802b1931352e32b84969a931e4c3954b7188ee031c5b88b789a8f18e40464d4587820ee45014d438eda20526a0c66f0f5d34fe26584a496cb075c5b24d3d81aa0a8269dc06500c6186a69cc4b916bb2d742ee433587be0f844f9433386660cd40344d37847a07041054d358b2a1bbc2e78d338cb20a420c7c18f036133c667885cc9a63237400a80130ff928060ea8a009a5f0c5c30586849a5b16e413687989a5700ec5038d229a5327f43b682bb057216f406f8d2781c6284a692c3110a06297e1498a5f0929348e225818713e1348615d82430579347e24083d50971347605e826f0525288e45a8a229a37005400b803e9a3306bc0964d178aae2b4268ac679136d344e016803109552c1e2388b069a2319e43f284f488bb11744034d0f8762128a686c09501220fdc4654d0b88e616c2684c47909d5341e05980d88e2f099432a40f18e061c5c07881a5022934160638b2f143328641494d038376088410641bf837e076a680c477155a12da67fc75710520c042f3869e824f06bc0934cfd89ee15f267dc8150ed613a2093c2e7024d33e624b8cf794ca1dc267ac1af0b5533ce1d483c88df3146c252455f8df2157a678c6d70e4133be04c809d00b616b2674c3bb07e115d62ba8ce899db00b401888570a5612aa2bac099013a) (ReplayFast.packedGroup 6 0x340408041007e020c13386b9065a19c4333838e8d4f059c15046678cd60b241b744d385a609a45f38660882f15242c342cb87820ee4500429d8972112c25b429983aa09b414a423d86ba05ee17282ca82530b5c06380618cca008657b849680232b1c515400f83220402006c011001e0034010806105ca2022078c3dd08fe150425a405f8ab21a82018c0fd059900be1358cec805b0c6406182988057156c5684021882e219c016802b0022003c00688530ff619a4402880314ba2ba40188857077e017c42d8b75005e218c26980210a1a20fc3ff812901ba32146a6402f80620044007800d0ff6105c334880315d2213c017817b10d500be018885710ce214c1df8011001e00343fd84170cd2201452e805f10b611dc24b802d005e1f1c063866680bf214c0188857082e0044007800d0ff619a44028061005a00bc02f8c990f8e08f443d80210cce218c2568867077e105c334880514ba0044007800d018e03c424b80dd08f22bb2010c867077e105c334880514ba2a8c4278839106200440078021001a0a743ff8d730fda031c618849b092e10b428786571a9e289a11ec867077e2a8c11e429d95022974433802d0022003c006802f0a1a356c639829d018e1fb211ec011001e0034353405f90ce214c0188857077e105c008800f001a1fec33488051546018402f82c701ba03e43e384d90b0a08f443d86a78cd619cc42387fe847b12b4016802f0cce03c643383bf082e19a44068aa11006295c4028a5d1546018415488390042031c618849b092e0454216865708fa05e40ab8a2701e2075c503405f90ce214c42b83bf082e0044007800d0ff619a44018a57100a29744278061067a0d7443d86a100be1ffc6b987ed1a8211e42a2849710c6031c267883e80bf105c334880515460044007800d108e19e43d7847900bb140c3ce4031882e0044007800d0ff619a44018a57100a2a04427806110ee1fb402f8bd50996218c02e833d06a20d74425887b0d4215143d780310d521ffa02ecbd509960044006800f047a018402e82c7058a03f40d986a70ffe1ae45fe46a795120c343538686847b35ec030405f882e0044007800d0ff619a44018a57109e018402f823d0dea037443782c68deb213c02f823d10c60044007800d0ff6216c43b87ed082e19a440687c510062ba452b8805154e2a0454f88530dea21ec43987af00622f043ff423d89a208f25e0c6771a962f0237acd1f020a122c20b8867107220c4008800f004200346b387af00621ffc69786f51a2613444318549185e12dc66d84670d9e196c24186c30e02075465e46f5801a003c00880310ffe219c27b851b0d06218c30485491ab1017e008800f001a1fec42d84170cd2200c57488051502213c03087c71afe358c06e81010586062c02f867710f6359c37a405f801e003400888770fda213c02f805d109635dc43d866b067607e41c64d778022003c0068d670f5e00c45e08cfd0ffd359e23f8d769ac70044007800d0ff621dc3f6848b082e19a44018a57100a2a9c5408867109e018441c8021157e0b1c425833d06ba0fac43d8d5d0f5e2af401887ff1a5e0c443438d631acd35fe030800d058a0b241ad81009afb187c34f4d7b899a32626bcc3b50b6e17426bbc553096d35c636e80349ad7037419e82c69ac718243db4d5d8aa61a826a5c4f70afa212a439c47f0a8212da20bc84f0022003c006841710221fec16788770fda0b5c41f8867005600bc3dd85b30cbe202c50a82670402078c2ee8873099a214c1ee885a90e7219c008800f001a1fec3dd865f1016285416788770fda16cc015802f05ae20fc133820103c617740308c9910b60f743f94417882e206c54f865f10e521be437886299d714345ba48438cf21eba20bc8730cbe20144278ceb10c6210c41f880314ae105c167800f001a0044017802d053a1fb452e886f1aba196c14084950a1a066c3ff486f80c20044007800d067a0d7443d86a10d3e15143d7867910de187c3dd4417908620fc1678011001e00346a587ed1ab61ffc191884b04d63574030802b005e0dcc20b82c30401357643380610022003c00682c70f7603e42d9885b08ee1e626a5c30d0022003c0068d731a961ffa421c2cf005a0044007800d005e0b5c40488431ae60a743ff8d5b861a352e286868699d7200c574848b059e00b4008800f001a00bc3dd880902f61f1c16b86678546210a0bdc061005633ac333823c82f305e40bd86a09a930b9c6a3c0f9157d346607c84cf154933b633b87b08ccf215c429802d0056216c26a84d308ee0f740d7866709710186030884e84eb09d423e87989977110423544438b1e110c2344c6d8766280a618c3bf1a962caa5b8c5030d0d2bb655287ae953711e4281849494d713342534a49889617621ecc55b07b212d2452c6a1153a157a443c5450de901860308872811b33443424061811a00b4017806110860c74152484790ce0044007800d10de17fc443483b8c4a1b8a40cc34b05760614350474788521a0a2c8c0a10271018603084f717821644030808d0022003c00688570a061bd633e87ae8b3b0d2c07182ba80c3164404682f300c221ec4238011001e003413386f510c61af42ce87f28deb0b4c1348839106200843318805100620345408a5713fa1f143438683185e309c63b831710ce18246b1459d90ce)) (q (ReplayFast.packedGroup 6 0x1f403d868d195e23b44648099012e2ccc46a8b99146e230413482f10136026404b812b025a03740a58ba505751a364768b290d1a23c402b88dd00fa01ec03f87bf09fa236433c868d11e223a42ff85b5193a23443df84f71546045e4768b670b9a045c68747bf9502232434688f100ae23743418687171e1824305830d11d22da4401880d14ae27f43e28c7719160b3c16f88c119c21efc4624ce180ae2374613887f011e20dc66f89f504e22cc461486e29917232402b88dd0136026403e807b00fe0e3419e8c8b0d4132764768abb11da1a3447888c90136026464e831d19c20e341678663100a2a043df4ce180ae237403e807b00fe0cf435085450cfa236264ec0570d1a23c446e850d118a015c46e887f011e01f403d883700fe2da4402880d15021f145c78cdf11d232cc645c5450cf223625ffc2fb0d0d2ece0e98b668d1b232419686990d1a2eca51ecaa30b991a36338868d14792ece5d98b4711911cee134873a97632ec434f4bb98a1a1a0a5c2c42d084e163a5a5c54d193928162d985da917b17fc2da8b430b9e222e18681d3053d1efe02b88dd00fa01ec03f867b0cfa23a446c857589fa2e3a2b2c3ad07cd052e05d829301aa22f204ec47f0aa62c9a02bca0500ad016e43f808f0ec9015e0a587bf11e2027404d80990b5a14fc47680570aca23d4464865f100a200c5408a570d3a1a8430e833d0caa0e4c2fe8bfe80af016c46885750996235403d807d00fe236423f87bf013a02640a585ad0b0623b426888b90a7e197c4018ae900ae23220a5c05b11a2146c0a540578136026402c805716f212dc46080dd06ba2b245dc405b9696222c04e809900fa01ec03f847708f2235402d88d9099e15842d44b4b969613dc5c24c158d42060c25b4b859192222c60a88ed119a197c4018ae9099e2354245809d0d7a1e0429f8ada96972e1447a88ed11921efc47886bd0cbe027404d8099100a200c5408a570d061a1c2fe830d0caa2d2c1c94c0388ee1e725f3c5170d0d0eee28a83bb09252e1635888e5191623345f38b851805322e3df88f1013a026427b8ce10b59300e04d809d0caa17f423b8b1b11c12e1644588cd17ce0f744768477013a026404b861d170a2db42ec853f0faa1f6c50a85ad14ba1e4c40584f70972199424a80dd059e02ec09243c58b8a0f12445c48b140a15d444584ad09a92d2e19e8a2c966f113c6454a9595d2295c54a488b91da22e447088c9166e23d44458b28966f1ad45f3488b9502297455188c900b61efc478809d01360264466888b0cbe17f44018a570d7a16b4601865491170efc5958c310d0a1a0c2ea85b70b7214541138b368f7f1adc2ba87bf0c22222a3dfc8ed11c201fc03e807b1a821a5c33588c9065a32bc19188c504d615d45a5866f0cda132c47488d10b6a027404c8d410b5a15d403e807b00fe23642c184cf11721efc5004d418a3e052a56ac2d71a0a031c56a4d1b833e1622166c2cd03f60b1a5ddc65f1436174255ccab91775344e2ff85ce99df1bfc0654ce399c611a2676c78f08d1338603e807b00fe143428188dd0aca236265eca1510562d7a64cc50d18d12eee04e809b0bfa17fc5dd4c69877e173436b881d0d05315e50d8b2a97cf23542b58cee97cb1e643a18a0e975309a41358ba911812f7e23f8bef1ab92cce47288e11666305427b8bb311ba2f7c4784bd58c56177c121869e9667305446e854911c2305432f880315d2202c50a880515462f9c45c8be50b66343c2e88bd511ba16cc0ea8b3315d2295c43f808f106e12d425d85dd15da120c24082450c522af43648c2383061bca60aca050ae92f9e470865f10062ba446e8be51a1e197c40687c51006295c4028aa3153e16cc43f808f00fa01ec41b807f0b9a17441148be711b219bc4788b5f178618240158abd0c560154503879113e2060c0bc8b7d17fb11a42c64be78cbe200c5748a57100a16cc43f808f106e11fc6ae8d67180a1e6425a824701ca03840de833497cb234423b8b3309692f8e33788d897bf152443f808f106e197c4028803101a2a7c5408a570f8a2f0c3418b5f00562af430586090c56324c3e94bd5917a2f0606a84a49747174432c8294951b2ccc569424986a20b7c0318b5102c6059c185838d0cf60924546829e96a30b7c15048138cb6204a57bc2470a92321423b8183184612d2576ca2915d23382563c43b02e201a2536c48518ad058627a867d031205840a049f98a8a197c4028803101a30143ce879714ae1f141e083bf1a121a8463b858702fe091c4fc4a2389e213a40bf81511745280623c89ea93f716543778d330ba122863048b508ec30c4418b834d0ec22cc2233c4670b0e162423281550fa521ee46080150026005c40048778a3634fa439c029004e1752437c0550fd21832435c5c71a651f1e45c8015002e004c3e3438384d20e0a006c00d14450cce006833290cf003468d4863801a31a2041c00d010502060068080807f003401f4085801a0212020c00d0081216e00688a0808700340214857801a2f92429c00d17c51ce60068738909f00345ef484b801a27ea423c00d14d901a60068068907f2a043cc8683185e0e7c288850d182920e621c83c89063154c34e480982ca050210ac22d04291a9e196837b0d4d1fee335867106dd1fb60b581b28ccf0bac33346f58a8a1aa652388808ccf) (q (ReplayFast.packedGroup 6 0x1f4a691c35105892c662a98b8a958f1a7c54e8b1880af015c563433380ae0cca433c05710cd005602b80148027015c009401780ae005a42bc05710ad214e02b88528e73015c39c484b80ae212a423c057108d012602b804880d3015c0344d1384560e1a687c47713d5341623d847d1425338e0eb8a2504560a42670c5b30b99336e02b85270a4601a2006c0d500193326335866f137504c637381310de532d62da8d12994f0ba46214ca580ae005c6524c9d948e3572006c0571a7a0a8c006823302e20ce264cc0d105da0a82645c65f101a1f144018a57100a2a042a484770a1a2d7c6178589162631dc3508179048e233263fc50d171d31a62628c53816603fa622c0570a5214b40344c35972a2812611c01b020127e627c847913f128de0c88a368c9b16ac32685a8983716cc5954c1982ce06c2609c5030d052f8e1df83f097b3187c4944bd185aa24525e3c27117b12ef60f381d8975b06bc2d7459189de13a40c0859097530d841af8cae974b09941cb4b9984e227aa20bc50d0a92282c23b8829104e20b43cf87a915021f145ba8b6f096a1a0c3438417078205641f0860b19c52dfe41389f496d30d0c13882c096cb095c1624b61832e06641634b5980ae16640d687390ca92d5e0f88b14968f02b409c4b41877e2b9a59ac799104e1a92599cbad171d07160e2820c897b1574350818309792bde1ee861f15cd2b6e52b876b0d421a74274824708922c6255cc3bf15670f745734a9988ee2c6a546c91704e22452542c47714e3350c3414a37816e050247ac0570026219a478cc191322140c4d740f781ee1312476c1f1058923a602b8015002e004c3ff48e584aa218a470c0fd0989218e02b886291bb0b5c68248898bc6222246ac60316c91d8618c876091a316cc63442cb804e0b2a19ac03b0669051e1358146919b024c5de48c990d2314a462c5bb16c1230601d8d2291730b946b245658996339a0e3c225038d115e1268c7e842b115c2b241cd839a08523ddc057002a004c00b87ba90ff015c5e8400f816e003a435c0571565218e00a8862909f2a14334483784e20af23e5c2df06ba0b123dfc2710e811cb61a18b628db3337c61b468d81f20b8c164405780ae23821f7c50d17910236188808c8567153456841cb81aa0bbc15141b786221a120a5c2eb053d04ae2d98c98822f126c05d82a681370c3404cc2fb0d09023e52e8aa3011d01660f782c480af1f2c02c88f50ce6026447888e900ae17fc27b86d911d9015e04c88f111d217fc02b88e50b66045a02bc05911ea19ac02b409980b22d0202bc8f111a2016447a88ed1572015c46e865f100a2a045dc40978032072c427408f9836124a03fc269057901f62dc81b90b9d01ee1ae8b1480b70c8c5a3405996d2200c52b880b142a2014540807f00fa01ec3468caf00ae2374464887f011e20dc02d8bf1012e239402c88c1013223c4664812d0dc50266172809b013204ac350833d0d720e52095c05711ba01f403d807f0a8a2f8a02cc8ed00b62da4402807f00fa01ec3468caf04d623942d9879900ae23744018a57012e016445c8aa705ae0fac5f889fd0eaa21fc0478343110227d415d8b630a8a30a430f8b3513e20e7c54c8731177605f46818308812f015c04b88dc80b7015c46e8b691006295c462805b012f153456888e480b723b403f807d00f61a34657805711ba016445c82d716d22014540867111e234bc617880d0f8a2a8440189fd14ae202c50a8aa7119221fc04788370256182402a86eb140e1e4439680971182016c18688e510d604b44f8819f0a9e16343508469194e0fbc1f68bbb0bba07540f5412d8c561a7c1218a04812f0b5c43f808f012d04ae02b88dd185e0b5c43f808f106e0e14341830d0a22016c50388c1012f09a42ce8d6080b7026c04c82e506a20e3202cc8c900b2052c46082f111da01fc03e807b0d1a32bc16988c900b2016c46a812b16d2200c4fe8805154e026c04c8097025a074c10081e305720af419e80dd071a304c092414b80b623544688b691006295c4028a5d00ae23744648099012e0b9c07c8125017623341df82c709360cf428688e50d3e23c435c8a7082572ea41348c451181016e4688b6910062ba452b807f00fa01ec3468caf00ae23742a4847718e22af434e8a9502560acc0c1824704d6016a095c47700ae23742a48b6910062ba452b880510fe023c55e869d0f3216cc2da8af680b32da4401880b142a1a3402b88dd0136025c02c812b099a2354466854902960b3c51b87bf036e16e40f0820111ca078c5ac4a3795d2120c56d47bf82960b3c02b88dd0256133446a854916d2200c57488cd199e041452b880b15fa232443f88370d861b1436e8035196a1efc4788abd10fe026c04c808f067a32dc5ab838c8f7f2da44028a81153e01fc03e807b0d1a32bc02b88dd011e20dc6978cda8297015c46e807f00fa01ec3468caf16d2200c09584cd11aa152457488cd199e1efc245810516fe052a3dfc05711ba15245748a5710fe023c41b865b04de09b455e869d152a12dc36482471845052e02b88dd0a922da44018ae9100a2a9c346814b00fe01f403d8caf10fe016441b81d303c20a4414a81b702b230d20a5c8ed0136025c10088e503c62a32096c2690136026404b84d3052a0c3405d838d178e0492095cb69100627f44028aa700fe) (ReplayFast.packedGroup 6 0x4c47487b50fea16d42ff8dbc823b04846eb804506b21af433a8d11067a0ec45d384f51b6a1be4268804904ce0b946e9865f100a200c5518a57102e1a7c6e6861d03a61954100847110c501166eb867502423444700836f0116095c129824b02ca37cc1bc80451a220dbc0458581094a092c129808b067a0ec440384c718a6047410081d31bc138066eb86750242372c19e83b11c0214fc701cdd10d4237764148595153e3772700cd11067a0ec47008dd11ba6380c25284d70cbe37345d382e7100a200c0e984f50eaa295c097869f0d420a8c6e2861f12b627746f589289c0736d45d384f49c030d641d88c511c021284024826705ca2e1c19e8dd30cbe20144058aa30eaa285440b8dcd03a608040f188630586132415183d107ca010c2ee80b912b2275c493812f1bd5380626284c311ea03ec1f280429bff25c430f896e9baf344433a836d02ca0cf429f83b11ba636fc1b44d11811234420b2c08b0fca059427a4a3b9016169632f897282cb04840438db5094a092c1298257011619d4245833d0762136c6ff80450b0a132c6fb86bd086616941e4801b028205240b28a731475334e3e886d70f06202c33289871352334c4ea4a3b970e374c32f88051016200c5518a8115fa285452b88171a1a377c6e685cd004e08a46eb88890c12256c49487b70af9011619e83b11be60de46e9865f100a202c4018aa315fa295c40b86a10d3e37340e98201008a01242668dc50c3e261451d89a69bff19d419e83b106d2374c32f880510062a8c52b8dd51bad37f64ee861f13ad37d617782a09be710cc23a41218cfa04826edc9e712e50f366f988170d4220a454f86611bb50486337812103261a8a090c121079a37d427a4dfb84d60f746744df58cea066419e83b11bea005c1e54df58a7e158c6e886a11052209c54f8a810cbe26644e689db13c231fc4e14def8d7219526f6c1d3040136d605a8dee97bb2b5c3ad865c86d319d44bb41218cde095c33a824b010e36d419e83b11ba60da46f683591bee37d429f8dbf0cde19d45ee899d13ca24bc4a48121138d37d61e686a309e937b61d886750cde374c1e686a309ea14fc6fa8dbf102f223c4f246a387960f3c00d881686d319d46f68dfb0d460da26dac433079d1a8e29f8df10cea19bc19e83b11ba60bac14f81d31b6a1a8c32f4dfb8cea37b41b48df1010e0f3427a82eb07960a8400d8dee9be3092c12b8d6506ee10cc32a4ded84a60f3419e83b106b20f3c0328df11bda13d26f8ca3714d137b633a866f1ba625dc29f8dbe8673019403383389b9719f46f68d111b960052688c199032634426e5c6791b9537866e68db49b9737b43f28675010e007400c83b107920194219814109ea37c40e9853f0cde2e1c1258257067a19540ee8dd31b96158435f83591bfa1a8441485950ba2255c49f89cf1bf624926e5cb871b961a846f088289bfb19bc5ee89e3129227944978dfb8622134a6fccd5b0cc11a8e5c3880510062a8c52b85d11b9e1a8a6dac9d113be36d44f14df78d7a19526e9cdd313c537d63e48a570d4225da6f9c7c90dae295c40586a10cc2278a6f8cdf10332064c27a4df1802a21ac12781d09bdf058c0a04ded811219f4045867506de007400c833d07620f240328067085e050427a86790cde14fc2b98219170e374435081ef1ba620a40e887d703a62eec6ef4deb84d62b5a010c0210cbd37a62dd85da9bcf35946f2c2df053d378e4a88477129d36de6db89929bc316543eb85d11bbf272c4d189c913020f744624ddd8cbe376e4ed89cd111227821bcc37d06f219526ecc2ed1a79375e4ee8d7d13ad375634f8dcf111225c26e9c9db139a27544f08d7d159e22226e8c9e313ca197c50d888e9b9b2e1c6e68dcf1776327e64f89da9b9f272c30f89c89b9b1a7c4148595153e174432f89cc9b972eec4e84dc98d7e19526e3c9e5135615244e24db99b72268a6e2c9bf0a9226922efc5df130a0f744d34b87970e272c2dd89c899d726b44e38ceb1339370e4d485491385370613082389b7f2aec3504dbd8d4236ee56785cc9b7315244de4db78a1a26f26dac5b5177534a634189650a1a25aa630cd290eda0d246304db394260ae26d8c60904561f4a6d7c06500ce0cea5d6c6bd175936b65028a530cc10cfe19f834113e136ae2b685690ff300543fc4d0b8d7a342a6d4c433086e16c26d3c25b06b20e526bbc0691aca35da6d2c3150d15368e13c876c9b4313345e04d9f899a367406a84a5086e215c199876783be0a9a1a7c0790ece0d3a6cec0d514d530ce0998c329b37046c6294d9981f2133c2624d978e1604e2417c4a7105e03626cac19d101a1f142c64d93849619526c8c1670365363e32a85fd16551fe600980170ff136361ad886b05be0d6447a82c89b171c9c3734d8982d206c200fc0170026005400f44618d621aba204c63911c90ebe204846108660eba6c3c32b036532ee1f98cbb07ed361617088ec9b072a046074d7f86ba35fa6c0c4d1188a12926bfc6b30d5d33a623b8bc49077189c41d4425884a33a26bdc61f0b762e2a6bbc0d1054135ce28184ee9acb0cac19480689ac711e427c8b229ac3034c0344d5b91fa0b54499418f8b62063c2d34a558c3e295444e4d5983ba0a7a6a7c80515020c4413584df0af9353628487d29a9719442d5431f86420c7c0344d4187f6))))) (q (q (q (ReplayFast.packedGroup 6 0x266423b89a88243048406c867d0cf201140b283b1097f25b44ba8a3b12e105961d886790cea374429f81650ae615dc00b8b57097e217a0b2c3b11ba214fc0b2858110ce38bc32f8e33100a2a04343842d0d09048633a80d90cfa19e402283b1173e0da42b18567002e14fc09084f3059e23b25cfc0d90cfa01142b18567002e19e433a853f07622d5c5cf4a3b8bfe28ec36b888484b307c412c4e4b9b9e2c92724c477164d38f6492892d1c7a24a2229c45308be1952719cb870cbe20144058803101a2a8c57e8a1514ae1f146868ddf0d3a17345dd8889048e182c3408027114e269c4c28e331381391e4ed89e11c7a27323c0c6bd0f01391670a893881b319f406c4e43863a3762720c96d0bfe25c2717c9e113ca275c4d589dd1312197c2dd8e2e9c7f14344cb4e3d911227b45a14e3b825a1f4a71cce23020138de6e78e049c6b130c1e888c49c67324c2334e3181ce30ea717c61f14a62b92716c4d1178138ae4ac81b7124d38a66b2814a854b02ec15240b7816e00fa713c95f12aa14344a74e258d7a387a711c1971c45370e6e189e29c47064427a4c7d98fa267270fc5671c3e13d2710c5990725387e0c485ac9c3b034c6c04041807e01040bd4e1b92aa15244a84e1985c20a7a70bc17f02752de64d28b79121508fe1838303047e0832521ca431081385649a8b271281384e1ee85bb04e22f123fbc38f07260bc43fb4e119b160762707c02102b61e72704c2711289286650c8660816702cc01f4e0785a60b5c47c4e0592ae27d449f4dd592b222044a04dc983be0a7a090c12112e5036633c80d8994f0c441834bcf9356275c5938988951b2f3c54640d98cde03621e5c343126d086e47a82c682430f2c33040d98cea048406c853f008a0ec41e4806704362e7e2798dd0959f2e54352485f92ba27344ed89e1128a17fc4408acf1109086e2b085630ace14fc16688f504ba07c458a82c5059e0ba41b4885f12e60064330821b1006096452b8b9e81b319d4090804501b12a961a18942879720144018aa314ae1a744b8896d0c3e22244eb40d98a7e0ec41e483cb00ca10646e880d909e7374c25fc65f043320144018aa314ae086440b86a081b314fc43382cd194e14fc43384bf09e6036425248678b022e1c32f88051016200c54f8aa315fa295c68686a10d3a373c5dd85cd004e08a46fe8889114e256c4d389d3138200ac5e18c3681b315cc2bb83e7098e03ec4338d8501b12a264af8343128d205e70683431c1d07ee4e889df13ca205c4f68b8e8243048421b83c88243375433a8045076204845d383c90796381427a8065086628dc7038aa509a207ec1338dd31bee197c6e488051016200c5518a1514ae377c10c88891c1a0d0c4ad41fb93c6252440b89130dae0b5451941219c0a0f2c1d88ba7079213d46e88dd30242197c402880b10062a8c540875515fa285452b89fd1a1a086470681fb099a377c444895b134e2bec4e041fb825e1fdc0fd421992be275c4ee89470c3e27d20fdc267083207446d7838d059e2b8470841d19c1a1ef4175830d1c122fac4ab41219ba2374c5c384f500ca28dc0978067094a048426280b5010e0624040865f043220144058aa315021d5450a8ddf1776074c0e881fb15120c346d78e0912be2fac4a34e099c1a22f47044e119c1a3844707ce0f12ad3836706893e9c2309c41a18beb13ea30ec40c8cb9153a0c5461480370fa5383e444895a9c1b250c45688849c0f13d42d4818902412a962658aa49c0b2e9c1e484f500ca38126eace071baa0ec433a8369174e0f2421b84f5025e374c32f880510162a8c5408755142a377c4ba8e0b970e17344568e0311121a04704cbeb12b5381e0228e069bab0ec433a8369008a2e9c1e48065086e13d451b84c907a2381c6e98dd512e9374e4ae89450686374a6eacb870cbe201440588031546285452b88951baa1a6c44b85d912b1381e1e48065174e10dc27a8e05946e0b32701c96d171e25c2700c93f05a624926f9c9a70a92270263acc751345011633e80449bc325742be892a9bbb266c23b89aa9b9b265c4ce8d7d1329364e0448e0096eb0b8415146bf92a2039c47d437d86f60df42d7449f893e2dd21bbc2e30545011633c8044843b06540c980b90101011610e84f30089092e12b8d92843b19d4022843719e6378424e84c30762149428d8dd10496336c27b833d07920074701821d06ee194c6e98dcd1b8a197c0e98805100608e45408a57061a35f434389dc86ef08746e886bf1ba20cf41328dc906ed1afe19e86bf1b92098c32a4dc98c3a377434f424b808a378433a852519b6146c1d8808b04ae093c1258df306ef0cf46e88dc91b9a1c5c0e983769c03022c1b74df184ca37ba6f0c045086e0f3a022c6790089375e49f82d51211372e5ca8d7c86ef0ddc11c4dbd9afa2564135831119fe06da688c95d125609ac1814bef972a23125ecc5bb17de35f257bc80314ae1be64b88d7d12dd011633e804482cb14fc0b243cd8c3e1a920b2c3b11c05011633780448243048427a411d97b2249a022cd110cea04741b7825702ca01141258dd70d7a19542cc853f079916064e689db13c2261c4d489d50bfe2bda1e6c24b067a0ec46e983cd059e0e5c6f88dbf06f32524169892e824336d4252411d808a375c33a8d111b960cf41d88359023a14fc2b187f9002e) (ReplayFast.packedGroup 6 0x38ac4028aa30bfe21cc5408b431006295c372861f1c6e35f42fa82f51185103e4028a8112b6098c207868882c3336c4018a57100a2a04551881700d2058465a8b4303a60c3470c88bd05d6306a0b0c8051502256c1318161081f099c4b842638c16335a0b0c4a91be614fc54781dd03fe0a6c3fa840f087a0584328839712e108e64028aa3008a19f44018a570dca2a0454f84db043e098c61f86890bfe32d45a181d3061a08e410185f5023a1a6c6de46899006295c4058a15100a2a0447388a710da274c4c2895b12521d1c0968689100a2a042be84f704d60c443a3886d11ce1d54553848b0b0a2b543db865112e230840a882cf05ae0c0c486833d1aad30fe033821f1006295c4028a8103be2a3c5a1830d1c3238a460dcdd30df12a3e4018a57101628544028a8111ce229c43689d312b61d1c0968a8f1cc615342a78cdf0fa52a3e4c289d310162854652851b0092128c26589a707ba2b040f18a8e95ab202c50a853f12e21af46fb85a70c3a132c57289a6951f080417589708d13398c2a6854f1c8d045e33c8b8709b6045c43288df113e27246e789811396273c4c9865f100a202c4018a810dca285452b889d118a04446be824308960f5c0c388c10abe1cc43c3850d17721a1c303860518ce100c71741178cf22e1c26d867d0cbe20144058803022e2a8c50a8a5710ea22bc47789d713ba26244cd895f183622744628d7d16020efc59e86031cbd045e5c38805101630fc5518a5d15022bf456a8b87100a2a8c61f83c11006295c4058a151502297413d81171cae398c2a6854f19be31fc5dc8a8f11ce229c4e9860b1c75045e13d880515022a8c61f8b870b0a045c65a8b43171e089c34441178b0a20145518c3f170e26145808b2b03a608a408b4ad59cb63984286898512522cac6978ad49cc726fc4e0886111b638da730c5ff10e62cac4658e371305397e12181b9089634ac72f8cb6822f09ec5c38805022e1a2461fc995132e233c42a8e368d132014551868910e62cac46589831c6e2612344c517100a2a8c1e0880314ae202c50a87550bfe1a04473886d13a626144ad8b310dce30fc0968a270e5e1c9c68181d904ee0c0208bca8114ba2e3c3448e03130a265c17583bf022d397e6408e0e95ab17fc304868111ce21b44c28997077e145c56a8a071cbb1b7c3c780351975396e5518a5d15022e3c3438985132e24a451383bf051e126a72ccd2f1661395e4028a81129a253c4aa8e2712b204ac3438609100a29744a6894f1092230c1df849b02b2344a72ac6bd14e5394e17881af072d3946175887e9837275c4c48c1b13351ff6408850d0ff937b66f68b00972b27544ed861f11d621c4223869d172a0482727c62907c21762726c609078227b45dc4e47985e1f4a71fc63704be0d4c5ac83929c7b10b42e6474795022a8c304874719c138e601d80390bb930fe2d9880515460f044018a57101628540968a4b1502297434d8187140a176401c844b187e157a6b6c42b0d052f9e18c8be6973b14443048682808b0ec45ce8044987f15744f88a07143f145c6b6868687830f0430485cc8ebf1b3c3af869d0d42189461b831a888f1a7441386e5150220a42ca8b33196a22245a18a1f0852089c0ae8447187e040a71bc8051016200c5518a81142a295c65a8889171e2d0c462812d1afa089c214815d1a5538ce5518a81117912be22584af074a0f8a717cd370bf12ff63c88bfc9c4b132c2514d8d8d7a0b7c239865308e235946c6838e9c4736341634e0b92b2187c4ad4df3819e12a26e9c897129503ce079803e9ba3246c16989349aef24741698936902f035c40b4cf38da21e446794d4b862209ac1804cf387e60fd4211846a99a715743524ca58a3638b2633c313062a0bd46338c3697db10640344b9f867a2fb2578c787196d2b5e37285f294eb26241ee89aa947718e432a48778c721aba433c46f0ca9217e578869e902f336c25445a987b6284a1c5c5a7071616a2404c2ed1aed1a8e0098ca48b0311dc3694525899e2eb225fc4a30952035426b449d8c3e2db21d5ca95119104864ea88c513b50116022843702420f3a10dc89712ed086607a821a83f7168c1c941d18b662b92090c675008a1274090843703a233cc26141d1808a146c29284f7076219e433e81fb0b0238bc32f880510162a0450a86831bbe18242ff8df310cd05064f68cb4827f24ac4f0895d0622391a097ce3f1381036647387b6808b03640908045027e0eac33c867d00360ea41d8866f0cea374427a812f02c205047118a75059a1604717865f0432217c40288031b8a2a8c540875514ae205c0e88d7d151a256c56b892882830ec44048db50d4612940a084c9099a03fc27984be8d970b8415044f384ce0b941c641419ba2160426b8e2f0cbe20144058aa3142a377c444897104ce1b2a09fc12101b2006c1d581610cf219f41d480450282388c53a8e2309ea04bc33786750762374442f8e25086604fa1b4cd4b0b5104fe27a813f00d2098c33786751c460b346e88dd3025e389435e84f3072a118c1868d65059e38f436a8e2f19a61d5c4148385102e37ac71b85ff12b5050627a812f0cde19d433e8161076220246da81410d4613cc43b80631b020da471c885f92e638bc166865f100a202c5518a810eaa28547058dde89e71af41c986530b590486337812082cb)) (q (ReplayFast.packedGroup 6 0x82534c987077e27322a5c54b1a491c1e5348cae806f00dc38344418a1a11dc4028803101a2a7c52e8ae90f8a2f0c5b78cc718e233942c3858908823aaa756c38f072a0c7c6b2823702d20cea755c177020e2332754c5bb1d4f252c57a891894132824487425d823222da12cc25d04b13a964e78ac513ad2f467038bd111ed108e21484230b0d3a8e4ee85b5139d2b0e4c489ab1586273a750c94d12ae07444a84e9f8b960fc274ec9a103a226f26b9c5bd1ae53a6e2fe85fa9c2f385c1834e998cb60c0a67ac4d119e93a5e4e4898115ca268a74ac7f10c5d286e32f8a1b19c13a4e4ed89cd0bfe2782748c5fd04953a3e4d6892f12921cec4894e8d802e3a2e00a803e9d132494134893e87070f741c14e2f9c5e260a743c5bb0be92bbe3508aef0d092b5656a89389cf7097c1ac8e7a9c5338a44ca47d390da229c47387d29d0b219444f88df0fa500fe021803f09913a0e4eb89cf0b66289a740c5ff125139fe07e88f49cfb0cf46be48ed86c623b26e5cdcb11890f3e21c83ce9cf70e541c7816903653346668868699ef33dc5964e79834216226d9c7391bed2fce1388bf28fe7004c00b80150fe5367e33789749ae712041ef8bc48e131c24390483f81921252313c027107d138e31384e299330cac64c4d5585de367a192c4791ae50926192824899670aec07580e91b6530366068cb288cf30342334aeb87c22baa578c0271aa9166e2cd8af0811b09ac04647f784c21fda6f8c6191be1329e1358ca69cef0b946d34127899e049a73ac56b1b312a3e35c8a8e9ba71acc6e94dab84f6376a585c2df161510762b58daa820710740814057846e015a6a1c26b0a1a350c2be4e738b6639c66ba865e9cdf188c0f48de89cdb15246034e6b814208fa5bccb7912812d3e2418b4e82c7074c15340db8e82209a05ac0b502c6036a00ec01d03c139a62d983bf1ccf33dc2494c8d991a2b92732c8150d15398e12981f29c0b38144e84e61877e262a698c0131a612cee0e98b3a9cbf1e4c3b84acb877e0a8414f80bb03a62b2a72dcc7f1caf27b44424e4b90361a12723c01b01fd0f2e1e5894e9c7b26b430f89a69c6f04744974e2f930a187c4c54e2b9b9e2742714c9970c3e267270fc35f06c21a8a542c50d150931be63789a89be710a471e4de7924a16cc4934dd38c760d7c3574dbd872a0e44132833a9b4719d445e4c1b8b661434343881b0b2a0f0440a87530f3e0efc513812b0926126c305865b08f60c0c180814d0376306a325c8e30c96232a698c015002e1ed215ac5dd056a1db266ec95912a225346f18b2699b706b42d64cd785e20e52654c30d06460a4c1358960994b245c16b88fa98d709340e781f298732fec61c42338cb61252118c2330462080241fca810d0a0a0c41f46c785a61b1a633c16702d20a8262dc0a501992d5e1ac8b56917b19bc45e4b958d721a5c1cb81ab109522f602289e313ca19f44b0865f100a2a0445e892f036e19e444848bd808a27444f1865f100a2a8c54089e5172a0bac45e8ca8987f01a40ef8de698372cc45f7cc591b461b0a5f1c3bf102d2eae1e88ac0972b01144bb4b5983c636b259fc33d16692c960cc8c6a95eb09ac3b64af184be18dc5ac4ad588ee24da547c619065e1a5a525c0171a6122be5518aa718b61e6240bcb2f018e2bd440247f785d6077c100475f8e621e1c69b8b388db30a1c01040458cde0112344c2e500b22094020465192aa09ac4914447812a024c2c744458ba210ac307404589b6011433c8445139a2e544f044458cf2011472580450cf2194402286790cfa2e1c22288e3114621a44c189d312b217fc32f880510062a8c5408a5711421a245a181b7062a1d7a222c4db008a19e433e8b87088e14f432f88051016200c5518a810e8e285452b8a4b0d1238e4666869d0d42099c30e861f1c160d0c473844502c230dc4a1892913820c5435e86851b1a2eaa223c8511196261430f869d088e2fba344c60b16ce089c34246519bfa2c92325c0950122234c1ee83f488970f74458444584d60c44402880315022a9c3aa874714ae15f413186a1196e30dc398815b02a20a5c21ec1d5047d10c6226844517c50bd64508657077508e6143849682c3098c36c413f8a2e3372090c26705d61af46b2838e808b136c02288ab11d627544e6898713c216cc33c89db0bfe187c0b0892b0cfa257409f81b7077a0ed440d881d102a1f5c3848a57024217cc34f844b15e2100a0c9c8d513da34ba0b0c9d50c3e278433e895d12e60bac71987d5104e227434f89f503c60cf41628944822f126c24980c9167d011626d8679170e011446f889f1392373c4c089cb139e197c402880b10061b9450a8a57113a23146be8243089623041eb81870de61cc43c38a45167207040f58343055634dc30382230709011633c8b8709b6011445788ef13ae27744c48dfd0cbe2014405880315461b9450a8a57113a23146be8243089623041eb81870de61cc43c38a45167207040f583431a6e180c11085ce808b045c33c865f170e14fc402880315462a0452b804502c217f4323864b0c9234ec3428683061a13dc11c861b086213d433e8a37095236d40c98e1f059a1fdc60d4239900a2a042fe8685047210f433e82f4887b19f4207c9290622256a11cc67d187d05864028aa3008a2a0426d867d0472058420785ff05eb) (q (ReplayFast.packedGroup 6 0x6c633088050c3e16ec14789670e8206c423c84cb12c915ee2dd8665100a202c4018799189a28544fe8487113a23142ce85a8893b25dc33a896887371b14640839b092d10e62f484e8883b15ec2bc801486cf1a7412386a0854f0bc4543428f88fe3232022c479163101062a9849c807b0d9c00a40338872128a017c3bf11fd007e2118492802f11e42e2401590fe004e00b8015002600bc525801f0ff201143d88887002e00540098033008a1ec43da831d007a00bc52586a3003e1fe433388e90cbe200c52b804110f60bac3508db1067a22d40d987bc808b1a8c0178a4b003e1fe40098017002a197c4018a57008221ec1a18a7d117a1eba01ec02f14961a8c00f87f90026005c00a80330cce23a432f880314ae010443d87f3007a1ec44fa82a71a6100f601987f30026005c00a866711d200bc52586a31c860a3c3da40338d46005c00a8013195e00cc32f82d31006200452b8040806732bc0178a4b0d46007c3fc8017002a004c331880510062a0452b89fd007a1ebc020887b04d201142ce8032847b18742fd4033802e005400987ad0ed200cc337867d0cf223a43d887f509c627d2022ccaf005e292c351801f0ff2198c4018a57008221ec1348013002a005c01e87af13fa19f440c804506861ec2020c02f1496007c3fc8017002a004c020833d108501163518663100627f415c82bb14ae201400b801500261eb4019869f157a2a745fa80ab0f76175c3cc403d805e292c351801f0ff2198c40189fd14ae005c00a80130066136c2a28a7d0afe1a7419e8247008221ec134881911021ec401e87c705e201143ff8323033501162a2880d0f8a200c52b8805150213f4617804398ee23342c4403d8d46198c4018ae9002a005c00986950ff9007e351865f0f761fcc4018ae9100a297433a88d9005e292c00a80170026010c47a80f1003e00f43e38b09102213e423c8493077e34c201ec80315d219d446c802f149603c400f8e8d0a7e20343e2880b142a201454088f510c608f443d8017002a004c3b4803304ce00f43fa8e6f0cd623a427e8c0f0d0e1624115803f833e119a01ec6b3101a1f144028a810cea236452586330cda23a427e8c0f0b0e17f4624402f802e0054009802f003e00f420e803e807b005c01e802f003e004c745403d9a6200bc00f856111b21a6435e87f30d46005c00a8013007a133c26585970f8e20441df8479025232bc3838e5517062b7201ec02f003e005c00a801310b500be02287f90cea236423f88f510c608f443d86b50d46005c00a8013007a099c3f987bb07ba00bc65782eb04023b943e382d5155a1caa772c2eb035e394c14d8124805f1eec00b801500261ed42d986a3008a1fe433a88d908fe23d4431823d10f600bc16989ea808b1fcc35187bb008a2364764c09d1ca31e4c406865e987b359c2a98c3c9087005c00a80130d422af429f87fd807e007a153c65f1016285400a80170026210c3fe880515022a8c3d687690066309c15385110a2627c403c8a070fde182c3428227144a32d43164843825a1eea3fec6290f750a9e6138015002e004c32f880d0f8a202c50a880515021da40198b8f0d061a1c3fa822b0f7604b4233854510850a3e32f88051502297455185850026005400b88110ffa0efc343879d09360c3405d849103a60a3c6578e51054d36c62c28013002a005c3d68769006620443fe8abb0d42309c1a4865f100a203454f8a810f8a2f0c5dc868718ee36c271ac99d0a1a2792693c0c5092906c633087a5101614fc50a8e3482d7169c2d7816b036117061ff86210be50f1613489fd0eda1b1c15c8487090a349a192c8d70cea23ca003ca8114ba11e45b88683092608ac0ac842b16621b3c02a87010eee1fa4192800701960a1476485c10f31001e00380a307890c9652e8479092610ac3cb83bf0766183476480cb014602843cc85e906493b2652e84930856323c76486c29dc715242a089490cea24ea65eccbd15c9392e69a8e4a9dc3081c1804ed18cf625c2761ced112e931f64d0847713212fde63e867517ee3b0c4c6421b8436252a456c8ad128d3b7e5b186bf057d224644889e49dbb26c44dc85ff13693b6e54d84971db326241df89ce9daf154c4b34bf79d862fda76ac9750a062592769c21b16c506d62b585a680f707c403d418982d206240da4ed189fa19f44b440ff898e130c0cb80fe9b97252c4b8896f0436372a6e4cdc900d103fe62980ff094a006c29983c89d9f0f5c1ed89f29cf313fc73c4ecd87360f8a478c8f11372271427c899a9d970b4c1348a008b8335442e0860c9d9334b4136860d0b87170c3cc4b3b9676125a763c5b316cd294e32f8a5315813b163fb80689d8711e423b899e9d831acc53947679aca1d9c0344ebf85ae09bc05e82949d7b2a8c65a81d511aa2a042da8b8f168637cc14183190f321b9c53687b688ab115422f85ae9d77028c0ac8a029d73254c0db8920811b2574046892a9d6f0f440f185e09d6b040c10585f69cc3267473089d094d329a44cc4eb3944a25b2383c8f510c61c1a758c13b047d3abe30286070dcd1fd600b8013002a1fd266bc1a719ad3aae3c984b89d1b004c7464ea9827606ec1834e7384e239ca14ec93905a6247a074c6e716621b2414e80e91a41349609d8306845b3aa44b84217845a085a14ec6e30d8603a414e4ce5877e) (ReplayFast.packedGroup 6 0x153c68d400794ba001c54d48af8cae196c45743b7990e173c2e681d5076d339e0d485ac99b709c436486c50de60cfc7704b798a7e130a5aec5b316b90f1616983c48b8312b45bc4143804a3aea020c5bb0081033e2dd85c08103033c04040fb81f6020200dc01b0285006600c8142820300640804cd38d6216b2660c47912c92de65bc8e15096e2c9c07388fe995f38d44e34b2d8a1a2cb264ccb2f1215209641280590101322623b8a94990713c4660840498db195c341848d0b9903460688b0a8883200c2208a5706cd319e0aa815d0b110dde06a83768fe713f43f94c4b8c3a13dc5d84c498a221a0a61ec07500ee18b2566cacd05212f664df8c83138d2f2e49e8ee312711fb61cb838f031a1fb2228c34319590f9e1f38451011205aa5d7c3ff1a812e96135877096bb0f745ae8b26970719ac4bb45a18b4221fa5b9c52f108d2d2650a8dde963326cc23c899495ef26c423c899281ff130c26380ff032e314c2534ab7927211fc49d43cb87962672543c3bf13050e0e23f838294f71b5c5134a4b8112021c31e40b981720202518cc891249279e1b0839291eb2584135892e91d30d0c1e648d9835e1af41cb48bd810e39ea11ac43b046a1ce430d489784be0d7c1ca48958d2e0dcc22948878eda1f243cd8a27051a125a43fc693174a214a43dc1af0d720bb419683971932099442588531085218e2df879903861772017c02f1201216e2958b4890870cb4417c6bb0d2d204648f8bcb0a9219d449745718ade15c400a48019d561dc23ffc2d713c518de31a863700290ede36283b7140d1ff627b87688ff3066400a417181a605c4252436d8112022c1b647f58a8a25aa3f9c545175d1f1e63381b28f7711e454d84930776031405f8c6c8f6b2014405880315021d1c50a8a570d0a1a1c096860b1a991ec631583450d3d1ebe27e8cfb181d1eb649e888112a91da635e8cda8e5716f4625470786c20d7c00a46f986ea3622351c0d70a5a129234ac87310c90d561aa80148a6f278c4d48c3d136d12c6034853704c2394a041c91305aa2522040c0810105021617588b51aca3722041c085010600521b5c31f06aa0e4a0d8ccb719a627c206dc2e31885005e499836b0d4624cc00b89750ce2252c138866b12ee086c336897106d625bc06d86f8802f005c33f81b112e219cc34a41b1802e06c458f87068363258c33f84b112ce13dc76a84fd12d634fc395801703611cae26586b114ee15ac2d5818b1b351c1e5c7896c86d7005c1b5894b0ce219f44b486770d2b06c44b1436b86d625ba2bdc6b10ad61aba1b5c57b067a0dac4bb867512d211e44b286570962259c00b86611016285434a86d58d62132c2b584c316e61aba34ac0170cc22014540836b12ee19cc33589750cea25a44b584fd1c0515ee1b589770cd625d42bd867512d211e44b2867312e2196c2588967002e24cc463888d109a2d8c15d80dd12de29dc0f3896b0cc229b427e8805109e2a0418a8eaf181d15ee00b8a3086d7196c25880171266231c44688970d2a200c52b89fd06d62a7461d881901562fd408289630d3215ec33686f88d2b005c33144b1802e24cc34a89690cea19f44bb894b0daa28bc52b89fd110212c461d46d592661a54351c9690cfa252c1388675043619e44b8897717b225ba34ac695126611fc35189770cee19cc4a5897104e21d044b746a38aa61a8c33d86d51052333236ac0170da91a8e2a98017148e225234ac01714dd199e53d8c3a8bd30f9c403801b105d005e00b89771266279c6ad866701aa072c0ef8d810d2a25d433686710cde35544b8894b12d2259c5c485e908fe2fca34ac9e71ab6199c06a81cb03be36044b582cf1a7a0c3434a896909fa2ffa34ac9e7059e1a8a333c9e7059e259433389750d2a1a8e33c865f12e22014719896c8d2b2594333896908f23b544b1879d077e25b2333c01712ee24cc33686710cde25c44a5821b12d217a413884790ede20a437c45d781aa134467345a988f229c200bcd5b13ce24cc33989710bd219dc4a582710cd625d416780170b52175a2f4c5bb12dd005e33989710cea25a449989e71ab60b3c4ba827112d6005c4b28d3d0bd213344b685b50bad17a606a8bc1094e10dc0b88538802f13f449982710cbe201400b896c8b53356c26785a88baf19cc4b8867512d2259c23f876d0f921e6c2eb82a3039602ec54d89648baf074c65a896c8b5324cc4f38d5b059e252c138800d12ca16a433a89691daa11e44b789631cd225b22d4c977059e356c4f3800d12ca16a44b486790ac205d46e545a99266356c4b7821b12ee252c13884790b5220a43b785b312d916a64a5896f118e22344268d170d3e29f43508d5d0c5625ac29f855912ce1bcc26784c501ba16a455b400d9782367421b800c8b5309c44fe8b690bae079c536876c836315ec4bb89330cc2200c52b89fd03621be453e86a11aba19ec4b5853f12ce252c2678cb1187506c64b789770cc2200c52b880b142a24cc10d867b12e2333444e8545056206c44b5457b92ea25bc4bb8933118e213447e8d5b1bf216a4402880b100625a45408755142a295c4fe896d0e8e04b42f4821b0cf625c42bd82b1113917a64bb896f1a2e24cc463888d109a1be46be86a10cf615644a586e313e209c4769826316621cc40f38315026608fa2d4c9770cf219f410d8af70cc1)))) (q (q (ReplayFast.packedGroup 6 0x1dc305880313fa20145408b8715f23b4c33a86b31dba22640bb868706160c341e2853f0a8e19dc770840f19be08ec3e986390d5e0cf41ae88ad05aa07a45b143c581b22afc33a865f100a2a0444c8687061a20343e28589033a19dc760840e80ef2afc57b8b870cfe372c1ed84651122176433a844f1132161a01fcb8715ee19fc06c8abf0492197c4058a151c7220343e2880515022be44e5860705ee224433a8edd09fa1a1c1e2803f00ee150c23343c593962bdc33f80d9157e092432f880515020bdc44886751dba13f4343830d0d66202c50a8e6f115a099c6b6403f93962bdc33f80d9157e092432f880515020bdc44886751dba13f43438607170e202c50a8e39101a1f1457c83c5007e16221e2c67f01b22afc12482f711223b4c32f86751dba201454085470cee305466f8ee085ef272c30388df0cbe200c52b880b142a20143728a8115ee2e1c57c8ed31b96373c44e88c5180e35f4602824307ae34ac4608cdf0ebd0ac6158879882ef150427e81768477374c3598af7170e1c1c00a86af0c3a17641e884c903161ef20bbc805100620345408ae90f8a1a1c115879708fe12dc6338589088e1e64275817701522cc417b8d9681b3099c11d853f049219fc32f880315d20f1452b88910d420cf434e861d0d7a17f46fb84730b3204841c98395039e0b3c17280d911590f1629f8af70cfe19d42b58edd0f460c2a11dc6bd15ee2e1c2fe867f047619d46e98edd0492197c402880b150228541338ee5002a1c1c0d489e70d5e0c3430e868716e22b9427b824d1a820c2a11dc3c5035206b411d833d04ce19fc4488bad15ee2e1c57c85fd0092197c4058803142a295c71c869f0d4235f430e8dcf11ce37dc6d1847308e23b74034801510d615641a987f7081e3a2a11dc2670cfe22445d681910d7a2bdc5c38ed30bfa08ec16782d7071e073c1868d65063a11cc7708df70c3a368c76e82490cbe201440588031502285452b86871b961ec434f8509068e305211dc3c5035a06a4133867f11221af42c28af7170e2be4769855708e611c403481210492005410f81cf0cd208ec402880b10062a0450a8a5713fa38e4524886711ce272c3da830d06320e3c1c882e51c0622b23dac80b142a2e1c33f88911006295c57b8a491c722be46d18edd0f6a017c33f889115ee2be43da834b068e22b477082e511d9219e2ff8c070c3e35f446288df15ca061c695855f0b231424616455784ce19fc44886bd1da617f46fb86610c3a368c40288030f4a3b741248a8114ae155c75585590d3e0c2c2c885a709ee1a1c186838f05ca0bac45681cf06920c6460a43c584ce1af433f83c507260e5456e830d059e0b940e788ad01b216b4269c4f7109d03665d68191061a09a446e867f1122161457c8ed308e60c7c77086690686353c42784d314322a7c67f822902b603621e2c2670cfe22444338663067a099c33f8891175a064435e8b8715f217f44018a570d421a7c54e861d1b9e37dc2ff8da308e2229c47389d31dba085c2ac88ad1d160f141868a73039d219e19e8bad03221af42fe867f059e0b5416b8397115a073c186821708e2219c62585ac975b1af433f81af1d5e09342688eeb1dce33d45d6806704ca13dc23882a71ca6085c1868d65115a3ba44274eeb835e1af4775857106be0a9a775c67f112217f435e81af0a7e099c15384531ca60cf410b81990d4222b400a882904962a7c23986611aca3ba616981ce9d5f04146d180a3849219fc32f8805150229745c38af91dba2dc42818479153639c43ce815901460a141df80cb1396237c37f8eae9dcf311467a4ee588e228ea204c2eb04ce0d745ab8b1d00360b140d484089dc711fc4f5464583521af4322847306d5017623c83bf00b93b864ad85ff12ad3b4e304860513953aee2b4856d00293aae3318a59106121b62ff8609114e239c436816112b5164632f8a9f0cfe3b746028abf0996133c12681910a0611e43ce83bf0b2128ee3598a3a9d1b02145ab82e514f2016407e80fb002a0f941e38a9695ef27242ff89d28f7703c43a087a68b231ecc12689c9170e2bdc33f8edd1396181430388df10ca227c749865f1ce220144058a5d142a1eec54d81c304ee03142ed86cf0bca1c442c845c384e6170a740c43508e92afe55f89bc982b30544e5860b0fa5305630385ff1d09219e6b2837310cd2afe2ff89c0872317fc30588e71a36274a1acc55d18290c2e4d385ff134509364cb85ff132509264c285ff1301085e1ac835b0029073e7408924832324342ff8908816f1af46b28391071e06b41328068803715c43574019863a092416f8351157e0b1400c830b049a073c10b8ad88033006c0c88018803702dc0c8801a963b1ad458e49e78352279a524cad10c522922745c80314ae345c3da4e7b877e195c5dd8b2b03ae075462c86dd166210b4213849b07ee031c01a41a582f2069271dc65f15062f9a70ac4cf13d1380e16982691031372e3148a4c841f06bc35e82a68393083c0e44dc983061a826d8c19502011b6e27e85410db603c26cdc79b092922be0ea88af1a5936260d782e70729361e13386b306ba2b246b68add0316361a6b6c35d1a9b0b941c74d41899616aa009c769035a117c592839304ae004a591c517018a2c8a698c663100a2a0428a8d6d093d346e3a38e3a99f7153c0bc8588990f) (ReplayFast.packedGroup 6 0x1d545408b430b8e08fc3cc873509061204005407395020c4403985571b4616f4527889b09bd16f654083110cfe1a1c478848b036e10b40668229004e049c3aa8aa704d624144d782d7184a347459786cf0dce16f440187110e4e2d0c52b81db17e23aa22deca81036e0c44343842d019a08a401381270eaa2a9c13582d7184a1b3c37587b710de1c4439a8b2f03aa08fc401813b14ae2fc22abca8100e60c443438da316a901ce2c285bd00e6220c26f8da31209137e0668a81036e08a41888687085a009c093855680e7033454081b704520c44343842d004e049c553826b05ae237461284df0f6e1b9c03988e28b7b033401381270eaa2a04551831104d622ac6d189b7139a261c4ea81d703aa1cac2d98799114229b461987330dce08fc2848b4c8aaf142447186e689bf033454081b704520c44343842d004e049c553826b05ae309433087b71016137c50a8347186e0d140df8e39119114de169893d1266083c703422584ce071e35e8d88819b2a9c1358311052e2a04343815b09ee06dc21680bb004a2efc43e81270eaa01dc2f181c7091e029411280cd05ae042445589e3139a266469786eb13aa1cd42ab8303194e08fc61b8009038218a42de84db16aa34fc29b45bd8c522cc432b87b70e3e0acc1f088290fae17822abc4e11a29089654083110d0e06dc216887d024e1d5413586fd0e021c2c3678d2f044a32e44e88307068e138409d41c7954e09ac188829715021a1c0ad81b7085a00945df81270f32071c16b80bd115627346a88e58838f09ac3cc8a81036e01dc2f18aa706220a5c343815b085a009443e81270eaa155c44f89d110de089465c8307139202842df85bd0d9a002c38887010e6a071c5b880cc8aaf2a04188868702b606dc2168025024e1d541358d2f1a5a1b3c37587110e021cd42ab823f0a062a045f383110d0e06dc3aa826b091e03043cc813b02fe20d20e3c345068e071c69248359a9637ac41a81c691c72a0418886870a1206dc21681270eaa09ac4714abf9a06352a533c47f135106d635884cb0c9206d24f9c8ab10e227ca515c6b10d5e1c1c772847104ca0dfc62285ac84330b9c1ae8dd30d5e18e410c48e391c606fc3cc48e389c229b40dd8ca690fb2a0443e81b6837f08a46c581be90fb19cc03b483580ea04ea093c8eb154e0c44135812701760144026806d00de013c0358e85052e075443e88350eaa2a040db8687168601dc2e387990cf2235c2708a6d0afb1ccc11f412780a20134036806f009e01ac7428a81062209ac55f88d7149e236c2be82d305ae22fc46388b7024e234c23f87990b66238a2bec31115022afc46b8a4f11b62a9c028804d00da01bc027806b1d0a15f4467826b14562bdc3cc847f14ce234a57bc5c7036d2afe54081b70cf201da533ccfd1a7d279e2fe81b691db202c57e8d0c8e1f0b4c16b88bf116e099c1ae8d888afb2a042be88eb0a06235c28688db154e0c4413588dd116e1c3c23b848f11a60a4c68c82d3117d1c3e13583110a062a040db8aa70f321c3c06082970b8e237a387c26b0f322a040db806d00d601343aa88ed0e1e1ccc09d81c7194d23b6135879910fa20d447686c91a5a237a476c5b711bd06fe2e381be87430e7c1d04429885610a434548e78a12213a470c25f0d7a06bc46c839500ae092a456c30f047d229e05d8ca8913316e4436c2770ed9063e239818e90cf06a41b5418f8a52063a072c0e501c227ca3e9c18d0d4e06ca3dec0c714c11ed65518a5d16761742255c0d309551e8e18b8cd91a651d7e07c819118a222e42b48014893b15042a4849c8aaf03340028e6a88cb0f744b1440f80d231142d3843309450f1631d8570872311fc5f2430b8352005217bc5b3077e299c5d24147924e26cc4ca81471215093648280c7131d092603b85031531091640d8829184e138a0e7c47f0aaa039425b40078a06001a0c8c56d11c105d62ee82450bb103661718d3c814701942398437031d01de720803f8cfe3a4c33f80d9157e197c4028a81007e064403b853f02ea187412486750d663b7405186af09fa09341ab86871dc20c341888dd9039d092603b8175089e00fc0c88af70cfe036455f82490cbe200c52b880b142a20145408a5d1da62244715812d0a9e30542898c2f19be1a1c0e78ee102b2390c639824c82eb01dc29f803f03222e1c57b867f01b22afc124865f1016285471c880314ae20145408ed315ca176c2ec830b07a20f6c0ba889105ee04b42a7869f0bfe182c60a886d11ce30bc66f88c10eca073c3928bbd1c862c041264175832219d4051824d099a130a03bc03f03222bdc32f880b142a2e1c03b8675078a103c05185ff0c3a18ec1268e970bb21074266817480ef2bdc33f82490cbe202c50a8b871122372c57b867f01b22afc124865f153e2f0c44882f7170e202c50a8e391006295c4028af900ee0e42207c67f01b22afc32f880d0f8a17f433a86b31dba13f42c384630477099c32a4077807e064457b867f01b22afc124865f1006295c3508c27067a060c4568b7d05ce310c185403f970e2bdc33f80d9157e092432f880b142a38e440687c51006295c4028a81153e2be401f85ff00ee08ec448840f17861a841c8886d190e19f444c440f8cfe036455f823b112215146d18edc847703641248af7157e19fc32f880b142a20343e2803f0bfe)) (q (ReplayFast.packedGroup 6 0xd643568c928b7b32d44e7899b1d463b642e845a38c7615ea2c5c2c91b620b12051c4a301460f222bcce0912b9137e6ea89d888df278c4ae89d5139a25142d98bf2814f013401c875504e227d444083431876357c40c844f17ea01e405580a70e6a1e645f58309044617c207bc19901ed010e01c83671786010a0bec3010612053c0be43258cd625220e5c0d51bb20ca46c041c789ee2ffa0b2c6b50ad616aa068c0d7109500e601c88a2812b09944294093957629f2048c2e706ba310a037c57910ed00ee2b48d98807322ac01c803b14a6227a036c811124501ae4fa8bcb0d39011e28a8bcc8047013401186e1008d013602688ea80a311c400a404f8a52342a026c06b00da013c037804d00a2232c04a809101a219a44058afd07ea0f444068aa11006295c0e588d3064a236c0498e85038e0594467853f0ad6132c47984c701ba1a8408c88c7067a11ba0e5c4ad03950c9619280d10cc6137c405880d0a7e2bf455088df02cb234c46580d10122024c04a81c707ea233c1e884c3099a059426445578c2e211a237c20f116d0c9619284de888f0004537444388b6085a192c5410a920c920e5c0d10c962bf451940d1918e072c46d80d111de137c33588f30a8a19bc46b40d181a222ec16988bf05ae22dc0e588db059e110c47985570a9211bc46988cf1a8e14344618311088d155e0e588db09bf024c04a85a30b1911be29f85491995111e049809519aa1a1a221c2670126025434c86b3043235b4192853f061a13f42c5868681a3034434c83250396236c33588ef09fa111a068c2cf0396034445b82d5117e110c47788db088e13f46d188d6888f072c22388da8887099c585832d0d72066c1cb835b1b21034647981cb11b6099c16784df117e155c47781bb065a034435c819b03be212c10b880908de110a2abc5570cbe0cf440580db15fa192a223c4470b472bfc3e144df91e6072c46d84df11860b3c15483430b4635942de855711dd16f613386b903360e5c6c981ab034e11d400a884b0495168e47981cb11b6137c46183430552099c167855711de0cb435c8617071e0e5c5ca8d93034e10d412580148aaf024c04a865f1016200c4068afd14ae1f146868abd0b1e0ec4469850d1b3a233a26fc8cb00de01b40358051009a013c7218e85038e233a221c6550c3a368c60288d683970b3c0e588bf05a60b5445d88b7118e06bc13386bd041e002c19e830d1aca0cb418e847311de097447984430b5a14fc0cc8aef1d220dba221c4f708762edc5d8425d88e61af444b83610ae200542d6843b1475072e0e588b705ae22ec12e88c6807f1af4133880510062a0452b869f067a2b741c781a9061a18dc01f868484bb232c037806d00d60144026804f0cbe202c57e8d0d0762192c74283bf119e132c58280848443214c0d6884b1085076e35a835d00f6006a0e5c2cf039622ec463806f00da01ac028804d009e099c35e820f11b21c3c19e8351061a23cc461826b1b46197c74288c911ae201440185b30eaa295c5fd830309ca1a820e5c1bf11be233c46581c78cbe0efc47641bf81aa072c0ef8d8083770cb46f2416581ba097209dc65f15062d0a093c9e51bfa3a92066c685144a31b418a831311323842050c4430b1101ce0d485a30c6e37da005c2ed11b1000e1758ad8800321f4000800300e625da001c00b10fa00040668027024e1d54540831104d6271c52781b70d0e08a421686cf037e1c443cc813b000600140dd8e1680e721f4000800b13c60334093875504d609ec05082d706f2244c112833d1a9637ac6d181bb044226ec09b8072814321f400089d110fa000418880cd154e09ac14981650142002c09381d703aa01ca0b2c31104d6002c43e8001019a049c3aa8303194e0cf40dd8221154e083c4898d1d00e722cc0138aa31b4626ec4c589d113b21b0439588a11405002e43e800113c61d545538a81062209ac13d868719be054461089c706060b5c4bb8379067a0894489400180e62a0418880010d0e06dc0668755154e09ac0b2815118420c0c65382cf05ae36ac19e81bb11fa22346218967001625b20b2ca81000206dc1888687085a03341148027024e1d5413586cf037e1c443cc813b068e223426f8003000a3aa209dca8106221a1c06687551a9637ac0dd84e1000501ce000897280e3134426781648003000403980cd0eaa2a04188868700e204ec6a581bb150206dc1888687085a03341148027024e1b9c455826b037e238c0018798827703340138a81036e0c44343842d0452049c039800100e21b3c3a78701020a2a9c1358343037e0b6c1498799091e316a038c755154e0c4433f826b04f60bcc0a4851302a230844e18303059e1af40d7833d1b7900060398755154e2a04188826b0d0e0004289850902a23084181833d04ce14dc0e38da3135d000654081b706221a1c21680cd0452009c093875504d61b3c37386eb0e221c9c39a8557037e1e6400084df000600140dd8301060e0d1c09d4003819a2a040db822906221a1c2168127004e1bac39a86e70e4e1b3c388875504d6076c5a1823f015e04ec03a817f157d000600080710006226c0ed8a4f16863ac22abc0cd004e2a040db83110d0e10b411481270d9e1c4459880730eaa09ac2c286bd035e06fc3cc82a7067a352c6f581bb015e13843db813b00e23162005c229004e) (q (ReplayFast.packedGroup 6 0x1b4c51c846b07ea043c3324cf398ae19cc4a18935099624e466dca2919af04444a04cb38b6a3b8a62bc673127a19ac4a38675127613f44a2865f100a2a0456c4439900a1e5c54084fd181e10e40bb48c18b662b040ba8bca8f870ed42e6470f8f86206c4148bc30b0e1a0c343870f084e23021d7c3e5075d2c66438892b06221a2c40d88150ede1d4c24284870606352c09a8209140528ee1038a068c8b11c423986bd02423594539818d035a21ac76245af920a0b5c126898f12fa11cc2d7882f09ee2cbc402897d131e297463989b08b5f17f430889b5136216d462b866482cb133c0d7816486f724144a982d51c620d0c138859d1149051e4ea867506ae0d7c1b0835d028e256400a8941035e06b41bf847104e2242c51d82d50e722e1c1bd85af163227aa2d7c9d50cea26cc0da8cb286f7051c0d6835f06c20054238837f1476212c4eb835d128227540d7890b05aa0dec1ba835712b208d414f8447124d051e1ab895906ba2504138835f06c2005423886390cea26cc2b8833d0d6227542d685af06e6051c622852d09a2132c38b8739121626945c382d507210dce1af8361002a0dcc02b8a3a828f0d7c1b080150c7211c435885710b5a33644eb835712b20d744ea867514e6099c72989271c0e051a1b5c357003618e400a81a90c8a16b4622852904ca0daa659cee313492d6e1fd850109d11f6617887d88d1f20343e2880314ae33ea21ac6b9196610d46658cb3086a1a3c27b8c9f0d72187434c8bd904ce0bc432a839708c606745ad865e886b1a3c30e8847086a335a659cc9f0d72187434c8cb30c3e33cc34b884704ce19546d1846308e626d45ec8cdb0a8a365432f4cf39966187c35c884b03560cc46658cda9967327c35c861d04ce0bc45ca832d108e0c8c08e86171c1619546d1826b086626cc5c38cb3132a39c4251847f099a269266dcc9f0d322f6435c82a7067a368c04989b499b337c44294cd784ce37ba66ac8471997099c7294cb7835e14ac268804f151e35842524cb38d72122c34b832d06460474705826b1b46197c5c38b191ae9328669786c0947f28fc60f4c9383c634e2645c929018e24322b4c6c90f1105ae00a856902d505be0b785b099031dac6844c699236031c47f4c678cf62b62631c31510692dae2a28b6b1101318627c8e6898bb17cc2fa83ff08020fec1038209040a31743b6879b18c21b342828d2698c321bc37985591669317613c82f90d8a1a942ac86f298b31f7c3b685f30bea09dc20083fb040a288a625c6c510de1a92620c4790f792f4e65088c69677266c4788bd295532aa459d4c3788b60b240cc886a986b03040648a22986720043ea82af158130b61b08cd698372014401872b13fa238a60ac97f1d3a26fa606c1830ec910461f2841097f32a8c2e84bf585d203cc1644bf38e0a1baa5f7c65f136d219e6fb847108e6219c00a4be591be1b025f0cc350d3d2f363688e9497971bac52281ea856b196c5148ae90569177e6f485de905f211c4174bbf908e37025dbc3dd00812ec6103820513f12ebe10486c2975b30640c6818b83160b1a5a7c77b0dd52d3622d8c6886cb0d942024b3b8dc6318a598c1dd16e92c7e04084a4962f082446543658f0e1bca01ec3650079296652c89f4961726ac26589c4960b07740014af9844e2bde0ae87b695e32c7c56c4adb93b624a4169894295b301dc3414acf93c627446d689d8958f27845a189cc819b0b2416381e301992afe2bc876c9577270c4d48dc30a8219d44db4a6d998627e2529c4f109da227c27f86e08973200c574880b142a0ad615a84b880871f0c0214a338d921baa066c33d0199288e36186c094270efc51385cd045223aa503c6e30d8103365678a04809b013406649f3809a27ca01cc039009a39ea003c039009a001a072c039009a0392452c039009a2292122c039009a0912501c039009a336a4fcc04d00722eba1dbc04d00720eda3b2c039009a1d924f8c04d0072346a1cdc039073506c60268039036123ce01c804d1d9d050e01c804d028523be01c804d1a8923b602680391d7923ae0268e1081d300e402680e891c701346594037809a00da46fc039169d236e01c8bee82c3013401c8160870f01341c34627809a189a46bc04d0072306a469c03915e1157e02680390abd233e026803919e50d3e0268039069d045e0268039022d23360268039158d0cfe0268039067d232e01c804d1865231e01c8d50907700e4026883a918700e40268c608263013401c8130882f013420b48c1809a344a45fc04d1a0922ee01c804d15b522de01c8c8a9167013401c89f8915700e40268a22914700e40268bf8913f00e45364761809a1d82233c03908cd0b2e01c804d0595226e02688c0866b013419a4897809a34aa446c0391901220e01c8c5890ef013462e486f8072013465b4835809a00e461b47b7809a1eda408c039009a2f8238fc03911991c3e01c8c0c8e0300e40268bf48d8b00e436246fd8072013462046c980721b22361c0390d851bce01c804d13e11bae01c804d0de51b8e02680390dc51b4601c804d0da11ba601c804d0dd101e601c804d00f11b3e02686ce8dcf01343754055809a0152370c04d0dcd1b360268a068d83013459844e3809a00e427146ad8072013458b464b809a284a24ec96b093a259a2f8c7d70f52112c0e889088b7f) (ReplayFast.packedGroup 6 0x462b423b809a2ada0fdc2bf06f61af411d838903f616643278392871308ec35e82bf19b21a5c42581ad151508ee35e884708e6185c11d437b8d7a0dec423852f08e6185c2d683890ca90dee35e835503f6212c3278c1683f711cc35e882f0ca607ea1aac6bd19b21a5c3b4884a857f26dc0058921057e2e2416982d7137224ec4828355042d0cbe35d852b0a62214c297832f09610d5635d826708e237dc2ab8cca857f002c49089b706aa26e415f847106a6111c4a942bf8d7a26dc15f89bb06aa26e4133833d001624842c28df70bfa2f2433084f7100a200c5408a5713fa3ae434f86a106a214fc49d85ad04d220643638c29035e20cc4524355857e26ec133833d136e0d546fb8cd90c22212c4da87690a7e19944018a57079a26ca1aac33d08e2085c49d835312a60d54239884686ab002c4908269136e21741aa897d091619b465b885b136a26c448285fd109616d40a48665100a200c5518bfb13fa221446a86c7141e0ef41da805501be1c721aac00b12421aec4db8ccb0b5d0d4e1a98354857f0d5c4a9866b136e002c49089b910fa29ba152c4b90cc9052e2da82a4807f1af42388473002a35946e9835f04be3882005c9b30d7a002c4dd897d04ce052c02689b70b0a19844d888050b662a041528633007e2c7c238870701610a964db804d0cc2201455189b111422a0442e89b500ee2b645a18af9196900fe4db814b009a002c4dd8661100a2a044d885b305d6099c3198df7163e0a7c2fe8bb280171af40a5804d136e002c49d8d8d0cc220144018a8114ae099c01f8df7163e02c472a89b3067a06b46be8739136904f650f86308017052c02689b7148e1af4005861d0d3e27d419e8953063a02c613382eb071d00fe175803e80170afc0a5804d136e19844028a8104ce2c7c005874f136e052c0268661100616144028a81163e002c1bd82f3120a37dc2fe8bc90d0a26c40ae8aa304f6217467981d3044e0e1c18d8df30eba195c32c85b90b6e1c2c361813d01be0a940584cf3944a26ca58fc30d1aca1a1423985fd1bed2c0e30486cc8e9f012432242bf936e052c1a586a1030a1a7c30e8173009a198440189fd18760afc4a981e316061d3c00a8353042635a2581c9b51afa26ca57ccb2b15f11d3e0a5834b0d42022c0c2804d1876254c18e869f0c3a1af41338e550443219c0d68738829726e40a589b9065a39540ef822082970cb40a5437b92a627f452b89b706f609c46af40198cf600620b1c0bb16a101365c48163009a263c4b482cf136e1af43a789bb0396241416a893b1b1a099c04289b10cbe201401f8e330caa184c4da48f1810a14a46c686bd1a16169c478837500b22a465488b1e85370a6c25248f1810a099c1c782170066114a3a7c6b1136e102449d82d5037e2412248c25d1ac901360b18b89059e26dc248893b05aa25a448281af041e099c72a8d65136211cc12e804c892326c44b4816317121af46c68409009b26ec13381630d7a12444a98b8904f60b3c4db885d0cbe20144018aa314ba2a0401f865512fa17f417a804d136500fe30e803e89232e240b182cf136e124448282d512d224ec18e83510d7a2c0a248c9691712058c0d7831d1ca9058e4d8874f131e26dc32f880515022974551867f11e22e241678687061a058c1df897c82c7124c24d80bb02c612423a7cb89136e1d3c49d82d512d2241406a865f100a200c5408a571a0a01dc6898cf30d0d344e7218953135e13dc6d0899f15f6343633989ba9a0b03543428cf3861a37d23a7c96919e62e244d8897d136e26bc32f880515460b3c4d985b311422a04154827b10ba04147218d3d05b2254c186874f19be1a1430586ce99e70b3c5c489b71362197c4028e33136a361c4dd8c57135e26dc42e865f100a202c4018a81142a295c66f826317e226cc606c5b3149227c25c4c2cf136e248416982d7120a33cc49089b3135e26dc4be893b12d2197c40288030002295c4a98d47133e19dc4dd8b89157a0acc5be8367181933fe2e782890d0933f619e820e8ebf13443af4bef92a600044028bee99f73aec6cc4cf3936e0b5c48282d3127625a44db822506a2254c66dc0011651335e13388d898af19ec4a947e185e61f825aec07d04e60ae259bc159070d2ade33189b6947326c433a89d08efb125c70780ca8c63198c4018a951a62281a1b5c80d0f8a1a3c63b876480872a7c3478042821319d449d867312861a6449a8c5709a2132c47c8939156e04241b58ae9039e28e43188623128118c65748b37145201e43f7863107ba1df42ee4a398b6a24fa3bec76d03862f2a1b5c675156e24e402488f90b0a24d449d89450f92200c3be894107ba16ec31186210cd6251c4998665059e099c49f8cb503a608040f18b5d1a7215540afc10f119d042662b84cb127224d4339894302121eac50a8cd68213315c265893909a224d4339894319e633ec51c8cdb0d6219d455b893911f224d449d8945100625042e086d3022214fc3ed866b128e24cc28486651ba60dac0868109126204cc18a815e99f719d449c893512760fec4a085bb02221f5433586e5128e18142f94cf38d6219d455b8939126a25042e085bb022214fc3ea866b0dca251c49986071ba60dac2fa8205126128e633a893b18ae134447c8945099624e455b8585126a211402a879119e6200c3be894107ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21fa461c02911dd22f601388ea914b197c4f042198d660862204c6b10811225616f8e228ecf0bac3b34235909608d214ec29d135121f6652895c90bb37444c348399c022732419cd7713310de61bc89e28df329444384017802e25ca24ac18d0df10a2e145896e859319b4666428b8516197c4018a57059225d43358977180e30aa164c28b123225ac32f880314ae201416b867f0002252c33b89771d86010a145c9190cbe202c50a880514ba0b5c47e8ddb059e14fc24e8c5101f2259426483d1106620e44ba8bff05161254164865716f520e629f8919093a376c16b88fd01f213241e8865f101628543358977118a30aa419c96512d610ec2868d9f001513d627a800a8cdf19bc00540ed8cbe0f744018ae915da03b4314862b17e50ba66cc8ebb03e203e417482c88fcf2a8c25183b119c11ebe014885518062162277c4e909de06045a34771925a13f4491441b8c12360c3d787c1083502a65cb847f0152325c3b8879509d511360f38c0b15a6113431747e188fe29c23e9c839095104e609c84ec8efb0efc3ce475d93ae251c73989ce82870ee418981428e9f16cc23f8ee307ba1d3a152c3dd05491d3e3cc8c328e3b356c4b94701928a26a4504895c8cfb26a44c3867d13310e0e4d4898712560e0c4e6467d9532273233ac4fd12d5194e33a800b135211fc55d89e116aa13a21b1c3b1147909664f089ab1b8e394425a421384260d8c12c463b8af601bc31d80148c9f15ac172826706ba2c746e9806f061519062498495018a23ba31fc30d0c671fb434b46118682192a303c3dd08fe2f122e4c8cb09f516be33a800a89f7294c27d84ec8b3317d45d885f28a9b153429e4557905209145af412382461f1a2a5c67d001510ee4b284f912d500ce21d80328a6311fc72f84b6885f10bc25444e3947e35721fdc40107f6288a25cc6cd19d912be67786e082970cd4137814a801307ac0e080091671117e5c28c48814f2a7413880a7000a1c02010c6570b920082213c6e111de1bfc3be4423841a05f21fbc42307850fce2b4840286e309bc364400b801625a2026c04d0a9a1bca11dc54f187a1a72026c80510062a0452b84e30d39002e4d9804d137219c402689b912a6002c33689b50cd608ea00cc8051546202c57e8aa714ba0efc00c803505ae04a41f58038803316cc4028aa3144e07540eb8b2b10162bf452e83bf07ee0fcc21383d7022e30d42878039092d002e00589b5009a0dc2005c9b7001626bc00c892112a609ac02689b91992187c2dd865f1ce217bc4018a57180e1ec45f882b3169e12ba11dc9b7001626bc32f880314ae202c50a88050dca16ec4dd8dcb0c3e22744628d7d0f622fc443789f5179607041eb87871671013600c892117de002c02689b7003224844d7885d0cee26ec11d88051016200c4068a81142a295c55087c5185e0acc4d88b9d1a5e27c4366854f184e05e43c786a112760cf40c1858d08d22df44cf8d49120a04641f6870d15a5090e1218764865f0d9c1b5431b81be230a050c22b0eba1e343f3831b00a605640aa80a10c1900664d984b9137226dc02680190cc6200c52b893b08be26d400589af0ce619ec4dd8953184e0acc4d984b9137226dc02686631006295c4058a15100a2a0400589af10ba337c19740a189360efc050401988be26d468684b9137208ec4018a571366002c4d782b3101628544028a8110ba00644a98cdf17e20cbe19789b08973117c5ed409f813e1b12074c54b17920e14289822701d1123630383130709117e246845e896320ec4fa448d936e197c4018a570bc6002c35c832d05d6066c3358a73067a26ec3e984350d3d117e17589b71372013433188051c6626c2223c2df01b629e41c680fd0f8d0f3645e841c878b19941678af31bd10dc633689b8865f2a0412ec26313e1093652b89fd1abe2332112c3dd03f71b8c6b888ce8017002c4b4414b89061e62005c14b136e002c490858510ba07ec2fe863f002626e4026822509ee09343b487390cc226d44d88b87070a2d9c4d988050e8e064c50d8af705061234738424d829614fc12683c5137509360a581fb002626e4026861d0f4a26da009c63f0c821af430b884b108e14c40094225809a07ec2fe8bc9136d07ee4be81fb137208944d889b30b6626dc35e814b0c3a002c490832f0d2e0c34191895304ba09ac1078905165e20144058aa7142a0a4c57280bb049a15944cf425d83f626e435e89b1065e1a5c191882f04ce052c12b8447079a0adc1b8825d03320dba197c00b124226dc27b852b065e263c5f18904879b052c0fd89b9044a26c435e800b124206a41ba86370d2e0f344da444783f626e411289b10d7a052c0058921042e18d422f89b5079a1a5c1ba82b6844b1af40058921136e0b4c16b893b120a08940d7832f042e225415b43cd936e217427b852b10a6263c10f83bf0cca20145518a5d115e2cf408b42b78d7a0adc41741fb936e26c40a5861d0b0a01340fd89bb0cc21e944058803142a295c4d9869f030e16cc0e8812d1492157a0fdc14b0c6626cc0fd89b4871330ec2ce80df0c950afe1348d5e83f701344db86650b7601340a5861d136e002c4908585100a202c4018001142a295c4a981111bd217641ed87e10f4a1a7c0c382430abd052e0fd89b90b0a26c44be82bf029626d215fc00b124207ec4dc823b100a) (ReplayFast.packedGroup 6 0x22c35e814f0d2e3a4a0a7c71701161af40a789db09ee3a4c28f885304ca0e4c0dd8d4c859b09ac16641bb93aa16ec0d7890f06a22574400892b03be06ea400c479018e20021c9c08b1d26214c132851f08f2053c27b87170d7a276c1c98b53072e0d4449582e712ba243c4ea80c70b76200657a8d9a8f67147429080688e2f022c38b85e7011617f474989cd06460cb415b895d125606bc48780c7130e275423a82f68e2f2dcc749470d8116053c10b86bd0615179e045814f0bfa179a32ecb571d75179e35e85e70d7a26c22f3c217061512c623885630b59053e0a780770b9110560648a5e829f053c74943ad9aca11cc29242d185a2243a1c8c3ad0829053e2bc895d072226644a289db139a331433784b108f2053a258c3430ded053e3b788290cba1d6c301860110e2179c1848301029e04d4360866b0962278a2f3c5e70def19ac4f145e78ede20a42f389f48c0f16ec1ee88008723251404585fd1d263314335852b10b619c44f1866f12ba15e41a18973196e20bc196890f08e624ac16883911352132c07f84a30716116c40345f9831e0cca2f6c4f908f233da2f2cabb130e181c4d445c98ce227820f2c5bb113a302c72781e5001115de49d89a88ae719dc4ae408b8116273229ac5450e1d13c6640879a81173a4c04582cd8ce22572045c9af1d260b3404544998dde21dc36684991922075444642cd961a270a128c5450cdd022e2fe89db0c02180c74989af0116094416644e78aee15cc00a449981921e7c37784990b963242166c9e30c0616d44e182cd0bca11d43b787b30cde13e4274447588f219ba166c9c310e20b3433742ff9816234a17ec5b5041207540f386f6859b11e427c876f166a1ecc1a2834714da13a2128c2f313b6278c2da88710cb615e4135892b193e25cc35c832d05be1a5c587866f09ee267c41386a5067a066a0cbc50f1a4d022e749899912e619c44ae866f161e276c4d789e30c0618042da89c310e217f44ea8c9f032e022c186832d125609ac1288945059a0cf41a2834705fe2e943b787950fc6330c4fc85f905fa13c217fc6030c0216d443882ff0faa1c3450242ff8f2e1b9417f84e709c2172217fc7970eaa0c1c2f6820909f50b363528b35104e12143aa8303162e0c02128c8e90686209c59a83d30eaa313424386c1175e0c02045c9e3193e1ae44ed869710ae14cc0458089149611d438b408b8d721a5c42b82650a6a19c44ae866f161e16d4128808b059a0bfc172863285ff376462882e7125626a41c7826b08fe2cfa166c7fb07260e3c17881b284a31ae434b88570a66005413286b908ea1954125819b04a207fc47741979d2626644b9866f0d7226bc2fe81970d2e215c1328453164a148a0cbce9312e619bc4d789e3193e2754338895d161e1ae44ed89c310e217f418689871362148c0cb8199059a251447483431052209c1e982fe9363099c2294713913e1b822e4c5f909d2082424285c887a71e5c3aa8cc302663a6217fc6e50f2e1d5430185b507a6196c13c827707f617e417f84f087a7180430186e10d9a16d418083030bda081c10481351196227c37983b507a61c4a4d7c66b1d25267e3cb899f080213a24cfc7970f32342413b88ca931f02fc46143cd812235fc16f86b308120f3200dc6b1003510e621c89188d6b16ec3108a4c8c77197c28189ee887310e432f892a887310e42d78805150219cc335892d0ee22b62018c35d1ba635fc00a861d01fa00c475b84c88c0b067427944398c0a0d7435a843906170b941338b5706160e52302c92b0c7618144bec20f17a118ee495863b17a2181231dc35f0ae22ea435a81af08e216b41b98cca8c0b245449585af0ce6099c494891b0c0a247c33b8a8d0c760cf45d48ee50bfa24943328b91100624744fe8b2114ed18ee2d786731252246c35a892b108218ec2bd81730c3a249c2dd8665100a202c3cc8a15090e302c2ec8e6f11e5181648d8915125616bc23f866510062ba4302820f11ee039c36989268c0b16bc339892b06ae2a345188ee284b71ad41af825b059e355c5e8443986ba1acc3398929125621042d7808b0c7225f4037801b0a7e247c3358923125a197c23f8805087218146c1497d8c7235fa439c27b05ae21f4000891088cb03e44f48c37189d094e346825301b5061648c828b1bb60b5c47e818505d2259a0c2c18512c508b6000854b129506161458ddb12de246416b88fd08ca161432f880b10062bf450a8a5715d208b44bb81850cae29240ba81fb0aba37245be4185964e1b4c1ec818517aa07ea2dec5dd02ea2f2c0028036845b16bc339847f0cee08b2232c3d11c2a11944b345838bc616f2277c65b09dd0ad632c82b488831524220457f88f23b6a26dc4db0b0514e626d85388a47136c2bf441389b6104a0a2c4db0289002e291800a8a4f149c00545778aee002a2b3c5670015158e2b1800a8ac3158400545218a42002a28fc51f0015147628e800a8a37146c00545738ae6002a205c40b001519e633c800a8837144420d475d8eba278215fc2d3057d0ede43983b682c32e740b0496989b62cea4a9c31318c523c617588f0927711fc5db418f80ca063a006c4cd0019010623f8040924317fc72d47af8f5e21c2482c47916b523be0338bbe91d7009461a40e595c203922d0cc9913a9167e2cf85a0919f10246c3487f8d76)) (q (ReplayFast.packedGroup 6 0x21c4186866f05a70d0c2dd854511d2209c3aa86e507a62fac09a859885571ae41ba8d9306de1a5c740824a82e306042e483790302327c4ea8ddb01162b6c495813b139a16ec13087d5104e05c2153c54b12b90a760008b7e84a319ec19d424589a236a425142419816176c2ec81e911e5025635d8e53012a1a5a0c0c13b05a610e4497892703022b6c71b865f1016200c50a8a5702e305c46f4422f8da21fa4371850d177208ac050860d19be1c7c5c2418182760b4c21c892f00c60c3416782d11bb6099c46c8923020a19b432f892d008619e20b8c2ab0d3d018e41c818100c604ec1698841087224bc1688ddb10ba249c08e86290cda24b40e38923035e13444be86bd02e20cf41ee8dbf09c614fc28d85aa838f197c402880b10062a0450a8a570d0a1a1c613860b0a2627c20b8c06305a20a74266818102760b4c21c892f023a376c133861d000a0b3c0d78df711b2013c0b88069045e17ec5d38215188e164c26141818302376c32f880314ae04ec1698439125e1a7c19e897c8303197c4018a5702760b4c21c892f13ea245c0c086711259060609d82d30cbe200c52b8439125e27d448b8805150219fc34387710a95026e602866e80c720cc09d82d305a2376c167826700c623644918181013624b20c0c26711b2248c21c892f0d722e541cb84f7033a19c43378b6b122d018e09d82d3087224bc6ed8063124606044968323122e0d0c1288dbe830320cc09d82d300c6248c04dc50d17fd018e419813b05a6210421c892f05a2376c4be86bd035e0cf41b9892d05f61a145b8868709ee10b428b84b106a62a3448b865f1b7e2014401875514ae2fac1808cb90d3e2a740c08241140d0016168813b1bb60b3c2fe826704b6018c169892d000a248c04d88d8800b018c09d82d3087224bc6ed82d104b624b4420883910ba17f4082865f100a200c0218aa31502295c3418685173a2ee427b8513106606ac1d883b5038e1ce456d8cb5044e22f41c386e1000a170c57d8714838f034c25441ab8b9a17542dc82271179018e6ed82d104b620e42fe89e1054e018c4e181ab0b5e19cc56d8e57181d06ae6ed82d104b6018c1bc89c313c224ac16782670bfa04ec12286130e7206ac0e3836915de0c441c0c67b12b90da62a28678848b376c168825b00c60de44e182a713c224ac43888390bfa041409d8adb110a1f243e886d70b2a295c3e2881d048a34bc5ce8c2f0d3e0d241a5881086772574228867880c70a9c6ed82d104b6278409d892b04d20b3c13386bd035e083c46c823700ae018c419836900e20e0439c833b198a0d4c733850309610e0616882cf1bb624ac133825b11b21af411b806310660da426789a900ae06bc4f089870642257400087a7070219242d643818a7e39244ea436984ce236402b86bd035e19242d84063835e1344027806300d10a9e16782d11bb6099c1d88a69054e1af40d788d909a208dc0278057095601a2153c2d11bb629a41d8825b13c204ec49582690bfa270c15385af0ce613f46628d3b070213341b443818fc226a21b4c3690b5d0a9e32383791bb60b4409d89c304b627844c385fd07020c34342881b102a207c3d48a570f8a0e344d48abb157a0cf415682a7097606741f4438d85a229a402b83b1188d0e061678ddb05a224ac133825b13c220e42fe838f0fb20cf439c8adb198a27546be8261104d096e133884b0d72096a1b4c0330a72128a168c13b17a20b4449543258ad2040a144ca8515462a043cc8d2f0d0a2e74617848100aa0a243bb83c30ba509865518a8119fd08de13082371ca5018e0318e1c84b70cc43ec41c7867a0d0c1c6831f12b904ee0e38945107224546ed82cf04ce096c4a486730d662b6c1c78357126219ac4a383110275096e6ed8945122a0b5c5e882cf038e099c46c893d0cbe096c5ca8947064a010e4018a570a8a13f40214325928a2f4416781c71bb6099c32f8805122a096c5ca89470002152c498425b9072251442e8bd1059e071c6ed826711b224f432f880d0f8a200c52b880b142a20145408915108a13dc12d819d169616242c7854f08c60c940cd89471a5e30bc4f88940864b376c4a28bd1035613dc133833d07020c944258a2d1bdd0c964a38bb50d3d096e4a282cf038e376c133865f100a2a0448a83970d72251c0008ad90cf624c20e3c945107224545e88ddb061a25042d98325127a14dc0d7825b06f20dcc4a381c7128a1af40d787170a7e0da42d68cf5099e11c456a8353151a39c238bc80112890dce35e884706620c8c4258b7308e6364c12587f9056d096e5e88ddb035e096c2b8870708e20dcc66943258e2e0c944a2865f1006295c4a0866d15b630243374801867a36fa38bc947061a251448a865f100a2a040008687126213f42a5470d93520b5c48145f98cee257a278c505026613c4249436d89ee35bc28f42c5807a12542388cd283f31adc335867106da11c417082c5058e07e422981f716ea16b42d3811f1759131e0f886b706660b84239824b058905b62b2816d09961adc2638e150bf2341a26dc2a3175a16b45b084da8bcf154c72445a390da236a0ddc08b12e5053e01e85a28117022c0a78999037614ac74941bb811606ec0d686bd029e26642f3898713b63a4c3358a8f13c619bc20789d50727132c2bb41bb8bce022c35e85ad08e21c320a7c7170bfa) (ReplayFast.packedGroup 6 0x19b44018a57199900ee335808101a6028c265852b094627a401d8806814714ac04084cb0946034c0c885650d6e028c60c83a90b6205b4324885a810325cc4bb8081030a063c33741f59252246c48f893b124d063e331880314ae3b5c16440d38cd625cc0408671151a063c002852b03ea17ac05d80d31096216c186821b143224ba10dc18f03ea0204338852b0bd6034c425885b066e311c00283c9064e0ea448a89171612037433089ff187507d6338821b031e25dc0408671151a19bc33684d10a5607d425283278ce2020454680050176034c425885b061a28620faca3117be247a0c7c67103ea063c4b941fd88e217a20fac4cb0a56128c35b80a3075203fa0c7c21b01020014331880314ae27f474783530cdd020633581f5066614cc4b9818f1b420414193808112ee252c4b389630cd2200c52b81fd12d612745f88afb01da25ba0fec5d7031f19ac0c78973010219bc331880314ae19b40fe8976831f07d4199832712e6020435b866f031e132c331880314ae2ba41b9896d12c625dc47e894b12ce0d1423f8a9506f10be613c82f9143a10041ff8a3286f3359c60f889907aa03921b9c97706a735744b342e790621a742a289a083fb07f44b542d18b0e09562a08545135907d6336866b03e908765ae889e83eb07d44bb41fd8a8a33320fac66f12e607d44b58dff180907d60688016828b29f46ae89a0824b2a4403440d190b6212c06b86ca810319ac4b981fd0a66034416882cf0ce2049433780b901020cf40a24081858e361407e801500b22a4404084a109822a5a0a2c96b012625da05cc065166212a41e380fb104a02e410e8144824b0b3c168812501a207f4299818989ae07bc548412583fa14cc06882d1059e0ddc06a80d903ba12a41e380f30172062409281f517e907f6167833305420a7c06b81df00d1034629582cf0d6e07f419982a101a21a5a0fec52b1c5a19ac336866f0d6e0b4416784730c2e063c26581fd03f2136a0fec6b70cd607e40fe863d04aa2d920fec1fd0ca907be0f7858a85a7078c52a89d485a32e0c38e8d550bae0b3c16889730d32086c24e8dbe85a30c9c69e42cd993e07444ea42b7835e134402742af8a8a1e92132c5470de501864868c8b05ae0182044c0891699097e4cc82459636261a0b7c9d50bc606ec4c3816f09ee147c295899908f22c6c4e6416f8d6e2a3c12282651096185c19881ad059a24ac338857916a6363416f825f0ed222d475d816e84cb210c02d892b04d62572122c265048a11d44cc4245930e2734122861f0bc606ec2dd866f07260a3c25189a907622b9c1e884c30cba03fa132c987139a187c2f181bb0b76323467889a90762389453442458d6e16ec66a8cb7133206bc30b852f1a160adc421805b099e14fc495898712ba37ec4d44063848a270c03189d50cde018c299826505ce0944338895d0d7201944258697065a24ac13582450cda276c2dd85e484cb19b403189db011619c44ae866b13c621c429986b900ca212c34b830d0cde25144ea8c9f05a5018e29986b900ca212c34b832d061a19bc338866b0cda099447a89df13160abc03189d9065a24bc2dd86651dc620144d68aa7114e17aa157c66b0cda277c33782e704a226b423f87bb13b10996336866f086a3012128cc511886110c5d042458a661aec0d78244828301dc4e189cd13b605045dc416f80d2202415084d502dd080e0d6837f1b65060628e87b31aca099430a8073072d05c62fb85f50c4a100a09dc049040102566ac808080eb140c2d440058302261c128807504062aec4e180050b5e0de44d4892b10e204ec1578adb13aa327c1ee81710aae2784338809482e31ea43eb817109750abe002867884a300140c086791989093e33c81ba840706046ed82cf05a2335c0d780050b5e083c1b989e11256059418f895d00021f543d3877f130e16141bc80751352041409d89d510720f7456085b302ea0abc6e581fb0aba12ea0b8c2af0bc1059635e851d1b5e12c41a94005830227540c0892b027609a403a8ddb05a2001409b83791352154c1c1413784ce19cc66289d50bca3b9470f820e80eb376c09d8181125609a443882d1130e01d42d786730cee2b6c045895d0cd6278441c8cc513aa000418887d50d6a04dc3458b191036205441083410ede1d4c17e8487090a280a09bc5af09ee13f40b289c280eb376c133813b0302001416882cf06f205c433689e113aa094466b820f061a20e41c68df708e611c418f8679130e16cc495895d00021f546e58743067a12b41348871020a04dc10187570eb21d6c2ca876f0f2a208445084791332093c03a862b0481093e24284ad020a0f4c20981730ab2005412785fb07f22e9c27684f7188d104e32586eb16d21c1407743d3826a04cc27086f30d16182c36642039256257400087d51b961d0c4388d111a9604d410182410bf618ac20986eb07321c1432580ef16d104de243813717b90e3631b856d0c861492128c18102e20de4128813a86d300041c04349869218ac0f48be08677182c0eb85ce85f72e744f688a084a3270c33689e104a224aa0b8c379030204ec4958c9f02e2257414e8095830200141688ddb13c20bec0d7809506030dcc10742fb9bb606044f086b912ba099c00282d1059e0bec1cb838f034e0aaa17dc1811386376c4f08adb13aa0de464f808b0276))) (q (q (ReplayFast.packedGroup 6 0x27444ce8e61122627645978129102e0b5c06385b3100a11f427b821e8113022433740ff970e21c44e6892b130e2664534808b13b6243c4ea8c9f110a1ef40638b410f921f4423e847b07b628a43ef8a65113a17d42f98c730382107c1f940898cda004c335801701fe19c404489911c52301207fcb87139a24ac4c389990116310448740898112248c4598924811311e419f8303116625544bf8a1705ed004e00b86b90526004c29584cb0aca2a3c25180890876224c207408981fe02244034293802e06bc12d82f1099e21fc685882e8027005c33586b90cda004c5c386f7125e27444ce8e6112260b2409482d7018e199428f847d100a087e5518aa706f232a434b40138cde0db421d801705ca19b40b78b870092099c35c8013123a042c4c98997132a12ac4a7866504d620144058aa3154e2854462889d07a2078c26182010b3e074c2e883f91449004e00b86b904ce0b941ad816f0b0a00bc5ab8013002a0dec2388cd906aa12542d64013802e0b94338847902de2e1c02482670c3a004c10f83d510fa09ac13c8277124a210448d8927077e0be4300860305261f545518a5d14261414249429388f2231444e83d703c61b0c10086c103a614145c9421f88f2005c172816f170e1994402880b10062a8c50a8adf043e27244e58925113a2bd40f18d2312ad087e0b78665101628544028aa308f2005c13380610886016e332880514ba0a4c4018479002e22bc57a821f0792016c4ac4061925201844c2402f88f22e1c3cc876d0efe1f5440287c90f36199456f83d5005e24245978924805f00bc221c91b124e289c44e81d303c604ea017c29311aa0e0c16b86cd11fe00bc72e43d5898224a21b6c0170cda05bc5c3866f000a199440288031546297452b89fd15be138c23c836d0f3217f474483d50885138e00286990216265c1e58937132a24044a78a8d189a0ae4557838886db297400b84790f323a24546805b09ee0db424983bf18d105be00b816f13b50b26497899d1cc20b24489435b83520d6c1ca44e1800a2a3426a83fb09c213942718c0512791396602892289c70abc4308955120e0d0c332880510062a8c55387550dca1e6452b88d507d62abc352859909ca180451d830889c316d41fd44db800a19bc338801710e224ac4f1808b13b633144a2890f161e25741a186a51052209c37786e507d6166226ac9bd127e1bd44ab43fb980a2702030c3bf00c10c0e4de89930606242219fc9bf132a242c181c4f9162509962d98269100a202c4078aa3154e1d543cb86e50f32313450a82fd19c6033c2438e6f0d8a1bf419f826509f60c0c18783fa898f1bac44f855e875f0b7c04280951d1a0f1c10b8459075d130616b890c8957240416b891c894302ec3b3441384e216cc3d88e7104ea11ec209449d9b721aa223ac1cf0ec911464ab894f16562532221c937127e245447c8935018e30c221dc65d002d10b641280fd075e0052200c5531ace35ac35243ff835e39dc67d43f98bfa172c5bb8696842311e410843d58cb209a42e68c6512390f4e38485f4873b0e644f9402191d6008414a42658a86099201ec56f0ae200f46c24365938224f44df87bf12a9005e3358016832f065c4c7401f89f2151423c8805100620343478a5d0f2e295c45d87c5003e124c27483671a2e0e741b243c5889e2f321cdc5b30cc6200c52b8805056622bc738888d0de5005e3368016803f142c00f4017802e25da129c3c504a6139a01dc3df066a1b2410386230f122ce200bc5a50cde0f4c00b803b100a200c4068a5d0f2e295c3e2836712ca25ac4b8896d0876241450685870d1e2aa201bca5706ce2ba452e847706b23214663879917ae1bcc3b2827904ee027c01b839b1552041c2c643d3802e1fd433742b1917e0ac21e2c68d01f20e360f18bab0991009e59e838c804b00a401280271746210200bc01712e50be623c85bb17220efc58d85cd04f2141462c87c8802f19b400b42398b461b020fcc26f118608e42e8401792ee005c01d8b870cde19c44b2894b08f207e40c28ea7145d07e613d896f12e2187c01d896508f225b44268b870082259c17c896f12da19941678971007625945c38963077e2b2c3da86910d261f540fc83c5098e39fa17cc61f08f22134402880305f22a8c52e86e50f32295c44c853f167a09e46cc88fd18ba180c4b18641144e141445e40418c3e154c02083e107be0be433282cf019a03746b385310f5209dc13c882918950be640288030dca1e6452b88990d4a0d141a382f885c7036c17184648793187c23c8665100a202c5518a5d0dca1e644578a1511aa0e0c1e4826f113a0fec3978d3714390f261c18293071b2354360438388f2141441f437f923e38dc418421f89ee214c1b68493043e0ee447543798bfa212c2e785cd02920b2a1b9c997132a263449d897886e3247c4938e3715ca246a1a9c5530d51090e0c38242866f158426140ad866a1bcc05687871905070e0e181ea866709ac7384327954629743cc8239144d0b2623c8128813f2ba423b8ccf18e2339444c809e852711e462f40eb8aba03ac68042738cb209a41398df31425054e135830f02a60a4a06fc0bd01be045210dc26d06e1063e04e89a082db09ac44f88cb0e6622b4370403b8cd600ea069c1d51775028e25c858c810301e4608403b92ee19bc01d87f50b4a) (ReplayFast.packedGroup 6 0x2a046f3884100ee047456c8ec70d0a1a7c34e85ef0a2e089c44b40f786222bd473240d18cc6200c5748a5706b218c2045c105011503360038804813719ec4ab408b800e19e2030c80511da00044cb867b129d01162bf854a8083004c4ba40278a96255a00ec0e71acd005e64788c28027004c00e80270082005c0228122802f005c43d804901990116020801d0cde19b433580050136278a020c017004e007400982e50cd619b45c389ad13a2262c337847f00820344022899c8083004c4d6847f13b20f744f189df01ee0aa447a892f0e823b8c14780610c0e1f5416b86210aaa16f2013c01d0026009c020808b024719ac4d640418cd60102045c66b0115046e5c389ea8117022c0138005003a19bc336809b88fe27444a489df125e09a42da89ea81170074013866f0cda11fc009801713c62aec662892b128a19c4134870104b604da013c01d002619ac4d6801d0026005c172866b13a219bc4e3825508fe19b45c38061004e2674022898a80c303dc23f89d911ea2f14017c3dd13150076338802f00c21a640458049019a0014009866d003a2a3404d88591272269c4a88c7512060d0c332880510061e6452b89fd0e5a30ec2ce80ab0cde3134557864b1349033600b86b9065a29cc05886a70c8a06a4425824b0ff5026e337855308fe19b40308699005e022c5468b871cbe1702045c0170d72022a030c6710cde00bc34c8041000a00740098061134224e437a895080c31a640178041000a007433784d5151a19b42a98cb312861aa44ad405b893a24fa020c0170d720cb453980b10d4e19c40c6884b055500be00e801704ce004c172809b01ee19b45c380cd0b0a19bc1088373008227244d289591306154c02281f5023609ac21a802e808b016c00b4041813600743368013002e19bc1b98211170e0b9434c80411c5610d430f8e2f00b60182020c09b003a19b40098017019a19bc1b98211170e03dc172804110b2268c4d3895112f60be42fe8045123e016e1968aca808b2bd402d82f70f9231e2020c09b003a19b4009866f06e608445c380f7008a26144a6898110a2010208dc373042216145c3826703ea09ac0178cfd1669033604d801d002619bc10880cd139226fc4ca84f90efa260a066c01d013619b43378699019a2f6471588b31c51033600e80130cda19bc1fd80cd180a24ec4d040198032223436f40f7802e0b94191835103350336602897e8137005c172801d04ce004c33686710cde2e1c04d852b196e2a3c06881f5019a26944ac890b04d60b5c77140d1802e0cb406840cd83de2e1c34c81f503c204ec0f180cd1c7a187c70583d504d63b8a066c5df0fb628543c9880b10561994200870c8137005c3368b870cde0b94338801d0026009c04d8927134a25646e2847f15ea30e440184350b41026e34c809b134238f4602409b970e1a6423f809b1c160ccc71b409b8aa611fc1fd809b124a30e44ab409b88fe3014430804112a9022e0d783011995007600e8999139a275400b8013135219b44ed808b0c3e018e55c8986803b19b4662867100c615e400e4063802e19c44ae866d198a0b940b78027125609ac00e4027802e099c35c832d1bb2021430b8632803b19b44ea816f002617943374013802619ac00b86b9065a0bac0588a730ce21a9c0c6884b05421a5c14f81df10a61f1c09182e30555004e335801704ce1ae400980270cda19c43378b8700c6007460089c713c621e449789d11226276447a89610ffe19944028aa3154e1e6439588d507d6121c044894905ca026c31987ed072e17f44258167168a173204dc017061a211c148841903aa1c4a044c80515462354407826505fa18045114063802e099c12d84cd05e2018c2328017099a018c07b866f0ce219ac35c8d930a460aac2618397100e1a4c6234063802e1ae41c78395108e1a4c62385eb0866046c32a845d1611007600e80170cde19c4336801300c62d5c00b82e504ce1ae40448545180a36fc30e833d071e0e541638847066222a42164089802e099c35c89bd124626fc4e089070ca22cbc16b880510162a8c5538a15113a078c09d81d3144a0a442fe863e80c7007433786710cda004c33580050cca200c52b80630a8a301453e84df180e2a947054063800a199440189fd151a2f64483893d0b3a138200ec017004e19c435c80130cd6099c00e825b099a0bc40318847072e066c0d384650555007600b866b0026009c35c866d13aa327c04482e5161e022c4e68b8704ce033407e809b0c660e5c0cd87ed0c32212c0b382c30fa6007409d409b802e0cc434981b31a0e0e54254833d076236ec3524089921e24ac338895d04d62c3c4ed8005128a136c4748b9b0b39009e009866b002e02243368b870136271c4e8898b133a39844ec80271a9223d4337828d88f23182013c9df125e21e44f180051292199413488051546297446a8a27167a075408b850f004e220c3cc409b802e02243368013086a0b24146809b13210a36009801701120b243368435052635243378c0505190a4e00b84350cde301414942c98cda005c009808b13b6270c4cc89cd130e29a444287d114ca2834337428d851a26f200fc01f0cbd0a3623c8923137e25fc32889550b660bdc5008721051a29ea149c9bd124626fc49e85b31d95087e49f8dcf14b2197a044c66b002e1ae404489e3125e)) (q (ReplayFast.packedGroup 6 0x285452b87c509361a1c30581ee802f004c01a8017139e36dc4de80371249005e01a8233002e16bc3398479008e046a00bc013006a08cc33188051016200c5518a5d154e2bf450a8a57022e005c1df8025004227944eb89c50b6604b4193865b00720e6c287868e822f0104010c663100a29745538a811a5e00845518025022d008632c80208467004c21c892d1082248c497891b0a1a198c1f783bf100a202c401880d0d1e182c4278a5d142a295c3e2849b03df31dc0ac89f1124d066e00989a3137a22dc4e741378a1a0a0413e8ab1046503fe40280010216253a01bccab0cc6255c4028a8118cd005e01b85af0ce62e1c00b807700ea011e2d786730cee011a00bc01308f227144ee866509f220145518a5d1a5a23541c18017092500de331880514ba2a0455380371a5e03fc5218021022f066c33140ff8cc6201432c865b00c100de0098663101a1f144018a57101628544028aa7154621d44f289d7138a16cc457812d006e0e6c3cc8ce30a9e05e43478883197e143c3604037802627944e286631006295c159865b04d609a401b895f128e12b46a481371221011e009826b0ca2257c6b18077050a0e12010c6570b7216dc0238020806f004c331880514ba2a4c134865b0cb220343e2880300c227946e389c5135636fc644803681931af408b407184d609a44ae8d49128900d601a89cd13aa16cc4cc892b130e29a413980c113c601c4002888708ee11e44d485611b3225cc33c80fe8183004c4f085af0ce611e428181bb163501c600989d50b662784438858513c6030423e847b00e203240ea86c903de075c12d85150dc107be18c85170e7d032652d8a2680e3004c2c2887113c2278c060847908ee26a42b0847b08fa031c247890f00e2313c4a288d100ff031c064860b0c121b344758703115e079c3a1807f0572060c07740c18b660c9c73481ef0eda33c467c877f0faa14543e4860b0182372c51381d502dd09ce2d98999050e09cc13289e2850f196c13f828114c509ce2d989990cb60c9c3ea8dcb0efe09a44a2826b12ba09cc5308a630bfa06ec0e9897306a2083c0914273802609bc136865b0b6626644f088710b0a03241438285172627ec28a881b1a5e05ba132c26b0ae5096e23e888311861b0424d87cf0781092618c8517019233420fcc31703ae392a0f7c3190a2e105208ec013135211dc4f189d50b6627844388aeb00c21e9c3ea882706b204b4371811d18de1db440d87c91a5e2f9c1e086c0823b21c4134826d023901865518a5d150222bc3cc8d2f17ce07e201ac0351326004c2c28855123a01844cd416f80aa1b043c886c308d60ed41eb83f082cb15746df818316f904a6696812d150234bc3a380010f2e154c2c88d5d0d8227c445586c3074612f2030c0610cbd034e240848300aa1b043bb86c30786034a08ec26f01ef0cd44604035802600d42d784390ce611e45c380f7139e140c03b81290ede206c3458311023904a621c826b023b19dc4ab40f7806a10e42d784790ce604742818b1300ee2e1c094867701ee39d40028a8d023504a62d784390ce604742818479162601dc5c3812902ca2c6c4b181af02de0b3c0028267163905be2d786730872047423c8503162604a403b8b8702ca2c6c4b181af023609a413382f1163a24d20b2c479130626941df8a6114420a0424f412991fe240c124890a823b004c5c385af08f2262476c89d713ba3b2c0948327128e24443d387d51cea2f3c35a89ab14ea15542de86d281ef03dc47d408b8a061ebc066404590062bd42fc40358026022c01a8865139e274408e8045121203342678561189e00140b7896c808b004c4e7865f100a00044ab8a5d018e011208ec9811392268c4b6801310ca273c23b8aeb0cbe20144058a1507ba218c08e890910062ba42f3800112ae1af40d7820f1996059418f411d8cbe201452e84770776200c574858107ba202c50a8aa7150238ec16b812901c20ecc36180e50d821e8c0ba40358b0a022c0f78035023a197a0fac6bd07fd04762d981e1100a202c5518afd15be04745408be714ba2a8c4578d2d000a0b5c01c82e911fd00d64348983077e197c01a88050cae16e42db8aa314ba2a0467282f51a5e23aa0f7c0130b0a21d44c48ed913ae16cc01a4117835e369c67d40358cbe2c04402880b03aa075c5518a5d064e2bf432d80391106014c36e878d022e32ec0ae88dd006907860f081ef0b66197c71d880510162a8c52e8afd15be04746968477007225ea0f7c9a510d2260c23b83bf0cbe38ec3be8ce5100a14540608a81064e231c65041e1802637744c48ed913ae16cc19388051149069e30e8df683372014457811c826f004c16b86651016285440288af14ba16cc063887513d6125c13783b90d8a1ca43bc8ecd158205d40e1411d8cbe20145408d2f154638ec1e086c1110639c413788c30db22eea045c013125a2104497865f023a2014045813682df1af40d78ccb0b560c3426941378026249c48d8de7125a197c4058a151b96200c4fe8a57100a297449283bf14362c04114811d108223dc09b8005122a059c32d859d13e2145c0628c7282cf197c4028aa30efa1e645918272826f246c1df8a1b0bfa074c48c81238d7a099c172835b027618dc0f880511bed0336066865e823b004c4928927125a197c4018a571016285409688050e8e) (q (ReplayFast.packedGroup 6 0x11fc3b68d2d1482073c134802f118100e606f813700a6005c330880515462b7c33c85b30cc220145518a8102aa200c52b880b142a29244068aa115d227f40d280390b22045c4f8817302f2156470186370d420cf40c181590cf6132c10786bd11f624c408a82e5025202ec41283a9094d056613386bd12a224e4172821304420e5201cc1a50cc2200c52b85b310162854524880d15422ba4402891b122e02740a0891f11ee072401c81e113e105563058685044e173a01cc4cb0a12213c186815902aa00e4658811483c3099c35e81730ab218dc35088670696084c48a41a58cc2200c52b880b142a20140c3831511cd061e54082630b6629243a389f1106a017a06fc1370cc6201433c805313b2249c09b8017000225640a0890b150216446978aa710d2178c2c286611006203452b8aa1130600844d284cb0392061c0f086830a0e1b3c3608719118e069475f80df03a6048c4a041e18c12171c3608ebf118d061e0008959154621a445081870dc1072626587390a5a06b419080390c99061e0a08aa310d2061c3cc819b913e07545c6418790d209a410d89411af2074c091414b8ac201f467a81fd0b4d033e5518a2503aa1b9406788d515022284597814b101609bc1418afd02de142434541418d7a05020a5caa70e82309438940e989962d5c074414199960adc18f413780a601dc00b8141099604dc5e4866109ee1f9c402414180a601dc5c38585002e122c09b8bc90cc22014405880315462a0450a8a5715d22b7c5128df30d0a089c57b8141125e23b44ef414194920dfc08b88ed134d04de0298017091621a449389d30cc620142c288ec826b005c13382e50ebe04a409d821503a6012c74d8a248253132c2618ebb0b3639da08ec013154e2a8c2d988750da21bac3f4821b0f32338c44f81d5088a289203ec4cb066d014e009892d002e0104009858513ae16cc330880314ae27944058a15025a047403e8013131219e400985e313ae16cc330880314ae202c50a8a49025a27f44028aa71546014c51285d11af210ac0948e030ab204dc4a386a103fe07dc1a38d2312bd04a600988750da21bac3f4821b0269014e00985e30f2e2a8c4eb85b310ea074c0ea81370dd21bac0948711113e014c1de8df30f322fec27784210b9904de00982670d7a380c2ac89470d420ba41728123067a184c75641298026075c0ea8aa313ae16cc43a86d10dd61fa444f860f0f321f0c10d407d802616144eb85b30cc2200c52b89e510162854096811d002626ac2f189d70b6619844018a5710162854524812d15fa20145538aa30b0a2b0c53a89891d4a059436886eb03f61fa452281291796070c0ea807d0ba210ac09acce30c1d04a657489fd11621a6c39d411d8026275c4f286611006295c4058a15100a21d46fe89dd024e1e9434f83d10a7e061c44d8787023a26ac58584c2823b29243758a450dca20c40f2814a823719ec4a541178b6611fc3cc826f025103fe23a8d5c808b004c02240e99d76130a063c9fd14ae0d0c33386a08183152c4b0408f8002252a040c663100a2a04342868302ba34bc4018ae913fa295c5538aa315ee1b043708549199e086c04085cf17a60a52040c6f1157a091c0ea88df01d20d643b0407f8506237c3cc40718cf62702030cae914ae11fc2a98831152a0d641b38080808f19ec4b040398d7a38fc75d40378cf201da01ac545178500960ae85cf1be6089c3db402195d2295c23f8d5d10620d641ec82470101006618b81d71a69005e00b89730026006400282a9002e27844cc803513861434495887100421a642d786730cee11e40dd89db198a2574188868b103620543cf87530ed62cb448780911576194c35688a309d611246a58135048e0d3a010c01300320014154801713c2266401a89c30a1a24ac4e6887113c627542d9898714d204ac14388870042182c304847d08f6009448782db1a921d344ae8de10932206a012c0130b6615344f0850d018e31cc3cd87a114ba295c51486d70f8204b45138c8703aa27ca010c0130b6627844e1850d10e22aec4d48477082e2bac6a186a106ce16fc3b24019802e25cc00b8999139a261c00c80c113a900660098035002e270c4cc898713c2143449589cd10e22754095811d095a00844a282691cd211f423d807f0031008600989e1138604ac30585b313c6393428688710042092473480250d82243c4418d4903aa00444ae402180e200844874019802627844e1850d04d2334418b83110492278c4e685b310e239341a4801904b61b042f181d50532079c39781c90e79009600989e11386143406385ed19a20c44153402180260b942d989e10a1a196c135826d04de01844ae87c10faa209c1a88c77190e04b41ce88248033004c4f089c30a1a27340dd89db198a05044908a7108fa0b2a00bc01712ca004c4cd891d01fe197a00bc013006a005c1458005003221944e7892505ae242432f80cd100a28e4000819b1a92255a00cc035002e0a2c002802100320b5c0f0865f1c7620144058aa314ba000457e8adf004a143409b85c5007225346a488fe804b241c6a489548033005c01a80050516008400989d70b66262416b8911138a3b6443a865f100a2a8c0f08e831a92075413f895f0032221a010c013087224b44208923125e246c28683bf0cbe20144058803101a1a3c52e8a81011e) (ReplayFast.packedGroup 6 0x1bb448880bb14d617ac21b85388063004c00b848b005a008c2d784390ce619844028aa315be00bc2d9804508fe26ac33b895f0d661214243865b13ba27144058a150112251c1ae807b00de1074018402f950201dc60788ed1381008e011896f004600b4330880515462b7c4bb8919002625d40178661100a2a04617896a805f25ac3308805150216cc55181551006295c4058a15181a00042a78c07023625c2011c013005a005c011802f0b6619844028aa315022b7c0aa804d000201c44e38961185e023c3608047135a19ec44885cf0d0a075403f4047811e19844028a81185e00044b085b31546055456f880313fa020402380a312920d4433d8b1513be078c3118dac814730a40f48ace808f004c2d98661100a1e645518a8102aa30bc04780550f161b9c39a86e10eea00044058a150dca122c023889113be223c2e78c0f073e0f0c0ea86b51d69023e304851117910206134894906a219844028aa315be1b8410d83990d1101c63308805000216cc5518a8102aa2b7c40687c51006295c4058a150f2e00b400b848b0e8e29240968071185e303437080550d9e153c0bc8c27148a1dec3c586a1180e0cf40c1817f010212b404780a3014a325433d81eb00ee2b4c67083a507d20f8a052c48509fa101427640a392b624c417288250732101433c84fd09d9023e00b802d0cc220145518adf0b662a040aa87471006295c4058a15149204b40388c2f181a153c0bc8c270dc2291440687c50f32086c0e18ad307ae028a040c80314ae301c350880d0f8a0dac2c684fd09722df433c89a680e319844028001091623b4038895480db16cc524874712462a8c540815500da247c5e18c0d00a701540bc816517f901360168923005e19844028aa315be2a04011804d19be144c6338916809b248c49785b30cc220145518a8102aa200c52b880b142a30342a78bf10f4a245c33d8e36805f008c4ec8a6f002e122c0168927005e26fc029886915022e746978c2f0d821c2c36687eb0d9e00044ac8797154e12b43308803101a295c4fe8aa10102013415f894105ca0d446a4882512162b8c1cc80dd0912029468e8115061a1812026ca811a5e21a45ce8c2f0d9e1e5c00086cd0fd61b043858081192a19844018a570f0a1cbc3728aa30cae082c026823b0bfe222465a81710f86189a026ca811a5e21a45ce8c2f0d9e1e5c00086cd0fd61b043858081192a2a8c39481ed0cc220343e2880313fa295c3b187030cb6195c02688cd11920d3415e80ab01de12241d08c7715561734083868114310206330880314ae15141578575090e13f41b3862d089230f409c4053805a249c4df88690cc220144018a8100022e746178d2f12b21b343f5854b14ae15142ba84fd047622ea017c869137e37144d28663100a200c54f8a8114ae2f0c5ce8d2f06ce00bc32d8663100a2a9c54f8bc3150234bc5ce86c111be0754148847f0cae1b9c3f7880314ae0d9c40687c51546034c0408cb504761a04233402f95d2295c1ac83aa8047004c0168017125a275c4f2802f00a6033c2a580130cc220145518aa70cb6338c4058a151006295c09685b3149220343e28aa1138a30242a28a7d011e05e46138183128e0b946a48d231222078c08c8e79197e163456983ed0045033e00989d70cc220145518aa700a6196c671880b142a200c52b812d0b6629244fe8755138a257c5f886e900f21c4439a80cf128e2a243968c3b1afa29f40f38422819f004c4eb86611006295c2d9880b142a292409689c517e201e439a86e9100a2a8c55380530cb6338c256880d15421b943aa848b055200242f1808f192a230410683d1074a2e842448911014a02bc0558d1d022a0c24186819d067a13ca047c4850239002600989d714921bac52286d10f1627746fe8c0900122272029c01313ae198440285b317f61e644af8269128e0b9469181e31b5a19ec6fe402f80262794330880b142a200c52b812d15d220144e289ab1cda2774017847f0cf100e64098ad2805f16cc3cc8d2d04de004c4f28875135609641ac8334805b00b40178039087219dc0478a6e8073004c4ba802f802600b43588673002e10e401785af0d3200e403b826700a615ac26586770c9e130c58883d1019e1f545608ac503c618742308a2b0e0e34ec0da80330c3611c411a823706fa04ea067c5b315462a045538001171a1cac3cc8adf19c2338c4a681d5090e0ec445086c309461b0427b83190d15014e537867300ee00bc2d985af0b0a2a8c540800115be289467080530f3211fc4d3897b12a2033c0a0890280a707540eb867300ee16bc13782830d1610a428486c10d861f0c33b894c807300b400b8439005e16cc3328013131219cc4ee88750d6216bc4058803008a28544fe865b08fe121c24286b5135629dc33b864f01ba257c4a386c70c220af2017ca6f0026275c000867712b100b60298017005a00bc330880515462b7c4bb8661100a00e411689188073198440285850916069448c894b11da3b42017c96f005b04dc33c8039125e037c09b8053002e29bc43c85b315462a9c00089610282244c01789ad099607244c58b2f1142202c4018afd005a0cec08b402d92263094016826903a6048c4a441178b66161437081171a5a1e64137821b02de0ed41eb83fd0df500be0178664822f196c0cd402f90062ba44058a150b66))))) (q (q (q (ReplayFast.packedGroup 6 0x440578185000a0b3c0648017005e07f2025c6bd04ce0d6c31b812907a2085456081e3026a080436b804b103a279c2fd40af8176270c4ea89e301be004400282cf002e27342d981e512e602bc2a289870a9a0bec05e8d2305a607da05ec54501be13f4487892b10e221f46f08cad04d60c44651881b068a0d1c0d081130dde1b8c36081d7052d02be4958011121e122c4e1887101be12b400282a9130e0a9c2d9854d04d6000418887d5104e04b45f886f30dd21cc40f6881b102a1bbc3b78753192a23045e588f3113a02f4057829703ae08fa0f2c2cf18a22e8422d81e50a46066462141e598a2139c4b980f9117102ee05d81fb108224bc069892303ca151457f870e83f702ec008801703f60a2c00282cf05ae244c483890b0a8a07f469181e314aa082e33d890c83fb004c59440bb8022001415481fd108224bc49280d31bce248c493865f100a202c4018aa31502285452b8155056607fc01180ba83ff2a0466f8bf1181907f600b81fb00220b5c48480cf121616cc32f8805006e09820fdc01105160014167825083f313f44c8417380de1abc00a861d02e609020fbc67b13b507be23c85031a62198c64e8aeb100a254c53f41eb814a01fc04081e9955a02720edc95912a23b244a64111814a020403f81390222041a0dbc9a5113a269a0c9c6bd0962085c1ca4177929e0134220895082db20d46be416b900a2a040bb8c0e81d3200c52b80e8826302940a08c07020d03a653e854509fa0cba05dc6791251011e33c8106804735f460382431139004601180110ce606ec49580df008e206c0db8572808f008c008867313b6273449580df032606ec66282650b5e005c2ca86ef0ede011c53340518d620d74185863903b5004600881ee806301440b5402f81d20d440f583e50d11006601780168023008c4f180311352004400c80170916008c49588710b0a273406f89db11da1f5416689868023008c01889e3004626a44e6892b0bc62754008838101be07e42d9887104d6000418881b70faa209c725881b102a393c09681d50b2a1dbc3a985cd0902120c4c383bd0d921ccc098823e8023008c4e689d50bc626a406f860b0c12004433d847f0aa616cc49580df10e225740b6826b187214245ef86291069004601189cd01be24ac00b80190a96257400087d5104e04b42d98e4f0efe182430585fd0b0a122c133898703a20f7430e85dd1bee118c05d8e9f002102ee06f892b12ba0c4413588710f6e30840a887370ea61db46538d110902120c0e0834713e500c601189e30062005c0118019139a0236245892b10e2161406f89db11da209c3ea84cb13aa231460383d116f100c601189e3011a008c4958679139a0e042f180df10e227542d9826b00020c440db87d5104e392c40d8815149204b40eb81d50b2a1dbc3a980311be602ea046c02301be273433c86090c16178c49589d50b66023433d816d9256037c438895d1bc209ac008881b102a07543b78753017712140b6408d939a275406f86090c1621c42848045070216cc00087d5104e2924096883500be1bca023c92b0b9e07542e683b101be21c433b808d017629ac4878987184a02f445083b5144500c61358a71113e1bf42be40198046270c06f80470b5e13f44e680170ce6331456c881b1386165433981bb0b9a0ec406f892b003216bc27e826514e211fc4d488710cee257404680bb14d6243c4c3803103d107be011897283db34bc5ce8c2f0d9907ae5718b571cfd011e01189cd002e011c4ea41e98b2a22842e785cd0dc207541da889f04361dba009c01310e50796009877083c3004c3ae41c9802625a20e1c013158d06760098b0a8337004c53a41278026049a0c1c0130b0505fe0098cae801b004c006417980263b520b8c0130afd05660098ed882a7004c6ee414d802638d20a5c0131d5905260098e828283004c6e34139802637f209bc013114904ce0098e26823b004c544411b80260ce208cc0131b5d045e0098874820f004c4ee40ef8026251a06fc01313c1034e009892c819f004c48840ab8026266a052c01313ad026e00989c48113004c4f240818026262203fc013135501c600989ce809b004c4af40478026278c4e1892b13c2011c0dd89db193e1fcc15385b300020c4414e87d5104e392c524889d025a2fc40ea8bca808f278c4e1848b0bc619ec00985b312562784438895d04d6000418887d5104e29240968bf10dd601e437986ff0e6a011c0268685011a392c40d88151a061dbc3a98ca7029a316a026c31104d6182c0228c2f0a2620546688acd0ea6053421e404780262784495895d062221c401880450d0a0234725881b017a075c2ca83b6808b182c5814031862209ac28980c319a1009e00989cf181e26f2011c013004e008c49289cf0cee336c4ab402d934627444e4866110062ba404e8980804f004c0138023139e27440168e2b170e272c03b86610f4a2f2440284dd15ad00b60098023139e2494330802d100900be28d86bd0996052a016c0010135009e0098023139e198449288050002009a011c013005a008c2d7802f13ae26fc27e867315e100be00980230ce610e42d7802d002e122c330880515462b7c01789750026005c245802d004616bc21c86730cc220145518adf005e16cc022847f135627145538a9f0cee257c018814909fe0c3c1f581530266) (ReplayFast.packedGroup 6 0x26541f78c7f00ee007c33c40b9800219844028a8104c6099c4018a57101628545ab81a503fe094c27389910172031e26c84c2817300042d982e107a21774024897f03c637b202fc0570cc220343e2880314ae202c50a8805150229744ac894f12aa04cc4ab812d17720acc4278b8f01421a3c3714005800a017c052808900e216cc02681170b0a12b433088051016200c50a8a5713fa1ec452480b901de09c4440872d10321e640f384c68173010404ac001099623c203cc00103be0774622812480e7000413381cb05d6132c09080b115ba11cc2948033053606a45838df711ca04ea02fc095000a132c02f89d913a225dc0008661100a2a040e5826700e5017e330880515462b7c40189fd14ae025400284cb00f2017c25680b9014f00840d28d17127e381413883430e5a029c39583888173132c0638940812b0014265807900be0254330880515462b7c0948976812b000417084cb03222d5c0428ebb002a14a405c84c308da0f941c580948253000409481a511e225b2094c00111e225ba03cc00112b2255c4a586610396099c4788805150201ce03c84a309ee31145e48ad9065217f40398e5480f3000433088051546099c17585b3076233842e885fd00ee074c09d8ba703c631ac11e8dac80bf0014265851b094a128c02f80790996146c25183b10cc220144018aa314ae04a433c888e8253132c28d84a3076219e403b8b871c1a17346e789f480f315840c883371b6a13d433c87e508160e4202fc0050996146c251894b0d7a2c1c403807c800b12b4002805f00db045c052804d011201c404d80ef023a16cc13883490cc22014401875514ae27f453e869f153a35f45f8872d187601e437480a707121cd438883a102fa340c5dd405f800a00d402f81290cc2200c52b806d13a226f449f834314f901b6330880515462b7c40189fd14ae202c50a8a8100da0c4c18a813513b225244e385b304e2023c2ba80a30f321b84373889f0fde113209ac1a5137e151426f412980020bac0028661015f20144058803142a19e45518adf170e02bc10f89d0815f295c05741199abe232206ec15117d5035600080d51b42149c0058766806b2564424893112c225544ab85b30cc220144058803153e2a8c5408a1514ae05545248c2713e2144c56c80350cf1001600280a5011201c404d85b30cc2202c4018a1514ae04b406e40ed8cc2200c52b8dad0d3e078c19e8b1481bb022402686611006295c5f8880b142a201437282a90012010400086611006295c044867914fa034e19e8e8c8187015c4e889bd018313f429a4005800219844028aa315be200c52b880b142a2a0417082a901220014036830d0542017c04a80c100ee2e1c05780268183000404283c70822085c7464005800a2582048c09100be00045518adf15020b8404284190cf201dc5c380af0d0a27244e889cb062a0c4c524816c815f00045408aa31c66274c4ef89c102aa07fa048c00105c2255c719867912b501b6330884f100a202c40184fd0a12285452b89bf10c2271c0c389bc80bf25bc426896d129625dc4b5865f100a202c4018a81142a295c13181fe80af09ec0004021868e017a00cca1f01a1005e60786830a062642008c55d18a90016074895480030044000818512e5000600b80010022014400240178022005c1458972802f004400280010cee0b3c359835d04ce35b41ca811902d2052c009818b0365004e13386b301220864616845317010006009892b0022005c00c89a913aa278c06f89cd130e00844ed82cd12761f542a5800110f900864d4892b01be0da43d3809d0cf1005e009801712e5004e01080570032004c48f88f7125e249c4928de70cbe202c4018afd142a295c0968e4f00da154c33c837080db1614008891b07ba05940af8b7c80af00440c2801780ae0082009c02100220b5c0c28057002e24242458b2905ae20f40678585002623b410540578d7a099c0088005041e332c0d7821708e2005c26884550b62015c6fb4021803200844f189c313522aec036890f125600444b989d510e2037c0028017139a16cc05783dd197a14f431580bb150200040f6895d0de6152c0cf86da81771e9c3ea882709762b0435080dd03c60cf40bd40af939a16cc245887101be02bc4ae867b13b606ec736882715020a2413e81c2815f16cc1358001062235cc3e088270d422b4443781610ee6206c1fb85950dde1dbc24186c503aa174c14b80c3008901b6082801900422aec4d489c313aa278c495887101be27342d9898707ba153465e862b00da004400282a905b501b63a5874d0dc607b440d88150f52295c6e484ba80430064010892f124e249406988410cbe20144058803101a2a7c50a8a570f8a01b2010c0110032001432f880510062ba4010808913b2271c4c589ad000203c406040218cbe202c50a880505ae0aa402580211bbe01dc5c382608097050403f80a500960202010c5e30cbe200c4028001015e25644d289830042152a057c65f10062ba4154808d0a9603a40c7897e811b254470d894d009705940764019815e00644f1897313aa2734495801701be023400882cf000a032400b802f10fa00043ea8049009500660578011030a02ec493892f01a6210400882cf000a032400b8019124a00bc43e865f100a202c4018a81142a295c089c187017b0c5428486868177)) (q (ReplayFast.packedGroup 6 0x2a8c5748adf034a254449881cb0aa6208c47d403580ae198c4018a9f14ae0b9c0a2869b1baa1eb437c84fd0e1d00ae000801f000a00ac28d8e2d006a25644a089a51216015633189ff1c6100d6015851b0b0a007c2d98661100a202c4018aa30e8e285452b8adf1492048401a4053819224e201ac0011c5a001449888fb0d7e254457489fd129a3a8422583dd1a3e1a6c15a88e28057007c00280350cc6200c52b802b005b371426f402b800a198c4018a5700d6201454082631016285437c861f0cf207fc4e0401f800a007c4e489d112ae268c432802b1326198c0f78477100a200c5408a57027e1ec4068848d0cf2272a015c005003e00b4002801f1346255c4e889c900a6198c40288031502295c3d8802b00221b443dc8055067a059202ac0010b0a122c16f8037016e2f243428419062a1462029c005134627444de86f10cf2373a00fc005003e27640298001134a0b7c3308805100638cc030405380020b7c33088051c6619e44e9401f80ae007c00285b30cc220144058803154629745408a1515d22b7c0aa8053135a01545fb899d11321db41e0813f04f21b044618a41084e1e142d18889017e101c1ef83a680ab00040028053135a19844028aa315be16cc16f8e3313be015400082df116a1af46c6873904ce0d6c09440558002198440282df1c66277c4e3808f02d619e2029c661100a2a8c56f801f0cc220145408aa30b6605544058a151006295c0ff8747024900664d0899118fa006200fc00105be0aa40028959109225444b085b30cc220144058803101a2a7c5518a5d15021d1c7198a1514ae2ba43e2815512b604b4727801f00a6378c00c894e80a7000415481cb11f603fc33c401f92a221244aa8e1b157a2f0c0298764800b001402a896d000a01544bb800500aa25bc00f800500aa252c2568661100a202c4018aa31502285452b89fd15be098c05381ff019224ca002c01f000a12b4052804d011201c403680ab01de16cc2c282710cc22014401879908f2032202ac01f095a01542c280a3139227444ab8865127e198c402880314ae27f405380c9868609c452b89fd01922202051c0550b0a007c002811913b2267443c8961129216cc0b082710cc201dc402879908f2028a08cc0550b0a007c00284ad023221a44ac89950cc620144018a5d150204d413180bf000d04d64ac8941068609c452b89fd09be03266af8a9d0191046602a8661100a202c3a38a1502321614330880515462b7c3a381a501da01dc051c56101460124093c0010d7a01dc17582670c8a0604673814a8233015c55185b31502055456f8a5d00aa007c002894f1262048c08c8bc90d0a145c1c3412380ae2dc459b8a9a8233000402b80770bfa16cc4a68b01014623ec024816704ce19140d382fe814700042b086bd035e0bb426781810b55015602b801f000a198c4028803101a29745408a5713fa1f1402a89c913a226f44ab8865127e38144c98db70f62309c15982710e5a30ec30f8687045e22fc18d40558cc6200c4fe880b142a20145408aa3003e001408c89d9133a271c43c8961129216cc63f8cdf011e09c40aa80550d82028c3cc87f1089a220a08cc663101a1f1440189fd14ae2014540801f000a048c4ac89bf12822654131850d19be309c0478c7704e20462091c663100627f452b880b142a20145408aa3003e001425685b30df204b40aa8a4900be04d40ff893d0f5a09c4064c8190abd031e02b8071014a16cc04481170102052411486790272049c50283d70372236c6a9401f818e0014055801f0082022400082df0192029403885b30cc22014551808102922cac0e985fd00020b7c0528267024604ec09c8b58818f031c4b680c712ee031c4b7801f0b0a19844028aa30e8e2b7c092894b018f007c00280c713a2255c4c989c900022d5c330880314ae2014540886505be1af4133835b02c600545e48c130d0a10fc28a895302cb19e46be89ca818f001400f80c702ca265205fc4790a062a6c44c80bf0c8105960b2826702c5059602b8661100a2a045518bc90d0a145428b8a870355031e00082df003e161400285b30cc220144018aa314ba2a0456f8155018e26744b08161006e032423c8503122622643cc82790c81058e0008d8d0d7a0b7c1ad814a82c316cc330880515460f045e4850301d9052e2fe8077025318dc32a40c78cc220143a38aa315be007c2c28005018e04960d28121806e03b63308805154616cc540815510062f243428ce1062a2bdc1dc86c118da168a063c0011006295c2d9880b142a29244028aa305be0aa44a780230d7a3634133895b06b618dc6c7894c803f001400f8041014a0224038809b015622cc0768679027102e6052807101562d5c0638071014a16cc15483d10bba230404081b90291007e002801f0cca20144058803142a295c5408d2912da25bc5518adf12ee182c4a581ff12d5007e5ab80050cc220144058803154629745408afd142a2b7c00f89d9133a271c4b089d102fe337c63f85b31792055402287eb0172031c23c8d63019a22640cb879c818f000412984e7018d02e62d983d10bb205d44c584310c5d007e000800500be19844028aa315be200c52b8a8114ba007c4e489bd132636dc3d883ef19be2fc4159884f0de60c3418986cd0856058c24d401f800a017c330880515462b7c54080b9137e) (q (ReplayFast.packedGroup 6 0x24fa04bcbf11502337c485883d12120246159825c811f015c5518adf150229744ec89d102fe2524730899d0b66055413a849b078212ba043c069007a001416780af0cbd01be049899080d300f432f88051016200c54f8aa314ba2a0450a8a5715be01a406180bd010e0064037898b141a2672043c9bf030e271a037c00116ae015427e8a4f15b20c3431a83af16a101b600084cd010a2f0421b8d9c80d30004002803d0cbe200c52b880b142a20145408b5700aa099c16784e7012201a426c84c3098a0f9441280fb0586077409d406980022d5c2738055087e1a3407c81e309920f4433c8b87008627da02ac0011cfe2252021c07719be2b64342814d0a1a04bc288831317e2215402a403d80ae00144ac884912c22554034893105aa255c47d894d0b66197c2a68349100a200c4068043038e2a8c52e8a8114ae1f1406a803d184e253c09984510bc61b8c05040698552255432f880501d22a8c54086790079018604d8a5700e2022408b807f02822af404f8c8910dd0156360883500a901762848da480ab20ec34f403d80ee1a5456c868502ba256c4ab85b51be60152018c94d129e01744ab401b8a0607e200bca83002d001600d80410036001402680610002029420480ef04e201ac06786b30ce6041c2dd81170b5e0204771807f0cca15ac402880b1006374c3a08c4d142a27f424386b5006200f2030c01b014a0014040809b0ce6041c2dd804d022e16bc0388665100a202c4018a5d142a27f457481c90d6a03c403f805b00be03bc06782710e823134243803d067a00fe00086b305d622d456e81b31152021c0b9403d84e22d8c15d80e30c9500c619e817280570334480401f934211fc1b2401b807e25bc0028673007e01dc00d802b000a16bc332880510062a8c52e8a8115be252c4b688fd12ca05e400f80be805729bc00d80050ce600fc0308b8700ee16bc015806f1546023c4a5827119821e62015ca8114ba2a8c03b85af1cea08443cc894b04ee25b44b2817919c20f0454d81430d15006e33280050ce62e1c01f806100ca16bc34c880510162a8c50a8adf009200c400d803d005624ca01ec93112a2253423f82a480372a04551867300ee006c0e98eb28037000401e86b105c23864151830d0236035c5d6868b00d213dc11885ad058a07c4321801a80631ac42b584cb14ee130c36a83e7032a0f94723814f006100ae4b3802b11f901960df800080c300142d780770cea2f2201fc001007e00143398b8700ee16bc0308959132a019423c840917322502030c0050ce601dc01f806d00c1023e49b8b2b126901b60028665000201ac13382eb081219cc5c385af100a202c4018aa3142a2ba40378a2503a604ec0f185db0c3a025c0368e631ba615ec29f821119ba3914138876c80df255c49f8bc7132501b6000809703e501ae000826705d606bc107849119ad018601f800514de19cc03b85af1502005a01fc0050ce600fc4e48b8700c101964df84fd17910186002867313a6256435985af006625043328271100a2a043cc857508fe26fc4d2814700e5017e00082ed0019016e00086b306ba1f2c56483cd01fa01bc472403f8002015c13382eb000a00cc3598673170e01dc2d786611792201440184f709fa141c2848aa3150227f456f8685061a3b041c7818d067a0d7c383843f00aa0c4c370872700b6017c01f85711dca169c0da81091dbe09c460d8bbd144a268a02fcaa315be26f41b2821d1279016e6ec800080ab015c4ab8155070d00ce0008ac906ba102435988cf15ba004c042811f0065014e33c89708073000435e82df00ca06b429080b70962085a00cc0570181001600c8041003225dc00c896d003225bc00c80050b661984402880b10062a8c5408a1514ae2b7c0aa80391296259c0088c0d027e259201cc001003219844018a570b66202c50a8a49025a20145518a8102aa2b7c4068aa10e8e1d540028039034a07fc07685ff12ce00443798c0d0e620c5442784f702b605440ab896b1c5a23f408a80e100a6196c259823f060e0704560405395d21d542d987991132071419a83050bb21a6c25a40399296006600c8005011207ac0028019011219844058a150cf2044201ac07f009a022452b8011014a1ec457480710b66045c04d8141026239b433c847f183e39c444c83df015900ae13880e70cca201440588030f3228544fe8ae90906120450788371a420d040f3864b066a176445886210789007e189868a80330004002801f003227244e889571346219449f805b04ce1af402a89090396394c4c98d6503de1aa428e84730a7e1e0200cc057003e001400c89d910f226b44b089490b6609c4330880510062a8c540879913fa055423f803903ce237c3918bbd006e289200cc01f000a006403080190056007c00285b30cc220144058803154629745408a1514ae2b7c0aa812d034a00d200cc02b003e001400c8959128226944ca80eb04e20d0c3318d0f100616d412640198056007c00285b30cc220144058803154629745408755142a295c56f8155025a292400c8585006a014c00889f1062a04fc34380dd126d00d64a889311bc6253c075813c803319844018a57101628540968805154616cc540815515be2974002805f03fe0062015c01f000a00ac01a806192b225041a989a4806b0004002801f005600d433088051006) (ReplayFast.packedGroup 6 0x1401080cf00e216cc16a80ef0112013404d865f0a9a201440588031546297450a8a5717e2002405581c901720182004c001002202040028021019e0b5407780a50136197c4058a15100a1b944018a5700e216cc044812d009a2fc400487970a9a00d433c80d3012500ae2d9802d0ab6157401587d5158a28140f1813b03a631ec512827904ee1f243ef803a80572a8c508802a805b16cc5b683e107be00ac3d387d5104e12dc5028b9f0d4900ae55186e50f3217342f9827904ee0c92010c0010022022402680a5000a0b3c040802101de0474038802b0396021c0a981e0805716cc0828089022e026c32f854d012620144018dbf14ae27f40a085490a9e035420980aa8043000400880a5000a0b3c0268081011200840e581f5005a02ac03f8153033602742a987a70f562a8c52e8afd142a109443180570102029408b807102b216cc2788a12804300041548011014a0414044809b026e012c405868d01b628540f1833d113a024c02340118056001401080310022020c01b8dd703b6197c402880b10062a8c5408a1514ae2b7c0894011800200c4010802b002204140e5820f067a01744ec8961129226b44e8898b00d309c43a7405d9b7e022c2a9898c806f242c16a8940806300040088031006e0014010808304ce00ac35e82cf0092197c322880510162a8c5408a150d0a0c3472a80b10352364c1b7886b04ae04ec10181d3170e173c6ef40378002099c35e80490c8a049c2b3814a8063000401082670056004435e8005059e072c1078cd7067a0c341958d650a3a11cc3c0853f0ace0dbc0a5824b0e722bbc4ec8961129226b44c58bf71c26277a010c267005600440028163006201a40108961135a00dc31d899c806f000448989d913a211fc2d988791b1a161416788b5010a10644c583dd006e07445598b8b191a1f6c1da855104f209dc3c187930d8a1b4c3c7810f08d60fd201bc9d907ba244c4e8847f04ce1614167861d1bee1ce44ef86210c4600dc3bf87a7039e057c369403787ba16cc55187990b9e1f0c13b81d301ca324c09d402184ce058c01b800104ce058c6c686bd010a10640ed865f100a200c5518a8114ae2b7c342805d00420c3418986c11caa02c419e869f1aba187441d8203134d01a600080310022099c0b1802b0396084401b89d913a2262c034899c80630044015800104ce058c6c686bd0062197c4028a810d061a1427b830d0f0202c42b182168063000413381630b0a122c042865f083220145518a8115be1a0c3428af70626089c4ac8ec712ad00b60008267035e335c0c9851d1ac900ae0088005059e00b404680870106013c03984790a0600c43ce865f00522014405880300562a0450a8a5705aa02f44a08187127d01ce49b82d51201013e000808704ce1af426586a300f201cc09d8d9310d606a40278084810f000426781af041e335c043819906de359423988e11a1502360168011000a0b3c2b0808700fa0124093808300020044024864504ce1af400282cf0cbe20144018a8114ae1a0c34284f7061a16b405881a9067a364c1b7869f10d6095c09d820303a62e1c7148e2b160238ba03ec6bd0996146c03e8b07100e128a043c001075a335a016c26700220014167809502c600b44ec89d1133a39844c585b30b9a1f44532803d08f201a62818b1a807b00045ab80551d7607d404a8039007a13dc28e84a118e500f6000803904ce064c01e840b09ea02d451b804396a20dd453c403d987e0002016c011012a099c0b1802d006f197c402880b10062a8c5408a1514ae2b7c3418c130a12253c4c98187132900b6000809504ce058c35e865f100a200c5518a8114ae1a14186867901622e1c19e869f1b9a38ac5958e2e8023004401e80370cbe20144058aa315022854016898b15be27644b089c7129226b44e883dd19be09c42d985dd1ce2055445081e717c900b632f880314ae202c50a8afd020a00b44df89bd127a1eb44d0897f182a04b45f4844f044900de002809111f60b54498402d80ae200c52b802d056620343e288050eaa2a045518005020a2b7c01b8cdf0f622fc4371871f0e96117c16c881104e20d0c65c4037800a386c4a8808d129a36fc1568b7c8023004401e803713b221e44e389ad13a216cc12a847f0cbe106c0b54037807a0aa40088037137e26f44aa8861134216cc32f847f0aa639c440588031b7e2bac44c8279142a0d1c1a280f6806f197c4028a9f15462b7c00c4011807a00141678043137e26f44e3895510c2268432f88051016200c5408a1514ae098c0088c0d027e264401b806e80870aa401e8005059e010c4ec89d112c226b42d9865f100a200c5518a5d1502337c0aa806900de244c5fb817f133a33ac44c898f16dd01a602b8879020a0b644c5874d11421b32021c03d000a0b3c034806f010e010c32f408f88ae04ea021c6791006295c4028a8100ee010c5dc82b31329021e0bb865e80df0004042800b031101a602b82a9000a041416c874b0e9a1d4432f871b100a200c4068aa31502295c3e28adf006e05dc5f88cdf03462aac22f86e30d9a1ec413189c8806f000406c830d006e1a1201ec069007a00140488105010e197c4028aa315022b7c05e80cd00da023c1e5806e8123197c04188051016200c50a8a57012224f416a890681232a0466f8bf1012e0b544a088450122)))) (q (q (ReplayFast.packedGroup 6 0x261a005c00315c2276c48789a901ce27344f189d50ab615744c382cd0c0e1f7424084830e92192c5b4400980d200e400740078a96000c4e189d513c6257400389450af20024001800515c226642868343139a16cc4c38a690256153417d8e6911ae0d24305847d062a1b3437086f30dfe309c414882d0f3e1f1424d8c87005900260028ae10006001c2bc894512ba270c4e689e313aa00244d48abb15f635cc2378829104e120c3a28a81173a098c66f86c10dce1b0c3a881e70e5a2da407380368013000c0028ae10916278c4ae8945068627544e685b3095a19e44ed81bb193e35f442f808b104d001e00280031386001c4cc89cd13aa261c127812a800f000c4f189d50006001401c89cd0042002c003806f0cf2276c02588271cfa0182003c003139a261c15489c30b660414036805d193626a402381d307ba0ec45fc80ba800b037c001c0050cee003402080050056003404480a5002e041c09c80090d7a000c1a88082800700340528017020e022409c800300e2001c0088665100a202c5518a15140a078c00f82670276074c0c14009801a01c42d98089000602ac08b800505e6026c09b88051016200c50a8a57149228146038d7d0046153c158400180ca008429480008007003402080050cee002400680a5002e022409c80130d7a1614002802b000e007c001808300760d4403c8081002207a40ce4013801a301404d400d8026006c00a8009001a259200dc015000a042c00b8b8700ee0014179865f013220145518a810dca2b7c56c85170a2a006a006c65f100a2a04281800d0d05006e0298155044627244e889cb1b9e3a1a006c4790a060014179865f17fe1e74402822b005210ac0064015800a19dc00e802f010a005c00a8b870916001c38e8df917922014405880315462a0450a8adf0d0a05744b68df302aa173c02b81b9037a1db400d8585004a11fc0db89ac8037001c38e8b8712da001c26b808c802b005c5c3802f010a006c32f801510162d244e8401d800a19dc0178007003e021400b80090cbe200c5748b87004e005448489d11346007449f4027800a000c0e9802b010a0d44041854b0d7a197c4028aa31502303c0138a25137d00be0428007005e005c5c3800912da024438e8bc9011a13f403d409180360052046cbc90cc213dc40283630945022e540868502ba2a8c2e781551be6015c3678c95037a1e6203dc4cb12d500be0428007000a099c03280210006074c00b8b87005e002403d8b671bad01ee5e4866109ee20140008aa31502132c2e78026805f00ac1a8802f00f5021600b807680032a4400040838162000203fc645000101ee223800080e73634000406b91e20002034c1cb0001019658280008007000c00040619d1a000202ec37700010166351800080af015c45e405380ae0e1a026c7f70001012e7198000808f12fc00040438a76000201dc8b5000100e616f8000806f015c16e403180ae0762016c057019500ae18e8000803f0bac000401b85c20002009c6770009001e00380410012006c082801f0a06004a00fc001037e001c4b2401b801200ac00d8007020a007a015c00105de001c69e830d0cea2ffa00fc965002711e4009400d94ba2a0409140078002001472182ed063a335c00380710102197c4028a5d0019005e33d8004800f0004002831d020a390c1768cd70cee197c4028a9f000d00360e48008800f29740048a35019a001c4ce40098a960016002800d00810016004867300ee0014006896d12e216d4167801480271e7401480cc801b002400280170026375c2d78011001a01cc28184790ce601dc01b8b1b005623fa00bc00d002600242d7867300d6005c0268071015602940778081013609c41464017801216bc03b80170cbd00360098009000a0b3c3398b87001a00446eb8077002b000404c888b16cd003600980090b5e0014167800d002a013403880a500fe03bc0348080801b00340004015801219cc03b8065002616bc32f8805150201b4607801e8027000400488cf0002002400282cf06ba016456480f300f603d400a80510066004c10c83cf08b100ae16a893480430214000401181de0b540674007800e00644c8400980120104004897712de004432f88051016200c5518a81142a295c56f894b022625b2008c0010cbe201400282cf12da38cc029400980ae00141678011022e029402680890042033c16a80ef00e216cc0408009005a02ac0ac803100fe054c0cd802b013a154c3d38a0b19d213c4551850104ee284a015c00102a601fc05582670d7a0d6c6c680cf0102029403885b3022e00e401a8107027204440158d7b191a1f54301853f04f209dc52e878109ee190201ac6370e721952018c001014a0224040802d0156056413386bd06b636342c280710b66033c026811716ae3aec02a843f006211e401a810702720be4301860100762b1444e83d703c604ec0e9814917261f242828238807711e42d987d50fb629743cc878302e209e413b80c502dd00d635e86370caa17f439c87fd163500c60528089005a02ac038804d007a19e43cd87a1020e28a436b80c7110900b600082670d7a0d6c6c68095010a01fc007893b020e18dc3098654801f0004042852911e2025413386bd06b6064c2cb800f1172005420584f51b6a010a007c101001e308c059842f09e900260088081014a) (ReplayFast.packedGroup 4 0x276a005c009012a007c0274009800a000c00389cd13c6270c27e8545001a19ec00380090006278c4e18999130e000c0028ae1139a28343cf801880130014570800312ba273400389c309fa278c2a2800d13aa00244a2857908de0d0c4408487090a20a441387451502360c5ce8cdf04c60114360874d0d86079c5b182c1006e04345b540098006257400480210832002a006c003000a278c4ed8c9f1665002e001800515c2278c4e1854509fa27342d989a908fe006457587a90ede30740548b2704ee0f7c36186c50f1a21bc2348abd156a0b42004c0210c26019c00f826700da2d5c02a8635081a17ec0e6808e800f152c00189e312ba002c4a283430af200244cc89d5139a16cc33c89db0376327c00389a918de11dc3f18829157e0f4c59a85f30f92081410482070ab606c439287870062040c2e940078006001457089e30cf2327c0dd89db003e002c2bc89450012266400389d5139a16cc0438561130e29a40248b4100fe33c444483db07ae11f43e48a290fbe227460585f303c61b2402687890f66100c3b48bec8017000c004800713aa278c33c81bb193e000c4cc89cd0016018c4d4400b800600e44cc89cd0b66261c53487cd007900262a58003000e01f44d4806913c627544ae8009128a15e433c89db193e002c47488290be2)) (q (ReplayFast.packedGroup 3 0x42d78007090e099c00f89d5139a261c33b805f0092270c27e805b128a19cc4ed85bb03761a0c025881b0faa165401f8cb506c21aac0e980430402314c1c640078006001400085af138613f433b805b0af2275433989db0b7606ec5384001800625cc00189cd000e002400580050006278c4ea867b13b606ec00089990a0611e4001825e8003000c00084cb0aee261a005c003000e002c00489d5000a000c4cc84790a0627340068579000626647348986801b00140018267133227340b182448017000c00389e3001626a42a9847f001201a44ea89cd0b661c040018267003e1af4039806b06b600ec4c380350726) (q (ReplayFast.packedGroup 2 0x1acc33989db13aa261c303857900560d5c0414009800a000c00085af138613f400386730376275433e8003000e00042d789d50ce6276c2dd8677006615e42f24007800a000c4ea80010ce6276c2dd81bb0b5e19dc02d8579000e01d44cc400780021acc00384cb0ad6008402c8067081d001e0018ae1000a) (ReplayFast.packedGroup 1 0xc4b98005000627540008673037616bc00380091332140c33e4009801201a40018007135200040048051128a243c07385af08fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h64 h84 h116 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u84 Z2680 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2686 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2691 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2692 84) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u84 Z998 84),Z1869,Z2759⟩,⟨⟨(R u71 Z308 71),Z3941,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1272,(R u57 Z2078 57),Z3178⟩,⟨⟨Z522,Z4021,Z522,Z522⟩,(R Z1450 u61 61),Z2334,Z3417⟩,⟨⟨(R u7 Z701 7),(R (R Z4106 u100 100) u114 114),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1623,Z2433,Z3656⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,(R u6 Z1063 6),(R u6 Z1915 6),Z2818⟩,⟨⟨(R u1 Z373 1),(R Z3966 u114 114),(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1318 u89 89) u122 122),Z2158,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z563,Z4054,Z563,Z563⟩,Z1510,Z2359,Z3486⟩,⟨⟨Z752,Z4124,Z752,Z752⟩,(R u1 Z1650 1),Z2474,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3907,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1126 7),(R u7 Z1965 7),(R u120 Z2889 120)⟩,⟨⟨Z431,Z3986,Z431,Z431⟩,(R Z1348 u59 59),Z2205,Z3317⟩,⟨⟨(R Z627 u69 69),(R Z4071 u115 115),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1546,Z2383,Z3572⟩,⟨⟨(R u1 Z804 1),Z4142,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1710,(R u57 Z2505 57),Z3759⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3923,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u84 Z1200 84),Z2005,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z478,(R Z4002 u114 114),Z478,Z478⟩,(R u84 Z1403 84),Z2283,Z3353⟩,⟨⟨(R u70 Z661 70),Z4089,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1570,Z2409,Z3606⟩,⟨⟨(R Z896 u114 114),(R Z4165 u124 124),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1763,(R Z2620 u59 59),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1022,Z1879,Z2770⟩,⟨⟨(R u71 Z312 71),Z3950,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1280,Z2086,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z530,(R Z4025 u114 114),Z530,Z530⟩,(R Z1454 u61 61),Z2339,Z3437⟩,⟨⟨(R u71 Z714 71),(R Z4111 u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1627,(R (R Z2458 u44 44) u64 64),Z3665⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3883,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1076 6),(R u6 Z1923 6),Z2823⟩,⟨⟨(R u1 Z382 1),Z3970,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1322,(R (R Z2168 u105 105) u122 122),(R u125 Z3251 125)⟩,⟨⟨Z577,Z4058,Z577,Z577⟩,Z1518,Z2366,Z3500⟩,⟨⟨Z775,(R Z4129 u124 124),Z775,Z775⟩,(R u65 Z1670 65),Z2483,Z3719⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3911,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1139 71),(R u7 Z1974 7),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z440,(R Z3990 u32 32),Z440,Z440⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3321⟩,⟨⟨Z633,Z4076,Z633,Z633⟩,Z1552,Z2388,Z3579⟩,⟨⟨Z814,(R (R Z4147 u114 114) u115 115),Z814,Z814⟩,(R (R Z1742 u100 100) u114 114),Z2551,Z3775⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3927 u115 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1220 57),(R Z2034 u56 56),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z490,Z4006,Z490,Z490⟩,(R u84 Z1409 84),(R Z2297 u61 61),Z3376⟩,⟨⟨(R u70 Z673 70),(R Z4093 u32 32),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1582,Z2413,Z3613⟩,⟨Z916,Z1800,Z2706,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,Z1890,(R u120 Z2781 120)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3956 u100 100),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1291 u58 58),Z2126,(R u125 Z3193 125)⟩,⟨⟨Z538,Z4030,Z538,Z538⟩,Z1488,Z2343,Z3446⟩,⟨⟨(R u71 Z723 71),Z4115,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1636,Z2462,Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3897,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1097 70),(R u70 Z1941 70),(R Z2831 u56 56)⟩,⟨⟨Z391,Z3976,Z391,Z391⟩,Z1333,Z2183,(R u120 Z3298 120)⟩,⟨⟨Z583,Z4063,Z583,Z583⟩,Z1523,Z2371,Z3519⟩,⟨⟨Z786,(R Z4133 u114 114),Z786,Z786⟩,Z1693,Z2487,Z3735⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3915 u100 100),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1152 71),(R u71 Z1991 71),(R u120 (R u116 Z2902 116) 120)⟩,⟨⟨Z459,Z3994,Z459,Z459⟩,Z1378,Z2262,Z3328⟩,⟨⟨(R u6 Z642 6),Z4080,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1561,Z2393,Z3586⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4152 u114 114),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1746,(R (R Z2565 u52 52) u58 58),Z3782⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3933 u124 124),(R u7 Z292 7),(R u7 Z292 7)⟩,(R u57 Z1229 57),(R u120 Z2045 120),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z500,Z4012,Z500,Z500⟩,(R u84 Z1418 84),(R Z2302 u61 61),Z3384⟩,⟨⟨(R u70 Z679 70),(R Z4097 u32 32),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1614,Z2418,Z3627⟩,⟨(R u84 Z929 84),(R (R Z1820 u44 44) u52 52),Z2713,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1054 u69 69),Z1905,(R u120 Z2794 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3962,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1295 u58 58),(R Z2142 u58 58),Z3211⟩,⟨⟨(R Z552 u44 44),(R Z4050 u32 32),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1500,Z2351,Z3472⟩,⟨⟨(R u71 Z732 71),(R Z4120 u124 124),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1640,Z2470,Z3706⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3901,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,(R u70 Z1950 70),(R u120 Z2840 120)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3980,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1344 u59 59),(R (R Z2194 u44 44) u59 59),(R u120 Z3305 120)⟩,⟨⟨(R Z601 u5 5),Z4067,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1531,Z2379,Z3564⟩,⟨⟨(R u1 Z795 1),Z4138,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1701,(R u57 Z2497 57),Z3749⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3919,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1158,(R u71 Z1999 71),(R u57 Z2927 57)⟩,⟨⟨Z468,Z3998,Z468,Z468⟩,(R (R Z1396 u20 20) u32 32),(R (R Z2275 u100 100) u124 124),Z3337⟩,⟨⟨(R u6 Z650 6),(R Z4084 u115 115),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1565,Z2398,Z3595⟩,⟨⟨(R Z866 u20 20),(R Z4157 u115 115),(R Z866 u20 20),(R Z866 u20 20)⟩,Z1751,(R (R Z2615 u52 52) u59 59),Z3789⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3937,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1235 57),(R u57 Z2070 57),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z510,Z4017,Z510,Z510⟩,Z1439,Z2330,Z3390⟩,⟨⟨(R u7 Z694 7),(R Z4102 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1618,Z2425,Z3644⟩,⟨(R u116 (R u84 Z984 84) 116),Z1852,(R Z2726 u61 61),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3858,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1004,(R Z1874 u5 5),Z2760⟩,⟨⟨(R u71 Z309 71),Z3943,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1274,(R u57 Z2080 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z524,Z4022,Z524,Z524⟩,(R Z1451 u61 61),Z2335,Z3424⟩,⟨⟨(R u7 Z703 7),(R (R Z4107 u100 100) u115 115),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1624,Z2434,Z3658⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3880,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1065 6),(R u6 Z1918 6),Z2819⟩,⟨⟨(R u1 Z376 1),(R Z3967 u115 115),(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2164 u105 105) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z566,Z4055,Z566,Z566⟩,Z1511,Z2360,Z3488⟩,⟨⟨(R Z760 u32 32),(R Z4125 u114 114),(R Z760 u32 32),(R Z760 u32 32)⟩,(R u1 Z1653 1),Z2476,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3908,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1127 7),(R u7 Z1967 7),(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨Z433,Z3987,Z433,Z433⟩,Z1365,(R (R Z2217 u105 105) u123 123),Z3318⟩,⟨⟨(R Z628 u69 69),Z4072,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1547,Z2384,Z3574⟩,⟨⟨(R u1 Z806 1),(R Z4144 u124 124),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1715,(R u57 Z2506 57),Z3760⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3924,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u120 (R u84 Z1202 84) 120),Z2011,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z480,(R Z4003 u115 115),Z480,Z480⟩,Z1404,Z2287,Z3372⟩,⟨⟨(R u70 Z664 70),(R (R Z4090 u32 32) u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1571,Z2410,Z3608⟩,⟨⟨Z898,(R Z4166 u124 124),Z898,Z898⟩,Z1768,Z2700,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1025 u5 5),Z1880,Z2771⟩,⟨⟨(R u71 Z313 71),Z3952,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1281,Z2117,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z532,(R Z4026 u115 115),Z532,Z532⟩,(R Z1475 u89 89),Z2340,Z3441⟩,⟨⟨(R u71 Z717 71),(R Z4112 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1629,(R Z2459 u64 64),Z3670⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3884,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1077 6),(R u6 Z1924 6),Z2824⟩,⟨⟨(R u1 Z383 1),(R Z3973 u124 124),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1327,(R Z2169 u122 122),(R u125 Z3253 125)⟩,⟨⟨Z578,(R Z4060 u124 124),Z578,Z578⟩,Z1519,Z2367,Z3501⟩,⟨⟨Z777,Z4130,Z777,Z777⟩,(R u65 Z1673 65),Z2484,Z3721⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3912,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1144 71),(R u7 Z1976 7),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨Z442,(R Z3991 u100 100),Z442,Z442⟩,(R Z1373 u123 123),Z2250,Z3322⟩,⟨⟨(R u6 Z635 6),(R Z4077 u32 32),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1553,Z2389,Z3581⟩,⟨⟨(R u65 Z821 65),(R Z4148 u114 114),(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1743 u100 100) u114 114),Z2560,Z3776⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3928 u115 115),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1223 57),(R Z2035 u56 56),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z493,(R Z4009 u124 124),Z493,Z493⟩,(R u84 Z1412 84),(R Z2299 u61 61),Z3378⟩,⟨⟨(R u70 Z674 70),(R Z4094 u32 32),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1583,Z2414,Z3620⟩,⟨(R Z919 u20 20),Z1803,Z2707,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1045,(R Z1900 u69 69),(R u120 Z2782 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3957,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1292 u58 58),(R (R Z2138 u44 44) u58 58),(R u125 Z3194 125)⟩,⟨⟨Z539,Z4031,Z539,Z539⟩,Z1490,Z2345,Z3454⟩,⟨⟨(R u71 Z726 71),(R Z4116 u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1637,Z2463,Z3697⟩⟩,⟨⟨⟨Z88,Z3898,Z88,Z88⟩,(R u70 Z1100 70),(R u70 Z1944 70),(R u120 Z2834 120)⟩,⟨⟨(R u65 Z396 65),Z3977,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1334,Z2185,(R u120 Z3299 120)⟩,⟨⟨Z590,(R Z4064 u32 32),Z590,Z590⟩,Z1525,Z2372,Z3521⟩,⟨⟨Z787,(R Z4134 u115 115),Z787,Z787⟩,Z1695,(R u57 Z2490 57),Z3737⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3916 u100 100),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1153 71),(R u71 Z1993 71),(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨Z460,Z3995,Z460,Z460⟩,Z1379,(R (R Z2270 u100 100) u124 124),Z3331⟩,⟨⟨(R u6 Z644 6),Z4081,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1562,Z2394,Z3589⟩,⟨⟨Z845,(R Z4153 u115 115),Z845,Z845⟩,Z1747,(R Z2566 u58 58),Z3784⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z3934 u124 124),(R u7 Z294 7),(R u7 Z294 7)⟩,(R u57 Z1231 57),(R u120 Z2051 120),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z503,Z4013,Z503,Z503⟩,Z1428,(R u125 Z2305 125),Z3385⟩,⟨⟨Z686,(R (R Z4099 u32 32) u124 124),Z686,Z686⟩,Z1615,Z2419,Z3633⟩,⟨(R Z950 u115 115),(R (R Z1823 u44 44) u52 52),(R Z2721 u61 61),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1055 u69 69),(R u6 Z1909 6),(R Z2804 u114 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3963,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1312,(R (R Z2143 u44 44) u58 58),Z3231⟩,⟨⟨Z554,(R Z4051 u100 100),Z554,Z554⟩,(R Z1502 u32 32),Z2356,Z3473⟩,⟨⟨Z735,Z4121,Z735,Z735⟩,(R u1 Z1644 1),Z2471,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3902,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1110,(R u70 Z1951 70),(R u120 Z2841 120)⟩,⟨⟨Z421,Z3983,Z421,Z421⟩,(R Z1345 u59 59),(R (R Z2195 u44 44) u59 59),Z3306⟩,⟨⟨(R Z602 u5 5),Z4068,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1532,Z2380,Z3566⟩,⟨⟨(R u1 Z798 1),Z4139,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1704,(R u57 Z2499 57),Z3756⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3920,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u84 Z1194 84),(R u71 Z2002 71),(R u57 Z2928 57)⟩,⟨⟨Z469,Z3999,Z469,Z469⟩,(R (R Z1400 u20 20) u32 32),Z2276,Z3341⟩,⟨⟨(R u6 Z651 6),Z4085,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1566,Z2399,Z3596⟩,⟨⟨(R Z868 u20 20),(R Z4159 u124 124),(R Z868 u20 20),(R Z868 u20 20)⟩,Z1752,(R (R Z2616 u52 52) u59 59),Z3791⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3938,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1269,(R u57 Z2072 57),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z516,Z4018,Z516,Z516⟩,Z1440,Z2331,Z3403⟩,⟨⟨(R u7 Z695 7),(R Z4103 u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1619,Z2427,Z3645⟩,⟨(R u116 (R u84 Z986 84) 116),Z1860,(R Z2749 u113 113),Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1013,(R Z1875 u5 5),Z2761⟩,⟨⟨(R u71 Z310 71),Z3944,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1275,(R u57 Z2081 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z527,Z4023,Z527,Z527⟩,(R Z1452 u61 61),Z2336,Z3425⟩,⟨⟨(R u7 Z704 7),(R Z4108 u100 100),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1625,Z2435,Z3661⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3881,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1067 6),(R u6 Z1920 6),Z2820⟩,⟨⟨(R u1 Z377 1),(R Z3968 u115 115),(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z574,(R Z4056 u114 114),Z574,Z574⟩,Z1513,Z2361,Z3489⟩,⟨⟨(R Z763 u32 32),(R Z4126 u115 115),(R Z763 u32 32),(R Z763 u32 32)⟩,(R u1 Z1655 1),Z2479,Z3716⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,(R u7 Z1129 7),(R u7 Z1968 7),(R u120 Z2895 120)⟩,⟨⟨Z434,Z3988,Z434,Z434⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),Z3319⟩,⟨⟨(R Z630 u69 69),(R Z4074 u124 124),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1549,Z2385,Z3575⟩,⟨⟨(R u1 Z809 1),Z4145,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1716,Z2547,Z3762⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3925 u114 114),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u120 Z1204 120),Z2016,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z481,(R Z4004 u115 115),Z481,Z481⟩,(R u84 Z1406 84),Z2289,Z3373⟩,⟨⟨(R u70 Z667 70),(R Z4091 u32 32),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1578,Z2411,Z3610⟩,⟨⟨Z911,Z4167,Z911,Z911⟩,Z1783,Z2703,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1027 u5 5),Z1881,(R Z2776 u56 56)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3953 u32 32),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1283,Z2122,(R u125 Z3186 125)⟩,⟨⟨Z533,Z4027,Z533,Z533⟩,Z1481,Z2341,Z3443⟩,⟨⟨(R u71 Z720 71),Z4113,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1634,(R (R Z2460 u44 44) u64 64),Z3689⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3885,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R u6 Z1925 6),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z385 1),(R Z3974 u124 124),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1328,Z2170,Z3257⟩,⟨⟨Z579,Z4061,Z579,Z579⟩,Z1520,Z2368,Z3505⟩,⟨⟨Z781,Z4131,Z781,Z781⟩,(R u65 Z1679 65),Z2485,Z3722⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3913 u32 32),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1148 71),(R u7 Z1977 7),(R u120 Z2899 120)⟩,⟨⟨Z443,(R Z3992 u100 100),Z443,Z443⟩,(R (R Z1374 u89 89) u123 123),Z2253,Z3323⟩,⟨⟨(R u6 Z638 6),(R Z4078 u100 100),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1555 u32 32),Z2390,Z3582⟩,⟨⟨(R u65 Z824 65),(R (R Z4150 u114 114) u124 124),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1744 u114 114),(R (R Z2562 u52 52) u58 58),Z3778⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3929,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1225 57),Z2039,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z495,(R Z4010 u124 124),Z495,Z495⟩,Z1413,(R Z2300 u61 61),Z3380⟩,⟨⟨(R u70 Z676 70),(R (R Z4095 u32 32) u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1584,Z2415,Z3621⟩,⟨(R Z921 u20 20),Z1806,Z2710,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1051 u69 69),(R Z1901 u69 69),(R u120 Z2783 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3958,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1293 u58 58),(R (R Z2140 u44 44) u58 58),Z3204⟩,⟨⟨(R Z550 u44 44),Z4048,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1491,Z2346,Z3456⟩,⟨⟨(R u71 Z729 71),(R Z4117 u115 115),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1638,Z2464,Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3899,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1102 70),(R u70 Z1946 70),(R u120 Z2835 120)⟩,⟨⟨(R u65 Z399 65),Z3978,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1336,(R (R Z2191 u44 44) u59 59),Z3300⟩,⟨⟨Z596,(R Z4065 u100 100),Z596,Z596⟩,Z1526,Z2374,Z3524⟩,⟨⟨Z789,Z4135,Z789,Z789⟩,Z1696,(R u57 Z2493 57),Z3739⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3917,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1155 71),(R u71 Z1994 71),(R u120 Z2909 120)⟩,⟨⟨Z463,Z3996,Z463,Z463⟩,Z1385,(R (R Z2273 u100 100) u124 124),Z3333⟩,⟨⟨(R u6 Z647 6),Z4082,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1563,Z2395,Z3591⟩,⟨⟨Z854,(R (R Z4155 u115 115) u124 124),Z854,Z854⟩,Z1748,(R (R Z2567 u52 52) u58 58),Z3786⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3935,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1232 57),(R Z2059 u100 100),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z506,Z4014,Z506,Z506⟩,Z1430,(R Z2324 u105 105),Z3386⟩,⟨⟨(R u7 Z688 7),(R Z4100 u32 32),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1616,Z2420,Z3635⟩,⟨(R u84 Z980 84),(R (R Z1824 u44 44) u52 52),(R Z2722 u61 61),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1056 u69 69),(R u6 Z1912 6),Z2806⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3964,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1316 u89 89),Z2154,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z555,Z4052,Z555,Z555⟩,Z1508,Z2357,Z3477⟩,⟨⟨Z739,Z4122,Z739,Z739⟩,(R u1 Z1647 1),Z2472,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3903,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1122 7),Z1952,(R Z2858 u115 115)⟩,⟨⟨Z424,Z3984,Z424,Z424⟩,(R Z1346 u59 59),(R Z2196 u59 59),(R u120 Z3310 120)⟩,⟨⟨(R Z604 u5 5),Z4069,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1534,Z2381,Z3568⟩,⟨⟨(R u1 Z800 1),(R Z4140 u114 114),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1705,(R u57 Z2502 57),Z3757⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3921,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u120 (R u84 Z1196 84) 120),(R u71 Z2003 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z474,Z4000,Z474,Z474⟩,(R (R Z1401 u20 20) u32 32),Z2278,Z3351⟩,⟨⟨(R u6 Z653 6),(R Z4087 u124 124),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1567,Z2401,Z3598⟩,⟨⟨(R u84 Z873 84),Z4160,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1754,(R (R Z2618 u52 52) u59 59),Z3792⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3939,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1270,(R u57 Z2074 57),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z519,(R Z4019 u32 32),Z519,Z519⟩,Z1442,Z2332,Z3412⟩,⟨⟨(R u7 Z697 7),(R Z4104 u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1620,Z2430,Z3652⟩,⟨(R u116 (R u84 Z990 84) 116),Z1863,Z2753,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1019,(R Z1876 u5 5),Z2762⟩,⟨⟨(R u71 Z311 71),Z3948,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1277,(R u57 Z2083 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z528,Z4024,Z528,Z528⟩,(R Z1453 u61 61),Z2337,Z3427⟩,⟨⟨(R u7 Z706 7),(R (R Z4110 u100 100) u124 124),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1626,(R (R Z2456 u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3882,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1074 6),(R u6 Z1921 6),Z2821⟩,⟨⟨(R u1 Z379 1),Z3969,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1321 u122 122),(R (R Z2167 u105 105) u122 122),(R u125 Z3239 125)⟩,⟨⟨Z576,(R Z4057 u115 115),Z576,Z576⟩,Z1514,Z2362,Z3491⟩,⟨⟨Z771,Z4127,Z771,Z771⟩,Z1661,Z2482,Z3718⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3910,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1130 7),(R u7 Z1971 7),(R u120 (R u116 Z2896 116) 120)⟩,⟨⟨Z437,(R Z3989 u32 32),Z437,Z437⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),Z3320⟩,⟨⟨(R Z631 u69 69),Z4075,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1550,Z2386,Z3578⟩,⟨⟨(R u1 Z811 1),Z4146,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1724,Z2548,Z3763⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3926 u114 114),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u120 (R u84 Z1207 84) 120),Z2022,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z484,Z4005,Z484,Z484⟩,Z1407,Z2294,Z3375⟩,⟨⟨(R u70 Z670 70),(R Z4092 u32 32),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1579,Z2412,Z3611⟩,⟨Z913,(R (R Z1795 u100 100) u115 115),Z2704,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1028 u5 5),Z1883,(R Z2777 u56 56)⟩,⟨⟨Z315,(R Z3954 u32 32),Z315,Z315⟩,Z1286,Z2124,(R u125 Z3192 125)⟩,⟨⟨Z535,(R Z4029 u124 124),Z535,Z535⟩,Z1487,Z2342,Z3445⟩,⟨⟨(R u71 Z721 71),Z4114,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1635,(R (R Z2461 u44 44) u64 64),Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3896,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),(R u70 Z1938 70),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z386 1),Z3975,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1330,Z2181,(R Z3262 u123 123)⟩,⟨⟨Z580,Z4062,Z580,Z580⟩,Z1522,Z2369,Z3517⟩,⟨⟨Z784,Z4132,Z784,Z784⟩,(R (R Z1687 u105 105) u113 113),Z2486,Z3733⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3914 u32 32),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1150 71),(R u7 Z1978 7),(R u120 Z2901 120)⟩,⟨⟨Z457,Z3993,Z457,Z457⟩,Z1375,Z2256,Z3325⟩,⟨⟨(R u6 Z641 6),Z4079,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1559 u32 32),Z2392,Z3585⟩,⟨⟨(R u65 Z830 65),(R Z4151 u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1745 u100 100) u114 114),(R (R Z2563 u52 52) u58 58),Z3780⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3930,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1226 57),(R u120 Z2040 120),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z496,Z4011,Z496,Z496⟩,(R u84 Z1415 84),(R Z2301 u61 61),Z3382⟩,⟨⟨(R u70 Z677 70),(R (R Z4096 u32 32) u115 115),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1586,Z2416,Z3625⟩,⟨(R u84 Z926 84),Z1812,Z2712,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1053 u69 69),(R Z1903 u69 69),(R u120 Z2793 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3960,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1294 u58 58),(R (R Z2141 u44 44) u58 58),(R Z3210 u122 122)⟩,⟨⟨(R Z551 u44 44),Z4049,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1499,Z2348,Z3470⟩,⟨⟨(R u71 Z730 71),Z4118,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1639,Z2468,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3900,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1103 70),(R u70 Z1949 70),(R u120 Z2836 120)⟩,⟨⟨(R u65 Z405 65),Z3979,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1339,(R (R Z2193 u44 44) u59 59),(R u120 Z3304 120)⟩,⟨⟨Z599,Z4066,Z599,Z599⟩,Z1528,Z2377,Z3563⟩,⟨⟨Z792,(R Z4137 u124 124),Z792,Z792⟩,Z1699,(R u57 Z2496 57),Z3746⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3918,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1156 71),(R u71 Z1997 71),(R u57 Z2926 57)⟩,⟨⟨Z466,Z3997,Z466,Z466⟩,Z1391,(R (R Z2274 u100 100) u124 124),Z3335⟩,⟨⟨(R u6 Z648 6),(R Z4083 u114 114),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1564,Z2396,Z3593⟩,⟨⟨Z863,(R Z4156 u115 115),Z863,Z863⟩,Z1749,Z2607,Z3787⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3936,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1234 57),(R u57 Z2067 57),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z507,Z4016,Z507,Z507⟩,Z1434,Z2329,Z3388⟩,⟨⟨(R u7 Z691 7),(R Z4101 u32 32),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1617,Z2421,Z3641⟩,⟨(R u116 (R u84 Z981 84) 116),(R (R Z1825 u44 44) u52 52),(R Z2725 u61 61),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1057,(R u6 Z1914 6),Z2817⟩,⟨⟨(R u1 Z370 1),(R Z3965 u114 114),(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1317 u89 89) u122 122),Z2156,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z560,Z4053,Z560,Z560⟩,Z1509,Z2358,Z3483⟩,⟨⟨Z746,Z4123,Z746,Z746⟩,(R u1 Z1649 1),Z2473,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3904,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1124 7),Z1958,(R u120 Z2888 120)⟩,⟨⟨Z425,Z3985,Z425,Z425⟩,(R Z1347 u59 59),Z2203,(R Z3313 u124 124)⟩,⟨⟨Z610,(R Z4070 u114 114),Z610,Z610⟩,Z1545,Z2382,Z3569⟩,⟨⟨(R u1 Z802 1),(R Z4141 u115 115),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1707,(R u57 Z2503 57),Z3758⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3922,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u120 Z1198 120),(R u71 Z2004 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z477,(R Z4001 u114 114),Z477,Z477⟩,Z1402,Z2280,Z3352⟩,⟨⟨Z656,Z4088,Z656,Z656⟩,Z1569,Z2404,Z3602⟩,⟨⟨(R u84 Z882 84),Z4161,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1760,(R (R Z2619 u52 52) u59 59),Z3801⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3940,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1271,(R u57 Z2076 57),Z3158⟩,⟨⟨Z521,(R Z4020 u100 100),Z521,Z521⟩,Z1445,Z2333,Z3415⟩,⟨⟨(R u7 Z700 7),(R Z4105 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1621,Z2432,Z3653⟩,⟨(R u116 (R u84 Z992 84) 116),Z1866,Z2758,Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
