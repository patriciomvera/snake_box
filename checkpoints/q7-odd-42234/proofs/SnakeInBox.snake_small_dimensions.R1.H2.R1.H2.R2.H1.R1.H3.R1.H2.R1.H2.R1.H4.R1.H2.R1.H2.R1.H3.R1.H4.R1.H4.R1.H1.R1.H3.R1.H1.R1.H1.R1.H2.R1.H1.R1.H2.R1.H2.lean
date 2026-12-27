import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 1204357) (lf 136901614297257) (lf 57731273498665) (lf 139650057355316)) (node (lf 7822122132367603810436) (lf 9371810785588751483038) (lf 2023651) (lf 126458870415456)) (node (lf 12013854883) (lf 16040714443) (lf 3178761) (lf 12013854883)) (node (lf 12819226795) (lf 139103322218709) (lf 12483354682) (lf 12819226795))) (node (node (lf 1122439) (lf 103916399583387) (lf 130307900137643) (lf 125356808634426)) (node (lf 828750302635262088) (lf 15235326147) (lf 16712122600) (lf 828750302635262088)) (node (lf 8412526040113757855876) (lf 117112082825364) (lf 3547567) (lf 8412526040113757855876)) (node (lf 12148170915) (lf 140202699612319) (lf 11275477032) (lf 12148170915))) (node (node (lf 1679533) (lf 106115557187741) (lf 139104127639725) (lf 704584)) (node (lf 14832378013) (lf 56630687899719) (lf 14020102025498287898684) (lf 14832378013)) (node (lf 8560118009301034123400) (lf 8120868937) (lf 3473785) (lf 8560118009301034123400)) (node (lf 846776247694688404) (lf 15369789635) (lf 17046683665) (lf 846776247694688404))) (node (node (lf 1450129) (lf 69823350956087) (lf 17114718415) (lf 138552693194836)) (node (lf 8191210140627843104918) (lf 13758980293) (lf 1148553160883421374) (lf 8191210140627843104918)) (node (lf 12684992683) (lf 999920078253801626) (lf 12885991488) (lf 12684992683)) (node (lf 66524279136309) (lf 1062977070778040516) (lf 11274879016) (lf 66524279136309)))) (node (node (node (lf 1335431) (lf 136901614280873) (lf 66527500738601) (lf 12214517814)) (node (lf 47832447049751) (lf 106115691421881) (lf 1859763) (lf 126459138850916)) (node (lf 55528894308389) (lf 15101206735) (lf 3522857) (lf 55528894308389)) (node (lf 16040583343) (lf 139103053717709) (lf 1106006) (lf 16040583343))) (node (node (lf 40134926082057) (lf 855787295844221082) (lf 1071986469458690218) (lf 138550948364346)) (node (lf 120407194820755) (lf 8338874188302428700867) (lf 16712007864) (lf 120407194820755)) (node (lf 100617059360931) (lf 5839167561) (lf 3457381) (lf 100617059360931)) (node (lf 12550824083) (lf 123710025212113) (lf 12886089792) (lf 12550824083))) (node (node (lf 1433745) (lf 139100906021045) (lf 16980484301) (lf 15435874376)) (node (lf 8117414157133615939732) (lf 126457663250566) (lf 16980345020) (lf 8117414157133615939732)) (node (lf 102815948431523) (lf 6510157849) (lf 3391869) (lf 102815948431523)) (node (lf 1396146674501730326) (lf 15772442819) (lf 116558433779736) (lf 1396146674501730326))) (node (node (lf 10403111059) (lf 140200686117051) (lf 16040960233) (lf 15301640278)) (node (lf 106113677910169) (lf 14832771277) (lf 70927023808609) (lf 106113677910169)) (node (lf 15906250925) (lf 68725987057755) (lf 14630821978) (lf 15906250925)) (node (lf 31339772715033) (lf 1062977070777794724) (lf 123156577386536) (lf 31339772715033)))) (node (node (node (lf 1597603) (lf 136902151184537) (lf 15638257833) (lf 136351656640566)) (node (lf 819738705199775878) (lf 869299194305118384) (lf 16712130791) (lf 138553901154406)) (node (lf 125906229436579) (lf 14295916739) (lf 3473717) (lf 125906229436579)) (node (lf 11879702697) (lf 9298167940976408625308) (lf 15436144742) (lf 11879702697))) (node (node (lf 1286289) (lf 1548349) (lf 1941613) (lf 12885606464)) (node (lf 981871590655615122) (lf 125907840311491) (lf 1024059) (lf 981871590655615122)) (node (lf 8486322024707362447494) (lf 8120967255) (lf 3424615) (lf 8486322024707362447494)) (node (lf 1387141674337476628) (lf 123709958095056) (lf 14630920282) (lf 1387141674337476628))) (node (node (lf 1695879) (lf 139101174472861) (lf 9298226494919463764140) (lf 17046683720)) (node (lf 12819112095) (lf 120410282221763) (lf 14093889002892771967038) (lf 12819112095)) (node (lf 129204361715875) (lf 122610379350219) (lf 3441023) (lf 129204361715875)) (node (lf 9076653869361651925142) (lf 1603340847951945796) (lf 128653061865496) (lf 9076653869361651925142))) (node (node (lf 99516071190675) (lf 105015911309487) (lf 15906709681) (lf 17046683734)) (node (lf 123708011454617) (lf 15906611405) (lf 70926889590849) (lf 123708011454617)) (node (lf 8707709976289488486564) (lf 139103322218715) (lf 15704563818) (lf 8707709976289488486564)) (node (lf 66524816023605) (lf 135805726957799) (lf 139649252048936) (lf 66524816023605)))) (node (node (node (lf 1220741) (lf 1531963) (lf 16712016041) (lf 116560715481146)) (node (lf 6789122479188201341064) (lf 869298094524989600) (lf 1144050661371723958) (lf 139653681234026)) (node (lf 125906229502117) (lf 1744981) (lf 3473719) (lf 125906229502117)) (node (lf 12953460905) (lf 123710025195679) (lf 16912539772) (lf 12953460905))) (node (node (lf 1417349) (lf 68723839311925) (lf 15906726093) (lf 136352327729216)) (node (lf 12684861595) (lf 1026932878448541828) (lf 876635) (lf 12684861595)) (node (lf 101716705222821) (lf 8120885273) (lf 3375481) (lf 101716705222821)) (node (lf 103916265447573) (lf 123709957996704) (lf 15704662122) (lf 103916265447573))) (node (node (lf 927837191354318982) (lf 9298023808194401632412) (lf 17114718443) (lf 125358553464916)) (node (lf 14966579355) (lf 129207314768067) (lf 140204243271902) (lf 14966579355)) (node (lf 1053937981860438178) (lf 122610245066907) (lf 11275378728) (lf 1053937981860438178)) (node (lf 1515577) (lf 130307497681093) (lf 98967321215016) (lf 1515577))) (node (node (lf 117108525703317) (lf 140200551866527) (lf 130857723297968) (lf 128657491050586)) (node (lf 11208532131) (lf 14027448519) (lf 3449251) (lf 11208532131)) (node (lf 11879702699) (lf 121510733455517) (lf 10201653272) (lf 11879702699)) (node (lf 66524816023577) (lf 9076870067985174806694) (lf 12080300084) (lf 66524816023577))))) (node (node (node (node (lf 1335429) (lf 136901614297241) (lf 66527500755017) (lf 102266795671606)) (node (lf 7822230220957683957892) (lf 9371810785588483047582) (lf 2023635) (lf 136354475212896)) (node (lf 15235080355) (lf 16040845519) (lf 3162383) (lf 15235080355)) (node (lf 16040452267) (lf 123709890928797) (lf 12886007872) (lf 16040452267))) (node (node (lf 1237127) (lf 105015911276699) (lf 131407411962059) (lf 126456320278586)) (node (lf 120407194837147) (lf 15235342531) (lf 136905708339384) (lf 120407194837147)) (node (lf 56628003282983) (lf 990909030104334484) (lf 3375461) (lf 56628003282983)) (node (lf 12148170899) (lf 1008928926708908190) (lf 12080783412) (lf 12148170899))) (node (node (lf 918828892453732484) (lf 139101174472891) (lf 16980484325) (lf 14630469704)) (node (lf 12684861589) (lf 56630687948871) (lf 139104127525053) (lf 12684861589)) (node (lf 8560118009301034107016) (lf 5704851481) (lf 3539321) (lf 8560118009301034107016)) (node (lf 846777897163456660) (lf 15369789603) (lf 17046839422) (lf 846777897163456660))) (node (node (lf 1712273) (lf 106115691405495) (lf 17114718383) (lf 139652204838996)) (node (lf 1318945) (lf 14832738507) (lf 70927023841401) (lf 1318945)) (node (lf 15906218155) (lf 990912328639266970) (lf 1089608) (lf 15906218155)) (node (lf 35737953558569) (lf 1062977070778040484) (lf 116559507521576) (lf 35737953558569)))) (node (node (node (lf 1597575) (lf 136901614280857) (lf 57731139051561) (lf 119858981978166)) (node (lf 100615582834835) (lf 106115691389089) (lf 1728691) (lf 138553766936676)) (node (lf 99517145063587) (lf 15101206733) (lf 3375413) (lf 99517145063587)) (node (lf 8781505959783715651750) (lf 139103053717661) (lf 14630838362) (lf 8781505959783715651750))) (node (node (lf 79791760533807327459983364) (lf 855787295844155546) (lf 1071986469458493610) (lf 139650460008506)) (node (lf 120409073901723) (lf 1613893) (lf 1040509) (lf 120409073901723)) (node (lf 127005338427555) (lf 8120885333) (lf 3539301) (lf 127005338427555)) (node (lf 6863008549520194945170) (lf 123710025212065) (lf 1187912) (lf 6863008549520194945170))) (node (node (lf 1695889) (lf 139100906021037) (lf 16980484269) (lf 15704342600)) (node (lf 4228112407) (lf 40136939708425) (lf 139104060407996) (lf 4228112407)) (node (lf 129204227498147) (lf 8120967193) (lf 3416479) (lf 129204227498147)) (node (lf 135802505322663) (lf 15772442787) (lf 10201251864) (lf 135802505322663))) (node (node (lf 7748434236364146507923) (lf 140200686117047) (lf 16040927441) (lf 15435874390)) (node (lf 123705863954585) (lf 15906513101) (lf 70927023808577) (lf 123705863954585)) (node (lf 12684992677) (lf 68725987057749) (lf 15033475168) (lf 12684992677)) (node (lf 66524279136297) (lf 1612349146718330950) (lf 125355600674856) (lf 66524279136297)))) (node (node (node (lf 873787397950718084) (lf 136901614182553) (lf 16712016101) (lf 138550679928886)) (node (lf 819742003734659206) (lf 869299194305118368) (lf 16712130743) (lf 139653412798566)) (node (lf 99517413531813) (lf 14295916691) (lf 3522869) (lf 99517413531813)) (node (lf 12953460911) (lf 69825498701911) (lf 15704580202) (lf 12953460911))) (node (node (lf 1417361) (lf 35738222026805) (lf 68726792478821) (lf 119859653066816)) (node (lf 4093878293) (lf 125908377182403) (lf 1040491) (lf 4093878293)) (node (lf 8486322024707295297670) (lf 6510272537) (lf 3457383) (lf 8486322024707295297670)) (node (lf 1387139475112755220) (lf 1013431976714698912) (lf 15033573472) (lf 1387139475112755220))) (node (node (lf 1433759) (lf 139100905971885) (lf 1957999) (lf 14227783764)) (node (lf 14966595743) (lf 129207314784459) (lf 140204310388927) (lf 14966595743)) (node (lf 129205167055019) (lf 122610379350171) (lf 1106053) (lf 129205167055019)) (node (lf 9076626847213796245654) (lf 1603340847951945764) (lf 136349643374616) (lf 9076626847213796245654))) (node (node (lf 117108257235091) (lf 105015911309471) (lf 15906513073) (lf 123159932829786)) (node (lf 7084274890716363292816) (lf 8707854109071898132676) (lf 70926889394241) (lf 7084274890716363292816)) (node (lf 7449485359) (lf 123709890977949) (lf 16644087928) (lf 7449485359)) (node (lf 31339638497305) (lf 128108608413863) (lf 100067638165556) (lf 31339638497305)))) (node (node (node (lf 1351813) (lf 105016045559979) (lf 1117020816129425576) (lf 12482953274)) (node (lf 720660063086346376) (lf 13356277955) (lf 2039929) (lf 138555109113976)) (node (lf 6641602578041397330052) (lf 121510330671253) (lf 3522871) (lf 6641602578041397330052)) (node (lf 7084346957107568115856) (lf 140202833862863) (lf 17046683655) (lf 7084346957107568115856))) (node (node (lf 1679493) (lf 95509714830349899919622172) (lf 15906726061) (lf 138551351017536)) (node (lf 14832345243) (lf 1026937276495052932) (lf 876603) (lf 14832345243)) (node (lf 6789194545579406164104) (lf 6510256201) (lf 3408249) (lf 6789194545579406164104)) (node (lf 846777897163571364) (lf 123709823778976) (lf 16644186232) (lf 846777897163571364))) (node (node (lf 139273) (lf 9298023808193998979228) (lf 16040943823) (lf 126458065109076)) (node (lf 12819095703) (lf 981897982156300482) (lf 140204243271870) (lf 12819095703)) (node (lf 4094042157) (lf 122610245001371) (lf 12080685108) (lf 4094042157)) (node (lf 35737953558581) (lf 130307766132933) (lf 100066832859176) (lf 35737953558581))) (node (node (lf 117110136316053) (lf 140200551833775) (lf 130857723101360) (lf 136354072559706)) (node (lf 11476967587) (lf 14966989007) (lf 3482023) (lf 11476967587)) (node (lf 11879702695) (lf 139103053766861) (lf 11275395112) (lf 11879702695)) (node (lf 136901614297269) (lf 1908841) (lf 119858847760436) (lf 136901614297269))))) (node (node (node (node (lf 1597573) (lf 136902151184565) (lf 66527500754985) (lf 12214403126)) (node (lf 1237015) (lf 35738356260913) (lf 2023603) (lf 138553498501216)) (node (lf 8338730055520019054755) (lf 8781650092566125297862) (lf 3375401) (lf 8338730055520019054755)) (node (lf 12819226791) (lf 139103322218701) (lf 1105992) (lf 12819226791))) (node (node (lf 1368199) (lf 105015911211163) (lf 131407411765419) (lf 128655343566906)) (node (lf 120407060603027) (lf 14161633475) (lf 16712122552) (lf 120407060603027)) (node (lf 56628540153895) (lf 120960574849172) (lf 3391845) (lf 56628540153895)) (node (lf 12550856883) (lf 1144037465621381278) (lf 12215001142) (lf 12550856883))) (node (node (lf 9961593105864873607174) (lf 103916399665325) (lf 15906676941) (lf 15033172040)) (node (lf 14832345237) (lf 113263053914246) (lf 16980476124) (lf 14832345237)) (node (lf 102816082665643) (lf 8120868889) (lf 3187075) (lf 102816082665643)) (node (lf 1396149973103861798) (lf 15772475619) (lf 102264782405656) (lf 1396149973103861798))) (node (node (lf 10134659219) (lf 106115691405487) (lf 140203773485231) (lf 14630469718)) (node (lf 53330676293657) (lf 15906480331) (lf 70927023841377) (lf 53330676293657)) (node (lf 11879686309) (lf 999919527894007962) (lf 14228168788) (lf 11879686309)) (node (lf 35737953558553) (lf 1044961022799544484) (lf 11274993704) (lf 35737953558553)))) (node (node (node (lf 1335443) (lf 106115288604825) (lf 15638257893) (lf 123157516910646)) (node (lf 100615985504407) (lf 106115691323553) (lf 135255098540210) (lf 139653278580836)) (node (lf 125905424130211) (lf 1008921229322190992) (lf 3391797) (lf 125905424130211)) (node (lf 1450033) (lf 8265136760400524181660) (lf 15033491552) (lf 1450033))) (node (node (lf 684626317392527492) (lf 846779546229620890) (lf 1062978719843958954) (lf 12885491776)) (node (lf 120409073868947) (lf 55531042054213) (lf 1024107) (lf 120409073868947)) (node (lf 8486285992611741450374) (lf 5839167513) (lf 3359079) (lf 8486285992611741450374)) (node (lf 1482805) (lf 123710025113761) (lf 14228267092) (lf 1482805))) (node (node (lf 1302663) (lf 139100906021021) (lf 139104127590605) (lf 16643981384)) (node (lf 10805829787) (lf 4899512329) (lf 139104060407996) (lf 10805829787)) (node (lf 129205167038635) (lf 8120770585) (lf 3441021) (lf 129205167038635)) (node (lf 7010591510958326464662) (lf 8634112179769926238370) (lf 119856968712216) (lf 7010591510958326464662))) (node (node (lf 1220629) (lf 140200686117039) (lf 16040927409) (lf 16643981398)) (node (lf 123708011454623) (lf 14832738501) (lf 70927023611969) (lf 123708011454623)) (node (lf 15906218149) (lf 123709890978005) (lf 15301910628) (lf 15906218149)) (node (lf 35737953542185) (lf 1612349146718330918) (lf 136350717116456) (lf 35737953542185)))) (node (node (node (lf 73733) (lf 7084382990303170461848) (lf 15638241449) (lf 139650191573046)) (node (lf 1253401) (lf 869299194305052832) (lf 17114783975) (lf 136355146301546)) (node (lf 125905692598437) (lf 14698569923) (lf 3359031) (lf 125905692598437)) (node (lf 11879686313) (lf 123710025195727) (lf 16644104312) (lf 11879686313))) (node (node (lf 1679505) (lf 68723839311931) (lf 15906726117) (lf 123158187999296)) (node (lf 10805813403) (lf 125908377247941) (lf 1040475) (lf 10805813403)) (node (lf 89464347826477860678582308) (lf 8120885321) (lf 3539303) (lf 89464347826477860678582308)) (node (lf 103916265447603) (lf 123709958095008) (lf 15302008932) (lf 103916265447603))) (node (node (lf 1695903) (lf 139100905971869) (lf 69826438324327) (lf 119860995244116)) (node (lf 10671579287) (lf 120410416439491) (lf 140204310257855) (lf 10671579287)) (node (lf 129205167022243) (lf 121510733439131) (lf 1187973) (lf 129205167022243)) (node (lf 9076653869361651826838) (lf 1603338648727093284) (lf 138548666662936) (lf 9076653869361651826838))) (node (node (lf 117108525670547) (lf 140200551866551) (lf 15638077617) (lf 125358956118106)) (node (lf 8264866511433774596240) (lf 7449731143) (lf 70926620958785) (lf 8264866511433774596240)) (node (lf 7449468967) (lf 121510733455565) (lf 16912523388) (lf 7449468967)) (node (lf 66524279119913) (lf 8781695141208057757862) (lf 105565196386356) (lf 66524279119913)))) (node (node (node (lf 1613957) (lf 105016045559963) (lf 1925227) (lf 119859250413626)) (node (lf 828746454143238280) (lf 13624713411) (lf 1693423836756508728) (lf 139654620758136)) (node (lf 8412490009117514285188) (lf 120960574963908) (lf 3178813) (lf 8412490009117514285188)) (node (lf 12282405043) (lf 140202833862815) (lf 17046757502) (lf 12282405043))) (node (node (lf 1417373) (lf 106115557187765) (lf 139104127639781) (lf 139650862661696)) (node (lf 10805813397) (lf 8412670172895966150788) (lf 745531) (lf 10805813397)) (node (lf 8560081976655523119240) (lf 8120967253) (lf 3424633) (lf 8560081976655523119240)) (node (lf 846777897163571348) (lf 15504023779) (lf 16912449553) (lf 846777897163571348))) (node (node (lf 1187977) (lf 1564735) (lf 16040943791) (lf 128657088397396)) (node (lf 14966579351) (lf 1053955576194228418) (lf 140204243140798) (lf 14966579351)) (node (lf 11879686315) (lf 999920078253867210) (lf 12214902838) (lf 11879686315)) (node (lf 31339772813353) (lf 130307766132901) (lf 102265856147496) (lf 31339772813353))) (node (node (lf 117110136348821) (lf 140200551833759) (lf 130857454665904) (lf 138553095848026)) (node (lf 15235063971) (lf 16040730831) (lf 3547567) (lf 15235063971)) (node (lf 12819243183) (lf 139103053766813) (lf 12080701492) (lf 12819243183)) (node (lf 106115288719513) (lf 66527500755045) (lf 136351522422836) (lf 106115288719513))))) (node (node (node (node (lf 1204359) (lf 101716973658265) (lf 57731273269289) (lf 116560447045686)) (node (lf 47832447000599) (lf 96718788228421268288241696) (lf 1859795) (lf 139653010145376)) (node (lf 1351717) (lf 14027448525) (lf 3457321) (lf 1351717)) (node (lf 16040452263) (lf 139103322218653) (lf 14228185172) (lf 16040452263))) (node (node (lf 1630343) (lf 855787295844221098) (lf 1071986469458690250) (lf 136351925076026)) (node (lf 120409073885339) (lf 15235375299) (lf 136905708339384) (lf 120409073885339)) (node (lf 96218610196643) (lf 6510272597) (lf 3424613) (lf 96218610196643)) (node (lf 12550824099) (lf 1144036915530023070) (lf 12483436602) (lf 12550824099))) (node (node (lf 1302673) (lf 103916399665309) (lf 15906676909) (lf 15301640264)) (node (lf 14832607389) (lf 126457193447558) (lf 16980476092) (lf 14832607389)) (node (lf 129204361732267) (lf 8120967241) (lf 3375485) (lf 129204361732267)) (node (lf 1396149973103861782) (lf 15504007331) (lf 10201137176) (lf 1396149973103861782))) (node (node (lf 10403094675) (lf 106115691405471) (lf 9372022478413690945710) (lf 15033172054)) (node (lf 123705863954589) (lf 14027432133) (lf 70927023841345) (lf 123705863954589)) (node (lf 12685025453) (lf 1810525) (lf 1089622) (lf 12685025453)) (node (lf 66524816023607) (lf 1062975421309026468) (lf 119858042454056) (lf 66524816023607)))) (node (node (node (lf 1597587) (lf 136902151184553) (lf 16712016103) (lf 125356540198966)) (node (lf 711652314142883974) (lf 106115557171377) (lf 17114800375) (lf 136354877866086)) (node (lf 125905692565667) (lf 14698586323) (lf 3424565) (lf 125905692565667)) (node (lf 11879702701) (lf 9298167940976811278492) (lf 15301927012) (lf 11879702701))) (node (node (lf 756683911430455428) (lf 855786745484361882) (lf 1071985919098699946) (lf 116561118134336)) (node (lf 837756402579759250) (lf 117111747289283) (lf 1024091) (lf 837756402579759250)) (node (lf 8486322021408760414342) (lf 6510272585) (lf 3408231) (lf 8486322021408760414342)) (node (lf 1387141674337476644) (lf 123709890896033) (lf 1187926) (lf 1387141674337476644))) (node (node (lf 1433735) (lf 139101174472877) (lf 139104127590573) (lf 16912449608)) (node (lf 10805829783) (lf 120410416455883) (lf 2089087) (lf 10805829783)) (node (lf 102816082649251) (lf 122610379350227) (lf 3383707) (lf 102816082649251)) (node (lf 9076653869361651925158) (lf 1876069) (lf 123155503644696) (lf 9076653869361651925158))) (node (node (lf 46732801155093) (lf 140200686117023) (lf 15906709713) (lf 16912449622)) (node (lf 123708011454621) (lf 15906480325) (lf 70926889590881) (lf 123708011454621)) (node (lf 15906349229) (lf 123709890977997) (lf 15436128358) (lf 15906349229)) (node (lf 35737953542169) (lf 1612345848116068390) (lf 138549740404776) (lf 35737953542169)))) (node (node (node (lf 1122437) (lf 9150449853405433594024) (lf 136904835899561) (lf 12482838586)) (node (lf 2214797335) (lf 869299194036617376) (lf 17114783927) (lf 138554169589866)) (node (lf 125906229469349) (lf 14698569875) (lf 3408183) (lf 125906229469349)) (node (lf 12953460909) (lf 140202833862875) (lf 16912449543) (lf 12953460909))) (node (node (lf 1286277) (lf 68723570860085) (lf 16980484331) (lf 125357211287616)) (node (lf 10537361557) (lf 954875284410613892) (lf 1040443) (lf 10537361557)) (node (lf 89464347826474012186542088) (lf 5839069209) (lf 3482023) (lf 89464347826474012186542088)) (node (lf 103916265447589) (lf 1013431976714698912) (lf 15436226662) (lf 103916265447589))) (node (node (lf 1695919) (lf 7084401006900703232156) (lf 16040943847) (lf 123159530176596)) (node (lf 12819095707) (lf 129207314800843) (lf 140203773386943) (lf 12819095707)) (node (lf 837765199746654370) (lf 121510733373595) (lf 10201636888) (lf 837765199746654370)) (node (lf 9076653868811560468630) (lf 128108474425541) (lf 139648178307096) (lf 9076653868811560468630))) (node (node (lf 117110136283283) (lf 140200551866543) (lf 130857723298000) (lf 126458467762266)) (node (lf 8265006124671624773776) (lf 14027448523) (lf 3416479) (lf 8265006124671624773776)) (node (lf 7449600047) (lf 139103053766869) (lf 17046741118) (lf 7449600047)) (node (lf 66524816023593) (lf 9076870068535266164902) (lf 116560312827956) (lf 66524816023593)))) (node (node (node (lf 73735) (lf 103916399648923) (lf 131407546245323) (lf 123157785346106)) (node (lf 828750302635278472) (lf 14161584323) (lf 136905775456441) (lf 139654889193596)) (node (lf 8412526037914533249156) (lf 120960574963860) (lf 3440961) (lf 8412526037914533249156)) (node (lf 12550840499) (lf 140202699612367) (lf 10201735192) (lf 12550840499))) (node (node (lf 1679517) (lf 106115557187757) (lf 139104127639757) (lf 14227767368)) (node (lf 12684894365) (lf 1026937276964839556) (lf 2072701) (lf 12684894365)) (node (lf 8560118005452542083208) (lf 6510256153) (lf 3449251) (lf 8560118005452542083208)) (node (lf 828761849185206420) (lf 15772459235) (lf 16912621692) (lf 828761849185206420))) (node (node (lf 1319057) (lf 35738356244535) (lf 17114718439) (lf 136353669906516)) (node (lf 14966841503) (lf 14027432139) (lf 140203706269886) (lf 14966841503)) (node (lf 11611234469) (lf 999920078253867162) (lf 12483338298) (lf 11611234469)) (node (lf 31339772813337) (lf 128108474179749) (lf 105564391079976) (lf 31339772813337))) (node (node (lf 6641530511650192507012) (lf 7084410014100092207262) (lf 129757943038128) (lf 139652607492186)) (node (lf 11476983971) (lf 14966972619) (lf 3383707) (lf 11476983971)) (node (lf 16040468655) (lf 123709890928845) (lf 12214919222) (lf 16040468655)) (node (lf 136902151184567) (lf 57731273498697) (lf 138550545711156) (lf 136902151184567))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb841e7473f803a1cfa38fc0c70722010412d471585ae0d722dfc437098d0a6612185bf053114fe23c82fd08fd143e0d7853f0a1d1c2e24a84da8e0f123c26d46f5828a062a376c0d9045116fe26387070991115621c843b0085011622a80448b7718fc19a86528b73058c0ac417782ee05d40e245b7891608a22dac419041e12a22d8c47905d611f22d6c715044d16a612184c68b4f019c05b80828b43040407f82268a9f057c113454b82aa089a07ac0cd016a03d22a3c0ed015603822a2c22f044e02e435c4509888e1422299c30f06ee132437e81d586ba05bc05c86d7008507360ea8485039914b60c181588a4f0e2c1c480428a430e141c380428a3700fc02082568a0b078c12f81c48a07009438544ff88c609dc26d44fb8032007419043e988260fa21f5c10907d61d5a27cc59500b10a961af8361054a0b7222ac5450a050fae37a81ae879f0a7416e438d87d61c7c1e843478032030c386428980320074191403381860c7a018c03300620ddc2d685af06e21d3a135c48f094100c601985af00620db42d9832f0b5500c60238030806b0694246403180c6017c018803507720e42025c4550aa10126290851a8067011c031805f006200d401983b9071900ce01985bb068e0e040254033868e09ac2da8047006600c41e785c3091e137425284a109b207641fd845f083211a42db85a1098e08c4144804904ae168c13a81090b4a04940d7854f0eb10f3e25a85b0874f12443764347808e018c02f8031006a0d1a135c04700c6017c018803504d60d1e1dc838e84d7011c031805f04d616ec1dc804a84d7110c0318061082611fa0fec00f015a1d1a025c3470b65011e02580470b7e0e9c2d7836700c60184019803103fa16a427d85a5092e14142dd853307f6104c20c85b50b42152c13585470a9a13fc27c852d0a4e0f3c22c84db08f609d421882590eae0f4c2d181070e89152e02385bf047214742d14533892e128227dc3670b5e0e9c023804b03fa16a43a685bf09f6116425685b88a2b106425044fb891e018c030847d07f6103c20c85b70b4216ac09281e30582136c1f7825d0a6613ec28c81c483fb16fc0fe82690962169a0fec1fd0b4a16fc030805f052e0a540ec823104d6151c28284ff0b761454247820f0422136c2d0859f08be021c2db8125039109ae0318061098212b421885b908b211ea0fec06100be09ac14b81ff03fa152c2dd404b8b5e012c3a6c5050b75152e19c859e8a0b0cd42d5404b874e123c25283a7091e011c28285be808f1d34025804706ee0e041d1450589420fec0ec83a70ebe16cc27985a903fe083c2a58211081e104c2d285a10b46167c2db85ab0b6a049401481090a0a04da3afc74d06da12bc2d843a78e9a012c02383a506da0e9a3aec19f04511d6e03d80a08a0b14143acc5150a5a07141f6825d08a6136a3abc10907a50d1e1a385aa8eab01bc0d94551824a0fb2298c5510a7e14c2371c109035e1bd43714753878a109a3a8c00d001e0f323a7c3270b651d362d6874d0b5d1476249851c8e9b0ca42d54049894a0a2402480470492147413f43cf879e16aa396c317015d153e2a7850a879f00d401983cf08a2018c030872d08f6103c229871b0b6d1d2e36883d28e930dc4264474785ba0d923a2c1fb033a06ea3a1c45507d91d0609283ee8e7f0a7417082bc8dfb0c3c1af46f78e7a1bdc22486fc8e7b1324263838b0e191c3e185870e8def094437b473b85d60b9c1f0473985e2010c1c384508e6f0bb415b473585da0af2396c033006a018c228847e8e571cac226844f0e591cce1fd801b003a158c203840b0ade15b4398c3bd07c91cbe395844b08921cb635e804304a21322395c4c5098e093c35ec37d0d791c1e06082f10e0d1ca60cc82908e4f05fc23b472582d6010a391c20b09491c8622c86da8e3f1b9c291471d8896094c263471b85820faa38cc3bf09191c5e0cf823d03751c562448428894f07ec25347138492132a388c24309911426222804289fb13f4284470f888a11fa386c4490e0d1c1613187048e17061402c47098826128228ec1fb094908ee28e823a8a970814252450d8a961432292c54b0a491c1e22580428a7b13e429e4705834a0742381c461061211ea380c511026e141e27d85068dff113c02146fd871213122a4c54b0a911be618786f88df70b641b246f986da0d7a289c4fd0a251bde12780428deb14a428846f383fe128a378c1ff09491bbe10284a28d9f1b3c28646ed881e1282375c237035d1ba6271849c8dcf153c29646e585da010a371c2ad07a91b8624784a48daf0b8c36b46df87ca0f8c177844700851b760aa842e8db7123c26c46d985ca058c02145058a9e141236bc2e50989087e245821f06bd1b56125844b098d1b4e23084d88da31494367c54b0a751b360e283ed0d97146429bc5370a651b2611480df06bd1b1e056835e8a5313ec29446c5810e071a361c12503891b0617884268d7f08a424284da89ef13dc28681b08d7b0dec02146bb849a10fa35cc429085e05bc17280428d6f10fc26346b5830a0412359c3c905b210b2358c1c50a721abe2a78514887f110421f80428d5b0b5c1cf835c8d57067c11e82288d530a8414e84268d4f1a9433383470c811a9619883350c891a8635086a38d46194c19886568d470cf419586668d43197c33683270d05) (ReplayFast.packedGroup 6 0x10c4221868d07d600ac11985230c7a1abc10881c9010e175a107c5f103621a4c26383e104621a340d784010a2214dc3f0874080c719c42e1857700c6131c262824b0a42149c3cb868680c701fc2f884910d2607642e185770862083c118824d07d6018c346420f8ce2170c2bb87db0e7a198a03fc4930c2a19c4242848303b2083c109807f0c791f6e19486508363041c08487e680ff06b42e185770bae021c3ed87e90c5601fc28b81c704ba1f7c3f5407f8bae1f6c0d685c30aee14340d88231098e132403f87eb865a198a03fc3210a4e01fc0b1822c8fd3097c11981c709ef13dc28b47e787ca1a323f1c4830bae1f6c33884930c2a021c0d684910d26076434f87e30a160cb435786630392071c1908761024a097403f85f1041e1f9431e825f0c551f962428229045e058412d47e3893e12040ec81b30362041c11c83e50c7a1a3410781090be11f8616086508fbf0c8418e807f0a4e1f761148161045d1f6e036806f0642198a3ecc0cd0765164e187864b06da01fc1af859306c51f5e06980f28fab09d411347d38b66002400385888fa307ec0e7450f847207bc28747cf87ba0f7c17947cd8012002c01147cb81e202823e4c019003a0c923e3c34d066e19b23e2c3390c811f0e22184c48dff0c2c1d846cf832e11ea32ec6cf0361192e187836d063d094612883870f89113632583410cb9018e22686fe808f011c3e1405f803200742b283810649011e02f8063008e0eea3e2c2510d6e093c29047c380be018c1dc45018702132200ac0450a020052076c0ed05291e1e24887868f830c743dfc29d0f7b0b8415c47ad8f5a1a1a3ddc2e106c51da63b483628f671ecc1ae47b9886a0f823dbc58b08591ed61e5848c8f6703641b1407f816e019c03f46b1880a0494358849c887b10f4265423585be066a072c23501ca0a1a2d1c5a3000e002c004857a8f63124c38447af8f0617323d6c32f0ce11eae20083d48f5300242a947a7801216123d2c2d303351e8e187831e8be70acc18e417582ea08643ac444f8992131c22786bc82eb05d425b868682eb17cc25b83270ce105ce0b9817502691e861d3856e8f3b110c2b6414b8796052c21445f38be6086425b85c30f3a1a7a012c00b000e00921dec3bd081a0f8a3cfc1b100da0c7a3cec5330cc5075626484c503aa0d7a36bc2ff079d14ce1bb84c9098a05bc18782890a661e6c06180430dae0d8c03387688f370c3c1bb831e8f330f941f0816d02351e5e19386628c8b1e5c32b83290c891e5e193832f0c7d1e1634287850cdd1e563438671065e19423c9c3bf087a0f8c26284c702d6149a3c8c41307c51e3e24884a08f1b084425446f389261bca352c6a50d4e19b2352c78d0d4a1a0a3c6c331065e19323c5c31105660aa23c4c6850d360cc433746f189261bc23c3c40f09451e16197864e8f07124c10184a48f0310dc262477f8efe199c19d86408eff0ca419386448efb084425245f5891e13722f9c4b7097a19fa128c4c50992094421f45df8bbe07dc0f885d88bbf177c0fa85f48bb7176c0f581f50be5176e2ec81e10bb5164611985908ef712dc25a861c8ef3051c215477782aa15123bac0d901611dce0c1818702090fe609583f88ee31154213476f80ae0bfc217858d02ad1db625884ad0c491dae25784ad0cf11da606c80ae87a310cc1e847418be21a4c3a086148ecf006c00c81be8ecb0f2c0d0848c8ec7014402683a48eb312c4255862a8e9f1d643a7405d81ba024a016c05d00591d663ac86670672173a3b0c321018a0c722cec04706ea16723afc4af096218723acc3310696172a3abc5890662004a1b4c05906d216222ccc00d034616623a7c6830cda0ccc2e9474d807e02ba3a2c01b0032070a39bc3e70b1703ec2c5459d86a20de42c680428b3301dc2cac1bf037a05ac08e4593861e0b64169835105720c722c8c1ed021206ba2c7c2d9055116362138163085d162e0af811a87d710041f540138ace004a2c3c5650b0d160e2b085828aff15742bf45758aea16622c4c56b0b1916162b985948b0315dc2ce45718ae2164a2bec5630b0915ee2ad857c8af3155c2bc45698ade16422aac56d0b1d154e2ac857a80b7157c2c040598ad2162a017c55500b1008600b8020805b005c017401f802e00b200ac05b003e005202cc55300b1002e00580588013002402c4007800e0162009c5890025161e2c380128b07160c009457f8afe004a2ccc599002516362c680128b2b1654009459d8b3a004a2c9c593002516162c280128afb15f400945798af2004a2c8c5910025163e2c780128af715ec00945818b02004a2c5c58b0025013e0278012809b01340094027804e004a012c02500250086010801280a3014400940238046004a36ec3cb0db91b8e20586e283fb0c5c0fe402b88021d5a00ac01500551c5e10287168e6b007439b430d803a1cd2162c02705890b1e01382c68593009c16442bb803a0aea017c021005d066e031830c80ff006403f408180320202041c01901050186030819a81e7017c079402d804200b2047c023011d024601180908263009409840938046024a15bc01d056d048600d812081ef017c07b412f804a04ba099c025026504b6012812c857b007415e42b9803a0ae215fc01d057d047600d811c823f006c08f411b8036046a07ac05f01e9169e00c85a6879f)) (q (ReplayFast.packedGroup 6 0x6400b805d01360eac0cc85c0812b03a42b0855d036a00dc00280030002097412f84dd09b6016c1cd839d072e0252398c15304ee08ba374c48f09420fec26c84530d9a1e822b1c005000600042b1859b895615d22b1c005000600042b184b500b1158e25f80e90ac2157413080050006000400e855706d6084c2a981db0ac607142b7c1250f41158e1b884c50332145c28681af02121e722afc09b0126017406d84dc897f10142b28005000600041958584880b001400180010632017c2ba87c9071f0db4257805886d7006400b8001013a0284144c0cf012500760028003000200742c28001000a000c121c339002506b62b580050006000414440958eea00bc0c1822e803b00040018005035a159c04a801d00320cb42c38321090603a425284a1083208520ccc005000600041188239099215d2074c005000600040cc8573048603a21a2c3330acd090e0018001000a06642b984bf0486161c1a28369806e007400c803b06421f24187838e868b001400180010abe15e42b383370ac5090e0cc8573000a0004001857d06760d0c2b5855f0aad078624084a083330dac0da8019003606642ad823d038106661b5855d0b3615dc0028003000206642a983450ada090c2ba801d003607842b7840d0e6107860f0834b0dd2150429b801d000a000c000801b024a1d0c2b883bf086a0f9a1a5c01d00360fec20287ea8487001400180010aa60d14121879d098d0d160028003000212ac2ba824303c20d2c1a2874a8697000400180050aea13a42b585010e890d160008003000a15d421884c685130a241b441998332166c255857683330dac0028003000215d412181990af20d142648381069615aa394c01d00320ddc106c30f06450666106836b0486005c001801b03321e7c394813b0822099409940e98aea1f7c2b580e90666004a074c5570032005c00082110142027407480928fbf017c0018001000a157c3e5c7df0af1157e1088019002e1f2a1b5c59b0aee12dc2af4289800a000c000836b05120c3c2c347e789061f9a3fac0490391166e2cd87f50002001400187f90b0a1f9c24187f68ff3159c24784db04da09bc017839b0ad60ccc3be85568fef136c136826f005e0e6c3ab47f58b36000c00080050fde136424785850fcf1f9c2b34345868a15923f9c2110dc11fbe24184d88fc7089c2148231086213022cdc00500060004009859b0fde1f8a3f5c7310add1f8e001800500021fac3f147f187420d723f7c59b000a000c00087eb0b0a09bc1ce84dd09061f9e00e8019000a000c000832b0fcd1fb61ce84dc8fd709bc00280030002123c26e839d01ba034c2b585670fd60ccc2bc47eb8032005c10880988d9b049436681b503b207743b3855a8fd30e5c26e47e78642161a1b3c15308510a26002800300020d9c1b582890b0d1f8e3ab85848b8713c427a85750ad6170c02f40e38af2025e0438012810b038c0428019002e025c04d855689f709840e241b5800a000c000848b036a13ea3cfc01700361e7a3a5c40902121d2c24e47e181be03641154511873a00ba12ac2550a2203da0dac005000600040da85850fb70cac00944fb89f6161a3cfc19902851d162b285c38656159a2cdc46308c200ba299c213094906d600280030002159c29985650fb6000c00080050b3615ec29985650f3e06d42ba84850b8608442b082390942170620985c10ad9166e0da87450032005c3f085570b36082c3e547e18a6615943efc32d0acd1e7e0ec85c3890a12920dac485094a07640018001000a1e7c26481b50af608c424582890aca159c2e1856d0fbe154c262843107d61e823efc0050006000410987db865a15e23cfc005000600042be8745070215943cbc3290acd1e4e050809d019e03da3a2c567091613ec372856a8e4b035c1b246e5864e15922e1c489003a006c20983e48b83001400180010832154c37185628b3700e401b819f041609643a2454985fe0d8a299c48b09f5144606884dc84ab034c07b425380f606f2044c03f007a1142031c25304aa010a015c4c7098a094c12a86e4802b12442498671093e076401580630112175c10980150a2219420c6c4c7098a0f8c0638724802b0aac2e1857700fe19fc00a868d0f2612e434c4089811219c20bbc24b049a149c02182ef098901fe299837709921314125824d05de010a031c67102ee12040c6868d093e01fc21883e3020e1a7c2498615035a1244349848503b2084c10885f10b1618f40928239035e142c35781c504ba097c315822f044e05ac03142c3814e0d8a03fc69f0926185424886930ce2120c0ec865105820b0c31e820f042617c4092840707de14bc03f85118652198a03fc2390a92143403f879e858719c4108820f866e175a0d8c32d0bad06360ec8493092219c401582ab002a084c0bbc5d701130cdc328407f86ce130425784f30cfe0db434340158d2618542e0859b0be2049408484010f56148c29586e70d5e13f43a083ed039204dc16082c302ee022404380148057124c30a81ad09221a4c24f848509020764015869f0fc6084c10885f10c7a04940d88239035e144428585070a6e1abc0e2825d04be18ac03f868d07d61004218813507da0634229847880ff0f943cc810f0b16089c11780638172096a015c4930c2a12443498671093e12040ec807f0be20494031862b041e) (ReplayFast.packedGroup 6 0xdfc1c1804284c30984268467f8e861a7c257867e8e8712ac25a867c8e7b10b4213818302ad1ce60238009000e002c02d4731884e1cc421544d38902134c2134733808e116422a842b09b61cc61e5818102ad13ae275869a8e5f049420383ee8e57011c169804306e6028c1af4729814e08b2386c27d04f6168a380c0f107711bde17b82348ddf11e40ae8060871b0ab41c64559808e0b6416980a7015a010c2ac804e871b0ffc1c646e985c60b72372c03d0721144602380070a211b7e39f836506ba02ec17683908db3030c12d420184021b3611780ff02591b1613d846509b513de27b86c48d8f011c004800b000e15d20c3c18700490cfe19f85ca804b011c01243f7808e02dc02143f587ee0fd2072c4f301c91af6181876e87f30f1c1fc455d879615722b2c1a50fa90056247801487b30f043c540fb87b21592071c0fb01c516ae0238009000e002c2b44583808e0024003800b0b0500de03480368a07011c281402580120092023c0470b551aee11c81db035d1ae62c58226805300a438087548d6f104c37746b5882609aa218c2610861170e3fa85348203040409945c181f604722d9c155085116be20c826a8b4b11640ccc26909b5011e02381990b65129e24984a68b3f06743e845778a6a012427d41e583ca01bc11c84f70aed167618b86c68aef0984362457385b20d722b7c0ad04590f4e21983d28adb0a8415e456b815a0d8a2b3c2a10571159615081228ac70c442f945618142027c032809287ef12041fb455f80f60c7a0e9c6a90f7900e60e9803903a115760aa842c8ab7067c0dd83e5848a091c02141a183420f0c0df81bb07c60f9406182ef02de010a2acc3cb083e05b435a83aa8aaf09dc0a9846509c3138424084288a9b1214114822f018e0584021454985e2031c02143878a8a0e1c20283450496131a2a2c4c9098a09341a245438b4a0024003800b0afd13ae29e863b09d61a7a29ec4e309e218f2293c30f0a921bf2290c59f0012002c00385788863076c0e24031806210c2015c6c30cd50006000802a80ff000403f4177800205da031c00100c5144600087cc8a13000435b418d800206320eac00103a9113e000844e804b000401244c180021dda027c001009d12fe000876288ab00043b8443f80021672026c0010099008e000802280a3000402840278002009a14cc001053110c60008526881300042844405800214821d5c0010a890e3e000845486d3000439e434b80021ce21a2c0010e190a1e00086f684bf0004395425580021cba128c0010d79090e00086d8840f000436f40438002010a0e3c0010d7106d6000843e835b000435d4199865e16ba0b9c0c7017608aa091c2ef057103a605c80ae81c7057c0ab4097817a0a5204ac00104a1005e07983b6800b048c0b983ec8007025c2c24001802e001400180010f2e15f200dc3290025005e00280030002161c3e480170aea0e3c00d40858926145200dc369002f1f24002800300020e043ab85670036005c2b9401b800a000c0008757010a15ca00bc01b0ad60ccc2ab8203002d00de06a808e80330dc42624017806e006400b8792810b1bc400d405f86ba01661818426807703cc1dc4039830a04b2017c3350af900761cd84d8803700742ad80e90ac215740da803700320014001803b0002006c01c825d04be098402d857700be15ac0e082490aea0da41c884f3035a00bc02f801d0ab6000400280030aba03a42b0803904be016c0da80190036070412483690aca15d42b584f3037e06642a6853d01c615cc105833f0af100be11881b5000a000c00084c1095a12bc218857100b2116404283a1073e00bc398815306b610aa042c4e10902120c3f1822106bd017e0028003000200e402f85850aba03a42b082610aee1f9c04a405f8aba03a42b082610aee123c04a4039833200742ad80e90ac215740da8039006e006400280030002006c04281bf0382071c2b982090aa6017c2ba825909e6139c2b58577074e1ccc24784ff0ad21b3422986db0736144202fc0050002000c0da8019003600742ad81bf038e15cc105857900be0d142b5405f838e15cc02f801d0ab606d400c801b000a000400181bf04161f2a0e3c199010a03a42b08005000600042e14199803a156c0da81d90ecd021600e855b036a006400280030002006c0428519009214dc2a180e30ae606fc104855303321ccc1d3856907de00140008003074e15a42b382c10af9038e0da8019003600742ad81bf000a000c000849d04aa15641038097848615e2042c55d000a000c00081c7010a147c29e80e30b0a00742ad81b5003200140018001003606fc04b8557040e154c24e825588120d2c2b640978aba00140018001012d038e2ae81c7003a156c0da8019000a000c000801b037e082c07140858aba071c00e855b01d215840da8019003607041188084833300742ad855d036a006400280030002006c0df82090ade154a00ec567033215ac00e8577000a000c00084ab0aea12d402c87290dc9007600080050006159c0cc856b003a0cc42c2401d833200742ab80e9006e006400b8001091e09542af4085810a0a1a0ccc005000600040cc801286d706241414199803a155c2ae80050006000425f836b0426154c2b18577091e0254374855d003a155c25f80010ac615dc24784a1080a1594074856103b6))) (q (q (ReplayFast.packedGroup 6 0x13a41ca872b0016001c40086c6903b001c148832b0b0d206e009802f0b0920662e7800a8b771fe42dd481785c20a7415b402b8c1200ac2f245df8bbe127240ac1710085204e3fc862e8fab1f5434e48118c36185c2e2c3370b891fee02a83cf0b79199e1d284bf06060bec15786cf0085088e33387fb030a1e2c056880f043a132c11187eb0f260c3c1ae82770fee0e5c26a800b091a0f343ab840f0389203e1e7829d00a120360ce81be901719343e385d2901319c432883350d39201e33785d5066e193a402c5090c950b1614d82c49007142418f47ff85ce066a3fdc6670f16035c28487a28ccf13143fd433b8676199a01ac49300691fee0c287fb0ffe1e4a400c4e30b091ffe39f85bd0fee1ff600582ba8ff706240be81cb08f51fe619583410c811fde1cf835d0e9b0c5418b80508d33002c003874d057903a607484ca897712ec25b84b30c4912ee31584bb0d31142603385088edb1db431484bb0d2d1fd618a8317009d140e3318651065219c219ec661067a1a121f9c661065619ba0e5c2e7057d06160e583f30fd6002428187f507860f7c0c247f583960fcc3f5800902fa0624008847b05ce0ae23f6c69b0c9e0cd4337450383960fcc3f5850300111fae06f80d70df9165e07885608a07140c1e587de8a07014c1f9830f001a165c3c543f38396004428183f307860f7c0c280090156037c1b083cf05a60ada0c2c1a7030a1f9e0a781048f9b09dc13c80088f271f343c945038396140a3f1c759096e18a23efc189030210a23ebc5f10d3a18040fa85f10d261a7435886148f930e5c35047938a7a1a7a3c4c7930cc5140e00882bb056e0f0c1ef803f05c2140c2dec0df01ae0d82281c00d0012140c057818106c6122c0824597863e142605b80ae89d313a434e85090d3d072e2cb81cb00aa003429380af016e1e8a098c48d020a125c09845978022165c16782b68b2f0fcc20981cb0b9e0154008800d06c202bc01f82b68a1313bc34343f380220aea1e8c39f06c1072e02b81a707e6149c187822507a20f0c1ef8415081a041424681cb02610f461f98527043a132c18781a700220aac1fd85090832103c15c804105c20b9c2ae87d10b2e03f4246849302b714f432885f10d321a7c34686710d26185416083d102b6148a2cbc30f06ba103c181855d0832149c10e84cb0432165c13187170f9a00122cbc41900ae165a284c3f30a4e0874265850905fe15743e483950f1114f625584b30d2d13a627485bd0d3513a627184e90d0914261f9830f002214241ae44eb8a7a13aa3eac4b30d291f2600887d10a130b3c15c43f380220fcc20982ba87e7173c3e483f300220adc170855d05ce14241d8878887e70e7c23083f28f93173c008873f0f911e263e68788866319bc19886848fa30e7c3e445bd89ca1a0a2cbc06108f5001634585970b7a1a442f78613000a17fa1c9c69f0cde0e4c34247cd895612b434c45cf872a1a8219fc49909190c9e19f83270b920ccc32b4327864e0cb42e7433f8cce0cfc32945098f9a0b3c28447cd86c2087426547cb83e21ac21f9c3df0786069c00882b705c20b9c1b08305044a0b1c1f981048f930d743dec30f05751ea605380c304591e9e02182d307c91e860cf842908720da4394c1350e511e7e06d80d5045d1e760c2828280d303540348092826f04240f681368f2f06a41174793865619c22b9c3150ae51cae004872a8f170c3c29383cf06c51dde23d847702f2057420a80608eeb12041f2836903a514f629e863909ce1a723b8c46309b51dbe13d827d00151d8e17887628ecf05f423d476381be0c0c0c4872b800e002c2c042f18606037c0c4800882d311f423b816900c10a4600580070012004a0b9c043056a0c7207ac02d013d03061cc872a81630bc40b9829505220304108804302c608ac11380f5019a06a41b880b082e70bc40b48043017605cc1148179034e10dc0ac475589fe136c23085108e8b1d141af474b861e1bf43a2c35d014e0b4c021474387761f5c1d8461d897612e430e455b8696156c26384c50712018a376c4c9098a156e22480628a93120c2a4846308c2002413787ec8a9b1184004415182a200222a4c4830fde136c06f839b04da00222a2c241047e010a284c4cb09f30934268c24b00851306204834b049600c2023c0470a911156023854c889f011c2ad4387808e0e1a204c0470a89068602381a0812b011c04a4001808e000203fc04700fd05de023817680c7011c0314405808e14220c6c0470319075602381d487eb011c22743ed808e13021f2c04708a900260238008800f011c003400b808e002a14cc04705310eae0238408871f011c2024375808e0eaa1b4c047071d0d1e02383468697011c1b44345808e0d2a17ac04706890a1e023828684bf011c12f4255808e0952128c04704a1090e0238242840f011c103401f808e007a021c0470085071e02381c6836b011c0da41ad808e06b2013c047004a001c0058009004e0fd2142c04706f20dd4021423b80f602fc060825309160c7a0e4c04700161e9a0e2c047073e0e8427c41b389b6061c0eb415b8dce1cba09ac04707c9032e02381b5085102ce023800b0f51011606f86ec800b0774092840102120f54291852b0dce1abc27e851307da0fbc0e281c9000a04d40d781b305ea032c0ad82850166011411d437f808e) (ReplayFast.packedGroup 6 0xbf43c583cf00aa14221e6c30f079903f60ce81fb101a123407e85948c8b104c08f433b8a161abc15e41c18c8a190419d8652837707040dd820b0101141624787e889ab1864195861a83ef12740fb82b0823f047c35242bd824a141208fc4d5023d0ac62f2832b0bc5047e262811e852f11d414b415185621f1c3e2411f823e1db2017c007005d009601285110399051e24187b281ab037406a8360823f047c1eb81510ece0af4187805f100a1b4418f81470adb001c2b6857c900b117439c84b70e550af608f8151056a0af435247fb8eee10a23ecc4b7095618a215ec3990dfa052c066846b076d054608f83d7102e0adc15e8427085a0b9c22d87d902a11fc6412857c8fb31a841cc87d906c1017e16b805e80b30b5c02c479b86be0d8c1cf83ce8ecf1d9c3bcc3a100aa000426e84830fe20d7c17083cf08b2052a3b3c7670d4a0e5c40286fc8ea7001c05287530085085e16085410a6e1cba04cc21701311d9e00086a1072e1d9c24184dc8ecf1a841cb881706b9025e06180968cbb197424e406580ca008a2ccc30f0d41051e3b182d30da210a40a385988ec7109c0c1842c8ea711940a38428815302a4026411f8f7a047a3a6c15d08f51b461e581510851047e3b1811f0f760b8415d83cd85fa0c7a0a5c0a30152052c021411f879a047a333c6d10f551666021815700ea013a17ec35d05fa0d8a1e6c7bf0836115c3a9414b8296013219cc3970d49047e3de811e861b1e2c3cd82fd81b2142214dc66f0672175208fc24d0d4a047c14d82ba8563172c19a85c685370e541e78399100a0d8a144c0a10b320a2404e424d8f7e0ae4176835c838b064c23d41ab873e0e840e24171800e02ba08fc36d0619016e1e68771001100060d58413000206ac3b383150542016c1268035050a0c6c1b682b10e9a0a6c14e801108320bf43bc8283047e05c4273811f040a06f20b8c05b049a0a1400081ab0ece0c54150803505621d3414e829b05fa0db43bc828306f20044007866702e10bf613b882b105e1b6c17e800a8edf0e5418247678356016c176822489cf067c3b7422588260ae20d5c7fb07be00043b3831505621d3414d829d00b60bb43528373008606ac0b8c31506ca089410e817108ea139a158c2a1053a0c5421687df0d5208941b280df056120be13b839f001520b60a6842c89cf05c4273846d060a002a415c27704f2002c1cf846106091eee20a82b88e9b037c3a6477980ae1ffc273476f834e047a341c42d05ae12ac39544f58d061a1434d84f50c751a0e3b7863909e61a0a3b7c4ef09e218d22dec19f0b790fd6128828184960fd2000c05b05020f5c00087df105600440c286bd01be002a26ac36d0e690ace0038521065a161a0c2c3150309070e0f586b0830b003c16c81848003000425d41ab872a0ea4273800a818b0dcc021400185021de41598011001e1eec02d834f07be0f5c176839709aa0e7c246876f035600041c880c5018e070c350820b064d20ae209876780b6135c3b347bb80b61de400783150f7520a6194864c9047186430b83290c352066330864f065219ba3fec0c5018e07023bcc05b05021d9c1b684130d491d9e39a805a85170a2c1dc44ed86e21a82158c30300150a0602d824d06da0a14158877901be0e9402b82fb06061b3c14044e783121d9a272c4e50d0a13b431d44e589ce139431a47fb80b6093426bc36d0d490ac602d824d06da0bb43bc80df09ae0e7c3ff876700160ae20e2c1c5001600241584779849a0c3c02d8779001e1eee14e81848ef3016c3b1c2ed057106160c283648e9b015406b83cf06c9093602d822385da0afa0e9c6610cde0cac34d41858176035c057405b830a088c02d824d07ae0f7c3ef81d305661fac3a6882710511d363a586fd029a0874214871588da05c20e9c1d301be016c111824d07ae1f7c4138185102e1d34181800b0e29074e111805b102e074a2dec1350381093602d85bd061e1d8c265824b049a08743dd80428ec71fec2de805b0ef21ff411187eb0f7e1d341818763100712ac36347fb80b61de411184d70ff51ff602d822303121fee3df874c8ef316f418787bf06b91a660f3849c8b7b016c11181850e7e16f42b581d30d321d3418187fc8e9b109c2158487044a0d8a34cc1890d52013a0e9c35d06c2121c112842c80b7074c34c82b3030a1fac11183d70fbe016c35e80070e2b15f4209856d800e209202dc7df0dfa15b4057805b0172132c25885748d33088c0e983d70fbe061434c80df0d7a002c15e46998446074c1eb81850ae60af22b6c3170e2a001a293c0d7009a0c5c1af42bd902e1de415b41d383a6061411182bd0fd60c3c2b680071006149a2b6c18504460af43f5830f0f7e0d8c057803f007a159c39e42b1800e1d5a0e9c2230312074c15842bd8e7e16f415882bd0e9a0d7435e83030ada010439842bd8e7e1a640058363057a121c3bcc0410e790ac60c487790e61088e0c2822307be208c15887fb10320acc3c580ad105315f4209882580a2161419a82909033088c209818504460f7c41182b10ff620a44138819104920a62ce8815062a209240ac59d101e0d72158c057030205f43fa83cf0ad60d8c027821d014e0ac440a4827800e0bfc2b5c3170ad500be0178012904b16143edc7db0b0d208e262876c904312c4311481f8cbe1934194866c9003)) (q (ReplayFast.packedGroup 6 0xddc3c980030066104c17682bf06da0a1418d8419005a159c11286b300b205341d280dd01a6026c0a441f78fb21e520d5c6170bc2192430282bd0c5905260ba88108067000c0198371023e1a82019c11f0d4200cc1cb8792823f135c00140338066000c1a882a10ec607dc35240338006000408f82ed056e0d4c142836d02921f740d480328293069c0a4822e8067013c0d584be8007000c18a829d00660d7210fc4930b3d07de1ca83990015056e247821e8067000c14e815b00660c5400781f6843f0e7c1d084db08c6002a0fbc413079a0afc01f876882b713140ad41c589ca1a7c34384f30c79056e001829d062a0a8401980350f66071400d840f0832104c15583fb02b507161cf81210015042e0858131865204ae19685c6821719041a185ca820b1214113403380060a7418a803306b903a60fb88128067000c14e8315001e041401983630f6603a2082c003053a0c541b180a70066042c3e481048217132c15784d0820b000c14e831500661ecc08282af0b9e0e1c1d2410580060a7418a8363014e00cc26884ca80670ce4019407f826a089a019c003053a0a843c9801b862a1ecc02f87630015000e001801b00fe131408f801b00661b5c3d98003020a042c1cf80090243123c27f410b80661e4a082c6d70ad61d9a019c003003600cc03fc35d05c20892019c001023e0ae408280030036047c20987bf05760d8c110842b08b201fc01941058002047c0828003099600cc247807788b2136a019c0030826047c3df821e8007000c095801b023e0004019807706be1d140908221047e04c427540778002047c00d812b000600cc15c8077021615ac1b187b3009e088421584c508b22002085c2e10e7e05dc2a284eb072e13d203bc001023e006c095800300660f5c2628077038a13ac17085448067041426680330b3a1d142c28575029a138c098858080670414019856b0f6616142ba804f09de20041cb8588806704141ad8229045606a40a98425009a1afc40040038002047c09580030572006c08580330f760b842b58363044210ac22c8581098a166a15cc55d06b6016a085c0030256047c000810500661eec170856b099615d425583390b0104160d3854a8067042c20d83df07ae000c095811f000200cc21e82b9034e05542d0810485730ce410f835b045208ac0d48153009a1fc210fc56b043d00ce1eb80030256006c08f800100ee0714170835b102e016c27c8033048306a410fc59b0b0100ce0e2835b045e05340198042838b0d8c110842c80ef006c1eb805f023e11641cb84290ffe05343d382410ff5016e0d3805a8007006c1ae82e10f7601dc001812b023e006c3a2814d06be02ac1ae82d70216000415583fb038a089c2d684e70e2907162ce821f047e05ac0e283cb07da1dcc00441c58b0a15ec2aa85690aa6177c0848666826311642704077823e04ac00d8745029a0f5c21483df0e2a04ac08f801b06ba0b5c1af80ab0e8a05341eb8429030e0f7c090859d043e01dc2ba804f07ae10a422c86828257047c09d8793025604c400d811f00021e6c05581c50f7e1f440048463029e049c0c8818a838b04c4085841a8373118c0e2417b8d2a12b434d4131823e04c409dc3870d4904c608583d707be04ac20a8793023e006c0d3877902620e7c1cb87ff02f504c60d3835d02760f3c0a48057026104ee1ae835f05c2029c021412b8036047c40a86d70ad615c409584b30b0104ae2c283970ead04a6055822e8243006c08f87450496132a08ec1a90919042e00d840d023e09343df87b307f6000c20882bb0ad6000408e81290572010409081a702160e543524129855616142bd804f0aaa154c08481f507aa14a42a0849d100205dc266411d8f7e15ac24a83f10fa2117c16281ab07f2013a085c3c7067e04ac00440778292041200dc30f0576104c3de83df062e0c3c2cc80770b0e006c2be4077823e0c3c40b83bd056e0b9c245848707620e540bd405b82aa08ba001c11f0002067c094800305da0c6c14281350a9e16f2001c003081e04a4187831f00ee047408f8003021600043df824d00b612fc001811f02521c4c187810b023a000412687bf00b615743c9405b861e1ecc18f80770abe067c247839f091a016c2be8589069215e202dc48f0aba016a08ec1290006192c03e8001061e157c08f810b0f7e0ae412687b300820b9c1ca813b0832047438b87428277067c004814f044e08f43a1410b833e0f5c1ef82b5091a127c227400382520c3c2af874f02520c3c18f807700fa157c08f871300021f9c08587bf057209343d982e700060e541ac800903261d0a085c30f063e1f9c03b855f0f7e106c00f824d0f660e5440d819f021600240a781270322089c0dc813a8fcf01dc03e819f056a04d40218227029a05243b3c575095a15c2094c73502510fc61cb84dd09060d72094c12905750d660cf83c7001204ac0a7818b045e0fc41ac848c82f7002419f877302f611ea1dec0ab07320d82094c41307be0ef4094433f8fce0022094c6a1023e067c00087670ad60f7c15b87e905ce0f5c1d883950732206c004814f045e04141ac8129067d1fa615b82e70d421f1e1cb83b08f8b11643d34767833e0b8439f813507be089c3ae85bd015a0fdc0a68149101d035606a808e823f047c3b38645044a0bb43df83cc8ecf191415d4595861e) (q (ReplayFast.packedGroup 6 0x16ec40f42e186160b82110c46f04410fc61e482d90b190fb605380c503860f7e05f83b687b30b4c2ae43d787920b641ac8367015d0f4e053836487a3067c394804285030c2c14043cf861e0ddc18e43cd8796069c1f6411f8352047a1c8c2850e950d361fb831e8167001c0594307826a067c154c229044e029c15442e18872000c14042b18792163a154c14d00850a0621c82d306de0bca11bc3710f0108861d8843b0189085e0af85c083eb03340e6c0b501e506be08483d2811701541cc82a4805300a4352801988860062011c08b0045041e05d8364805300a410e8217077e10d4110869d020e0f9c08c81110e7a0b4c02181cd0f11041e34f862b0ca2105421a83bf043a18040ba823707ce1a742f8860103ea0d641fd81070b1606bc214850d08d6117429d872b093a0e641a684eb0e02175a110c0290fc50736187807d039908761ed8000842f00a43b641c98fb218ac258869e83871d141b0848b084208b2014c029086a1e4a0dbc2850df903e6240841501a60be413c827504ee001c1a740d389020ce426e404585ba15aa012c2a9009d003602284150052000c1fd83e7001a0444012827704ea09a413c80d3104e1672069c2e10025009600183e7001a044408c819f008a00a40698135047a06dc0148025045e056414087f505be0d8a012c0ad0156088417080f9092e13fc01240f9882a0fec097801308c6013c0c582d108ea1f3a009c00b0d8e150c2d581c90166160c2be84f10d32085c00940d3833e077411380ad014e056417080430fea013c16882b0801b000c1f38045082a00a42c583070236070c08d800d0b16034c13b827504d208741a7806107a2118417b847a81a703e40d3822f014e02ac0fb839100120e7c069439188c6064c0c54307882a162c014816b021e09042b282e1060e0d3e12e827704d209e41a742e185c21fda1a7c5430b56072405986c70b0607ac1c843078b160ce41a742f9873e1b4a16ac3370a410ac616482a8808b01140bd429d895a1a52022c00307ce011408c82b0808b1054014858b079a011408d8285034e070c063871f008609a4174822f03720d4c055854d09bd070e0d3822d044e029c13b82690f9a010c0308461060e11ea022c4150b1600a40b2816b021e0a741208565008a097413b826904f20b5427a81c285ab002c23082d508f60be41ec40458b1601141a9834e879b10542c58397018a05940b582410aca176c1a7825d04ee09a413c87030d8e02cc2d585830a860e4627886b0869f089c24284dc86830fd426242e38496094209dc27304e20022014c13b0051012e0928577009509060d4856e839b0a141914033850a00ca0a4c31506be0d7405382d10085047e056859d0fba08a41b28285018a031c1718390806703143504029800610543c983bf06b20d9c014872b00660e643524033877e0d641b3872b00660efc1ac83670e5602ac0a4805b023d052612e827304ce13ac3eb411f87ce01162c5811f023500a60148793077e0d9c20a80030292067c1f38119022204b412080df01ba01141238135036e1e9c16981cd08d60bcc24c834f091909061df836706b2002c2b64149877e0d9c1ac87370d6610b41ad880301be016c120822e80531e4c1df836706b2105400183fb02920f1c0148033833e0f9c08c8111068100a61df835906ce0f1c1f380ab077e041c2c586b3085a0f34169811b00860f3c0d3805b0f521d2c3cf827304ce03440198028879f162c1e6811b0086069c063822c879b05ac087822d035216121e3c007039105263c983bf000605241f381190222067c1df836706b200bc1a0c341062a0c5c026434181561c643a2836509320b4c139845485630a1406286a282931e4c1df836706b2052427484e30c9e1b1c05586f9068219820a4c793082a000c1fd8148805f0024005802e82930efc1f3832d0562162c21484530a8214dc255814886cf11741b340c586de03121acc2d708b6109a1a8c36d06930c3c18e432d861e0cb435342b1856212743fc81f50bed0cfe3ee8284865b0db418e42e185aa0142162c2d500150a7602086e4850314b43bb41dd8eba08b40c0815880531a3c32f85ed0c9a17f430885d303ba049401442238d2217bc34d863b0c261f2c2ff41f782d6096a0e1c57f0ad216140e18552823f05ac11540038002103c00140af862a002c05583648007047c0578223000502be20680008133118c26f400180060bb40fb82bf00060bb40fb805903ee000c2768000806700b404c40018502191414e8033058a0c541b2800f000602ec05780cd03ee0bb41c8800105c2137a173c5e50cd6154430442c58502191414e831500660d940078003017602bc06681f705da0e4416286a905c311ac1dc42c583a61f5425884d48573122c1aa87dc855f04d40cf81ba850307dc019800305da000420a8281056e1374008849708aa034c09780bb0156002c0218463031e1bd2140c1f70066000c1768817056e0c541b280bb00860a040fb83d7102e000c1768033056e0c541b280bb008620b43c942ab9052197a112c3090edd07de0198001023e17d4001837703ee1e4a03fc5bd033e057c03f41f7823e104c3df800305da159c1b68377050a20b40fb415b8fb21a7a0a4c66f0c9e1c6c34840d388c2137a02cc413057d00ce019800305da0004112815b000600cc20982ed057e) (ReplayFast.packedGroup 6 0x7361db81cd06c109f61df843507c20f8c40b87b6836b06d43ac425f842612a2111c48309020d7c1b280c5102e111c1f041b5816a09aa05bc16b0085019e03380b7010102d605a8223061e0ddc18f86fd063a02dc00181b50b29096605c80bf054a0d8417b83b6844702d40e0834b0e91088638e82510dd906c633181b10ce1083601f804105a60dbc060834883d7001c27040b58eda02d4390820d0ca208840f587ac844302d43b68721041a140a10ec07b04160a22106c0b50eda1c843f141fb8c8e19641948668833b179431885f903da1b8a07ec419005a0844078809f0772158406d829680cb03c404f856101b60a4a01cc1fb0eca067407e848d00720f2403241eb861e0db437c83b505860c7a0bdc6290c9e17bc31d81570c2505c61488009000e002c2be83290b0d047e06883b881970b04219838c816b00040bd80cb02f60034000845909b2137c3f78481092e041c0098171016a087408f4171800200340bd84590fde136424081070026137c0f5822100060aac20d401389be13d40b8841100260024003800b0b1213bc1e341eb903e0004006817b08b21fbc26c8481020e0b2420a84df03d613d436f81710822004c15884ef0fa507ae000800d02f611643f784d90902041c164841509be0b8411082bf0fbe0ac40f5820d065619bc2788630841b1984278862e83d7116420886d1103906e6187837703a905ee266876c816b0c3c1b6835d0f7e05ec26981ab08c611ac05a41ab823e137a0bdc36d061e05c4271846b08c202d20b0c30105b9047e1b6820c81830314060835c81db1b443a9804e81a7071c0b08258819b0b4c360401384da09bc363400d80020ce4000817b019a034c0098415093a047c00680d3077e116421a80ec823f05ec0098001019a034c34d846105f21fbc2408107053903b62ab83d708520f1c0aa811e819b000419c80130c4e05ec32684150bda1a3c00081ab04be135431c866d01da0b0406641ab8026189c0bd864d082a17b4347821d00021a6c33682c1035603b40dc863902e20f1c27384108373184400c868e8357118426f83df053905c6231826d09bd055e160801881db125c07684dd04fa0f1a076c49704f61372066c61100330af4365872e802705ec000801901a6033400940d388860d02009c17b0032000424e841502ae03b4006c013001a111423481fd069e137a009c001093a10541fd848107820f0c06984ff023e09a4003801281db00040bd841500321274076815708c20be426f87ef0902121412e8269001a0f741d580a706be1ff422684ad0445055e1df8459086a155c1eb842901d20554017811f84f2013407cc317023d03b60ab83410002055c07680f90019055e22383ab014e06da076c3bf08b210d4214814d072103a61df83588033000400c80cd872e1a9a015c3bf08b210d41fc843d08521b443fd86cf0372055a00cc17b043a000401584430032032c12f84c5098e1354128837b06fa059c0b5819b07ce11ec24084870782118c26e84d105ba1c92015c17b082a087400083fb0056137424084df08d211ac23683e7065a0fcc26f846108b2118c229849709061a9c05a80c5019a07ac0b580ec819b03a42a085390a6e1abc17384bf035502d61af83b7019a02d40b844bf8e362082161c0cd0a1100ae000817b043a0f7c16186a7005609bc13684bf062a0c5c2a487da897f07ac1d8835d06160c2425f41eb818a0dcc1b78447032e1c0c268402b84ba10541fd80e90a8214e429b86af03d606ac19a802a83d7125c13e827b09ad00ae01585e503d6182226bc2f909b20a4400385ab0012002c229871b0af90f7e22c843505550b0e0bd821d0659083637e820d01ae1422155c3bf0fbe10a407183e682f7139426b800106720b0c000869b09d20b0c00084e504ee09e41e3846105f219b4240817b0555041e16b84f3020e1ab20bdc00104ee09e41e3817b05ae0f7a272c00109ca0a543e484cd80020a5427684cc8197116421b80cb09b113ce1b4835889d3137c273c45905391396161862709621a6a0d9c1a50365138e208844e836709d424b875503651386004800b0aa9127613a849c85870b0c2dd44d788121b5412842c380020c3c352839706da0b0a19fc353067d1356369849709a7015402b846104fe137a268c17100161d1a266c4cd09060752266c4d908d2131225fc2c505b9127e13d84da893b125c26e4475892e1b12227c30f06be142419142a385460b1a21ec43d073e066a1fcc03f00820fe221ec45909b2137c24084d306b21e92065c0cb0879006e1e482d9003510f612884c4885710a4244822e819700f422c84810196058426343f98f8a0fe4021441184de0e8426f42b1862a0ac2206c2790f9a002c003858687f31204169873287ef01e43d142fd85fa08321fac14d04810f7e2c68390846b11ec11a842a8003000440443d988720f621e7c1a704590d2e1b884c508de0f7c17a4305830208a2179c2cf060a0bca1a4c35d0e5a0d82182c46906090c360a28226852b0ddc1a58781098a0bd41a380b90f16083211bc00b0fa500a62a2826505290006000823707ea0ddc01483f7061a0d2208ec751023900a600083f506ee0c3c014835d0f7e0f3a1fbc37708110b0e3e0835c846f000411b86a480031e4c3f186a507ea00a4187836d069200043df82c306d10aa62a282a887eb))))) (q (q (q (ReplayFast.packedGroup 6 0x7c00b81c1070e0214253807f05060154055808108ce02bc1bd82bb0342013414080c5026a0fd2040c19f02d20c2c09a822d0dde058c06281c308a101fe0e080850512067c00f8017070e03e4037808d00d20b54184853f08b602fc04480c5010201fa046c19f0b6211e409a830708a202240b681ba810b007c173801f03820e1c00b82190f0612a4250800509560052037c06102ba059c113406980aa0354233404b809615c200fc419011a07041c380850832097c0348395073204fc0c8801f002e038412e836b0f3a060412a85b1027a05b42508043090a029c116823100de06c2070c419070e12840c88419090a038412a85b1020212143f2822f02a60222034c1c10832097c00f8085070e01a4029819101ce08240a081430f3a049c08980f9009e03140a440e780d2064402981c10832097c00f8085002e0e1c073836b0f3a09542d8813d02da031422881330e89039e03481c10832097c00f83870942064420c848501c209542d880e70203029c021838d0619039e241845506bd038602980570306061c1178227027a029c0fb4069883201a4046c209095101a60e0841904be007c042838700d20a0c0f28309017e0dcc06281950a7e058c0b6838d027a040411340698382015403480d101c2119c0558419070e02342508373018a12140ca847902c60e3411640e1838201a412e80ab0832097c04283870a2a120c24280c1029a08b411884a900de005600a860080df0384255806e81c31824098860680df19bc33085ff00de1752034c0ab0832097c042838701f2024407080e70fca128200bc1c108261ec400b8395073201a408b82d50446053c1b5817d03021c3c23c844707a1053e0a780a700ce0eac03f804306161c9c387414f833e1d74117813502f21c3a08bc0690382005c1cc83950f62104c14484a104fa12042418171022e0dac0be847d0e1e11e41d483ab014e0d8c40b82dd00221e6208bc48509020e1c08b80a7040e07dc35c4117890a120c24087e5045e0dcc0a78363102e1e6207fc485094101a60e083870f62005c209825f003e045c1cc839503ca01a429e81b080d310d41df8366802f1ec420981c1070e0bac00b805706120a0c07c81f500d202fc1b78373018a0eac07f853f042a05740b38105094507d6184841304be02fc1b980c50756065429f40bf876e07d4079835f017e16da00bc1c105d60adc3d8838704b201a415282d5002e0dbc1b980c503fa03fa00bc59d002e0c140888119073d0ee62ce814f028a0e7e0a4804e802f04d4123830b002d0b5614882d505390a96034822388260b9a034c02d08260e1c14484a10902120c2428223014e01a42d383ab040e026c1f081f70b16205c113835d06d60a0c0be83af08f909660e082b70826097c00f811703ca0644387825906e6029c15242598322104c1d5804304aa04540c3813c83cb160c363829104b21cac2a1852103ca168a15bc31b086a0f5c39a86ff056d0bae20981c10156088c25042a185420ada16fc78d042203c42b084170059087e108859680cb084403240ff82320aba046c0ab011a0ef206ac0af015603e402d804c815f014c02a80ae811b0ecc16f808a807f02ac02981a504e6080411787dd01f208a404680c502920354026832701fe022c10f803f04b50b8e1b8874905c613e417583b082b7187c0ad8634860b067c0dd80a7055b0c14116417f88fe11dc0bf8060800b1984345864f055a00121c9c1a70f69045e20b811683c70d94374835e83b7076c0f185d8871b05bc12d437d842e089a058c26901621c421bdc19f0796055413087a108b60024055822d07b204d20e2c4ab0389098622e81530f4107160e2863b04c2184a066c0cd00850de61f3800307c50d66247812105f20d04148433b891e048417c833b0b060e8426e434f8fba0562130c69f072609821a5c48f02420be41a085208693123c1a4431b88260c6a1a4c12105f2168c1a0c3a104f21372196c48f02420be41968259074217d2171c4c505c6131a19dc27704f2160a057c2d9015d0cb613b840c8403124c0d281d10402075a195c2d707a613ca193c2d902aa013218dc3bf0f710bde1cf83a10e720b0e247827b0ee105ee0bd866e84a3106412f4233904609440e08397058608ca15ec2bd09410b9e25084a909260852161c371098a10dc25d423384a207041cb8232857b00542544233896208ca12ac19104a9038e07184288567123c136877084b3001c005825885570cec2c8429d800e002c004857c852f148423a85d084b300242c34233896e1a7a0cec6410466067212ac41908f1094605c881e816302c42d4422187fe1c6a074c71d071e1bb2015c0e90055077e01e83ec81fb03f43c6404b83da012a0eec19f03b902c626180b083ab10842ac4107873e041a03fc04100fd06d618d85948343037c293418586f20fda0b0c1850ae5054624d8150808f05bc02340e9886a03a2099c483094102e609980b501721e041b881a0817304cc12a822101720dc43a484c50a36096417a40b9826602d419381a104aa13140ea84c905ea112424183150172128c1b082a50426058402b82f702d106861bd837d04a20bd42638167033711fc29f819a82b7183415e85e880df01bc0ef84f6827f002c1488009056504ce0da80b504d6056a08bc117041206840a1813f032204ca144c20b0951) (ReplayFast.packedGroup 6 0x3602b806900c200ac187800d0372116426f84d90902041c0418013016a08340d5816106da1be412687eb00dd003602b806900c200ac187805d06da1be4356857306ba0b4c22c800d01021364240808300fe01be21a80ed00dd020e00b8390810315cc1ae835f05a6028c1b4814a80ff0c3c2b9824d089d01be07183e280d30174034830f06da192c0da831c80d3015c02e86f901560c3c1b6835d00d20c2c18482dd058a09dc04c406986da1f1a033c3c3021e0f8a032c3fd0806191a001c3db0005018624a845f00ae136202ec02b0d49015e0158338808b1e2c18e402b874e00aa01fc45f0db500e60398320805716bc247803f0e420e5c1d082f9005604841ac8037853a0cbc11b402b891e00fc22c84db04ba1c841cb83a105f20a5420e8037061e00ac022827b00721e0c17b82970d8e160c11b80b303d61c340f780e50212143c28f4045807e1c841cb83a10056123c22c84db05f200dc1878045030205f411a843b050a0c743df80fb085d00fe24782f9007e00dc247830f052a0174299872304d6129420981d900ae0d0419d8349023a16ac00580090d8e02cc0f582390ae210cc1f5405d807e123c02b834106b20d2c02cc3370539015e14a876c808b123c36d84db074209fa01fc48f052a13fc3b6403d82f61a4201bc0370fe6123c17c82b305a900ee160812503d2021c2e1872e804f103c0134037874209bc2fa402788be009a01ac217045900a61a7822e804b0e9c002401f8256190200bc14d087610a2002c1c1000a0e5c05c82e3091e1364229850504f209dc00b832d05f21c841ac829d0f9a002c0f580070b561b1c0658570802f1ad4002400f84161b82002c49b04660704002800f033e1c5c11e8205037a005c131801f004a019c11685b5042d00963c68065083200b200fc205002e098c133823d0e2e1adc16f81110232120c03380c503ba0d8c40b831a802f08f4355829301e2019a007c00503820e1c007826704c609942da802d007a04fc00f83090f26116c046803f06120e5423e8197051a03141db400f83820e1c012800f000a009400b81c100ae0e1c164803b032616c423e854500520eb41d784a10772041200bc1930382104c00b870f0306151401b402583820e1c00280250b6a00b401a803d003e01a409f845b0f2500de07f8226804b07041c380050b6a009401a80370f2500fe18486cf000603140a483b7058e03bc1798042807b03f41cc821e806f16d401682e10a8a0aa403284890916007c19580d5027d00d624981a503fe1e0c38281cf006e1b32012c1c1002e0e1c3c686f3003e03e401280910a8e04fc184847d08ee065c062845102920b3c05f4025803e035409f8309011a11da00fc395073204fa00bc1c1082616d400b830b0a8a009423c801f032e162c08d81a7044d00961858545088e0eac23980c501de029c04b80c8803f104c1f482a107c5005e23e8477032e0eac06280ef077500160e08387006a003c0e08017003e001401a8387004a05f40c0803d0f2609841bd82e1079204d4120804e807b16c423c813507a2090401e803e804b015c16481c100760704022813506160a240124045833e1d7411380a7015a085c0dd402580ae0b240e0847d08ee05e40c7806f011203143a14005806a07041c38005001f11743c94005806a007c0e08387002e08640028061006a015c164801f005a07041c38017004a0eb418583a90076015c17384a10f06121402c805d001e011202ec05d0136169c04180c305590166242848102a60dd2012c03500ae0b240e08387002e009401dc79302a60b840378059085602b401d402588fa11dc0bc818f00de0224228838d05ca0bbc11382410912122c0d3802480df10e41b482bf014e1e5c01d4061806a007c0e08387002e0864030800584e20012030c03500ae0b2400f81c1070e005c07c8061039600ec3c94061876203140a2818f08f6062c02385a1044e0694097403b879a0ac40274035803e005c0e08387010201fc01a819f0a3a00ec2358061050603e41d8836f06e604d41be82ae80c311a4001846b00aa01a4164846701a20dec17082b1076604d402683f5018900ee0e08017003e00d428e808100fe00ec185830908de01841418007001600243958307096615c2030c135033e02ac030822d06e6031410b814d03fa06ea01dc19f070e00ec14180f900de0ec423d836f06e6031401fc16d055d00ee08f80ab033e01bc3ae87dd045e11ec12380c504860ef201ac1c1010201fc042803508d600ec08f8282807707041c3808100fe00d42358783007e04fc18081cd06e600ea01ac219003e005c0e08387010200d40024061815616741de808b06be0c9c2438428806b07041c381a50f0600fc09f8309011e11ec0308167007a057401a408f86120e1c01f8783034a023404480e1071a00d6079822d07660d5c1aa8225054600d2042c1c1070e005c00f808100fe086407c808508d601a41d880c50572001424981a50f0600d404781d7020604b2042c1c1070e005c00f808104320214002c0050956039a025c04b0b45039e33186510c7a1a3430a86010be208e40ed86e2809702cc2c1800b0b56012c2a140e18b72090c0088009017f0b1c112408d83be0da2042c1c1070e03e424981a50f0600fc037813f011e0c240eb80bf08f604b402385a081030e541cc817080ff)) (q (ReplayFast.packedGroup 6 0x1b5c1b1402d877e00b41bc40698f6601a41ae404f80a2031c061804f05b201aa018c36d01560e6437e402d821a0454021803f036d004e32887ad0ca2140c016851d0056004c2eb402d8ca217c41d38693080e003c34f802d0c020af4209868d021219c416080130bae1e0c30a80310e8218f4297850d0d7500c632880310efa083a04ec429085a0c0416d4071844e09cc138800680af01c4035404d88ae10a201ec03d055a0d7c1b182ff000d00f605586c8803b0074135803d0bea0624230846b023e001a01ec01d08c602ea00ec01d014a013400f401d84d61064247801d074e0274006800f0ebe00f200ec48f003a038402b8006814b09b4137800701760c2414586e0813b13fc05d84d8812b05d4047409388be09a4385409189060c72040c3e301020464088805c811f003c31481c9001a1d7a031c4cf038901262058048805f0c3c017405d80c60172045c39901810216028881480e700343c440638622018a010c073004101c6038802080f702b401040638626008202ec3830121013624785f509b6119405d403f814a008201dc05b05e21b7201cc1a7016900c610880f1043e022c047402b80f6082c016803f0eb60274067802b012608740d182b504a602dc0df402b813a082c3ad80cf0072024a013c027049606b401884c4804f13241c58404803f007c006800f0f25007e00780198ed61a5c25c867c801f003c1c384c10381003e0078019003e186c3c185c4803f006400780e50f0612f405886648033039402e400f804e003c00f8062801f009c01d800f00c6106431f85e30c0e18bc32982c1003218641c380b8804f003c07282870c7e194c1978657070e025200fc01f083200b4013821d0055007e00f803b80c6103c042800f0ab6196a00fc0850ab6003c03184190c7e178c30385c90076194a007c10b0efe007c0078063083200b4108821f01fa0374064401f8de2003e007801f06320ca4026403589ba1b4c13c80d6801f003c3c1802a801f003c068401f81a20394321801f006a12f430b403580c6123c20c8027006a00ac24e8203034a09d40e880dd0ea9034607280d10c8612d432840d181a203a43bf40d180560c6407280d1096a140a068c3430f5d02c619b85cc810b00ac14380b10056039404281c1012b025406a408581ca018c2d4843708e20a641088084816300ac072848f0162035404a843708b21c842df84db01c201a417f824f0e61012628c85370a0e145c29281250e5e042409b82cb0f5500ae072802b0982012402ec0ef0c2d012601584c100c6103c20c8027009217ac31086690c1e18dc0ab8688809300ac2608063081e1064024861b0bf218c430485e5055619aa024c02b0982018c20780e50092039c31140498056130407280490c0612f4305404980c6106420780e50056130402482c10e5e179c25e85dc809314d4024832f00ba0e043c080d48057034407280630832009c41180ed005603be25e864281db12f432a402b83f60ca4015863081cf12f433b40e580c6103c14a800481a30e1c0e0406380c610dc06884090942123c25d40e389060c7a035c06b0041038626d80df09b1035e003806908c61b6a042c0850361035630e8625097a19e2068c063089600c40138437068a0702031c4c500c60e141c481c080c7128424784c5098e031c021806309f2059c0cd837109521dec00a40278826110c06880270902128c26284c7018e059c147804305da0ba41f4813902fd009e2218413004d034620981e10886104c23f873b0319032e2478198819303c407a40bf81be01a205dc39b017502f61df84350f2102ee1ce800681730cbc32b40b583520082059c45b08ba001a051c4d909b613fc06f800680f301e4063831e813b082c03d809c814308b411380d705050246048831f0be601d603a8020813f0c5437d409b82aa0f3a04bc151101502461bf817281030f8c1f08119056a010a03fc07d07060c7a02cc267000d014618b83150041013e0518362809b172c32083430ca5012e34d84ab0d3900de03d8096805f0a1417e4027898a0f84176818c80430144027804d000d002603f81ad0101001e01780590a421e0c02c8521000e0024005802f052202442a180210b06012c395848f004e09ac29987230b560a7420980b30b460494160855507de042429785350a4a13f41ea82cd026d008602c8521000e0024005802f0522008410f803680970a4401b802f01360164290820b0426001c004800b02e202441d3804b095615d41c0878081370164290802f02e202440058009000e00842888787013e027403d84ab017a15d407b838104a21e04025405980b20a4204cc501070205bc262409787020c7a017c02f078d024604b85ab013202441e34099853a025c2d5800b0012001c203855305220cdc1288520812f0fec004800b000e00bc3c785848123100c14e408981121a12047c49301f9023600183508117037404f40898baa0ccc3374035833e102412484c705ea1ff405d8034810f1f7436c8228810b12cc25a867880730c4c01c4081899211041c7407f898e1314125838e80df0374034c3a3001a0e92000c00d000100fe03e820b04760282009c3370ce100360068013072e01a401f800480d301a4006881e80d300342dd40618156078a02ec15b0d01004e00680250025015e24b849e805706742fc40138d42) (ReplayFast.packedGroup 5 0x802014c32f0cc9005e09280050d8613ec12e807700250046002870880070f2c2164001861e014c0558031000200440018017033e00a406f8365054e123400286a4802f000c000801101560c3c01683770f661bf404282d1002e13e422584ca805b000c010c00d0f25000e000830f015e0b641e487b3050a0534416816f0fc1000601780ab005a06dc0a686fd001a00e43ee826700e2011c0008273000600340268498800302ac01686fd007206dc3ee8267001a000c017814d00e2059c023830f06ca12341e28423000211e2001c0ab005a1bf41bb81b7001a00e43ee802f0062036c187800300260e4c035802109560222016c02f00720c3c06f80dd067e00b43d9402f861e00e402a806101be0cfc0558044805b02ac11487dd05a6016c0278042802f0044029830f050a05643d983230fc20b4427c80c30a8a096a00ac05100f60d8a002c48f0006003c33f4003803e000c248800506a202642408017086a02342b182b5017a0054040858b00cd005e248800506a2005c0c280790ee9005e248800506a2026424184810b261efc03f814701660f92001c017005a111c00b84810006104c1f04003805a005c240837902ca0104001819a805b00b400b8491000a120c14280910f160ad41a6402d802e124400284850906120421a80ad005e0a1400d805f00d20b4c021802d00fa0444050803f00de06da016c491000a005c2418435090200bc142805f00d20b4c00d80ad005a010c247811b012a0e4405380bf00b500be00b8435015a123c242815f021e05ac35980a50129005e2478481003e00bc21d8017105a025200bc01f002e02cc229800f091e004c2498491090a109403a805d09561a44337868b0c9e018c298822080eb123c00984b7011d00be00f80170166003c2488005091e1214142814705a6109407180430f52072200bc01f092200142418481002e020c142808b00d20d74213802f00ea1af2045c481003e020c3d38491000a120c3df87608107120421d858d08521bdc3a640178922001424284830902020c00b843f0f4e029c01e80c301c501d60088122805b1214241802d022a0434037835b008601d403540678922120c240809d0852026405980a900ce022a03cc4910166003c00e80eb00f20ed433f809986da001203cc3990cfd00de04c83810a0200dc18e807902ee095a05ac1c702aa034a050c051007e01aa038c05300aa01c40504035803a00d2054c0a907320d7a058c013101101ce142807280bb099c094401587c20f8c15a810d022a01740214013802610642508015095102b61df8378809b0f1402640158026082400a40a580f608b2042c051010a))) (q (q (ReplayFast.packedGroup 4 0x140a001c00d039200441b2836100a20554001804701350046002800d039200e4008803b002a0314353804a802305343ee822d031205bc216848700560d92007c00d03920b6418a809f06c6002c004c00907e1002e002869b018a0a1419e400986060f240a6882d02de08ac3f0818900150016002808f09620042002c01f001e001400e80250011003e0e08005801e001400984af002d004e0068013004e12ac002403180261a72017c3cb0b6500ae06f8303000d005e3218017005619ea016c26500b100ae19a86648023003c002c819100e09443c180050efa0e9c015863b0bde184c3488125005a1a7c008868b0bfe10c4024864e805b00743c24029879602d200bc01f0062179c01f85fb005a18cc0f680110cea0424007867d0052001422c872109b612c404784ff014609d417d860b02d21aec207850b0cee1abc00b402d801e19f40148005005a19e42d284b1011d00b601f85fb0062179c02085cd03e6004433a8109001e19f40148035035e148c29586e70a261bac047802f0126032c016867708a6154430540418fe600a201fc643000a199419b87230b9900a601480090ce500d601885e7002219d420083a70ced0026009801f0cfe00243bd40298052190a018c0050a2900be0028035011d00b613a870706060b0c0d980dd01b2) (ReplayFast.packedGroup 3 0x3c1b184ab006201cc04f82d900110006002800d039200e4000822d013605340288033007900060068001095602c2000c005000200340e480390d36004c31d800303f207c40f385d50bfe184c003801100a2015a001c005001a004c27580010392000c1228135048e0b4c014800a8027000400681c9047e151416986dd0017002c00a4011800a00340e48001000e1a6c011829a800f1b7402d82d70275000e000800d039200e400180050d360fcc3258330800700142ff869b046201b406180870cba0e3410d8429078a0efc0328690800300340e4803900060b5c2118425083e08bc3ef80070002001400681d30956)) (q (ReplayFast.packedGroup 2 0x1a92000c00100420062000c0050002005c25787ec800300340e480010156000c01c807b02aa0f2c003842f06ea00bc0ea82d7005a04ec1414007801a072400080ab0165000e00681c9000202ac05382d9062a000c1ae80b307920fc40664003801a072400080a706a60da400d4001801a072400082d9062a) (q (ReplayFast.packedGroup 1 0xc14385bb000d000e0028003000d00162dd800380060e042628501068e1f0c0028381098a00dc192829f024500160028096800f001440f4003800a) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h56 h58 h59 h61 h100 h107 h120 h122 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1410,Z2651,Z4062⟩,⟨Z469,Z1584,(R u121 Z2936 121),Z4141⟩,⟨(R u65 Z832 65),(R u71 Z2000 71),Z3351,(R u65 Z832 65)⟩,⟨(R u71 Z1150 71),Z2367,Z3952,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1462,Z2736,Z4083⟩,⟨(R Z579 u108 108),(R u65 Z1676 65),(R (R (R Z3099 u108 108) u122 122) u128 128),(R Z579 u108 108)⟩,⟨Z897,(R (R Z2167 u108 108) u122 122),Z3620,Z897⟩,⟨(R u121 Z1251 121),Z2424,Z3982,(R u121 Z1251 121)⟩⟩,⟨⟨(R u70 Z279 70),Z1510,Z2788,(R (R Z4103 u100 100) u107 107)⟩,⟨(R u70 Z674 70),Z1754,(R Z3184 u58 58),(R u70 Z674 70)⟩,⟨Z1002,(R u44 Z2237 44),Z3862,Z1002⟩,⟨(R Z1320 u122 122),(R u121 Z2522 121),Z4013,(R Z1320 u122 122)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1541,(R u120 Z2840 120),Z4121⟩,⟨Z735,(R u70 Z1938 70),(R Z3263 u125 125),Z735⟩,⟨(R u70 Z1091 70),(R Z2326 u125 125),Z3914,(R u70 Z1091 70)⟩,⟨Z1379,(R Z2588 u122 122),(R Z4036 u100 100),Z1379⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1416,Z2662,(R Z4067 u107 107)⟩,⟨Z493,Z1614,(R u121 Z2943 121),Z4147⟩,⟨Z860,(R u120 Z2045 120),Z3515,Z860⟩,⟨(R u71 Z1156 71),Z2372,(R Z3960 u107 107),(R u71 Z1156 71)⟩⟩,⟨⟨Z161,(R Z1477 u125 125),(R Z2748 u125 125),Z4088⟩,⟨Z619,Z1687,(R (R (R Z3104 u108 108) u122 122) u128 128),Z619⟩,⟨Z935,(R u44 Z2225 44),Z3780,Z935⟩,⟨(R u121 Z1261 121),Z2463,Z3990,(R u121 Z1261 121)⟩⟩,⟨⟨(R u71 Z302 71),Z1514,(R u120 Z2793 120),(R Z4107 u100 100)⟩,⟨Z682,(R (R Z1797 u100 100) u107 107),(R (R (R Z3207 u122 122) u125 125) u128 128),Z682⟩,⟨Z1035,(R u44 Z2241 44),Z3874,Z1035⟩,⟨(R (R Z1346 u25 25) u59 59),(R u121 Z2531 121),Z4021,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u65 Z405 65),Z1564,(R u120 Z2886 120),(R Z4125 u107 107)⟩,⟨Z771,(R u70 Z1946 70),Z3270,Z771⟩,⟨(R u70 Z1099 70),Z2332,Z3922,(R u70 Z1099 70)⟩,⟨Z1383,(R Z2593 u122 122),Z4040,Z1383⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1420,(R u120 Z2680 120),Z4074⟩,⟨(R Z524 u107 107),(R Z1635 u128 128),(R u121 Z3027 121),Z4156⟩,⟨Z880,(R u121 Z2098 121),Z3568,Z880⟩,⟨(R u120 Z1196 120),Z2381,Z3968,(R u120 Z1196 120)⟩⟩,⟨⟨(R u70 Z271 70),Z1481,Z2753,(R Z4092 u107 107)⟩,⟨(R Z628 u69 69),Z1725,(R u61 (R u57 Z3112 57) 61),(R Z628 u69 69)⟩,⟨Z949,(R u44 Z2229 44),Z3787,Z949⟩,⟨(R (R Z1292 u25 25) u58 58),(R (R Z2482 u108 108) u128 128),Z3998,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u71 Z310 71),Z1523,Z2804,(R Z4112 u100 100)⟩,⟨(R u71 Z720 71),Z1883,(R Z3236 u59 59),(R u71 Z720 71)⟩,⟨Z1043,Z2304,Z3883,Z1043⟩,⟨Z1371,(R (R Z2562 u49 49) u58 58),Z4027,Z1371⟩⟩,⟨⟨Z450,Z1571,(R u120 Z2898 120),(R Z4131 u107 107)⟩,⟨Z784,(R u70 Z1951 70),Z3277,Z784⟩,⟨Z1105,Z2358,Z3930,Z1105⟩,⟨Z1388,Z2625,Z4047,Z1388⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1428,(R u120 Z2691 120),Z4079⟩,⟨Z574,(R Z1639 u128 128),(R Z3050 u107 107),Z4161⟩,⟨Z889,Z2117,Z3577,Z889⟩,⟨(R u120 Z1207 120),Z2412,Z3976,(R u120 Z1207 120)⟩⟩,⟨⟨(R u70 Z275 70),Z1494,(R u120 Z2782 120),Z4099⟩,⟨(R u70 Z667 70),(R Z1742 u100 100),(R u61 (R u57 Z3122 57) 61),(R u70 Z667 70)⟩,⟨Z988,(R u44 Z2233 44),Z3858,Z988⟩,⟨Z1307,(R (R Z2486 u108 108) u128 128),Z4006,Z1307⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1531,(R u120 Z2834 120),Z4116⟩,⟨(R u71 Z727 71),Z1895,(R (R Z3258 u125 125) u128 128),(R u71 Z727 71)⟩,⟨(R Z1053 u69 69),Z2315,Z3906,(R Z1053 u69 69)⟩,⟨Z1375,Z2573,Z4032,Z1375⟩⟩,⟨⟨Z460,Z1576,(R (R u120 Z2907 120) u128 128),Z4135⟩,⟨(R u65 Z821 65),(R u71 Z1991 71),Z3333,(R u65 Z821 65)⟩,⟨(R u71 Z1139 71),Z2362,Z3944,(R u71 Z1139 71)⟩,⟨Z1394,Z2646,(R Z4053 u107 107),Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1411,Z2655,Z4063⟩,⟨Z472,Z1585,(R u121 Z2937 121),Z4144⟩,⟨(R u65 Z834 65),(R u71 Z2004 71),Z3382,(R u65 Z834 65)⟩,⟨(R u71 Z1152 71),Z2368,Z3954,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1466,Z2738,Z4084⟩,⟨Z610,(R u65 Z1682 65),(R (R Z3100 u122 122) u128 128),Z610⟩,⟨Z905,(R Z2168 u122 122),Z3775,Z905⟩,⟨(R u121 Z1252 121),(R Z2430 u107 107),Z3984,(R u121 Z1252 121)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1511,(R u120 Z2790 120),(R Z4104 u100 100)⟩,⟨(R u70 Z676 70),Z1763,Z3204,(R u70 Z676 70)⟩,⟨Z1003,(R u44 Z2238 44),Z3864,Z1003⟩,⟨(R Z1321 u122 122),(R u121 Z2523 121),Z4014,(R Z1321 u122 122)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1561,(R u120 Z2841 120),Z4122⟩,⟨Z739,(R u70 Z1940 70),Z3265,Z739⟩,⟨(R u70 Z1093 70),(R Z2327 u125 125),(R Z3916 u100 100),(R u70 Z1093 70)⟩,⟨Z1380,(R Z2589 u122 122),Z4037,Z1380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1417,Z2663,Z4068⟩,⟨Z503,Z1619,(R u121 Z2944 121),Z4151⟩,⟨Z873,(R u120 Z2051 120),Z3563,Z873⟩,⟨Z1158,Z2374,Z3962,Z1158⟩⟩,⟨⟨Z163,(R Z1478 u125 125),(R Z2750 u125 125),Z4089⟩,⟨Z622,Z1693,(R u61 (R u57 Z3106 57) 61),Z622⟩,⟨Z937,(R u44 Z2226 44),Z3783,Z937⟩,⟨Z1263,Z2465,(R Z3992 u100 100),Z1263⟩⟩,⟨⟨(R u71 Z303 71),Z1516,(R u120 Z2794 120),(R Z4108 u100 100)⟩,⟨(R u7 Z703 7),Z1803,(R (R Z3209 u122 122) u125 125),(R u7 Z703 7)⟩,⟨Z1037,(R u44 Z2242 44),Z3875,Z1037⟩,⟨Z1366,(R u121 Z2532 121),(R Z4022 u107 107),Z1366⟩⟩,⟨⟨Z417,Z1567,(R u120 Z2891 120),(R Z4126 u107 107)⟩,⟨Z772,(R u70 Z1947 70),Z3271,Z772⟩,⟨(R u70 Z1100 70),Z2341,Z3924,(R u70 Z1100 70)⟩,⟨Z1384,(R (R Z2615 u49 49) u59 59),Z4041,Z1384⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1421,(R u120 Z2684 120),Z4075⟩,⟨(R Z526 u107 107),(R Z1636 u128 128),(R u121 Z3029 121),Z4157⟩,⟨Z882,(R u121 Z2100 121),Z3570,Z882⟩,⟨(R u120 Z1198 120),Z2388,Z3970,(R u120 Z1198 120)⟩⟩,⟨⟨(R u70 Z272 70),Z1482,Z2758,Z4093⟩,⟨(R u6 Z650 6),Z1727,(R u61 (R u57 Z3116 57) 61),(R u6 Z650 6)⟩,⟨Z950,(R u44 Z2230 44),Z3789,Z950⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z2483 u108 108),Z4000,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u71 Z311 71),Z1525,Z2806,(R Z4113 u107 107)⟩,⟨(R u71 Z721 71),Z1886,Z3255,(R u71 Z721 71)⟩,⟨Z1045,Z2306,Z3898,Z1045⟩,⟨Z1372,(R (R Z2563 u49 49) u58 58),Z4029,Z1372⟩⟩,⟨⟨Z451,Z1572,(R u120 Z2901 120),Z4132⟩,⟨Z786,Z1952,Z3280,Z786⟩,⟨(R u7 Z1120 7),Z2359,Z3934,(R u7 Z1120 7)⟩,⟨Z1389,Z2630,Z4048,Z1389⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1456,(R Z2697 u100 100),(R Z4080 u107 107)⟩,⟨(R Z575 u108 108),(R u65 Z1670 65),Z3052,Z4165⟩,⟨Z892,Z2161,Z3579,Z892⟩,⟨Z1210,Z2416,Z3977,Z1210⟩⟩,⟨⟨(R u70 Z276 70),Z1505,(R u120 Z2783 120),Z4100⟩,⟨(R u70 Z668 70),(R Z1743 u100 100),(R u61 (R u57 Z3123 57) 61),(R u70 Z668 70)⟩,⟨Z998,(R u44 Z2234 44),Z3859,Z998⟩,⟨(R Z1317 u122 122),(R (R Z2487 u108 108) u128 128),Z4010,(R Z1317 u122 122)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1533,(R u120 Z2835 120),Z4117⟩,⟨(R u71 Z729 71),(R Z1900 u69 69),(R (R Z3259 u125 125) u128 128),(R u71 Z729 71)⟩,⟨(R u6 Z1071 6),Z2317,Z3908,(R u6 Z1071 6)⟩,⟨Z1376,Z2579,Z4033,Z1376⟩⟩,⟨⟨Z463,Z1578,(R (R u120 Z2909 120) u128 128),Z4137⟩,⟨(R u65 Z824 65),(R u71 Z1993 71),Z3335,(R u65 Z824 65)⟩,⟨(R u71 Z1142 71),Z2363,Z3946,(R u71 Z1142 71)⟩,⟨Z1405,Z2647,Z4054,Z1405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1414,Z2656,(R Z4065 u100 100)⟩,⟨Z474,Z1589,(R u121 Z2938 121),Z4145⟩,⟨Z840,Z2005,Z3508,Z840⟩,⟨(R u71 Z1153 71),Z2369,(R Z3956 u100 100),(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1468,Z2742,Z4085⟩,⟨Z613,(R u65 Z1684 65),(R (R (R Z3101 u108 108) u122 122) u128 128),Z613⟩,⟨Z907,(R (R Z2169 u108 108) u122 122),Z3776,Z907⟩,⟨(R u121 Z1255 121),(R Z2433 u107 107),Z3986,(R u121 Z1255 121)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1512,(R u120 Z2791 120),(R Z4105 u100 100)⟩,⟨(R u70 Z677 70),(R (R Z1794 u100 100) u107 107),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u70 Z677 70)⟩,⟨Z1032,(R u44 Z2239 44),Z3866,Z1032⟩,⟨(R (R Z1344 u25 25) u59 59),(R u121 Z2525 121),Z4018,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u65 Z396 65),Z1562,Z2847,(R Z4123 u107 107)⟩,⟨Z758,(R u70 Z1941 70),Z3267,Z758⟩,⟨(R u70 Z1095 70),(R Z2328 u125 125),Z3918,(R u70 Z1095 70)⟩,⟨Z1381,(R Z2591 u122 122),(R Z4038 u107 107),Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1418,(R u120 Z2674 120),Z4069⟩,⟨Z506,Z1621,(R (R (R u121 Z2945 121) u122 122) u125 125),Z4152⟩,⟨Z875,(R Z2059 u100 100),Z3564,Z875⟩,⟨Z1163,Z2377,Z3964,Z1163⟩⟩,⟨⟨(R Z189 u100 100),(R Z1479 u125 125),(R Z2751 u125 125),(R Z4090 u100 100)⟩,⟨Z625,Z1707,(R u61 (R u57 Z3110 57) 61),Z625⟩,⟨Z947,(R u44 Z2227 44),Z3784,Z947⟩,⟨Z1269,Z2470,Z3994,Z1269⟩⟩,⟨⟨(R u71 Z308 71),Z1517,Z2796,(R Z4110 u100 100)⟩,⟨(R u71 Z714 71),(R u44 Z1814 44),(R (R Z3210 u122 122) u128 128),(R u71 Z714 71)⟩,⟨Z1039,(R u44 Z2243 44),Z3876,Z1039⟩,⟨Z1369,Z2537,Z4023,Z1369⟩⟩,⟨⟨Z421,Z1569,(R u120 Z2892 120),(R Z4129 u107 107)⟩,⟨Z775,(R u70 Z1949 70),Z3274,Z775⟩,⟨(R u70 Z1102 70),Z2356,Z3926,(R u70 Z1102 70)⟩,⟨Z1386,(R (R Z2616 u49 49) u59 59),Z4045,Z1386⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1422,(R u120 Z2686 120),Z4076⟩,⟨Z527,(R Z1637 u128 128),(R u121 Z3036 121),Z4159⟩,⟨Z884,(R u121 Z2107 121),Z3572,Z884⟩,⟨(R u120 Z1202 120),Z2410,Z3974,(R u120 Z1202 120)⟩⟩,⟨⟨(R u70 Z273 70),Z1485,(R u120 Z2780 120),Z4094⟩,⟨(R u70 Z661 70),Z1736,(R u61 (R u57 Z3117 57) 61),(R u70 Z661 70)⟩,⟨Z973,(R u44 Z2231 44),Z3792,Z973⟩,⟨Z1296,(R (R Z2484 u108 108) u128 128),Z4002,Z1296⟩⟩,⟨⟨(R u71 Z312 71),Z1526,Z2817,Z4114⟩,⟨(R u71 Z723 71),Z1889,Z3256,(R u71 Z723 71)⟩,⟨Z1048,Z2309,Z3902,Z1048⟩,⟨Z1373,(R (R Z2565 u49 49) u58 58),Z4030,Z1373⟩⟩,⟨⟨Z454,Z1573,(R u120 Z2904 120),Z4133⟩,⟨Z787,(R u7 Z1977 7),Z3283,Z787⟩,⟨(R u7 Z1129 7),Z2360,Z3936,(R u7 Z1129 7)⟩,⟨Z1390,Z2643,Z4050,Z1390⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1457,Z2700,Z4081⟩,⟨(R Z577 u108 108),(R u65 Z1673 65),(R (R Z3074 u58 58) u59 59),Z4166⟩,⟨Z894,(R (R Z2164 u108 108) u122 122),Z3598,Z894⟩,⟨(R u121 Z1246 121),Z2418,Z3978,(R u121 Z1246 121)⟩⟩,⟨⟨(R u70 Z277 70),Z1508,Z2784,Z4101⟩,⟨(R u70 Z670 70),Z1744,(R u61 (R u57 Z3124 57) 61),(R u70 Z670 70)⟩,⟨Z1000,(R u44 Z2235 44),Z3860,Z1000⟩,⟨(R Z1318 u122 122),(R u121 Z2516 121),Z4011,(R Z1318 u122 122)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1534,(R u120 Z2836 120),Z4118⟩,⟨(R u71 Z730 71),(R Z1901 u69 69),(R (R Z3260 u125 125) u128 128),(R u71 Z730 71)⟩,⟨(R u70 Z1086 70),(R Z2323 u125 125),Z3910,(R u70 Z1086 70)⟩,⟨Z1377,Z2580,Z4034,Z1377⟩⟩,⟨⟨Z466,Z1579,(R (R u120 Z2910 120) u128 128),Z4138⟩,⟨(R u65 Z828 65),(R u71 Z1994 71),Z3339,(R u65 Z828 65)⟩,⟨(R u71 Z1144 71),Z2365,Z3948,(R u71 Z1144 71)⟩,⟨Z1407,Z2649,Z4060,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1415,Z2657,Z4066⟩,⟨Z484,Z1610,(R u121 Z2942 121),Z4146⟩,⟨Z845,(R u120 Z2040 120),Z3512,Z845⟩,⟨(R u71 Z1155 71),Z2371,Z3958,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1476 u125 125),(R Z2747 u125 125),Z4087⟩,⟨Z616,(R u65 Z1685 65),(R (R Z3102 u108 108) u122 122),Z616⟩,⟨Z925,(R u44 Z2224 44),Z3778,Z925⟩,⟨(R u121 Z1260 121),(R Z2434 u107 107),Z3988,(R u121 Z1260 121)⟩⟩,⟨⟨(R u71 Z301 71),Z1513,(R u120 Z2792 120),(R Z4106 u100 100)⟩,⟨(R u70 Z679 70),(R (R Z1796 u100 100) u107 107),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 Z679 70)⟩,⟨Z1034,(R u44 Z2240 44),Z3873,Z1034⟩,⟨(R (R Z1345 u25 25) u59 59),(R u121 Z2529 121),(R Z4020 u100 100),(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u65 Z399 65),Z1563,Z2858,(R Z4124 u107 107)⟩,⟨Z769,(R u70 Z1944 70),Z3268,Z769⟩,⟨(R u70 Z1097 70),Z2329,(R Z3920 u107 107),(R u70 Z1097 70)⟩,⟨Z1382,(R Z2592 u122 122),Z4039,Z1382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1419,(R u120 Z2678 120),Z4070⟩,⟨(R Z522 u107 107),Z1624,(R u121 Z3026 121),Z4155⟩,⟨Z878,(R u121 Z2096 121),Z3566,Z878⟩,⟨(R u120 Z1193 120),Z2379,Z3966,(R u120 Z1193 120)⟩⟩,⟨⟨(R Z190 u100 100),(R Z1480 u125 125),(R Z2752 u125 125),Z4091⟩,⟨(R Z627 u69 69),Z1724,(R u61 (R u57 Z3111 57) 61),(R Z627 u69 69)⟩,⟨Z948,(R u44 Z2228 44),Z3786,Z948⟩,⟨(R (R Z1291 u25 25) u58 58),Z2476,(R Z3996 u107 107),(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u71 Z309 71),Z1522,Z2797,(R Z4111 u100 100)⟩,⟨(R u71 Z717 71),Z1880,Z3211,(R u71 Z717 71)⟩,⟨Z1041,Z2303,Z3881,Z1041⟩,⟨Z1370,Z2541,Z4024,Z1370⟩⟩,⟨⟨Z437,Z1570,(R u120 Z2897 120),(R Z4130 u107 107)⟩,⟨Z781,(R u70 Z1950 70),Z3276,Z781⟩,⟨(R u70 Z1103 70),Z2357,Z3928,(R u70 Z1103 70)⟩,⟨Z1387,(R (R Z2618 u49 49) u59 59),Z4046,Z1387⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1423,Z2688,(R Z4078 u100 100)⟩,⟨(R u44 Z534 44),(R Z1638 u128 128),(R u121 Z3038 121),Z4160⟩,⟨Z886,(R u121 Z2109 121),Z3574,Z886⟩,⟨(R u120 Z1204 120),Z2411,Z3975,(R u120 Z1204 120)⟩⟩,⟨⟨(R u70 Z274 70),Z1488,(R u120 Z2781 120),Z4095⟩,⟨(R u70 Z664 70),(R Z1741 u100 100),(R u61 (R u57 Z3118 57) 61),(R u70 Z664 70)⟩,⟨Z975,(R u44 Z2232 44),Z3830,Z975⟩,⟨Z1306,(R Z2485 u128 128),Z4004,Z1306⟩⟩,⟨⟨(R u71 Z313 71),Z1528,(R u120 Z2833 120),Z4115⟩,⟨(R u71 Z726 71),Z1892,Z3257,(R u71 Z726 71)⟩,⟨(R Z1051 u69 69),Z2311,Z3904,(R Z1051 u69 69)⟩,⟨Z1374,Z2570,Z4031,Z1374⟩⟩,⟨⟨Z457,Z1575,(R (R u120 Z2906 120) u128 128),Z4134⟩,⟨Z789,(R u71 Z1988 71),Z3331,Z789⟩,⟨(R u7 Z1130 7),Z2361,Z3938,(R u7 Z1130 7)⟩,⟨Z1393,Z2645,Z4052,Z1393⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1460,Z2729,Z4082⟩,⟨(R Z578 u108 108),(R u65 Z1675 65),Z3087,Z4167⟩,⟨Z895,(R (R Z2166 u108 108) u122 122),Z3616,Z895⟩,⟨(R u121 Z1249 121),Z2422,Z3980,(R u121 Z1249 121)⟩⟩,⟨⟨(R u70 Z278 70),Z1509,Z2787,(R Z4102 u100 100)⟩,⟨(R u70 Z673 70),(R Z1745 u100 100),Z3158,(R u70 Z673 70)⟩,⟨Z1001,(R u44 Z2236 44),Z3861,Z1001⟩,⟨(R Z1319 u122 122),(R u121 Z2519 121),Z4012,(R Z1319 u122 122)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1535,(R u120 Z2837 120),Z4120⟩,⟨(R u71 Z732 71),(R u70 Z1935 70),(R (R Z3261 u125 125) u128 128),(R u71 Z732 71)⟩,⟨(R u70 Z1089 70),(R Z2325 u125 125),Z3912,(R u70 Z1089 70)⟩,⟨Z1378,Z2583,Z4035,Z1378⟩⟩,⟨⟨Z468,Z1581,(R (R u120 Z2911 120) u128 128),Z4139⟩,⟨(R u65 Z830 65),(R u71 Z1999 71),Z3341,(R u65 Z830 65)⟩,⟨(R u71 Z1146 71),Z2366,Z3950,(R u71 Z1146 71)⟩,⟨Z1408,Z2650,Z4061,Z1408⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
