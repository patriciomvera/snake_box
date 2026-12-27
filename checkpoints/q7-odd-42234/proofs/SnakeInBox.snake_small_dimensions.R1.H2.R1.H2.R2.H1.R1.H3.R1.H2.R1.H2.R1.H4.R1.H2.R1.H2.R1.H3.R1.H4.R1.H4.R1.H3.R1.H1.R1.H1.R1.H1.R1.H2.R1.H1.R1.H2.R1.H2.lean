import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2437917 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (lf 8560118009301034107016) (lf 46734143692867) (lf 7181475939)) (node (node (lf 99516339658901) (lf 128657088397396) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 58829979639883) (lf 495455339819909162)) (node (lf 6241361941) (lf 35737953542185) (lf 62127843418185) (lf 1974385)) (node (lf 11208532131) (lf 139100906021021) (lf 414381199000682522) (lf 3293453))) (node (node (node (lf 13423149193) (lf 131951596797976) (lf 13423149193) (lf 13423149193)) (lf 837765199746654370) (lf 125907840311491) (lf 486445941139210276)) (node (node (lf 87421443301523) (lf 138554572243056) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607913) (lf 1053962173398212802) (lf 68726792478821)) (node (lf 6375596059) (lf 101716906541208) (lf 1080987069898670284) (lf 141303419314353)) (node (lf 99517145063587) (lf 4362592287) (lf 68725718605853) (lf 3178785))) (node (node (node (lf 1204243) (lf 119858847760436) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 113812943986883) (lf 1630375)) (node (lf 119309428072601) (lf 29140480991253) (lf 15906513101) (lf 132507057873101)) (node (lf 35736342749209) (lf 855787295844155546) (lf 50583239802900) (lf 8389361724)) (node (lf 1324083581899038754) (lf 106115691421881) (lf 6510338079) (lf 3178801))) (node (node (node (lf 46730922074131) (lf 109964048269376) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 110514274869385) (lf 15638241449)) (node (lf 120407060603027) (lf 4228276247) (lf 14027448519) (lf 8855504637150434525356)) (node (lf 123705863938201) (lf 68723839311917) (lf 123709622493385) (lf 3162371)) (node (lf 101716168335525) (lf 9445602263833815416992) (lf 53332622835744) (lf 3162443)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (lf 58827831861283) (lf 55531042021443) (lf 7181459491)) (node (node (lf 810733705035423890) (lf 1785946) (lf 810733705035423890) (lf 810733705035423890)) (lf 62126769446953) (lf 120410416455883) (lf 131407546245291)) (node (lf 12684861595) (lf 3825639465) (lf 12396716465226540220488) (lf 508967238281003056)) (node (lf 1351717) (lf 139101174472877) (lf 122060489179290) (lf 3244303))) (node (node (node (lf 147339658756124) (lf 102265856147496) (lf 147339658756124) (lf 147339658756124)) (lf 3288703019) (lf 125908377215173) (lf 130307497435301)) (node (lf 13745439023113) (lf 434227) (lf 6241755211) (lf 68726792478765)) (node (lf 10805829787) (lf 34638710399003) (lf 5704933395) (lf 8892402629997261095088)) (node (lf 125906229436579) (lf 106115691405487) (lf 68725987057741) (lf 3178789))) (node (node (node (lf 5570207763) (lf 131953475846196) (lf 5570207763) (lf 5570207763)) (lf 15906250925) (lf 113263121064130) (lf 62129454227529)) (node (lf 7969822190145161576584) (lf 270246767524986900) (lf 5436465227) (lf 130307900350637)) (node (lf 53328528777241) (lf 35738222026805) (lf 14497259716) (lf 17181941996)) (node (lf 11745419427) (lf 141300197744825) (lf 123710025195727) (lf 3277117))) (node (node (node (lf 46731190542357) (lf 128655746220096) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 128107132035269) (lf 132506789388489)) (node (lf 120409073901723) (lf 34088618868758) (lf 14966972619) (lf 1957999)) (node (lf 1008894837821505688) (lf 95507501207548606221221916) (lf 123159866671304) (lf 3227907)) (node (lf 101716705222821) (lf 5570601027) (lf 141302345490641) (lf 3211601)))) (node (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 129204361732267) (lf 55531042086981) (lf 59930162520133)) (node (node (lf 1677910035) (lf 1835104) (lf 1677910035) (lf 1677910035)) (lf 106114751783085) (lf 129207314784459) (lf 130857723322538)) (node (lf 846764701413228692) (lf 4362543129) (lf 132505178595529) (lf 141303419363565)) (node (lf 29140078370853) (lf 7084401006900703232156) (lf 53332555817045) (lf 3178773))) (node (node (node (lf 13691617436) (lf 125355600674856) (lf 13691617436) (lf 13691617436)) (lf 3288703013) (lf 1026937276696404162) (lf 127558718357668)) (node (lf 252219172996694024) (lf 483379) (lf 6241755205) (lf 68727060930637)) (node (lf 12819095707) (lf 270248416591036442) (lf 6107586627) (lf 811091)) (node (lf 125906229502117) (lf 105565935485086) (lf 105180088500219139439820828) (lf 3162407))) (node (node (node (lf 5570256915) (lf 116560715481146) (lf 5570256915) (lf 5570256915)) (lf 8707709976289488486564) (lf 44535120453641) (lf 57731139051561)) (node (lf 50031738707987) (lf 103916265447589) (lf 5302214727) (lf 132507057823949)) (node (lf 10625756950164884652056) (lf 33539064504365) (lf 14295793812) (lf 141304224686305)) (node (lf 22542605918217) (lf 141300197728417) (lf 123160269275294) (lf 3350935))) (node (node (node (lf 10182981046451145187346) (lf 125357748158536) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819226795) (lf 8560262142083443769540) (lf 1080992018976014504)) (node (lf 981886983952621714) (lf 3825639449) (lf 16040845519) (lf 16175194347)) (node (lf 2885984291) (lf 106115557187765) (lf 1794139) (lf 3350935)) (node (lf 128105521160357) (lf 6644359235) (lf 123709622460577) (lf 3342685)))) (node (node (node (node (lf 145140367032329) (lf 116558433779736) (lf 145140367032329) (lf 145140367032329)) (lf 102816082649251) (lf 112713432342723) (lf 486445941139456068)) (node (node (lf 204823) (lf 1867876) (lf 204823) (lf 204823)) (lf 132504104607919) (lf 129207314768067) (lf 62129722712165)) (node (lf 4228128799) (lf 101716973658265) (lf 132506252353741) (lf 132507057856689)) (node (lf 10773132750418941878306) (lf 4362592315) (lf 51133398294605) (lf 3162395))) (node (node (node (lf 1433759) (lf 1376296) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 4899528771) (lf 1908903)) (node (lf 119307817394325) (lf 3959840787) (lf 14027432139) (lf 110016382146554406048989228)) (node (lf 14966841503) (lf 103916399583387) (lf 51132995624981) (lf 2072701)) (node (lf 1026919682631073957) (lf 292768064666533936) (lf 6510338139) (lf 3162411))) (node (node (node (lf 10403111059) (lf 128655343566906) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 468418346611163144) (lf 7047028777)) (node (lf 87421711769747) (lf 103366442524820) (lf 7449731143) (lf 139104127590605)) (node (lf 106113677910169) (lf 68723570860061) (lf 6308905030) (lf 141304157569248)) (node (lf 3837174991453258285064) (lf 9445602264933595545776) (lf 53332690051105) (lf 3342661))) (node (node (node (lf 117108257235091) (lf 1638472) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 8560262142083443769480) (lf 61030076801099)) (node (lf 2214830101) (lf 532537) (lf 53331750412361) (lf 16175194287)) (node (lf 3422871587) (lf 103916399665325) (lf 51133398278171) (lf 3178765)) (node (lf 8560118009301034123428) (lf 13624713411) (lf 1153045214564909216) (lf 3318163))))) (node (node (node (node (node (lf 548883) (lf 3162479) (lf 548883) (lf 548883)) (lf 1400875) (lf 55530236715075) (lf 6778806339)) (node (node (lf 117108525703317) (lf 131955623329876) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605737) (lf 58829979607107) (lf 486447590205374506)) (node (lf 6241624093) (lf 35737953542169) (lf 62128917192781) (lf 62129856946257)) (node (lf 11476967587) (lf 106115557138605) (lf 423388398255423514) (lf 3326221))) (node (node (node (lf 368669) (lf 138548666662936) (lf 368669) (lf 368669)) (lf 1053937981860438178) (lf 125908377182403) (lf 130307766132933)) (node (node (lf 10604445847) (lf 1966192) (lf 10604445847) (lf 10604445847)) (lf 864788446912544936) (lf 1679437) (lf 59930565189709)) (node (lf 4228112407) (lf 105565532782744) (lf 696403) (lf 141303419117745)) (node (lf 125905424130211) (lf 4228341807) (lf 53332555767885) (lf 3211553))) (node (node (node (lf 1543675923) (lf 123157382692916) (lf 1543675923) (lf 1543675923)) (lf 15906218155) (lf 13490512067) (lf 130857454583974)) (node (lf 6789122479188201341064) (lf 33538930286629) (lf 15906480325) (lf 132507057873069)) (node (lf 53328528793625) (lf 103366643761306) (lf 46734747664404) (lf 68726725247036)) (node (lf 96218610196643) (lf 141300197744829) (lf 6376087631) (lf 3211569))) (node (node (node (lf 29139004465171) (lf 116561118134336) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 119311039013063) (lf 16175145161)) (node (lf 120409073885339) (lf 34088618967078) (lf 14966989007) (lf 9298240007368015970476)) (node (lf 123708011454621) (lf 68723839311901) (lf 123709622493337) (lf 3187075)) (node (lf 92919941079177) (lf 1597507) (lf 53332488618016) (lf 3244363)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 10994520702001000833058) (lf 46734412161093) (lf 13060772240729089523746)) (node (node (lf 954848893111279762) (lf 125359358771296) (lf 954848893111279762) (lf 954848893111279762)) (lf 11215908654132681343016) (lf 129206509478091) (lf 130307900137643)) (node (lf 10805813397) (lf 3825639449) (lf 114912858317001) (lf 508967238280806448)) (node (lf 29139809902627) (lf 139101174472861) (lf 14899962010) (lf 3260687))) (node (node (node (lf 1417373) (lf 105564391079976) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 125908377247941) (lf 129757943210180)) (node (lf 18143619751945) (lf 3959857203) (lf 5436448837) (lf 68727060930661)) (node (lf 12819112095) (lf 33539064487963) (lf 745555) (lf 9445818464107209818288)) (node (lf 99517413531813) (lf 106115691405471) (lf 68725987057693) (lf 3227941))) (node (node (node (lf 1812127763) (lf 138550545711156) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 1646665) (lf 62129454227497)) (node (lf 7969822190145161560200) (lf 252230719546621972) (lf 5436465223) (lf 139104127639757)) (node (lf 53330676293661) (lf 35738222026797) (lf 118761551593620) (lf 17181941948)) (node (lf 95668787273890) (lf 141300197744817) (lf 123710025195679) (lf 3309885))) (node (node (node (lf 46732801155093) (lf 131954281152576) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 114912455598217) (lf 132506789388457)) (node (lf 120409073868947) (lf 1515577) (lf 16040714443) (lf 62129856929871)) (node (lf 1008911880453079192) (lf 95509714830349899919622172) (lf 123159866671256) (lf 3260675)) (node (lf 97318121808009) (lf 6644342851) (lf 123710025113761) (lf 3342673)))) (node (node (node (node (lf 40134926082057) (lf 98966247473176) (lf 40134926082057) (lf 40134926082057)) (lf 102815948431523) (lf 11953868503918762827842) (lf 59930162520101)) (node (node (lf 1677910035) (lf 128658162139236) (lf 1677910035) (lf 1677910035)) (lf 132503030849709) (lf 120410416439491) (lf 129758144315562)) (node (lf 1302559) (lf 3825541145) (lf 132506252353743) (lf 141303419363561)) (node (lf 55528357437477) (lf 9298023808194401632412) (lf 53332555817037) (lf 3195157))) (node (node (node (lf 385055) (lf 128654135607336) (lf 385055) (lf 385055)) (lf 4094042157) (lf 1026937276964839618) (lf 129757741613220)) (node (lf 252219172996677640) (lf 417827) (lf 7315497029) (lf 68727060930605)) (node (lf 14966579355) (lf 279255615845777434) (lf 6107586579) (lf 811059)) (node (lf 810742502202319010) (lf 105015844126878) (lf 105181121531399715726917660) (lf 3211559))) (node (node (node (lf 3025491222364862709779) (lf 119859250413626) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1433647) (lf 44535120437257) (lf 7584161865)) (node (lf 10404224882845128286226) (lf 101716973625493) (lf 6375989323) (lf 132507057823917)) (node (lf 10625756967207516225564) (lf 33539064504349) (lf 118761551593620) (lf 141304224686273)) (node (lf 26940786663433) (lf 106115288670369) (lf 122610177917086) (lf 3178821))) (node (node (node (lf 10182981059645553156114) (lf 128656283091016) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16040452267) (lf 7969930299079227113608) (lf 1925227)) (node (lf 1286173) (lf 466997) (lf 8781650092566125297862) (lf 132507192090831)) (node (lf 3422855203) (lf 106115557187757) (lf 52233044189267) (lf 3178761)) (node (lf 128104447385737) (lf 6644392003) (lf 141302345441441) (lf 3162463)))) (node (node (node (node (lf 110512261243017) (lf 123155503644696) (lf 110512261243017) (lf 110512261243017)) (lf 129204361715875) (lf 117111478853827) (lf 486445941139456036)) (node (node (lf 2080563219) (lf 131957099724906) (lf 2080563219) (lf 2080563219)) (lf 106114751766697) (lf 981897982156300482) (lf 68727060930667)) (node (lf 6375612447) (lf 106115288604825) (lf 132506252353737) (lf 141303419347153)) (node (lf 10773348923201055662114) (lf 35738356244527) (lf 68725718605909) (lf 3195163))) (node (node (node (lf 1695903) (lf 102266661453876) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 5302198343) (lf 1958087)) (node (lf 101715094446217) (lf 1482805) (lf 13758980293) (lf 110016824881924623630434348)) (node (lf 8191210140627843104918) (lf 105015911211163) (lf 46734814781461) (lf 68726792364093)) (node (lf 1368103) (lf 292768064666533920) (lf 53332690034767) (lf 3195179))) (node (node (node (lf 84672462880915) (lf 131953878499386) (lf 84672462880915) (lf 84672462880915)) (lf 7449485359) (lf 468418346611146760) (lf 13282160193960214593576)) (node (lf 102815008792731) (lf 101167217803412) (lf 7449862223) (lf 139104127590573)) (node (lf 123705863954585) (lf 35738221977645) (lf 6308904982) (lf 141304157569216)) (node (lf 3837174995301750325256) (lf 9445602264933595545760) (lf 53332689952801) (lf 3162439))) (node (node (node (lf 99516339626131) (lf 119860995244116) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 8560262142083443753096) (lf 58830516477995)) (node (lf 4093911069) (lf 3825541145) (lf 62127843434569) (lf 16040943823)) (node (lf 6644097059) (lf 103916399665309) (lf 423388948615282762) (lf 3195149)) (node (lf 8560081976655523119240) (lf 13624729795) (lf 1153045214564843680) (lf 3342687))))) (node (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (lf 58827831877675) (lf 46734412128323) (lf 6778806307)) (node (node (lf 117110136316053) (lf 138552693194836) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 12175256455500821782594) (lf 495454789460115498)) (node (lf 10805813403) (lf 4362543157) (lf 62128917192777) (lf 62129722499121)) (node (lf 11476983971) (lf 106115557138589) (lf 122610245001371) (lf 3162383))) (node (node (node (lf 630813) (lf 1245208) (lf 630813) (lf 630813)) (lf 1053944578930204834) (lf 117111747322053) (lf 130307766132901)) (node (node (lf 10604437650) (lf 2064508) (lf 10604437650) (lf 10604437650)) (lf 1080961229026328744) (lf 5436448843) (lf 59930565189677)) (node (lf 6375596055) (lf 1531963) (lf 6107603027) (lf 9445818464107210014928)) (node (lf 99517413499043) (lf 4228341791) (lf 68725987057749) (lf 3244321))) (node (node (node (lf 1812111379) (lf 125356405981236) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 13893181639) (lf 1908841)) (node (lf 7969714099905612644488) (lf 33538661720085) (lf 1062963875027697860) (lf 139104127639781)) (node (lf 53330676293663) (lf 104466155389082) (lf 50583239688212) (lf 68726725247036)) (node (lf 11342766243) (lf 106115691389105) (lf 6376087583) (lf 3244337))) (node (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 114912455614601) (lf 16175145129)) (node (lf 102815008776339) (lf 34088618967062) (lf 16040730831) (lf 9298226494919463764140)) (node (lf 123708011454617) (lf 68723570810925) (lf 119311307448473) (lf 3195139)) (node (lf 101716705222823) (lf 4765294659) (lf 123710025179345) (lf 3342667)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 55530505183301) (lf 1876069)) (node (node (lf 954862087519248530) (lf 128657893703776) (lf 954862087519248530) (lf 954862087519248530)) (lf 11216124826914795126824) (lf 120410282221763) (lf 131407411765419)) (node (lf 12684894365) (lf 35737953443865) (lf 132505178595533) (lf 508967238012370992)) (node (lf 55528088969251) (lf 139100905971885) (lf 14698496154) (lf 3293455))) (node (node (node (lf 1679517) (lf 109962437656616) (lf 1679517) (lf 1679517)) (lf 4094009387) (lf 954875284611965122) (lf 129757943210148)) (node (lf 252219172996694036) (lf 3557187619) (lf 6241787981) (lf 62129722662989)) (node (lf 14966595743) (lf 279256166205636650) (lf 680003) (lf 9445818464106941382832)) (node (lf 125905692598437) (lf 105565935583406) (lf 68725718556749) (lf 3309861))) (node (node (node (lf 3422740499) (lf 1474612) (lf 3422740499) (lf 3422740499)) (lf 15906218149) (lf 44535120453701) (lf 7047258185)) (node (lf 1269787) (lf 270245118056103956) (lf 6376005711) (lf 139104127639725)) (node (lf 53330676293657) (lf 35738222026781) (lf 14497259668) (lf 16980476092)) (node (lf 1384489) (lf 141300197728441) (lf 123160269373646) (lf 3162431))) (node (node (node (lf 46732801187861) (lf 138551351017536) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 128107668906181) (lf 128108474212521)) (node (lf 837756402579759250) (lf 4362543157) (lf 14966972615) (lf 62129856929839)) (node (lf 1335331) (lf 95509714816837451367415836) (lf 119311240331416) (lf 3293443)) (node (lf 128104984289445) (lf 5033746499) (lf 141302345490593) (lf 3195229)))) (node (node (node (node (lf 145138219417609) (lf 102264782405656) (lf 145138219417609) (lf 145138219417609)) (lf 129204227498147) (lf 11953940561512800755778) (lf 55531981545509)) (node (node (lf 2080579607) (lf 131956697071716) (lf 2080579607) (lf 2080579607)) (lf 106114751783081) (lf 129206509461699) (lf 130857655943338)) (node (lf 2214846491) (lf 106115288703145) (lf 123709085556937) (lf 141303419363537)) (node (lf 55528894308389) (lf 9298023808193998979228) (lf 68725987057755) (lf 3227925))) (node (node (node (lf 647199) (lf 131952670539816) (lf 647199) (lf 647199)) (lf 7315267629) (lf 1026937276964864197) (lf 1958121)) (node (lf 119307280507029) (lf 417811) (lf 7315628109) (lf 68726792429645)) (node (lf 12819095703) (lf 105016045559979) (lf 1744981) (lf 679987)) (node (lf 1026915284316102818) (lf 1581121) (lf 105181121517887267174711324) (lf 3227943))) (node (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 468418346611163204) (lf 7584161833)) (node (lf 10404368998033204142098) (lf 103915996881045) (lf 7449731147) (lf 139104396091597)) (node (lf 106113677910173) (lf 68723570860085) (lf 5570617367) (lf 141304224555201)) (node (lf 26940786647049) (lf 141300197695665) (lf 1843297) (lf 3227973))) (node (node (node (lf 86321931657363) (lf 131954818023496) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 8560226109437932765320) (lf 59930565173323)) (node (lf 1946378261) (lf 4362543145) (lf 1712209) (lf 132507192090799)) (node (lf 6644080675) (lf 106115557187741) (lf 52233044189259) (lf 3211529)) (node (lf 128104984289417) (lf 3615931174303144902723) (lf 1153045214564909264) (lf 3211615)))) (node (node (node (node (lf 11275534473) (lf 125354526933016) (lf 11275534473) (lf 11275534473)) (lf 129205167055019) (lf 125907571876035) (lf 468429893160960036)) (node (node (lf 188435) (lf 138554169589866) (lf 188435) (lf 188435)) (lf 132503030833321) (lf 1053955576194228418) (lf 62129722712141)) (node (lf 2080595991) (lf 105565532881064) (lf 1008921229322191048) (lf 141303419347121)) (node (lf 10773348927599370608674) (lf 35738356244511) (lf 51133398294557) (lf 3244315))) (node (node (node (lf 1695919) (lf 105565196386356) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 5302181955) (lf 1958055)) (node (lf 119307280490633) (lf 33538661834789) (lf 15906480331) (lf 132507057873125)) (node (lf 1318945) (lf 104466222637226) (lf 51132995510293) (lf 8389492828)) (node (lf 2751782947) (lf 292768064398032928) (lf 53332690034719) (lf 3244331))) (node (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 114912455614661) (lf 16175145189)) (node (lf 120407194837147) (lf 103366241058964) (lf 4058707078566841499718) (lf 9298240007368016167116)) (node (lf 123708011454623) (lf 35738221977629) (lf 5503500310) (lf 141304157438144)) (node (lf 3837174995301750308872) (lf 9445602264933595480224) (lf 53332622934096) (lf 3227975))) (node (node (node (lf 117108525670547) (lf 123159530176596) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 1663051) (lf 495455339820105802)) (node (lf 6241394717) (lf 466985) (lf 62128917192783) (lf 16040943791)) (node (lf 6644129827) (lf 139100906021045) (lf 3468402267056396386330) (lf 3244301)) (node (lf 8560118005452542083208) (lf 111063963566275) (lf 9445746397715736690848) (lf 3309923))))) (node (node (node (node (node (lf 141841429446674) (lf 3309935) (lf 141841429446674) (lf 141841429446674)) (lf 58827831894059) (lf 55530505150531) (lf 7181459523)) (node (node (lf 117110136348821) (lf 1736788) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446957) (lf 12175328513094859710530) (lf 131407546245323)) (node (lf 10537361557) (lf 31339638497305) (lf 12396644407632502292552) (lf 508967238281003088)) (node (lf 93469629776035) (lf 139101174472885) (lf 14899962058) (lf 3211535))) (node (node (node (lf 630829) (lf 98967321215016) (lf 630829) (lf 630829)) (lf 1417261) (lf 125907840344261) (lf 128108474179749)) (node (lf 1253401) (lf 1080969475564863656) (lf 5167996997) (lf 68726792478797)) (node (lf 6375858207) (lf 34638710399019) (lf 5704933443) (lf 9445818464107210014896)) (node (lf 125905692565667) (lf 11732417495893935505438) (lf 53332555767837) (lf 3277089))) (node (node (node (lf 3422724115) (lf 128654940913716) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 13893165251) (lf 7584161893)) (node (lf 7969822190145161576596) (lf 270246767524986916) (lf 1695823) (lf 130307900350669)) (node (lf 35736342732825) (lf 1548349) (lf 119311307415701) (lf 141304224653501)) (node (lf 11745435815) (lf 106115691389089) (lf 12913153249393756454942) (lf 3309873))) (node (node (node (lf 29139004497941) (lf 125357211287616) (lf 29139004497941) (lf 29139004497941)) (lf 4058562945784431853606) (lf 119311039013061) (lf 15638012073)) (node (lf 120407194820755) (lf 30789681332246) (lf 13893198023) (lf 9298240007367613317292)) (node (lf 864779649745649816) (lf 68723570810909) (lf 123709622395033) (lf 3219847)) (node (lf 97318121824393) (lf 5033730115) (lf 141302345490649) (lf 3178833)))) (node (node (node (node (lf 13020446866) (lf 3219847) (lf 13020446866) (lf 13020446866)) (lf 102816082665643) (lf 55531042054213) (lf 57731139264549)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 11216124835161333678124) (lf 129206375243971) (lf 130857723322570)) (node (lf 12684861589) (lf 4362543145) (lf 123709085573321) (lf 508966138500743216)) (node (lf 55528894275619) (lf 139100905971869) (lf 122060489179290) (lf 3326223))) (node (node (node (lf 1679533) (lf 116559507521576) (lf 1679533) (lf 1679533)) (lf 7315234859) (lf 1026932878649893058) (lf 1062977070777794724)) (node (lf 252215324504653832) (lf 3557187603) (lf 7315529805) (lf 62129722662957)) (node (lf 10671579287) (lf 279256166205636634) (lf 679955) (lf 9445818463007429755056)) (node (lf 125906229469349) (lf 105565935583390) (lf 68725718556701) (lf 3326245))) (node (node (node (lf 5570224147) (lf 105565599039546) (lf 5570224147) (lf 5570224147)) (lf 15906349229) (lf 40136939708425) (lf 7047258153)) (node (lf 50031738724379) (lf 270246767524872212) (lf 7449747535) (lf 139104396091621)) (node (lf 10625612834976808796184) (lf 68723839311931) (lf 118761551593620) (lf 140754468831420)) (node (lf 26940786663461) (lf 141300197728433) (lf 123160269373598) (lf 3277119))) (node (node (node (lf 10182836931263069331474) (lf 1572928) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11745452199) (lf 128107132035209) (lf 132506789159081)) (node (lf 981871590655615122) (lf 3825639465) (lf 16040714439) (lf 1648378493627121710)) (node (lf 2617548835) (lf 95509714830349899516968988) (lf 123159866572952) (lf 3326211)) (node (lf 101716168319113) (lf 5570617411) (lf 141302345441489) (lf 3277149)))) (node (node (node (node (lf 145140366901257) (lf 105563317338136) (lf 145140366901257) (lf 145140366901257)) (lf 129205167038635) (lf 11953940565911115702338) (lf 59930162274341)) (node (node (lf 2080579607) (lf 138553766936676) (lf 2080579607) (lf 2080579607)) (lf 132503030849705) (lf 129207314800843) (lf 1941613)) (node (lf 2214846487) (lf 106115288703129) (lf 132505178579145) (lf 141303419347177)) (node (lf 55528894341157) (lf 1564735) (lf 53332555816989) (lf 3277077))) (node (node (node (lf 148439304618014) (lf 138549740404776) (lf 148439304618014) (lf 148439304618014)) (lf 4094009381) (lf 1630279) (lf 1908935)) (node (lf 101715631349909) (lf 3959840803) (lf 3984911095072614334532) (lf 68726792429613)) (node (lf 14966579351) (lf 105016045559963) (lf 51132995625029) (lf 6577340466)) (node (lf 1026919682631049378) (lf 35738221944865) (lf 1826911) (lf 3309863))) (node (node (node (lf 10403094675) (lf 125356808634426) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 468414498119122952) (lf 62129453998121)) (node (lf 10404369013426501156891) (lf 103366442524836) (lf 6375989319) (lf 139104396091565)) (node (lf 123705863954589) (lf 68723570860077) (lf 6375923735) (lf 141303419248833)) (node (lf 3837174995301750325284) (lf 7121298999747529801888) (lf 53332690051153) (lf 3293509))) (node (node (node (lf 99516071190675) (lf 138551887888456) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 8560262138234951729288) (lf 59930565173291)) (node (lf 6241361947) (lf 4362543129) (lf 53331750412365) (lf 16175194319)) (node (lf 2886000675) (lf 139101174472891) (lf 51133398278219) (lf 3227913)) (node (lf 6789194545579406164104) (lf 13356277955) (lf 1013431976446263456) (lf 3244383)))) (node (node (node (node (lf 13423018121) (lf 128653061865496) (lf 13423018121) (lf 13423018121)) (lf 129205167022243) (lf 117111747289283) (lf 486444291670442020)) (node (node (lf 253975) (lf 1917034) (lf 253975) (lf 253975)) (lf 132504104607917) (lf 1053962173398221003) (lf 62129722712109)) (node (lf 4228112411) (lf 105565532881048) (lf 1080978823360118984) (lf 132507057660081)) (node (lf 95119098552483) (lf 4362592303) (lf 68725718605901) (lf 3277083))) (node (node (node (lf 13825851550) (lf 109963242962996) (lf 13825851550) (lf 13825851550)) (lf 11611234469) (lf 1468216364308684866) (lf 16040648871)) (node (lf 119309428007061) (lf 33538661834773) (lf 14027432133) (lf 139104396091627)) (node (lf 53328528793629) (lf 104466222637210) (lf 50583239802948) (lf 8389492796)) (node (lf 3154452519) (lf 292766964886405152) (lf 6510338127) (lf 3309867))) (node (node (node (lf 29138736029715) (lf 1523770) (lf 29138736029715) (lf 29138736029715)) (lf 4228243499) (lf 119310502125765) (lf 15638241481)) (node (lf 102814874558611) (lf 846777897163456660) (lf 14027448523) (lf 9298240007368016167084)) (node (lf 106113677893785) (lf 68723839311925) (lf 6308806678) (lf 141303352131776)) (node (lf 97318121824421) (lf 9445602264933327044768) (lf 53332622934048) (lf 3342663))) (node (node (node (lf 117110136283283) (lf 125358553464916) (lf 117110136283283) (lf 117110136283283)) (lf 62125695688745) (lf 58829979623499) (lf 495455339820105770)) (node (lf 4093878293) (lf 466969) (lf 53331750395977) (lf 1080995317913600174)) (node (lf 3615787041520735256611) (lf 139100906021037) (lf 423388948615282714) (lf 3260685)) (node (lf 8560118009301034123400) (lf 1613893) (lf 1153045214162190496) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p2437917 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dae402876a8ed3202c3b447ab90161eaa3cac80b0f291dde40587768f73203c3f647b1901e1eea3c9c80f0f251e3640687cc8f1720343dc4783901a1ec2305c7fd0c1500de3c680368eff1e2c01b40298f0600a23bec77d00511dbe3bf8028800f1dbc003476d8eda001a3b5c76b000d1da63b4800692f30c0c4bc4a2f847e28ba508c315142127c625d89f094f31ccc15981990c3529de0a68303077529d600d80c894e717ec2fa81650ad929c627884e30e59139639384e50e5d29be24b86fb0d1d29b603a811094d7006c23c4a6985e22332533c01b019529960d6803094c71a2c2c64a0f941e003a530c73f1109297e363868f097618aa52ec6c50e99296e099833e94b31b0436180308f0b1e1401b4a5789161a3a52ac2430445294e22c845b07ca105a528c5ab149f0d9c3a04a4d84ca098c171406780ce0d9c1644a4b85520bcc524c3670e82291e08082c8948b060c19e4a4381ca0cfa3c0c0290ff21e02520c52b0ab128fe398861881cb03940074a3d8d361cfa51dc72709821cb23b2c765000d1f5e3fc87d68f870a2c3b3c0290ece1f0a51cc02908261df43eac80b0fa928de12c825705c528d602e82c89467015c083808c946310dc3214a2f830606da516c01b018528ae22183fc945322ec3a64a27899e1c3a512c1850679288e2ca873c9443109c3174a1f8a2a17da50ec4bd0dc5286e10f833c943306241634a17883a18aa0b4c129020a05a250ac3470e7d21ee295887a94271d5c28d872c942306bc49d4a0f81be0cfa495c4270c551b7e1a2833d0212231a2abc55705cd1b4e369892a8dbb1b7401786de8fb720343ed4a0d8c36188430184129417192c4d34a09805a00ac37043af8b16161c127810911b200c21d6c3af00720eb2503c0990abd28162d5874101f6177a277c44909c213bc3944a0384e6088a500c5bf0bc227fe265855893fb00b4017839093f721641a7886893f30ac41cc82e293ef068c31649f58a4a232a4f9c24707211e16406878493e30fe424e49ef821e247a401c80d100527b615582c693d7103c22a49e98d421cf24f3c2890e1d279614483bc93c70e5c1de49e1829a178a4efc01303b126e618a89b893bb14ac2dc855893b7114c0ee49d98cbe24924ebc5b9136527560d786610c61274e300861a93a3198431547898f1200da4e7c65d0c55273629585b90ab5272e17583d71151272629589a8938f0d543a049c58d561cf24e1c2a9058d270603f82dc937f0c740428322937b0ffc2a749bb832a18724dcc1af040126de34b8618936b01ac16549b38a0a17724d8c195058d26be1a4832e935b10dc2ac49ab8a46156a4d4c0990ab5269e1448708934b148c29f49a38c021a6430d49a1881e150a4cfc64d11e126761a3874c9337148c2a049998562265e2918736932b02644c9c2b105c92646282870e931f021416e498d881a18624c5c52d0ec1262615c8736930f169439e498587fe15424c1c6970e9926062938529118525fe30086a3082218624bec6a10e7d25ee30086990c8e1862227c44f015d25e60a38067015925de00387b30ecb203c3b247878f0e00da4bac0990ab925ce11b8231077d25c6282870692df0aa4172496d80ce0b22486c06b121925ae1a483ba92d30c141558349058d1de63bc802892cf1a6c39e49658a46258e03585408ec719344ae47618ec61d824b0c35f0e81257e03582c892bb103c30c47e1901a1f824adc3f9097610ca4a9c75312a5248e28c892291ff0e2c47f4959898212fc31549578db21d224aac6f90e5925463a486d90db625424a9c7490dae1b544a8c03107161d2a4a7c307002602ca4a6c4eb09be1cb22fec5670bf9252e1c382d892930a641d949478d2e18aa2a9c4290aa525160dd82e292870a240ee4941827a032249fc1af0cd618b249ec1af0cd61af43164903862a240a3f9c80d0fe524ee1b882d68f1f0c5415083d68ee300dc3b8878e92730d5419749378a0a178249ac7350a8524ce28285b70bc124c61be874c925f03ac1a2492d86ee1d2a495c6d1006124a61c382d6924f1a5c39f4925885218aa491c6d10e5d247e36a891e924309d401f491f8dae00c248ec347067d246e21285488f3320343cc491982720ec23cdc80f0f35245e1c3874a922b0a841ef491386fa0cfa488c42b0aa2243e16a8632921b148c2a1490b869e1d02484c41f0a91241e36d8030920b0aa4165490385420f82480c31505ad23fe1c4803091fb10a42a448fb835e0b5a47cc41d001d23de2ca87408f6b202c3da47dd90161f7247ac6cf11e71d443a448f1881e1872477c42b0a8e23b616e88eb870a0e0c01848e98a4a1cda473c6310c5a130c369803091cb18c431684c30859238e10f869491c31bc434a48df83120b7246ec4bd048600c246dc4bd0b19236625e8748916322c400348d7831218ca46ac05d0595234e19f88d18272162a467c0eb0b15233604c82e49197103c29f48c1800e065c46048c9870222ea463c6910d2a093c462c4bd00611e1e3c3877b80521d9e3b3877a8ec31d8400348c3800e23060148761101a1de245fc6470c3522f6121833c91771b34365803091730dc419f48b78d5622d61af873e88831104459c49307f922c601b8765101e1e1a457c787006d22b61fc868e915702142a748a9914e22a417e82f9035e20aa454c2eb05ae229e17982f91079) (q (ReplayFast.packedGroup 6 0x165c5ae4aa58bbe177408b814f0a062a925b3c505136603f42f04b65896a16d25b1c5010d3a1c1a5b0c4290add2d7e1848af30c9e2bc41a3898296bb033c2bf4b5b8026115a5accb4d0b192d5e099858c96ab053c5a9c77f0f4d2d462f084ad0bbd2d3e165818b03aa02bc04987650a5a1cdc1f88558969b041c02b8088969715242a6858b0b0e0174083805701da0fe425d82c900760d1c514849c948f0aac1a98a469693062c1654b478d8a18ca4b6c2ab06a625b2591c06b060e0aac57382cb03162c8a56ac78515a92d0e1848afe95ab1e8456a44f989f210ec22c460b8c162132597c56511f92cb625c851c959b05341dd460b8c162b3454589c6959b20e41778b2d107222442b8860b1686045208ec11d0096035208ac9c706aa0aac164805d159a221c579889914a216a42a8877d08521e541978879165e011408e811500e22d1600980b096872cb4448860b07de20e25a0c123023202c259fc1270b7e22ba1f7c355138e294439f85a906aa221c5798899055627b456682c903161df43c0805d0f2a1efc2a883ff085221e432c8b3f00e22cdc009845707e20fbc39b4b3f808a0124198873704be2ce259ec5b10ede1fba55ccab900e12cee021852f0ab52ce633b820c966f27b45668b358316230a599cacd0ef52cc62118548965f0aac56682c90ede01143cf80d4946b28d42a64b2d8c162c944484b2b881621e2594c2ab15fe0b2403280d4964f13642ac4b258b4a271a590c785164222ba305c60b109929f63a4874b14fa0eba591c785115e2ba459185270a812c8e034806116431de4202876492a3181430187648c17224430588a48a4f149c29487648f630614110460b8f6225443054b1f869229da4a8c839055615c41848aa115fe2b3444c895110de0d244b482c90316019458d8b1f160603541974b1f86122a8444c8951163b0e644374b1b8f3a1e7c3b4876f0b46101258cc5d708a9194620786510a7e1cc44784b1784b6098c0eb4b1587d61cda589c7850f1222bc3bc8ae9080a2c443b44aa1855606543278ae515412c4629480650a81101629384050a7d2c3e29f8b0d87fe18ca584cb0905912c2e207862096130d1c3a54b078e121c1c13f8a92960b08543484b0386922c060a283ba95ff0aac1a98aef80da0b223d8c60b15de22923cdc79b0f620834198804501a92bf635e8af695f71b243194af98026116a57bc65d0c592bbe1928839110e0c243a58749075e0d1c1278af3113225443628aef07212bd635685030e0d2bce0ca89ec95e306543104a7d871623fc46c84c30b1a29f42a845b580521fc42da43af8e960ebc3a44aef8212043c2c6855115db13a44f84a7d80ae29f2575c65f0c612ba62d385a30ef52b9e1848acd85562b32572c2cb0e6214ec30e4ae3831606444c04ae18a4e14a43b044ff8b4613fa56fc6050ed12b76299876895b70b2c02e854c8d771aec014880095b319644384ad78c0e14c439b4ad5829e178a569c59309ff13fc2ee4ad18c6218ac12681b2959f0a241dc4acd86a22aa60c882c6900b1f6c3e9460b900a182c3068a9b1122221c4448aa910992b2e1ff81890c612b263628748956f16442a0467985120c041dc460b900a2294426860d15360aac448883911120c2429587370ab2156c1f88ab7069225a416481890316010c3b68ac50cf2182a563c42910f12b1631686310d2e1b3c21488a310f22b0e32a8ac18512264255bc52b055620e444887370ab20fc42ad853510de2ad43048953114626a404f809d0ec22adc3d08ac2956f001c3b087df0f2210fc4d985970b262adc0c887788cf30fc429586450cba197c4518879087626cc28285970b26178408b86790e0e1c3434f827f0f0d19e630486790dda2b02561c4fd1402177407e814e9583160c3c480d10ed120164028898957f09fc3864805914a2134402888905562af62958736900b18044028838957703444614805900a2ad255cc7950ef92ade15585970b261de41a882cd13da010c1838070956b227c556886e9567180439b4aa985562aa2265c3f1099614fc22684ab15552ac61558736955f18145514aad8e921d2c1c588ba9553164429587370a7e15ec1f584a70ab22aa42688aab882a1f4c3ed843e9553156422685dc954f053c552c76f0f4d2a8e268843f000e1f7a550c2ab0e6e0b2c4f686030c0a01b403283510ec21de454fc5a3153b104429f482785fa0bcc41348058692201254dc8910b72222254cc2b105c52a5e1cc834f07712a5610f86de9527140c27e878695230e641974a8f810e0e1416c481185fe0bf44084a8d8626004c0ee4a8b912216544444a899132193c41c4a8784e609dc0c34a85843e29643484a8394b21a3a540c137014529ee53d8a7f913e1a8444c4a7d826603b253dc89f113229e630086189087210c44d86a1112926c64128891107221e4282801308b1173e01c85d08b9b173c01d85cc90871a6c35588929083020c2a647cd8f9a1cf439f8355108616544204853854a0924407c23d0d2115562aa82e6901b1a3c3f686e68fa3060c3e8480b85b60b6412581b48f9b1f3439e480585560c044d847fd87320bd41dc47f989320ff23f6c68f04861a523e8c23f03651f3642a859510a51eee1548a7880531f4401440078fa2001a3d7c7d10f5d00de3fc80368edb1fe43b6477f900a1dfa3b7c8050edd) (ReplayFast.packedGroup 6 0x18ac3be865f165526c64ce82c8930b0c241558a5d068e23fc16382c9094606240328ae3166e18cc39b83f107fe109c29f8b1910f11e6e1da88a310720aac34b86c5113e1e6c0358065079a148c39b86090c0e1d943b487a30efa140c4a0c5e30236053a1e6c539079a235630487368f37227c45182cb03122db41ff879b0a822b8c2058aeb10f11e6e2eb8ae90e0e136c37685c1115d026e44888390c16026c44382ab06121d4c4378349059201945a18ae712d2062c58d81890d9e0c943a689fd0f36227c1e685df0bba0514587896903160d245a18ae706120aac2928ae3165213dc197839b16251e6e319862d0e2619a4456842c8e07149429f45578c0e1cda1e6c5a3060f14e43be87370c0e1da204dc75f076a228c4488839110e0c1c412860d16862b9c18482ab1356023c5528b710b461e8c3be809b113e1b1452e834711fe0f341638941031221e4213863281371f544d5852305561cdc30386090ed2019404d854316fe1052183c60d16862b9c18482ab00d60c1c165834706922db44378753114619545b789630b4629743be889f0faa1d3439b86970c0e1054282894f0e0e050c37586ed16450d4e41c8309114a182c1a9875310de0d2457988990aae1c0c41285b70ea621bc1a482ab06120b2402e89690316062457386cf0a6a22441928a9b0ae22d2c2c3858b0aa21d342b2847d0976033408483ff10f200c412088d5113e0cbc3cd839b00c62cfc3b284390a5a181c1fa48d58ea621bc463871315891e6e06685c1064a0cbc1cd8b3f0f261e6c0388673008227c401d80ec8e0721bc1a48891073229da2abc8911072229430583530ea621bc2ab834906120aac4128535112225a4164818b00ba2cec2a6856510f215cc03887910ec21a1621c8b8a8ae7052c08085de8aaf0c241a4814d09530e641dd435386a620e4305875f114a12a42ab88911072228c4128309055615cc1a388ff059210ac2bbc05d0aa115ce32a874d0d2e1b6436d8031010615342a8856507fe21e4282845b0e1e074c54c44a990722294254855791320c2415586848953228c1558891107219542b980a7061215242a8805d05960624318865f0add0d4e41c830911461954305875f11220aac254835315e60b1c164889900ba15441ff842910f2141422d845503a2155a2b9c3ff08522df443c43538c161d7c45184a910720c2432a8ae7076a229444882ab064a0d1c1a985730aee2a6c41281270b6e2d2c3a685650d2e21e458385bf0a0a099456a457790720c24155857711321a160ca82cb00ba26145af4577814e15dc54d467b831223522bbc5b710720c2415583251696162c5a68b610aa115ce1a9857310720c2432a8ae7112219ec41285d706a616dc29a88a505560c944448b650b6a2d2c38784b10aca21e422d845503a6155a2b9c83906121954573853511220aac2bb8899032a2d4c16585930ae6017c3be87370c062b7a2bbc5b71072195457385770cf715c454d4577814e22245bc8576895320e41848891055612a457982c91132017433d89b310f210a434288250a9f15942a7468595ce1954184896d0bbe17740a180ab1526098412c81da8cf720e418482ab09520b1c0c58af311320b2457385351122291c34287030b261df43c087950f7e01c429980450e6e0cc42c1825f0cf60832381c8390caa14d44528b650b6a128c25688ff16661c1a342c8390612291c15582c900ba0b1c0c48ae70caa229444880a700be15dc2c98b370a622b5c39b889f07e21b14316865f136115de29a85b5096212b42a88af9158d12a641c830911220aac3818825095226cc43c85650aee23f444c4577832a2b6a254c353068e20e432a8ae70a6a22944488b850952227c52e874d11321a5c0ca8af516be1c1c30d877d0a0a180c3ea841289530c9c1948353055612a434285770e6e19d41d28b0689532d942da84a90d012e16381832906a60d1c41c83090caa2b9c29a889105562ccc44c819505962d4c2c9877d00521e543f28071000614cc39b85830c0213542434b5396ca16d42588af096670994452889114ba227c3758b330b261dec5a7c3a5115d2cce1da85350b6a12b41d28b848e070d4c41c83090caa2b9c44887030bbe26cc2ee814310f22a4c132826104b22c1c0eb86970312065444c84290c651c0e448832706520d4c1a388390612195457388a50a6a0aac5a785930efa2ccc3ea8b5311320654381874d0d2e1c1c2828a0c8e0714d441c889104ca2e44457811916821784009870314192e4626c8a0696a7164c3be87dd14ba227c56b8b530d0a15dc39b86090cea1da4583805f0246014a342c5830e621a125a9c2650dd622bc0918b41002610fc2af4b4f86a60d1c184865515ce229429a82ab16ca16d425884ad16be1784383870f15f222640a1826510f22974214889f0aa21bac02e8b4f115d2ce65a9815082fb05f459c4b8f8a4626b25c6c4bb0b190c1e183895e971714b42ac4b89850a1acc3844b8787e6121a5c2cb550bc12e0e291855897030fc421f4b7f8a0a17845b3814e96670c1c4b68b328cf30d2433c4b7d8a0a2be25bdc34705912de65a6858a96ef139c24e4b5796ae161a5bac6bd0c552dce2d3806d13352dc65748aa49283112c28280210ad225042f04b6f95c614dc28185dc96db15142a185a315c52dae3c5820c96d31974367862c96bb))) (q (q (ReplayFast.packedGroup 6 0xbb44e14cdb868e30c266cc05f05950c36009830d03b9335e3e8833c99ab18d434840898012022233dc67b0aa1334e03582f1059124761cb891c99a30214667c31905b5333650a82dc999708dc11981d69993075422d4cc7830606d21b6c7c906d9331610f8690998702741734cc18aca1532146c399132509661dd83bf04b20a3265fca3f0a7d32f615482e699770d8439f4cb98c0a05bc30d4c5f98be1bba4d1c647134532de0cb8233058d32d6378868e99670c5c5d647d788261f5c3e34a69855229a2658c00b011132be11a823b077d32b6350860112fa32ae30d834703120b5a654c6af0ef1329e10081ff030206da652c6bf0e91235e34b88d6994703f41dd47678ece0a32650c35f193f0aa41644c9d8aee0b2264dc69714293266091855a992f0d8c64ac5af0e81324e2d6840b0a7d324617c82e898870a046214c8f8c2210523fdc7710ff6171a305c3610c153236359873f04661c22593c4db164d322e0d482dc9287195c009830d128532263558c7a990f0d3c39f4c8581160b72266c4cd09b61c1a641c4990b0d257e32a89a6926b0c2c4af806b12692ade2928ab6990308d41dc4c7f8d42186a63ec59b12cd31ee2cd873c92bb16944b346498c92257263cc0eb0b1931de51281ca96930ab45a4494787fe251c39e4c758626004c0574c738192032c02a80a498e302142a64c6f85421c9a636c37d067931ae34c867c8aab1cd42aa4c69843e1a4a630c2db05ae043c6304c6785ae31961bc837b0061318e16d82d70c5a18c408784c318c3093c0184c5f8ee2202262ec21d067a09e43484c5b8e7a1d0435883590ef12b7613c83b300761bfa4aec69912b914c62988adc98b30adc39b4c578e961d241c0891e98ab22ec1c7874a98a7154431482dc98a3146c2b085f4931b1ad44c64c4f8a361d5c2ff4c4d98220acc3b44c4b8052200435c4c498c262e525dacbb50b15311e15482ed05c531160a585a70bbd310e143878697170f945c54c418eea006261fc7370e7a29441f485a90b4a28e261ec4c3085d30ee25e849c987312ec24d4c37821203b261ac23f044130ce08583dc98630bcc4e14c2f86be1d12460c41108122302616c6f10c8530ae2ae84d70ab530a604b855b023602b2556c7551559309e0c9818d118530960c782ad0595308e04c80ac97931bf45e442838506064c0eb4c2186c616843a04c1f8806180c30e4c1d8a261c9260dc5a513493066291855c982f13c43474c15855e1cda609c261182505e60bc816f058d304e12b83b898230ad429487368f8b1ed43e245098bc613342844c0f8802230a606c37d05b9302e204853e9813166c3a04c078a4a166c2a04c058512300e282870c95530d6c5544c0186b60b1c5ffc23107712f36011835d05920efc0808bcd05192ff61ae814b07752fee2d2896097f31eac0cd4bf784f20ec25fac59b12c12fce15482ed0742027c1724b3583222cd25f8c35d15dd25ae176839912d52fbe29585b913512fb635a8af109621cf25f5c04501a52fa62b1854a97cf0d9430547c98ede1f225f2c5ad0e790f0616d83c105b912161f38484878f0f1c2fc4be3813e156a5f0c2b105cd0da63b787c906d12f7e1b8833c96070e745814bdd946e1c325edc3bd01f60ee25ecc4ab095a26925ebcbd5077603f407c899a97ab040c07f899a97a70a04526870897a31d543a54bcf86aa1cfa5e6c5050bc52f2e0cb835b058d2f2610e86908c23184439e4bc78a7a0b2a4e9c64f13a5184639b86110a7d2f160a485e293a706544e94bc38c9e065430d4bc1827204cc1a04bbf95c21ea40cc4bbd8c0618143b047fd85121ff25ddc6bf0d1d2ee6208840911852ede29189a8976b13a42c64bb38d6e0d843a24bb1832e274a5d7c6c90d8e00c25d6c08505b12eae016802b0dc92ea61a382dc871b0e341c78030974f1d241bf8381098600c25d2c51b08f12e8e04c882497430cfc1a2824107292e7e19f824106892e7609485f697370cfc1a1827114a92e660d7862c972f0a2432a870c972b1ccc1634b93825a059a460c18f11812e461b286b70e7d2e1630282ad0e6d2df63bd8b7c96ff0c5c49d4b7d89ae049c4574b7985ca09841734b718a5a10e42ae4b6f80be0abc1644b6d8cda006c23b4b658c4a189c2624af386122bca5afc3ff0a912d4e21589ce969706541654b438a3217fa59fc5250afd2cce3a8874a965705c4115820c9653191c4184b2582ea066a591c6ab0e0d2c6e280870686070c0c4af4b19849e0e42575c64b15d52c361fd84e708912c1e2fc85ff09c6147a575c19513452ba634c8706920f1b64483428f822e054a0ecc1dd03b2095c1474adf88221ab45784adb8d32186256ac40b158f166429f45538ac2154a562c06b0a852a962b088fc954316ac549c3590e81105e20b87d50ef927f6142870e93630d5c305c6b30e7d026e04d884c895315241f7c3f9097610ba1e6c58b022b2d342a8409b9072026c4e3889106122c942ca83ef02290d4e3bb877c813720e4448830906a6221c04d8aa11131026e452889110720d4c184860b01360f343a9886f069225a4254888703121b3c2918b0e8953176425443cd914a0d4c04d8891110e182c1e6875e930b140c25987068f37062458643cd914a20e4451865516862b9c18482ab0f36261444f89b100ca0f3429187370a7e182430383ff0ed2) (ReplayFast.packedGroup 6 0x37141e08dc9066e09d45c6841b001d2e361f78b8c9b8b210c19b8275119f320c467800e9b4f210c19b895b171b1a4c19d858c9087341419b8db707650f0e2c3858b07de20dc6d343c19b6e0cde1e083c30e9a0cdc1bf8381171a00c21e1c27510860f041e184231aea340e075800e878709d44218627078237146818dcb078637246e0800f007e10842c685c906760cdc071803104a20a7c4ae4dcb9a060ec26e2c03d04e209ac4f88c790b1a003c19b80e3084237126e4c03f09d231e21e1c8cf1b82161a1e0c3ad07860f024e0c8eb13810f0668183b3007a27c41d688430c4e163441b83c10cba357e42f8d5f11492576452889f110e228c4ae8890878f0f241e34dc789760fe42164d5f913e228c6af884c9b8b09440184dc380f6016a6d6c89f0d36228a681c03b13e236b24d7c2ab135d210e4218d031ae937061fc800e905320a441d4dbf85e621326ddc3f70891274e35089d29b570c6416c49bb9132227c30089ba9a070cdc3a68d9a9087366c1d683c38e920f0c3a6483780ae36aa244c8430e7d09d62448d05007e20dc13a8db71a0509d631382749b6b06941284d03906e1224682803f04ea0ffc6814db38c8a365a41bc4891a0a00fc1388921106e189c0c348379b6e00e441b80091b6611b42a68dab1ae936ce24489f1001a36cc2174da5908636ec44b4d038312191468148378912003441b8db50c4e09d401f80e9027216244f884911b4909d613a8dbd8432061a6dac83709120ffc4ad8c690b0e04e401f89211b6936ee44e8699114136e644c889f12f6228a6dac2190c8a061c0c48d039132364444f4837891236d4313883713e236dc01f81391b6e340c01f4db784f209c43484837906e36e409c8db69b73162406e8db7807e248413881869b6b0034219895b1b6700b441b4db18eae1caa6d7cc8710dd20de41b8dad827204c42c44837801220da6d5c10701d936a60d081869b4f11b42a64939855624e26d2c65f0859368e34d87089b43220c424890d104112262448d9f807a00ec1d94d9d91fe1d326c9cd9310fd20de076858c891320dc32e8bb5066e1d3424484e918d2366e3228d9987fe365a244c837001a161c2448663085d365e53d88a49377213441c89bb11313626151875d0e552b6e450889d15b6225a41bc8370c4e2ed431c833b030d212e4488c1b110d20de5da833b066e36240068489085e038c01884970e9a0ffc3338d971b32228444e889710962bac41b4d89976a0cdc3a683ff18d236246ccc64514f5365e0d28d8e9b2b1d343a483770ebd364e2d2888a9b23180430e4d8f8c72061a6c6cd2f0e99362e2d288649b13228444e897b112d2116424884712f621126c3c4671b0b12fc2164d8381c6043c1a14d81806212445414d018d221b0452c812f98ca340202cc12f00b202925a7c3a3169d35fe0d7831505bd35f61aa885e96871d5c5a14d7b8d56186a6bcc2a10cca07fa6bbc37d10bd35d65da89f10b1935ce3a587490d8a241c084810f176a16344f885509ae31cac3928269047a19ac1514d6f883211d425c83fc9adb00c44758d429ad706840fe45fd8a3617f26b4c661034623926b3c1ab05bd35963e0828a9577033c55d4acf861e2b3a6b1c95b08e935863cc80d29abf0d5451e4d5d8bce1522599c34910bd1b563a486d51665356e278813904f200fa6acc061184d355e3d5877c9aab04340b34d538f0a1dcc00c4d51806210ac2a449df8626277a6a7c2450549353627084489a97158c2a64d4983520b6a6a3c839109a275444c4d098b9634226a2c6f50f070a5c394425d82de097411587829a87020416c4d4186fa24c416c8081123d34fe2cd85809a7b162c2c380e3092200c23c1c1c10f06066a566c311159934ee17f82f9102d2e4e2ff8b930be933ae2c88cea9a73068c3184d3783420b5a36ac6d5071905de1cc81769a6b086c01f4d33920e1d32698c37506e600c2697c3811a5b0dfc0184d2b8e961d241c089069a5311fc3c34d2785ae26fc16e4c578ea2315a640c23b19012ffe11b8bfe9a4b08ec1b44d238cc61bdc690c4450c8531fe3008c7e9a3f06bc5cc8631098631820bbc2f902ed3476127824d05bd346e040831705b11e4e3c987a29a330e640bb4d1791761a4252dc13914b534560058009086600bc0db4d138a9a15442b0842e9a231a4c34782730441343e138822098ab31543a44d0d89ce0fec24d4d0b801a12541114d09892200c406e858a99cf04bc6734d078bf21c6c2fb4d058272340a4f5c64d13d5340e098858a9a03038c1a14cff8eae31ba3c1c7830f512dae3bc877d0f0a1eac3dd8bd282ef0d3c158890b190e26c454c832f065a12d407b869b0ef2304c0bb8b6a97d716042bd812117d533f6337872e99f704e42fd4cf989be2cb267bc0a1001d33d611e82a28bd717ac0b18a590e5507f60e281fc99e716944f44cf189da2482677c1c9030d33b6158883a99d716e42ee482990ae06544144ce990b61aac42b4ce780b203b2672c4df09721482671c47708f212fc2194c6b80360802265c73109952ec63528bb0989b041c0184b538e663132554c60118d50c061808aa895bf1b445a94aaf8c962b7a551c3ed15452a361f98aae8c931964546422f8c0219220bec22f02f91ec613787b0986b060c61a4ce180f2016a33dc4290cf618c266fc4290aa133760a68c229387)) (q (ReplayFast.packedGroup 6 0x3b432e86271b8e31e42c68b570b0e18e4390874d0672061c00747219bb217d62e4895c866f0cdc2fa446d8eae29ca096c7fd1105030607680c1025a11b42a3872107de10bc6e78c79005e12fc4df800f16ae24c42b786350ba200f46428cb50342333a65acd890ce132161b88cb2937f0304096846d01da151c3908dcf07de2d5c63c893107fe19142e489bf196a365a4dfcc850ce11c86313842b171910b640e88711a9220c2153c873103e3524419412d8182153404382a704ea03b4498842d00fe04b41f783ff001e19146348d96885b021c313842b0cba19846338c65006226fc3ac833d067e08f46e642a78182153403f808718e203b413a82a7085a198c1f7842f1b9e2d5c25f8721001d352604c8c748e431724706803f0e420a645c9442d84ea03b4060854d054e01fc21683ef0ce2373c5ab85c9190b003c0d081c51b7910b62a6807f010e04b6212812c854f01fc043842b025b3194018833d0426003a060c27501da37044988c79025a11b46c38431085a189c016802f190a197433085690ada0a9c2c4875b001e03042fd85c91c19030605c80c11a912a465378a909ba30b7405f82d69b4b1694440412d825a10c407682751b8231e449883ff0cc637440078c691b4a19147078337866e18047044e0f912e21fc4c3888a9ba304b42188433005e00b4076893104ea370463c85891ba2003c1b8833d18f2060c6424dd18cce198c153875b1ba217240078e0d807e072410c89fb8c6a09ea2fac9fb112d162607485cb0b1104b631380ed04ea370463c893115ee197c216802d097e32140968e0d12b904b63138af70eb603b463c85f5025a17246ecc639001e36f66de803e990b0dc45bf8c849b8312ec4ad8c650c4e0cf419f8b8d01d631341098dc08b9f00f42e7488f9bb635d44f8803b106d1ff645085a5111d040641e8dd9107503b607681010e921d3432e86610ffa1d7c1c38db68ffb03b408087490e9a1d54330865d068e217c45188390ffa21ba706c6350d1d0406076865d0201382e2b18c709c1322744468c1b1101372644389c70a85040608080ed1c1219846e44e0191d624026e4cb9d0cbe19146e4842b07fe38026e4c65f173a19142ea842b07fe15c429a885f114a20e443c8dad1abe1cfc4758dc906ae0d646598b3d104a12b457c4e098c4e0ffc45288871b5a271c6af873f0a860d1c703c05d05b9213e42788b51075380e58e885e90bb217442a85a510a1380642f88a3112220e443c809b0a0a23ac6598af910492e7642f88a510de36b464349c78a46221a096c5cb1c0e1622080c0ed0cba03b431381010cbe29bc5ce842b1c0204b44e386350ba2378c704858a938f17545378e010a6a15c431a86911bc6080c4e088a519da217c4268de706aa271c07b8e029c1334640188853007d27064e0800e825b03b4080866114de09d432f8b9d0856380470487590c6a00e46f0812c9c13172c2c586351bc1381e09485fa9c0b020c6a5485384220a461488250825b214c1ee812d0b15305e24b8c16904f0c14437410181da380432f866114de04045ce842b11d636da080ca6f173a14d421588eb114a209c1a3874119da17542b88e03020238125cecdc716ae2e72702c2c91099380e39f8741096a2cf4359823918622122700c8a51bfb217c6fe88a29bff352c1914dfd82ee21ba6fdc4970b92161a6fcc32d1beb047c06a4df1803e0c7c0fb42358e1a08d43834deb86620cbc12f820c9bb30d7c4274c33821e30ca68cc0e1001d33a644188631a3221425cecdc7152337bc01f44699aae06621e1c543020214fa076cce9152203b401d8b5713e212441f7874d11fe11b423487490ebe172c5ce858a81db33a40768df51bd60f0c3a485e70a9a376c24885c91be103b66fa843312b600b4017858d1bb203b26fbc887176e209202ac055001d37ae6fa8a6f1bd617441e1480b8646202a6e5cdcb10fd37d65488df387fe36e26ebc31505b533a66748dd70b96373c2c5846d08d22e726f7c68f04e61a4a6ebcd9b19d237bc2e48a911bd6375c338846d084a37c601f86fd1bc61a441088ddf0a9937be2c383c312b533a66cd8dd719d137b60cf818681cf039c0074dd78cce29bc1f78dcf0d1e163437e8133007d33a66cd8a910ce211b46f5842507fe1914674854d00fe021c31a8dd699d3229404d8857105233a43104deb94de10cc4ad802f0d262d5c69a8d10866f369419b4adb83560b5a19bc33715b618646c94de982ba313a6f3c85f114a21346f2c3550661378e69a86909bc303740738dd79bae00c2548ca910cc632d26efc0311bbb01f40074ddb8b0e374c2c64cb587de32d26ecc0091a21375e582800e99db0aa46764a918cc62a426eacd750a9a374e09988369523366c1f7858d0e9a254c066834710be21bc1588a909ba311b423485f49b9f0fbc2c34dcd91d632cc0b483dc93f721fc6c989a49087210c3a089e913f5372e4bd88809b93227c45189671149371648588629b6f026c42f4da7862e0b5a40ac099102920f61aa834f1079341602d800e9087215c4858866878323ac16c43379b4a1cf456d427584ea0cdc42183c11b6e369c2118d0519aa37240074cd59a7a085c66a4da7866e0f046db884304ea369c09c8dc911f2369c09c83371b6e371c34784f1007d369e1e085870cbe371a5c6cc6505b90f066d38d051086) (ReplayFast.packedGroup 6 0x25063b087a10fa62504255850508293a5603685a70a813a4e036854098b726c462d49df8cb2277a68dc3851a3534fe2928d3e92af1d545e8895711fd2f360a58bcc94c7298c018420f8752083a6eacdd50a9138fe32989908bd717b42f54d69801a35a26bdc6471af52ff61828bfc9bcb0a6c71f4d0b855637925a4c309169131ae2768448987300f46854485894e12121fcc3f918712c0618d8c6a9283148c4b189410bb90e761ce8b009d231b143164e8f808a37aa741c6c50c563a0c3164e8d90be209473f886e9d1712f43704e89836218b2272c72f09ca1472743c79901a928763158a1d07f9262e297898a98c706a46314e859b8e18aa667c1af199d23960d488e49d07371c740cdef186a1a4a0b5c111025605aa73fc39905620bdc466408b80ae041c0454e7d8e96255c1c64965910e2594412451f89be12e428f4e7b881e21e273cc181001d39de28c88ea9b1302646c44e6580da399273ac5511b0e241c487c90f0e99383e17c88689b5312c47074cf3881233ca0e1c1c31b51203624b880c8727231c12083929ce7225442b817710cd39c60958135019139be18a81a105bd0f0618a83c09cdb0c5416c4ce181423382735c29b07ad392e2a48551010615ba679c2b71c9522761548c9c84eb09d444e4cdd90ce222c66e881c908714f430e46a1908621746c982750d42321c4318cf310c9213e0b185fa87bf0c6c1ef483d909e20f439f4af386aa2bca390c4990e4139a60408daa9ccf020c6604e6580ca23024c0c6ad1301398e08b815094fb24b453e4e618e961d241be838d098612f472fcddb0aa12326464874a8fe322fc30c81970822230401487f1162139762b285489cb70ffc3104a6381c6298c0974e598ace0c64040816114cd395e3a68dab010222ea61fc73f057a30fa56dcadb0061395601487f18fe216ca729c2f312dd394610f818693df27bc3a44e4f8ea61d3c1f0815f123d39362b28c709c971de44c4cae113121d8238bc74b0e2e1d32724c2690e55391e138833e9c8b10946e745eb85321bd42f54e43849a3182572cae50e6d3906004808a9c7f0c540d581f69c571dd47154e3d86920c141dc4e3b8d6e186c11b873e9c73136426789ea9c6f26343988c929c6b0a8418a875711d60f626ecc5191bb126062a2853f00da2602712c6c31c4938ce1bc8ada9c630d5c39f4c03980600fc37a8de29c5f1d5c4814e2d833e08541284e2b802a116a714c31b02ca0f823f6c4990fd937166e288509c4f04bc2488692825f04bc0184e2586f20a7410b81ab04a1388e1c6874a9c4331a450d8e1f892234c270ecb8b082536d610a8db49c3715dc1674e19802e0772709cd311c25385e21284c49c2b0e343a64a938b5e2a4a709c33f067a038c7064dd98d8203046ec4cbb8d6e32ea708c0fb0bc5383e25a86189c1b085c0184dd98d823762651c36319461d02704c7511949376624884c4992b0d9c64a45f58b5217d26e7c5610a91331e11f8cc68dab16bc5ea87408bfb1d4436a41678eae05942fe4129825204140b34dcd85521cda6e5c5490aa215945a64dc18fb2104a6d9c5190061369603f85509b43172c2c54d9b8b5e16b43bc48ab8aca22aa6ccc08105bd363e00988249b130bec1734d87810e15426afc1251abd35b61aa82ab0659357e08d80b09a93188c06048bd86e622f2696c8b51099335e0d9824b19ad3356632833e888311040074cb586e628943fe4c37862e35b2601c4970de61a3a5d0c3a903712a462a48551010a15ba4fdc1b10c6526ee19f834304e2088a4aec24b0729207e426896110dd19c643c88911806228a2fac6b50e7913c66988340866f13c437f42918b92172c01f42759b4a2232107c33d04d20f620dcc29907b9030606083f90b0e03041fc800b0372083c2c68b57186e1d32107c3ff018206e41fc87211b66002c1fc858d16ae30dc2db8627084619745ce8ddb138e357c16f831703eb26a441241b9841e17d46ca820f04ea03041fc8721037216340718291083217d43a68339068e0ffc20f8931001602345ab85c9007e19c40e389310e92179c2f6863504f607d419b45f581820fe42c680e3041e0a44498872107fe191433289ba883f1d3420f8d2c837303041fc858d01c606e41074291884206e2107c0c107f21c842c680e316ae0ffc40f8db904ea189c211842100620a44632833d041e17d401f4291909a22944ae8dad0b921cfc01f834706be0a4443749bf86e60a461078290926b065463f484585f20bf4415481f81820fe432287210cba3662390cb57152110c60878ba0866f016442280c51b42372c49a881f12f620720dcc9bf006103b60748344818303040768275037218d454a41b9818203b45e48a6f04ea06e410984bb0b0a0cfc1a282410062043c01f81371a09084e63c800e8373030466a80ec818303b406087210426198c33283ef085e35d463c802f0372003c19b874d0672363a19bc7211b35084e39080ed04ea0ffc32283371aea03a4075800f0426199c6e784311b2a365a218c1c50b9200fc539821903da27ea109cd7501c619c4212803104260cf412586390ff90cde39080ed01820ffc32284330862256c017866718f22d5c2c381b9001e29cc2e48d95066d29ce6de81c9007d1c8607686270e4235d421580eb01c600c431c87fd001d26fe1bf874c8ffb084c0c347218cbe)))) (q (q (ReplayFast.packedGroup 6 0x380c437885f109a097417142198672157c695875f0bda179c2f485d50b92172c10c82730c8a195432985b7138e20e443c855903ea10dc53542738672227c453860d0b6e15c4443886f138e00fc426855903ea094c1548bf317e209cc34e869f005239543bd87d9134a22bc5c5843b082909ce13989ff1e5509ce2db8559086e156c047803f04a615c43748b27115e1e243dc87dd0b6621e421f865f07c6190c0e482728b6720fc4d285430b6601745ec80c5108f004422d483f889a102c621870e8cf3182430386790ed21e843c481510dd627fc6578f468abf35cc3af85e71aba37542158d751a92038c77843399146229444c8647067222642af889f110e380c437885f05f233ca2afc8990672157c2e585c90baa227c2db8571110e21bc6dc8827138e0ffc4d1818914e607d441f884d181a0df449880771736003c2c28a2a907f0be434c860105523cfa2afc83f0abe20ce32388988abf226441982bb113e1a6430085b7110e21bc4488db910be104420489a3188a157a419c89f11321a644bd883310de2ccc426483f8ebe1d2434b874b06fa1d7c3a583471b7220ce41f88811c1e224c4238833186120fe44c8601114e22fc443884d1067399464f4827910e39ec44c4339867222946ea8b190bce1d7a19cc339114a209c7308eeb0e9615242a88d2f0ac623645ac48279be6357219cc75f0672228443582f91cc23bac3a58849068e227219cc8a50ebe372c7308eeb1b2a1d2c2a88697068e34bc02e88d916ae163463c83390b9e22cc00788270312061c0e28891109a20cc4158195113120ce77488331116180441f8838904f213441382ce901f1b0c40787269e8f3d1c3bc8f33056a1d827a3cbd90e0e3d1625984b513490cce3308b98823b0474199464b8d3625fc3258a789e871a9c354877c9e8309fc3c249ff899a27fc38344418cda11025f2c6b117c93cfe5f887f096730a240df8b3907790f7e0ac83de9e7b19a428e4f3b87fe1512752cea50a7d366e4d88d9b18b53ce60c281ca9e6f06244b44f3586ca1d124a0c6011bb113e61558523132e181c304894116e6168c10280650a860b24165835100521e043ec87ad082a066c28286530e1a09fc0ea84f916253cce3be87790ed219e404e8b78840b1d843b487790f3a08141a880d5066125065b98b1112822692798c23f04453cbe0d7831905ad3cb6143869f0e113cae384870717b2310a55fc6ed157d33ce5eb8601134625ec4bf899717fe33ca794c69f050a1c2233cc7850ec20274615425d869225a433c825d065920b6329865510593c9e207899f0a86062402e8c0c9653102c3c3464f9652193c44a4b298caa2ca226ec43b09b93c9677488950c9a21d2774c6471dd13c8e15886109e4327c44624a6594ca239a70cc5c117c5358e6728d62977f0a2470c464b8812192c6138c7e8abf0be4158839918221cdc1718bff184e32e45df42098fb6156c2af898b087e082437584d10d013b8e3338ee29e3f0a7c3934f018e3a3c0278ec1c71e37006c0fd464f8c9e20d278cc31f03f134e63368d389e2f0bcc17f88129b9735cc6e54f158cbe3b1a53ac31b14e93c4e72e83cc9e2306a43194f0f829a0bdc6114f0d9502016a218c431067d372e73087490e96372c12786e09e1712c425585dc9e13007423a4f07839a349a6e5c425097a372c2c64de19906161c2c5849101ba29646f04afb83622bea782c3ff152137d66fa83309e071cd41974f0184d21a4277fc1ab03f53bf62a6888f0a913bee0188ef98da61ca412288e69def0a740d582009deb069c3164ef391d632ca778c90700621d34125862c91bb0ce446e874c9ddf0a74100824d0e513bb618c8d1e96331d243a58e6114122c62775cba70e953ba632988709dcf2284323889684a30a6c1eb81e104a122ce459803e90e71934327882c906722344398ac31065222e438888b158620c241fc28913222f0c41f4ee5888611c2771c1c70c853b861f78694901b1bec406492f8dfa1a52139c27312421bfc321427384e600fc321800f04de24ba139c33704e623e25cfcb9f06893b7e44388a3113e226411788789dbb085c36186909daf31fc76b4edb8c7e1ca276cc4970df6238a37fc2790dfd22ce22388b29daf2c2c4394ed5884e34ba769c5cb1a7929a6534884c9da31cf445248f9925e003a220c9f711f21102767c21d0dbd3b360b1811094d329a441248c59d8e23143154ecb8552334a764c6c91a793b1e318824d0c553b164518ec38d562262760c02d00561b9a13bc2770d290bc617889b49c8f391c1a14ebf8e5e1c9413682a29d7b0a5c0ff496f80521f6420a42ed85da25ba75dc3b1067910d62618434919323243a44eb9856a1da246dc8db0dcd3ade368892a9d6b00b401586e29d6700ac0d888e691a3319463382d903620204018412f8d8e04ba10cc37d1262241c36c86db01c604bc4898b9b043223441d84eb18c6603043164b9f973e088a757c39f05020ef2756c7730ef2005c0c881dc9d5705242ef4ea985021c22753cc2b087d3a9673282c69d47221c44888a5130f29fc4c34dd98552265a60dc499043e003a2f5c2990dea17ac1f088eb1bb228ea4a3c5a5128e306a750c3151a3d3a7e3368d1e9d3b26a440d4d8b990e362c39e430390de0c0c41245218982148274dc29b035a2c0274cc56702b617e274bc79f0239) (q (ReplayFast.packedGroup 6 0x148c43d471590da166c431467b963a2a62338c03d054518fe06c8dc28abf21bc4268ca11149142e697833e88c71ab46544441977a181c35c4419970a0ab446a86b8882f117c22442778f6209da1efc1370ba10946221841d08e906de01889071255023600d831b052a02d41508d79160200fc0ac81b70056093411f824b035a09441f08e71026a1d4c3ab85650186023468a83df0c7e118c77743df88ea1c543488ea2836f006c05a82a1063635e458081c50832056401881b7082e39e4221841d08ea11041ef83e1026a043c06144418e36097220bc31b00ea105a20cc02d005e145c0db84270da63b6c23a40b58636006c05a87710cce0a546b58671006210641508d791602110401f8159018601dc33d84431cf1110628b85590dee130c3944419883201dc22044198ee219c4018831b0036199c6b584190abe0c6c00d86671ad6003c285801b0cce15942b389d51ac628aa338c6670ce11ee6247868e8f6f0e1c18d82a11c9d1dc605a831b0102057c516467b8636006c77b80310036145c23a84198832003a285c50b016a29d40ac801b0636199c33cc295007d157e221800e8a17157c00d8667088a11e428580310ce306ac14d8b008abf0c6c04084f982be299a23bcde5006102d605a831b0036199c14a8477007e111427c8077014911de333831b003635ac05a80a1026a05640078a670886020423c8477097e23ac7358030852b071c14a81fe8ab311142858474816b02d422044f98636006c533847908ee057c25f88eb1ace00c2220c31b0036199c6b58441001e110c6b783c088830c6c3338d1f1132006c20b894b0782229422081c7007e142c222847908ea159c2b2844f87fe212a220c8a50cce35e40ff88a304fa0a5435586470e1200fc3748d20882f02840ac8a2c875f0c2c1578cd8866f31fc0c78bb10c0227a44be8da9057a0d9c39b877d0a622cf212ec65f0c55095e02380ff1185086616c8c67010e0934018420982de095c11881c10f8a0a2a0e9c74b0e221d320e8c1c10f661edc3b280370a5a16fc21e85588287229445180eb075e162c2c3814304ba0ed444f88991122191c34c89a31b720ffc2a4855100ba074426681d30896159441285c105fe026461180af0bb62ba438786ed03aa354a0e9c647113e1a6426689a30c02224443c850515d21c3c376823111222a442e0884d0f0a2f0c6b241d19132227c32380eb075e162c2c3814304ba07420a1c75f03a6228c7748143113d074e2b08dcf0a9a27c425d888f020e00ec01e8d2f11ba3aea0a1c1430baa15c443788991b720be434c83ff099a373c2a4855110f2158c02e840d104a308c0a081470ff6310c3768708828721bc6dc82f907fe373c2a4855110f2158c02e88250132113c50340eb9146082410c80eb12ae2292075c8a503a6082410c81430ca6195432288391d4221e444883b50b6e36fc075884c8287050c1c385b7138e07d43a683171a86241a0a1c5b702860ed44488dbf109a21e4075c4170552221c448889f0c1a0ed42db85710cbe173c4e384ff066e156421b864303760b8c1cb84f910be0ddc52d833d067e31dc51285d101d6295422044ff938e386220bc2a910f2227c37486eb0dda197c4e38e190ab21dc43bf84370fbe1f3c321843f0376181c1718ab1074d050e1da8417070e112c44f8891110e26cc28284ff0b4e17843a686970db61b64383870f0dd61bb4264827d014e050c00f87850ef20a1441c86611371132661b8824882f112c44f8891110e36fc42689b30a0a13fc15485a70bc2105c3388707046a28dc34b87c31b2a07346db44178552046452686eb16aa1e1466989b5046e1de208cc119022e0b920e9c8a5041208642648dbf109a0aa40e98653082e21e20e9c219041213241da889f0b6e173c19b81d289930e1c73a874d15da35d4483862905ba038c6ed41d3912236fc42682a9082e21e42828b6703a6178470c8559135210ec5aa86ed146e19c220bc65f0cf5074e29a8571136614145b381d30e1e1a7434f85b483a714b4154860d082e115421b81d2882f14d41ff8417046632720e9c45b08aa15540dd81d30c86198441c44179e16105a104c8a5041208643aa891704ba132444d88951106250442444c9843209743aa89170baa15c444f8899110e36fc4268db90c021a6432389a30fe20aa47328bd5059109763aa8a7c8413086410488a30b6e227c44c8891110e271c6dc89a3135607d40c4809d04ba21345bf885f06730ac4559425d96e62302104c8a3106608642db889f113207464bd83ff0a9215440e88dbf05fe021441241d180ba25ec5c588911e160ffc4d186990a6a0ed412e884d1522112c20981d1010a1f4c42f8825013208220e8c189190a24ec41281f5062a026450380af0aaa074441c425d92f62e2c78589a30d3214d45d882a915d6063c12e8ae90e12141451b87d7051509765c58f0b0a6a293412e8879082615943e9898b03e909762828b670f861c3a10cc8a3114a0ce410c825c84e7132433e425d84e6157c32a825d0b92172c4438e03113e21bc42f803f05f20ac44cb82530c12181c17182e50bdb070404e897684bb18343af8e7d04b916ce18c8e9e882b198468f42738abe183412e8e7d0ebe17542e485cb0b6e221c701889f10de217c4e3803f05f20ac44d4899704a62f5c172809d013e19e212ecced114e) (ReplayFast.packedGroup 6 0x304c0bc8a248b1300b41c68e6889c3077c4488665114a1d7415084f309c21a5c35e8a5913fa229451188890b12222c39e45898cca0a842798e67104a0bfc04c8589083628641e0854d109a117c65e81bb12552866043807d021e2134534800f179e0e5c50d885e8b13361c4268a69179e0e5c2c449fd81e6226444888790c9a1c8c4fe83ff1c9527f630c86210e621ccc302860303121cfc39e8e191c0208dc2d48dbf1e651c8e413884a89c3077c27081bb05421bc4332872909e61a3c26f8b2d011a209417f809905d20b9c6228397056222242c4ce1310bd138615086f10cca1ca4279892b09c21474348846508ba35e40fd8b75062a28ba279c6f10d821ca40f3c4b90d1d077e33286f10b12077c0f386c10a321ca2218c0dd0b19079e2c48751114a199437881e70bd217bc38d85130a361a4434784311bc2320c6f1858b1a3200fc1088030886322241fc8b750a920b6e44388270b3626920f3c5890ea2077c3ab886f114a199437887290d2e29643618c8710be079c06d81571da62294444873f116a1cf41a3884d0b360444043888683cf16243a888a503be1bc433287290d2e1d5c43782f90d86321c42f81e7007e071c495821d125e34341fd8a630892213463b82a906be28620f3c86f007a0ec452c86bd0d2e22943788c871bf6217c44486df0a561cfc45a873d0d160d1c426859b1cd20cfc44381f5020e344c2db844709e5077e3ab886f05f21d4445287230e3a0a7414b81df0be6079c018815702c2043408283b1104a0264146833f10bd079e14b829d10de1994378802d1b02222452f868f113212ec245852b0a9200fc443815b0b3615044128bb313fa01a402389a505662ee20efc297053a1bc4218803103be295c01f41df853a1bc42188d81111200c4332803b03be24ac21b868f0976123c2958449152e157400d8ba283bf0a7437884311b02222401881c503ca077c0f3868f091e0b6c0074a97886e1124295847b0ace157e5d1855c85b706ec43782f9114a157c16d805d00fe27ae603888688630a7443782f9114a1bc40168431007627ac3478a9703ca077c6338d09109a22241fc82a906be258464e8bf58b36221a54bccd3125527ae13e8495892a21ba218c27d10de0be44528431092b2a5c42f4431852e00fc5378889076200b4452886f0de22a543478d0d092a24ac00781e503be037c6338af708622134689874f97ea221a2c4c6650de2162413e82a1053a0a5c43782f9123a00c43a7803f0762144c39286970d7e229454b885f13d617ec276892b116a07940ef8c67109927ae0b08d5502520cfa3a7c589053a1bc4332891d00620a8443782f904fa1d3c4958cd302ae1a3c34b86bf0e3e229454b885f0bf61cfc1a38a5a923b1b0428c87248e9f1624150829d0cca1bc40f281df03ce247435f86910d1e1c943a787b1097234ba48ec27d10de0be40dd88a5152e217c48e8a590e3e055c2af815706f6296c2fd455f909a157c65e805d011e02640618824923b2294089803b0de21a3c39284b9006203cc6338af71a12213444c8889093614ac154896117222e141f1859f1e65162633286f10e4e1cb434b86bd0d7e296427a85130a3622644528d15007e162435e86bf114a1b0c52c86970de23b8434a8d0911121cfc39e83470b36221c2a88087020e21341a18d7c8b131994378872d0a261c9c34b8a5909ea146c35e88990d7e229468a803f10f21b0c51d8589123a3534495491d82ae22940dd81c50f6233cc00780db10de0be448e8763110e01f44baca150221162637886650e4e1a2c52c872d0a261a5c27a851b0d7a226435f88a51a2a00fc0ab88790c9a1b0c51d800d19e6088443780db05f227ac0dd891d0ec6186430d888707fe06241fe8589086e222429588b512ea2134668ccd110492476399873f123a0b8a4f5c86f05f224ac21b83f713d6221c2a8805d010e157a68ac879038e24ac21b84491b760fec470821d10be27ac5e788871b0e2132679c0390442336669883ab07b9334e6848d0c995f221c2cd888899531be437b803e994317ec2fc851b0ad9323e25689e698f321fc323888298ef3c6c78c423d847a0a92406c3ef0b0e2d5c2e88a6f09862032622c9cd112130b60438030936b159c00d89b4839706040e54ab9831e000461282c701fe2ae25fbc7650a4e2f8e1f28542922b0c6c48a4ba5807a0ec25acc4c30a912cce043854c96330df43a5479b920e18946cc430d861a1e6c57c4ab1809a31d254cc6a70e792a2e785853e94fb1af43484a6b8ac22e9252ac52b0b8a2f8a512c09d03a127f62928610937308f40fd49b58a3619bc23c4977854219bc509492b8cca30b2450c59b0a7d227632f8642912b00ac10b8d16912714b42ab488f897e17ea445c8870b4a229243ec69f13f9200603485408d73021c62944c98626132233ac05d010a150444344419dfa222220cc3151c65084e390821280071494604873d0a7e08ec07f84b30ef21dbc01487970fb2200433a800300de0afc20c84410e6d000e0018047191d19d6292853f0966103c20086b9083201bc02380450e6e19d469f44198a7e12cc58884190ec121ee00180451a7e2cfc269c4d3090d21b6103832c90932a2c452483f8a4621f240ac343067a04c45fb47f1872e0cf470147df9532205417447d794fe22923e7c5430f8b21dc20788968ee3))) (q (q (ReplayFast.packedGroup 6 0x240c380a50c4a221c3218523086e112436f855d0b6e162c6268105013220942b385f708ca031210dc2030d923422101c07d040637ec5ab803e8407086c49740e180fa2ebc6fd80e1086204be097803e81c31b246fd8baf1c0a2a9403e800d1a121a2c343803f039203846c383cd18d6190c312818681c318a40c3407d80b62ebc1018e0504ee003c070807d1e1a162a13bc4990846397a101c6c900b62ebc531800f1906126414885b70b1a09dc37e80cd0212041410187f9110b3524321420380b61b2424c892f1a1e1b1435e86c7086e080c13489cb1bee30dc5c18ce91109080e02d8499125e1b1467682031bcd298e5d780e10b161b1434b85b701c2229439f83471bee058453646df886e2e0c443412f9a6a24ba02dcec90b6e04bc5d780e314c6172c2e4803f043a163424c86871c8e1b7c6c183471242213460b800f00b6023c05189ab1a96221a60bcdbd031230c25dace47007d298e7648baf01c616345da868b068a04e42e8412f975e038c364812f0d16163c3648baf01c61b1c6328e4714b6298c01f412f825e389a531cc170d8e298a686c41d1dc934060b285670bed33ee39a85408a6f1cc439e85370c3133ce1358d4e99c303ec08185de99a71d9c1994c458b2a2582617c0071b81306e6548642958321bc4488839158221e2607c10f04960b541c84b2984fe2ca457c4c05890234a24fac59113e927be3a589ef0a992fee0b2875707c12e963348eb69747108c3194b2d82ca159c2ff4adb8ebe39f2472c00d11c92a5e2108030952b06bc19989070e8e366203dc07b001d2a3e36d8e8892b3256475f4a6188ba3612152c3db07c209ac1524073816202cc02180728de71bcc37a803e947f34245ab4a2f8c0a0702512c03b174927863b284070ef526e63488695097a126a1d8cc0510dd0c36144865713ce1a5c186413186860cf409883b09257224443788a30a0a2782178c2a905e1249e2928c070a7e324c0348061181d23e610f8342909f1d5c4274897885234e243bc19f137237b2238c443083611c213dc03f039234d437e827a8f9f18b431581b1085600c23e2c24d03691ede3b883470ece02d431b87b7175e1a5c5308877124e3c9444b87c5147e1f3a43bc69714c23c9402e892710ee225c58581891bad1dc618a8e6d00ee28945178e6d0ece02d431b87b7175e10d434b83fb120218ec34a877116ae376c10e88b28ee306243b888f9125528be73680770ece02d431b87b7175e10d418a8a2f05ad1f3e3e78884945f09340d086e7001e12f41fe4a2585ae068400749fd838a061a4d6c3ab0679256e37d86fd007d09c66878271129b0eac01f492b90ee225c4428ee7161523e64448887104e22823dbc02d00560e140408d7f0dcd18de31b87b711f2162445d48f9862a0e1c16c8637016a1d9c04089071dbd07b60f683e08c6f18dc48b463f85fe209231bc92b0cce007c33087550ea60e1c3b383150c720b6431b82d71bca022c0d088f90b1a162c25e895b1d16173c2748a8100621fe431f492b8eaa1d4c1c38767062a0b6475082d7011609340d088f90b1a162c25e8e8b0b9e13a45408031093218fe01f863f001d23e654d8df68ecf0c5424a84c3097a13046d28767070e0b5c5d681a1001e28ac1fe801f088e18dc14a803f15221d540ae8cfb07b5237633282a103f11d9e3b383470d2e1cfc4524767892a130c25e831505b20b5c03f81a1001e0ff431b849509860c545d684bd14560ff400f8295088e00fc21b8b57104a222404c852b0ab913863d08152892b0c5454788eb15b50fe6261855083bf04c41eb40a183be22441fc86970d7e296445280a110be321c5e7873d10de21344458315151d02861fc80a103be125433286f105421cb43608d310d7e229452c86971122288c44480e309c225343458cf9011a34041a085cd872e29a2270c8a5144612e62c68888892b0fe435f88a514b21a5c0ef8891039a21bc511888901c612542c686bf114a1a5c44886bd0de2226417c8a231112296407987010d16340442682a9185e2e4451b85a90ecd12561fc8a590d7e229434b81df112221bc17c8a231112038c2c686f10d7e229434b868b092a1264680884d06be0ee41cb8a9511f112564488a2311110fe605086650de231bc392872710de09f417c84b9114a12540f386f10cca0284393829d006212e44528c6f10de0be414b827d0e4a077c44886910d1e137c67c803f01b6138419f834706f6043c1df884d029a2fec41288870aca33842a58c1b07f113861cb813502560ee41de835f029a21344128319010228b225cc6f10cca0284393829d0e4a31bc0ef868f097227f401840a189c21afc378868f0ea6077c33289ad19f21ca413e80a1005a23744268d8d0b9923760168e148b9b21bc42f8e031c79028627086bf0de219940ef868f135a33e4394829d04fa35143a9886f05f21a440188d81091e122c4448a9b0b9a1d34224803f0a560d1c49581c50f62003c46e8335077e04f409d80a103e926b60ef84e10ea621bc17c86bf0de21a44448866513fa2894412801b135a0a7444a823f10be380c78d82b1128926b635f868f0062360425d84b911122a6c23a852b1359289635f86910e9a09046c08bef111127f64fe874d005a0e3c6978a199c0629a24fec02d10de0be444881cd0b1221345f9874d068e34bc42f867b051a) (ReplayFast.packedGroup 6 0x49434b8dad040e21341868eb110922a6c4d9430d914a1a6c34b88910ca614144378189035e20e4187828907620c340eb86e904c620940dd84b7094e03844d985e30236136c62f44b7914a1a6c4488889109226cc2de85bb18bd129e042844b0d1e125c2a88dbb1109081e452835f040e06244e14207914a0d7c7588d60824b001c452886f1a5a012444c88a30ca6112c56086611dda012444c8891000e228c329844b158206bc4528661132209f4437801f104a07ec0a6892b0376353c2d585a9099a310c09281271921012644880071146194c452844b0c1a21bc28286ab11622b0c4c88281050e012441383ff116a2a4442640498d56194c4bd84550c32188426c86050dde22d40cc87af1011001e3af8207000e012430684a7104e31546dc44a7800e21e4451875f040e012430686531cc23154444889f1b721a644d1840d15820624668886f114621e44488991050e05344958d4f0b2e16f45418778809339f444c4007840e1d7c0038e2311321b64213825c800f001c103875f009231543068db9113e228c444844b112208ac54d89dd1e1612165c58267887e201420940498092217c1588007112222242c885250a82112c39b888911222a6c4ee8b3b151a15ea105c60518b1001e103804910be21bc3af88a3112215c456d8c551cc2226444f88871b72082c00389c7156508ae27e86eb01e1001e20486470d32180430d82b7057233ec00385a70fca2ee41158f2d0d061bac242420b8a760ce2103c04910be21bc3af8891109a36dc4538ced0692081c44382c900ba082c6608d16841721e43af8891009221346db88a719da081c443885f10de228c4b4818904162b2444c867306920b2402e8b030aa2141432383ff08aa1d2434b8e3f12e20a0426c8c5e8417227c02488910ebe21346db88a719da081c443885f10de0d24451820b113225ec1ff8c9c8417227c6b988890cc218c431683ff08521a5c483887901e6194c2828e3f0e0e0a0414386eb160630146218593096d081e42f886f0692228c4b482c900ca082c44c885f10de0d2416480651592227c103826702de19ea133c557094d081e1408c1307361bb410382668aaf1d942938556894f07343d981c10cf5082e437885f15fe25a4451864712a2063c460820b0b461de45de89b68417260465f40498ebe0124464889e809322443af80491a562262024c86f1146012458c884c80930aa41828601064a1cdc10580491611082e182897b0c02191c39b83e90d3222fc0c7819717861db400387bf0f8e1f641058aa906ba2fc40a58413077e0a045e6420b930a129c1054aa98c021e043be87bf0ed20f9c554820b8d061bb41054d638ede1df43cf876907ce2faa5dfc1950caa0c245df8d1f04662ef47564bbf8f021df43e58777177e0daa6b0c8490e8222926aac0fb01fe02ca0d6c24b021e00c20bbc1a3035a05dc01846f58dea1a441088d809043208473f886a834f069c018441f8a9a152404188bb083d354e1ff8b469a9f224449b88a29a8b057466c48b1914625c44484097812e024c4584d43807a36ea495c92b10f134fe37886909a7301ec6824d298c1a028454448d391a6391c2c5858d09d200fa469c0e911a534861c3821b05ad115e383870f0462096c3e143eb80e2000474740a988720fac5b880a908ad314e2e185c50f11243e487838f920e021c1c78c52921f34a4690890e9a531544690c42b1c29347e35788be89ef16ec2c984f70bb9345e18f88a7064a25a4701809b0cf6062471e81bb04fa07e43338df09a2b06b40fd4d0f8b421df2684c15d007d249e2cd892699c32d7c30c457f8a56171404b855a8007166c001432b8b7216543a0823b0a56156c67085df0e6e15fc08b804d0ef20cac6b04cfd8eae0a8428d8cfc949f16845274cf3875603a419f4b4581322d12674cca91242190a60ec75719523074654803f05321c9a46ac2b311a9320e0d088dc98d732a43944c178ace313a5e3c29f006111762a4845d1b752ce63bc8463032e18823fcc027096a12b43fc8af11c550056207864d0e6218743b18195032e063c57087730ef212d4257854508b601ac00a4ae98cca0a8463787290eae33e248ac1650eae245230ac615178d06ce32b89e6830306040d94ae580c2150a56ac18f10ba2e124dbc9b70e9129b626d8a6c950714144b8870f099a29b612d878494c714942bf857b10f6034c01a848693c3193453c49cb8b5e20024a8c6af06b6065c5ca88be925f193463f40038006301a436c2af00ca0b2a42ec7310e6a2b923fcc9510c3618640c789e08dbf2ebc3e746a185621da43b28789169e21b2312c5630a9a2cc403c42f585ea2ce2101c739040509b639c86a081e3191c57440ef84da3c0203fc6f11505003e03f800e81bf037c00740d981b2003a03ac075001d01e603c800e80ef01dc007405780ae003a020c041001d002e00580f08013002407744658b3620ba218c52515a904362e2809f13550416086810511f10f363a7886e84ef06a40c3421b87c233cc1ed420390ba321c6c5886282ef34642c540e19116224202dc2030d7a016c34b88a310be05dc437873d00fb01f444880e1175e1b144458d87010e18a4477854c84071b1445240e18d8a229402d869710be2f3c42640a598c601ec16c407d8d922ebc363807d01c2080c24b868b0d0e086c01f81c9001a)) (q (ReplayFast.packedGroup 6 0x224445f86190312024407980b30a0a13f406b8025109a0e1c6d388250292177c03480b9153501a6003807d070e369c412888700d2271c2a0402591222dcc15d887907fe224444380fb0ae200944488a9b090a277207dc8890a923c4c2b285b71d56209206bc8a30a0a21e4079802507fe18342eb85970b4e222444385510a9202e42b2884d196202240c78b8b008230ba059c0f30046228c32388bf0c1a0ed4387870704b602cc07e85970b4e17844448887017221340ca828b0f82170453640b98e720e1c51481428167191c383870f04b6008c45f8189076a178c2ee8149027e13344128037115e1f1c1458bc3031a21341c3831705be021433a8527110d02464518647117e186400383b5112202cc01384b1080e12ac57a8f0b0bc61c3c266811b04b62d543c480370f8e0a2c0c68313039e1da415a809105cd02ce45186470c3222fc00383b5112202e40ca818f032e115c3bc877d0a0a1ddc00c80b3110e23045708c148167141443c877d0faa0ffc29a84130aa201740598e5d104902ce18580b30bb62e2a05cc8a30c8e22fc30c807d000e224442683870172035c1f483e51966157a06bc5350c8e035c1758315062e20e44128193184e1df415a80910faa0b9c20981cf1321035e0c48928817301f44268007070e228c45f81890172064c48088388173191c30c88870812213445f81890e720ed444887790efa1e043bd87cb06de2d4c39b852915c2309c0b8883908ae0c5427e893b10be2d3c19640938312017416f8315062e20e46ac882480fb228c45280490d5612dc4518007009222943558647076a224403e88790a0a22c4049884d02ee02e46bd8bc3131a115a05cc6470d56264412d8601138a2f9c2d487790ede1f0c4018bbd0f4e065437783af006a13340a789368127229445180490d56191c03e80931e0a1862049c89100fa229445180490d56288c444860d0c02227c4068a9080fb229445180490d5622440038a230a6a191c225807d057602e439887330c0a180c4e2873f0b5616a4726882501f6188450683ff0fa61f642a88799177a00a402e809306ae014c2ad812101ad03ee11b84690ef2309c3ed80931d4e157205cc44b0d5614d432383b51af618641ff88ab104a271439f85ab0b5208dc2a887790efa049402e87d506260634209898b171630a426685d70f0a09fc387407d800e012444888a511461aac4268177089614d432380b9032a065c41c80fb00f905de1b385ab0e8903ee32386ab0a6a112c05c8197039a2f3c42f8a2311120ed407d8619024a1d1416282c302ee12ac57a8f0b0e1e1704536825b1ac905de0c481cd089614d41da877d08ae1ddc3ea801908262e2c2db85db1a7a02cc14d88250cce2c02092c5a90efa115c3ea85d71c3903ee0c781970d561cc43998603138a1cfc2d482c31c323cca05cc61b0c421cf439f86030b5616a41b28a3880fb229445186ab0c8e183444f8db918fe180461f40499132012403e812500fa226445280490cbe1a5c18640ab875237bc2488e1280fb224443c88a30a0a194c00387590092229403e83ff08b6226435986b10d2e0ed405c873b1366178c2db811b01f61dbc3d3814f002602ac41c8545110e108c2158a9b02ee3ac205cc049114a226434b8d611d6202e407087408173062445280491b5a224445188791ac22264003875900fa3524282865307fe116c34b80b90312004c41c8b9903d902e60038825017207b6618884c81730c5c36f8385175901f644888790a0a194c44c88a50d661ac434b807d0e7603842d285ab0efa18ac31985510faa19840c48a531072004c6188825010a213203ec89110f214143298899114a0ed44d985e3027a046c3a0834701f61df43b787d50f4e053c05c88870ca618ac319818900fa20e4009864908b2135c59440b9913214d4529862b0c66004c41c807d83e207b2024c8a50e7a226410380071092012443c865f0c5601f41d880e11132081c4248549009221e42b2865f0aa2001c25e84c10b1a397c2c380b9169a13b45088f0881732d5c2e88586809322640708207109215242a888a5112216a42d585a50eb2001c1da88a30ca614144c888b104b61ba4024802f0e7e0d1c11987c30efa07343ea8a530026209405f80b9054901264518653114a22642a489910a0a15442d485ab0b4a129c03e87210091129e13e88a30ca6226445283b10cc21cfc41c834704661df43ea8a530026209405f80b907c10ec63158ec70dc5081e00388a311220ffc768884901c2352421488790ca61414458845509b210dc3748653114a264412d85a90b560ed439f8643046606ec3e1877905fa1e142aa8e188093194c452899104fa01f4758869114de060c11f8271006230cc68c858b0b6e24dc09e8974800f21bc003804910f2081c1d88899094e10a425bc0e11da1129e4528891116a213439e80e10aa222ac02e8f0f10490ec645180070092081c45284a7138a21bc452889101c20ec42d485ab0b4a0ffc3238879115620942a88311029a017465d80b30efa1ddc3ea80190826279c2eb8b8a894f22944488647094e186431082bb0c0a062439f89c5068e040c11b80e10b523c1c23444a790de0ec645b884c840f012400388a3114a1aac44c869710f2081c32f830d889e18aa103c8a50d562264092c69713b1012600388a510de228c44880491132) (ReplayFast.packedGroup 6 0x1c8439c813700fa039c01f8def092223ac16f885300f600c209bc0c1062a05c402d80c1024a0c540288d11092223ac24a814305bd0496060831500b61ce40d081250cca0a840fc81850d26124447584951cde38b40a14125834201f409b8dfb024904de09b8383147d04de0d08900824b378c543803e8183016c390805110be0304000884d0e7201f453781250dfa00fc09b8a3f01ce06940c5c63d030d05f638489ff1e8104de39c80c100fa016c53781250dfa00fc2e5868d0b0d049602d8a6f00a2217c0608001109a1ce403e87210d1e1a4424888eb026e039c01f82110249039e0738da0826f2c1451f8d34824b00c403d8d191d990306028885f0156016c378868f09221a44537872100a203040158b05042200fc0738de10b6e04dc2e58d05024a01dc6fb40c180b61bc434784910d22360406081430de23604347849111d61c84537817d18063464088858b1a0a058c1ef40c191d632cc6c3808705ba03042a6817d198e30745b0417d806223ac06e81550221050e02d80510e7201743908ddb0922125c0188c4d00f6162c6018039110e00fc2e580e11335049642f80a10de2026c34886f5160a1fb44758c35001e0b7208fc5090bbd047618b8bfa80b7014442f80ab023e29641c2805b113234a4361869700a2217c33985710e72050c0be8497023a00fc51f80e10e79047614c8253110e0e1407987390a6e1cf439f820b0b5a03841ab87810ede1d5c0b18e2f0f7e1e7c1ee8125041a0e5c158811d05c905f608f8a59070a050c34b873916ae161c2db873d01c21d5c6fd803f0bd60c5c6fb414380b622646948a590d2e361c04383ff11be188208fc05b0e7201f408f81431bf616342c588db0922126434585b70b96093401f817d1a2633bc007417d849a37dc18b8c608287014408f805b0e7201f40be86e7147e00b42488587098620dc67385b71cbe37dc18b81650f6e050a0bec051023e1ce403e824d04860e0c0be8315062e209416e883910be0ac46ed88370932039c0c381bb1b1105f612483831a3a20dc0ae81de82e30e0c16b411f80a203b642f80ab80022132028c0510d2e02ac10e83a9142a0cf2055c0510e7202ac0768e13119e1b04148807c81db02ac1d5803f092e03b434a83350676234a076c497075601446ad858f1a7a047c68140ab843e02ac76c803e81570eac076405180a2388463480ab0756125c01f40518e42340c0288e1f11a5047e3f688bd07521bec01f40f7862a24ea06ac05b13b102e648d803080a331a410940339c0a1b4a000c0f702fa0624451800110722bcc44c803301e61b4c57b40338576000404d85d506aa0aac05c82c902fa20e40c58ae715e603dc5e78741096a1dbc62587ef03da16c403282cc80030aec0e680d50002047c4538206800303540e6817d06aa0aac44888f7179e1d0411c84b50ede05dc3cf873700a200cc00081711be9047e15d8dbf02fa062407b88a305560a84332811f104a0c6c48a81f9072e251208fc2ab02fa03dc4518355059219940c483070542029c08f4307854219bc4bb8b01104a01ac44385611bd232a2090c561189d047e41280990312007c09081fa81ab0d5415d87411b7e291a028c3550e8205f46b6893902e215e4019c17d179e08e41aa8741096a1e043df877d0f561dbc3cf82ab033625f46f5805101aa00cc08f8330840f0aac0be83550e822f3c25a81770e6e08e42ea82c90a722cf40be8bcf04720d543a084b5040e343a166c5ad060d053e3788a7c8287030c0638567004103de1aa82ab179e1d0451e8be7096a053c29a80f70b42050c4f682cd0ede1e043cb87bf06160faa0a1c0f706aa28f45f38741179e12d42d087810f7e0c4c06885790f5a1dbc3cb814f0a6a1aac15582bb0e6e050c0e6809b0172226432a8b3705920fc409f805d07d6154c5ad887881ef053c29a83550e822f3c25a8be7057603dc0e683090136291c186c5d5167903de0be8bcf0d560d543a08be7147a03da0a7c30d029e221a07bc36f01ee342c189817117f21ef21b7cbcf0d560d543a084b517ce28f4155876f0f0205dc3cf87ad0f7e1cdc0cd831300a20dba0a7c17d179e1aac1aa8741096a2f9c51e82ab192a366c3c087990f161eb4189814f05920c240cd800106df05c46fc414f992a0d543a08bcf055614e4032873701aa047c0a7417d86aa0aec6df89ec829f35b449c814f02f90c361aa8c09110d081e1aa87410b422f3c25a82ab040e0c32198cb2b1ad90c4e1aa82ab065e342c12f8b2a861f13ec26e430d82ee1cda0f6c355179e1d042d08f43096a0d5415581ed040e1cda0f6c6090d5207b2177c5e508b90b0e2cd887e83db2b5c33b81ec840f15e429881711a1507b655d833082ef08e46ab8142829f00cc06a41498cca31ba0a1c613164904fe1f48b14824b20e4175830f07c221ba090c1bb197903ee32a88a281af2f2401f40b985de20e2049c2fd1071024615f8cfa80d313f42dd85dc804b221c451864700fa001c44885a30b4e01a41c3874d0d2e00943018601113e18dc51486cd0d9620e468d84c90122024c29e8620812320946fb85d9184501a644388910b4e168c451884d012202e403487331b7e185205cc6471672150c3988ae10167063c30e4091909a221c44885a70b46228c32380650a7a2ce45de8069909a376444340259146191c306807d000e))))) (q (q (q (ReplayFast.packedGroup 6 0x1242258887138e209404c884d00d63c5c534855303ea30ac2ae81270f121f745f1843e81ab0c6c03a80c28093197c49280d5112e01245d781811bba337a0c0c65f124a012435e842914561a1c0f740498cbe10a406a8f15035a337c44b81811bba06dc3068aa5009106060f588fd0aca10a406a89d51e2a06b466f8b4d112e28ac65881ef0302280c27586ff068107ae0f580d50852275444b865f124a3c540d68cdf11fa15945a68aa50d2e2b740f78ddd118a06dc2c687cd114907be06a865f085218c4221845703c6190a0f5c65f11fa159421480d513aa249478a8cdf169a225c552869703d623140db858d044907ae06a865f124a10a40d68cdf112e2a943188eb503023774085874b08ae1d7c0f781eb07ad06b606a88970852275432f8aa51e2a249434b86cf0da606040d6833b07ba0cfc112c22511490f760838cde844b08942ec433b835a197c49286cf154a23f406a86d3030210a44ea88970aca18c478a86971e26337c2e78ddd0216088c22188b30676217c452849f0fe2145415083dd03c21c44321449f99da2f3c4098f17119906b632f89250da62b7c06a88970852275447e85651e2a18c466f8ddd088628ac0d68ce9093e04e478941ad9b3e30e40d64181821e337a06ac65f11fa159455284290c62035456f81810352060c6db81ad8aa22d340d68342896f16dc7898a9a8303197c49280d50da610a46c38ad081ab197c47e892501aa241c21485510db215945528631010e1f440d68b4d068636da06ac65f085203540c08d870dbd115e55284290cbe24941288a2b09be14820c0c65f085218c40d489251d6a1544462845681ab197c47e8565003a10a478a8631124a060456887d1001a035475a84b681ab197c5528429124a03542ee8643088a26e22eec6fb0a4218ec23a45d98e7e0d1c19e87cc83fb068c33081fc8baf15242a684251bbd170600d81fb1e3a071401f85bb80f203122d8c2a109e61252095c2a107b2240c637812b195116ae59386ed115d164e31981891c3515ee39f8087175115e62a68549010610ac778455f874204641dd428f851e31d223bc5130a321d5c71a88eb120604ac0b1892108ed155e3588c8e8aab1acc665873e8aa70aa45bc4027804e13dc57a86ad0a06164c38785dd0bc6096c2de814d051600de01b87c68a7734bc52e453988fe16642bd451d854238a228ac3d70e3a0f6a287c5a91531010e02182e48a131a4467a872a89971dac3cb4487890e2faa07acb83099633aa022c04501ea034a27ec8fb13aa109c47544f9860e034a272c50700521faa137c26f1e71138628081b289bb019403688c289b7020c26d430986122d2a26dc31b09f11366222851108f1135e1af82cf172a01744de861c899b36c428985191a8a00fa264c98b0ef112f651b87c2818b056c67b80c4843717bc2f8821a896f02242a844ab81621e1407c84e0894f04e46784485923e1d32237c3870c6e1d32235c00f0a99117642088ba88b333dc68244579456003a203c085199d0fc675f84e50ce214721b7c42b06dd09261248d1487d700ac77c43e9810e27ec01843df981e18ca1d8c08302210e0e3aa891686df1b4431740f7834203da1accc651c8d0d563228eff05210d4e0818b3c8677003401c822316ae15445e0848d1a5e043c698839485e70bcc16343358d521a9c3bc433183522dfa0a2c14b028a3a1c3bc430b842a00c2183c76b0f3d08e620788f10c3208e423442fb8a563732174c09905f60ba2166c6d30f9d080e101873c852321cc56c8830847b29fc39e4167985a344a028c269047900967268051004903ae1c38d1b14510096053844b138e03ac4a98387062e059c012874d11321e6c54786d9186d059e18b8675129503ae4438891076a01f407088a5134a1c043a08ed10daa13fc11d84b30ef62a9c3f4811e80a3112c02882cd02ce128c14887571c160aec1da80eb064a229465788a5110e3b44183874085230b340b385151659059e2b388eb196601440b2844b189e0c5c07588d11112229444388a319122262075c889114a221c451885f0b3630245f289a5136227141588359027e25ba028c56702ca03ac50f88eb17a2059c70582910616014401f850f0bed0146475811319e6217c15888a5110e01444e388a31b5a227c5f2899713621cf439f88930c12040c799430b8ace05940758a1f11d62f4418b803918e60c5c0b28567143e23ac19881671c16229402889c710be227c680833908de11ac1d8889881d7094c18580eb155a2292198c3a9067a0c4e13483d686171ce418b82530b6e382c2b38165016a20e44438051114636b444f8b831356195439f873d086e023c04e8103018e192c02e88991b92197c1ff8f1518c6287403b430797aa3492166c56705990a4617e8290859b059405a83170eaa313c6904291816a20e2129c165182d084e6ee821181b20442106c65312e1081e1598eb881b7087c10b80e501b6123c01841ed807204c20efc5ad153906161a9801882e3023c729414387fe274209ec0df006104de2b18d4b01063542092c66b1245039e035894e8157106c2a4405b9d221b143158e8109763852028c05110be016c05540c19a52191c451405b8182016c39080510e72049407381ab1d0212444758495006201ec68c858b022216dc09e8163112203842ef40e780b6049453780c1062a) (q (ReplayFast.packedGroup 6 0x227c295839f024e018c37584810b860c3a093c1271931018e29583050f1222bc3c287b50552235456b8765013a0b9c2ad855d03820c04270835d00c60b22270c69f09c22df225dc911169a12e42c584bb1ab924462a685510bce12ec2c3490993a210ac6ce4901808601c2214c39f085123f6017802d145222ec1bb812e8837106c515450b8e9a28a436580e3045613a42ee850a91c736542ee892d079215bc2a68b5904322d342c584e9097104162898a8511c6041427485fa91f7003454288e3005a126a124c087066619844ea842b084600c400781c5049123de69b800e85bf3a043a282de91e31244349413d827a22e2402c37104ce2f242ee8804917b2ba434747c989321a3a097c2670922344425c8587026604ba2d3c4970bb90dae2d385a30f920daa0fcc8bd1d0a161a0d1c1a3038a07e246fc1c51ca10dce0b288890bba237c1b98e6a91bf059446e84911a6201d401848dd9bde00fc2e58586827703a409d48db979233143478497093212442ee803f1a62290a133c6fb04cd233e467868e91a705942b38054919f124401848bd8f5e27dc42948b381d21bcc09e46058c321884302823708d119be70280308c7b006c3378ca7049a0802290c15f00eb038c47c811100ea126425c40d58cc2006c2b3829503fa148401f825119ee035202ac01b14ce29d40fe8055088618f2458c1bb113922ae24b8586912f038c2c54889892e22162e4858690f70e2c0db45db95c2150a133c4970d1d0236046866f0542099c394408d8dee0232133c511011908ae07184b883ab19cc0e6864f0a6a112c44c884d00fa001c4488db90d32268c1c3822b07fe32cc412881103aa3c2c1338a0683ab224404c855100ba308c05785db03aa1c3a439c75f0e9521562ee833e90a71b342c5426b84d609e424542138f5e084a424cc59131120de0ae8ca8824b1d5c092482d8cba3072409cdc71189203607485cb0b15202628985c90bf5201601f80e9067d1fe619083da89bb181c26e47ef8cba306a3f6ca970d991fae5d0803e8fb719ac3ab82a102ba248c66c47cd81ba163a1fdc3fb16ed1f2e2db858a89bb182426e47bf87fe273a37cc2d905ba06bc19140d582be03520fdc2a103f62372325c6610df2071c14b86430e52192c31547bd8cd627da3dbc65d07ca27dc50743cb80922b7c32e87af1a622bdc3db83ab075232a40e58c1b1a9a13bc1e587248f6f197457b8a450f5e335c19f80df0f9d1ebe211862a8f372b7c6c6479795be38523bbc6cd1a091db616c82d70ed7022c0c1469f8d3e1a743bc43e387c61d820c1c3431c8e060a33bc039030619da3a9c5a710011d162c38dd309711cae2b2891a8e432e7c2e7858a819f2d740678f028dff20b441a865910e917061b0877a895f1c24257870c833f26d4222801b0a3611c414e85c1049a067c3948079018a32a237ac1610bed14e62b185388c5f1cc431740f58b7203d232bc2850cad1b8e1568ab88ba734ec66e412b8cca04aa09eccc5027915c62b885d2801315c4004400b8ae2002a24dc571093512862b884a08b17162c44446cd9a062222346cd191111124e24988888b0b161444440dd81ba2222071c0e3111103a60748888891b123444445cb8b9622222e4c5c91111125e24b888889331264444449189222222317c7330c5d03d62c880f48caf195c59442ab8b36298a102c2ab04091a2675282c882570c5409545b18b3621ea271c66f0b610bbe27182ee8a5314a45724687860a254229cc75113dd105e1fb84168173158405c43e58cd6299217bc5250a71025617b809484cf0f94133467b8cb22be233bc9ad03d919d618c8a94811b199c04644db8aca136a26cc66309b119c632f8d0c8cdb19b474d42518cbe094206dc21f01b519463648e888c970fdc530463d883a2db22c3c5871111163e2c78888878300c403d88ed078206d20fdc1fb0636007a31bcc8714462152317c6030c0a3cca09ec13d0d2108260e782088307060c79846158d12205210ccc650431184e52b803089ef120c23f88c281a3065c0c781951072380c42f80a110de0d244d7889f1606034456b86a109ee2aea2f8c189168d17be62e81308bd70c145e543998dda3aa20a2c09f115d011e58b8c5e8087011c021404b85620e64146832d065e0eec1dc8229009605120eec65503b90ede3be8bb90f2a06b208fc651023e005c1db81dc8bd31d341a38c9c8bcb0abc3b4405187b60f5c3a980508bc70dc416e82d9062a06d207ec6a91c61008e182802306ba2fc403682cf0e6a0ab415785430a82103c20080fd0ec20efc3d48289033502b61828951081e005456285430a7e01943fc8e54812b050404a80ac8bc3186c3b18bff09c9152e1a38a5c83d7048c0f5442f922231920d9c28915e206544ed81b2883f00b42b180830a96107c21745d785ba0b640d78dfe815702ac2eb446b815611aa260c08b1819122e39385e90e51085e28d86690e5904961508124827b1a3c06dc21d042e036c01f848b187204f20f3c4c103cd17761d4894c87b30a8418a83d88bb31ad43bd458d8cc61c9228ac11902a513f618a84fc89d7242423544df82ca158c5a18ef2893f198475044578312396c2a8443f85422fea214c3a1115d0f7665c82b305c50cee07f8368844b12cc29f41ef964e27fa04fc09f05ca07ae09389aa835b150c1e1806e8303) (ReplayFast.packedGroup 6 0x227c437837d0baa1a5c483839901e622a40f7810d11aa1dfc457878918861e9c3bd87b50e1e043c39986070eca02742ae82e708a211340e0852903ba05444b9410f90de0e6439b810f03de04341038788821f1004241843907e9025e0058879110e227c437837d126203e434b86db120e26ec1cc816d1ad2322c41c805d010207bc2a18097104904261be86450dfe239433a81af066613045cd40f9821224c204bc401012e31d2068c00b1dbd0226720808b173500ae362802a8017002c437407f855a1792015c74d068e34bc2158592801700ac0878b690312002c03f896910bd01fe01586cf0f35002e005884c80f3139c24d40378b2e2f12015c079011222640058ced114e213442f886f069200ac164805d0bd625a400387011b6e073444880d116060d2429a87390a9a1594412814d163e25b403f8259073616fc01b40bd8932106a044c00b005622444268079011202f444f85b90a5607d42b28178817b14ac44c86011b990226015889110de002c42685350e7202f407c8825029a02241cb8bfd14ee0d6c03f40f98aca1cac2a68d2f0106051a044c0f9001604546978381084a1cac2a88b4d01121c8208ac14701c60cfa07cc8c90ebe1afc3a6835d1a5d02f600585b70b16038c0a38d2f084a12da03fc5df16a216d203cc00b0056043c03c807f109a21bc4538ced10be2264448834901a227b203fc0790056002c03f884d10de229c676885f113e2264448887906921804326839d193a1cdc164889307fe0fbc29789690c32161c0c786a30b6e15cc102407f80f2043c015800b194a1afc3a6834701f20e444f98241049604542a8854900ba15bc05e80bf118e1c4c100809b105220ec45382ce80f3043c015832d0d7e1d34697838106ba22442dc852b0de201fc66287b903ea0fbc03c855086bb124445984b8865b00ac00588a7109a21bc44f8899112221e4300864d17620cb42dc8ad3139a14ac55e8685009a2e143b4877d06ba15cc64f432d913e002c426802b114e226443c864d1762224443785350452051c1a38d2f0946327c02e854d0aa215bc1f780a70b0e1b8c2db86850ae62cec46142fb8cca0bb60e286428453038c1188e4a821f00ac003410981c6241a07cc10f021215441f784b8805700ac2b180f904521d4428d85ff02c2247c479422981f200ac2b1800b1b7e21341548aa50156352c02e808316f628a20bcc72b08ba363207cc0f90a7200aa08ac3ef0d2503e60158563001636fc08a80f914ba0d1c0bc8ced146a213207cc1150056029c0058dbf0baa14d4426886f055208a4701885f05da0d244b582c901f2398c3c989008453158c20f8a29068e28d20d9c4a90b0d0456015856300160454426886f113e0aa45f981791c06110442f8abd11260bb40f883490c12027435041798a9215e421586231b190456015856301572d7c6dc402b82f204542b0800b1d1a15345a6802b021e0dfc04480aa805728a447c802b015505e608a8561001605e4552813282f315242a68b4d0461045608a8c571c06002c5344115845204540058dbf036629741a3884d10de209443c8a6916de026415481f105ce2dc421481790ec906ce0058115036621344378899104a228c7468a690d0e15fc0f88099073e34bc3c2897909461de20d9c00b045219cc08a8a290e9a03cc34b8f251b7e21344378899104a21e44518a6903661a1c2bf81f1073e2dac62f8b1a84530454005884d10de018c5344133909a226444f860105f5045600581330452045452e422980160454099874b14523a3411580e307de35742c541338016045409941e1821e04241188550826704cc3a5874d120e07840718e8c83c3162c1188d5c8267002c09981159d1a34bc25d88d9174e045425c413380161d2c3a684bb0dc2090c3f88a68801721bc005838d03c20f7c251837d068e0c1470183dd18aa1d7c09980cf8772226442f88910562157c196852b0b72033c39b82290c5d04ce36584910b0e12e409986f30d1d0f76005837d07be00b4005838d03c2128c1be8347060a2244025885e83c3382c0f041f190f210ec2e18a4083c3002c1be8e8c83a721e43268898819b0e5c6368e0280170334726800a819b002c06681f103a61c5c2a6855108be0b7416c832303c2190a0f8c1f110e508c625c8aed0b1507c62b0854c819b021c0668147890a21ca066c00b010e02e4005856108d60694693874d034a090c4fe402d913e226442f852b0671002e0a38a5d0e9a315435f875f1c1628a40438697005603cc016830505761f5c2a685511a2617cc2f383ef07ee04442c381f1019a0ffc7928e030dae002c01c82211dc21ba444c87090e0e18841ee87df046218640e784690e621294256858083e308645c6880b03c207c430a8642871f124c44241478b1221bc182874d0bfa1a5c1c78f251c1622644128879114636e444f8099081a268c146818910be303402e8c23015e02540a384530e0e1c3c3758c428daf208442d45898f2e1d343a5875f123e021c2a786d70b111e5e3a587970ebd138604284e087bf0e341be86d908560f7c2a8491189d600c23ebca29010e0b7416c81a1064516260428c710aa230f40068589036a37423cbc6cf0f2d153e2b7854c89c310942a7430f891a003a182c2f910dd0c063eb88b5114903c637580f10e0e2e5c44c869713a220e2031c8a310f2))) (q (q (ReplayFast.packedGroup 6 0x904412856b029a0264058855d0022006421b8ce307c61dca120c3191a8107065eb8a9f0c0207041b68acd076d01162a08045167d07ae0c9861a825325fc09441c18d4a2ffc30d41998046001a0a3c40b0802051a094cbb10ef1016e292859d1d25008e02d8e0900450426332850880b7008c47a805a81f3266442f40f19102180443f40d18252162a02dc05b017f002c044c8871132227c4a0884c80b717f4011403597b21392011c0350046016c6df8d3b0b66211202dc0350046022405f886f0cbe217c02d8e911e6e213205fc089006a1b14011825d084e14ea044c86f0046112c2ea800b0112380c44f88871146271c42f82b10e6e224c46a8bd7051a27e473f809f013a041c3b487650ec21e943d9869f017e257c0e040898016221c4e388a3113e0c94011844b0112043446a80d1109a0aa46ec8bf115ae041c07880f90902170c6158583013a13e207cc39f01f210a2078c2a917e223540868e5301e2300404e869d08fe0bdc2cc8bd90d02170c59082550e15041e3768b270b5603e63c487650fba02745c0855c81a3002c4e388a3006a34ac30680230baa0aec1be89310d2e241c068895f1072351c2d983ff0df201746e440d181e60df437486ed164e16ac3c287a101a20e5c0668913020e322c37c8dab01be09bc221889c81a3002c44380d1014e19d40a889e51071034641286f9119a026402e82b517ee1572044c0350046197c00588871a56034404489070e8e21340c080e302c2044402e89051596150a044c37d01f224c419f8e4701122e6a068c74d1daa0972044c6d912322894006849d0b1d00d643782f901a2002c44c88a30c8e221c4e38089006a07bc35786ad10be21bc7018bd7056218bc4cb40898112226406881090016228c44380230896175442f864710de380c5eb82b1013e09643568f2a8213002c44389c70ce62c9c084414790921de2084c85f048221ba068c86f01120344453884506220df472b882481a3002c044886f1146226406889c7064a002c4518647110e21bc011844b0baa051c0868179021209642e181ef18562e0c34b86af08c60274268843d126218bc3cc8761109a034c0c78c25108615f2084c1470016221c079859d1176266c498806d1099034644389c7164e0c943398739028e04340bc8c5f05020e7c1318a4d07722f6c623873306da08dc68f40bf85023abc5ed8e62817712bc12540898112002c05d889f1132271c6768ab281770224011844b0baa002c15d886f113e221c4518899138e217c34c86470c02268c55982b71b7225fc20489890f521f9c05d85070dd609ca05dc70f13ce0a1c0cc40ad8c0222fa044c00b011202b405bc89f11461a6444c40ad90de227c44388a31132271c42688a70c02191c6dc88bf03de065c0c7839915661024157807f17721e240f58bd6811324c40058a090d2e0df4011886f113e221c45188990c8e268c0c48c0d05ae29e404480b7017e02ec1ff83191072279c27a85f708e616dc5c74023815a228c01180d10212380a08ac501096a1c3a084c00b110e21e406881eb138e1b1443785d5022a10c408483c314ba24c41a3884d114e24340f88c43077e05443d0839f0f090426005888710f207ac362865310de19cc1ff8b4713a20624422883903e20a240eb81dd04c2114c62f870c81a3002c43781091d06198406841098016271c362888710f221bc08a843104ca0f0c52e8931068e229c1dd83b903e2042462142658d8a21bc1ff89d101a320e42a58ace815b034470180ac835b124470a40ad81a2008c2ea885f0016209c44c8887114621e44378739138e3724132865307860be41588e7f0086027c056817903e2310c1058f2b1c7a1abc1db40ad8ca60f0c0568737035a2ef43c8426590f22264443885f0ce638e4120c2f90562293404f8c5e81a3228c011824101a2002c4138899110e21e4329886f138e0f0c0f58147073e07c4159424181a20c9400588271132221c43c886f0e72271c6e483c3028e05e432982f903e204346218f2b07721abc1b6862f058a267a0a3c241028d03460058899110e21e43398e3901a2099444381eb18bd034643c800b104e002c068886e82db200c37740d19132221c4e388cb07860be471c86e9064a194c3398739028e05e40868c4318be0ee4526826305520344141836c828f22540a3816d0b9617241c080e31769090637e86fb055a0902159c78508c63caa156c5cb007d09667958c430d5e092e272870c828f090444a814684831bf437d8239807e03a42c541798a4a1044563416d9176233a0a3c58709221264697803110a6038c47c41158d8a22243a688dd092234ba068c73305520acc6d482388047227c43c80231146002c443865310de271c0688f2d16c6217c4378e0305f20ac446a809f17ae043e4498f3281a3002c4e388870baa2c9c37680d08213171408b89aa81a3217c4378e031d1a029c17c82b111aa2f5c4fc809f051a224c17a85ec812f1674400406381c634ca011c0970016213443788a7113e271c44388a310f2008c0688063086203c6154810d11aa2b5c6008f3281a3227c45188790ca6034443c843b09f611541ff80f081a321e44518887138e227c2ea865300460aa404f88d5112603445b18f2d1e65034637685ab0ff61d9404e89aa812f0344695800b0212228c49888790016221c4e380970862) (ReplayFast.packedGroup 6 0x2c1da8037005620e432a85b915ae14ac4e6809d1c3223543b280490b5621e47948b63126e2d9c553403785522244443852501ea1cda015c02d1122228c00880150092227c01380a710f2002c1da89090b7207c434b852b126e2d9c1068e190dda2d52013c011113e36fc00a884d005a2244451800b076a1ce44128239004e20e404d8db7064219540c088790a0a004c33d887d07fe00ac4438ecb05e2102c1b58d5515c6258a015c00b06ee238c3a68551120e2d3408580510681009e4268825002a009c44382f103122094426888700d6198431883ff1b91009e11c8011002a0124016800b1212241c2b78229088100665f788248023005401686c5002236546db401180320054362884d055236fc01688910016066418d8887004e07043628749011200b40cc8891114621e40088e82804f14942c881430a7d006600a8dbf109a00b4412819b110e06640158db6802b228c44c8647109a00b44488dbf002a227c6dc8019004e221c5b9804c804f226444f889107fe2bac34c82a900160ed42a48c9d0aca21e4282840d03ee040c7084019909a226400a889f1146191c0168699015a063c5758dbf1122209400c8887045e3b2c0268e951aaa149c6204019904a213444c8015113e228c323802d0d3202b40c78dbf1b720ffc5d88aeb0552224429a80190bd215445048b4d1962162c25c84e9187500663238ad7004e2acc29985310ec21df43e980370a0a104a00ac8a31132191c426802d055236fc39c8053014e032444380151072026c0ca8309155e0b1c436885d00da04a200ac02d1132014c06488870032029c33988a30c8e21341548dbf1122002c1da831b0112217c57f801510f2006c4e384ff153e199c14a814b02f21a5c357846304ce2a9c02d803f140201740ac8785145a023c5bc417983de0114384414b839a09f451b8ca7044e1f0a02dc905184a185c2ed40158c8e005439b8a9f00b5032600c88a3109a00b46df8891001602246db81cd0636032426d872b02950326323800b076a21e428288fd11fe1d34514869701e6057c041811103ee016420688470185006605388a3109a00b41548dbf11221ce400c88390136065418482c701fe032444389f502f221b45df40c9805a2134154801910720c246df8195058e03fc05388910a6a16e42958b3b0e6e2e1403886030995006633988a30c8e21346df80c9110e149400c40c980160c6c0538673109a00b41548dbf1122228c1da8ab5139a023c0e884db0aca006c06483d1145107462958e190b7221e40f8850516ce24dc5698045046a2a9a029c02d0472014c0448db680a7213445188990c8e00b46df88250472022442f81cd11220aa45348099074a0e8c1738053001623f40e888ff130632e2029c52f00be2dbc1948052847320940168bef112107de28282a90c8e08343878a4d196e1f0a0f9c31b0cc2162c2c38a331b8e23140af856900b2031a0e0ca5d00160d1c47f82c7084e17c2008c5050382191400881f31aa6116a0f5cd950452241a0e0ca5d001623fc1c483cf11e212443d88e8103ed066e2a58eca83331b14484800a80c7002c1bb80630b15065e1fd822a829b002c1c380871451052e47f8a2882531cdc02d8bbe823322ac11c408980160ddc044410d8b162a0468240898a16225c514402d8016255c01640658636234a02dc40f13422ce40328bbc805b002c556802c8033043402d817905521cdc56a86030c5e065c35782c7059621b431083510a7a1da400c879d0fc6170c243402d825202240168957001500b608c800b0eaa24b4556802c82530e0c005411980161d544968aad0e92255c3a5824f1d1623fc3a283f8819b14942a0853f162203342028d62819f1dec3c08429115e1eb417181bf033503362928b110a821da427b879d17d502fe2de81190bbd01a62c880690a7e16e44ee89d7171603345554045949a317a021c3230ed9008e17c839f149a1ccc2f040199622149429f8409170a0c1c022400b8332006400581290d7e02fa005c12903320064011800b0e7207040a68b1d064a21bc4438891113214942c882f90a8214fc10584110086052c5dc834b019d07066df86730e0221bc4438891113221342928ab70b220304154806d00ca1a2429f88c106b6104435d8779177a186a0a6c85f0332053400c414b82960d341dd41298032066401180a1025236dc00c81990d7e1bc434784910f9222cc5e48cc51a5e0cfc48c8852835b1cd46058206829b1afc49841298332006435f86f1035a2eea066c5a31515012e4ef806e808b149402240198096066400c86cf017f008c0058887112214942c887bf0a7d012e06680bf03320064367802310de224417c8b69139e06241ff89a50b461d341a38b95009635dc42640cd817e21bc0cc80190d9e2da40c480cd109a26744e140cd926203e205fc00b110d01360948bb10c022b540664019817e0c140cc80190016008c44c889f0c0221bc0268a89110e271c0fa824101f101364488887113e226430089c7135603e444c86010e6e013415d88870e720c9446a82e1038103365708737055e2ee42a182c11b2102c630086a503d5006600588871132227c3008c1110de0be4011889103321ce44e3873711aa37642df80f9056221341be8f2710f2198c00c8a8903820b8421480cd0aba2fdc6638e06803321e44e38891039a)) (q (ReplayFast.packedGroup 6 0x16c04d80558b4e12e2027c6c106b900460058055109a00444528899116e191c35589c500022f9c39f8367009e12b42588bed1b522c8c38786210e66096c104828b0f820b8c65e878d02460e9a027c00b114a2f9c29a86470e0201f42ea8337116e1aac3bc804f0552018c25e870880c71e044038a4d0f86289c377404f832a2bc45e183ff0e662ef418483af01d5005e358859f0e790046005884d002e229445188990192224403188790c9a00045c88a5110be004433280a1113e29ec18086010a1e31fc201886f05521cdc3bc8189031e07ec3b081bb009e32f2008c00b114a22645c8864d114620e4008819517da307c3c0877d00fe1f1c163835f10de07640998d8e80c7002c06488911132228c452884d00aa14d422580cb039a028453f889f179e1cfc30082a906be0d941b388930e6e27a4437852f0b5201b40c2877900c62094534878d0ec2042c5a083a704c2097c0bf40cb8016032444888991146229400b884d00aa14d441c8a891b6e06545c88a5117da1df43ea8a0d0242057a064c00b1132228c4528017109a015429a85d5019221e43268001066e2e4442f889f0196028434b88390e7e050c39e40c98016015400b88a3114a040405080c901aa29fc41e41018016015400b88991146229442680ad10de040445a40d784ce035a083c1070e49035602a880d1952199406a85610a3603442e4803f038e0a5c7718955063e07fc2308d5c82f329fc39f40d181a217da0afc75d029b1a5c53f86f10d221a3c0a5866319f23924284414b8d22203c39382690545050e5f68352820301542ea85350d2e29fc35b86b501960404676874114922cf2077c6f10d22198c28d808d0e5203bc67a40cb8de2099c3e48bc9198a0ab4429409b81361b0452c822b01c6032a099c09b0d82296469885208253126434a41218d2e026c53f410b831e183c15e898b0e6d005e00b88a3014204ca083ccf90d1d03d6332869714fe1bc467f40179132002c42680550a6a229441c8a89032a293c5c88bed0f021df43e387d5002e22d45e18621144628340ec873307fe2244009830901d7209402e8be8802f002c452883917222fb4527877d032a005c437835f09ae258462482c70b2a187403f88910806158443c40178016229441c8935113e228c37886970d1e11f45f68b91149e1dec3ba87810f8e1de40ca8535076a07640758879002e02b41d78891177a0caa075cbed1722293c3b7879f0efa00040ca8c1f002601fc3718309058e14c439d8bea802b198c28d801481ab158428d86650036067c23d84250cdd032e34584f08193048441b89768167040c30d8da9046e2cf2056c6630ac2094c6f4801d195213645098299007d023628d858c80db01b4046409b8de2236a044cbb90c3d01b6150831b0c7901a61b38aee80c714b429780290ef21f643b084130165016e0718a5911650156443889900a221346df8b91192a271c0ef82a91bb2014e04f862e80a3002c452404d8c0a1cfa016c5870932214a015c7570de2198c28d8a13123a203c14c803102c6213c40482ac804f2a8c34140118016229444c883913a6227a005c01112a6002a00cc72d1dc6144401f40158ac211ea008c027005a005400c800b00220e1c0158025004215a4699831702be0204065402b803200ac00a883905fa009c01688a3110e2244412801d138e13fc2b58bb701321d4c2db85bf183210dc02688790cbe11e46728586809b195428280130cf6195c1ff870f11ae0772015c027005a228c00c8891110e14943068068804f00644878010803300b401388871132005441c82fd1146191c0088891001600ac01288250032227c6dc89a312fe02c42048899031a221c4e384ff0ea63ccc15a8c268033002c008802b004a20942258019005a009c4438899002a20e417e88a31122022442f89c709fe0ac45db8099119a2a7c3a985bf18322de43c48b7d0fba064c5c08d1e805700b401380151072228c00888910016209c43c8edf0a0a19ec0758824803300b4013888711320044448800b13ea21e40128018804f226400a8839005a228c323800b00220e1c15d874d0d2e32cc412802703aa227c0a6845705b9009e41c88a3112221e42828f050cf50056005846f00230054426802d1122002c6df8011004e00ac0268839013636dc1bb8051110e014c32f805500ba1d340058377120e057c071811080ab0aa400583b50e722414164818903220dac79d863080a700b400a8011004e00ac0268db71146227c41c8dbf109a0144443800b06ee224443c874d0caa141443e8abf00160ddc1548697120e083438780f302be038c375811100ba24145a481cf16260b8c0918cbc80a301240f5404d909a00b402688870016009c18d802b0022227c15480151122228c3308051089619b400d81b710f607f414a89c709fe03cc0af874d00aa1a5c06a803b00a6217c07c83b31126235408383d704fa1c2c27a850304a201041024053845613a40314051802a1984426802d009a221c01580270022227c44888a310f2271c27f8b7300a218b40c48cdb0e99014632980a700160ed434b820d03de1bb40f98b55126501360058027063600ac00a802d1122228c02488790ca6141433089090d2e241c387838b02be020c13e83b10aa2068c01bc4230d1900ae01380a70022227c42682a9002a183401688911146) (ReplayFast.packedGroup 6 0x2fac15f813f01cd01c601988a300ca20e45f380670caa005c527876f0f3e1df43ca877b0ef2000429580a7002214d402481f105521cdc52a88af149a2de451b81bf02fa02740eb80d3166a01c41f982c90e761602033c84d024a059403280330baa228c41c86550002217c5f382a9149601d443c80df138e221c0338c93019a027c45787f516f228dc0df85c701d9037e45186551496000442f85d50a6a158c084854d0a9236b402e83ff0e7a241459e8115095a332203ac0331146019441c865514960aa45f3800110be004409285d50896012444380cd013e019c4578a4d0175019e4e380331146019441c8655024a131c61581ef0bba023c34b8dad01ae172c09d4065909a0194008866100660494451882500022f9c42f818114d221e4154809900ce32f42a981bb01be01d42bf801703e21e1a06fc9c7110e324c0938c2b0f0d01d645186530baa14d40848dad113e1cf459e84ad16c612c43748a3108a901964268011024a01940e68033114621e432982a9149200045f3885f00ea14ac00b81f1157a037c3bd80290ef21f943cc8a55115e29345bc8a37013a1c246d180d30e762e1c2c0407580ca21e409b8075138e221c44f8c93021f027c08741378636198431281a3053604da0b8c6b3050a1cfc11b864882bf1ac4280873d096219ea073c4d3055501ae035828f01cd05265268bdc824b00cc03e40ed8d0a075c04e8b3481bf30c40bb873e817722bc13f80ba819b2f9c5f28c950ef502464068889007d01d618d816506e62ebc1ba8074810710ac24881e7098900ce6df803280d31b4c51080308067020c019806900a20f344264069810600cc028884d110e166c4b28051109a020c019852b0552221c034859b01da0c940088091024a037c44f88e90c12052435480cc8293166c46a8f35019900ce008865d0106024456f8049029205c40cb80df063a00cc0e080f311ce00c40af81b7047e07b20e0c84d00a221bc43c8839104a227c4b0835f01320aa463a859f15ae0bcc02f8b34836f32a40248adf0cba1b4c47380310f5e3bd412283eb09de144c6748cd6806701240108032832f05240088adf0106024430683e501e606dc028884d10de2094050896106be14ac04c82a9113e167c39f88d50abe0bcc3548c2b019d05c60a48011009202440b88021063a2864019c03315be19742b18c7302c21b4c0188ef50c4905c60a48e03002202440db8a688293004456f80910eae05240ae817101da1f6c1d58d310ff105c656f8563006621041f240338ac6012432e8021006604dc3d78ef50b750526048875700222b7c0cb8149038234c41e586d302c62e840b8803f0e3e213c27687ef04de173419e41c18292004404881970642024400887570cba014460e86970da61cfc0b1834707b625241f0414980220244041819719521d5c56f865d05420f940a4872d02c6144c01f8571038e341c60d84170aa21734619419799521d5c32e813700663c7a0b8c32107c1032e0b880508107004404880ed101a020c0cb801f1952069c32e81d1007e070418f81d501be076406580e303c2391a0ecc58b0b0e038c79041d5838e3af20e8c65d0a2617240ec858b15be038c77d41978a3632a432e8197003a09445d280df07d600c4071822b03aa162a0cbc0491952074401f864b1dc61af436986d1032d074669185c9071e07144294083901a020c0e881dd038332a432e803f0382069c0ec80cb01c608ac586864319d209bc1a240cb8cba1b4c245826b052609a4065833c83bb19742e481d98b16161c0718812838319740e0803f038e192c60d86d3161a08aa0e0c5c90cba07040fc41d19952020c0d3865d0a36159c33881d1174a0fac06f80310dea08ac0eac5c9093907462b3851b0cba26d400d844508f600fc0e3864b052e18a463b41a7901a1d5c32e8ca9034e058c0e841a78eae197465481a703a31b4c39287270a322f1a0d3c75706ea20243f541258eae0494698851c81072b7c2b180330a9a2bdc3128083034d03b60768050836f00cc3de862482e3000442f4091912205c40488051109a31144374171812205c40e8419f8de2052a0b8c1b70122004432e80df00a221346db886f06be30c40cf8170836f02440db81d183a201420dbc09100222b7c1f28051109a0284437835f0e7e1a5c4e88001036e217a048c091112105c60c488e681230144008809101be05c44438191109a227c4e385410e821cf435382bf0476137439b41718122004406f817103aa288c34b83ca83ab01241e582290da505c60488db681bf053c3e88afc8123037c4438191109a02843a0873d192a0d94048889f0d4e271c27f810f91aa043a06fc0110cba2b7c1f2884d0142000442f8d31033e288c34b87af13ee37743db80df072e05c4682419f8cba06dc0cf41d18322207a0e7c05b0b1e125c42a41c1912e1b4a0dbc0e30461067e31881890aee24120cdcedd0c250426406888912b600fc2ee8ece820f1bc45e4868f020e33e4084400b80163b0203ec00b00f9038600580e08333002c768419580161c520c8c00b1115063e0058eb4830b002c13a417f80160e4a0afc00b12b904b6005812c8287002c6cb413380162e72091c00b1755042e005875a8203002c3ac40eb80161d7206ac00b1045032e00583948193002c372409b80161b9a03fc00b0db901b635b85d880c7)))) (q (q (q (ReplayFast.packedGroup 6 0xee01588a2806b1aac096400b800200d434b802b0896002c01d807f09fa1cfc39e810300fa175442f8839113e228c4e3888706ae19540f785ad05621dec04f85ab017500ee000800b006a1a5c01580ab09fa2ebc36486c701e630dc39f873d10be20e445189c7110e20941ab8655007502ae000800b006a1a5c01580250e7e1cf4081885f06ae226445189c7110e2094060803b83de16b404c82b10ef6027c5bc88ae8017000401a802b00921d9c005807f004a01f403580b9042a06940c381bb10be20e441282b11b1100d601a80ab0076221c292859b047a14fc1ff825c807700040558035007203b432f825d0c5a109c20e81b1035200c403d868d1a0a2a04051803b13e2163a076c899113e221c30080f8815700d4024802b00fa15840554035807200d4076852b021a09741ff88a1110d043601580bc81db00d401c802b009202f642f88991146209429589c5002e026415889c90aba16845bc82e513622df201ac001007200d432f825d0c5a1944213841d035200c4346807b021900d601c80bd0056112c076864f025e175442f88991146271c44388250d56077c4d881ef139600d4158877b02920512097c02b00f903b60648001062a23ac16b80ed034203be0d583c0817b00040158049017a032403e856102ce11ac10a81a503161a42064c02f025d00e60128000805700ac74680390d2e07040158127000205d428d802b0382032401c856701de1a5c0eb86d30ce20584040873f068e0444645868c81df1a5c093800114b202040b086bd0d2e0eb437a85cb0b9217fc38e827b0f8a333206cc9cf07fe14ac5fa803c807300ac74681750056032407786630072075c063ceb3000100e600081750ace00ac06480ef0a36198c0eb8ba5139e2bdc3388031035200e40e8403d8a7e371201cc00102c201dc2fb803905461ca46548cf701b2031c1688110807300f401c857083a31a3411840c982ea198c0ee80a103a2006e000851b0ace16cc18c801b1dee11ec26180c883bb05d406281d180563a32062c0010a36198c2b38319003626d46b584d90886074403b80c4838300040158175009207040ee81e10246079c00e8323002a109472180c883cf00040f3824d049e263a0f3c00109c200c20f0c1750056070428d8663024a007400a8a6b084a078431d872883c300040f080010a36198c2b084710092059a068c0010a36198c2b08b3300d6382c2a480b9034a0c8c06884251a4e31842e5824718d5078612382451a4d077600085611666296407741c182ea012401581c103ad0766000851b0cc61584238804900d6071417d8e450a92059c230887683af29fc0d141d199521e0c01f40338002146c33185611c160344599806b0b9600cc05c81c51952061c14e82430915070628d86630ac211c40358001009207140d08e45030e08540b341bd8b961f320d1cdaf10bd055e2b0851b18a22e4c2ff81570ae100ae0008175004a02b428d802b09fa007412881a30d2e1cf45fa81b78002198c7598ba50062058c3ab80ad032a2024654803f0532085a0d1c0010cc63acc5d2803111d602940b18c1d15ee06a41698210805700040ba8025015a00ac53f823d0e7e0d1c046801d032e2fd40ca41978cc632a460e8a1302460a6414f8031007e130c2ac41958eae05742e58ca08327064c1b4408d800225dc41b8e2e80571d5c05686f10056023434b819197ea1cf2056c001015a1d9c67e41818c6e288c432417582ea064410186970302113c4e74181830209b20c8c1750092217c0c88a7f1b5d06460ba8049030302840bbc85f01d621bc0a68c8682eb198c0ba885f02ee22444a3888682ef224444c88870322271c79141758002198c024802510be209404c82b1119a2de44488899074a2a840ba823d14fe227c2d4873f0c0203f4193877b0cfe1a0c26a88ae82eb2a845f081bb0de202840608643107217d421b81bd0aba262c3988e3b0ef1056e2cd86b30e7904fe00188828277216c4288be500cd04de000866b1dd901c62cd852511aa249c3548070824f049c63d8850824f1cf46438194824b382c00041158022215c71d8368821724fc00040ed8002126416f40d3806e033c36980d301bf000421584230c4e2702069c0010c6615441f4800f0a3212345b240378002058c1c28087022215446458036819f0b3400040cd898a0c3c2a840cb805e2ebc2488d1081530b5c000409d84760894033407585721d82038c3570e8501ae000856108d5019e0088c090676301a019c00103560684488401185760006426805100ce00cc00088b50d2e0d7c008810b00fa032c443874f1b5a0aa406b82670606172c0ad88dd1d32147c2fd401180d600044538011009214d4033835f0c1a00cc03e85d505521d045248c310abe182c39f86b1167a2af40f88175019d01ae01988a280cf000443740658b3e16843bc8abb0f1637aa02fc6c70922222446e400180a236fc01981250baa0ed4008806500ce213445188251072000444380cd192a1e8c035818110f1000601988a3109a019c4128be700ca20e432a800110be004409285d5076a012443c815f00e207c4527857f0ef61e8c457815304fe253c324805f05822cd40548abc80e314d42ea81091b5a1cf45258b3c80cf21340338033114614ac000801717ce293c014876f0fca1e7c03888870b36301c6048967134a) (ReplayFast.packedGroup 6 0x1160008059001602f400683330dfe00dc33988a310be20e444389c71b360ac40f7809f0089016605e8dad017a228c35886b300b1012e0bd804a80b30004005800d0666008409785d5006e0ed442f883910f2221c54982b1013e1dbc3d3815300b22d1441240598002221c18b816500e2030c04780590f9626aa038c00100ba02046e483ff1e222bec065803080af21d444d8071110500de02b8697025e04940058036808b01140be40378e7e00dc39e859f0b42217c1ab81f10ef620945a7899480af00040088057001a04bc092800b19a600dc2ea8535076a1cf439f85a10b3e217c1ab877d0ede20e443c88250f2a1e9c00982b10a2a01ca02bc001001a04bc00580bd19a636b4029800108560ffc092805711da228c0c4883910f2209433d87050c91015e000842b11d6108c0438547001e00c40d48db505ae0f541e98b0680a70004788862b0c6615442a4800f07d20b4c16a848f022100de00080bd0016003466980370d2e1cf439f812f1c16175429a8056806f00040978e0b001a002c05e8cd3006e175429a87cf0266037c0648f110e7a1cfc2158031044e014a09ac83902be21e2099c0010aa2153431388ee819300340978037017a03246d640df8002003c06f8ba316620fa416982d5091a044610d8b64819300043e780c9022200c406f82150c7209da097c0bd00f904b65488000822b000435c8bae822300041f4855081f320e432c887881db1d5c00080c10042271c07686d3070a058c05d8ca10b6e07d2076c65d0c56371c07640bd817a03e40c8800d01f2197405e86970c560ffc5fa8703110d03e6006800b017a030401080f90e7a1cfc1a380e10eae02ec2b68195105a1b4c0b185f9021b16dc6fb40f9817a002c006865d0d2e18ac1ff8dc7109603b632e862b018e1d5c41685cb02ba06f4447803081a700443a0833b0a890306000865d1d4102f6000800b001a2b7c475865d018e00c435c800115be23ac32e80c70062021c6458c37017a20b40b18212817b000432e80c715be00c4043854e807b000456f88eb0cba031c01880871916034c16c854d062e15ba01dc65d018e1bc40a78afd16ea1ec461a8d430c850036006803b026600ec006803d00163b7a01ec001007600342448347007a32cc01d80bc807b14d401d800d00163c9424483b5007a0d5c53f873d018217541a984b11b71037624a8000818301f401dc03b001a075a05fc0010a6a180453c80b307fe1754548407590c21934433403b807600340058075052202aa05dc0010eae0c5c08e816505320a7c40483db007e04d42e580c308da02046d940ab904e29ea03ac0010cca0c5401d800d14fe002c39f834700ca1d5c21f8e2f07b2007c0ae8d9f0cf1019653f804181c21cf201dc03b00160a440068a7f076a1cfc39e803d02060d5c44c889f107229ec63f833909620634264403b8002003453f873f068e32cc01d403d94fe08f439f810310b2215c3008da9022900ee000800b003e003418a8665054208040c4889910f224bc44f400d80760034339800b10be21bc44c887912160d3c643852b0d6e082c01e8603080610e4342857507e900f62d0859f0ef201d4032403b801600ec16d800c8077000401d800d11463b0c39f8347196602f201dc00d00160b6c000800b00560ed4006803b0baa137c42f88791072209429582b1135202642bf80130b8631d45bc84aa807700344488899144616542dc8a050bea217c35b89c90bbe0ac405f8aa6801b00346fe800d00163c9401d86970e7e1cf4081804110be0d5c4518899110e209c5f2803c80830004020800d001600ec34b873f068e1cf429a8cb300fa175402bc85f06ae014e1a988a310f220e40af882480830004008800d00163c9401d86970e7a1cfc08181cd0ece228c44c8887104e2f94302403b801a002c792803b10be228c44c8887104e26c45f286ab152600f630c82b100a500ee006800b1e4a14d401e803b0dd2226445189c50d562c8c646873f095a040c59e85d500f900f600080c90929003601e800b014202ac05d80410d2e1cfc1d683471d1a000452c888902c202040888057001a1f1416e405794b2037401f86f108921a340e4827b0e32190a020c03d01421bc41338691198e015c2c58011007a380c37887c904ce028405580bb0b6e172c6f1885f10de22644438df7138e01046518c8719021ad4053820b076d015e00087c90d1e124434880c1006205fc10a805705b903063e480dd1bc61a3205dc0eb029a080a055c001007a02840bb8e0b1d1900f6005803d015602ec34b8a59018203cc00582910e7e217c44c888710f220e441283571c6e1d8c0098bb71abe18ba060cd1b000102ee000800b007a02ac378868f0d22124466388eb05ba01744138dc88157000400583150cca0a8427988eb00f6296436180ab003e35e46b587b111c212641e040ab9cd2000203dc6f1117900f600086f1005600ec3608a590d8623ac0438d1b0a9e22242a887571a26058c770800d044209c40dc403b8002032434887c9198e23b4043830b001d00ae00086f10ece22f2005c02b001604cc01d8049001601ec2958bf50e7a1a5c12e83ff007901ee000803b0cbe19440058e0300f61a5c0d1407b800200ec32f825d0c5a109c20e81a9006201ec3468d0510be023c4c9403b8056002c0558e730d5600ea055c00b0345)) (q (ReplayFast.packedGroup 6 0x1b444340258042002c00d8137004a224432e80c7011e1a5c511804480db00040428adf18ca175a02bc001004a002c00d813700421974759804515ee273c04781a9024a371c01d823104561fb2022c0010d7a1b4c1bd80e30102322c5cd402580361c040538b2f008a009201cccd500010096012800b003600ec01c4025803600840058b2f0e02029c022800101d616cc01c86bd004a016c01b80bd00ee11643794039800219a45d28eb318ca00c40718081191626ea00dc05100361c04053800b0072015c148806d104e221c53d8003007501b60008e0b0071015e38080a700ae011400080390ace31c202bc039003600840058057151220e44378887192e00ec033c89914fe227c53d85370c0202c446a8c11177100e6033806d004203ac00580390b2a224201cc73d007208f2033c01b00da0a4438080930042029c44c883910de211403340938002002c00d806d05222a441ff83ef0972016c53d406d8036008438080a711322a2441c886f108a015c033c8910bea0384443819917661d0464b806d0ef21dd43f4811f0c2e0634570853e80af3934000401b80a2000400d8701014e015c705804480af000400d83190e02029c44885950e82000c1a38bad110d00e634b810680370144000800b0072382c00d803b0191013643f80f1016500ee000805b0972024424883588037006c01cc0390076209c44c88790c9a02840a140258002016c012403b80020c640058bad068e31940278178807300040108e4d11320384443886f0332325c5d986b50efa06b42918610804b087c47c8c650d8223c2010c05100020c5c005837105b20174642802513d6000418b800b06e2008416c833100ee00e40b2880d071e177401f831317bd00e6000831700160dc401082d9066201dc468848d1e5e00bc21083fd02020a941078159088e00fa012c00100420c5c00588d106e20b64198807708421b444e7402180a20004010800b190a0ed40538025007204fc02688868073226400080210076002c0128c85110e21e4008864f1c6e103c1da800b064a00e42d7805714fe12240338ed680af004471b840f076a002c19280570d561cfc58580678326181202bc001002238dc1da800b064a20d440286970e7e064c585403b80a2000401080b50016321444383b5014e00ec09f804d8b3614940058325138a14fc438840b02b6019a01dc001004202d4792800b190a02ac010800b00020dc43b8880480731d0439e823b00160c9435a840f01a500860288001001600ec642837100720084391811d05b602ea022c003110d00ee000800b190a0c5c1b880b5087e1c8c028402b800232ac39f400b80160c1401d800b0c7e000402281cd016a012c028801100563c9444c89c7110e21e441388a30daa1aac649804c808b011400581250c7d011603e802b801600ac182401b8002199472c80c514b2006a015c02b0077024c005402b8002002c1758665054200ac3ab803b0196011400f84770e5a1cbc65480570ece05742b68b42808b030407a8a15011900ee00087570542199405a84df122a10fc4758519147632a409c846c8057030400582eb01860334028802b007615bc07780450b4a08f439e869700f503be00084eb01b900ae06080cd00a200ac07780c994fe032444c40ef80020a84332807b09e629644758e68805703040668051005629fc0008a151965037e00084bf1521033600080c100160bac01280cb007603342b580ef0de2037a077c00b0076032c4c3804481bf0004150866509e623ac06f80ef0886190c0f182d681df0a8433284f30186030400088eb01de0b5a06fc0010542199427988eb018235e40ea8ef709b21ec401f803102aa240c06f84430d2210cc38d847a81bf11e438d8d3e81b334e400040cd8002030c060876709c629fc24a80010a2e109451180cc81ab1bdc286872881970bfc06a40c9913e21e441389e0818700040e28c82817b1a3c348814b0922125c79e8d708177000426f829900e602ec73b846c80e717241564057800223ac71a8e2f1b3e09e4684404585fe206201dc2ff103500de3348a16801b0004199876700e5002e0288057008a00dc0058127001a011400580370d2e0362005c037034600340058045007600dc701885f113e221c43780fd069e1a9c1588993065e2a4c3b78e96811f03ac4ac83f080e7000419989d5080e063c261801f0062092412786f880e3000433081af0af61b7a022c0570002011401b800d0cba031c56f8031010e01c400081810e7e0d1c2eb40718002003456f865d018e00c4043800b006e1a5c19980711a963a32038c0eb07e101160228057806e37f2022c001001a002c32e80c700762b7c01880870aa2108c0e881a91916326c57b4037806e011434b873d17ea00dc02286970e7a015c39f807310be0d5c081889f110e2f940384073817a228a02bc0450d2e04bc2ea8037017a003400586c90d8e228c02580570dfe217c4438825138e366c1588bb703de027c02cc7f30b8d015e61b80008097127c0004045806e02f41da800b008a221c2cd8c090e7a08ec09d804b0ce61a6c02b813e80970004008800b001a0ccc549859b0e7a302411d852511461ac462d87e10efa20e443c87950a7e301c5878401028e16c40c4804b0ed1011601b80590e7a1cfc081804510be0d5c44f88870b5a01c615889c7021d) (ReplayFast.packedGroup 6 0x22644128879113e29ec2958c7f08062acc0c68c2704ae2ac2056c82b10ce02c44344015815a010400d8043003a047c00a40bf808229fc004801b00861cfc1a3873d064602ec02e80bf01a202b60208a7f0012006c021873f068e0c8c05d805d0ba6018e088889e8087010453f800900360734021873f047a16842cf8d3b10de0d8444c8825010a15fc31740438a6a010453f80430baa1cfc39e804f06c20d4c2588a7a807f1b340e3838f007d010e0e6804114fe226444f873d14f218042588042809f002443740418ce6013c08680a1009e002c004803b01d60534020404f80161bc476e80090036028419180ff00360c8c005868f198a051c0da800f091e034a010c00b0042013a004c00b064a0ed4004806314fe08f439f8103015a032404e859f10fe2204058882e8193006c0048063015a007453f873f047a040c1da800b064a03242ea880d009a16b408e8233046e065c76b881d1062192443840c98012018c03240ad803629fc39f823d0206002c05583b5064a011444380c30b5a047411380c91375029e06284d90bb9018e3398009110e035c0534009801602ac1da832500c629fc01180d5015a1cfc11e8103022e167c08e82270226017405e80bb02b2331c3ab80ab030619dc0a48ca900120ea41e281230999044e53f873f00160c9411e81030b3e047411b811318fe226208bc00b015602fc02e80bd0aa2331c1f781490b0e0ea403940bf803602fa06ac063004629fc1da800b064a1cfc11e810301aa018c011801b003a002c05581170bba0ea408d812d023f0ffc53d411b8cc6348c26c8511088a072c23a85470179045e0058023003608f453f873f015603140a48cc704de02f402e8105017f044c05f842c8227006c153410581d2198c6918c1b14e6110c36640d59446167c41c8899111a02c6058811c8047002c055801b0cca0374150813901aa04ac2ee875700460cfa031c00b01561bc476e81130d2e1b0452c812f010e05640318a1b11f6288c1e481051121044e76e813d198a17740ac80870335043e081811c821b035c44340ff8d8204ba027c04f00b603bc1a18cc70201039e53f823d010a0b0a06bc5250b36002c192809d0e8214fc1b18361180e1cf425980290ede1f943cf8beb07ce039a064c08b017502de4e388990c3605f439b4005800a121a04ec59b013a1cf2053c00b003602ac08681ce813f0ea410e8148813b14942cd800b064a02743a040858b42167c30d8e3b024e05cc55e40438e7a1cfc0818535003638ec008861b19c21df4093856f0faa00142258412804b04cc0ac402382d20322010c00b003600ec087804f00b603bc06e8031067e021c0b5401b80a2006c05380230042191407f80250086047c09f873d0caa1192021c02501fe0084011801b18f631e2010c023016e175401080a7004a03fc295817b18f6218c17c873d002e168439f834706c21dbc3bd87a7008621fc0b08085105d010e0118021004a03fc63d886305f21cf42d0817b002e1cfc1b0876f0f4e1df43da87ab0ef61de429580b70baa029c021808592be0a244f384cf08520ef40a881170b8a156a021c73f06c20be43dd873717a62ef45178cc2804b02dc010800b0d2e00940bf8085004614ac35986b10d36221c5fa8042810b021402fc15d02a9009601180ff02f5008e0128023030e195441c4023804a02dc09285d50042029c422818700461cf439f810300be2f944378839138e0d844af82890ede1dec59387a708520ef40a88e63023626aa02fc10310c620bc2ab83611679008e0c38023016e049400d8021004a211400585d5014e1a5c35886b3110e21bc41c8dad192e0a2402f80d70ede03bc08980e90f4e0cfc0a889e2804702dc0928021004a17540c3817f013e1cf439f8be5113221bc41c89c70b5e0d8450589e700ce1de459380230ce605b204fc187004a02dc09285d50042218c417887f0e7a1cfc65d855706a500960128153013e20cc0c3409f804a054c0e680b7024a00840c08187031222644378305138e1cf42d685af0e7e182c0f780110efa2dac2048207013d062605b8125110d061e00d88a2830300940a9817f80363b120bec173024d05ee00d80a7027d03fe09280b68087010c3a04035806a364a05bc0210036001a037c69701ae02da021c0a70a8203fc014877d0fca1e542d8806e8003010c0004011802218120bcc805000104f609e800082ef23dc0004175849200020b3c6f9000105960e1800082c724f400041619e5e00020aec42f0001056e275800082b3178c000412b825600020aac5d70001054e20a800081ef03dc000414b86aa00020a4cbdf0001051e4058000814b029400041458ca200020a1c6df0001003e007800082772ccc00041398ece000209bc333000104ce20c8000825f08640004127802211a208fceed000104760088368822332b4000410f9c4a0002083cb8d00010406693800081fb347400040f580223492077cc650001034e6338000819b275400040cb92760002064c78f0001021e0438000810b021400040c591720002060c011033902f616e800081770b64000406f802201ba05ac379000102ce1bd800081570dc4000409385aa0002047c1b1000102060d2800080ef06ac000406d835e000202bc1a10001011618a8000804b0c64000401b80a2002c00d80210e02029c01280570006))) (q (q (ReplayFast.packedGroup 6 0x8c0018645001600cc075873f068e00440748ca90026153405d80bd0aa2119c0f4872c8027002c043801300ee015c01886cd091a106a009c00b01d232a400186450152041432081e500310046723833f1232162a007c0030c8a006c00581450d7a2e9401b80ef00620c8c052400d8036002c045802d0126000c322800b016a02cc034400980221cf2003c087019d000e0018050800b069c00540038012006c00182eb02a62042001c005000e000c006889f110e31f4451400d8006001c00488870b361cf438186970f7d000e0018007000a006c004860d0092003c00680351842209441c88a310f20a244a180170c16004c0ed816f0efa1eac06040358036002c1928869102e20ac430803510d5000e0038005076a00e401d8003113e31f444340038006220a01dc039076a001c3808003110d00e6005800900960ed4003800500360c940248825113e20e443c802f114600d600b8a3d12ce05c4087402f8016012c055865d15be031c0188087017a0f2c3148550800f001400d8009000e209444f886f005e221c4e38c970072228c6d68a3d073207bc1a38041006a30a201cc00710de00bc4438c970012271c002889f0036209432e8947007207d404c8c1918561fec2e38b79073e1fdc3f98733040e324419a83ed04c619f2017c00710de001444f801b104a002429a8049001e01f4451800d0baa182c51e8967026a0d4a007c01b001619740158adf018e0c8c0778031010e02ea003c0090016001400d8325076a012c412889f1072026400788870daa306421b8007114628f45f2811d171205c42aa86e9116221e2003c887003619744a380071121003e004804b1072001444f801b104a14d4024803d10f201f4451817102be175451e835312cd001e0db80ec800b006c004800b064a19cc41280070a56003c4378c21005e221c2cd8c0918f6301c38183610d2e3d1403083ff0ef2358c12e87990fc207c4002402f803620940058049009e21e441c801317de0264057889100ba059c02f86c701dd003e0038009003620940058325076a2fbc02388911146005c0178887181231ec00780f4805f006c412800b013214ac0fa8047009620e4024804d10f20e5c5b882e9119a06fc1038c52800f002400d88250016010c01d802f10de001c4518887138e07d430580390baa325c5f280990ef230ac02c402f8016006c0278323005e014c059808702cd014e5d78143006218d4041404f80e21a5c09b403b8cba058c35e803b01d6067a026c0ab022a02ac19e80c501b6286c02580530d1e108c072895a8087002c00481790d8e2ebc02180e300a9011e025814f0cba1af4378826f16ea05e4347864314be22b403c404381de0cfc19e80e31c1901063c288af066a1cf439f85ad0b8100e600d8141074202541dd8347006b01740b3402f805e023c069402b80da19ac085836f0da6009604381068007002c192859b0a4a3024001873d0e06272c008c4b301e9003e29280968013014400d800f0056002424483470022002c0128000805b391c039858a8057003c339810d0022006c007800900560c8c016873f068e002c020800b0036162c08c858701162f2424880fd013500b6004800f00161a5c0378bc901d200d43a0834714b623e4016402b801e00544434011801e0734015823d0022039c2cd80f08023006c00780090056122411e8103004a226453f8d3b039a03842ea804d0b5a14dc008853d104a228c4378c2903de0d845b5402b801e19cc086800b0056002401c873f068e00b4020ca5b12b601f4048821d1c8e161434a4039801600ac004800f0d2e01bc5e480350e820d1c52d802c806b024401a402b80ae237a012c009001e002c19283b5110e027400a8489047a040c2d6811d046e226463f889e802b002c00d809f02f21a5c39e85a50232024441f85b71d39003e004800b064a003c53f8015004a0ed439e84891132227c2d0859f0c0238ec08e4025804a00540078a7f0012006c00583250e7a12242d0859f015a0d843bd8839104a227c45189a70a5615fc2d54025802a003c53f81cd0e7a226444f860101090056007801b002a00941918063113100960078009002a122453f873d00fe01f400581170ac201ac09d80b9010226fc65a80cb00e60f1a00ac00f001201fc53f85350016005439e8489020621bc6dc800706c212c418640158156011407b80dd004a056c0bb8547091a13141fe841b0b0e0bbc06f400f8012006c00583250ce6003c01c801510221cf441c8899104a228c2d0859f0a561cfc0f7857f0082047431783b5064600aa020c237008e323201cc00f0016002400d81cd002a00e469d873d0b42167c39f88a310de0d8444c88250a5607bc2bf8b6a807302ac02280f701ba04e4012815b02ee151c24787b90c760ff200ac0091d89003e0058009002a003c39f83470072042403e40398016006c1918101198e20542f78695092204ba007c00b003600e4406809112b6028c10e81650252003c3bb4039801201f200ac69700de05e45e480e9023212e448c8491007100260208009047a2fd40208a7f001208f439f80430baa0134081801500ce20e2021c0410012019200ac041001208f453f873f039a03842ea804d0b5a040c02783611132227c30080b68013010453f80090036002c19280430e7a1cfc08180bf0b3e005405683611072) (ReplayFast.packedGroup 4 0x3724005806d026e033426181070036012400f8174801b003400188331145003600880030c8a01b4473800b026e1b44083802b0036022c0598163018e00346b489ba801b002c00881370d2e1cf403686d1020e00ac070888718f60032008c00303a6028453f801300221c040e68003089608f439f8103110e16b400a836100521ffc32d889f138e180446a8c11024e022200ac01b047a16b453f873f0206002c1928867102e21a408e80990a46180411688d50aba304401340138022221c00a8013008a005c00d80450016007c6bc80c30156016c03d81cf018a0d0c52c84350d162a0425383fd01b100560088887002a004e2cd8012802b002c055808d0896004409080150e79005e00580ab0036032c3b580ba802b006c0058121110e0ed419285a50b5a16bc6c9881b0e7e04741168015030a20fc3008683013223542ae8c11154500460088013814208f2008c0110006074c2ca80230006191400d800b014222442b0851b00d607642388057038a1bdc25087fd02ae1c4470b8025006100460118021047a008c00d800b004229fc29a80030026007c03a873f068e040c1b0801101d2038c00b85d5167a128c018829d0296071401f40178016008c010801101d232a40018645003603ac2b781b30b9e17442768a7102620bb414e82228027)) (q (ReplayFast.packedGroup 2 0xc407983b5000a001c295800b064a221c2cd853f00123022002c0030c8a00440638ba50062001c00d800d003a002c00280e30ad6029a007c011001a002c023800e800f004400680030c8a006c00580490dfe2b7c00380ef017600bc1914011801a2a24001400d801600340368137019a0ffc261810700ba) (ReplayFast.packedGroup 1 0x144000800d000603ec41c40018002000c00680f8800300140078011174a002c0778007001a006c00040058006191400880c7174a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437917 : (runProg 6 (evenMask 217) (s2437917,get4 s2437917 0) p2437917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h51 h58 h61 h63 h64 h110 h115 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u115 Z3027 115) 121) 123)
  have u127 := (R u123 (R u121 (R u115 Z3036 115) 121) 123)
  have u107 := (R u123 (R u121 (R u115 Z3039 115) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u43 := (R (R (R Z4131 u63 63) u107 107) u127 127)
  have u60 := (R (R (R Z4166 u63 63) u124 124) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437917 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1003,Z1695,(R u57 Z2493 57)⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,Z1172,Z1866,(R (R Z2724 u61 61) u181 181)⟩,⟨(R u6 Z651 6),Z1386,Z2023,Z2859⟩,⟨(R u65 Z821 65),Z1517,(R (R Z2301 u61 61) u173 173),Z3378⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4028,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1051 u69 69),Z1725,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z501,Z4163,Z501,Z501⟩,Z1207,(R Z1904 u69 69),Z2758⟩,⟨(R u7 Z701 7),(R (R Z1425 u91 91) u124 124),(R Z2061 u72 72),Z2903⟩,⟨Z873,(R u27 Z1540 27),Z2339,Z3469⟩⟩,⟨⟨⟨Z368,Z4054,Z368,Z368⟩,(R u70 Z1091 70),Z1773,(R u123 (R u115 Z2640 115) 123)⟩,⟨Z572,Z1277,(R u70 Z1947 70),Z2782⟩,⟨Z745,(R Z1478 u125 125),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z921 u3 3) u51 51),Z1614,(R u43 Z2389 43),Z3545⟩⟩,⟨⟨⟨Z425,Z4090,Z425,Z425⟩,(R u7 Z1127 7),Z1829,(R u115 Z2677 115)⟩,⟨Z613,(R u27 Z1334 27),(R u71 Z1991 71),Z2802⟩,⟨Z778,Z1496,Z2260,Z3317⟩,⟨Z979,Z1639,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,Z1701,(R u57 Z2506 57)⟩,⟨⟨(R Z468 u66 66),(R (R Z4139 u63 63) u127 127),(R Z468 u66 66),(R Z468 u66 66)⟩,Z1181,Z1880,Z2730⟩,⟨(R u70 Z667 70),(R u60 Z1390 60),(R Z2034 u8 8),(R (R Z2881 u64 64) u184 184)⟩,⟨Z845,Z1522,(R (R Z2324 u105 105) u110 110),Z3385⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4034,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1060 6),Z1733,Z2586⟩,⟨Z529,(R u57 (R u27 Z1220 27) 57),(R u6 Z1914 6),Z2762⟩,⟨(R u71 Z714 71),Z1431,(R u57 Z2074 57),Z2908⟩,⟨Z880,Z1562,Z2343,Z3488⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4059,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1099 70),(R (R Z1794 u67 67) u107 107),Z2659⟩,⟨Z578,(R (R Z1292 u58 58) u154 154),(R u7 Z1962 7),Z2786⟩,⟨Z752,Z1482,(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u115 Z937 115),Z1620,Z2410,Z3602⟩⟩,⟨⟨⟨Z434,Z4097,Z434,Z434⟩,(R u71 Z1139 71),Z1837,Z2685⟩,⟨Z622,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u71 Z1999 71),Z2806⟩,⟨(R Z787 u72 72),Z1502,(R (R Z2270 u107 107) u124 124),Z3321⟩,⟨Z988,(R u1 Z1649 1),Z2469,Z3690⟩⟩⟩,⟨⟨⟨⟨Z141,Z4015,Z141,Z141⟩,Z1034,Z1710,Z2547⟩,⟨⟨(R u27 Z477 27),(R (R Z4146 u63 63) u127 127),(R u27 Z477 27),(R u27 Z477 27)⟩,Z1191,Z1886,(R (R Z2748 u113 113) u125 125)⟩,⟨(R Z682 u110 110),(R u60 Z1394 60),Z2043,Z2887⟩,⟨Z856,Z1528,Z2330,Z3412⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4041,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1069 6),(R Z1743 u66 66),(R (R Z2591 u113 113) u122 122)⟩,⟨(R (R Z552 u44 44) u140 140),(R u57 (R u27 Z1229 27) 57),(R u6 Z1923 6),Z2767⟩,⟨(R u71 Z726 71),(R (R Z1453 u61 61) u157 157),(R u57 Z2081 57),(R u57 Z2926 57)⟩,⟨Z889,(R (R Z1585 u91 91) u127 127),Z2351,Z3498⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4079,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1105,Z1806,Z2663⟩,⟨Z599,Z1306,(R u7 Z1971 7),Z2791⟩,⟨(R Z761 u8 8),Z1486,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3304⟩,⟨Z954,Z1629,(R (R Z2433 u107 107) u127 127),Z3613⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4106,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1150 71),Z1846,(R Z2699 u124 124)⟩,⟨(R Z632 u69 69),(R u27 Z1378 27),(R u71 Z2004 71),(R u115 Z2833 115)⟩,⟨(R u1 Z798 1),Z1508,Z2276,Z3328⟩,⟨Z992,(R u1 Z1656 1),Z2479,Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4021,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1041,Z1720,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),(R (R Z4152 u63 63) u127 127),(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1198,Z1895,Z2754⟩,⟨(R u7 Z694 7),Z1415,Z2051,Z2898⟩,⟨(R Z866 u2 2),(R u27 Z1535 27),Z2334,Z3441⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4047 u63 63) u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),(R u43 Z1748 43),(R u123 (R u115 Z2629 115) 123)⟩,⟨Z566,(R u57 Z1235 57),(R u70 Z1935 70),Z2776⟩,⟨(R u71 Z732 71),Z1462,Z2124,Z3158⟩,⟨(R Z897 u66 66),(R (R Z1609 u64 64) u160 160),(R u43 Z2383 43),Z3517⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4085,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1118 7),(R (R Z1824 u44 44) u164 164),(R u60 Z2667 60)⟩,⟨Z607,(R (R Z1318 u89 89) u122 122),(R u7 Z1977 7),Z2796⟩,⟨Z771,Z1491,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R (R Z3311 u124 124) u127 127)⟩,⟨(R Z975 u148 148),Z1635,Z2439,Z3641⟩⟩,⟨⟨⟨Z451,(R (R Z4112 u63 63) u127 127),Z451,Z451⟩,(R u71 Z1156 71),Z1850,Z2712⟩,⟨(R u6 Z644 6),(R u60 (R u27 Z1382 27) 60),Z2016,(R u115 Z2839 115)⟩,⟨(R u1 Z806 1),Z1512,Z2283,Z3372⟩,⟨Z999,(R u65 Z1673 65),(R Z2484 u110 110),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3818,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1004,Z1696,(R u57 Z2496 57)⟩,⟨⟨Z460,Z4119,Z460,Z460⟩,Z1174,Z1869,(R (R Z2725 u61 61) u181 181)⟩,⟨(R u6 Z653 6),Z1387,Z2025,Z2862⟩,⟨(R u65 Z824 65),Z1518,(R (R Z2302 u61 61) u173 173),Z3380⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4030,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1053 u69 69),Z1727,Z2579⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),(R (R Z4164 u63 63) u127 127),(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,(R Z1210 u72 72),Z1905,Z2759⟩,⟨(R u7 Z703 7),(R (R Z1426 u91 91) u124 124),(R u57 (R u43 Z2067 43) 57),Z2905⟩,⟨Z875,(R u27 Z1545 27),Z2340,Z3470⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4055,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1093 70),(R u115 Z1775 115),(R u115 (R Z2643 u113 113) 115)⟩,⟨Z574,Z1280,(R u70 Z1950 70),Z2783⟩,⟨Z746,(R (R Z1479 u89 89) u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z925,Z1617,(R u43 Z2393 43),Z3546⟩⟩,⟨⟨⟨Z427,Z4091,Z427,Z427⟩,(R u7 Z1129 7),Z1830,(R u115 Z2679 115)⟩,⟨Z616,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u71 Z1993 71),Z2803⟩,⟨Z781,Z1497,Z2262,Z3318⟩,⟨Z980,Z1640,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1025 u5 5),Z1704,(R Z2511 u51 51)⟩,⟨⟨(R Z469 u66 66),Z4140,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1184 u8 8),Z1881,Z2736⟩,⟨(R u70 Z670 70),(R u60 Z1391 60),Z2038,(R (R Z2883 u64 64) u184 184)⟩,⟨Z847,Z1523,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3386⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4035,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),Z1736,(R (R Z2588 u113 113) u122 122)⟩,⟨Z538,(R u57 Z1223 57),(R u6 Z1918 6),Z2764⟩,⟨(R u71 Z720 71),Z1434,(R u57 (R u43 Z2076 43) 57),Z2909⟩,⟨Z882,Z1563,Z2345,Z3491⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4061,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1100 70),Z1799,Z2660⟩,⟨Z579,(R (R Z1293 u58 58) u154 154),(R u7 Z1965 7),Z2787⟩,⟨Z755,Z1483,(R (R Z2165 u105 105) u110 110),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R (R Z945 u67 67) u91 91),Z1622,Z2412,Z3603⟩⟩,⟨⟨⟨Z437,Z4098,Z437,Z437⟩,(R u71 Z1144 71),Z1838,Z2686⟩,⟨Z625,Z1375,(R u71 Z2000 71),Z2809⟩,⟨(R Z790 u72 72),Z1505,(R (R Z2272 u107 107) u124 124),Z3323⟩,⟨Z989,(R u1 Z1650 1),Z2470,Z3696⟩⟩⟩,⟨⟨⟨⟨Z161,Z4016,Z161,Z161⟩,Z1035,(R Z1715 u2 2),Z2548⟩,⟨⟨(R u43 Z478 43),Z4148,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1193,Z1889,(R (R Z2751 u113 113) u125 125)⟩,⟨Z686,(R u60 Z1395 60),Z2045,Z2890⟩,⟨Z858,Z1531,Z2331,Z3413⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4043,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1071 6),(R Z1744 u66 66),(R (R Z2592 u113 113) u122 122)⟩,⟨(R (R Z553 u44 44) u140 140),(R u57 (R u27 Z1231 27) 57),(R u6 Z1924 6),Z2768⟩,⟨(R u71 Z727 71),(R (R Z1454 u61 61) u157 157),(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨(R Z892 u66 66),(R (R Z1586 u91 91) u127 127),Z2353,Z3500⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4081,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1110,Z1812,(R u60 Z2664 60)⟩,⟨(R Z601 u5 5),Z1309,(R u7 Z1973 7),Z2792⟩,⟨(R Z763 u8 8),Z1487,(R (R Z2169 u110 110) u122 122),Z3305⟩,⟨Z957,Z1630,(R (R Z2434 u107 107) u127 127),Z3632⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4108,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u71 Z1152 71),Z1847,Z2700⟩,⟨Z633,(R u60 (R u27 Z1379 27) 60),Z2005,Z2835⟩,⟨(R u1 Z800 1),Z1509,Z2277,Z3351⟩,⟨Z993,(R u1 Z1659 1),Z2480,Z3750⟩⟩⟩,⟨⟨⟨⟨Z187,Z4024,Z187,Z187⟩,Z1043,Z1721,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u43 Z487 43),Z4158,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1200,(R Z1900 u69 69),Z2755⟩,⟨(R u7 Z695 7),Z1418,Z2054,Z2899⟩,⟨(R Z868 u2 2),Z1536,Z2335,Z3443⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4049,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),(R u43 Z1751 43),(R u123 (R u115 Z2637 115) 123)⟩,⟨Z567,Z1269,(R u70 Z1938 70),Z2777⟩,⟨Z735,Z1468,Z2126,Z3178⟩,⟨Z898,(R (R Z1610 u64 64) u160 160),Z2384,Z3519⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4086,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1120 7),(R (R Z1825 u44 44) u164 164),(R Z2670 u51 51)⟩,⟨Z609,(R (R Z1319 u89 89) u122 122),(R u7 Z1978 7),Z2797⟩,⟨Z772,Z1492,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R (R Z3312 u124 124) u127 127)⟩,⟨(R Z976 u148 148),Z1636,Z2444,Z3642⟩⟩,⟨⟨⟨Z453,Z4114,Z453,Z453⟩,Z1158,Z1851,Z2719⟩,⟨(R u6 Z647 6),(R u27 Z1383 27),Z2017,(R u115 Z2844 115)⟩,⟨(R u1 Z808 1),Z1513,(R (R Z2297 u61 61) u173 173),Z3373⟩,⟨Z1000,(R u65 Z1679 65),(R Z2485 u110 110),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1013,Z1698,(R u57 Z2497 57)⟩,⟨⟨Z463,Z4121,Z463,Z463⟩,Z1176,(R Z1874 u5 5),(R (R Z2726 u61 61) u181 181)⟩,⟨(R u70 Z661 70),(R u60 Z1388 60),Z2028,Z2875⟩,⟨(R u65 Z830 65),Z1519,Z2317,Z3382⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z4031 u63 63) u127 127),(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1055 u69 69),Z1730,Z2580⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),(R (R Z4167 u63 63) u127 127),(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,(R Z1212 u72 72),(R u6 Z1909 6),Z2760⟩,⟨(R u7 Z704 7),Z1428,(R u57 Z2070 57),Z2906⟩,⟨Z876,(R u27 Z1546 27),Z2341,Z3471⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4056,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1095 70),(R u115 Z1778 115),Z2647⟩,⟨Z575,Z1286,(R Z1952 u110 110),Z2784⟩,⟨Z749,(R (R Z1480 u89 89) u125 125),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u115 Z928 115),Z1618,(R u43 Z2395 43),Z3547⟩⟩,⟨⟨⟨Z431,Z4094,Z431,Z431⟩,(R u7 Z1130 7),Z1832,(R u115 Z2680 115)⟩,⟨Z618,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u71 Z1994 71),Z2804⟩,⟨Z784,Z1499,Z2264,Z3319⟩,⟨Z982,(R u1 Z1644 1),Z2466,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1027 u5 5),Z1705,Z2541⟩,⟨⟨(R Z472 u66 66),Z4142,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1186 u8 8),Z1883,Z2742⟩,⟨(R u70 Z673 70),Z1392,Z2040,(R (R Z2884 u64 64) u184 184)⟩,⟨Z849,Z1525,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3388⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4036,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1065 6),(R Z1741 u66 66),(R (R Z2589 u113 113) u122 122)⟩,⟨(R (R Z550 u44 44) u140 140),(R u57 Z1225 57),(R u6 Z1920 6),Z2765⟩,⟨(R u71 Z721 71),(R (R Z1450 u61 61) u157 157),(R u57 (R u43 Z2078 43) 57),Z2910⟩,⟨Z884,(R (R Z1582 u91 91) u127 127),Z2346,Z3495⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z4062 u63 63) u127 127),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1102 70),Z1800,(R u60 Z2661 60)⟩,⟨Z580,(R (R Z1294 u58 58) u154 154),(R u7 Z1967 7),Z2788⟩,⟨Z758,Z1484,(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z951,Z1626,(R (R Z2429 u107 107) u127 127),Z3606⟩⟩,⟨⟨⟨Z440,Z4100,Z440,Z440⟩,(R u71 Z1146 71),Z1839,Z2689⟩,⟨(R Z627 u69 69),(R u27 Z1376 27),(R u71 Z2002 71),Z2810⟩,⟨Z792,Z1506,(R (R Z2273 u107 107) u124 124),Z3325⟩,⟨Z990,(R u1 Z1653 1),Z2471,Z3743⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4018,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1037,(R Z1716 u2 2),Z2551⟩,⟨⟨(R u27 Z480 27),Z4149,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1194,Z1890,(R (R Z2752 u113 113) u125 125)⟩,⟨(R u7 Z688 7),Z1412,Z2048,Z2893⟩,⟨Z860,Z1533,Z2332,Z3415⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4044,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1073 6),(R Z1745 u66 66),(R u123 (R u115 Z2625 115) 123)⟩,⟨Z557,(R u57 (R u27 Z1232 27) 57),(R u6 Z1925 6),Z2770⟩,⟨(R u71 Z729 71),Z1456,Z2117,(R u57 Z2928 57)⟩,⟨(R Z894 u66 66),Z1587,Z2354,Z3501⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4082,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),(R (R Z1820 u44 44) u164 164),(R u60 Z2665 60)⟩,⟨(R Z602 u5 5),Z1312,(R u7 Z1974 7),Z2793⟩,⟨Z768,Z1488,(R u43 Z2185 43),Z3306⟩,⟨Z963,Z1631,Z2435,Z3635⟩⟩,⟨⟨⟨Z448,Z4109,Z448,Z448⟩,(R u71 Z1153 71),Z1848,Z2706⟩,⟨(R u6 Z638 6),(R u27 Z1380 27),Z2011,Z2836⟩,⟨(R u1 Z802 1),Z1510,Z2278,Z3352⟩,⟨Z996,(R Z1661 u161 161),(R Z2482 u110 110),Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4025,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1045,Z1722,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z4160,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,Z1202,(R Z1901 u69 69),Z2756⟩,⟨(R u7 Z697 7),(R (R Z1423 u91 91) u124 124),(R Z2059 u72 72),Z2900⟩,⟨(R Z870 u2 2),Z1537,Z2336,Z3445⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4050,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),(R u43 Z1757 43),(R u123 (R u115 Z2638 115) 123)⟩,⟨Z568,Z1274,(R u70 Z1941 70),Z2780⟩,⟨Z739,(R (R Z1476 u89 89) u125 125),Z2135,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u27 Z900 27),(R (R Z1612 u64 64) u160 160),Z2386,Z3521⟩⟩,⟨⟨⟨Z421,Z4088,Z421,Z421⟩,(R u7 Z1122 7),Z1826,(R u115 Z2674 115)⟩,⟨Z610,(R (R Z1320 u89 89) u122 122),(R Z1979 u167 167),Z2800⟩,⟨Z775,Z1493,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R (R Z3313 u124 124) u127 127)⟩,⟨(R Z977 u148 148),Z1637,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨Z454,Z4115,Z454,Z454⟩,Z1163,Z1852,(R (R Z2721 u61 61) u181 181)⟩,⟨(R u6 Z648 6),(R u60 (R u27 Z1384 27) 60),Z2019,(R u115 Z2845 115)⟩,⟨(R u1 Z811 1),Z1514,(R Z2298 u173 173),Z3375⟩,⟨Z1001,(R (R Z1687 u105 105) u113 113),Z2486,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3824,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1019,Z1699,(R u57 Z2505 57)⟩,⟨⟨Z466,(R (R Z4122 u63 63) u127 127),Z466,Z466⟩,Z1178,(R Z1875 u5 5),Z2729⟩,⟨(R u70 Z664 70),Z1389,(R Z2033 u8 8),(R (R Z2880 u64 64) u184 184)⟩,⟨(R (R Z840 u89 89) u113 113),Z1520,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3384⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4032,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1057,Z1731,Z2583⟩,⟨Z527,(R Z1215 u72 72),(R u6 Z1912 6),Z2761⟩,⟨(R u7 Z706 7),Z1430,(R u57 Z2072 57),Z2907⟩,⟨Z878,(R Z1558 u63 63),Z2342,Z3472⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4058,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1097 70),(R u115 Z1784 115),(R u60 Z2658 60)⟩,⟨Z576,(R (R Z1291 u58 58) u154 154),Z1958,Z2785⟩,⟨Z751,Z1481,Z2158,Z3199⟩,⟨(R u115 Z931 115),Z1619,(R Z2406 u63 63),Z3550⟩⟩,⟨⟨⟨Z433,Z4095,Z433,Z433⟩,(R Z1132 u151 151),Z1836,(R u115 Z2683 115)⟩,⟨Z619,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u71 Z1997 71),Z2805⟩,⟨(R Z786 u72 72),Z1500,Z2267,Z3320⟩,⟨Z983,(R u1 Z1647 1),Z2467,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3868,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1032,Z1707,Z2545⟩,⟨⟨Z474,Z4143,Z474,Z474⟩,(R Z1187 u8 8),Z1884,(R (R Z2747 u113 113) u125 125)⟩,⟨(R u70 Z676 70),(R u60 Z1393 60),Z2042,(R (R Z2885 u64 64) u184 184)⟩,⟨Z854,Z1526,(R (R Z2328 u105 105) u125 125),Z3390⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4037,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1067 6),(R Z1742 u66 66),(R Z2590 u113 113)⟩,⟨(R (R Z551 u44 44) u140 140),(R u57 Z1226 57),(R u6 Z1921 6),Z2766⟩,⟨(R u71 Z723 71),(R (R Z1451 u61 61) u157 157),(R u57 (R u43 Z2080 43) 57),Z2911⟩,⟨Z886,(R (R Z1583 u91 91) u127 127),Z2348,Z3496⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4077,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1103 70),Z1803,(R u60 Z2662 60)⟩,⟨Z590,(R (R Z1295 u58 58) u154 154),(R u7 Z1968 7),Z2790⟩,⟨(R Z760 u8 8),Z1485,(R (R Z2167 u105 105) u122 122),(R (R Z3210 u110 110) u122 122)⟩,⟨Z952,Z1628,(R (R Z2431 u107 107) u127 127),Z3610⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4101 u63 63) u127 127),(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1148 71),Z1844,Z2692⟩,⟨(R Z628 u69 69),(R u27 Z1377 27),(R u71 Z2003 71),(R (R Z2832 u51 51) u63 63)⟩,⟨(R u1 Z795 1),Z1507,(R (R Z2274 u107 107) u124 124),Z3327⟩,⟨Z991,(R u1 Z1655 1),Z2478,Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4019,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1039,(R Z1718 u2 2),Z2560⟩,⟨⟨(R u43 Z481 43),Z4151,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1196,Z1892,Z2753⟩,⟨(R u7 Z691 7),Z1413,Z2049,Z2896⟩,⟨Z863,Z1534,Z2333,Z3417⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4046,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1074 6),Z1746,(R u123 (R u115 Z2628 115) 123)⟩,⟨Z565,(R u57 Z1234 57),(R Z1926 u166 166),Z2771⟩,⟨(R u71 Z730 71),Z1457,Z2122,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z896 u66 66),Z1601,Z2382,Z3505⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4083,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),(R (R Z1823 u44 44) u164 164),Z2666⟩,⟨(R Z604 u5 5),(R (R Z1317 u89 89) u122 122),(R u7 Z1976 7),Z2794⟩,⟨Z769,Z1490,(R u43 Z2188 43),Z3310⟩,⟨(R Z973 u148 148),Z1634,Z2437,Z3639⟩⟩,⟨⟨⟨Z450,Z4111,Z450,Z450⟩,(R u71 Z1155 71),Z1849,Z2707⟩,⟨(R u6 Z642 6),(R u27 Z1381 27),Z2013,(R u115 Z2838 115)⟩,⟨(R u1 Z804 1),Z1511,Z2281,Z3353⟩,⟨Z998,(R u65 Z1670 65),(R Z2483 u110 110),Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4027,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1048,Z1724,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),(R (R Z4161 u63 63) u127 127),(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1204,(R Z1902 u69 69),Z2757⟩,⟨(R u7 Z700 7),(R (R Z1424 u91 91) u124 124),(R Z2060 u72 72),Z2901⟩,⟨Z872,(R u27 Z1539 27),Z2337,Z3446⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4051,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1089 70),(R (R Z1769 u3 3) u51 51),(R u115 Z2639 115)⟩,⟨Z569,Z1275,(R u70 Z1944 70),Z2781⟩,⟨Z743,(R (R Z1477 u89 89) u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u27 Z903 27),(R (R Z1613 u64 64) u160 160),(R u43 Z2387 43),Z3524⟩⟩,⟨⟨⟨Z424,(R (R Z4089 u63 63) u127 127),Z424,Z424⟩,(R u7 Z1124 7),Z1827,(R u115 Z2676 115)⟩,⟨Z612,(R Z1321 u122 122),(R u71 Z1988 71),Z2801⟩,⟨Z777,Z1494,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R (R Z3315 u124 124) u127 127)⟩,⟨Z978,Z1638,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨Z457,Z4116,Z457,Z457⟩,Z1170,Z1860,(R (R Z2722 u61 61) u181 181)⟩,⟨(R u6 Z650 6),(R u60 (R u27 Z1385 27) 60),Z2022,(R Z2856 u127 127)⟩,⟨(R Z814 u145 145),Z1516,(R (R Z2299 u61 61) u173 173),Z3376⟩,⟨Z1002,Z1693,(R Z2487 u110 110),Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437917 ok2437917)
