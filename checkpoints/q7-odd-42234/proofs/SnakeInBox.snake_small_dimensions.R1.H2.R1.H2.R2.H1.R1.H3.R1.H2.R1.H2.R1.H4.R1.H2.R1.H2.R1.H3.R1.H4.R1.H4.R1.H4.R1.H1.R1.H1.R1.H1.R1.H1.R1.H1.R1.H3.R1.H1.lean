import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 4353710855362368028694) (lf 66526426882073) (lf 140754468700348)) (node (lf 119309428007061) (lf 105015911211163) (lf 15772475619) (lf 1376296)) (node (lf 99517145063587) (lf 9371810785588751483038) (lf 1062978719843958954) (lf 1884262)) (node (lf 12685025453) (lf 981897982156300482) (lf 1007699) (lf 12685025453))) (node (node (lf 1695919) (lf 35737953558553) (lf 122610379350219) (lf 141304359002361)) (node (lf 120409073868947) (lf 106115557187741) (lf 1044961022799544484) (lf 136351522422836)) (node (lf 56628003282983) (lf 9445602264933595545760) (lf 16980484269) (lf 139653681234026)) (node (lf 16040583343) (lf 7449862223) (lf 958565) (lf 16040583343))) (node (node (lf 99516071190675) (lf 101717107974313) (lf 139103053766813) (lf 3195149)) (node (lf 6375596055) (lf 9298023808194401697948) (lf 1071983720075411622) (lf 119859250413626)) (node (lf 1384489) (lf 125907840311491) (lf 17114718383) (lf 1384489)) (node (lf 3959873587) (lf 712787) (lf 545000433883217976) (lf 3959873587))) (node (node (lf 118208171548823) (lf 136902151184537) (lf 140202699579551) (lf 105563317338136)) (node (lf 105563922088092) (lf 140200686117051) (lf 15638257833) (lf 139650862661696)) (node (lf 102815948431523) (lf 117661570228418) (lf 17248919761) (lf 102815948431523)) (node (lf 4279896855820162596884) (lf 119311441748167) (lf 8389615675) (lf 4279896855820162596884)))) (node (node (node (lf 13020446866) (lf 105015642742935) (lf 8120901657) (lf 572024230805094494)) (node (lf 7969822186296669536392) (lf 855787295844155546) (lf 15772442787) (lf 136350717116456)) (node (lf 99517413531813) (lf 106115691421873) (lf 68726792429613) (lf 2080894)) (node (lf 15906349229) (lf 13758980293) (lf 4501537042519412064306) (lf 15906349229))) (node (node (lf 10403094675) (lf 66524279136281) (lf 999920078253867210) (lf 141304358969537)) (node (lf 10805813403) (lf 139100906021045) (lf 4353927054535982596166) (lf 105565330604086)) (node (lf 100617059377319) (lf 1597507) (lf 1957999) (lf 100617059377319)) (node (lf 11879702701) (lf 16040730831) (lf 8121147495) (lf 11879702701))) (node (node (lf 98966248267922) (lf 106115288719513) (lf 138553297830044) (lf 3326223)) (node (lf 14966595743) (lf 1564735) (lf 57731273498665) (lf 128655343566906)) (node (lf 97318121824421) (lf 125358017388738) (lf 140203773485231) (lf 97318121824421)) (node (lf 12550840499) (lf 14430134419) (lf 141303956185305) (lf 12550840499))) (node (node (lf 118209782145171) (lf 9150449853405433495704) (lf 1144036915261587614) (lf 125354526933016)) (node (lf 11476967587) (lf 140200686117039) (lf 136904835899561) (lf 126458199326806)) (node (lf 129204361715875) (lf 468422745127436296) (lf 1153052362330144976) (lf 129204361715875)) (node (lf 103915996995749) (lf 122609976631447) (lf 8255266907) (lf 103915996995749)))) (node (node (node (lf 147339658756124) (lf 855785096552431766) (lf 16644776088) (lf 141304358887615)) (node (lf 102815008792731) (lf 35738222026805) (lf 4280113054993776934948) (lf 102266661453876)) (node (lf 810742502202319010) (lf 106115691323553) (lf 15906726061) (lf 138553766936676)) (node (lf 11879702695) (lf 14832771277) (lf 15168323762) (lf 11879702695))) (node (node (lf 14161207443) (lf 31339638497305) (lf 990912328639266970) (lf 17249050817)) (node (lf 10805813397) (lf 106115557138589) (lf 4353927053985891008550) (lf 125356540198966)) (node (lf 127005338427555) (lf 13624729795) (lf 16040943847) (lf 127005338427555)) (node (lf 106114751766697) (lf 14966972615) (lf 8523800663) (lf 106114751766697))) (node (node (lf 30238650343447) (lf 136901614297241) (lf 69825364451359) (lf 3342673)) (node (lf 12819095703) (lf 69823350956063) (lf 8121032805) (lf 117660629778496)) (node (lf 128105521160357) (lf 5839118407) (lf 16040960233) (lf 128105521160357)) (node (lf 12282388643) (lf 522468140216107076) (lf 140754200363224) (lf 12282388643))) (node (node (lf 963870386017198226) (lf 4501284809600976371738) (lf 6778806339) (lf 138548666662936)) (node (lf 15235080355) (lf 140200551866551) (lf 131407546245323) (lf 139652339056726)) (node (lf 1053937981860438178) (lf 129206509478091) (lf 1153052362061512880) (lf 1053937981860438178)) (node (lf 846777897163571364) (lf 972895731106496662) (lf 563017031416119388) (lf 846777897163571364)))) (node (node (node (lf 13691617436) (lf 31339772813353) (lf 4501428942933745877066) (lf 140754603065534)) (node (lf 120409073885339) (lf 68723570860085) (lf 130307766132933) (lf 1474612)) (node (lf 1368103) (lf 141300197728441) (lf 16980484325) (lf 138553901154406)) (node (lf 12819226795) (lf 15906611405) (lf 8121131061) (lf 12819226795))) (node (node (lf 1220629) (lf 66524816023593) (lf 8389369947) (lf 3219847)) (node (lf 14832345237) (lf 139100905971885) (lf 1071984270166999238) (lf 138550679928886)) (node (lf 1035923583082487970) (lf 15235375299) (lf 17114718439) (lf 1035923583082487970)) (node (lf 864788446912544936) (lf 184723389923404) (lf 7986667575) (lf 864788446912544936))) (node (node (lf 87421443301523) (lf 101716973658265) (lf 122610245099679) (lf 92369177608216)) (node (lf 88521357631641) (lf 69823216672799) (lf 15638257893) (lf 126456722931776)) (node (lf 8560118009301034107016) (lf 118211393151171) (lf 16040927409) (lf 8560118009301034107016)) (node (lf 6863008549520194945170) (lf 4353854988144777773126) (lf 1153058409375531192) (lf 6863008549520194945170))) (node (node (lf 3246879172297385738248) (lf 103916399648923) (lf 15504023779) (lf 102265856147496)) (node (lf 1351717) (lf 140200551833759) (lf 129207851638955) (lf 128657491050586)) (node (lf 11879686315) (lf 120410416439491) (lf 958563) (lf 11879686315)) (node (lf 846777897163456660) (lf 729175) (lf 141304224653533) (lf 846777897163456660))))) (node (node (node (node (lf 1335443) (lf 101717107957927) (lf 991321) (lf 139104060407996)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 15504007363) (lf 125355600674856)) (node (lf 125905424130211) (lf 9371810785588483047582) (lf 1071985919098699946) (lf 1917034)) (node (lf 15906250925) (lf 1053955576194228418) (lf 811091) (lf 15906250925))) (node (node (lf 13825851550) (lf 66524816023607) (lf 122610379350171) (lf 17249067261)) (node (lf 837756402579759250) (lf 139101174472891) (lf 1062975421309026468) (lf 138550545711156)) (node (lf 56628540153895) (lf 9445602264933595480224) (lf 139104127590605) (lf 138555109113976)) (node (lf 8781505959783715651750) (lf 14027448523) (lf 7852564533) (lf 8781505959783715651750))) (node (node (lf 99516339626131) (lf 101717107974297) (lf 138553297944780) (lf 3162383)) (node (lf 10805829787) (lf 9298023808194401632412) (lf 1908841) (lf 1523770)) (node (lf 3837174995301750325284) (lf 13691822274) (lf 140203773485287) (lf 3837174995301750325284)) (node (lf 3691405347) (lf 745555) (lf 4464643554372395663416) (lf 3691405347))) (node (node (lf 118209782161559) (lf 136901614182553) (lf 1144036915530088654) (lf 117657945423896)) (node (lf 105563922088088) (lf 106115691372719) (lf 136904835915945) (lf 119861129461846)) (node (lf 129204227498147) (lf 126457663250626) (lf 17248919729) (lf 129204227498147)) (node (lf 4279914870218672078868) (lf 119311441748119) (lf 8523833451) (lf 4279914870218672078868)))) (node (node (node (lf 2751668233) (lf 855785096552530086) (lf 136903762043033) (lf 572024230805094462)) (node (lf 7969822190145161576584) (lf 846779546229620890) (lf 8634112179769926238370) (lf 138549740404776)) (node (lf 125905692598437) (lf 141300197744829) (lf 15906726117) (lf 126459138850916)) (node (lf 8707709976289488486564) (lf 14832738507) (lf 1859795) (lf 8707709976289488486564))) (node (node (lf 14161191059) (lf 35737953542185) (lf 8191345281055680184474) (lf 17249067201)) (node (lf 10537361557) (lf 139100906021037) (lf 4353927054535982596134) (lf 117659958689846)) (node (lf 127005338443943) (lf 13356277955) (lf 69826438324327) (lf 127005338443943)) (node (lf 106114751783081) (lf 13893198023) (lf 8121147479) (lf 106114751783081))) (node (node (lf 98966516703378) (lf 136902151184567) (lf 1826911) (lf 3211543)) (node (lf 10671579287) (lf 35738356244535) (lf 8121032807) (lf 136351925076026)) (node (lf 92919941079177) (lf 15302492357) (lf 140203773452495) (lf 92919941079177)) (node (lf 12148170915) (lf 14698569923) (lf 141303956185273) (lf 12148170915))) (node (node (lf 118209782210711) (lf 1531963) (lf 1859683) (lf 126454038577176)) (node (lf 15235063971) (lf 140200686117023) (lf 16712016041) (lf 128657222615126)) (node (lf 129205167055019) (lf 468422745127419912) (lf 1153052362330144944) (lf 129205167055019)) (node (lf 103916265447589) (lf 122609976533143) (lf 8255266875) (lf 103916265447589)))) (node (node (node (lf 1417373) (lf 855784546461073558) (lf 1794139) (lf 141304358756543)) (node (lf 120407194837147) (lf 68723839311931) (lf 130307766132963) (lf 105565196386356)) (node (lf 1026915284316102818) (lf 141300197744817) (lf 139104127639781) (lf 139653278580836)) (node (lf 12819243183) (lf 15906513101) (lf 8389599349) (lf 12819243183))) (node (node (lf 12013756563) (lf 66524279119913) (lf 999919527894007962) (lf 17249018049)) (node (lf 12684894365) (lf 139101174472885) (lf 131407277777095) (lf 126456051843126)) (node (lf 127005875298467) (lf 14161600707) (lf 17114718443) (lf 127005875298467)) (node (lf 11879686313) (lf 16040714439) (lf 8523800631) (lf 11879686313))) (node (node (lf 47832447000599) (lf 106115288703145) (lf 69825364418639) (lf 3252619)) (node (lf 14966579351) (lf 69823216705591) (lf 66527500738601) (lf 119859653066816)) (node (lf 8560118009301034123428) (lf 6912860231) (lf 17248936173) (lf 8560118009301034123428)) (node (lf 12282388627) (lf 522468140216107028) (lf 140754200363192) (lf 12282388627))) (node (node (lf 963870386419859607) (lf 105016045559979) (lf 7181492323) (lf 139648178307096)) (node (lf 12013887651) (lf 140200551866543) (lf 131407546245291) (lf 1785946)) (node (lf 1053944579064430763) (lf 120410282221763) (lf 1153051262549885104) (lf 1053944579064430763)) (node (lf 846777897163571348) (lf 999917878962077846) (lf 563017031416119356) (lf 846777897163571348)))) (node (node (node (lf 148439304618014) (lf 31339772813337) (lf 4501428942933745877018) (lf 140754602934462)) (node (lf 102815008776339) (lf 68723839311925) (lf 128108474179749) (lf 125356405981236)) (node (lf 30239321546787) (lf 141300197728433) (lf 15906676941) (lf 139653412798566)) (node (lf 16040452267) (lf 8707854109071898132676) (lf 8389566565) (lf 16040452267))) (node (node (lf 1677893651) (lf 66524816023577) (lf 8389369933) (lf 3227907)) (node (lf 14832607389) (lf 139100905971869) (lf 1071984270166999206) (lf 139650191573046)) (node (lf 1035927981128999074) (lf 8338874188302428700867) (lf 16040911055) (lf 1035927981128999074)) (node (lf 1466419) (lf 14027448525) (lf 2039929) (lf 1466419))) (node (node (lf 100615582834835) (lf 136901614280873) (lf 140202699612367) (lf 98966247473176)) (node (lf 106113677910169) (lf 106115691405495) (lf 136904835916005) (lf 128655746220096)) (node (lf 58827831894059) (lf 127007486173379) (lf 17248919785) (lf 58827831894059)) (node (lf 1482805) (lf 4353854988144777773078) (lf 8523849851) (lf 1482805))) (node (node (lf 119307280507029) (lf 103916399583387) (lf 15772459235) (lf 105564391079976)) (node (lf 29140078370853) (lf 7084410014100092207262) (lf 1071986469458690250) (lf 138553095848026)) (node (lf 11611234469) (lf 129206509461699) (lf 974947) (lf 11611234469)) (node (lf 1499191) (lf 8120901719) (lf 139104127525053) (lf 1499191))))) (node (node (node (node (lf 1597587) (lf 105015777091751) (lf 729113) (lf 1153060608667254972)) (node (lf 7969714099905612644488) (lf 855787295844221098) (lf 15504007331) (lf 126455112319016)) (node (lf 125905692565667) (lf 9371806279240076607646) (lf 1941613) (lf 2031736)) (node (lf 12684992677) (lf 5436448837) (lf 811059) (lf 12684992677))) (node (node (lf 1543675923) (lf 31339772715033) (lf 122610245066907) (lf 141304359002305)) (node (lf 981871590655615122) (lf 103916399665325) (lf 1062977070777794724) (lf 139650057355316)) (node (lf 100616656707747) (lf 9445602264933327044768) (lf 139104127590573) (lf 139654620758136)) (node (lf 35737416622121) (lf 14027448519) (lf 958517) (lf 35737416622121))) (node (node (lf 99516339658901) (lf 136901614297269) (lf 121510666272924) (lf 3211535)) (node (lf 10805829783) (lf 9298010295745849426076) (lf 66527500755045) (lf 125356808634426)) (node (lf 3837174991453258285064) (lf 125358017388738) (lf 131407411994799) (lf 3837174991453258285064)) (node (lf 3691405331) (lf 14698602707) (lf 545000433077911608) (lf 3691405331))) (node (node (lf 100615985488019) (lf 7084382990303170461848) (lf 1004422578034032798) (lf 119856968712216)) (node (lf 105563922071704) (lf 106115691372703) (lf 16712016101) (lf 1753174)) (node (lf 129205167038635) (lf 126458200121538) (lf 17248886993) (lf 129205167038635)) (node (lf 103916265447603) (lf 122610110881991) (lf 8523833435) (lf 103916265447603)))) (node (node (node (lf 1245321) (lf 855785096552530070) (lf 16644776150) (lf 572024230804963390)) (node (lf 7969822190145161560200) (lf 855786745484361882) (lf 4280131071041755430980) (lf 139649252048936)) (node (lf 125906229469349) (lf 106115691389105) (lf 16980484331) (lf 128658162139236)) (node (lf 7449468971) (lf 15906480331) (lf 1859763) (lf 7449468971))) (node (node (lf 10403111059) (lf 35737953542169) (lf 999920078253867162) (lf 17249050873)) (node (lf 12684861595) (lf 139100906021021) (lf 4353900032388126785574) (lf 119858981978166)) (node (lf 127005875314855) (lf 13624713411) (lf 69826438291535) (lf 127005875314855)) (node (lf 11879702697) (lf 14966972619) (lf 8121147447) (lf 11879702697))) (node (node (lf 98966516727957) (lf 101717107875993) (lf 69825364451415) (lf 3178801)) (node (lf 12819095707) (lf 69823350956091) (lf 66527500754985) (lf 138550948364346)) (node (lf 128105521160359) (lf 1630279) (lf 140203773452463) (lf 128105521160359)) (node (lf 12148170899) (lf 14698569875) (lf 141303956054201) (lf 12148170899))) (node (node (lf 819742003801809042) (lf 4501284810151336230954) (lf 6913040483) (lf 128653061865496)) (node (lf 11476983971) (lf 105015911309487) (lf 1117020816129425576) (lf 136353804124246)) (node (lf 129205167022243) (lf 1663051) (lf 1071986469257216176) (lf 129205167022243)) (node (lf 103916265447573) (lf 999917878962176198) (lf 8255135803) (lf 103916265447573)))) (node (node (node (lf 1679517) (lf 1515577) (lf 52233044189267) (lf 140203773386943)) (node (lf 102814874558611) (lf 33539064504365) (lf 128108474425541) (lf 117659824472116)) (node (lf 1026919682362613922) (lf 106115557171377) (lf 139104127639757) (lf 128658296356966)) (node (lf 16040468655) (lf 14832738501) (lf 8121131109) (lf 16040468655))) (node (node (lf 14161240211) (lf 66524279119897) (lf 1810525) (lf 1157564759124410560)) (node (lf 14832378013) (lf 139101174472877) (lf 128108608413863) (lf 128655075131446)) (node (lf 127005875364007) (lf 15235342531) (lf 16040943823) (lf 127005875364007)) (node (lf 12953460909) (lf 16040845519) (lf 7986798679) (lf 12953460909))) (node (node (lf 47832447049751) (lf 106115288703129) (lf 122610245099727) (lf 3187075)) (node (lf 14966841503) (lf 69823216705583) (lf 7047258153) (lf 1572928)) (node (lf 8560118005452542083208) (lf 6912925767) (lf 16040960209) (lf 8560118005452542083208)) (node (lf 12550824099) (lf 522465940790083604) (lf 140754200232120) (lf 12550824099))) (node (node (lf 963870386419851410) (lf 105016045559963) (lf 6913024067) (lf 98967321215016)) (node (lf 15235113123) (lf 140200551866527) (lf 130307900334251) (lf 125358956118106)) (node (lf 1053944578930204834) (lf 129206375243971) (lf 974965) (lf 1053944578930204834)) (node (lf 828761849185206420) (lf 999917328870719638) (lf 563017031415988284) (lf 828761849185206420)))) (node (node (node (lf 1433759) (lf 66524279136309) (lf 4501428942933745811482) (lf 1153061708313116862)) (node (lf 120407194820755) (lf 106115557187765) (lf 1062977070778040516) (lf 126455917625396)) (node (lf 56627600613411) (lf 7121298999747529801888) (lf 15906676909) (lf 136355146301546)) (node (lf 12819226791) (lf 5436465223) (lf 1024117) (lf 12819226791))) (node (node (lf 3556941843) (lf 66524279021593) (lf 8389369885) (lf 3350935)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 1044962122311188646) (lf 105565599039546)) (node (lf 1035927981531660455) (lf 1613893) (lf 16040911023) (lf 1035927981531660455)) (node (lf 3691421747) (lf 14027440332) (lf 545000433883349080) (lf 3691421747))) (node (node (lf 118207768879251) (lf 136901614280857) (lf 140202699612319) (lf 100065759117336)) (node (lf 106113677893785) (lf 106115691405487) (lf 128108608659625) (lf 136352327729216)) (node (lf 102816082665643) (lf 127008023044291) (lf 15906709713) (lf 102816082665643)) (node (lf 4279914871868140961828) (lf 4353827965996922093590) (lf 8389615723) (lf 4279914871868140961828))) (node (node (lf 119309428007063) (lf 105015911276715) (lf 15369789635) (lf 117659019165736)) (node (lf 55528357437477) (lf 9371810785588751548590) (lf 1071986469458690218) (lf 139652607492186)) (node (lf 12684992683) (lf 129207314800843) (lf 974931) (lf 12684992683)) (node (lf 4353710855362368127014) (lf 5973401625) (lf 140754468831452) (lf 4353710855362368127014))))) (node (node (node (node (lf 1597603) (lf 105015642841239) (lf 8120901657) (lf 2089087)) (node (lf 7969822190145161576596) (lf 855787295844221082) (lf 15772442819) (lf 128654135607336)) (node (lf 125906229436579) (lf 1581121) (lf 68726792478821) (lf 2064508)) (node (lf 15906218149) (lf 14027432139) (lf 679987) (lf 15906218149))) (node (node (lf 10134659219) (lf 66524279136297) (lf 122610245001371) (lf 17249067257)) (node (lf 981886983952629915) (lf 103916399665309) (lf 61029808365607) (lf 102266795671606)) (node (lf 127004935774371) (lf 9445602263833815416992) (lf 9298226494919463764140) (lf 139654889193596)) (node (lf 1369129474381430828) (lf 14966989007) (lf 8523817079) (lf 1369129474381430828))) (node (node (lf 85772108734610) (lf 106115288719529) (lf 138553297944732) (lf 3244303)) (node (lf 12819112095) (lf 9298023808193998979228) (lf 7047274597) (lf 126456320278586)) (node (lf 3837174995301750325256) (lf 15302435010) (lf 140203773485263) (lf 3837174995301750325256)) (node (lf 12282405043) (lf 14430134467) (lf 544999333566283832) (lf 12282405043))) (node (node (lf 118208171532435) (lf 9150449853405433594024) (lf 1144036915530088606) (lf 1245208)) (node (lf 11208532131) (lf 140200686117047) (lf 15638241449) (lf 125358687682646)) (node (lf 102816082649251) (lf 468422744456331272) (lf 17248886961) (lf 102816082649251)) (node (lf 101716973740197) (lf 122610110881943) (lf 8523833403) (lf 101716973740197)))) (node (node (node (lf 1376393) (lf 828762948696850582) (lf 14564376728) (lf 141304358887647)) (node (lf 1269787) (lf 1548349) (lf 4280131071041755430948) (lf 100067638165556)) (node (lf 125906229502117) (lf 141300197744825) (lf 15906726093) (lf 136354743648356)) (node (lf 11879702699) (lf 14027432133) (lf 1728691) (lf 11879702699))) (node (node (lf 12013723795) (lf 66524816023605) (lf 999920078253801626) (lf 141304224751809)) (node (lf 14832345243) (lf 106115557138605) (lf 4353927054535982366758) (lf 1490998)) (node (lf 100617059360931) (lf 15235326147) (lf 69826438291503) (lf 100617059360931)) (node (lf 12953460911) (lf 16040714443) (lf 8523800679) (lf 12953460911))) (node (node (lf 1237015) (lf 136901614297257) (lf 69825364451407) (lf 3178833)) (node (lf 14966579355) (lf 69823350956087) (lf 7047274537) (lf 139650460008506)) (node (lf 101716705222821) (lf 6912794691) (lf 9372022478413690945710) (lf 101716705222821)) (node (lf 12550856883) (lf 981902380672499858) (lf 136904835801273) (lf 12550856883))) (node (node (lf 963857191877664914) (lf 4501284810151336230938) (lf 7181475939) (lf 136349643374616)) (node (lf 12013854883) (lf 105015911309471) (lf 1925227) (lf 138552827412566)) (node (lf 837765199746654370) (lf 120410416455883) (lf 1153052362329948336) (lf 837765199746654370)) (node (lf 103915996881045) (lf 999917878962176150) (lf 2072701) (lf 103915996881045)))) (node (node (node (lf 1679533) (lf 35737953558581) (lf 52233044189211) (lf 140754603065566)) (node (lf 120407060603027) (lf 33539064504349) (lf 128108474425509) (lf 119858847760436)) (node (lf 1026919682631049378) (lf 106115557171361) (lf 139104127639725) (lf 136354877866086)) (node (lf 11745452199) (lf 15906480325) (lf 991349) (lf 11745452199))) (node (node (lf 7748434236364146507923) (lf 35737953443865) (lf 6241869901) (lf 3195139)) (node (lf 12684861589) (lf 139101174472861) (lf 131407143297191) (lf 136351656640566)) (node (lf 819750800968704162) (lf 14161633475) (lf 16040943791) (lf 819750800968704162)) (node (lf 12953460905) (lf 8781650092566125297862) (lf 7986798647) (lf 12953460905))) (node (node (lf 10256632915856673923090) (lf 136902151184565) (lf 140202699612375) (lf 3219847)) (node (lf 8191210140627843104918) (lf 69823216705567) (lf 8121032745) (lf 125357211287616)) (node (lf 8560118009301034123400) (lf 56630687948871) (lf 17248936169) (lf 8560118009301034123400)) (node (lf 12550824083) (lf 1761367) (lf 136904768684216) (lf 12550824083))) (node (node (lf 1253401) (lf 103916399648939) (lf 6913024035) (lf 100066832859176)) (node (lf 8338730055520019054755) (lf 140200551833775) (lf 131407411765419) (lf 126458467762266)) (node (lf 1053944579064422562) (lf 129207314784459) (lf 1007733) (lf 1053944579064422562)) (node (lf 846776247694688404) (lf 1777753) (lf 4612235521360850026556) (lf 846776247694688404)))) (node (node (node (lf 1695903) (lf 35737953558569) (lf 122610379350227) (lf 140203706269886)) (node (lf 120409073901723) (lf 106115557187757) (lf 1062977070778040484) (lf 128654940913716)) (node (lf 30239724216359) (lf 9445602264933595545776) (lf 16980484301) (lf 138554169589866)) (node (lf 16040452263) (lf 6375989319) (lf 8389566517) (lf 16040452263))) (node (node (lf 3556974613) (lf 106115288719541) (lf 139103053766861) (lf 3178765)) (node (lf 6375596059) (lf 9298023808194401697964) (lf 1071984270166769830) (lf 117660227125306)) (node (lf 1035927981531652258) (lf 827461) (lf 17114718415) (lf 1035927981531652258)) (node (lf 3959857203) (lf 1728595) (lf 545000433883349048) (lf 3959857203))) (node (node (lf 100615985504407) (lf 136902151184553) (lf 140202699579599) (lf 102264782405656)) (node (lf 88521290514584) (lf 106115691405471) (lf 16712016103) (lf 138551351017536)) (node (lf 129204361732267) (lf 127008023109831) (lf 15906709681) (lf 129204361732267)) (node (lf 4279914871868140961812) (lf 122610110882003) (lf 8389615707) (lf 4279914871868140961812))) (node (node (lf 88520954912905) (lf 105015911276699) (lf 15369789603) (lf 119858042454056)) (node (lf 55528894308389) (lf 9371810785588751548574) (lf 1071986469458493610) (lf 1867876)) (node (lf 15906218155) (lf 129207314768067) (lf 974899) (lf 15906218155)) (node (lf 4353710855362368126998) (lf 8120901719) (lf 140754468831420) (lf 4353710855362368126998))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17f23dfc24b0ba91ef626d85d08f77144c2ff47b984ae1ede31985d28f6b071c122820e8f6716642e147b1837e0a640ee47af872a00623d6c5a1067e12423d5c46d091d1ea62f483c30b111e661c587988f4f128424f83970a3a00623d2c4a1093e0e5c1a147a3876615da3d0c16d0a051e7629885028f27169c30545778342008a28bc6270c2d13ce27987030bba1c1c2f187090aee145c3ce87930aee13cc38185e30e12177438385e90de60ab415580190f4210bc1b787870c3d1e8627987030f3a1e4c2f1870904ea187a3cfc16705191e7627987030bba1c1c2f187090bd21bcc3c9878b05e61e423c9c4f30e06178c38485e90de61e4c2a0878a8f37048c25547938aee13cc38185e30e12177438385e90de61e4c3088787075e10bc13a86008f330e342fe47978b1e09e4216479389e61c0c2f187090bba1c1c2c0c6230c3515de27987030bc61c242ee87070bd21bcc21f844100320aac2bb87870f26160430d47938f16108c3c6c15d05111e1e17a82f30045160627987030bba1c1c2f186230e1115de3c681d703aa00242c7858d09e61c0c2f486f30bba1c1c21a85e30e1216042bb845b06f210cc13f861f0c360ecc310833b067a1e1a3c6c4f30e06177438385e90de610fc22080190556178c384878d050a05fc3b8478d89e61c0c2f486f30bc61c2417a82f300461e2c3c6478f890a16423c6c5dd0e0e178c38487658c46191629f861689ef191400044f389e613dc384476185ea118430f44f38f1a1c1c279876102d605b40b285e50eca1bcc1bf837d06ee1dd40048023003202840eb84410f1d13de3c687070ec213cc27b816b0f260bd401183ad0f2b188c30b47938ec213cc3c6870709ee1e4631186188f1b13cc3b0816b02da05942ed85df0e121bcc1bf837d06ee1dd4004802300321e3405081d705ea02ec143478f850e0354216478d89e61d840b5816d0bb6177c38486f306fe1e2c0048641814210b2279c76102da13cc2c587750de6177c38386410f1d1e1602981fe8f07048c0fe478180a60f6a320c76102da13cc3ba878c89e71d840b5816509e6190438485db0bca1c1c379809f01420264011875d0a2a006427d843f076a10a2320c4f30ec205ac0b287810e0e177c379809f014202643c586410eba0064214839909f51e06279876105021e12279c7910ec21e0c3c084330de6179438485df0e0e13cc3c985f90c2d1e4e3c1878108661bcc2f287090bbe1dc438347918f0210cc3c6c6f30bca14cc384478787a20fdc1f6872c89e71e1c30184f30c3d1e1e13e860309ea16423c0c76102ca05b40b587810de6177c38387830bca1c243c3878d0f1f143427d478d89e6183c2ff47878b1a13d42ff8613050d1e06218878b0e12176c3838781088200623c1c76102d605b413d87830e121e1c38385df0de61dd4219878b88ba1e2622d80228f0f1e0c384876104e61e1631185330c311cfe39f87048f071d8413d816d02ca176c2f287070de60ab400c8781887e1dee2188775879a1d8e1e580088ec31d843b1858b0b1a0a2c3ba877b0e12176c2f287070de60ab415584310efb10fc00c477b8eea1d843b1858d05160a342c582f505e6190401184ff0efe1c1c2ef86f308b610ca3bac7610ec61634145828d0eca1c2417a82f300460dc41be877a8ec71d843b187090f021904281877d05160a240ea81d70eea00223bec7630e121e04320850309fa1d843bf877d0e0e177c379837d00460bcc3b9828c8f031d8c384876105ea0a24146858f03aa075c004877d0a021dfc38385df0de61174219477f855a14523bec37f06ea1dee37985df0e0e1de61568777855600623b1c7610bb6179438386f30ec60dfc3b2828b0ee707543b4c1d700111d962ed8707055a1da23b1c5010a2a0ab4220828b0b1e10c23b0c763015a1d8404f80a10eba1db432087090bb61da438385150ec91db627e850303120e3400c47618ec602b4379876d0bbe1d823b1c7630142025437985e50bbe1c2438385150ee3188c2ff47638eba1ddc04f80990ec600240ea82850ee213f4281851506fa1c1c01185db0ee51dde3bb80a5015e1bcc2ef87070a1a180a3bbc6f30bbe1c1c2f287090eba024428a876e8ec7027c04c875f06fe145428187070bb61d8a3bac37f06f61bcc01185e50ee70bcc3844771819a06840118547075e1c243b285db0bca1c1c37980990a291db637985df0e0e1d9405682ab00320e2c3b6476f8a6613f23b6c6f30bbe1c1c2f287090ed7188c2fe47698bb6179438386f305561d9e1bb80188ecb140427f848709120024050809b0de617943b1c7090c8315242a380228c73004431c86408ec31454383475f890e0dfc280475d890e1224004475b8c42185a327c64f0c851d6629080188c9f195432745178c46180228ac5170a2a00623abc37d08b610a23aac1c9053a0a1a3a0c58d0e811d4e2d982d30c151d462da84a88e9f0de419d4645803618dc32b86448e9b191400d474b844616fa2e3c1c10b111716197832d09f515d62e385750b891d261e38747879200223a2c12709791d0e03183f08e8304b425e473f8e5a1cf62cb85c08e6b1cd4398473b845e1aa239ac7330e6a043439cc6a90e6f08e433b47358e66089c111810d0cf51cce10a81f10e631cbc354822f0d1d1cbe10e82230d251cb6382872b87f61b92394c5970b79) (q (ReplayFast.packedGroup 6 0x13ac2a886170c32115c22f8461004625462d282e905ee255c4a88655927e19544a949518b4a1b1436b8291037e25523d4c9590a8214fc29986270f52254422b83c5087e186c01180cd01a210cc1fa896386620e0a4a8c7a90176254400b844492a31ea405d89590a8214fc0ed82bd12a22586230802292bb139425249518c4e14fc2a0861b12930bac0114939843223623d4c62712b214fc2a089450bde16ec3b581890a32147c49c895112921ea24a8c457078a10b44a5c0ad003125160df81bd12951ea6299853912a2251438586f50f521c324a2c539128a1c024a8c5390d62251435945558aaa25424acc6270c2e186422f8461129e25642e985d10816257412782fb0326257e2b585710a3e0ef24aec1db12b609924acc6270c32185c22f8461129e115c26f84e509d615744ac895b85ee008a4acc28f05f6064c2b7850d0b4a25544abc1bf037a1a9a4aac9550e161c3435886f50f5316dc23987a892ab254c46c822b04321aa24a9c677127e1a1433f86870b6e1ea22aec55d12a30ef41c885fc929f0ba4011494d872215ba4a5c94b128f008c3c3894692971a9c4a4c02305f2251e230861a928b1dac28285390a6624fc2d284c71129250e06883f4921f243c1fa4941800a001c4864337885a10bc19b8382927f11b423787148caf16e432b465581fe123a321c6550c8524ee1968382927324ec49e893f0b4624e249fc6010ed61684418869a927b1684388493b8c46189c39149398e22188c3b5860110260aec2d2869a926f0fec39449358b2a16f20eec1bf03b924ce02783dc9263189c2e849258bba2492497c531097124b614185909257168444a4929839e1642493c25d081d1d4e2f38752924b141c2f849238c661ff2490c4f90865247e2ed88e8923b178c305491b89f20a3248cc0330145245e23c88f6922b150c30b49138c46244629c8616921f0d8c0028007066a24360ec8590921714a43054909881215d2483c2070b2124160e48590920707342c8490188f2043426e84a091ff0b3430548fd8b42232a1e7c003000e0f3a323c647003523ee26c849c91f314643b848f7838e164247ac52b0c1123ce169860c91e3189443248b9800a028445c48ef8a66187a259c49d09660cea450c5e111411fe611187f88fd317843f448ed88021fb2475c1c9050d23a614d859f0be9239e128808a91cb07442c848e388e612a2470c5a301fe1eaa46fc0ff09212106205884091bb00fc0f048db837a162246cc5a111af03fc0ee48d5890213ea44ec597080e2272469c083081d226e2da889a91a3000c002848a919f16d41e0889a8f0316e43c048cd80722302465c33f07a12326283848e918f0f041e848c5849e083a461c25b0ba523061e083d2917f070445ec3c10b1122ee09984c091730e0c21948b786aa22d629584a89153166c45448b38b2a22c62d484c50b7922be29584aa9153177445448ad889610a2455c2cb03fd22a628385f2914f137c31685d2914b18b42fe46578bd6171a31bc6570c6d18fe1a683dc802318fc00848a3851e17d2450c2990be9227e01f83d2913b08ec2e0489b86aa0f6244cc03f03bd225e2838895867e12323f3c3c50fcd224e23783498a0e1232160c32d07120d2215fc2c100260afa448c247111f04b40ab47d1856e1f42446c393071e1272445c53d026212ea444c2470415221e3cc8380910b185c30d82eb0f45215e1af885691070e541a1487f878e0d7443f84b907ea14f429d888180d6008a43fc00706ba21f625c887b897a14f409b48798a7a15c243bc4d50e2521c643685230a4a21c243ac479094121ce43685210a3e21c63be801910df0adc300486d8bfa17fc15a877c90d7131c26a86848efb11043be4869875e0e8c2b8486785d2150430e486585ce186a431c5970fd920561ff88148eb302d41cc875890c3179441f485f824a083a42ec58f0419216e2d484cb0b7921662f3860c90af14ec25c48558a521822429c11903f921460c28018909f0b3c305484d84ba174a425c4810971212620585d6908f0b3c0fe48458a66145a41fc5b3107d210e27285d2908309742ea483f859e183241ec10d09ce127a41dc52110730ae42ff483185760ae4418483786aa12a241ac47b0b211fde11a87f69067169c2e048318a3e0062417c1c9053a07c2416c253036e0c72324c5ad0b8118f600d863d0c911ec62cf87b09057163427e4829814210ca413c32b06c5205e2d78816904b09142eb48238552180a410c0a10519207e28d8018903b13342df481b8566180240cc5a70c19205e2968608902b16ac2de48138a3e1d623edc2e70fb5204623684a8901f11b425647ef85b61fba406c12d0975202e0e782f1050d20261d98570900f117c402c54b0c2d1f4e30c87d30c35200e0ce80229003137c2e847ff848a17523fec2570ba91fee0e081fc8ff316b43f943a18c1a0e8430547f78b3217023fac1cf05460a1a3f9c5930b811fc615482868fdf073c10647ed8b5617023f5c1c7048a08323f4c2930be91f9e22a837d08651f9629280188fc714e430c47e186ba0fd23efc2e10ea91f7622583ee8fb7071c11f820c8fb311641fa47d786fe10ca3eac25f036e055a3e9c4610a82008a3e8c2b500311f3e0e38241041d1f3612d85d68f9704340a947c98b1a07c23e3c45707e91f1612585d28f8716940f047c18c4a) (ReplayFast.packedGroup 6 0x1a02500c1d102710cee19d86e507ee0ff433388d70daa27fe13085d4931f23cc357433b8786273c37287090e0e235c36a83d907b623cc1a6804f0d5e092c106858d0b1e07440e9800906761f44300898f06410cee3cc833b072e0e542fe48338c3620ca4fec7010a861c0a419c7090e5a1c1441989fb8d0208cc34c49f993f208e4117867493f319ec119869293ef27dc11382330d1d27de33a821d0ced27d611985c091af0a4446b49f38bce179436049f18bce25924e7c7090de61134372496592ca273a0afc15f09fd27be004833507e11db60b6876c93db27b433b823d0cb927b611482270cb127ae35a85070d6127a62de85a70b5a1aea4f3c0c901bd27960cd819f01ed278e09884c093c305b432184fc93bf190c27d49dd80420eb428189a902dd276e2f085dd0d91257e4af85bc80e7034c03949d98bbe177437c48af88e616bc45749d7939e259447985af0d65275616682d30d51259630688f312c927364e689d38e42141c38949d1819e028a4e6c721139a1c4a1a4c93f0691273e35e883f0d4d2736237848c91e716cc47949cb803a11a24e4c48908cf072c2c8446388ce007c23149c78aae156c27d49c58bc2176c36749c381a601ba204c7050812199a200c4010e0927060698074937f120c25c49bd83e607e40e58112937726ec33b82210cb126ee11b821f0cb9100637284010ccd26e6034820c936f177c2f086c0936b05e427e49b3802a028a4d8c6b7001203b410549a581d226924d7c0ff0f6126b60fa81f3030a044a46bc1bf0456235a4d5c37f067526a627d817f0a05269e2db87aa934b05ec08847ab83820b2c10f878281fb03f43d545558b42155243fc48310fd1fd61fc88ce8ca7164c4d2463b85b61fd2000c6530c7600023d0c4890f41155626385548967120c25948b9879a22e2439c63110e526962d385be9257074449547a984921ea2450c59f11411fc60e487f091c3132447048678c56219a445c48511151e76240879c92fb05ec4be49a38c5e26024d0c257105d25a6129896892770e2449d463f840207fc08c85870c7e12fa4cfc1cf12cd267605d84491337005c163499986be13024cbc50d0bfd1d663ac8326932b0df427d43a98ad60ea42b9499386fa0eda4c8c25f0c6625b24c7c0b50889263612f896c9317033c14347598bfe1d6430046438a1e144400c401b8c86006a4c4c17f02e1261e1ca84a291c70d5447143938ad60e4c2b8497184be25c24c2c4e90bad260e2ed85f28c6f18dc000482b90560a124c0c2a30bfd25fe01480ab009525f6074811692f703bc076828492f30a240ea81708c9f193c00d497788ae187a4bac3c50b21030e06180a901bd25ce39685bc92e318cc4b7c4eb0ba525b627485d292d70dec19d4969821a20ba3b6c28d050a02b43b6481f8a3a207a4b3c12d0415259616686a892c7258c2d985b90de1258e35585b10d75257e2d585ad0d55254638d85b10dd124ae099821285ff10a40c480ad0f32006217ec2ff003a0bf203cc07900161a02487c361074a0ecc2b6431986320c2c1054895802a005c15e482781aa0c023e9c1f503e202dc02347a985ca017c106455d87260ef22aac46d11290fce23984aa840b070416581fc83d313ac46141e592a2189c3e989510c4e07942a0819312be13ac0f281930a82189c4a8895f0aba15bc286850509860bdc1748787059225940f4893f125507a627286d70d621c2c36286830382087c41341e592a21e1c164820512ca189c011846105d60be406886170aaa07941e3836307e6102c0f489630f52139436b86b10e161b14334890f0d051ea64b28627040a258c09e858f0b1625440118461108a174c10a82650f52146429086b10e1619a434181730e92048c00584cf01ee03e40a249638b1613ac2e9825b0d361d2428c8103093d07a6313820503d213ac2e9825b0d31254e2d083d083d32544011846112ca03440f283c706c60fcc20583f705f20bac0f4490f846e227e0e088278b6e1e0a0f4c62712a2008c230861703d20efc47e47a98ee215cc15c81b883d3189c21a876b0c0215442e9883104c9079631384610c2e14a4068884505f225443c387a912ca243c1f783f507ee102c1a6882706c60cd42c889630ee207a40f2895d0ba6130c275889f0bfa10d449f896712d2254c33b496992d20cfc005836692d3254c32e49678dee0f0c47e49638a52141428c85510ba6096c44f893f10d624aa4a9c5b70951227e358870b0e1a1a0c2db8473099e12a23d4c9510c4e115c1e2861b0c2e21142a08023019a0344216843307ea10fc4b1420592ca254431381db040a115c1e2861b0c2e1e1c2a0802305f20344487420592a2189c3e98965040a2544313878712a61ea41fb840b0c021dc421a85190dea169433483c3113d25964a886270a72244c40084df0c3211841f28945900612fa102c9510c4e08144a386558a820bcc30c42058b46254431389530f5208141fb86010ee213ac21a83990ba60ef412786551289254622f8764928b076c01184610c36034448783bf119519560d685410ae108164a986270f521dc428c850d0a0a195429c891309be18641f285d3097212fc242819d040a04da32ac5a510d625444ac861b0eca2514011886b05f219524a8c54112a218624acc46112ab117c01149538c4e1ea43b885190a1a141440085d10986))) (q (ReplayFast.packedGroup 6 0x44a2c2c03f0b092aae240854514dd2aa6065806e954f13844064aa589a615d22c2c4d50b092a8e21a88e891af168c46b4aa180d6084a3e1c3210ace0c722c2c0ff0f8616143d64a9f8592083254ec4d10ae92a6e31385d2953310a454bc3b509f52a562a3845b0c3d2a4e10483f495230a642f94a8f8c3e155c30d4a8d8492018c3f747ed87f61fb2545c5af0f612a260ce8138950f18ac1738618950b0e741dc463f8b7218fa541c62d10012a061e1843907a529fe27084ba9157085c4554a7d82d6140a53dc16b05e60a32229c17105150d46229835107b1226614d859f113129e6275826483ff00fc3e140518b660b6402881fe94ef139c2524a758c56185a539c2a3050906ae09581ab034529c609482e3042129be0b584fc91ff179c47f4a6d81aa033c144464984461922535c1b702b1227e1b183f4844b089444f47dd8b661f723e1c0ff0f8529a609185b70955299e13185d483bf00fc2d281de818b023404480c501c1299617086290c35298e263846d0ea30d543a84a6184961eda52fc3c10f011e1611085b90f09297606480e08a4f0054009852694b716d452d42b985720aec00c47af8bfe17f415c82bb0f5d21462ff85fd093e02ec4284a5b86aa12b626784ac94b30a1c0be828c94af23ac145819913112956086849e94a70bc41424a5189e617b43614a4f8bc2293627986c2925f12044974a4b848a082a524c5a50532077a417c255105d291e22f854b0c3d2916065806c9487120c242800893eb18cc4fa444f889e205a31cc2330c71290629884ba82b703fc19f815a9067013c419441b8786106a3fbc1b50add101e20387f6947f08b444c47e58a461f923d8c7b10d3128f626f85d6930f216434947b180221c2214bc47b130e11ec251849f0aae17141a1418d87860f42008c011052e1a0431687070c661b542f382cd0c1608ac14c85f30a0a235c3d886ff01f213940c64a3789b6175a42cc2cd10b1239e031840b11cd28ae4e8843085ab0b542144a118a16127242ec4a30ca726942804509879a28aa21ec4890b210e86067803685ab033c218426f80c62174512401180221a6207ec50901f909b60e08a10831b28ec24f415b88da132424840fb886a228205fc38707790046384815b04d6271416a80110c1a06fc14c80bf04dd0046008860b037e0a640c6826c8023194c34080fb04561b5410c86af05320e8400d88a10be610ec21e80110a1227d437f40fb8742006c450843b087a03ec00846538d021c1411987050d02135c32942d7878a102c51242d582b60b5c16982d5059a28dc34086af0daa28fc118866713fe1b54357829904d627144fa86ff114210ec21e86e50be61424008801b0daa1f1426f8a3d0e0128fe36a868113ea26bc37f4a3d88a6205a51bc6810e0a08cc20187f282b7056c34c427188de1a7a0eec6010bfe14943be415b82b61c1c38485e70d0206fc13588730daa0b34148822b04e2235c0ef81dd0dfe00fc07c86670c1613945038a37147711e423d87010a561c0a138c68110e61b5411582710e0928e6076816e8fbb07fc306804f0fb928de3d28005000e0f2c4864a3587821bc2519c6e105961aea31bc40b0c6d28c60e881d30011288e1e28a0507ea286e22a8022940b0d7c01149f38b061eb214ac6eb13fe19b207dc29501f607724c7c48902c613f2419c3c107b51d3623c84d9093d18e607f81dc85ff18042fe82ff085910de501843f088220ca20bc5150bfd0cee1d6893a82b71a640ad82978e0a288c3404271880617020adc6f307861a043838709067628144f9898f14361bfc1388667007e10141e183d3037e077c14b8451089e10dc20b815a84e3102c2e885d509b60984128870103c31b544d386ae82b706fc0f081df01f60a3c31c87bb0e9a1c0c16a815b04e1286e34080ff13e606fc0f088d7007e1b544ff866693e7085411885d50816199a4c7c98f0dfe139450d498f8d02235c36a89f307ee1754125898e93e71c1c34088d70daa06fc4f98703140628be21a88ca945b0cac1fa4a2b83a616424ffc40b13fd28a64fb85be944f08cc2df4a2580c60fba08ec121023a13da511c23309ae16fa510c4a1093a061c0884a1d911a0ef250cc06304191cfe09188ae86770cec39f870693eb13943e2473f943a1cb439f87250d1a27d4352473f943a1cb44e78a051442286439f869f0c1a23cc30482cd0d1e14a429586930d3a14642b5847914451cfe50e86810e0a08cc39f4a238976127c0da8133022128862618609144614a447a8a210b7a1c72511c4c309b216f438b4a2188f6144c27d85fd143f17fc3cc8a16943b1c2427289cf140a286e30688f3059a1abc3e286d4943311ec28985fd0bfe12741ca8a178176111250ac00701ce1e92509c3c107b1284616981fe941f0ecc1b0464b88f2136c25c4463874a0ef219dc46304d60cea31bc2510ba9015e31b864b00ad283626f85d2941314342fe49f388de1622419c5150fa217fa19dc33b059220cc36189f30bda1bca4f9c9f30e5a1a0438289f50d3127f61fc86e493e71bfc37283c10e0e1a643ad81bf0b1211b423789fc9067273c41989cf0d9e27cc3064833940a1834384433b9066186c3618a090675282e38985b10dcd282637285b10e11281e12885d28677281419d8698940b179c2f686fc940717f430082b70a290cee37f86f30676) (q (ReplayFast.packedGroup 6 0x198c11d85bb080310042ba4bf7874a0d825fac10703e92fce20185748297052c03185ab0dc92fc62a5854d0045052e5f5814b17d2090c0e3820f041a2f6409a813305f20024401835b17da2fc42dd8bee97e32fa45f58243038e083c09a814b0266002410682f910060d6c5f68bf10b7610325f8cbe917d6071c1218bd9041a0be43ed800f008a03840454bed92b20f1c1fa4beb8b521c020a5cbe90486071c2d485ab0006016c02087db041e083417c8beb0dd22b9c1e4803717da052c0fa4beb8486071c02d820f041a2fa417c880305ee01042dd812d17d62fbe007840d01112fb604180a901c12fae1e48a0508be0fd25f4c5a70e112f9e178861e97cb07340e5800897c70f042d8858897c30e643178be106460c7c05a8261003205fc061828897c30e640c18019015e2aec143818f03aa14340b84bdf85d618625eec655179a18625edc5fb03e601144094bd9825a083a2b3c5670ab6062a157c2b1055e00623b3c42d085202643b344a78bb60b3c2d984a70c152f5e4d48a3897ab093c2eb4adb8482071c56d465d97aa1984111865c97ab08ec11486a897a717ac2f486c097a30bdc5c24bcf8c0220c42fe4bcd8a7e008a0b4c16900450a863958574853f0a8414f801897971de43014bc98c460ab25e3c2f11656187c109824d1385283e25d8a0f09792f1616d820a838719f411c86d08237087c0e1811b108d2f0e2cd859f0d352f0629a8bbf8a6e008a3aec75d09f614040cd853500452ef65de8683099a1c2a5dec4c509a61a125ddc71109a61a2a558c28b050a0334558481d8b5220725dcc50d09fd232623788c8976f02b40524bb5849a28625d9c2b90bfe061c0fb4bb188ba008a5d7c5070aa92eb60868a5509422eae1cb8ada97531abc0918700974f02ec1614ba5808a09544de495b8c32185c40380d512b52e8e28a84fc9697083c25e8b4b09752e861d783c508661f1c2148b9f815e2d625cec02700d9262e06a898a9737132446fc46d0b46237a2f2c7750bbf179439385df0df917962ed85e50df52e6628084fb033605ba5cbc07101ad2e4e27d8b9309fd2e5629989df09fe18645c9c489033205ba569cad30bf92e463178436895b048c25643a18b1a162c06983a0971f0eac1988380971b001c1bd81709717138c25d4b8980d2084a5c3c361000a01ba5c2c54d0c3d2d660658b589707136425d4b8181320a2a5bfc13300111d2e2d6874a96fb0be44ad4b7b835215ba4a7c2eb129d019e033800896f3034401b4b77874602fa5bac7b10d212dce26a848c96e304d425d481186aa14ac4084b6f8a562c3a5b6c3f911352dae2ed860896d30dfc1b04b6786aa20425b2c69103821a3a5b1c38b07052d8636280ff0cf119de10b822b0ced2d7e06882fa96bb10cc21480af01452d6e009844896b300b40514b5788721bca5aac2c1086610a4057839508912d4e094820a96a302dc1634b4f88be151c30b4b4d8a9218625a5c0d10f452d260cf8022968b05045a241ff846207fa008c1db00212d1e2d78b42869313bc1a448b58b5e22d24dcc1d31371111e05580188887110c00a8446968b181c3d84a49837e292214bc50b052d004630380109687178c47a46398b2a18e24f8c26b13e1211e2d98846913308b444c43518b620d424eec3b513b922d623988b493df162c4f740fd899203f2492c59b12492476295891c95a314f45684a818b3a2a023f6c5970fd9113e2f2844e93c712144f148f38bce23ca571c48915c529c61238a7094a7073c5294a39832e28e2586c3ab16192ad60748ab4948b00b45224aa9805a2aa25a0c251049a19f42d58688967f04442514b3d8546180259dc23f05ce082a3fdc2d30ff52ce600181070fa52cde09b84bc966b0b3c0918abe966707542c84b3185662cbe31885fe965b0d8425e4b2b839e0bc41054b29838e018c121820e91bb169446e4b27838e1f4c57f800315cd2c9627287b8952317842cf8a9096470b3c55f40ef81de04da590c0ef0b2125be131896e963f03a40894b1d807207e258dc16d09f91f1e1e287c6963304941054b178a6618ac1708618962b1efc4ff806c895711b42554b13838e292a588c3c512512c3e2d9846d09921e6a586c33106c52c2e2c985bc94030834500821096130f2c2c84b07848e259a320c3cd0c812c162f082930be52c0e02381f696030dfc2144aff83ea009c3e94afd866a0d8a40dc63110350536109814d04192bee050828a8103020402643ff87fe226a57cc4390be12bde426840e8693166c1a44af5814210c2579c4cb0b852bc61a6892e95df0234045802700e91d5616d8aed01561d52576c23f03e52bae0db856a95d313ac12785d295cf083c544820c923b16bc48e4ae5800a011a571c16d0a012b6e0fa81f1016e2b6a570c1c903e22b7e15282a700312b760e5847f03ea07c424f84a1016e0e5c56dc18900312b661e68459013a10b256bc3990176006256ac2ab0bfd0ab630085fd055a204a569c51505761802568c4e1159f04ac25d40fd8b3603f2566c46115970bac30d4ac98a9a0ba430c4ac788fa11fc0044ac58c6206dc2b94ac389c204da560c03113852afe0de821703f92af62c7820b041e034403740498056012255dc0bb015e0a2255cc38907012ade05680a2956b05ec0b74ab3816a037a558c0af01492abe240854309812ab60f981f704b6) (ReplayFast.packedGroup 6 0x307e60f8c3098970ffc6254c57938a179c3664c558342066427e4c538c1a314634687250d4a08cc346871b103a1c92618cc310e4d313e2d785b30d6530b66168724927b167449e4c4b800e0d1c1a1847f093600541c48c4b189b0354066842e9897000c011880301460664218858f01ed312605580a282e7004c0b948e588fe2392623c06f0b792c8659084c087ff001c1ff836f0685022e044808b0162012a622c06f188a1bb24afc59312bd2ea65d4868087ff2fec27283fe98830abc11f81f0987b311c217442b800e000c1e28c4708550ffe00f83ff004231041808bfb08fe001c00182c9098613644398343002a005c051842f089611541da89510e5a2fac61e4c4187fe007c00380031882311e05180150685311603785b50e2d310e301830b0bf9310622d842e987b30f45e54c3f8e421c9c1a48712983b308460e8c3b987630e261ecc310c1930ee49f8bc3092130e638686e70e160d5445a449189220d2434f80ff0d0d30763938bc31399254660e89510de130de2de8c338b2616543884c318bb6178c38f430f861e0c342b748c98b362322616c71d123a1c5a431c06f16150ffe00383ff096b13941a343ff83aa001c2618bfb08fe126c27384d90686005c1c4838f15c630cc25a844b08aa0ed439683ff104621cc301827301ee04644318951186a306c457871c983727e42ba48638e5a1c9437889f910c50ffe39681d500420b2461582db12c616441df8bcb0e0230b439183ff0ddd2f2e3948724896b2fec619800706860e2457184d905922f2c60d84b50a5230c261ac7290e2d30c661887089867116c29f8c1b096930c64a88c2f8e0e307c3054c2d983e183249ac06f126930ae0dc8c298c6a15ba612c25b03e1308638887190d162e6c35149518b5e254249fc93f0e1a11cc3854c1f8bb617743904c1d8b6a254260dc47f03aa25d260cc48516652fee003834687fb1b941fe866697e72fcc2dc85b70dd12fce35585b50d652f2e5f9836f17952fce21782750c0512d624d847f03aa001c1a18389071e10bc1db828106ca12d407b4bf180de1adc2dc86ec97db0e3c1a14beb80320ddc4ef4be9839213f4287864317032b7c5c04bb581a2032c1464b89819600b403a4b418b3e1ec2580c3cb16012bce086825303f108d6037823515e529fe2d0848c94e315bc2b4818f02f2139c0dc49e3918e0f441e186e29333139c5d649618a86187a4adcbe50b2125562c681f48b5b07340e58c228b5701741fa44b788f2137425d42a189a21ac20a5c1cd001101be03785ad0d5d01be2d5806f096e19f426b814b05421a52444c0cf039e0a344c5817d02e10a8611982a0896f2fac5f484b70c1f117c44486130c1e2584230845f122204d44aa858d03a2306a4aac135042630741f589e29223074c01181351711222629c895a896f12dc4448910896f303c25b82f705f2281225bcc0f03a6187c25b8b889113222430f8b85184224ac6118bed0011222617b82f90c222664502800909062a7410484c08f831f0430082b70fc91e462a08790910b14fc5f347418252084a2d4c2f9004501be5f4814b0b5216ac03786950d3a04b43a08885090a255460e488597d2052c03785a90d3a04b460f4741829601bc2d586950b521d0434e406f97d216ac0378215045e08d4442812d14e21b4433182e7111230a42c68bf114fd29c60968a710cc2018c10787418e820d745184a71825a0b9c44489b903a23092442c06f046a08bc10a8be90b5216ac37486d90cd60b9c03189b9176a29c40e8800917da2564315888480df01bc5f54a9d80460d645f6495585f20bdc4cc8a0512aa2fea037c12d17d230ac03782f9042601945218c1e80df3064615812d02822fa454e821304162fc45a0806f000a138425f83610762187a54ec5ab080604b45f482f70046152c5f98479153a1b9a615c12d17d2163460f4c2985f2309e02f8210983f14e453f4c199832307c0e98c258e82308e1ae80088e8313843a04c2180d62fc260fc12d17d22a8460e82f7140a25545fd84e1097925564aa8c0e983b2a845c48bf11486306e6088008983304b45f481d1090a2a844cc854d17e712ec2618bf295430be45504c1789ae2fca60ac2ed05de008a609c06b05ca084a608c35d09812c1e096824709c22d2c5834909832615ba2d3c23d1211052e2d3814b0e1115de1da80d50aed303e03483c907e9303617282e300452dfe10783c9078e2dfa5e8c53b0a7a008a0c1c5710ad2060c0dc474788c201ac17c801d125612dc5f6874707e9052e5e882f9029611842d48701181714e430f490989ae2422604c5390f21301e1bf8b98980b071c1208966933304cc24280230a9626625e8c5a90e0216ac5e886e49803071c1208bd897a3300417b8bd1180a1844309802306be2fb41fa858b07922dfc2604c059222300417b89549803071c5e882130b5216ac6008701026a008c22f86e49803071c5e88c010425300e09a8a0507e9300630f853f16912f462d48bd10e012a161b38a8506d52ffe2a3861e97f3071c1208b5297a3052c0348bf117f2290c260835f07d62f440114bfd96ae17d25fdc48300112fe60a58209026a291c01144018fa6011c00981128297052c2d585a90dd2198c0e385bb17f62fe436882e7160e19f411e840097f7130c0e384d109ae1b9c33e847904822eb25fcc5ab0296)))) (q (q (ReplayFast.packedGroup 6 0x32d410383cb191e2d14651849b006630cc3be82ab18a60cbc439877118ca0c0a629c1990326062a619cca309b200cc1ca8207196a0cb419583cb191e2d146198c6f183e139c24d82c90892026405c843307fe112c6258c5288a70bb40e7845298670f2c1798c3300460e9c64ac433015e1122647c32f065a0f2c2808c550b8a0a0421980d51929319e37389370e1d1e26179878898bf0edc0114c3385e60bd4011845b0a7e0eda1a2c4e7068930a61818b4581aa32924eec4950b21264e48e87009213075408a487180462f041be84fe8f27116c2a3899287ff072464e431381a2008a103c033194612541038c55196a001c4ee830587960c12187c2271039052e2c889c902950c16002837f07fd081e65184e5040d0bf63678c8f0d49081e1828ca3196a001c61980d50066126c1ca8909040e0bf43be846900420c040bb88710fa20c4c0c542fd8bc6001416484c309ce0c3c17e8792861f035465442fd886a071c65d8c66840f0c144848c6f0bc6328c65a832b18660354019841f0896126c24a83950592130c187877d05fa081c1fb872918bd0c3e182890919460b2418784e70f250c3e0198ca3072a30cc22480bb0172035422a8023032606846408305093607e41878c2892130c146518cb5065600cc6198495098613744848c6d168a035420f8917195332a4234490981aa1154401802303421302182cc3301aa184c22d80231902242217ec2fd060a21c43e883130332062a619c033196a00141e58c32997b07dc0f88243008d0fe637683f9118e1bb2633cc6f185a165c65e8047048607c44518c66997b2f0c10a8c6f0b7d32ee05c80bb03ed32a600f8ca8997309045e1479398de276c62887b10d921b1c36586cf0a561e4a65bc1a10c2d32d64418032968b1cb43948cb5168931060e38c40996b16943504cb384862f0a658c0d1019a00240e98036995f0a641498692937727e44dd86dc995b1c64391881d0d1532ae36287e90dad24260d08908995300841824ca7810a0992619c32d07fd166e619870f0b361c8a652c01f019a24ec2194ca3806632861ca834a993f18bc4ff420792ea081c1f84c99857224321ffc3ff08651dee37789370e450ffe05780cd014500ce64c83ff006630f42bb877a993b2b7c0fb4c95876a008a3bdc4fb09fe162c140843087ff00cc3bd849518aa0ffc64a89dd81aa27740114c9580661dec24a83ff160226ca649c0cd00120f3421649b3987a26cc1a14c438b32165434d49b3802e2e6230ac1a102be2e4a019c3ff1366126c0198c95192618546218c9b190e00241e5834108620a0413a8099003206d40c54c898c82321c21446158c2a324c6448302992b00840cc81930eea24ec57a8431001209d404c83411929326e01183ad15e9322624a8c65187a31ee57a800898cb073c5844af5879a2bd2621c641190e1d8c214461585e61e2c1798c930c82321c63d40338066310c30a48b78e3a1c5c3768473116d08d639286a50e3608d433946159366139430a4c4b8b3a16943514a1b87ea0fb42058a448c2b185450d89b307fe0b246448c650896276c27384d918a2312a632c6151926286c182802112760ffc3ba81a1006626cc24d8c65193632041874c9b83f231242184c898eea12546444bfb80de2fec3924a1b936613940198615192626cc24d82c90986326450d8c6d1936314464e8973185932766288c6d098613744b98b458d961c945a286889937071c606823f03e20ed41d38309061615ba50dc2e3143532661ff8775136612541ff8c88987b0e2419683428c2b00cc4d983ff05d212543ba8c930f123222019cc93136612541ff803305fa0c0401087751276185461e8603086202b405181d3192f25d42344c958316006261ec9b309ca30f263bc06f0b7d30f60198c930602064c0d08021185332046144615992600cc180802112760ffc63b4033987a26cc24a86151926116c640893b0c260ffc3ba8591086200cc64a8b7d03b1325624a88f712120bea649c01f12763132648c6e10de21a94392822f0fd9323e2d287b0991b1c9c2d78718987b0ffc61e8775085a10a4066893b1917008417d4c3d936612541ff82f919120f2c1e68c87187932262c8842d085200cc6434a5b8246296a643c32d00112f0e0e381f48b471ec45e185a296c32d8434848118e1e1c7437688110e2d168e38885a30d451fce03787f2990b0cac1b04c838e3e14ac38c4c81871e0ef263fc5bd186a31f646786ec93671dec160834707960cbc218827f0b211cee39d86b7042e1b7239dc72f0e751dee1ff82c1189a26cc160877a98f7008c63cc45b18ef1dd42144c758e021fd43724c73956e180a638c5a10b2e1c3a2f1cc710bce178c3644c718d9e17ac3904c6d80de31b43924c6f80de1c5c2d78724989300a46244c6d8b621bb24edc9db0d9a17ac38f4c6b8afe16bc342870b0d3a07fc3354c698e261c9c38d89d30aa9319e49b86ee93670d1c1a58005136531960c981a1055e0c2c631c38f0add318600a80170585238638986a50d1a1c6c4e988e0989f313c35d85b70e35317e306872498a3317c2c9859f0d41312e6258c5098bf1c8c2cc86a2989718345fdc06f0b661ada1ffc3ff000e312c5fd847f0936317c011809f01aa10bc49d83770685317e0ea819d18bb059c07b4c5b85ea008a62cc70b123a1c32618c9cd0e4d) (q (ReplayFast.packedGroup 6 0xe3c41581a88beb1ce42acc223044e19ea0d4c02303721d9a077c32f050a03bc0c785f481df001c0778170822b1cbc0b083cb065a0b542188099065e15642708033022a09e42c84115800e0454197832b035200641c789290ed220ae29e87978ade06442604769800e008c09b8b0283530cbc07781a90bea062a077c0230ece05e414281cf01de2c0a397cc6f02c20cb41e5843105aa0cbc2138559183e112c19e84c309da32a43b48023190206b4397476998de30aa3b3c3a7076a15ba32ac6db107e1ad22fac15d0336318c00c455981320f2c261849b09b20d0463780191856008c0ae84b58352062c13c89dc884f0f2c16a8a99198a008a1a2c6270ca9058625a8160867724b42804161806617d419d8559084e05841a2838918f5109e57184270e991d762c68427123505865cd84ed093612542ac833b02c217d401987670eba07540b6897b01ed1d763ae84270ed20a1a3aecaf505aa1d723b3c4950ab20cec0b085f500661d9c213874d0ed220d23c4c0b7006d1d9e218827b0a011d360ea874c8ab305842148389068a30d419d85f502c21d9c0b2842d013e10a41be80330f2e0a1441587890ab11e5e3208797030a0024244876d13ca008a61ac5f5067605843b38165092a13f424d8c350ab315640c54c35867617d40b08797106930ce62185bc86770cec1a34c2d8a8218ac619433b82c217d424a8b33067530ae225845518fd0cee2fa816119120cec63d4c1b813e0a325cdc4d9068d2d960eb859096070ec41da84c0913704c4011416182c20d1a3cfc7130d1a2e6c352416189ca0d1c0b083c50819111e36c82cf0d65058626c83c50e5a05842238c51188a130c66a4447879a00241e2872d0bea180c15185fd02c20d0c00a838f187a311424d83bf09862b8c3b584e70aae111c2258c1b113630d2223c00f078a0f340258365188a163c2c5842f076e027c22380e100ea02143cf8a718b2e22dc392479f878a1cb411a8c1b0f3d1d360b6828c8a9f1ac436b82cf18b105864418161068d111e011812f058105862728160884b167435c416189361d340b042c198ba008a0b0c49b092a17d4019816115ea208c0e484c309ce0d0c00a8017071e111c1608b0316ca0f142148455084a153c4f28008884b18d45388c2b0ade10940044b6598de335a581caf515c600223cfc6b70dba0b3c616444783920a744178b0285832d9424a85f500660b042c84425832203da160c775151e116c212879f004505860e4838905822b7c24d828511d60ffc050844702c2321a0f0c1e10d85272e01089ca99b3258c4b24ccb826a082a661c02715cd32f635882d318b1328e39386cf16821a9247ac70b0d0a1b6446b869c915b1a0c36b89a70d611a3e0e382451786164407589ac8beb0d1c0b4c4e502d107860f0868083ef07dc0f8825d008d09be3d586b6810f16f42df8409042a1a3c031826f14ba021a0b4c88302d1171e2fa8caf0d2223a435e43f98b7a0fe2187c05f004505a61a384d90b8e0c3c0b488ad0e4a21cc64e48ad8b8e0d1c0b4860318de12542618c3d0b2e25cc1e2843105aa332a187c347061e05a2215cc6f19850c3e2fe8495187a271a0b4c42b068e139c26c81690b8e130c66c8cbd194632f46678c3d078a31bc4ed88ad11e623d4343830f0d6932f666787250e361a3418786ba99471c7449dc6890e2e1cfc35b442b8b8e0d1c49d8cd90066126c26c84e70855289e38089198d86328c36a442b878a31bc2618ccf068610ac22a836312321ec43658679144e1a4248cc015038e2464121823f082231841f88069197924660e38a19164d10ae1a18015187a0f14215842f16b224641fa821306c6008409c4cdb993a1c9266cc5c7068e136463784c319af333c3968cd58b7a1c1263fc72d199e31fa65ac473117931963068c650a5632d2519c02d001124ee0b485c7068e130c26c893a93d328cc367493b803e24ec4f4836319aa1f661e287d899ab31bc3968bcb0e5222da65ac6c7059a1b624f4c0d3019610ba4d9ca7109f905a61a385c7092a00cc2618c3d136613ec28080ed0a6a05a40798cb505aa0f144f44cb5996a33541094a9986fa2a6266ac0d3085d2a5e1be8a9699a7071c12081f093d31cb466789e90e09334605689188b8f1dac2e34ccb815a332a41bc8370e01226e44d86ec999b1e0433645c78b8e2d9622e8b648c3b14cc30e44ad86aa12b22e3c347006633342e38a950046152465f87748b8f0f141e6858f077e2a3c24d84c309b2139c1a18015188a116c4ed872d199e008c2a086190c56318466885bd0d961c7438b86b708e6171a668ccbd0e5a306c3824ccd999a0d1a667c59d0b2e1c8a666c495187a0d0c2188015199724642c84cc98d961a2438b86dd134e1ada013c0270011331e13489ac998b13ec0cd850091e71b1c47986b299871a3c2df409d813a00220a8c1f302a207da4fbc9f710a9330635e82cf0d4d32fe244816909f9263e049809d131e006265ac0cb013a084c076800896cb00cc547498f931e00224abc95716c932b6387871d06921c8a42ac59b0b7d1cbe42a856e8d1f1cbc39d868e91271c3c38e88930e4532a62cd8c30994b1b3416686de994714ac47f4c9d8d961b741668c2c98cb1b2416686da986706bc2b749098e461a2c35c8227195900ce01984e519451e260e48908840f1e2430883b68067) (ReplayFast.packedGroup 6 0x15d62de85750b261a2c11e867082d311f423f8169034f303c563401b803619340d3472586f20022301c3790045159e00b8b5a8acb1a04381873f0d5d12d6295884e89370284004449588660e2c56f834b91d60a2c0cc8170852f08640de88dc84cf100c2de41778e321a2c39186df047220720b4cb0d10520022051c1850511021e1e58023013e10ca042c087072a0d2c26c8033806632840434033810e099c0428033151e021c2b284b502d2180c24d8007065a1df400284410796021421980a3003a21cc0bb82970ebe05f42ff41778e5a31bc24d8495098605dc2b388f70e521c922b3c395121a32642b387ae8e4b32746484603810e12d40b4832d0aca11041e5808508662d6451645c593aa27a22b2c4b502d20cb41e58085010e0e5464a43f38cfa1ba437586ab02460fca2abc06f0e2e16dc35b44b5893602140438395187a0d0c1e5832b086602bc04f80190b8a0aac0ee85650aae12d42b345c5810e0e5461e808506860f2c64a45bf8e421a7c48f86da8a9f14cc2e244b582ba317a20fc29f05110fe62da88e2867b16942d0869a84d318bc4364085810a021c133c395046b13941a541158e0e03be36187e90da9021604383950696045426c8c6f010a21cc2a78033010e108c3be80ef092205842f1844b04060454384416185561e32077c115010e0214220877d0a9e05842118435006603ba08ac087010a1df422d845d0c463204011854116f503be396833d098631b40778c7107f103be39680050986139c26c8873081a29740778c6d14e103be63680ef0b7a336a077c00f18da0aac52c88eb039e012c133808d046a26ec2df88b6810b021c1ca834b010a153c22b81610922021c1ca8449017602d4009832f000e108c20f844b0066130c27384d918de04540ba80ee822b115c4758b11022a1c7449d8724822b31bc08a4085810e0e5422480bb016a02e42a781610846107c2258435096a116c22e8c81004630b41a5844b096a333c19780050986126c27384d9081a003c622877b0c06276c2e388f703f2270404282688c0731143bd872d1016257c38244b58696130c26c84b48b931a0411386ae8a9f05841978007010e10841ca84c30b8a1d7c54b8cc50a521244011854f1732004c0be8449138e17fa2a7c72d08ba31b422581650efa2f2c5b5877a82c3220c043c16107960cb40438428891b24fc246449188aa1164011448d891a30e2190c285031e0c7a0d4c1af0645021e0b0832d0352021c27283cb000a0d2c00a8a2a858f1b3464687b08353021c452808709be13ac2728161065e0cb41e58033067a10c416a8427058e06a44948591039209e461085cf0b9224f42618c691876102c0618321092106a604384e50696005c0b083cb065a0b54163843101320cbc21384df09d600cc19e8c690c0606a4588893d120a1246261854f127e124461041a989be13ac2728007098611a40108171120a06a2301c08709be13940b0832d065e109c1e582d5058e13ac003834b002e044c1958005067a130c31989a1183a2c541f842c788b60d1401141a9858e0a140d488e1184106a649e893f039e3084248854e810f058419683cb0852058419683cb000a021c0d4843105aa31ca25acc6f18fd0c7666785bc835306a40b083cb065a115c04380050862274400a834b098613643968ccf188a33520d4c33d0066058404383cb065a0b5419784270862001455b89d101520c7425a80130656180c27086350352008429e8c810f2d180e4ed844b067a130c6378203187d12d63e1859b0986224c10a806f10a910ae19181af00450c760038005065a0f2c21889d1002605d405482d5156e112c26184d918de30ac01180ef81de1c244ed820398ca1822077c4e709b206bc191831d0aae068c09d820313b9021e0778bc902c20cb41e58431013203bc25a8823065e0b54261808709c2180c13c842b0042325a215c09905462974007800500960f2c011845518da1cb42068929171202144dd87290e1e1a2435085850cdd021e0b0832d079610c404c80ef096a208c197842705aa112c0028033098631bc276804b0ed209e41518777004611a43978c6f0b2e10ac04387408857165c215477798de112c22a872d186631f438b47698c0603ba397c71d0e5e1c92043c3e7010d1cbe5a18716896b0d043bb860281df05841e5832d08620264197842701de115c16a845b0046320425a832b000a00cc2618c2d0a82297439784e10e5a13040cb813517e22e246338769050a0a3c381872911521c8a3b4c40d17e2319c007872d03760724025808513761ca439186890d421b7414d88d88e5f12d426187070e5a311463387290e3a2ebc38b44b5868200640ae849b096904566678a2881df0584196832f084e0f2c16a843101de045427084d9065e0f2c2618905065e0f2c494872f0d421c8c38e870f0d1203fc464472f97f627da08ac099022a1da4397829d0c691cbe261833d065e1cba408c12903451da61a0829f0c69045608a833d098632b408a84c318de100c61b472f8e5e3144637846916221da4391871d0e2e2ebc38747698b7e1da410e86b50d720d2435847698d361a8c1a4869e8e5f314463784c308aa1c244b98810822b31bc261849b068230ac00c802302ba159a077c161065a0cbc21383cb0862026416a832b00661cbc2708115039203bc56f82a5053a))) (q (ReplayFast.packedGroup 6 0x9a42bf8c4f18be310c44b843507ee102c63285a111b2197c63248f58d4a1a340ff867284d3155c2758c6283631df4220843f049e09a43e881b115320c9c17280de91b31ec4363457f8aae13ac62f82950afe1b1c43988f48aff318c2ab82d7078a317c14a88970c5a21cc17f84350882204c2ff828f0afe1c4c2d78c648aff0fdc2d08c590cbe15fc2d7868d0dc219cc11b88d88cbf16843d88c590cf2197c19f81ff0b0e254a631c95118be31944a88c6298cb1b1434d87130b4a0042631c5a11231317e2ab829518bb18b441d877d179d20c64188600892713a4122849311ed31663488a8b0d49310e1e2842d08522c3450d4b6796020f142148591161a12246078008892f067409f446788fe119a249c497092618f25b0c1cb16712d6e01389ac95c718a44324a4b91ea1b1a3e4c5e70b110a563808557052a21143e4870894530704357497392ae162249dc67d0da21a5411581bf11b124ce12b82af067e1eb44b983d491ff039c00447c98b5e155c14a884509d6139436185a30aae23fc3e484e5052a13ac261893b13fa0fcc1df880f8b5e1b941aa880f023224cc3da493b89d616bc256c46d0d021b9425686ae8f93155c272893d0b5e0a5442284eb1276225c2e787c912331ec436147c9878a27241f98919161a10cc21480af0ace190c16181130f922e6244bc3c5112e0fba1f9c24507e524ee2ab84e5127a0a5442285af09d6130c49d87b116c2273623687ac92770f1412b89c907e624645868433085202bc2b38643022624ec5cc80090052255248cc3c513922d541fa8a1b09562e7c216802706ee159c22480bb137923fe2ab84e50dfd0fce4e481c70d1e16445738487004d0a562ab82950c660fcc48c86cd0e4e323464188ff0dbd246614a85570c662732457c9190e0512660e388af123a04641648a4a852b1c042ab84e507e60a546348499139b155c27289a5927a2c7a14ac2950e0d1ff646786ee852b155c27286ff0986155c27284eb07e624f4246893f067e27342d783d7134a1b2434387b10ffa095c2058295044a1ad45148b26844b0b4c11249cd8aae139449e83f309862732246c6ff067e1c24381893d0a0e1232414c8290d91225e1f68b0d173d0fce2ab86270c2e2b8c27584e509862d6c29483f3112e2fcc49e893f13b6310c5b386c90d9a2ebc3624b6783822d9c3584897927a24fc38a88970e310fce5f9852907e5310e5f988bc952f148c54b4897912e1c2a5cfc429173e10ca61fc3af070530ee41487149873043465c490d800e11f44864c35803e322a616c2f70c3d252e0c2894a8e5301bc39444378c4a10da5d0c69b08da1a724cac54713292c662618c4693670ecc5d049a986fa26a23bfcb590c35155e3bf870484df1c5c2ab826e84cf01bc13347f785ea0024254c3cd095116f623d85bc8eff01bc261882a863b01bc261831c82df11ec299850b0efe2c6427e8cbf13661fdc616816e98671cac4314c2b815a0b0a60ec38b0865301e299850b180d2c2e03784c31615301e23d8c5509fa2ad42514bfb8c462f2456ac77d0a422b521dcc37d17360ee43ab4bf183322ee42108a08962b188c58a4bcb8a8218625cdc6430b792e5617c82f717131e3401148ab809e22aa5c0c00507052dee2b3849496f31c2c46786e696d7185c2a8876a95c70f145714b5b8f1a2d6a5b2c2f70c312d6e30b8a8f16b315042d44ae388ae2b8c3c68a8f0a82008c22b8b4381a203343268432963f1b0c37f87030a0e2c1436a4b1d85e61db40044b19962a116c1de477f802a005c3bf4b158a66185a213c48706fe109a57dc5911243162c05089210eed2b8e22b86168eff1dfc00c44ab879612aa56dc05d00111dfe1bb8b948a2b1454220877f0c012ade21f87790bfd2a663be85f903620c7a54bc43f0bf929c61e281c7144a2ca450c845508b2200a537c0b1016607ca52ec56f017e13fa496c45508b224b2526c50f123d1cfe21980b90e7d24b64968023001205ac3bb4a2d83320a1a515c4350bed28a607c87ac82bf190c29b815e93ef0a7c16e832293cb23445b249dd8d8606fc34c49d183a22c624c3c9870d2126ee3968a19081122de14f88b6935704a401149a5867e0d220c5c511031524b624485bd125a008a4b9c0f9163924ee0038487180d24b629b8cbe923f0ddc571474183ae1d045bc80229237121c1bf85bd0e5e021a471c099086523860e48b810031062e15281b302ca04240c548dd878a02840eb87410fce0a3422c816b00451db624481d50ed912a60eb874086af14b41ab84a89193072456f88b7850e0a1404c88a48a5f179c52644ab890e26aa090c1210a5e12aa452c1650031224e0bd8b1e8c0b0a8c302486d95b631846694855847208ec32c449989321c7a427c6c70a561b22415c4030e5120a634386b50f561b6a40ec0690011194602d80088c7b071c25181f508fa11fc66141f9808a07e21dcc0af0865087634c821d0d5d0e161e6859086d318f43288368846708cc11e865a86d30d9c1b4838507711266652891c80671264019480b84661a023e1c38315e91e5e64d86408e4b1c9463c478d88b619123bdc02304fe0de4219477783ae2bea3b4c823021e1df224ac1c901421254320474181421904143843301761cfe1c584488147269405181108e5f14dc537464d961a0fd22dec37d0a6a13ea0d4c2dd0351) (q (ReplayFast.packedGroup 6 0x5be081816e8e8302843a0420785ea081a0d8c62f036115fe0e9857e905701bc415457580de15d2190c2dd06410d2e0e4834a947f1214590401180de0042444c01d111117ee2fd8be09457005c5d94a2780262e92511c1c914ad1cf6037873c93c3169451f43b988b60ee21abc5b106ad0486264812093ab035464949af80de30da160c1d50581269609a8a2292ff090c538415f8026057a49bc54916390c161828b00880f01bc20348bb890a22ea48cc06f126d09b62d9826c8eab071c3aa48f58912278244ec06f11391ece03787b28b8701bc2e145c180de17022e2c26b0b891cee0ed873a91b300845c6427984f2334245fc60718ad22be1f48ac0865b0cb455c46bd83122b5a329c623172a16022dec5190bf9040e28585bc80930f341e580490206002217fc33909150b2e37886cf0ce61b8416586ba830723d4389403d807a09a431682ff030510be31682ff915628220c1c03d0c5a09a40c183c511560bfa08ac62d03ba146408a85fd08fa1df40c2818112ba2fb42b94183807a18b41348183140e194a0c1c03d0c5a09a435e88ab10e618b42fe82ff0c02204c28f83cb015a174c217833704c630fc01083a3030522ae21f84410efa204c2ff884f83020ea235ec03d10e6317431682690d7a0f142e982ff04ca10fc220877d0366204c1d4c57307520ef235ec03d04d2194e316897e822b2a5c28c8850807b194c35e824b022a00f4455825f04ae09a43cdc0571896313c46c82fd0f621b2442786a70cf211cc267879a915718a414946bd8ca600f44578269022a22ac3298245007a01dc14986bd04ba22fc38046bd934a1af245fc8bf0e1122be2e68896915722bc134803d11561742149c6170c361e342a08292915f189c3838653007a22bc16b8172915f312c627817304c62462329c2690ba618cc1348115115e194c03b87010e121c0c2d78a26934b1b2436786c70d4e2436167891c917f16bc006821b1876275448e48af84d2174c319803d04d2175c455c40b0f931c1c0b9cc4b02e61b0a3dbc6e10d4a1c9c3678c590ce51dfe1b187c68ca709a454d463d821a334a23ac10715b900f6134803d0f7200f408a89f508e912863148a9888ef174c130840e88eb1b0c08a803d08ea2fcc62589910f6111d631982bf8c361e344a7405780ae078a10dc10d04b62b7409fc15902aa06b409f41e388f6142c24e849f187a194a0efc21b03bd00f601e870681830a443bf40498b160f2c3d2403d8e0209a408a803d00ee01244a881e280ef11ec285849d093e30f40878107173100f602486c312a2045413480c103f6312c4a889c513fa32bc15f80770dca277434c81e30a1611ec01e849e83c722bc38440c18d86312c3d884a100af11ec285849d093e30f4085810317310126134863d009100f607c8355078216d42c481e3119e0f7423a8477007a030402b463d9262189c503840e809309a402481059262189c57b40498d86167408a8049195e178413488450a2e189c2a0853f0c36174c17d8263019a18f42c583cd0796287400487a5020a06e42b985050a3628ac19b47ab820e1e92250c957189627143728cb50e050afe62581738cce277465786d5147e1a6209ecc350c3d03de16586668093189c30d85170a7e2df4313861b022a09a42e985170a7e150442282fb018e033407b859d009103de313861b04d2174c28b853f0a8221140f4813d057e162c2c783cd0796002408387a702e603da15fc0cd168a10b4219838b070611f42c881e7094101264ed82bf195e099431e858b079a0f2c024800902061e9c24f80bd0a0a28aa31ec42d08660e2c1c1863d12191e1612285d28eff06fc51f45a38d3a19ac342858584621612165c2cb03821e1208ac1150c4e186c3c6894f022a189c30d878d0a2e15041498845127e276c49e85a30d9a1dfc3778bf3117e1ae22d1c115108a2692149c3c51686008a08ac93d0f6e045438087070d861c2436a85af05261eac34c89dd0b4628fc13186668f571c242d786d5048a096c35787ab0d0104563db8115127a1c1c36187010e121b5414985af0f920f144d7869913ba28fc33382d708161abc45583ee8f931c0438485af0dfe11b43838a4f127a1b941e087c9101f27742c447c984d2175c49e86ff0e121c0423683f70b5e1b941e084c70d861f244078a288cbf1b8432f86a492972fd40f981f518c2252a4d7c2690bae102c1e28c43038e10b42c88bf512aa07cc34781091855234e0e383cd07962af447f87d28f6f234c3db821504be1c1c37f86c30d3226bc34047b784d21eda5fac0290156011a08ac1150c662fd262cc1bf1131197e44c8672822b10d432f811497eb10d408a4b6f8d721a2c112867096bf168c3614115927a045232fc435127a09a43e28c4f16be095c12f82610cbe23625b5c6ff0e121a043818b6f0d5d2ce61cc8b3896bf09a42e94b39872215ca32fc5d107ee168c32f86c49533174c130897f881e17424a9c97f0105234e13487b88eb7133c3414295895a1bfa134c55709d6317c14a855704d21d6c310861b0342079458a88730eca003c5b5843f08822df417d8b5f018e033431e804b11a6173c65348d391a6175231ec005079a30fc21942698aae1394134457f80d22b9a249c1dd152e0ae2019c4e90066091424983cd079600240e3810716722fd431e80450fc909a62ab84eb0aae) (ReplayFast.packedGroup 6 0x1e9a32bcadf003202641a545098712139420785d68927146c24943898b76015c02481dd0a36139412e84750bc20d54284871b0e421aec2398389094a043452d868c8a1301242f083550e021b54381890d0d5d124e24e83898712124a1aac4e50b76015c12285d7081e139412284750a1211f40e48657021a0d54573465789ca091423a8cb30bf301040044509925214243b145e18b76015c0248033039211ec04284e5020620dc285872f093e041c08785e111922b7c00c8c8f0606262c00483cd00861d022f0c37709270d041ca8c7a83bb09740ae417b89d2096c5d6415d83922b7c57081f3021e011400c408588f60914284878b09ca11d400440338392124c15481dd010a00cc0bd85f9087e11043be876903ee2b841e680a10eee172c3f8815d185212920bdc2a910461f942918525013223843f88a2302ce0c0c06a801f066d00ce04282a903920914019847503e21da43f280991445021623d85130ed2128c042849e80931b9438086eb0b76015c0248529022a05ec38483450c4e145c2dac78d176105ee29484e50a5628ec381850b0206127c39784fb09fa008c0bd809f0bc22fac1e681d70bce262c0698788896329640b844a791560ab21fcc1cf0415012602486d487bb25b4207435580b62b1a024c69907f20124267868080931c541fc86eb0b76015c32b85a5098616d41e08709094e1abc127898507ee01241aa892907ba11ac02784b1023223121fcc7fd0dd613940f183f90e0520de27280c88ffb1a6438a86eb09d216d41e085bb00ae169438481150e0e129c3578049106e11ac49444a7837a085c25387fc94531e340118a2788ba0bd430d41dd8c42077454b8778918b073c46248d191a21422508cab70bf927c617a89f0926f24dc0eb80a114f527c604f874d003a11743fb898786fe021a49bc54902d624dc24388db86fe140a375c5bb00ae1bac454c62d15aa0ab2375c6990e0e1b9438a87090dd60cf437f83c10bb6008400f89510b76015c38086d508da0a6c3fe86af039e23a421a8797106222a4381483186fa14d43c587a100111bae34c85bb00ae1c5441889cb08d2033c06980d508961bac38348bd83ae262c52c8b51006d1bae38486e512a20cf437f8701078211b4375874d0ffa1abc0e7820d0426093c09c48318d321c1c37287150e120cf437f89510b76015c38083c10bb611b436a829b0ffa1abc0e788a90e061e2c47484350c8200240b68c15051a1db404f8bbe8ffb176c46d478b890e2c2238ac5bb00ae15ee1a286270f1a2ec42bd46eb968e1c0a35ac37d11c62e6a246c4c70919179e00e809f085a10cc1c5899d0ace112414580b90e8217841c1800702e117861bf816d001115ee313834518b6186a217c21f108d0f6e2f085e70e4d0afe31582bf0f1a1e2c4a78bca857f18ac15f426f84de1a221a4c62310761df414ac8310ed5015e02b8704819311ec508405780ae0f6c01e844b01921a7456e871b11e6071c62e87190c6627d457487c50f7e1c2c261840f067e289c3d4834908d215ec38a40c98d3218cc2178c5d007a112c0648469052a27d43e287bf15d2130c1fb840f144e15ec24687fc852b2c9421789510f7213ac14a40c98c6610bc12b803d01aa034c06487eb064a2c940db8951052915ee1f9858b173510be56e803c87b71c041ed86c280ef139403b43db87b6015c01e844b085e1b542bd88590e1110be239803d0896116c22e89871572189c0f4847308d627c421788bd0dd510be31384e5126221341fb858308d6008c2178ccd0d6927c623688ac930f11ac5d0869f117b10bc01143db8e020f6c36144ad938a275a1edc057007a112c256895107b631744c386a487b7272c413895108961a6445e87eb009e254437283c113fa0f6a45ec44b117a27c439348bd9452167445e44ad8c4e00f422e845b0d3207a455c84ad0c4e07a408284e5115912b65f984ac94af04e40868afe93472fe41f9416f8c5605ba02bc0570e091b865f88790894f129c42345798dc2278433942cb8dae2784334405793460b2c38086c314ae11cc236857b0af2076c3d884eb0dfe015c3814a5788ba116c313846d0046150454d81930dfe139454c455d8aba15aa217c42f15350b2e38089a314ae0b2a538c2e91699295e3198a5712a21e3456b4a578d86076c4398c4b15ba1b940df8a5714e21c9a56ec45b15af1174560c023157b0ba454d42cb93460b2c4a88bf308b6117455cc02305ee2a6e3138bca92db098c4b642cb85961b0a538c5e717c524ee14889e08bd711ec217c50b18a90b2e4d185a514e2112c0ed85eb0f620b2c4b786df10b21c9a165c5a503b61c1c3d8862d15d213ac21785e313ae0b2a2f5c9a314e217ac32bc1150e0d17ae4d18a710896076c32b8a9b12de17ac36886e710530a4449d45eb889629c40df85a508b611743138a9b0782008c2a0879105ee2fc42c485eb10512a6e3fa86ee8caf189c22e845b0b4a112c3838a9b0da2008c1e085410f220bdc5f886a90cae1b6a54dc3fd081e24c42758b79052206fc4f088d70cb10456272811492df18b44b74a7194e21afc22587f4917b178445e86e4953315ac2ae857094e31b9452bc5e1037e167c45e49a3807a1c12103c379040d234e1e288d28aff000c2bf488981aa22222fdc5fb1345289e1588a26824316bc0904755854e1d52499c5a11265))))) (q (q (q (ReplayFast.packedGroup 6 0x102c60f83c50d5e1cbc34c404d827e037c026865e83ff06f40ff404d8036073c3c583c5087a19e422c8455039e008c02680088cf3006c0e7878b078a2d9c4ce86ba827f037c00d833b078a10f4023811301fa04fc22585db0daa195e41f86ae898f19ec36b8693094f131c10dc0ff139904fe00d840b078a310c1f683ef0ace2c3402e806117820024219848701322faa07ec711067e308206fc62d01f9011e10d84eb00360f1425380470e3631a438985550a0a1b3c0e487cd04b627242bd80df07121e2c1f3800d001224b409f80a103de00da023c4eb094e086c00d83c50cf21b3c0e4825b0af61d744f287d30212040432b8015008e07cc14787690f9f24f44c1878d8e06141c37f4789878a286c21947698e321b7c35c890d0e3d1d7600683c5039216444e4878b0eb90e260e4878b078a27242c8838900111d7600488dd01420e243f384591006008c39fc1ad02ad1b3e33c86ce8e5f06f416782170fb91c5635889eb0aa91b3e27584a7003615ec32f46bb887a1dcc57d8008887b075421e44a78c5a129a33cc7010036037c10d83570cab1bfc3838baf0e0517ee12782d9092111b63368baf0cd10d5e3168ae8843713ac00d81150bf615ec23687270d760d5c006821a86af0d5c35245bf889616fc223c4470c1911b600d84eb0af604542fd800d043611b436c86b30cd61a7432a871888db006c275857b022a17ec006821b08d9050e1e2814288db006c19d846c82870fb41f78b0d02850cee1e2847b106e142c61e872f06761244219465f8daa1c1c35786670caa1a62236c115183e16fc225846c8cab06f444c45bf968e1952236cc4f022a006c1e28c43086a159c4ce85bf059212a4563846d0b220fd432681d5001210cc1958099103e12722dfcc1f0c1624742df8c828bf70f140e7824f16220b6423e847f0012028403489b9006e0bbc60a879708aa1cfa2e5c6790d8a2c3c35345bb84ba21222dac6c30daa199c49d86988af7098c42444e989d2086a28ac6990b4a14522b2c97f00c609442bf808a8a6b1f3c40187ea8a2b1b0c545870083071b3c35281bf030513261f389ab041e08442c681d103a60c040cc81a111b60022246c01b078a2dec621446d948a2b1c0368591003a03444bc43a182e20a221c2c43316c610b21abc1bd0cbd0b660e782ed16a50b5e10b821f0ce9013605083c5022601a41768037050e02dc0264143948a10ca090c06310bd044e0e782d704a2286422a8c1481fb145450840df839e2c44127878b091200244dc80a100d20bbc3f380599006083a019c325063e02cc06f401b8dca00cc2dd805700b2006c0e489a1053a03f4170849311260a1207ec70100b21bfc384846d070a016437f85bb00ae0f04019801b134201cc4b8811310d627f400b8932803700cc31985bb00ae0e843808033003621cc02c86ff091a1c1a00dc7010a6a254402c803310e60c1c34c86ff0e121c1c357846d037a25c43408ba901fe132410c812101fa050c0fe835705b2006a29ac5bb00ae00cc0e782db116e143c48f824b041a18cc3df878b0012016c207451d8bf62cf202cc033164a00cc2dd80570c6601641d0cabd145101660198059074227d4380870909eb1a04267856487432644019405989ca11ec081850b03c618cc27281b7143a15ca024c099089100ce37285bb00ae15ec1d0803300b2012424ccb6b0e0101260248059074200cc38086ff0e121c0c34084c9093112d62258b46874301241d084938c4e07a21d0c7010092317402c8c1f07422fcc36a87090e0612d435743a18e0200cc02c8ae90c4e1bfc38483858e0614ac53142ff84f61dd421882ff0b2104160f7828a80b316ec02b804900e6016449b86270b6a2112039c1c9091205b42498be90a6a008c04f828b149a2b7a02cc0490b76015c0e48385020a0e244e585bb00ae01240e4803318ba0e142c5807307e6041449e805917820e24050830300461e5c52c8287074e10d435e81b90ade15b42e589fd119a26b202cc3890142162c0e4805901aa0e841fe875d0072147457a43898142162c4908355086501ce1c2858b009216ec02b81c9031604140508073139605ac219837711c101ce2dd8057009207240198c5d070a13d408280a104b613ac2eb83f712a224f438a83030f2e12a4143843508960e242c580728ec71824390c5db0e0d1c562dd8057009207241c281050142096c27585d70b16016420744f5890e162c2dd8057001213d417689a289eb14245e0825b090e0724011879706fa13d461289550d7a009c27f82730fd513d628480230142162c1be8433074e2f04275825b090e072438a877703e613d4013856d02921ed238ac509004602841be8433074e1e5c5e084eb0d7a21c42b6827302922c4a284c2ef00ca1faa1c2c0490b76015c0e483850a11178638c87110e4e1a2c58786b88a3b10d446040598082016401b45098b76015c02481c90209124e29b816b17d10e26466895486ab0ddc56f41058f160022019c0490066139408242a588ba1fda039c1ef106600da019c5bb00ae012401981c90bc213941aa83890a12124c2c5847d08fe2b1c050807314b214740878567054a2754629879680e7072424a80a100e60d2c0f68036892707243758493000e041c3d3801519760a9c04c88e111d6059c181801f07063132249c6eb0926195a375c013021e) (q (ReplayFast.packedGroup 6 0xa263e78706830724f44fe86ff067e0f52072c8a90952006c26f80e50c6600f40ea888b0046027c14387c50ba6098418b8b96807b18cc45484a90036137c01e800907960a4c2b38183004606bc29e8a9881cb006c26f8087000e07544458023013e0a3406bc0ed165901c603880e501ad021e45484a90036137c01e800907960a4c1448331010e10cc29e8099097611240c88399072215b2149c429085a027c13b8331001100f6254803d0c86002404c87750fad0a2645485670036137c25e84b9001214f45a483cb02e2027c482899d05110a0e1ad874e84f31a6c0de86b083c7078c352403d807a2aac0114131897604c40768c1b004509de25e8b49097108d61d783ab0971086e25d83b30979080e21980a104fe2b1c2c841e38e261a342c2867283bf0dcc1cd41d983ae20820d8c86b0eb61c2a0d1c181051505ce0dc817903020a120a1c187022d04ee0038a20822702c419340fd919e03c62d1870a80ef0f04355404d837a077a01ec033013e12a43a680088067007400f89868037006c01984570c4e0a4a019c0770036013401e844b008e18cc439897113fe03c401980fd18d223cc089871508da2ebc36482250d0d044e65e86c481e3011c4b88873009a27d42728b250f3501de0238b910036013401e845908aa0f1401980770c6625c44ff80f104ae27243dc892307ca008c089858d039a00241bf84ab198a0e5c11a41138f1626b429b81af0012010c32189e714ba066419240fd8e321c9c5b786cc81e3313c28a8ca280ef0134023897100ee13940f14033808e006c026803d08b21154125863313fe008c0d782e300650136089801b008e0764101804d01fa112c31989ff08b20f140a189e500da115462780f10276124416e81af02e6068c54c81b1156627dc1cc894c83630b741e281b104ee0a0c18f84310b9e2c341f841b1878a27942c882ff13de173c19040f183aa008c2c882dd035e059c07881a302e714a460f860918d1050e00d804703b203f431989ff08b211541e2810509ca2c942e985d107ce0204004849108fa0b740d78a21143a15c41a0819b13ee030c20f408183ae0284011803701be02dc04040fd808e18cc101801b0226310c2b3804d03b20f144ff814313ca05cc0ea859101d603d44d080fd05be0b7403680230c9a0fd41d28433069a1e8c04c8449073215a426181b10e161a14359869d03fe19aa0d8cc69116a1c3434f821b0d0d03f607e8285051e1f3c63441738c6627fc1e28009067616440b982df05ba1dea0b9c3c5001218cc0c18ab300da19341fa843306b209e42154143803618cc4ff8c43078a13942e981b1061a0b7c16e8b390046112443488e2809b080c089804700360f140a1804d02e610f4004417388b2115446e82dd0045050e00d83c502e610f40a1850f123600220a1c01b078a050c621420390e6011a0ecc971008d06c600d83c5020a159c254818300da19341fa84330012026419d832b08920e6424e4183803e007404f8009010e05c41c5841e82e7237405082df05ba1f9c011414388920264219813f86fe0022089c04705b6044c0e7824b003628641fc83c5125203c409c8191032e0a34061863306490456317851c8227006c023824b0fde01ac16d89b9039e28641e285fb05b22744011800906f210cc2148099036211241c883990c6606dc275857280b3018c12880591431021658f8706808f0214627811318ba011c01e844b0e1222fc4b240858226317400d8047007a116422a844b022a02142f1813f0e0231a42d78202827f071c12284e508ea175c1f38ae6810b006c023803d08aa116408a81c7078a02141f9411589d61f341f385348227006c023803d08aa112c0898143022a18b409f8173087e11043be88ab077a204c27585ff030215bc294833d189e0bf43d885cb0d8d05ce1e286010bfa225440980ad08620e0c0028007067207644ba4143989e312c0a1815f058e12b4651415f89d615ea0a1c7b7117e275a09fc01b008e00f422c845502bd044e023801b02860cf409f817302262c7c163411389d6044a0b9c13f0286011c01e844b003618b41ab86370306178c6358202827f006c023803d08b211540af813f08b21154275824f0992175a0afc62d14121df4210815f0045050e00d804709ca0454089813f808e312c163801b001e05cc2058564822715ec3e4410588fe2cca06fca2d05150136243837f092214dc53e40478e1222a40898c1f020a006c023804d01be313c1e281c90b2204fc2df801b078a279406f81c90b2222a462181430ace0cec24580eb01ea1f4c47085cd0b9e0e641c4c39106ab15cc2b4819503710cee19c83350f1104fe2df813e82d313d4380413f88fe123456341138036011c02680df189e0f140e488a9067610f43c583890896115422c811302d21c6c004813f0e2505a61aa86d902d21b5a1aac5db088e176c41f86b102d3002409fc0230aaa2f040b585050eee0d5427f41138bc20024011852902d61ddc56f850f06ee13fa082c01b008e013406f840b04ba175c272849903920f1421e878b0bf226b206fc3c50392164408982450afe2c9c075800908fa1a3c4498bf50209013638488a901be197c02688a900362c4400d87010e0612d438083c502d2195206fc04d008e006c08980df0db21aa433d86db0a5611cc2678a6881bf22a4026801b0226) (ReplayFast.packedGroup 6 0x10ac39440b588ae02a4622872d016a015c2cb80df13b604a43818701078211cc40740df8aae150422d86231532064c3c840b58e0a037c66784570e5a116c09480b501c904a634a82890da1039606f8ccf08ae1cb42a083390fda1cc40e78129178d037e1798161179102a622b80df09b2150423c84bb026a116c22e80e50f22333c13b888b0eea2b44396844b190a0c242c8887503ce02a419d86ed0d6e297c337430988b6115c22e80df09b211e413b8c8511162b4451042c78da2075e35587f90ddd037e22d84570612037c387868309ae20aa06fc72d0e0a134439440b5800a0bcc05081d70f220b1c06f40b190521a52054c00f08ae103422e845b15de038405480b1002a02d45f7843117022702148c2910c7100be007840d15de038405480b101662fbc0178286861313841844317862e1b0a017c02f138105863be842302c10cbe197834688930074010896109020392223c563031e13f21c2c385086510f663b842b8dfe13143804421977a31da097c2f7025e0744109441f835a2042200c8ad0e150fe600f837d16b90fce39d87310d410e161d5833107090f6623c8590874324d43884377893e15b40c78ab481272c04214842d06ee024c321898e872f090c106437f8b8e1c1a1b9c00f01050dbe26589ae86af1504179861e836713444d74187836605640c3856c851308bc2e0413d88ae00841af813d181e0a221a6c2150b810cee32e85c08323187c09e81910906039219cc9f90b81064630f82fb027a06740c843378c3e0cdc17b812d00460eac25f433785f604f418443278c562b22184c54d025612ec18484be862f1abc10286d48507120c141802280eb120c03a43118e3a1c3c2838722861b1cc42e0413d8a9604f2184c48306c10bfe3138a0c85fb14e428b428996ba180c1448008845708ac32c42ef85ce092c50042e38a8a2b3a16fc7a51442044400b834285b304b41278b4b12cd0b5620089ac83db167458241838a8a140a038c01b006607b400f845d05ea027c5138a6512c2188425482a5000e12140ea878f050e0a341df83c505b203a407682a7162601c412e836103ea12f401c84db03050a9604f82f508ba007400f82a5027e0f2c0e4842d05b2159c1d041ed8066189c1a28b8880e701cc34d419186c212fa040ca6f01c101de1798b8480eb152c1ad84b88067006c0198075090612142408077013e035414940778036137c03b8a6100ee22a400d84df00ea120424284830b1a00cc04084551486008c1768910810311a44e5800907620e9c1da80a10f2e12fc09f8567025a06e422986bd0ad901de00d84df00ea162c01980770c661ee42e985d104c2290c207845507ce020203bc8a90036137c03a8481090a120c2c6858b0066290c0508191004214f44e580df058e07b425f880300ed07b61f583e5006e07b42eb42c7858e26743e142cb8efa26720c8c303027d01de0cb81d880eb006c03b8075006611640c84293803a00240eb813e832318cc26f8477100101d600d803309be0b7403a81739116008a03ac01b09be00cc16e827708d20d74072817300ea0022098c17902e1035e449828a80ef00cc225801b09be22a416e807703aa222c011845901aa034c098892b0a521c244b1876280ef006c01984df05ba22a42258775120a0a4c298892f007a0d345f5809901ae11640c8800906fe0b544fe899d1316073c4b182cb12c61c8403b883f0da901de355807707b1035e07280d700450a4e00d8775120a22a40198293003a027c0c8800905be0cc416a8567133a05c453642df803600cc14984591112258c45484df089612e429487630e110a4e26f82dd01ca0a4c004802300eb01d40ec429389be0b74002829285bb0ec41da84b885971bc451a83d8852711a461182768323034c06a88bc82e711a45028276827f12c414640d78a8a05ac28181d9027d021e0ca8191097501d60cb819b097501ce13c82ca807b059428884fc8067006c45480330b1612142408a430142190401e84330ace00841b78292807b02840b986408067006c26f803d0066000c00381d5111601cc00f853b10ae086c25c81270266039c0768bf7001e0c0c03a89a10c6615c4188830d061217641458953081d01ce039801b09be00cc0ea8007115200f416480e5182a0b7c04f8087078a035c1b08c1f03aa137c25c84bd0a52039c076828b051e0a9c3d3893d05ba1c9c4e985f285bb258c61740d7806600f445481d50036137c07282df010e0f1404f8073000e0b6406b828a85b3267419b82c7802a266a039c03303aa22a400d80730a6205b447a84fd01321414145828f0e12312c4c187068067006c26f8775006614ec11a84b908660d6c24d4033915200f400d84df01ca0b7c06882ef013e00cc60f82c9010e10cc0eb8009066212e43ec852912c6182c38440339152006c26f80330eea1ad2019c01b01ca0b7c0194293889205c405d877685130ebc1d588ba82e7307445c4087920a179a019c09f006600241e6808681cb09dc40187a30975021e482842d086626741c5837f0892002405c81d701be1d0201ec01b09be22a425480e5078a290c42b8c19007a021a072c8a90952006c26f8a4301ca008429d821b09720d6c1d2800903aa1db409380ed12f60a3404c81730c6615c418a85d282e70a3c26f8173121e207c49e82890d1a1c4c19f88771861))) (q (ReplayFast.packedGroup 6 0x46423c86e50b7207ec26f87b90daa001c195835b1202127450e8681026e146c10f808710f2189c38482cf04020c5c02981dd0ccd0b2e5418707104a1abc2eb89310e12095c36a82cf12c60b2c2eb8257104a1abc498825d042a199c37280530e121b5416783fd0c7d0b2e527890a858f12ec2b68087026d0b1601f840507a90afe031808a821f043c00c42af869e0d4c27b42a58b1e0f1c47f81f085072d5c383427f880a199a13ac4e30ba5082e27182d8840f034c101c465005e11a20fbc3c307821b8a0f0c62d0f5d07661e186fc83ab0acc31785fe834f0f5c4e7878082c30cfc3894149844219ba09ec511136a15aa081c4dd14a903de178861a814319ec11e8660812f11e44ad407d85d22f2a024c54116c900be017804905fa006a03bccbb03ed01d6198836080db1b9435780f70da90126024870480af1d1c550404980ae0f14017807503b201244d9897700da028403b87c7034e241a03bc02f136625dc17383c500fa09a400f807707560d641d28b5d085210cc5cf8a310ace220c04b881f0ada12940dc814f0292083a050c049005e015c03a89b312ee01b417381d900fa02843e3806302c102864d9897705ce0f14152807d003e0eac0f0407d803e0f1409e406d805e015c03a80491366185c315820a809301d4017888500ea0124081807500ae01f402b804903b201d403683c5005e080c0828379055d026623c84d90971012603a80570092151c1be87e7152a1e8404c80a105020024321875e809301d402b804900fb0b84036c53f12ed012603a853f00ae00bc1e2827507da1f1c03a801f05062794036807b00fa0fdc0ec89770c2e01240ea859101d607d4667830c809300243928379040e10cc1dd804884eb076403a8057078a00bc1d983ab06b225dc21982e104fe09d41578403199e164407587330b810a0e02b83c503b200bc5aa8075003e01dc523835f0a960a0c1708a3f055f01dc01780090c82159c0b8849505961dda105c9b3186a25da0f0c8d116b90766017876500e90586208889680eb076403a802f00ee015c011816113e2078447741d980ea00bc03b8057078a008c0b089f1199e258424081d9060a0bac201814b0619078618280d10efd0586105807482530784380407580ea02a6201812880eb00bc02b80770046302c1e280d1019a0e143e340578e0a058403a802f00ae02a42a38a950c2e0c1414f82a50b1626542b083650f250a961be854707f21d5c2198567012e190c5c9429f86fa12043ce89a9138e28e425d40a9805e01dc03a829f00ea02a4017894f05110a7e2d488ee851318ac30e422f81da04da105c02f162907662d4896082c301d401781610a8e0df43d08775077210cc2c680a1106105860b082f500ee008a0b0c02f11de01d615f807481cb18ac432409f8a7229d203ac70502c2027c017807504d202a402b8ccf0e5a01dc2e08c47042a082c00f822f0e0222cc26681d9113a1b5c072867a83b313340e3801f005e09a40ec84750eea23dc56380e515ce016c32c40e581ca04342b38ba719a501060208c388417333c39685c1042a076411781c708ea16a4011818f0416295c106422f8b82077e36a822f0d3107666678b1e82c3015c38340e5838e09045d68c390b16058203ac057013e02a4667872d00ee00bc03a831d0a72187c17c802303be10d40ec86d501ca1a020efc53913b62c7c0c481330eea245c2e341d7890a26b203ac0570152333c3968077005e1b7c29c8b190c3e0be4011807503ae17020ecc61f05f205bc19b8c7883af08ec11782390ce21a8c3458c0102de194204fc0a900ae333c3968077005e2f9c17881cf0a7e008c152809f051a03b41a68b2a83331fa435340a98e5a015c16386d501521aba02bc87300ad06463b285a880af015c017865280af06440cc8bfb00ad06be086825903e1066637287ed06921cc20c8c02f1225063e0e3805f072d05be2428127043502ce19f86fe80ef00bc03b801b0a9a145a03bc70500ee00bc0598ccf02de152461688670dca25dc30b818f0bd61c0435786d50dfe13143a5418f890211242ad8c5482df100c094802f00ee05bc05986e50a8225dc0ce88670806333c0c48c47163e1344388418988f22e0a0b7c077005e0bcc059854110ce30b44bb86d10e5a075a03bc02f07ae01dc0b7835700ad05be1eb80770e5a04a20b0cc490859042e3d3810b003101de1eb872d003a00bc5c280770a9a0ba417b87050e52130c0c840b584461cda059c02f0a821e52017c45d08b600bc01140a984461fb2017c0a9005e2a6c00d84810a92116c22b80b2815300bc49b845702c2015c05a8437199e0ba42a4845d0c5606bc2ab816f072615ac05482150879058619380b588ae1cb405a802f126e015c094c70109961ca205ac4570e5a00bc05a8ccf0e0a00bc2408ad10a921ca42e084c30ab212ec09a873881cb08e42e040b58a92188c37040b3833a06645578b690a0500be15f802e81530c7c192829f055e062405982c4805f116c2a0802f00362a6c31384df03262a62017c4570dca115c054802f00ae24642658700805f1c1405a8349199e02a422b872d005e216c374402f816a07241798349199e115c05485570e5a117422d80df0fda085423a802f03b20a141468ac700122b7c2118a1d0a360d040ef402f85e61cb40cb818f16560cec3e5802e81bf) (q (ReplayFast.packedGroup 6 0x1c121a4c1b90ad9010e0218008868f22341aa42df83ca103a0a5c4791442052c16f835b190907d61da8202830f13943c241558f320e540fa406986c22fdc404405b825a13844b38bd901a22d2c5e88a43090a12fc034805b17ee00340c3811702a9086e1268c268277086c25e8a0f190a04ea19cc74907b10a2e0e4828a866f0a0c2f843278b1613f41d78500863b162c1e383c509fa140c1c683808603007c0108300860701c4221862d063903361458285019a0c0a192c4eb0ba20fdc192431d80e2110c18e8029086a0c9637983c30d3216941e983d1007e02cc4b68666863b0fdc533827e80f711d40e38bc3063a2b9c03d8afe863b11e443a8bab093d031e1f880c707d9049e26e8126859712041c68b8f05950c5e61184c10612200a186c41107dd0c2606a8942824f11e45d64101824e0404182c4e1036e054a16ccc0d18090b2e27884b884ef09dc29884810ada118c25c42778a620054287856d070e09da163c12d09c20aa2161c4810a7618ac48a8b17075a2c0c5eb879c8553120452042958cc619f42c286e684ef12044ef426d848628620bfc59318ed03a61ca885080ef30d430c83b50c3500a6316802900e201da014c2a90bfe18041cc826d0392000c07484170032288c0148a2a81d3004c05c8aac80ef0aa42ff8601073209b40e48ab102fe006403b80b901d22ab2136c1c9055217fc30087bb0fca14940578cbb020e0d2a12dc62914e22d3c5668022849f002c1b4422f902e14b41cf84ae83eb144c23d885c83db12942e981eb0bfd079e27587d483bb113443041ad8c62265a0d3c25b00f1055e0e38bac80bb018402e81730011021e25c858b0b56290a041c083010e14f42ae40c787d6034c13b402d85ba09dc06983f0800301e401682450001020612e81c711ce28640638080829711e443d864a823f0acc28c8b2e81df093c4c2406d80f2096c122802d0062137c3dc86ff149e01b203cc0790062229c49e84df005a1ee438386e501de00c437f8a3d005a047c4928702823f137c497848107c2241203cc031005a28f41fb88a7127a02cc46340518daa1a04333823700f100b60288245114e0bfc0e384df104a10d401887b90506052c20581a702ae0b645ec811f005a290a0d3c58b07961dd40998a0e82af0a0c03881c7048a2094347807b041e1fac0ab8135019a0c020abc28300e2071c1228435041e1fac09a88270859052e0288245114e0a0c03882ff038e137c412843500621ee44a588d3023e055c0a583e708b22694107415789be10d40288245038e229c14180710f72252c469842c8297071c12289cb104e2c4c3f5813316b600144e1411f97b210b421883e7075a081a028c03109be1ee4028825b114e052c49e8283078a01c40ab8b1f125e0d7408f415780a2096c45384df02961abc14180710d86070424983db0f72017c2bd800d086a19c436f8727044216cc305852910a6137c0ab8b8b097e06b4521835f15b2008a0a5c05104b6229c26f8283034e052c38341a78b160f2c1e68009024e283a0a5c4df00a200c437f825b114e0a0c038893d0f721b540a5811f163d052e3618283086a07b42828507084e1c0a028c43501ae01443168bce81af10d40178627052a0a0a000c00100a200c462e84df0b761bfc37985a10786035a08fc4810295014626f87b9006224f400085bb0e121a0437f8707034e01c40ee843b0d5e1b0c0e085b30cce1b5411086ff062e014408f80b304fe002c26a836706d62a141ce864e83bb14bc03641a789be1ee4383852f00621bfc49e828300d9035e059827f07a101b607785f1124a141438184810a622aac25d822f09f9000601884df0f72000403889cf004a177c36a86570e1100960e4862d055a0aa42ff8813197602bc06b4001804a000202ac06d0d8500961e086e4800300c426f87b9034e097445387090dca24f44fe8963117e1a0437f80b30d5e1b0c0e086d5043e16241ea8317023609b41a88471004a047c00080550c8d069e26f840f0595066651a802f03ed036619f89e280bf27a42e28cc080a72a041ea833f0e2100d6237833f09aa29fa018c031020e137c00384790f4900c623c84df006200d44128245038e0b64029864b03120d74195835b026a103c007849d0046036440f4053833200c42a9805e806b00c401a835d033211e426f8031006a0cac24e85530312014c357403588f2137c04c81dd00690666018847909be1e1446185d3006a0cac199887503ce1642018c47909be00240e6817b033200c43c2803517ee0d8404181370435020e0438878806b11e443d80988063066423c84df001207340bd86eb0f7218b42c8802b006200d440f8019093a0e3c04182c70a7614f41b08b36810707344128245081e07cc1868509058500d626f8479002a00d404c85530686127201ac62d09be11e400481cd0b220f3414184430332189c4e785e5006a00c401583bf02f61ee4182830d01c60ff405e82a7061207d4122808319b2069a186c25d01020dca184c44301c602f40f5840f146d069e37881a70ce50c160cc801f06c1080601081b8833311e400483c91205020e35486b9084a066202fc47909be127429e853b14aa1bac1958341004612f40078019026e209412281c714de017c207887f00d603543f5405f80be020a06cc05f01b2020e022808283bb07a42a98a5480a7) (ReplayFast.packedGroup 6 0x78c05880250c5a035c21a8a0302d1035e159807700e709fc03940d3806a009427582b30c5a044a058c2b3006a01dc31680250496017c2fe84350f7e0fdc039c11101e5017e28f855f0fa21d62014c025006a137c27581e5157a00a45718a8705de14fc1034029804a2af401480230eca079422581fc8053079401a8025022201dc316835305d615442c089fd03aa1dac225843511960452012c11100ee00d426f84eb056600a402f802500e6056c06b827f01fd01ce01480350c5a01240398191151d01ce014862d00be079403b803509be13ac159844b081e1ffc0788072804b017c01481e5006a137c27582b30c5a009413f840f00e6175413280f7089603f202fc02903ca00d427582b30c5a017c01280d30162112c547876505ea0a1a02fc02903ca01dc01a84df09d60acc31680eb030a058402f4185844a00d426f82b30c5a11ac49f8a090a1a14cc50f84fa82c3292c0b085290c2e112c5b6416189861d420adc1e5006a137c27584c3056602c42258517108a14a449f805f0ea2292a075c02903ca044403b803509be13ac15980d701d627f407fc8cb052903ae316883b179e09740f28225006a13ac0e3804917b606e40c283910ade14fc1438b59031d034e07b8251039e0bc410680d317b900a607f803509be13ac159862d02c2056c01482450ffe071c593857f05aa03ac07387b507c61642014c0ff005208940b0862d04fe00d4091807709d60acc0e08ad3086a23f20adc225006a137c0ad416181fe089401a84df0c5a21040adc9cf18e9048e15986fe81ff0acc37f862d01fe048c31b803509be13ac2d1803500ee13ac31680ff024618dc19f811102b619d4162865882b7129c34c4123844a00d426f84eb09860acc0ad81230d4a1c4c346871b02c2237a0adc1110dea19fc37b815b0d2d048e01a84df00ee0894159862d02460ab44fe89cf086a2de44fe88fc824700d426f807709d60acc02f844d06962db434e86d90d0a235c36340f196da03c207fc2df006a13ac15984c705661bfc3578699006a13ac19f82b30d0206f416b8123108e1e7a03bc225006a137c275858703ee07940ec8219056e01dc1e186ad024603fc64f842f0da503fe1e18077006a08940fb81e509be13ac159818d005206c203bc03509be0894159827909d607dc261862d0c6e03fc03b8245164e03e44f940ff844a00d4159827909d608642c184c301fe1eb215bc3c30ded09e61e186f484330f0c33f41fd806a137c63a4115816200d426f82b30d3609e4358870b022a1c4c0f287f50dcd0456159803509be1c2c2db84eb0d06086409181fd05920b4c08a86c4816300d426f84eb056602c40f28c4f056e1a6c34186b10dae1c2c59a8712856f0adc16fc03509be1c0215bc03509d61a6415b84a70cf50ade34c86af006a13ac33b84df0162079462782b3056e05843cf42b7837a0b3c3c18225006a13ac430867e816300d44fe84df05662de431680b1055a10d44fe822502220362058c03509be13ac15986c3052a292c3fa80b10da10a5620086c480bf017c3734225806a137c00d418d831a1ab20ffc9630f61070600081b10d5e1b0c1e181c1063506c637e867f0cca1b0435682250ded063637a867f0d2e07fc332407787861a5a039c2950d29011e08887b0806b18b40238303102600d430082b7179e0ab416f405f8d2a19f435f88d70da1011e03983bf0606204c31680350c020adc1568ae900ee14342e883f7179e02b428f804700be063420a86f280bf18b401a82ad179e0c0c4098601056e2ba403b805f00e6143428f80ad077e011c2f181d90afa183201bc0370011011e0238431085a0eb41c18483128101ce18188130c5a00d430082b7055a2ba403b850d0bc625bc5e78957051e0acc19286af0b660c540d8807308de1b6c4f0866c864b15e43524315822225ca03bc62d006a2f3c1568ae90606204c30082b70a1a181c0f28199005e18b403b82b3050e0d4c29c893f17e6255c0dd831484e317a418a41b184e21a6a01ac3030a421df421a862d03620c9401a418d8566044437980b303190d4e30c80d50c2d0a1e01182030a82145a079c0b307a102be0578abb050e03cc0b843518dfe1a6434085850ccd01960328008869f16c4372434b9416319216fc2b30d321a0437f86d511ae1b0a01ac3030566143428287030d0200d437f41b18c5a17442e983030a421df4159850d10261414122802903d2213416f81b083772f4c36485ed0df106c6000834b063606ec65d80f9036224fc088848f0dfd0d2e1e186f28637313c49f85e3062b04442c443038c5a17f42ff80bb0606213c00c43038c5a174c05d801716720e4418a8355060607a415e42b38c5a139428c82b30ba617f42ff80bb03020c5400c8395072225740a7835481d303a42fe42b38a32139431685fd16720ea2155c56d063615a20fac1f50c3107e612c81f8812f0d7404b41ed800e11fc3d5411182220782089c257056617fc15988130a42157c08989bc83c3168437f411182221674383411183c204420c2c5fd142e17fa088c5a50b2e1a84272862d0a3217f42ff81850fa20ad41ca839112ba1274562847f0221061628c862d0bfe17f4272818505561de41818388830b146431685fd0176139444a82bd10a2061423e888312b9078628c834b0c5a13940f081ec869b11e447d434b8b2e)))) (q (q (ReplayFast.packedGroup 6 0x273c0e580550e0609a407b844b108a1c243c286990b3e2ba40ca40f78daa112c02a8703108a1c244e782690d5e258c135868103d21a6410b80f7003509ae22580550e0621144b186af0daa1c24134821f057603de15481190ff50156225826b139e0a5436180f70d5e1b5402a868105fa0aee4d3870084d703dc35786d5005e1c24167826b0d32264c15bc11100d909ae02a81db04c503de134878500aa1774225811104c6273c5ab80f70b8d098e088802f00e21c243618195869e1ec202acae900aa00bc27785ef12c6006c0ca83dd0f79015622589cf00aa0a54361405595d209a413585d304c60152134c44b04d20adc14ac61b0c2e0bd429f8294856f01c44e7426988960adc4e784df04d10ade26f8701056e1c042258473108a1c0a15bc4c30dca112c30b85290ea10a2e1ac896a841f194410740cd89be1282055c1c903e607c4449828b019a2fd40558003000a17e2069c0d3045503be20580ef00b10ace2d982b30c1604642948188856716cc55f42b18042007410142ad87162e4c30c40b981720aec0f941878c4e061a152ca31103a2b9a14fc0210a7e0d2214bc10d14ed0a561018023196e186a100c355075208041de4293899e1c02087c10f1881041642b8bd116e2008a04dc47d08fe17e2045c1050116026a083c107105d07760ee86d4850f134426b868284f302d40bf427589061214033411795ca009a048c091022d09b65f2826c83c718ac07581e284db17e40f94185830a1bfa0f1c8670045056630c861718aa25620a9c04912b1029612680a480ff043412981b709ce11d40ac815302da2bcc6698497001a01fc416416d84a6139c08681b702b211d415887a708fa25542fc800c8103071c0968c05048230045a5808103e502464db85ed0df501060b68165008202441ba8018819b007400f81e301990996012870484bf1d4c35741ad854606b2128c58b0e92039c24f400980120062125c00d111d08c629d82d8845f073c5e2422d838e2cea03dc24500f62092092c595024908ae3c685f083a7142c0e941e7838e2bb2042c25f0c6606dc27581e703d20564073808483f707ec1988553065612ca112c47b0edd08662738aea84170eb419684a282ef0a642f7826b15221f3c282853102ee13f20e9c48103a5081e0e38b29151228620fecccb061e08320fdca310b2107de3b9859083cb13f428083af0701078e60a828483b3162c3a484b909760d7c44d41d590b21b0a0e9c53109f9074600b8523167d06860d08312811317e43288088839b189c1a280eb128d072e03886c2838322ec40e8209090613020ddc4e1025a12fa0d8cbd11289069e5de817e832b00bc00d800100e200cc5af419187e2162c3a2874880bb0d741af805c831f100c4d7418d8f1a1c1a0c2c2271549032e0c280cb0005061651980cb000905de154813d147105a622882d10c19052e122807880b3102c02c414389d62f5208bc6cd022e00bc4db412589a6311a01cc039006d02062418485004d016602c8080824331440bb40f18b5e08ba070c531053d03064ee85b48163065422340a583a2048204dc041052500060d38000802316640084095838e09b2025c54311a9002604a80088083026c004402b80560022002c0050149000e00180a4806b19c42d3868a802b071c00a826d00c62ca417c82f7153a256460184670272010400440158b16163c1e48749078e0304107820d025e23fc17382f116fa256400a82a501e21d9463040158e92163c060820f041a005417c83c905ce049401a804b01c20dcc382840901621cf200ac58f018208341e4820f16fa0f1c47f858b002a03c63d283430946156c07540c181821d240318b6100c6199c203869881831d240318b61006a22bc0358111078e0f242c7866f0d4203c4365803f01821b7447882e70e46274452482310d1103c601781fb05e226c4078413b8c5229c430b861b0a8e252208bc3db138a1b32045c773106902060318251001e15fc040808a81ab136c503896d09b611e4426814b142a04ea063c35d018d0166128806300b2163c5bf405984a2102c512874306be045c06a81430b1a016208bc9b9022d050e205874306be289406a80590f4607440e98316822f308c1f5892a810b050c08b8017075100ce4b88025005e00cc0888084805316340e5802882c31a6437f89390d5d056e1ae89be81a7034c0178025183d034e01280d28247098c13a40d393b2034c38f411589ca24c201ac0350e92163c12881150242003a08ac40b0792094415f40ff822a0f1437986990daa2944012828301fd045601a81138c6627fa079cb5711d100d601a83c5004a177c14180f30d321b5407fc8e90e0d03ce34c80f313ea0f1c2c584e50f4a03e44b886670d020a5c35740fd8d02161437f40f392e20d42078c28d176e0a1206bc58f0b16082a058c0b10cc208ac32d40b1816208c4116867a81631a4c11b8674806b00941e280350162189c0758b7d0f0e03c41ef884501ad03c62e88a790ba903ae22f864481a717a437d40b181a6117c05840d7850604440dd837e81a702c42308a9b004502c6313861a80ef2df41af88ba80bf26dc2e34035806a118422f8ac0806b18a430d82eb05d219140114029838e0734611887c804b00d4012811100ee18b40918029193e09844fe805f145e17f2014c2b3006a13ac26f80d30052) (q (ReplayFast.packedGroup 6 0x240b5802f088601b430f82f504e609f401180e3106a0dec1b8802b017a0102036c025009e00bc1418607003a0664048847b0a66142c27d836d0de6112c20c402588f614cc28584fb000e2ddc1bb84c31056035a00ec0d708f614cc28584fb02b200940888b77003a02c42b684c304cd00764ac85330c3e142c003847b09f6007461e8c06803b1d84042816b00461d244ac801c804b142c299847b02b2188c03c84fb000e00bc012861f0bd601b417882f5010a0a04139802301c61d241bd83ab06e20fd42218041173a02f2036c533004a187c2f5850b08f613ec0038ab5187a128a012c50b0a6611ec0ac862301ae13ec4ac80b1000210245bb856d0986139c2ba401d86f60eac56d83f4800f142c1124005800200142cd802f01220282002c025039e0bc4109800512f6294c0cb898902e2005c0098179039e0bc41098071029a042c2c5847d0116008c29f8be7074e15b2002c1cf05e20094109800501da065c13d813e800b073c178828d015a00941098707005e207c03680cb000a01c44ac8007125601d4547801f04a2227a002c0010e0e0094056828f039e0bc41068213005e008400e812f026a00143a4836307e20364121841081b30004017809118a22ff2065c1cf05e2084c0658071033e0ac45f340cb839e0bc41468213005e11fc0738075019e2a3c24f4071827214e404c8be707622224011406d80020a3c0e782f1041a02441208c51005e2ff2012c2f1039e00bc01280710509009601282f1039e00bc036819b17ce0ac440e83e908fa24a2036c13f02e2004c065402585e2073c017806d02ce0092036cbb500e90096383806d17ce00940358bcc804b1c1c4fe81cf005e0bc40128b2b042a1fcc06bc0010e0901b600081cf005e0bc40128b2b042a2564036870481ab00bc37980910506106a03ac28500ea0a32048c0d509e6024206ac02f0e0e176c38440d38e5626ba066c16b05da107a060c0010e46044433886df047623b437740b38a7206ea055c02f0de5006e2c6801a81431c1c141822a813712040b58aab0596060a012c0ed00e225ea000c02500021c1a042c489163501f623f84790136194412180d2809f14cc311804f0c3101ee31287c080f318ac03c807d12b101e63158acb03c501d6056800280e7083c2418b7d06b61302038c0d70519010645281e4801305ac0b2804100460dc446c800880db1cac3f940598b021d945be403b84a600ea02ac1f510c901463b38764809f0bd417980230a7e14343b283ad09fe09cc2ff404d922614e43f181bb07622df201fc855014100ee086800d14d500ce04d8954806308d403a401b890a120c2fc81d6801707041fa4001800218cc00589ff00621c2400d89fd0dca015407085b109be2bc450940318036000412d80cd01c1006e000800b04c2006c31988428037006c38186ff08de1e3405989fd0b3a00c40198b730d0100c62ce8b5701b1006e00581130001002e000800b0d32095c592807900361bcc5ab80728017199c00080310de601c43618299009a1abc4fa800a8063199c01f827f1501002e0068667010a03f2000ca4f0daa000434c800b009e00ec028803101c101460008699009e00ec31386d5053603ac38084df140e048c34c86810d5e06f40b0403b8c4e01b42058a6700b200ea027c70900a2102c02786af02860162027c00101fe1a6436a8a4f0e5d00c600086990daa293c018804f0e12014407786af059e0aca028c0010d321b5437280550b62014403881d480a3293c079404f8c4e01b406a403180021a6436a8a4f0017030403880f280030004018800109ca002c0c3862709260454426840f00770734094400b8002139436a8a4f0e1202ac0788245038e006c37980f704fe199c38085af03da1b54227816901f21a04573804f00a2002c01d823700f503e612281c702f6043451d8aff153e182a03dc2450e020504149807b054a03e4194811d028903c627287010b5e02ac006827f0cce006c3798a4f0d5e13a45d482210d020a4c0058147108e046c0788169034a0714157824e81ef1b9420781dd104a1aba055c5bb01c1000636a8a4f0b3a000400d87010de62d5c07580f70e1216bc039825d02be016434086af1752087c10286c3114602aa039c3c300e503de07583c30c4e210403940eb8dca01543fa40018002189c17f806d124e2002070c05518e9034e61c8ae68127039c09c406d8c4e137c29c880100da145c075846107ca06c2036c6270fc50156088809300aa17bc0698607139e006c038806d0d861a6414c87cf0c6627d44c681fe81a70154319844b0e1200bc14a8b570d86034c59288a10d31034e384802f01262d5c08880d28127112c02a813b139e1c2400d807109021b0c319800109be14c41548699027a28e40e9817680ab024c02a8627139d035e05680ca81271b54017870900e21b0c04986af12c6035c275801b056e1a64591825f023214a415484b70065035e03886c301261abc01789630daa1a0407b82b70575024e03886c300aa112c06b87030036137c0a580e10a621204154869916e204cc011877501f6024a07bcb410d31035e36a802f0e1201c436182cd1326035c0a5826281af1b54017870900e21b0c166805509d6006c06b82c7025a00cc07b8b8b03f612f207bc70301ee1c0423c803281ef00bc48e870880ab112c02a8703108a) (ReplayFast.packedGroup 6 0x2ef42e14069890601a204cc223054100f601e8c76810b134437f404f81ae1b5411186ae807b00f42fa804e81070f0c138402d805a0fb203cca6f103d01de1af83a7010d01d610e80d680e7036c5e8406599962204106404988f2136408240358c56163423e847f00f200d4024813900c901c6121847501790196032821280bf02fc02f406b85b60a141178321063e25ec098405f81760062028c6310c0901366028c0109c204b4180806b034205cc058881c805f020c02a8022805717fc2fe80bb0fa1002e2828699001600ac1738b7d05ee01343118051107206e2015cc090017001c00587e316fa152c403880507620264042878d127a02cc377809b1029002e00385050d3200bc308800b00ea017c0c682430c222df40e380ab122e02840628073041201c4015835b0131017e308800b00ea2df4173850500be02641d280a109b21bac14f407585ee2df41af8077013e1302005c6110c262df4173858b08f2015c02f835f0015017e3c680c080af121424181c7048619445ec801a805f001c34c81c700ae00bc23c818c80af183c523861f170a015c011402f8d32001c29c861f180a071c02f802f09720b742c8833306c100be26c878d005d017e0e3824303fa0b7403a84c309b202143c683a080b3188c0a98058807b02d401e821f00bd006e23c801a815f2ca40ce809480a70f0c0294013802602ba026c623009901f623e807c8193104c22240038826000a062c413079d029e20980a6813b027437940bf88821bca05dc43f0de5020e22c86f280ab1154379405383c2014a010c021010501463118050806b0b9c02a402f806a00ba057c0bb015d02f6121820680fb2f9403e40b189063042056c24102ad029624082e2811f093404740a38a720622050c4790205026e5dd802e80b72f4402d408f80c602943a4812d17b208442c68a3106ba30442bb83f480b7138409681bb096e203419a858d00b50006000830c810b00041884075800226ea038c00117dd01b6000840c80bf0004344404f80021b72021c0010e3900f600086b68063000431a402f80021c8a013c0010821009600086a0802f000438b4007800e013c0188017004a27f41b780d6804b000438b87190e56000438b842b10c5005e012853300ea00f40428749009e009c00b84870a9e0a2a013c1c90ec21e1c011861f14f6112c04780d4802f00042998075007a02143a4845f002e0e941f683f515b6104200bc02f009e110c00b803d004a062c2998075010a1d2400381f7004e00640218adf03920ffc0f98151029e15b2013c371065e0e6a012c001000e013c2cd8025060e035c01e802707e6012e20185c0807b001c027802501ae0004183859b005e0a0c3838cab080606ca013c0170a662f9c0668958802f01d402780910a6600bc3798017004e187c225803d02d613f427f858d06da29ec0478283083900f60008027006200940278007005e00f4025805f012a199c38287070476069a02fc001060e017c35086a3177a01b202fc001060e166c02f80010e461b3438882910d15012e027802f050500f6000859b060e00f42fa8420807b000413786ca804f000400b802100ea14cc0188007005e0bcc62a81930c2a121c1c0838709da15b200bc0010062013c0128307000e166c29989590c3e009c01e878716fa242400b84c304f2000466440178a66009c01e8075004a0c1c017804b171e005c1c38348809714cc018807515fa13ea01ec001006201d40128307000e14cc1d583a509da13fc2b68179053d009e000853312b2187c0188075009e00941838091000e012c03880850ec22f9c3c3874907ea00f42c684871466009c56d80e3198e1a64090809b09fe0edc13981650776006455180bc813700f42c68075004a0c1c29983a309f215b40d1829e807b01d401283070a6613ec01e809a80e3012c29989590c3e01d4012830700e20bec61a8309063a162c3a4816309f606e405f856c80e314cc30f8031009e00940038b7d014201c41fa40a180ea009418385330b161d2419384fb02c6026e1d1829e80e300042cd806301ae2154210404b800200c400384ec806301d4299802f0136021455580310ec22564502807117ce2b0c557403181ae14cc03a804b090200c4261804f000e034a018c0310971026e0008075009614cc24084fd009e001c017809b1472065c0768017171e24bc26184e1026e027c39689af01ad027e4ac87491526187a04dc001009e001c15484c3031e1c12045cb050d8501c6240807080eb00040178505009e001c2cd8091066e1c1a038c09b10ae008a012c001009e0094382404f8a66013c311850d14121dc403882b5055a1f42038c623141201c4286804f0a6600bc05d82bd030205f40288ba3090e221c5dc40718a1a188c0278533107617fc56982ad057101b64fc817e804b0004003859b0daa01e4395802500831c0445886fe804b01e43158533013e0b0c5ef8202803b134436b40098002197435b81490db9001e012806d000e035c00e872b00120bc4139827d0e6a1cf2004c001004a01b402080070a66142c042847b09f6002400e80710192128c273800f014623ac0f582a703de103406240718a66142c23d84fb005e0cb41d68bfe80db001c299850b010a11ec27d8009005e0b8431582190fbe0a24051820a808314cc23d850b09f600940278007010a))) (q (ReplayFast.packedGroup 6 0x34c0f08001000e2c7a00bc0010806037c00985390161003e065800f0142003c2018001002e008400cc0b90e51005e021800f0196172400980010fb6018c00380e501360ac40608013000202ac11681c70872003c0658215012607c41478034801f004c000801700fe02d2006c0c90e51001604c801c8003032c002804f0026007c00280cb13da003c0068041042a006c000872b00da036c4af84c3050e030c23a881f00320d3444683410bf209b404680730555007e020800100760212000c013019600040208215003e136423a8028803f0004008c28710550036015822700b1000600980cb000a007c02280410076085401b874903c206dc270800d004a01ac0138011004600bc0c885ad000100be3a4806704ea031a008c35f07da00440174001804e09fc3a48001032200bc1ae8a0500a6033c01c404580b208a4023401f80821c2400984e10196085401b80490e9201bc00f804517c90126030805d15b62f444df401f8196085401b801f008500de0808012803f004c01d81b709c2009400f80cb042a00dc5e8802302b62a64052812b0bf20c140f98109061605d40d540378e9201bc01b804586ba056c1fa852900b500de00981e10bf200dc008809c803f004c270801f0a760d7c42b807702de07640ad884b010e16342b68adb0bf200dc02a805f014d001600980410196001410a8049009a00fc02b81c700ca1364061800f0062207c03c804500da0232032c0490e56032c0028215008201343408239024a1b5a026c013038e13840968c0518020c045a580d10362015c5c34049802600140e3804101960854024803f143202bc5948301104e04cc3a480630fc20252024c04d00250016020800500ca032c0248075014101260888041000a0194395804880cb004c0e384e1025a2c1c0db82310376020418c806880930a1c62340058e120104065821500ca007c024800480cb004c0e38064800b010403880cb042a001413f82870105001600981c714321ea45948063059204cc00287490896300a038c4e1036e023a020c04100e202f2069c05104460162064c3fb038501f600981c700fa022204bc66904761b5a038c0410196025c03880a380a208e401540718196010404b807118661a0411c84cd0db101c600980cb007e100c0518b0b00e1028e20180a2812f004c08881c70082032c10a8403188e130c21580890c7a043423e807b01220d0c25240418082010a01ac5930069010620180410b26025a051c593177a311a050c681047a199a04bc0b9188d010600984030b2601fc0204021802613640f68020805300a419c402d8fe6004c0f6847907ee1cac3a48097005900c601883470401008601d84d908f218ac05180c1004101d6009823f038e00ec00784d908f201d406c885700d900ee00984d9014200ec086816d03f2207a010c021026d031620187f2812b004c04a8b290266200c2fc8cb08187004c23c86ea8117022c36a40c18a722a1a040c081002502ee13f87f281132664009405b8896016a03ac013047e11d403e80db103e043c24e83410111012e0ed80138096030406b80bb009601d400989fa8183077c06b40bb8152035a05cc0c10e0102b621c803480d704ac39f404b81ae01ac025409f84fe0cea008c01115f1001600888188007000c002409b80060632029c00300a50246001886c8107000c2ba407b80063182035c0031895017e001852680b700443044031800600c202cc0030d71014600186de808f000c338404380061c1a01ac0110bed00ae001868a804b141413b878c8027091c009800d025a016c172821a802f138429c862b036e2a642b883a70c2d004e0db84e1112100460488003800601bc06b400381ae02b4008811f0006100c0358681030a1aba008c265000601d40358c170d01000e0568003038e08fc0568631013e206c59880b907320322001c011000600ac01280ad0c62146400986c3037e026c021805f002e11cc04140118d32000c02380ad0c62146402880ad0c621464009802b00d60044173807b11f200d43e8839503a203144724047815a18c40018519002601ac02c80bb008e1a4205dc00300b202b43188519002601ac008409b815a18c403587bb141205543e8405f8a3202b4318805189b211e4074834c802726040564003815a18c4035833d01ae017c06e80bb05460b6c31d81cf01aa2a3401580c312fa09fc06981a9064606d40b880f512f6304c1608003002601442af88570135037605681ad0177017c02c80d7067a01ac5ba80118e120044361405f815a18c406e80bb05460b6c31d81cf01aa017c1248aa90186084c0d4832301da06d40b840bb81ae1cac056863100d602ec17386990fc6202c5de87b281bb035c0568007035a02ee19e806b0f621a4435f880b0fd901ae05681b7017614642738ac5015a18c428c83a9072216f202fc0ad054601aa015c0ad0c6200ac290881300be21ba047c247011e092a06dc25501ba01140464065981a019206ccc0d03f9035605682db14e5034e1198680819b071c12081268197044402540ad81ae100c05d80bd02221b5439485c1113a130c0ef82390cce1a0403e80ac817b100c08880bc8183133434040bf807e170205ec6d50c921aba05dc0b301ad02163728085123102d637f8701080622ca059c085105502c602b8aa6813f2f3c41d805e8137) (q (ReplayFast.packedGroup 4 0x135c01540058006002400289ed01750016005800304fe00242c98005017d002e00880098b260004059801b0152000c009809e800f22740284005800200540018019003a008400f81170fdd000e0218009000200340038003002e001400585f5001e1364016400f8002001400b800b0172003a009c0cd002500860f38012803f2d84009401d8eaa004a00dc9690025006611f8012802f07240094015853a004a007c013001a000400281c90012164c0038003001600f2006c0430026001400081c90016003405c84790986030c00480310a36057410a80c4801b100c431400b8026096408680330111001600880430012002c2018863000a1fca005c4030e52004c12c80010392130c215899f025a015c5a54009802602cc000829d039206bc201825502ba07cc08385f90682146c1a680188003032c0078001007e00240058013187218f405b8ae500f604340488343052d002e0058001001e032c028823b008d002e065800f0002025c00584d110c5002e13f80018096032c007801b000217d40518593001a02e4005808a801b006c0658215002e003c2fa8001001a0054009401b8026005c08880cb042a0434019800f000202ac03e84e7107a034c3d3850503f20a3c05640178196005c00080070136003c05181e10115005e065800f002e) (ReplayFast.packedGroup 0 0xd7000600140238007000a20ac00080b30036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  intro h48 h64 h100 h106 h112 h120 h122 h123 h125 h181
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have u42 := (R (R (R Z4115 u48 48) u106 106) u112 112)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1347 u155 155),Z2233,(R (R Z3207 u122 122) u125 125)⟩,⟨Z569,Z1468,(R u121 Z2525 121),(R (R Z4040 u48 48) u112 112)⟩,⟨Z873,Z1584,(R Z2751 u125 125),(R (R Z4141 u48 48) u112 112)⟩,⟨(R u70 Z1097 70),(R Z1900 u69 69),(R u57 Z2924 57),(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1381,Z2304,Z3291⟩,⟨Z625,Z1510,(R Z2591 u122 122),Z4060⟩,⟨Z905,Z1636,(R u120 Z2794 120),Z4161⟩,⟨(R u71 Z1156 71),(R u7 Z1978 7),(R u57 (R u42 Z2954 42) 57),(R u71 Z1156 71)⟩⟩,⟨⟨Z450,Z1403,Z2365,Z3373⟩,⟨(R u7 Z704 7),Z1530,(R Z2646 u123 123),Z4081⟩,⟨Z951,Z1725,(R u120 Z2841 120),Z951⟩,⟨(R u57 Z1229 57),(R u57 (R u42 Z2067 42) 57),(R (R Z3075 u64 64) u188 188),(R u57 Z1229 57)⟩⟩,⟨⟨Z507,Z1420,Z2427,Z4019⟩,⟨(R (R Z789 u72 72) u112 112),Z1564,(R u120 Z2680 120),Z4101⟩,⟨Z1035,(R (R Z1794 u67 67) u100 100),(R u120 Z2899 120),Z1035⟩,⟨(R Z1293 u154 154),Z2198,(R u57 Z3112 57),(R Z1293 u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1365,(R u36 Z2243 36),(R (R Z3232 u64 64) u191 191)⟩,⟨Z577,(R Z1478 u125 125),(R u121 Z2532 121),Z4045⟩,⟨Z882,Z1615,Z2771,(R (R Z4146 u48 48) u112 112)⟩,⟨(R u70 Z1103 70),(R u70 Z1938 70),(R (R u57 Z2929 57) u185 185),(R u70 Z1103 70)⟩⟩,⟨⟨(R u65 Z399 65),Z1385,(R Z2323 u125 125),Z3297⟩,⟨(R u70 Z661 70),Z1514,(R Z2615 u179 179),Z4064⟩,⟨Z929,Z1640,Z2806,Z929⟩,⟨(R u120 Z1193 120),(R u71 Z1994 71),(R u57 Z3001 57),(R u120 Z1193 120)⟩⟩,⟨⟨(R (R Z471 u66 66) u106 106),Z1407,(R (R Z2381 u106 106) u112 112),Z3390⟩,⟨(R u71 Z721 71),Z1534,Z2651,Z4085⟩,⟨Z978,(R (R Z1744 u66 66) u106 106),Z2847,Z978⟩,⟨(R u121 Z1249 121),(R u121 Z2106 121),Z3095,(R u121 Z1249 121)⟩⟩,⟨⟨Z516,Z1426,(R Z2433 u112 112),Z4025⟩,⟨(R u65 Z824 65),Z1569,Z2688,Z4126⟩,⟨Z1043,(R (R u36 Z1824 36) u164 164),(R u120 Z2906 120),Z1043⟩,⟨Z1300,Z2209,(R u57 Z3122 57),Z1300⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1373 u123 123),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3246⟩,⟨Z609,Z1482,(R Z2565 u178 178),Z4049⟩,⟨(R Z892 u66 66),Z1621,(R u120 Z2783 120),Z4151⟩,⟨(R u71 Z1142 71),(R u70 Z1946 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 Z1142 71)⟩⟩,⟨⟨(R u65 Z409 65),Z1389,(R Z2327 u125 125),(R u120 Z3305 120)⟩,⟨(R u70 Z670 70),Z1519,(R Z2620 u179 179),Z4070⟩,⟨Z937,(R u65 Z1679 65),(R u120 Z2833 120),Z937⟩,⟨Z1200,(R u71 Z2002 71),(R u57 Z3011 57),Z1200⟩⟩,⟨⟨Z480,Z1411,Z2398,Z3696⟩,⟨(R u71 Z729 71),Z1544,(R u36 Z2661 36),Z4092⟩,⟨Z992,(R u36 Z1751 36),(R u120 Z2886 120),Z992⟩,⟨(R u121 Z1257 121),(R (R u42 Z2138 42) u170 170),(R (R Z3099 u122 122) u123 123),(R u121 Z1257 121)⟩⟩,⟨⟨(R Z524 u67 67),(R Z1454 u157 157),(R u57 Z2496 57),Z4030⟩,⟨(R u65 Z834 65),Z1573,Z2729,Z4131⟩,⟨(R Z1053 u69 69),Z1881,(R u120 Z2910 120),(R Z1053 u69 69)⟩,⟨(R Z1317 u122 122),(R Z2220 u123 123),(R (R Z3179 u64 64) u190 190),(R Z1317 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1377,(R Z2297 u173 173),(R (R Z3259 u123 123) u125 125)⟩,⟨Z616,Z1488,Z2579,(R (R Z4055 u48 48) u112 112)⟩,⟨Z898,Z1626,(R u120 Z2790 120),Z4156⟩,⟨(R u71 Z1150 71),(R u70 Z1951 70),(R u57 Z2950 57),(R u71 Z1150 71)⟩⟩,⟨⟨Z421,Z1393,(R u42 Z2335 42),Z3320⟩,⟨(R u70 Z677 70),Z1525,(R Z2641 u123 123),Z4075⟩,⟨(R Z947 u67 67),(R u65 Z1685 65),(R u120 Z2837 120),(R Z947 u67 67)⟩,⟨(R Z1210 u72 72),(R (R (R Z2035 u8 8) u48 48) u56 56),(R u57 Z3015 57),(R Z1210 u72 72)⟩⟩,⟨⟨Z501,Z1415,Z2421,Z4015⟩,⟨Z766,Z1553,(R u120 Z2674 120),Z4096⟩,⟨Z1003,Z1783,(R u120 Z2892 120),Z1003⟩,⟨Z1263,(R Z2191 u171 171),(R Z3104 u122 122),Z1263⟩⟩,⟨⟨(R Z551 u140 140),Z1460,(R u121 Z2516 121),Z4034⟩,⟨Z845,Z1579,Z2745,Z4135⟩,⟨(R u70 Z1086 70),Z1889,(R u57 Z2916 57),(R u70 Z1086 70)⟩,⟨(R Z1321 u122 122),(R u42 (R u36 Z2225 36) 42),Z3198,(R Z1321 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1350,(R u42 (R u36 Z2237 36) 42),(R (R Z3209 u122 122) u125 125)⟩,⟨Z574,Z1471,(R u121 Z2528 121),Z4041⟩,⟨Z875,Z1585,(R Z2752 u125 125),(R (R Z4142 u48 48) u112 112)⟩,⟨(R u70 Z1099 70),(R Z1901 u69 69),(R u57 Z2926 57),(R u70 Z1099 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1382,Z2306,(R u120 Z3292 120)⟩,⟨(R Z627 u69 69),Z1511,(R Z2592 u122 122),Z4061⟩,⟨Z907,Z1637,Z2796,Z4165⟩,⟨Z1158,(R u71 Z1988 71),(R u57 Z2955 57),Z1158⟩⟩,⟨⟨Z453,Z1404,(R (R Z2376 u106 106) u112 112),Z3382⟩,⟨(R u71 Z714 71),Z1531,Z2647,(R (R Z4082 u48 48) u112 112)⟩,⟨(R Z973 u148 148),(R (R (R Z1741 u66 66) u100 100) u106 106),Z2843,(R Z973 u148 148)⟩,⟨(R u57 Z1231 57),(R u57 (R u42 Z2070 42) 57),(R Z3076 u188 188),(R u57 Z1231 57)⟩⟩,⟨⟨Z510,Z1421,(R Z2429 u112 112),Z4022⟩,⟨(R (R Z790 u72 72) u112 112),Z1565,Z2682,Z4123⟩,⟨Z1037,(R (R Z1795 u67 67) u100 100),(R u120 Z2900 120),Z1037⟩,⟨(R Z1294 u154 154),Z2200,(R u57 Z3116 57),(R Z1294 u154 154)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z1370 u123 123),Z2259,(R (R Z3233 u64 64) u191 191)⟩,⟨Z578,(R Z1479 u125 125),Z2537,Z4046⟩,⟨Z884,Z1617,(R u120 Z2780 120),Z4147⟩,⟨Z1105,(R u70 Z1940 70),(R u121 Z2942 121),Z1105⟩⟩,⟨⟨(R u65 Z403 65),Z1386,Z2324,(R u120 Z3299 120)⟩,⟨(R u70 Z664 70),Z1516,(R Z2616 u179 179),Z4067⟩,⟨Z931,(R u65 Z1670 65),Z2817,Z931⟩,⟨Z1194,(R u71 Z1997 71),(R u57 Z3002 57),Z1194⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),Z1408,Z2382,Z3424⟩,⟨(R u71 Z723 71),Z1535,(R u36 Z2655 36),Z4087⟩,⟨Z980,(R (R (R Z1745 u66 66) u100 100) u106 106),Z2849,Z980⟩,⟨(R u121 Z1251 121),(R u121 Z2107 121),Z3096,(R u121 Z1251 121)⟩⟩,⟨⟨Z519,Z1428,Z2488,Z4026⟩,⟨(R u65 Z828 65),Z1570,(R u120 Z2691 120),Z4127⟩,⟨Z1045,(R (R u36 Z1825 36) u164 164),(R u120 Z2907 120),Z1045⟩,⟨Z1306,Z2214,(R u57 Z3123 57),Z1306⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1374 u123 123),Z2276,Z3247⟩,⟨Z610,Z1485,Z2568,Z4050⟩,⟨(R Z894 u66 66),Z1622,Z2784,Z4152⟩,⟨(R u71 Z1144 71),(R u70 Z1947 70),(R u57 Z2947 57),(R u71 Z1144 71)⟩⟩,⟨⟨(R u65 Z411 65),Z1390,(R Z2328 u125 125),(R u120 Z3308 120)⟩,⟨(R u70 Z673 70),Z1520,Z2626,Z4071⟩,⟨Z939,(R u65 Z1681 65),(R u120 Z2834 120),Z939⟩,⟨(R u120 Z1202 120),(R u71 Z2003 71),(R u57 Z3012 57),(R u120 Z1202 120)⟩⟩,⟨⟨Z484,Z1412,Z2399,Z3854⟩,⟨(R u71 Z730 71),Z1547,Z2662,Z4093⟩,⟨Z999,(R u36 Z1752 36),(R u120 Z2887 120),Z999⟩,⟨(R u121 Z1258 121),(R (R u42 Z2140 42) u170 170),(R (R Z3100 u122 122) u123 123),(R u121 Z1258 121)⟩⟩,⟨⟨(R Z525 u67 67),Z1456,(R u57 Z2499 57),Z4031⟩,⟨(R u65 Z835 65),Z1575,Z2730,(R (R Z4132 u48 48) u112 112)⟩,⟨(R Z1054 u69 69),Z1883,(R u120 Z2911 120),(R Z1054 u69 69)⟩,⟨(R Z1318 u122 122),(R Z2221 u123 123),(R (R Z3180 u64 64) u190 190),(R Z1318 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1378,(R Z2299 u173 173),(R (R Z3260 u123 123) u125 125)⟩,⟨Z618,Z1494,Z2583,Z4056⟩,⟨Z900,Z1628,(R u120 Z2791 120),Z4157⟩,⟨(R u71 Z1152 71),Z1952,(R u57 Z2951 57),(R u71 Z1152 71)⟩⟩,⟨⟨(R u42 Z425 42),Z1394,(R u42 Z2346 42),Z3321⟩,⟨(R u70 Z679 70),Z1526,(R Z2642 u123 123),Z4076⟩,⟨(R Z948 u67 67),Z1687,(R u120 Z2838 120),(R Z948 u67 67)⟩,⟨Z1216,(R u120 Z2040 120),Z3052,Z1216⟩⟩,⟨⟨Z503,Z1416,Z2422,Z4016⟩,⟨Z771,Z1561,Z2675,Z4097⟩,⟨Z1019,Z1784,(R u120 Z2896 120),Z1019⟩,⟨Z1269,(R Z2193 u171 171),(R u57 Z3106 57),Z1269⟩⟩,⟨⟨Z557,Z1462,(R u121 Z2519 121),Z4035⟩,⟨Z856,Z1581,(R Z2747 u125 125),Z4138⟩,⟨(R u70 Z1089 70),Z1890,(R u57 Z2920 57),(R u70 Z1089 70)⟩,⟨Z1322,(R u42 Z2226 42),Z3204,Z1322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1353,(R u42 (R u36 Z2238 36) 42),(R Z3210 u122 122)⟩,⟨Z575,(R Z1476 u125 125),(R u121 Z2529 121),Z4042⟩,⟨Z878,Z1586,Z2753,(R (R Z4144 u48 48) u112 112)⟩,⟨(R u70 Z1100 70),(R u6 Z1918 6),(R u57 Z2927 57),(R u70 Z1100 70)⟩⟩,⟨⟨(R u1 Z370 1),Z1383,Z2315,Z3294⟩,⟨(R Z628 u69 69),Z1512,(R Z2593 u122 122),Z4062⟩,⟨Z926,Z1638,Z2797,Z4166⟩,⟨Z1168,(R u71 Z1991 71),(R u57 (R u42 Z2956 42) 57),Z1168⟩⟩,⟨⟨Z459,Z1405,(R (R Z2377 u106 106) u112 112),Z3384⟩,⟨(R u71 Z717 71),Z1532,Z2649,Z4083⟩,⟨(R Z975 u148 148),(R (R Z1742 u66 66) u100 100),Z2845,(R Z975 u148 148)⟩,⟨(R u57 Z1232 57),(R u121 Z2102 121),(R (R Z3077 u64 64) u188 188),(R u57 Z1232 57)⟩⟩,⟨⟨Z512,Z1422,(R Z2430 u112 112),Z4023⟩,⟨(R (R Z791 u72 72) u112 112),Z1566,(R u120 Z2684 120),(R (R Z4124 u48 48) u112 112)⟩,⟨Z1039,(R (R Z1796 u67 67) u100 100),(R u120 Z2902 120),Z1039⟩,⟨Z1296,Z2201,(R u57 Z3117 57),Z1296⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z1371 u123 123),(R (R (R Z2270 u100 100) u106 106) u112 112),(R (R Z3234 u64 64) u191 191)⟩,⟨Z579,(R Z1480 u125 125),(R Z2562 u178 178),Z4047⟩,⟨Z886,Z1618,(R u120 Z2781 120),Z4148⟩,⟨(R u7 Z1126 7),(R u70 Z1941 70),(R u121 Z2943 121),(R u7 Z1126 7)⟩⟩,⟨⟨(R u65 Z405 65),Z1387,(R Z2325 u125 125),(R u120 Z3301 120)⟩,⟨(R u70 Z667 70),Z1517,(R Z2618 u179 179),Z4068⟩,⟨Z933,(R u65 Z1673 65),Z2823,Z933⟩,⟨(R u120 Z1196 120),(R u71 Z1999 71),(R u57 Z3003 57),(R u120 Z1196 120)⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),Z1409,Z2394,Z3545⟩,⟨(R u71 Z726 71),Z1538,Z2656,Z4088⟩,⟨Z986,Z1746,Z2850,Z986⟩,⟨(R u121 Z1252 121),(R u121 Z2109 121),Z3097,(R u121 Z1252 121)⟩⟩,⟨⟨(R Z521 u67 67),(R Z1450 u157 157),(R u57 Z2490 57),Z4027⟩,⟨(R u65 Z830 65),Z1571,(R Z2697 u100 100),Z4129⟩,⟨Z1048,Z1852,(R u120 Z2908 120),Z1048⟩,⟨Z1307,(R Z2217 u123 123),(R u57 Z3124 57),Z1307⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1375,Z2277,Z3257⟩,⟨Z612,Z1486,Z2570,Z4053⟩,⟨(R Z895 u66 66),Z1624,Z2787,Z4153⟩,⟨(R u71 Z1146 71),(R u70 Z1949 70),(R u57 Z2948 57),(R u71 Z1146 71)⟩⟩,⟨⟨(R u65 Z412 65),Z1391,Z2329,(R Z3313 u112 112)⟩,⟨(R u70 Z674 70),Z1522,Z2630,Z4072⟩,⟨Z942,(R u65 Z1682 65),(R u120 Z2835 120),Z942⟩,⟨(R u120 Z1204 120),(R u71 Z2004 71),(R u57 Z3013 57),(R u120 Z1204 120)⟩⟩,⟨⟨Z493,Z1413,Z2419,Z3866⟩,⟨(R u71 Z732 71),Z1549,(R u36 Z2663 36),(R (R Z4094 u48 48) u112 112)⟩,⟨Z1001,(R u36 Z1754 36),(R u120 Z2888 120),Z1001⟩,⟨(R u121 Z1260 121),(R (R u42 Z2141 42) u170 170),(R (R Z3101 u122 122) u123 123),(R u121 Z1260 121)⟩⟩,⟨⟨(R Z526 u67 67),Z1457,(R u57 Z2502 57),Z4032⟩,⟨(R u65 Z837 65),Z1576,Z2733,Z4133⟩,⟨(R Z1055 u69 69),Z1884,(R u57 Z2914 57),(R Z1055 u69 69)⟩,⟨(R Z1319 u122 122),(R Z2222 u123 123),(R (R Z3181 u64 64) u190 190),(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1379,(R Z2300 u173 173),(R Z3262 u123 123)⟩,⟨Z619,Z1508,(R Z2588 u122 122),Z4057⟩,⟨Z902,Z1634,(R u120 Z2792 120),Z4159⟩,⟨(R u71 Z1153 71),(R u7 Z1965 7),(R u57 (R u42 Z2952 42) 57),(R u71 Z1153 71)⟩⟩,⟨⟨(R u42 Z431 42),Z1395,(R u42 Z2348 42),Z3328⟩,⟨Z682,Z1528,(R Z2644 u123 123),Z4077⟩,⟨(R Z949 u67 67),Z1693,(R u120 Z2839 120),(R Z949 u67 67)⟩,⟨(R u57 Z1220 57),(R (R (R Z2059 u72 72) u100 100) u112 112),(R (R Z3073 u64 64) u188 188),(R u57 Z1220 57)⟩⟩,⟨⟨Z504,Z1417,Z2424,Z4017⟩,⟨Z777,Z1562,Z2677,Z4099⟩,⟨Z1032,Z1786,(R u120 Z2897 120),Z1032⟩,⟨(R Z1291 u154 154),(R Z2194 u171 171),(R u57 Z3110 57),(R Z1291 u154 154)⟩⟩,⟨⟨Z563,Z1465,(R u121 Z2522 121),Z4038⟩,⟨Z858,Z1582,(R Z2748 u125 125),Z4139⟩,⟨(R u70 Z1091 70),Z1892,(R u57 Z2921 57),(R u70 Z1091 70)⟩,⟨(R Z1344 u155 155),(R u42 Z2227 42),(R (R Z3205 u122 122) u125 125),(R Z1344 u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1360,(R u42 Z2239 42),Z3211⟩,⟨Z576,(R Z1477 u125 125),(R u121 Z2531 121),Z4043⟩,⟨Z880,Z1587,Z2758,(R (R Z4145 u48 48) u112 112)⟩,⟨(R u70 Z1102 70),(R u70 Z1935 70),(R u57 Z2928 57),(R u70 Z1102 70)⟩⟩,⟨⟨(R u65 Z396 65),Z1384,Z2317,(R u120 Z3295 120)⟩,⟨(R Z630 u69 69),Z1513,Z2607,Z4063⟩,⟨Z928,Z1639,Z2804,Z4167⟩,⟨(R (R Z1187 u8 8) u56 56),(R u71 Z1993 71),(R u57 Z3000 57),(R (R Z1187 u8 8) u56 56)⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),Z1406,(R (R Z2378 u106 106) u112 112),Z3385⟩,⟨(R u71 Z720 71),Z1533,(R u36 Z2650 36),Z4084⟩,⟨(R Z976 u148 148),(R (R (R Z1743 u66 66) u100 100) u106 106),Z2846,(R Z976 u148 148)⟩,⟨(R u121 Z1246 121),(R u121 Z2104 121),(R (R Z3078 u64 64) u188 188),(R u121 Z1246 121)⟩⟩,⟨⟨Z513,Z1423,(R Z2431 u112 112),(R (R Z4024 u48 48) u112 112)⟩,⟨(R u65 Z821 65),Z1567,(R u120 Z2686 120),Z4125⟩,⟨Z1041,(R (R u36 Z1823 36) u164 164),(R u120 Z2903 120),Z1041⟩,⟨Z1297,Z2203,(R u57 Z3118 57),Z1297⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z1372 u123 123),(R (R (R Z2271 u100 100) u106 106) u112 112),Z3245⟩,⟨Z580,Z1481,(R Z2563 u178 178),Z4048⟩,⟨Z889,Z1620,(R u120 Z2782 120),Z4150⟩,⟨(R u71 Z1139 71),(R u70 Z1944 70),(R u121 Z2944 121),(R u71 Z1139 71)⟩⟩,⟨⟨(R u65 Z408 65),Z1388,(R Z2326 u125 125),Z3303⟩,⟨(R u70 Z668 70),Z1518,(R Z2619 u179 179),(R (R Z4069 u48 48) u112 112)⟩,⟨Z935,(R u65 Z1676 65),Z2824,Z935⟩,⟨(R u120 Z1198 120),(R u71 Z2000 71),(R u57 Z3010 57),(R u120 Z1198 120)⟩⟩,⟨⟨Z474,Z1410,Z2396,Z3689⟩,⟨(R u71 Z727 71),Z1541,(R u36 Z2657 36),Z4089⟩,⟨Z988,(R u36 Z1749 36),Z2858,Z988⟩,⟨(R u121 Z1255 121),(R Z2112 u106 106),Z3098,(R u121 Z1255 121)⟩⟩,⟨⟨(R Z522 u67 67),(R Z1451 u157 157),(R u57 Z2493 57),Z4029⟩,⟨(R u65 Z832 65),Z1572,Z2700,Z4130⟩,⟨(R Z1051 u69 69),Z1880,(R u120 Z2909 120),(R Z1051 u69 69)⟩,⟨Z1312,(R Z2219 u123 123),Z3158,Z1312⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1376,Z2280,(R (R Z3258 u123 123) u125 125)⟩,⟨Z613,Z1487,Z2571,Z4054⟩,⟨(R Z896 u66 66),Z1625,Z2788,Z4155⟩,⟨(R u71 Z1148 71),(R u70 Z1950 70),(R u57 (R u42 Z2949 42) 57),(R u71 Z1148 71)⟩⟩,⟨⟨Z417,Z1392,(R u42 Z2334 42),Z3319⟩,⟨(R u70 Z676 70),Z1523,Z2639,Z4074⟩,⟨(R Z945 u67 67),(R u65 Z1684 65),(R u120 Z2836 120),(R Z945 u67 67)⟩,⟨(R u120 Z1207 120),Z2005,(R u57 Z3014 57),(R u120 Z1207 120)⟩⟩,⟨⟨(R Z495 u3 3),Z1414,Z2420,Z3868⟩,⟨Z735,Z1550,(R u36 Z2667 36),Z4095⟩,⟨Z1002,Z1763,(R u120 Z2890 120),Z1002⟩,⟨(R u121 Z1261 121),Z2170,(R (R Z3102 u122 122) u123 123),(R u121 Z1261 121)⟩⟩,⟨⟨Z527,Z1459,(R u57 Z2503 57),Z4033⟩,⟨Z840,Z1578,Z2742,Z4134⟩,⟨(R Z1056 u69 69),Z1886,(R u57 Z2915 57),(R Z1056 u69 69)⟩,⟨(R Z1320 u122 122),Z2223,(R Z3183 u190 190),(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1380,Z2303,(R (R Z3263 u123 123) u125 125)⟩,⟨Z622,Z1509,(R Z2589 u122 122),Z4058⟩,⟨Z903,Z1635,(R u120 Z2793 120),Z4160⟩,⟨(R u71 Z1155 71),(R u7 Z1976 7),(R u57 Z2953 57),(R u71 Z1155 71)⟩⟩,⟨⟨(R u42 Z437 42),Z1402,Z2363,Z3372⟩,⟨(R u7 Z701 7),Z1529,(R Z2645 u123 123),Z4080⟩,⟨(R Z950 u67 67),(R u42 (R u36 Z1707 36) 42),(R u120 Z2840 120),(R Z950 u67 67)⟩,⟨(R u57 Z1223 57),Z2064,(R (R Z3074 u64 64) u188 188),(R u57 Z1223 57)⟩⟩,⟨⟨Z506,Z1419,Z2425,Z4018⟩,⟨(R (R Z787 u72 72) u112 112),Z1563,(R u120 Z2678 120),Z4100⟩,⟨Z1034,Z1789,(R u120 Z2898 120),Z1034⟩,⟨(R Z1292 u154 154),Z2197,(R u57 Z3111 57),(R Z1292 u154 154)⟩⟩,⟨⟨Z564,Z1466,(R u121 Z2523 121),Z4039⟩,⟨Z860,Z1583,(R Z2750 u125 125),(R (R Z4140 u48 48) u112 112)⟩,⟨(R u70 Z1093 70),Z1895,(R u57 Z2922 57),(R u70 Z1093 70)⟩,⟨(R Z1345 u155 155),(R u36 Z2231 36),(R (R Z3206 u122 122) u125 125),(R Z1345 u155 155)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
