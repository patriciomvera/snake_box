import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 96718788228421268019740704) (lf 131407277777123)) (node (node (lf 1450129) (lf 12214902838) (lf 1450129) (lf 1450129)) (lf 106114751783081) (lf 1679437) (lf 69826572574827)) (node (node (lf 7969822190145161576584) (lf 12482723857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 52232641470535) (lf 679987)) (node (node (lf 123708011454617) (lf 131953610063926) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187741) (lf 52232909938767) (lf 3244303))) (node (node (node (lf 303109) (lf 3408231) (lf 303109) (lf 303109)) (lf 102815948431523) (lf 14161584323) (lf 7584161895)) (node (node (lf 1220629) (lf 16107217008) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 100949364644900102929465414) (lf 140203907735759)) (node (node (lf 981886983818403986) (lf 2064401) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719529) (lf 999917878962077846) (lf 16711876792)) (node (node (lf 12013887651) (lf 15033958464) (lf 12013887651) (lf 12013887651)) (lf 9298023808193998979228) (lf 122610245099727) (lf 3211559))) (node (node (node (lf 684626317392527492) (lf 3359091) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686309) (lf 6912860231) (lf 109412288176133265261609034)) (node (node (lf 47832447000599) (lf 12214255623) (lf 47832447000599) (lf 47832447000599)) (lf 93091568007182266614972436) (lf 1008921229322190992) (lf 62129856946225)) (node (node (lf 8117414157133615939732) (lf 98967321215016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084382990303170461848) (lf 52232909905995) (lf 115457138711704186634747998)) (node (node (lf 810742502000967812) (lf 126458467762266) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691405495) (lf 1013431976714764496) (lf 3473717))) (node (node (node (lf 1302673) (lf 3539327) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 1663051) (lf 7584194637)) (node (node (lf 1253401) (lf 16107044871) (lf 1253401) (lf 1253401)) (lf 30239992635415) (lf 14832836819) (lf 1085498367919390896)) (node (node (lf 12819095703) (lf 117659824472116) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 15101305051) (lf 3219847)) (node (node (lf 100617059377319) (lf 139653412798566) (lf 100617059377319) (lf 100617059377319)) (lf 7084410014100092207262) (lf 15504007363) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 106115691389089) (lf 131407277777063)) (node (node (lf 1812111379) (lf 12885991488) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 15906480331) (lf 62129856897071)) (node (node (lf 50031738740763) (lf 14362001425) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558569) (lf 103367511405016791359471638) (lf 1728691)) (node (node (lf 8265006124671490523280) (lf 105565599039546) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100906021045) (lf 69825364451359) (lf 3277077))) (node (node (node (lf 1351813) (lf 3539303) (lf 1351813) (lf 1351813)) (lf 129205167022243) (lf 15235342531) (lf 7584161833)) (node (node (lf 10182836931262867980292) (lf 2064517) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12148170915) (lf 13893198023) (lf 131407411994799)) (node (node (lf 4093911069) (lf 98966247473176) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 15101272279) (lf 8523833435)) (node (node (lf 29139809902627) (lf 16644571200) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956091) (lf 140202699612319) (lf 3408169))) (node (node (node (lf 630801) (lf 3506547) (lf 630801) (lf 630801)) (lf 15906218149) (lf 118211393151171) (lf 130307900334251)) (node (node (lf 84023517438318590189256710) (lf 12885426183) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103915996995733) (lf 6107619411) (lf 111225344864161882050265136)) (node (node (lf 4228128799) (lf 117659019165736) (lf 4228128799) (lf 4228128799)) (lf 34638710399019) (lf 104576584825608357357961242) (lf 115457138711701987074490430)) (node (node (lf 56627600613411) (lf 16913219674) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372719) (lf 1013431976446263456) (lf 3408183))) (node (node (node (lf 1433735) (lf 1106053) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 18143619751945) (lf 2064391) (lf 18143619751945) (lf 18143619751945)) (lf 93696104703966975552176150) (lf 14161584277) (lf 1007733)) (node (node (lf 1318945) (lf 128654940913716) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 14832853149) (lf 3293443)) (node (node (lf 127005338427555) (lf 139653681234026) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588483047582) (lf 1053968771877191842) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (lf 1400875) (lf 869299194305118384) (lf 1071984270166999206)) (node (node (lf 10403094675) (lf 14630821978) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 14832738501) (lf 69826438324303)) (node (node (lf 102814874558611) (lf 1835153) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 122610110881991) (lf 8523800663)) (node (node (lf 2886000675) (lf 126456320278586) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 123710025195727) (lf 3424537))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 565315) (lf 132506789404841)) (node (node (lf 99516339658901) (lf 1105937) (lf 99516339658901) (lf 99516339658901)) (lf 12282388627) (lf 16040714439) (lf 140203773452463)) (node (node (lf 12684861595) (lf 119856968712216) (lf 12684861595) (lf 12684861595)) (lf 136902151184565) (lf 123709622509721) (lf 8255135803)) (node (node (lf 3020234789) (lf 15034138710) (lf 3020234789) (lf 3020234789)) (lf 69823350956079) (lf 8265145767599913156766) (lf 3522857))) (node (node (node (lf 1417373) (lf 3187075) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 1035941177349128326) (lf 1071986469458690218)) (node (node (lf 118209782161559) (lf 14630469639) (lf 118209782161559) (lf 118209782161559)) (lf 101716973625493) (lf 1794259) (lf 132507192107241)) (node (node (lf 86441664369572614550798358) (lf 128654135607336) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178115550791936065562) (lf 122610245066907) (lf 17114710206)) (node (node (lf 56628540137507) (lf 16107962480) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117023) (lf 876643) (lf 3522871))) (node (node (node (lf 1695919) (lf 1187973) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 129207314784459) (lf 139104396091565)) (node (node (lf 84628054252200188107194376) (lf 10200743953) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015777091735) (lf 120960776290500) (lf 1007735)) (node (node (lf 10625612834976808796176) (lf 139650057355316) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738222026797) (lf 16980386013) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 2064632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356260897) (lf 13134568226422138634276) (lf 3457353)))) (node (node (node (node (lf 873787397950718084) (lf 3424613) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994520702001000833058) (lf 869298094524989600) (lf 1908841)) (node (node (lf 14161207443) (lf 15436128358) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 5436465223) (lf 140203907735787)) (node (node (lf 120409073868947) (lf 16107044881) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719541) (lf 122609976533143) (lf 7986667575)) (node (node (lf 15235063971) (lf 16912957498) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 140202833862871) (lf 3195163))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 1630279) (lf 131957033582760)) (node (node (lf 6641530511650192507012) (lf 11274616839) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 7583965261) (lf 9372026984762365821102)) (node (node (lf 14832378013) (lf 131951596797976) (lf 14832378013) (lf 14832378013)) (lf 106115288604825) (lf 16711884953) (lf 16980345020)) (node (node (lf 99517413499043) (lf 16644751446) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 123710025179345) (lf 3211569))) (node (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (lf 7449600047) (lf 12101532530699875680264) (lf 1941613)) (node (node (lf 7895918115861830975622) (lf 15435874311) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 828761849185206420) (lf 14430134467) (lf 132507057856721)) (node (node (lf 14966595743) (lf 139649252048936) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 999920078253801626) (lf 70927023743041)) (node (node (lf 88859811120685952352403462) (lf 128658296356966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866543) (lf 6913024067) (lf 3440955))) (node (node (node (lf 401425) (lf 11275378728) (lf 401425) (lf 401425)) (lf 62126769446957) (lf 129207314768067) (lf 1135037413930401964)) (node (node (lf 101715631349909) (lf 12080021521) (lf 101715631349909) (lf 101715631349909)) (lf 855785096552530070) (lf 120960776175764) (lf 1007699)) (node (node (lf 123708011454623) (lf 119858981978166) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977629) (lf 16980353229) (lf 3195149)) (node (lf 89464347790445215167578120) (lf 96716463925156082222497824) (lf 108203214782563847118798918) (lf 3457359))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (lf 128104447402149) (lf 96718788228420168508112928) (lf 128108608643271)) (node (node (lf 1712273) (lf 12482723845) (lf 1712273) (lf 1712273)) (lf 132503030849705) (lf 5167996997) (lf 62129856929871)) (node (node (lf 7969822190145161560200) (lf 12483436602) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558581) (lf 52232641470487) (lf 111830139851395718072385586)) (node (node (lf 7084274890716363292816) (lf 16644489270) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472891) (lf 69825364451415) (lf 3260687))) (node (node (node (lf 565253) (lf 3424615) (lf 565253) (lf 565253)) (lf 129205167038635) (lf 15235326147) (lf 62129454243881)) (node (node (lf 29138736029715) (lf 2031621) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 14027448519) (lf 140203907735727)) (node (node (lf 981886983952621714) (lf 2064529) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288719513) (lf 999917328870719638) (lf 136904768684216)) (node (node (lf 15235113123) (lf 126456722931776) (lf 15235113123) (lf 15235113123)) (lf 1564735) (lf 140202699612375) (lf 3227943))) (node (node (node (lf 756683911430455428) (lf 3391859) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685025453) (lf 6912925767) (lf 109412288176133265261609002)) (node (node (lf 47832446984211) (lf 12214919222) (lf 47832446984211) (lf 47832446984211)) (lf 93091568025196665124454420) (lf 1080978823360118928) (lf 62129722499121)) (node (node (lf 1302559) (lf 100066832859176) (lf 1302559) (lf 1302559)) (lf 9150449853405433594024) (lf 52232909905947) (lf 115457138711704186634747966)) (node (node (lf 810742502202318980) (lf 128657491050586) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115691405487) (lf 8302034753247350751392) (lf 3506485))) (node (node (node (lf 1433745) (lf 57349) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 58829979623499) (lf 7584194605)) (node (node (lf 18143619768341) (lf 16107233392) (lf 18143619768341) (lf 18143619768341)) (lf 34638307581975) (lf 14564352197) (lf 1085498367650955440)) (node (node (lf 14966579351) (lf 119858847760436) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 139103322218715) (lf 3227907)) (node (node (lf 127005338443943) (lf 131957099724906) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751548590) (lf 15504007331) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 106115557171377) (lf 128108608413863)) (node (node (lf 1812127763) (lf 14362001413) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 14027432133) (lf 69826572574799)) (node (node (lf 50031738707987) (lf 14630469649) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558553) (lf 103367511432038939215052822) (lf 15168323762)) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 69825364418639) (lf 3162391))) (node (node (node (lf 1613957) (lf 3359083) (lf 1613957) (lf 1613957)) (lf 837765199746654370) (lf 15235375299) (lf 860201)) (node (node (lf 10268876947) (lf 17046683653) (lf 10268876947) (lf 10268876947)) (lf 12148170899) (lf 14966972619) (lf 140203773485263)) (node (node (lf 4093878293) (lf 100065759117336) (lf 4093878293) (lf 4093878293)) (lf 136901614297241) (lf 16711885015) (lf 8523833403)) (node (node (lf 2751766563) (lf 16913006656) (lf 2751766563) (lf 2751766563)) (lf 35738356211759) (lf 140202699579599) (lf 3424553))) (node (node (node (lf 9887797121271134814212) (lf 3539315) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 127008023044291) (lf 131407411765419)) (node (node (lf 84023517546408279781031942) (lf 12886007872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 99517816152213) (lf 5839151171) (lf 111225898279995991998988336)) (node (node (lf 2080595991) (lf 119858042454056) (lf 2080595991) (lf 2080595991)) (lf 94902964506261946789871642) (lf 104576584825607806998102042) (lf 115457101795695841518534718)) (node (node (lf 30239724216359) (lf 139652607492186) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372703) (lf 1013430876934635680) (lf 3424567))) (node (node (node (lf 1695879) (lf 139269) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 129206509478091) (lf 139104127639757)) (node (node (lf 48930482233353) (lf 2064519) (lf 48930482233353) (lf 48930482233353)) (lf 93696104730989123407757334) (lf 14832836757) (lf 958563)) (node (node (lf 35736342749209) (lf 131953475846196) (lf 35736342749209) (lf 35736342749209)) (lf 855786745484361882) (lf 139103053766861) (lf 3416479)) (node (node (lf 127005875298467) (lf 16644964464) (lf 127005875298467) (lf 127005875298467)) (lf 9371806279240076607646) (lf 7315677221) (lf 3375433)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 869299194305118368) (lf 1044962122311188646)) (node (node (lf 12013707411) (lf 1835013) (lf 12013707411) (lf 12013707411)) (lf 8855301943827497287824) (lf 15906480325) (lf 69826438291535)) (node (node (lf 120409073885339) (lf 15435874321) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 122610110881943) (lf 8523800631)) (node (node (lf 6644129827) (lf 128655343566906) (lf 6644129827) (lf 6644129827)) (lf 139101174472885) (lf 140202833862875) (lf 3473689))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (lf 1417261) (lf 630853) (lf 136904835915945)) (node (node (lf 10537345173) (lf 1187975) (lf 10537345173) (lf 10537345173)) (lf 12550824099) (lf 16040845519) (lf 9372026984762366017742)) (node (node (lf 14832345243) (lf 15033630744) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 136903762043033) (lf 139104127525053)) (node (node (lf 3557105701) (lf 126458199326806) (lf 3557105701) (lf 3557105701)) (lf 69823350956063) (lf 9371954918371161194654) (lf 3195179))) (node (node (node (lf 1679517) (lf 3219847) (lf 1679517) (lf 1679517)) (lf 7449468971) (lf 5973270597) (lf 1071986469458493610)) (node (node (lf 118209782145171) (lf 14630838362) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 1728707) (lf 132507192107217)) (node (node (lf 10805829787) (lf 131952670539816) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 122610245001371) (lf 17114579134)) (node (node (lf 56628540203047) (lf 2031840) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309487) (lf 811075) (lf 3178809))) (node (node (node (lf 927837191354318982) (lf 10200743941) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622121) (lf 120410416439491) (lf 1135039063399416012)) (node (node (lf 88520954929301) (lf 10201735192) (lf 88520954929301) (lf 88520954929301)) (lf 101717107859607) (lf 120960776290452) (lf 974947)) (node (node (lf 106113677910173) (lf 102266795671606) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026781) (lf 15101304989) (lf 3547567)) (node (node (lf 8486322024707362447494) (lf 17047683198) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356162593) (lf 13134604255219157598244) (lf 3490121)))) (node (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (lf 10994736874783114616866) (lf 1597507) (lf 7584161895)) (node (node (lf 12013756563) (lf 15704342533) (lf 12013756563) (lf 12013756563)) (lf 3557187619) (lf 6375989323) (lf 132507192090831)) (node (node (lf 837756402579759250) (lf 16107315312) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974313) (lf 999917878962176198) (lf 136904835801273)) (node (node (lf 11476983971) (lf 139650460008506) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 123710025162911) (lf 3408159))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (lf 11611234469) (lf 5839052867) (lf 136355549880488)) (node (node (lf 1237015) (lf 11275395112) (lf 1237015) (lf 1237015)) (lf 93089501971846011145191444) (lf 12396716465226540220432) (lf 9372026984762097385646)) (node (node (lf 12684861589) (lf 16644243480) (lf 12684861589) (lf 12684861589)) (lf 136902151184553) (lf 136904298930329) (lf 139104060407996)) (node (node (lf 99517413531813) (lf 16913186902) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 123710025179297) (lf 3375413))) (node (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (lf 11879702699) (lf 12101532535097922191368) (lf 7584194667)) (node (node (lf 7896026202252887867526) (lf 15436144742) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 846776247694688404) (lf 14430134419) (lf 132506789224625)) (node (node (lf 10671579287) (lf 100067638165556) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 990912328639266970) (lf 3162371)) (node (node (lf 96218610196643) (lf 131956831289446) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 6913024035) (lf 3522875))) (node (node (node (lf 663569) (lf 12080021509) (lf 663569) (lf 663569)) (lf 62126769446953) (lf 981897982156300482) (lf 1135039063399170220)) (node (node (lf 119307817394325) (lf 12080783412) (lf 119307817394325) (lf 119307817394325)) (lf 828762948696850582) (lf 1761367) (lf 1007667)) (node (node (lf 106113677893785) (lf 15033876534) (lf 106113677893785) (lf 106113677893785)) (lf 11658630518499585654812) (lf 16980353181) (lf 3260685)) (node (lf 89464347826474012186542088) (lf 96718788228421268288241712) (lf 108203214782563847118798886) (lf 3539279))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521160357) (lf 106115691421881) (lf 128108608643239)) (node (node (lf 1204243) (lf 12483338298) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 13758980293) (lf 62129856929839)) (node (node (lf 1269787) (lf 12885426193) (lf 1269787) (lf 1269787)) (lf 31339772813353) (lf 103367511432038939215151174) (lf 1859795)) (node (node (lf 8264866511433774596240) (lf 16912924726) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665325) (lf 52232909938719) (lf 3490067))) (node (node (node (lf 1122437) (lf 3457383) (lf 1122437) (lf 1122437)) (lf 102816082649251) (lf 13624729795) (lf 7047274537)) (node (node (lf 29139004497941) (lf 2031749) (lf 29139004497941) (lf 29139004497941)) (lf 12282405043) (lf 14966989007) (lf 140203773485287)) (node (node (lf 2214830107) (lf 17046683665) (lf 2214830107) (lf 2214830107)) (lf 136902151184567) (lf 1777753) (lf 136904768684216)) (node (node (lf 8338730055520019054755) (lf 128655746220096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244535) (lf 122610245099679) (lf 3309863))) (node (node (node (lf 237585) (lf 3424627) (lf 237585) (lf 237585)) (lf 15906250925) (lf 56630687883331) (lf 109412288167125515646877738)) (node (node (lf 47832447049751) (lf 12482723847) (lf 47832447049751) (lf 47832447049751)) (lf 93091568025198314593222676) (lf 1080987069898653840) (lf 111225898279995991999184976)) (node (node (lf 2214846491) (lf 102265856147496) (lf 2214846491) (lf 2214846491)) (lf 9150449853405433495704) (lf 52232909840411) (lf 115457138711704186634616894)) (node (node (lf 1368103) (lf 131956025983066) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 1013431976714764448) (lf 3522869))) (node (node (node (lf 1695889) (lf 1105925) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 58829979639883) (lf 139104396091627)) (node (node (lf 48930482233367) (lf 2031623) (lf 48930482233367) (lf 48930482233367)) (lf 93696104730989123407855654) (lf 14564352149) (lf 1085497268139327664)) (node (node (lf 14966841503) (lf 15033860148) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 14832853197) (lf 3252619)) (node (node (lf 127005875314855) (lf 16644915306) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588751548574) (lf 15772442819) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 106115557171361) (lf 131407143297191)) (node (node (lf 82814444134824463330082835) (lf 14362386518) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7084346957107568115856) (lf 14832771277) (lf 69826572574767)) (node (node (lf 10404368998033204142098) (lf 14630920282) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772715033) (lf 103367511432038389123694614) (lf 958517)) (node (node (lf 2617548835) (lf 119859250413626) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 69825364418591) (lf 3227927))) (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (lf 1053937981860438178) (lf 8338874188302428700867) (lf 7584161833)) (node (node (lf 10537312403) (lf 17046741118) (lf 10537312403) (lf 10537312403)) (lf 12550856883) (lf 16040714443) (lf 140203773485231)) (node (node (lf 10805813403) (lf 102264782405656) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 14564384921) (lf 8255266907)) (node (node (lf 3557072931) (lf 139650862661696) (lf 3557072931) (lf 3557072931)) (lf 35738356211743) (lf 140202699579551) (lf 3457321))) (node (node (node (lf 1286289) (lf 3252619) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 127008023109831) (lf 129207851638955)) (node (node (lf 118207768879251) (lf 14362001415) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447589) (lf 5839151123) (lf 111225898279995991730552880)) (node (node (lf 6375596059) (lf 15033761832) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665770) (lf 122610379350219) (lf 140203773386943)) (node (node (lf 56628003282983) (lf 15436873830) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117047) (lf 1859683) (lf 3473719))) (node (node (node (lf 1433759) (lf 1187845) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 120410282221763) (lf 139104127639725)) (node (node (lf 84628054252196339615170568) (lf 17046683655) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101717107957911) (lf 14564237461) (lf 958547)) (node (node (lf 35736342732825) (lf 16644472884) (lf 35736342732825) (lf 35736342732825)) (lf 1548349) (lf 139103053766813) (lf 3449251)) (node (node (lf 127005875364007) (lf 16913399920) (lf 127005875364007) (lf 127005875364007)) (lf 1581121) (lf 13134604257418583752772) (lf 3408201)))) (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 869299194305052832) (lf 1071984270166769830)) (node (node (lf 10403111059) (lf 1835141) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 15906611405) (lf 69826438291503)) (node (node (lf 102815008776339) (lf 15436226662) (lf 102815008776339) (lf 102815008776339)) (lf 35737953443865) (lf 122609976631495) (lf 7986798679)) (node (node (lf 11208532131) (lf 131953878499386) (lf 11208532131) (lf 11208532131)) (lf 139101174472877) (lf 123710025195679) (lf 3490073))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (lf 4094042157) (lf 13758931139) (lf 136905372803241)) (node (node (lf 12147957909) (lf 10200743943) (lf 12147957909) (lf 12147957909)) (lf 12550824083) (lf 1712209) (lf 9372026984762366017710)) (node (node (lf 10805813397) (lf 126454038577176) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 16711950553) (lf 16980476124)) (node (node (lf 3557138469) (lf 128657222615126) (lf 3557138469) (lf 3557138469)) (lf 34638576148527) (lf 9371954918371161129118) (lf 3309867))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 4765294601) (lf 1062978719843958954)) (node (node (lf 118209782210711) (lf 1835015) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571364) (lf 1728659) (lf 132507192107185)) (node (node (lf 10805829783) (lf 16644374568) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 999920078253867210) (lf 140203706269886)) (node (node (lf 88858040197222780681601030) (lf 2064608) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309471) (lf 811043) (lf 3359035))) (node (node (node (lf 139273) (lf 10201636888) (lf 139273) (lf 139273)) (lf 62126769446959) (lf 129206509461699) (lf 1135039063399415980)) (node (node (lf 101715094462613) (lf 11274616849) (lf 101715094462613) (lf 101715094462613)) (lf 105015642742935) (lf 118761350267028) (lf 974899)) (node (node (lf 106113677910169) (lf 105565330604086) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 139103322218701) (lf 3383707)) (node (node (lf 1384489) (lf 17047715966) (lf 1384489) (lf 1384489)) (lf 35738221944865) (lf 13134604257418583506980) (lf 3539273)))) (node (node (node (node (lf 73733) (lf 3539301) (lf 73733) (lf 73733)) (lf 102816082665643) (lf 13356277955) (lf 860263)) (node (node (lf 14161240211) (lf 15704563818) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 7449731143) (lf 132507192090799)) (node (node (lf 981871590655615122) (lf 2031633) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974297) (lf 999917878962176150) (lf 16712007896)) (node (node (lf 12013854883) (lf 117660629778496) (lf 12013854883) (lf 12013854883)) (lf 7084401006900703232156) (lf 140202833862863) (lf 3178785))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 6912794691) (lf 1925227)) (node (node (lf 47830433718291) (lf 12080021511) (lf 47830433718291) (lf 47830433718291)) (lf 93091568025198314593337380) (lf 132506252353743) (lf 1974385)) (node (node (lf 14832345237) (lf 16912678936) (lf 14832345237) (lf 14832345237)) (lf 136902151184537) (lf 1117015867454570648) (lf 139104060407996)) (node (node (lf 774711505958748292) (lf 139652339056726) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823216705567) (lf 123709890961617) (lf 3391797))) (node (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (lf 11879702695) (lf 12101532535098593296392) (lf 62129722712109)) (node (node (lf 7896026205551489900678) (lf 15704342535) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 846777897163456660) (lf 14698569923) (lf 1085498367919587536)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 999919527894007962) (lf 3187075)) (node (node (lf 100616656707747) (lf 16644882534) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 7181459523) (lf 3178813))) (node (node (node (lf 1187977) (lf 12080685108) (lf 1187977) (lf 1187977)) (lf 91882494649641645491191824) (lf 1053955576194228418) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 12214255633) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552431766) (lf 48934106587159) (lf 811091)) (node (node (lf 123705863938201) (lf 126456051843126) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187765) (lf 9298167940976811278492) (lf 3162383)) (node (lf 89464347826477860678582280) (lf 96718788228421268288241696) (lf 108203214755541699262988326) (lf 3211601))))) (node (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 106115691421873) (lf 131407277777095)) (node (node (lf 1543675923) (lf 12885426181) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 14832738507) (lf 69826572574823)) (node (node (lf 50031738724379) (lf 12886089792) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813337) (lf 103367511432038939215151126) (lf 1859763)) (node (node (lf 8265006124671624773776) (lf 139650191573046) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665309) (lf 69825364451407) (lf 3178773))) (node (node (node (lf 1220741) (lf 3506535) (lf 1220741) (lf 1220741)) (lf 129205167055019) (lf 14161600707) (lf 925801)) (node (node (lf 10182728842672787832836) (lf 2064389) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12550840499) (lf 16040730831) (lf 131407411994831)) (node (node (lf 1946378261) (lf 92369177608216) (lf 1946378261) (lf 1946378261)) (lf 101717107875993) (lf 5973401625) (lf 8523833451)) (node (node (lf 1351717) (lf 131954281152576) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 140202699612367) (lf 3375401))) (node (node (node (lf 368657) (lf 3473779) (lf 368657) (lf 368657)) (lf 12684992677) (lf 56630687948871) (lf 131407546245291)) (node (node (lf 84022336846697872777953286) (lf 12483354682) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101716973740181) (lf 1728595) (lf 111225898279995991999184944)) (node (node (lf 2214846487) (lf 105564391079976) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 104576584825608357357961290) (lf 115457138711704186097745982)) (node (node (lf 30239321546787) (lf 16644784218) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117051) (lf 1013431976714698912) (lf 3359031))) (node (node (node (lf 1302663) (lf 1089543) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 58829979607107) (lf 132507057873101)) (node (node (lf 48932092846103) (lf 2031751) (lf 48932092846103) (lf 48932092846103)) (lf 93696104730989123407855638) (lf 14832787605) (lf 974965)) (node (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 16980353243) (lf 3260675)) (node (node (lf 100617059360931) (lf 16913350762) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588751483038) (lf 15772442787) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 7121298999747529801888) (lf 1071984270166999238)) (node (node (lf 10134659219) (lf 14630469637) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 15906513101) (lf 69826438324327)) (node (node (lf 120407194837147) (lf 1835025) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 122610110882003) (lf 8523800679)) (node (node (lf 3422855203) (lf 15033909306) (lf 3422855203) (lf 3422855203)) (lf 106115557138605) (lf 123710025195735) (lf 3277079))) (node (node (node (lf 73735) (lf 3441003) (lf 73735) (lf 73735)) (lf 1053944579064430763) (lf 1613893) (lf 136905372803303)) (node (node (lf 12147925139) (lf 139271) (lf 12147925139) (lf 12147925139)) (lf 12282388643) (lf 14966972615) (lf 140203773452495)) (node (node (lf 10537361557) (lf 105563317338136) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 136904298930391) (lf 8255266875)) (node (node (lf 29140078370853) (lf 119861129461846) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956087) (lf 9371954918371161194702) (lf 3506473))) (node (node (node (lf 1417361) (lf 3449251) (lf 1417361) (lf 1417361)) (lf 3288719399) (lf 963883583311200390) (lf 1071986469458690250)) (node (node (lf 118208171548823) (lf 14362402902) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447573) (lf 1761491) (lf 111225898279994892218925104)) (node (node (lf 4228112407) (lf 126455112319016) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665754) (lf 122610379350171) (lf 17114710238)) (node (node (lf 56628540153895) (lf 15705309290) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117039) (lf 843875) (lf 3506487))) (node (node (node (lf 1695903) (lf 1089553) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 129206375243971) (lf 139104396091597)) (node (node (lf 84628054252200188107210760) (lf 17046757502) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015777091751) (lf 14832672917) (lf 958515)) (node (node (lf 10625473221738958618640) (lf 16912908340) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 35738222026805) (lf 15101305037) (lf 3482023)) (node (node (lf 6715398561535624495238) (lf 139654083887216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356260913) (lf 13134604257418583752740) (lf 3424585)))) (node (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (lf 58827831861283) (lf 869299194036617376) (lf 1071983720075411622)) (node (node (lf 12013723795) (lf 15435874309) (lf 12013723795) (lf 12013723795)) (lf 3691421747) (lf 1695823) (lf 132507192090855)) (node (node (lf 120409073901723) (lf 15704342545) (lf 120409073901723) (lf 120409073901723)) (lf 11511025036863824265240) (lf 122609976631447) (lf 7986798647)) (node (node (lf 11476967587) (lf 16644522042) (lf 11476967587) (lf 11476967587)) (lf 139101174472861) (lf 123710025162959) (lf 3522841))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (lf 90673421238059478307651620) (lf 112163408068740) (lf 136355549880550)) (node (node (lf 12147990677) (lf 10201653272) (lf 12147990677) (lf 12147990677)) (lf 6863008549520194945170) (lf 7583965263) (lf 8855513644349823500462)) (node (node (lf 12684894365) (lf 128653061865496) (lf 12684894365) (lf 12684894365)) (lf 136901614280857) (lf 15101272217) (lf 16980476092)) (node (node (lf 99517145063587) (lf 131955757547606) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148511) (lf 9371954918370892693662) (lf 3457325))) (node (node (node (lf 918828892453732484) (lf 3359103) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468967) (lf 5973254153) (lf 1071985919098699946)) (node (node (lf 6715326495144419672198) (lf 1835143) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846777897163571348) (lf 14698602707) (lf 132507192074449)) (node (node (lf 12819112095) (lf 16912810024) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 999920078253867162) (lf 140203706269886)) (node (node (lf 88859811084653856798556166) (lf 17047486590) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866551) (lf 7181492323) (lf 3391803))) (node (node (node (lf 270353) (lf 11274616837) (lf 270353) (lf 270353)) (lf 35737416605737) (lf 129207314800843) (lf 1080994218401956012)) (node (node (lf 101715631349911) (lf 11275477032) (lf 101715631349911) (lf 101715631349911)) (lf 855785096552530086) (lf 120960373522580) (lf 1007715)) (node (node (lf 123705863954585) (lf 117659958689846) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 139103322218653) (lf 3178765)) (node (lf 89464347826477860678582308) (lf 70922862567457) (lf 1892455) (lf 3440975)))) (node (node (node (node (lf 172037) (lf 3359079) (lf 172037) (lf 172037)) (lf 129204361732267) (lf 13624713411) (lf 7047274537)) (node (node (lf 7748434236364146507923) (lf 16107044869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 7449862223) (lf 140203907735783)) (node (node (lf 981886983952629915) (lf 2031761) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297269) (lf 972895731106496662) (lf 16712007864)) (node (node (lf 15235080355) (lf 119859653066816) (lf 15235080355) (lf 15235080355)) (lf 9298023808194401632412) (lf 140202833862815) (lf 3277089))) (node (node (node (lf 2751668233) (lf 3539313) (lf 2751668233) (lf 2751668233)) (lf 15906218155) (lf 5839118407) (lf 61030076801067)) (node (node (lf 47830836387863) (lf 12080701492) (lf 47830836387863) (lf 47830836387863)) (lf 93091568025198314593337364) (lf 132506252353741) (lf 70926084202605)) (node (node (lf 14832607389) (lf 139648178307096) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 1794139) (lf 2089087)) (node (node (lf 810740302977712260) (lf 15034171482) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823216672799) (lf 123709890961569) (lf 3424565))) (node (node (node (lf 9961593105864873607174) (lf 3473791) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 12101532535098593280008) (lf 7315742765)) (node (node (lf 7896026205551422750854) (lf 15704580202) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 14698569875) (lf 1085498367919587504)) (node (node (lf 14966579355) (lf 105565196386356) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 1810525) (lf 3195139)) (node (node (lf 127004935774371) (lf 16913317990) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833759) (lf 15772475619) (lf 3375425))) (node (node (node (lf 1319057) (lf 12214255621) (lf 1319057) (lf 1319057)) (lf 97318524526761) (lf 1053962173398221003) (lf 62129856929895)) (node (node (lf 7969822186296669536392) (lf 12215001142) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855784546461073558) (lf 52232775720983) (lf 811059)) (node (node (lf 123708011454621) (lf 128655075131446) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187757) (lf 1826911) (lf 3211535)) (node (lf 89464347826477860678565896) (lf 96718788228421268288176160) (lf 108203214782563847118569510) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10640ca8203048206f2561c325156d2b063458740957f1dd442b874486330e4c18c8412957b0ab417c4abb83f621da55cc31f156f14d43904ab58c32298a559c2a5063e0be2558c76f0f592abe38187bb10b22102556c5a1155711dc2ae4a9f8b321d4a520ca41153d2aa621a84f094830cc45208412954f0cc453b4aa58c6629ca551c69f0ea12a8653487ba953f1c3443d4a9d863e1c8254dc893153314bc39049ff93fe166c28e4a97950e224a54ac52b099e147a549c633151d2a463e387ba951f0cd438f4a8d8ed62082545c52f0b32172428e8521094613642284a898afe1472543c4cf0a522a162cc851c950719f43084a7f89a229fa540c3290e3d29fe2b085568f8b1dcc3e24a7d8b5a1a8c0394a7b872a015a53cc2a506360bea53bc52b0e4129d619a872094e70cec38f4a71866a1c8a537c6490f8129b6297871c94d7133c294851d0b32163c4558729111d29a642c885694cf168c2914a658b9e17ca531c5350e39000e435800310c6017c0ec87810f4721343d14a61864a1c7a162c52b0e390aee15d86ef05891f563ba87d494bf0c943904a5d88b629543d74a5b902e17ca52cc87b0e1a0b0252bc45b14ab1dc43f94a538a6a224a528c803109e2172527c3310e3d293629788929497110c22d4a498e2a13242c084470a0928f6011801d1479291e1c98418948b0a9418f82fa948718bc38e4a418726229a51fc3930e6d28f622d849908bd28ee3dd8a3990b2207a51bc5cf0bdd28d629d87209457121c5154a2d899e14ac28e40e3852e215c42e87750eda1eec3ef87cb057e0ff407182e688eb12c423a4a238452195a50dc5d10cb6190a2acc859105511d613680728223275450d8739144611d450d8111139e1c9c4eb89d50e5a26fc48888d7112a0e341c58057145a15642348a290ead28b608889cf144611d439389d706aa1d5a511c111139e1cb44df872713ae235c4888a2307b211d43a84a19844a0daa2a8c67f139911d650d8111139e275439689bf1222225439c838d0716015c39a848908ea1c241ac855a88eb04444e7872713ae235c488872d137e286451186b1139a275450d874d04ce1ce41c688950716015c39a8493071225941c189a106da168c4d8826b0b5215fc33e836b023215444e98a2d12f60c0c51a8775088611d251ac6fb0dd21eec15f80a109ed28ce181861b0dee1bc413d81cf036617ec518c1f7145f207c42c87a6945b0bfc17b832b01b1286650d8111139e1c9c4eb89d50e5a26fc48888d7143228a4256855906aa1ce2515c4890e69286608889cf0e4e2862514c3db07b201ca50dc1111436273a513c5e30e152896350874e943727543968567137d281606280c303a5192e3e6846b907a20920e9c1d103a60d7650280048223044432589d6822327541ae8111044e08a4111891111ae22543948a1b137e11e423b847108d60064039805702320ad42b68a248c9704441ae864b044e244446b8a2707b601cc255874e944f04441ae864b0ea128961b281650aad288608c855686bb044411488d7112a0d7426984d5003119263b7881a8c8f0304173446f839e0b921aec9d514421ce41ae8911112a04cc5058a210e6d0d7651081110452088c23789bf0e52275c4ea864906ba191c39b46498c921cda1aec75106ba1c2a237c91111ae22542ad89d508de15b402b4a2194422752511c5a90b4e01ca510c1110446244444a838d143e285c02b4a1d8bbe1c2a50bc5790e6911d637c86f70de21ffc40f85050bf2149430c871c88df15ac2ad846b89be137400c411192222254088846f0e0a1c1c1b4846b08ea275c39489d5137e0e341c5855b142b15ac02b447588d60444237870706d20dac48888d7112a0f6c50b8a210ca511ae088846f0e0e0da41b5891111ae225450d89d707b60f64039846b143911be088891111ae225450a89d708de285c32b8a2306d20d9c15982b508ea0062511c8d7122228544eb846f142e194444a8a2088df28544eb81111222235c44a83db06ce0dac15982b5003211bc32a8a2193aa287e1c68a0a88df244444a846f143b27541c6838b00ad2856088891111ae225439489d5137e285423c8a1b06d20acc15a8018943727541c68a1a942b1954505838d0ada0da4384855a941f194432b824b0912015a088c1110262244444a8a15143904464888895141e04444ea8a1194161cda507c89511ae283c159835f003228444df8a1f0e52057c50cc75313ad28464888895022628545084a0f912a235c507891106c6057450c86510cae122423a8019143e044c23b805700e6092413481a4943f0474099873913a911d648888d708f211d44df80730e520f644eb4a1982ba244446b889504da01cc35584ad13ae286439489d5137e044c5054a1d93aa2864488889502620e2c02b84870e6a275250dc911112a1ca44ea89bf071611c402b4a199222235c44a86550ca617942f38019023204544df872913ae285e35686ab00e51dfe3bf877980961d863b08778942b282c4ea4a138cfe17ea3adc75b000928462f284790ca9283e2f285e700312836002804b0eb621443bb47c790b21f1a505c66d0cd6015a4fdc70713f5282638983b90e85281e38a85f8940b017c3af88530efd280e3bf805e9403108c20f864e93ff136426d801893fb034428f49fb83ca184a4fcc0b509e927de4ee861b13d5) (q (ReplayFast.packedGroup 6 0x1dfe3bf805e958b0a5c17347778eee012a3aec57f0b8d1d6e3ae875a957f110c2824aad89ae2ab255dc213042e15242a381070216119c2318a0c953729bc2f74a9789a2155a50bca8b14d619bc50b4a8b8e721cdc2bd8a56812f025c06b4a7b83ca0832535c39714f5299619082f694bb05fc2bb85c4949b189c5264a5b94a619c43378a1500ae0e5c39c4a538e6a1cdc1ca8a14949b18ac4a94a4b8c3a18ac4a74a158ada2852415c7751056210432085410e0529061e68752947b0e4c16b49ff8272125456c488b850a083a3f8c83d0fe121ee0f582fa90db0cdc38f476f8bbe183a3b5c8a30ede1daa3dec77510ae1d2a3b7c00110e61dbc1f847ad86021c7a3c9c5330e451dae45187ad10f61c3400088730f5a21ec3b587928edf14ec449476b8042007c195833d067e21fc4438877052e0b043de876b0f521dbc431c5390e39206e34c874e8edf008400e86190edd200e38983af0e891fce52885048fdb213c40147b190b21ffa3d6c00110e60cdc3c9ca3511251dc619b87208edf2b2c0fd476d866e1c8a3b2c5330e4117d613d81fe8b7f28e440a40018002228a171c39b07320b8a1fac4430bf10b8e337805680070a9c1be82d480030b8c060887f000202ec00183011496221c1fa887b062621dc01180210e3e2b1c55286190fda225c3b585cf0e1a296a1fac0bb05c6030443f80030602000452588870bea1dd4390881f00362acc52282a5079a22ac57c8893114e0e4c56282d50b7e065457942bb903e21643f5400385c6030400080bf14a621fc0018765112605a454e887b0046008400e87210e3a0ca430c8877057607fc3d787710fe6117c25a88a70ae2172a15dc6190042007c1fa827b0576227c3e0862f0ede225c40d870d14c9000e43f80030ecb297c4434003803a007c07887930ede1fc43d6887f00460084390871d0652186443b8a3d08b607ec0ff82730886000a171c0bb11160b8c449852f0eca22ac394888f0d7f135c56f42e391162a6c17143f186021c82171c88b149a222c00080bb07e2221c52f887f0eda22ac35f82e30046008400e84cf0a3e1c8438e84390676186443b8a5d03f51db6572887b14be21fc14b886d10ca007c00e8a2d0f6216ac2d6876f00e61e4c3e083cf01e22b8c0b48a408d7f2b9443d8a5f10fe0a5c38986bf15ad0fc605d800107e2222a3b2c86d10ca1664290871d0ea61d3c23a860702ae2a2a1f8c021003e00742678a2d0a3e15fc39084af0f621dbc3c987c101e2224c54388ab0eda0fc41d782bb0ec91ec638e8619099e147c21c8023003a1fc422d476d88721c744328abf0ed91e3620e84508edb1c7430c87210046008400f801d08b61fac3f687750ed6215c3de87450dce1bd438982c10ecb21fc18f887a8003149c05d888b14d60002170c11906d5000600088a281cb0e4c39c40cb8ee61ec2000c88b01ce1494000888715ca21ec52f887f052e032c1718abb0f521dac3de870d15c5032e29280bb01ce2b9443d8ad3052e2b7456b40019116039c0728525017621ac000886305c221fc4498a9711562b241d1814f07620ea406588830f1a0ab43b282ff0f02017c24b89ff10da219400d81ed03d61db2564c52515921d6444f871d0c5e27fa564c5250e420ca443b89ff0a4a1c74010801d0c3218bc44f827b08022b3c0ff47ab909e1eaa52cca69102927fe4498525153a0384432801b099e28b428f859708a2005420e84f509e215cc05c476d93fe01ca170c88b05c20e8c1d78ac885c302ec568871301ce149405d871d05c21d6444f8acd0ed90b8638980e70a4a02ec57d82e114b12bee38985250ed92b3e56787aa94d729ac4494a65804600845324a578cde2b62525c30100460074188831510f621dc52281e50e3e225c30c87151496110c52b882695f31c4438f8aa50c3218d444b889f08862bde3438af58b9e17e2579c73d049206f2525c619038a079444b84430d87173c2fe45f586021fac2fa887b062621dc563871e8beb20543f587a70046008400e8a45038a1c7c30c8ac710ee07e452588970c5e227c22f86c30be317c437585f49497008c00e8a4a958f1864011801d158d2af61e08abc95e30ab41eb836495df205c3d44aed8b562bae357874e94fb1d4453e875295370c0454d4ae984d201ca573c6250be51f7657087e086f71f741bd4abb8a4a008400e889314da1c8430c833b15752b96198872095c7008400f82c10e420cc443d4ae190aa1ef256fc58f0a392b7656888a30a4a1afe0118021003e28b42bf87210e3a0cc430c8acd10f6227c38682c10f761f043ba876f10ae206c3a2874b0d7e17d2569c0bb15a52b6e3f6881790aa205a56cc67100ad2b5e010801d0e421c74198833b0c3221ec43b829703f60b9456ac7c70f4d1e56409879495932b244554ad38e262b423b6c865145a133c390871d0afe147c30c84af0eda1d1455fc759114e227c449862f0ae2114420e84f08edb008400e885710ba1dd43b687a70f9607ec1728877052e0cd443d4a59945a1c8438e857f157e2962568ca9711552b3e42787e2959b18bc31a8acd112d2966010801f0f4e1eec52c4acd839e21da24fc745093e1d0a3ccc8530f3129665658877066a2962565c619004200740e781ff112e09ec317889e95931d4c2cc8892958f116c2218aa5112d2b16192871f00360e4c1528a4505aa) (ReplayFast.packedGroup 6 0x76225dc07b0975000e1988002809f020c02744c3807a1e3204bc039012d113e01e844e88a300f42284043806e010a260c083098911d604184c0851f020c26140b9804e02e2040c081051d0a36040828c85270204149418380fe060a0c4c07f0311010601b8040830b01fc0c24291807a11d206bc03901ad036601c80d881bb00e406e40db8072036a0f9c03b03e507be01d81ee81bf00e406f41c381020a42014c0290385061e03f818683e300ec0f84437805610da0e0c029038106f601481bc837f00a40df4a0f80fe283a5b4c48516d12e5e1568b7e972b215c3a1417b82f610625c9c6df094e1b925c8c4770bbe1a9c3274831907a20c23dfc84f0f7d20b642a882c825b04b42094b8f82be0d924ffc73713fe1ce2334c6670cd2015a3bec77d00bd2e3611f822c964b110c592425984b2095c1724b8b8b0613242824b898dbe123c37147b9852e1c64060830705d22c1c285475f8ebe00123b0c04b0ec21ee25c3c3830e6d2e1642b86c6970708ec1b141d18e2e07442ed85fa965f08a41b14a0f82a604b40c2481f965e207a33ac36b06c604c450746738ce6015433a4b818b9e1c3c34385fa96ff079417b4b7d8c522bfa5bdc3a912e92de65bc87130e3226f25bcc9770e22261a5bac9e10e2226ca5a0c1eb05fd2cc602980510ced2c6e26885670e722c4e54b8555049604c4515805695d31bbc37686e701822cc453e43e582c2059451643e387ca01b41f14adb877e2b262c6874494fb03042938508945325344e889d7131e09ec1d483fa813b0ab4385836306d20f5404e48698af615e402b48258aea15dc02b406180a601541ce404f891e1302026c04d009e018401c803b00ce01a443488bf148a2094545890387262d02412ca2900c2236c01c803b009e22fc52288c3080e22ec0e786250e2e1d4433e869911be175c2fd8825107a1f3416286d10e6e0e4c1c488cb118e210e1848513853e0e9417244078c6a2a3a030c915009a018453e42e390861c0a030c40704be1a8c026874f0b32245448180610dc2013c27d82e30e6614ac2894407922a013403985ad080d2a5656d845a94532454026869f1692290c31787510b5a144430a850f80762ba2027c915009a14ac0278a470a1e28a2523c6a312470f643a849158b562892141c2830d461b8a027c04f009a144e2678a8b004e00ac27a404f809a013c35086a30a1e01cc2d68753080f0584516404f809a1d3c3a885990b5616b402784070e3e1c74299851306520f8412f89038dbe1b8c33784c08a270ae41a083dd11ae01ca203c04d0ea21d3c2d585ad009e1664030840707ba01cc287c039007a2a52203c3e104be1b843998b6700c5101614c829712e5018e267852b09e5018636c84c1091a1cd2027c3cf072a0e5c203807310d2295c02b8735091a1b82026c04d009e020404189230e6a1ce432c836d16ea240c5bc874f0ea22c4c37189150c3218d447b806111f60e74386829916362dcc18288fe80c3248c39c806300c222cc523840507c21c6c289850f054a0bec564870a96eb248c39c836d0e6a19641c18389120e23ec5ba8b798da20b125bac70d010602043a88b130dc60f5c48a86190c6a23fc47b829706062dca514c07314522dd25bbc3df16eb16b43a94b7383662dac51b4b7182c2148a5b7c015002e2d0a5b6c5cf0ba22762581c1310ab52b1e38c8ac716061ffa3bec8510ef92dae53782bc96d3107c23e45bf8bf216fc2f64b67804e04ec52b4b658e062c0c2824b618a6a2752171c7350e720b8c2678b6114ae2d8e013802b09ed2d86267813b073613cc295896c85c72234171896096bf0a6415e4b5d87ae0bfa5a3c715168d2d6e5a2850496b30a5c3234b5784f61b3a5aac2ad0e15206642788188f23213c3c8464d8c9a15723f7c84f0fdd1f463f487d096a71c9c3a14b518c9a0daa5a7c6a50e9d2d36152870a969706cc1604b498d3e1d3a5a3c5050bf22d16235880496870adc3854b4187120f82491c9230ae2244259fcb0b0e8120ee41e883a967b0a9c3854b3b899e146a59cc3a90e852cde32d8b28966b1a1c22187f38fe61d02599c0c106161ffc1d78b31960e0b9a523c08100fe0cc45234b298ba217ba3c0c78100bd2c6e040807f079a0c9420b406592462c6c03280610ace15c42d84b1b96362ca449146c58d8a215e42b8b2f90b220d2596c2a706c92cae05a81029653019403085670ae216d2593c67f164b175c2fc4b238c721c72590c29705792c7e1b686590e6d2c761d18750962f028458b4b1b8b32244258cc3a30cfa1d421a1c343016a0d1258bc42f09e928de38681b3146d2c5629987709627020c040862f0dc52bee3938afa9623073c2fd4a8d839e1c0c2fd8a8d10852c3e3ac83af10062c36172885d0f97213c3e54b0b90ba208e4278822961303441918100960f201c40987ce960b004c00a85e89607200442a88428fff1c643ff4b0184f607f204ec09d02391ffe06085068eeb1c6406087750ffe141a202c721080a018c0308389153a0f8257fc27b0d8d2bf654882e695f71a043a04af994b217ba579c57f0cfa1d3a571c32905f52b7e0f5861695bb158c39c47e788fa15723b9c7730fcd2b6634785f895af0a7c1734ad3863e0a9416a4ad18d1e17ea567c57f0aa92b361d282e6959718bc38f4ac9833e07c2563c72f053e1c0a3afc8530ebd))) (q (q (ReplayFast.packedGroup 6 0x7fa12bc5d113c90946128825703ed2fbe1d489a897db1f04324862b0bdd2fae4448a5714162d8a5f4c68713452d8e4d28681134d0dd62e889b4835f0dd40d78b5e8f330db45b143518022003401d410d8f321ecc10d8351011204325f3c1b30be12d8e0d98b5e919f0e5c5358a2b0926156c46784f696271ce45898734963712ac5b44b038ace1ce439a824b09a22d8c58d8b030276015c515855b119f02444674b03849613442b38b6309ee124c21b8057083e2c0a5f2c5db06b92ed64e6868713a12ece53782c086ef14cc5d1427d8f7e1eac5af837706ea09f2514cbb5175227544df896513a60a644a68911112a275c1a3852b0e420b141808bb3139e2ec44d083a910b20dbc55087bb15c21f5453487e1069e0d343a18a290a86084433e86650f0a17343284bb38c320c042958299129a06cc4eb84cf0ba22c5c3e487e110b62ecc4d0832512f6230c1dc82e70afe2f8e05d8a2c9767275c1a383a906de1d0c514868f1765241e4448907134a1cdc39c857b14152f8648988d90efd2c5e40b8ae10be62c5c1604bdf81a214720e4c1cd03920d725eec4b50dc12f6e29684f097b325545e389ea97af09ec1fd4bd581a20be25e9c1cf11c52f4600f802105812aee4f5868113c9203e3ec880f15760d325e7c7670f1d2f36528874097971dcc4304bc988862d1a5e3c27b061e0fea5e2c3b905cd2f0e171885b0e812f06258844e976b2ed44f889b912da2e6c5d48bc1138e27cc14c84c905c6216c3a283a91352247c4528bbd15f6285c4f54bc197362ea44f98955154226a42e88bbd914a247c5d889e4976b2e6c5da89b084fb07ec13e81fe976b2ed44df47618ece1e2213ec24f0ec209f25dacbb513aa259429284c917522ef25dfc721064a0cac4974bbd8532275c44a8911129a2a844d08bb1139e1744171885b0e822bec34789d1148627325dac4c917522ed211bc1b106e209dc1098236977714e45dcc32b0e4128360858a0c976f14e45d14bb593ae275444a8911129a2594550829913422ec44e785d105c62d9442d8afb13a22ed4461897a976b0c9438f8443176718bc4e64bb1974e15ec2bc8a0b14d61cda486c90d0022003400787fa975f1f441724bad85320b8a11bc65f046d2eae195871e97531cac39889ca974f1cd439c839714152e9615781f097470cf43904ba185c6216a5cfca2b085a124c248873495430ea442c8aa10e8921661b78858973b1cac394898c9737275c4df85831361236e14f82e49197236c465421f843e194a5ccc4f5083a147a5c0c5ab0b5a004233ac2290ce92dee05b839105ad2dce060850a968305640c24af784ce09ac0d241e983d2185a568c071095623be32b8853045523ae25784ab0859239e01e80390a3d03760b180dc91c7175c3878ad091bf0ea41dc897491b71d144618b7a91af230c4c08afb12fd234e33f8640919f057c08d48cb9312200c4b948c78ba217b2461c71307721d122d9c5e705521c2a2d7c5b300de16ba45fc06b00ce16da45dc4d30bca1c2a45bc16301b122ce2f0860e8aa315444e748b185521c2c0cc82d480fb0b5c16e82a90379010e03e8042915b22a44a1830b124d22a618a83091255227649880c112f1226627a813d09e1223615584d50e15153603285650a99221606982f890eb107c21a887490e3004c155887090fb00f401d861690eb193c429867a8a9b15342b4885300ad21c6057886f85b20b5c433c24703792196268847908e2153421b84f090b30a6418781b3057921561d2830907f5214e327823f0cad214630f8b40909f186c57b401991420062426c88d10a5212e444885090932204427484791522132422c895109521064528848907b22b44234833913a2112409c87d1081204643a883c901b2264419480b90f2204a403c88510211fee448880c80e721c4405403790de201a012c025006d00b6433802c8037006c3fd4043804a010a020c025008100460088072801f003c039400d801a01ca00cc8e30031214e467801890a3232c00c484f91860062426c8eb0031212e46b80189093239c00c484791de0062422c8df0031210645f8018907b22dc00c483391b60062409c8bb003120464638018901b234c00c480b91660062403c8b1003101a6034801880cf019c00c403d807a006201dc03b003100de01b8018805b00b400c47fb90ca0062035c06b003100e601c8018800b2044002405f9066017a025c83300951d9e41987668ec721343b147b390a61eca3c5c8510f151e6e427879a85c7215417147f990aa20323ebc8550fad1e1642c87848fd3216440547db8fd21f6a3cbc7e90f2d0236409808c8fef204c403477b907a1dea11bc83d046d1c0e42587028f6f2124381479b908a1c0a3c2c8410e051e0e423870289431fec250477b8ff212823b4c7f7094108de3db823682a31e6c0a8408d8f0a023202fc78300bd012e3bd804a800b1da400247678ece00123b1c7630009288e2f38a2295771cbc55d40e3860e038a599c71916652c3e3898b0e96831c345b945bf8b9e16fa502c0311409074e01981d293ff01fc4ff4adb8e262b6a53ec71914f92bde3878af6946f186c5c04a09855e2d023c6c61f146d032601880c884fb01e413e417180ee05c20b7c07702dd029e00f80a68153007c05444c58e562822063c031018d075e01981d683ab00cc0ea41d98066) (ReplayFast.packedGroup 6 0x49c52f894310f223dc45289510afe02ec0d789490a3a131c0c941af8afe160c060894b124e158c0c085c4821b14d41f88953021a251c1b783a90e560a643a288610ee621743df82bf07fa02840b4814d8ae213e42e585c5094a122c147410d8a6a21e447b88a512a22bec42e88190532297c4a183b9021a252453686190299064e2e8879a829b15c42678c3f09e1043652f894310f223dc452895115f621743e5810d024f0fc4173410d94be250c0608ba3124d009e03f872b053228a413e8027021a23a449089ed13560ea41b7830f0299043629a81930afe0d1c440810d07e2049c57087e104a62674079c571189e28b40d780f30b89094e1d48bd6835f15c46278a2d0b8a023c09a80b8824f043414c8859133a2d2c627410d8e560a642c6858b0b06267c468890b07520dbc1878bd70fc61f843ef87bf0fae29a45af82bf035e0d3c1dd87430352049c50186810219064e29a89a7061e0dbc1d4891911c215fc3958299068e22044e285870b1221643dd8ae10faa29a43f0834d069e1d0c1fd854304a609dc3c28a030c7e064c5e848818ac6171439a8739026e140e125839c804f009c4f685350366140c4dd857f0e560a6452f8721130a0c041dc888105822b842678a88910302842678b3b1057018c27a856f0f33107421b45038b0627242c5858d0a6a229c49088e90e560a6452f898507720c1428187bb0f8e29a417383bb120d140e0d9829905820284076c4d10ac213ca013c8890a6a1cac14c8a5f0a060c1414c8a5f01da009c42e88190f7e1e64015c629166d009e14c8a5f0e56140c1dc80ed005615fc26286810f321eec3e382e70176009c4528a2d13691e660158c53004e2292281c02b0afe220445088a50c5225fc34085d10cb62cdc415881481db00ac2bf872b0532160c45083b901da246c42e87bf0f960b9c281879b0ba21e64448491b8772160c2c5858d0e560a641dd84c50d0206cc314889106da2d7c3e087bb15621f1c5f88c4905ce241e501850301862ffc3c2489191222b744e14891914a1ce42b18890914300ac44089790ac6294c39c85c1091e29aa444c5351142246c45289e314be260418281b30ba2297c4c083b90e560a641a388890f762b843c284c7187a2a244db488996be0db4623427d80fe28a413e888913da2e644d548898a6a29745cc88890e560d1c01581b30c52241c5df88cb12ea217418288190f7e2cdc5af89a506da28442bb8738920f29745cc862903661cac1a3831317d6217440c87bf166e2d7c1b6890697d71d0457d802b0ae2241c39a806117d604dc5f7c5c50b9612941474b99861e30ea52ec72b1542269a13ec07f145209f452e853503661cac14c8a5f130a0ee418288c310ba1efc3e582c105ce1c8405080bb067a24f406089bb099e018c27a8b990ade10da52eca4d17de297442e88190f7e1f2c29a8bef0532312c59b8c5394be25fc4da81b3060a0b040508c4e9897312c59bc1b3166d312e52f829912fe0ee418282e70e42030419e893694bb1cac52e4bef97b2235c4524bd98a6a009a46bc535005509f61f6872b13da227c48c891b114222944f18bd9136e29b41bb852f0c3224e43908313007e0c9446b885d103206cc2e8827d086617ca5ecc8a1123622944f1872b05320d1c61e85d105c6216c52ecac311ad01fe03f8954914b2e9c2bb8c4a80ff01fc5f7872b05322f620a6c14d17ad01fe4f589f114520d1c03f857f114a29744dc44b5896a1722628c6490f0529762b88529099e29742e285c1189e13c40c080b90916005421b48a5923e22942c188cf138d31260178033036607ea57cc07b00f21b321ddc72b07761a343a1408383662fc203fc62d03662ef457d85d10cb62be2032c8190bdd00ae0328c48804f009c015857109f1019603f808300ca172a627c571189b133c2794b09830214c45844c4b974e28441ca8824989301fc04185c8988f15c439c4c458bae0b8a621c5630b1e1712620c4b50b9530fe21785d10cb617b261ec8a11236132446789c497b330f45ec89ea987b2fbc4f589a918771cac1d48bd717961d125f7c30f13512f665f788e5123a26a45ec836f029b1f8c3f087df0f7e1f5c53481af16be0d3c0a6834c97af0dbc5eb4bd993520dbc5ec4c398bf21bf42824c378c5e1c8a61ac1cf11b530ce20f8c31890a10da617cc0d09ed30b629684f2982330440b7414d893e1d0c0d4814d04a6280c3408bd0985712142ad4c29899e13445cd4bc787520dbc5e34c278b9e1e6a612c3a90e89308e0318c0d152d304e60985549843137c158870a969702845a54c1f895e16d260ec2af1837179c3854c198bbe13442b3870b0aaa0ac4157847910f9305e01f845a982b30342ad4c1382be156a608c05f0f3d303e0f68616981b04bc04880b897a31ecc10d4bc5853e2f1247dc8fb001a0044007881295fb133c27a4ae78b9e2b9a43fc00f10151dae007884081db1dac5e88afd10fd007e34789dc803b007c00e800101d9302e4648bb7116930263e1879501d9301e2358782919f159c39a873909a2233c5894c058bbe185a601c96b0d0e259a600c9690d0225aa5c9cb9308e92ffe2ea85d30ebd28a6514834717fb27544888b0297f7274434089ce95131f2442d82e70e8a02ec5444bf9935a0e944c34bf78f0a20542f74bf58a662ee25f9c1eb089a0d425f8c07500f2)) (q (ReplayFast.packedGroup 6 0x199439a4d118992160c55f4bd184ea2f425d2c2f9174a0bf2687c4dd0e15163605f858d0a0d288626f8a208beb18b401f83150be9191e1d78646923f11e42aa48d791ae247a686c6210bae33a2214c42908a1342e08c83689a131c1c19082f89a0f04642ad4d0596161d0a681c423086d34062118cce99ff0b8c3e48646974313245d08cac99fb134438540df8206040404780de99f702d42794cf9872e282a54dc62b03662a6c42c4cf78c6a2a0267ac389054e0d8a679c65b0c8128065008c3099e321843b983fa993f0bec64f82f899df08a432a4ced854e0b541c3c385070e015a675c2b3056a212261cc63314e1072651c87b11872141428586930dfa132c26681c8987328e43d88c3899d3149c5e44ce7899e14ac2784ce5892a04fc02b4ce399c215dc4128a5707161cda670c7390e6a0e3452b4cdf94160e6c39c4cdd83c6184266dcacb12f9336635883cf0ea123fe47f800f001a00444244cd78556177c154887d054a0a9c2528489084a183c30b81ef004718c433d4021804600842f845eb8bd621922ddc4d10b762a5a479c099116d2046479800f002200344084cd5852e0c0c1724cd1827602e2432c6eb10c9332e33f8968986b26cc4c5871718692f4613c877e800f001c5e84beb800e2faa61ec00718790fc600383f09423001c5084bb1800e2ec20a6c00702992c4e0038b1297e7001c5f94351800e0d42467c007119d30660038c18974f001c5d34675800e19d2034c00700d122fe00388be8a9b001c2a64067800e019a01cc007007101ae003806a8077001c01d48e7800e239a01ec007007921f6003887c90d3001c4344825800e2092334c0070cd12a2e0038a8a94af001c52b4a17800e285a535c00714d5296e0038a5a942b001c50a4057800e015a505c0071415287e0038a1e999304fc0998366908b33444228cc90e12210429c8ccf0e7213dc09d8cca99a710dc27b4cd1908a332438484f1199f124c21b4ccd8e52160c3a04ccb859202e2664c735108b15c44224cc5800e1c246624357847a0d5a663c2430385331629588e6997b04c408d4cb98ae21cd2144c23b045503ee0038cbc80e701cc144839301ca1cdc6448245092a19da039c3930e72001c1c98cb9083201cc6628a110512019c39b84950cee092416e80fb0ae20612662c393198632e420c4cc3872604e439c4cc1826a105265fc13903090a261448cb9866221024ffc13302390a26039839313fe0a2c1448cb90e6d03ee07d8ae5108132e60038a57197201f24ffc007072627fc20c4cbd8cfa1a1c43e880c99770b5c16d8335037932e609e87389913001c336807314160e6c39c88251089229600388a484a3073412885fa98db001c01d8039052a0a5c14c884916ba201a003c00719112f662ef86a918d922560ad80d8800f001c5ec8894996f1b4c2e34cb588a2148a659c0d505fd32be2648cae996310c42e985f2995f160c2834cad8e52160c3a24cab8886312a31fc6330c7d32a60f28b7f1946081a653c5550966193a652c6ab0b4e1d5a651c25f038532860c185c8993f09a40f84c9d879a1d4212ac255049e0fea64dc59d0e9d32661c482da95fb14b457e4c97844e0daa64ac26d07d1002e11383d906d500261168368800f002c00480071081324e38c829706060eb406282e69923162c21f8504991f1a045a94c8d82aa037a645c6330e4532260058009000e211a643c1ef0c2d32162b38c8389a213da640c7d105d131fe19e8a3498fb110c53e491b8c52246a63dc3d10ea531e61c982da98ef09840404c758d16162c3a44c73880204a41fd435786ae08aa12cc27504b21b1a086c58b021931c62c9875298df07841e482fc98db089c3284c6b875e0b9259cc72b167131a60b2815f06cd319e2ce8a2498cb14bc5724c638ba617543ad4c61867e1c8262fc5990e9d302660482c090ab09ec42a4a078886175c5034b0f8e522c3a62ec7190c8d316e08180ff02aa061a62cc6a50ea1315e2218b6498ab113c30b4c53878e1d4a0e4c5fd017e07222ddc4ab0ab506260c481830b76055c3a94abf8e2a2afa503c67f140d31362948c4c965306d45944c51816a0b5a33cc05300a219e2625c7150a1230fe5a285fc87e7073c06087150886189401f8a7d100a202455887970fa207f407783f305d51116222844706b930f61cc839b00ad2fae1c5838d17d530ee3e8870297d721a402b8bd789261cd25e8cb030ace1ce439a838b071a124c02b4b4b86ca08f41b54b37965a0da41328b8c94bb18a42e886810bda294e5be8a13902e20da48dc70d0ba2314459b48658dfe0af2206c4d101da1584606855710ca156a0a6c5710e6a1ce4125814d00ae123c2e085cb081a241e0ac8182829b04dc09d814c91ef0f5c1b148ef98a217b2450c911001e003442248918baa0a6c3cd4889863e0bda440c5ab0d5e1d5a43cc15b01ad1fce2f085e310651f7e265843b0a1118fe0f283290415161e051829d057d150e2eb8a12894b1c1c47743f1801e004401c43bb8a3e12bc261427d8a4e26e2129c2c114de2b9a0d7c08f0171049e2b8856113910436345843f0fe503ce07787971011029e121808080ff042c08380a6804f28a403f802712ae254c08685350afe0d1c09388811296160c0798948832709d41fd412790f223dc3958299114a297c4a889430d020ee43a1885d0f96) (ReplayFast.packedGroup 6 0x37ae22683cb079237aa6f9c44b0c2d37c61e083649bdf034c6ef4ded88c2151a41ec00d002220f26f5c00f1bc937a635486a707e11b7637186dd048a0a321b3c5ad01aa0f7c0368a090c1a0d9c29184db00cd379e152831b16fd3796225844d001a00f26f1c13703053786008800d001e2132106c2a506360e420e1c20d041609040e14ddf8bc6178401c4ddd848202026edc4a3089d332629b8d9f09e52e060f68a0f87ba0bda20ac6af0d620fc21b3cb8109b2148a12dc49504b610542088139067a015c11f836706c6283c0a982b50ac6047212dc495048a015c0998cc906ca096c15980810cca08b26ecc33b0822104c142813900ad375e52387510d420fc21c8c1e505f50e3e1c8838f00ad375624980569ba7134454b8555022611c402b4dd18c7221b26e7c3fb0fba0af26e6c52b1675241e2e589070b81372e397872d131937065458dc11b931cdc39a8dc78af230f259fc23d045d238e3478b3f11c537160db82d49b871ce439a8dc18cde30f2557c8590e1a173c5574bc18c222f043094dbf8e1206e41cc82da9b7b1ac43a84dbb86d2057408e43818e1202dc16d437f87020dfc02b4db9871a0e2c02b4db7871621a21a1c2d506860b6a6dac3c105ed36ce18482a1038e31aa6d8c11d00ae05741c58cf984420d8a46bc8d719f1339646b8ce499db235c6764ce391ae338a670c8d719c1229646b88a4800f235c0034beb91ae2faa61ec8d71879284646b8a109763235c5d8414d91ae0532589c8d716252c0e46b8b0297e7235c5f948cf91ae233a5d3c8d7174d19d646b8674801f235c007400d91ae0032008c8d700212e0646b8b8090d3235c434482591ae2092334c8d70cd12d9e46b8b669517235c5454a5791ae295a50bc8d7142d29ae46b8a6a94b7235c52d4a1591ae2852020c8d700810a4646b829080af235c02b4a0b91ae282a50fc8d7143d27fe1b4836302ba27fa6d7c9c9195a27d26d6c8d706a20034008800f007a18526d5c8d70ad2159402b4da9816a04dc09c8c510e1213ca6d3c32717a9369646b8c3d0e6e092416d476b91ae00443b54da38ea2352417f4d658926125427b4d4b93de0ebc4d340dd8a320372246c5c50b921234147438791ae0e1a5c7c24b04920b72533c8d71416194243fc8d7002221fa51cc8d705f6184c6a58610893b12b426b855d14ce15540998d6487df0dec267851c86f7023c06b425182ca2e3a0a7c305039e1c5c30f85cf0e1a06cc2f98815103a28e43e380cb0f8a346c2fe82e505d209440fb82bd058212740a7823507de04ac3be837a9b431c1c30988b304d709ac0f74a858a5e2a126cfc8d70ade15cc02b4d9d8562004c522831f011e21ba6cdc5650ab536663ac83af0e91365e4fa8d958e5227226c9c8d7001a0044644422b8caa193c133822a9b23193c32985e704ca08aa6c7c9950e6227126c6c8d70ad615b461e8a1099bf235c66f87349b17073c31285fc940f110c2938715140e2d142854d898952109423d4d8781a60bfa409c2b50566204a6c2c01501b1360e35887569acb056c6b24d81826a060a6bfc68f12d135f65348cac9af70f441e788fa9af30a3c2e04d778a5e146a6bac3b91ae70b8c42d874a9ae30c9417b4d6f92ba0a7c4ad4d6d890e11f2566c303159935ae0d989449ad30c0c18789429acf15742aa81330235359604a811a9ac7235c3a98d4b0e9d0fc646b800d07e1332e4b58ccb12cd358630f861b12a5301e3968b27980e2c9a6afc1e105ed35760b18d489ab70f746aa4d598b56355e355874e9aab1ab43a84d5384da1ada6a8caaf10b1353e46b800f002200344234d4d84be08326a5c1610521352613583509a8f035428e435191ae0d42013c1f5004d2a863868aa087e7149c1f94a5d8cb6297268ac73f1a29191e185864696b30c1c5ac4b298cbe2ca2015c70d00552b663878ad8910b0ac444246b591ae04bc02b46b38d6601c435a4b178e1a2c5a013c73f004d2a863958aa087e70c241f94445806a111252ec75914b9345615c80269a1b19fc68646478e22191a43ac42310e92f8644b8be099e71744679458d8e221632612c72b184931ae3898c6a96b31c645ac4c758e2231d2648c71119212246386889096531c345944ad189662b425b9c71916e52b662eb8ad8940f18845034cad8e2232b2657c711195d07a62f181e891871cac46148598e1a2162677c5e719dd30163528c0498df0c846374c4f8a52313a47bc2ad11ed0d5e2548d14834306841ab4289832e0a2243cc09510f11fce2ef87f29a8b235c007800d00222032425c8d7001e0034008884a912b025444a4d4391ae0034008800f10f935064aa81e513b9143e46b850e86a3003c1a84d3f87061ce2590c303164134f6159870a9a77133c3854d39807e0c540ff4d37802602e269ac0b506660b62699c3af19a92a0e0e28a829a6332044144d2f832e06f2696c3890e75299e26b8a669a57077417b4ad7874a2b5a694c3c70ea1349e14b82e8831b17540c685ee94cb0f345324d2589f213cc26984369a470ba456a81fa9a4313cc68fcbb715ca02e268ec01501711e8652f837701ad07663d081d89a37173c2fd4d1980520692444c2a5111124460ca81bc91af235c48846638cc61dda68bc3090e260ebc2e7861f039e17ec414846b0fa2217c63586fb0e852e563408b9516f9345621284509a27)))) (q (q (q (ReplayFast.packedGroup 6 0x253c4d1885912cd3b46152831f1cd61c2c0cc886e9d9f268c1d2897c88d311a47084ad988722b62766c6871671210e0e7884297d31cac6128be90e813b2e17b80f505fd3b2629b8cfa9d8f0d441f882fc9d8b1474228c4af08a13b0e4ca8d1512d53b064c98d1512d13afe04a803897f32fe44cd4ebd875e2622653c477194d2fa65f489a69d770a9418d82d49d73352417e4eb787ea273275ac9b30ffe24d2096c13102593ace4c58977133a0e9461a4cc182763302758c7cb0fb13abe14f89829d5b30cc6b74eab811e00e2754c32d05b13a9e32782670ca91aee03686ba9d4b06ec16a4ea385021042725ce4b12d9395e72b8e051d2a13ca750c70d12d93a7e4c483af12e53a7628f808f11cd3a6e5858b389d33147c38580d30bce00e26b7c5551d2a156a202c4051add3a5e38482ff05ee0c744794e9582be388a646cb0b0e9521c60818871191a03fa749cc33086e12442aa4e9193320ea44d54e8f836625ba746c5670e693a2e2d48d4e9d13003408d4e879d0e1a1c34089d89d0f276c34789e29d0313446e68e810a3d39f61538e7c9d0b099412f824c80130f4c15680089d07088c32a4e818b420fc273fc70b056a0acc4734e7d856606fa1aac2a706a939ee71689f486bf13741af4e798e1616cc155806686bf005423c835e9cef275c4e8875913410fae03783ea9ceb0c6c7354e7384da1d3a204c4090b9139c618e8e6a9c7b05840ae80670562027a115c22b1b231584615c56713a91ef61c782d688d3159c4f843eb80e20faa1afc35f0ab90d863de881486bf04cc0ae811a86ab0e1c16d422b845613441af873b07160e341aa8c2b00ad0d7e11584691b220d7c71e8c3306c212cc6a74d9184560d7c1368c3306c111a671e822b06be11a41db8a21152e01a403583550e76353a1b0c64f0ca61c141b0855a9403057403384df0aad08ae738835f1c7a395c1158015001a12cc500422b88d20d7c71e84d11866156c08d805300a2340c1154a019402364421b4e7186be09b45008e709b2301546c84e7184da087c6c84b6994422da42aa4d0789be341a736ce3713e5399e35c8d429cc339844cc4e63933227d4730cd1512dd30066008970986b25dc61a89489c9b27444e689cf12f6393c4a64873932e25b414c834e803b00744394e4785320dbc1a74e3593ea1c3c4ef48bf80e20f821afc46909a238f47308e0502320d541af873b16d2155471a83c3078e398c7338e47117d38d62688e6108d2381408c8b690aaa0d5439d835f1c7a39b471a8e4d07d139be347874a9c6b0f6471a4e6d87a60f5c73384d113e21c2c21188bf0a56239a5b4cb69083e01aa730c7351c7a134473089d49cd70a9416c4d6b9ad62572734c9f50e2226ea6bfcd7f12cd399e2c88d4e9ccb1c344b74e638b42353a730c9f10a6a13cc7118e049cbf0ca43904e5d96d2155272dc41d089d39664f3868f13bd395e2688e5598661552729c8e7117d321e3198c869ca3003400c4e359c6a353a727c1cf0a85393672380689c97260c18189a89c8f108c3854e358b4e155426e84df00d538ce719872b0e4e264a719c99b0e5e27a270ece1d13e538c64ee870f13e5388e0488e229c3b1c444dc4e0f90ba2064718439f80a601541cf446988d238f40078e351c6611a471e800f07b238141aa873b09a22da42aa857f05660d1c1e983c304be09b400b83a3085e383c5138e1d1c8e3914724c9f513da1d644d54e479c4e2db470f8619029e18d44fa89e713da25bc3a2865b0e1a2962713ce27130e1c5c4f04e1d944e005c7228e1d0c713916370848b086d383e7198e0f1c0938ce2348e3d1c66003a720c9e713be26ec4f6893d1c822612721c9eb13ba27944c189b9127639060608a069c7f14442274e3d82ca057454b4e3b8a6a16da71cc70d0be538de38989829c6738cc71ac5e71c5138ce03680170026381408d8053086d38c62f68e2f93ce196c4f64e2d8e562662715cbb50e8538a613682650ca1387e70f89f49c4f1c3c389897c9c4b0f7c1ee800e9c4704bc08d446980de11a400b8013086e014c08d85ba833b185c0ce870a9c43175c2fd4e1393721c544ee4b759c262dd44de4e1f8e4e279a00fc01f13c911a62dd83550e7611a42c889d49c3b0cd46e24e1b866a0b52234c4d1002e15542348436829f23a449089df12ae26144b78297029d38664f789db11c6278a70bc44313b538560f981a496eb1c3c5ba4e138e2a2dd252cca590bd9384639a89f09c1f0d5439d89f09c1b34b44f8480d901a1c6438b89b2901b25dc38a897c8fe7260c38c89b881f703ec34386810fe620323b5c00d0ed5382e0b0815b06d5247e0d9830f03f50ede26e891e876b0ed41db8a02907b003c41e4e09891612442e54b278bae2c9a1e4c2810792105a703c3990ce21cda64cc2a71931381626885bb16d2156a701c6a50ead2bf638582a9055600f2296c52d15fa02d4279849110d230f4700c1bb05b92bf605a8afc941b041c5064a538056196c529425182be0ab41b58251047a08b26efc5ad0b5638040f68ddf0e0e0abc6fa86169bbf07b417f8ddf0a3207a2700c2b1001a07b46c34a9f81a214c42908a9f0e9e0f7c1484dff8d461d426fec041040d37ee1ee83df002137e627a8899017137de0f082fc9beb112c01e4df381aa10526efccb305fe361c20a8ddf1be600e2659c3df1965) (ReplayFast.packedGroup 6 0x39f64ee84851cf93a362218e239086192c6c5415382a6388a6e9c4771ba51b6636c8e8d1e25329e3348ca69cfb210c4c14dd78e5e3baa618c2ad1861244e73e891298630f5c6eb8da28a9f153c6184f178cfa1a8c6a2841f1bc13c5603780710d420f843aa47e79d1200443f34f138e9e1b4636887349e23135c2d18f091a421d4c3518f0b19693c3e1ee87509e1b0f7c6a74f0b8b4632f60b0815d197a1572675c3d90cea01a2326c705023219346754f098b461d3a783c0cd0071093e235883b0d12346c12786c682df051c0b74f059a7e233a641c56709a21ce439a8389187a124c2448d6f19051b6636c86368adb282c2b68f03943e1ce2780cc0d1c093bfe2b58db90e6d3bf608c806a975b1cac5d64efb83ba081a77cc47900d13bde4168cf29b1b363466f4dd390a6374a77acb8f1b553bce11481a49d9b179c0d24e5793da26ac766899895bb04d409b82d68db31b644f94a5b96ce1cd2370c2b306d11b6671889dd13e21b6452d857f0c32274c4d485630b1e26e477989970e560ea468986e113c91b6656e89f113a6158c39a86d91cae295a779c56319c13bc62f98a6f16412b764f88add13a53bb613283649dd70a643c24ee38fa20baa10ec21d06c53b262b38a8b1a261cd452b8b670262381464148a180222282753c32d0376081a589c56709a22c4a748c4d109e13a362b189d29d03263c14c89649a570abc6954e7d80f601d4484844308b90e161c281bb054e0b52734c3390302106272bc1370b8d395661e87388ceb179c15986749c8b1a4c22385f89ba736ac6e94e3b80ee01e4200487f801a21fa70acc3d0e7507360e686951a3534be01a80330bf9052e11d8d2e81170a7c7238acd0296022c0e94e119062217a4fcc4d113f136466c88dab185d383e07080c89bfb13442b08ec89b3327b44ef898513561a1c6cc4df1855a37c21adc35b13e536466d58a969a43169c5124d1f888626ea685c5630e6933e61ea83d3001d2f4e0e78bd3052e192c6354ceb856a342a660c2ad19d532f61ab8522996b00441f88cb4994f11dc34d864e98e313c427b80b50a7930c65a58daa97071a3c5a34b2589ba004408b855c8db7237c5fc46b3929226cc4da8977039e3882242c9dd0e2e260a20fc5cf07e90d6611e865483b727d44ab899912de39a401340b99b2202e2089c26704c6185a05cc0b9002a137420f842303b6044c2aa422b8a6a17120edc73b0ab6304c38583591979044e08980b9083e108c0ed822b1c2109be19882d48457275426e85351cad053e2958e808227275405c841f09ba156c089814f1c2208ac638826f090a3922137c0b909ba107c60985910022108c0ed822b1c2231c42ad8113029e15fc137455396ea3b9a13fc553118e25a2137c423083a10bc30c843500ae1b6c319827f0d6609bc1c38e0e8db7087431c870b06b239f4126826104ba185a2a9c8c717ce2542242c0150a6a34820a7c73513aa1cd405c841f084616542c880111d4e08ac708858f0afe053c6388e1f0c5e2dd426e80150c3214d427985530b961b6c24289f513ce277c4dd8e910dc31a3c6468b248aa7137400a84f30e4204d468f80f9030512166608d1e829f02e470884dd068e18bc31a8423085e1c2c5aa82a7029d11a62e889e6881727cc4f5875913510d6e746898284df0874771824c844b2694401897e83b713746098ca71d4e004205cc4d11caa11a4137873509a22e0c11585531636341c2ad8c13022602e42d387511a92211c1598a27001e089452383630e1606646fe40b988d213441ad87350aa62c6c6098d070456211c1598a27017239244ea86b30b22003c11286390502076a05cc46909a209bc2178b830e6a154c58d8d07108e0acc513855b0226304c1a3822b0c6a10dc02a848b005212141b183a1017201c42598cf90dc2067c2058e14890b0d1c776435b89a23a4c39a8469090a13446188b1b0ab60d640898c1304de2e0c7758a2706b6169c007870b0332067c5238dfd886e18e402a83a1176e0a0419d8dfc86b711a4268848518622c6c2ad835917063bac513857f085e18641ad8e0f9cca387c5b689f51d0e383c71a874086b730c411584691706134413784851dd62c6c2ad835b06b2044c6098d07068e10bc31a862f086e01541d08029017201c42598e45081633e40cf8e1585ee053a67ccb551c2902e65db80b909e6018c71d448598621344234822b0e763bc45b48485056633e2778ceeb05660d8c0d1c1a30e153bae58d8eea9ddb068c5aa814e986313447768c310aa93bb639a8553845611a42a98eec9ddf1a643a84eed98663bae68388468aa733bc2a98e0c96a31c1c2a98b50965f0acc5974e0d85663832774c5e7108d09be23489f117d61cea0edc1db04dd3b9e7438740890b15542ab84850226015a5c2cafb0d022e12772c4af0966185a69ec5e31a793b8e101826e9d1f3a3c4ab4ee1852e246a76fc9ed0d0227d276ecd4b13013836114836a970711a411582a71c1a12442778dab070e2e0c1aa4e0d88d234b44ea8e0d0a6a03b405780b70456134476484691a5a30cc21b8e931826122c2c88847054e003c112836306fa241a746c3af1351383670684699d1a11a44ea4edb8e26261276cc4d11ade13ca756c9df13da255c4d589850d0e345a234c4690a6a03b42b084d11d593b5e19d87209dab2504588895a9da7)) (q (ReplayFast.packedGroup 6 0xa443084fa38e4e3e8a7d2c6810e4e196c2e88fa38c8238445a94fa1807600f43094f9f954a096a770c9ed130a255c770896e9f130ebc7c44f9d97f6275a7cdc3af16193e66336873a9f2f0ca45cb4f958c2635243074f93895a12a430744b18c2212c43094a35866e28d27a8c3db07b2353a6afcd5f07e23d42392c6350e49357e1948d5e9f23055c2e44f8f87121ce27c6c5d70c853e2e3118afe9f1339244fa89ed1356255c5ca89e69f0f25d43ac898085c30ad41704bd391f621fc42580111a8a2f4c47f4239851a08e4121836297a72f4c41945b98b721c727c2c53b0e393a8e19d8ea281bf0cf40c080de9f0714ec591cc6116453e064db875913393d4615683291ea2143c17c4b218f762c827bfc041041d395e22181cf1cad3df64dd89df127a255c1f989849ef701b40378b24922f014c028867a9137208c588477f9136237448b877e9ec30cec31a871e84b7096c69f4bd581a20cac7b08bd49d8f0f9c7634f79931e26844bd8843129919364cc89ab12ae210c4c240dd89ae0a9c3858c1b007a046432685a501ba003404f82cf1ddb3bb41b44f77819a147a60dc2b318353d9e26b851b0a3a0d5c7b34ebd85ce2f1475e4f75867e1e4a7b9ca450a1e2aca6a6cf7303c2353417e4f7386a2070a6b0cd6113b618b44a74d6d8aba35b42ab4f7193ce25bc4d589ed14a6255a7b6cf6d13b13dbe4d187331349357e15683d31abd3db64ed894f1ed7196c5be4f6986060c244a04f359e6a25aa562c30315893d9e43c855c9ecb091c0144f6389ae146c1ab855499d7092c1d0456d8ada33aa7b0c50f05f500e601c803b05f53d7e09b8184961b2c343a14dd9878e0e0c69f856b1983376412d4ca5994a353a326c1190e0a19342ae8471070d2d761a8801107e223fc6608b5c9ebb2d2c1164f5b9eaa353a7acc3410e3d3d5e1d584449eab16a47a9c3db0ea53d461568ae29dff09d43634ceb9dfe1cd2005cceb056a04640054b2588f22c92675c6ad044e33ac2f284790cad3d3e17c82ff065207c27a6c7450e820e8c33e86749a1f179468740df8a76037a7a5c8211b153d264a38e4f12e93d1e3ff8b0709993a3615880d89bef0f746ff46e39d1a26ea36fc3271bed013e371804f0dbd35561e78d549e8b0f3c6ff4f438e2a26c2548c8591522210a3eec7dd10b12f761388bdc9e7b18d479e4f2f802a005c15b483190621e0a715c73f1c552e5632d8b948243004c0904ba18e522e82471c3dd11c509460b282508e671c9c399425b84b62e1a5e3c759178d107e30e841e839b1c3c0e64e4f8c46393a296c3330a59366e35e8d9a9b0f0ac46c34e298d4a3c242ef8c5915da1d3c2d68e289c0f381c4128dc29e4f1a943a785930bbe16743a881651c53143c30b8d4304ca195c71484891b11022e38b808a83931c540e4480f8e5a203a544c71315113bc638a8f269d1b1c547464e2b96ea38aa603c5d7180d2cd63888b34972b1c9c5ca4ee38e1a3bc272bc7191dc536c63878e568aa71cfc2a946b3901a1aca090cdb10241388e1548a2697431c445d0410d8e2204320a6c5350299377e38b8e22849f186c1274bd3861e2f4a471c6b11bbd06762f1819c84a301b412847338e1e238a12dc73304b5369602a8da495371c3454d4b37854e2cda013c2b9004d107e38a841e96231c5c58841cd8c3e0732727c7171c9d28060b28a0087eb1c541fa452d899e14b26c5c7171b15368600b8da09b27003c6c94acd852e2b32675c6ad19d53a9e2cf8c7a9d230a147534d9b8bee3cba1afc35f076d210e38b884295bf178c56f43c986420f2254fc599153d2fce2688d9a978b1c4c5e241ed83da2fca36dc3470db538fe2b38e9091e712bc71f4813854e204a28bc51711e533961258ce4880701dc03c84029e8334ac0ee83dd03851f9e1ef87e69d6b3ad44be4cb5891219da5c9cb930dc9127624e874f0ea634843518cb49e7f26cc4db89490c4630d2392c53b0e491db629d876c8e4b0cfc3924f3d867e1c7a79dc8bf0ead3c7649783a512553a6e0a9871c9c8b26ac4fa89ed1c923ccc74d884e997b14bc28e8d631aed2b6e18f871e899b0a7c1858f1c83a7173c3e487cd0f960b8c235885d0996133472286c315b6074a65ac4d7197a32d279cc959178a250a0a9cb0302a528ee51d8b209e6f25844ce894914a626d279ac65b12d111f600a84df08fa157261ac80d0d66192c61a46d9860a0c4c495415382a61b62045c3a50115127626b849c9e6727b434389f48d7701bc35d4f31892a19ea774c5e51dd13cbe743867f13d13c2e26885610a6a13c2728c00f1ca112763a9849d0e9e3c2c6ac826d1969054e0a989d490e302d419b853910e12dce58b8820968b2d145b94ee394fa03041868ee310112ee629d8bb89e5b1fdc3db4a7f863e16cc1528ed10e16327c2f28eaa8457005406b415389a2158453f85350456054c2794f2b9afe25c2794c80d13be26ec5b68e8d9332255c4d58e8d13093c9e3c1846b07e91b6636c8636893b12743a746d98db227c2792c30512d9127624e8d530ea511f6256847c9e4727644d2897f10862542790c9b518ba24da45fc06f117d046e037801508e6046c2ae4f1f8262015a78ec3a518b93aee0dd8eba9e37269c1b7896a9e3301bc03686b6893b12c424e48d38bae234a789c75304da3c32775c32d036e0b723dec32d0f79) (ReplayFast.packedGroup 6 0xa1c0dd820e86bf268c4b38e4713210ade39a873919060676598850282a7001c2c989d2829f2fac39c411b8c4e27aa089c6b10e9d026e4bd85131341002e42c8a6f0055001e00385a3145a358c6e64007829e026c268811b000e177c352800b033a169c2d481531a86396c089874d0ca1067635285df1c0630841af844f180a183c0ce8269190d054e003800b029e134450e86a50bbe169c2d4854d1f7a350c27b8d6f01263be2005c14f09a2287435285df1836002c15a855d10fa2dcc59240078236053c04d815317e6054c3f38ba50236053c26880070aca2d147498015002e17843858da1066a0ada2b2c7e7000e054c619811b029e026c2d385a91cb63e542b28d031c0a3b640298e890d6223ca0a9c14f02a6290c3f3800702a61c72003c0b9000e19ca2b2c5650ace340c33980b91f29054e0a787e7174a1c6c0a98f55000e248c3588d4e97e718bc34f88f30e391f9e3f38f0b17f923ce0a9874f0ea216a41f0826911e618423f3c7e7029e3ee40a98f551626353a3f3cf0b174a1f9c2d485a7029e3c2c38d89230d622fca491c9231b5930863578f3a974b2e9455b8bfc974b2e9455b814f1f762fce2d485a7114123ce30a85e111e52e9655b8b1313a92e06319871e8fcf38fc4ea411b829e1344668811b0bbe1a9450e8c2116aa21f423c8d5b0949046e5c0814f09a21f9c6198ba50236169c2d48e5b193a014c5f98d211d11327621b8d0316e61ac4607411b98663a4c08d8dfb0ea52e9661984d1029e334416f8b550bc2340c74985650b4e16a4683806916b91f9e18f832b029e3c2c64e81531a421f9c2d488a08fcf053c690815309a22e943a9805500a21f9a64ec2df029e054c7aa8d2116b92e06268814f17762e0455b8c9d0b52169c4508d2187ba36f2668c2af144d32960f281c2993b053c0a98b031e261d3a5c0c3d716aa0ab42f182f9170222547ae4c7b8ba22a6a629c9ed1cca26ac4ab899912de09ec0d9836f0532373a5d7c30f124d2e962688d9096e7169c2d48010968b1074749455d89a2157240fc81f1f150eb61d68445189515762d386ab08ee374c2ae85e51df92d0e2e782971b1606cc5b94b05815613d24fcc53909a233ec05a83371dea14e419b89f9155702e43914a0796c21c720a7c14f140e3d542b6800b194a053c503856d160a2aac3a74b058b4e3d42555c6ab1ea1281e5fe85350b263a6a467cc330ca61d366198d010cad053e268814f0b4e1d3c58984ad0aaa15844ea42e18a7231820a7c14f05c21adc3a787510b521d34467853908fa3d42467c00d052a3d423a6cb031a9d0b867888ec9029e0b84786874c85c33b240a78f5b05c110ae698870107e50b86764814f0136134417088cf080e10ac3a6ce8b0ea510ae1f0874d02ba15746b68015002e10ac5a148cf81363b2479442e18e9e1d442d483e0829f0b8404d814f1d92291c3518df71bfe3c2412f804f0c6a3ca2426c9a3125e26744a38d3112e91b8e37189de893b3b4c4c842e189a2158478585931cb9053e0a7875107b22ff20a7c2e1029d11f60038e3e85c314e4591414f84da099c0a789d5052b13442b38c830e72001c66884f6829f1d4c2d1857f05c22c0c5828c211c81026e04d814f02a7169c575414f813633644678c7b1a9d026e467814f176e026c2e682950b4e314c52087530e9e12740a983a30cfa1aac527871f080a0c0419d8f3f13be255c4c28d3112790a5614a809b0e0e233c0a78c7b176e00341e78d550ea61d442bf85a31a9235c4720429598f6134414a85a718a6281a14ac2950136233c0a78c7b176e213423e8c9c919f3764467429581362ec4774409b98f61344385809b00260acc14a800f0b4e281e3a784ad1acd0a5663d809b052a134438582b316060abc0a78bb708fb0f3c5558752852b355400785a71aad026e268870b18f60a5404d8a07168a169c2dd874f0aca11f25a2c4d118f60a54385809b140e0ad45818c21002a053c5db8d6d155715fc2d18e40940f355400685a715550a5663d84d1052a169c035847318a6359a14acc7b176e213414a8bb11aaa353a45bcd3108861bf453e484d98f629041e683250b461d4445b8eb8852b053c63d8bb7052a0cec3908ab70a56213400888111a8a1adc47f8de1003220cc3a780c10afe281a426c33b079e3a8c1408753082e04dc5a0429589a21c2c14a814f18f62edc42683cf0ea615fc2d18639149e0adc6ec8e40909b21fc00888111a8a1adc47f80191066393c3a88717039e0c3441483a3175d053e63d8bb709a234847a28f61001e21fc1f88011001a204401e814f109a3efc6a28b450e160a545d285cf1a6221225d2c3cd064a2e92698c4430e2a073c18680c11a62362a5a2cf451f7e2d1464e4fbf8c5e3efa64ec011001e17a25a2c5cd0a4e3d140068011001e177c34c881b1a8a32742bf844310922d146c54c7b8b5231ea66ec6a919b92dfe2278f94947307941948a3916fd1ae63198a80807700f401d80691f4218542ef86b8823715742aa813302353efe34f8dac9f7b005c007844f0d6207a27ddc6b112453ee61ec8d829f6f1f2c5624fb59456341a7d9c06d00ce0ad47ae4fb193560ebc4c24faf895e12cc3074f5d9eba0daa7d6c9bd12e2261c5ac893e9f573cdc4db4fa9889a35da7c4c9f5130a3e244d544a9895a12a456f4fa784420da2308cf950a1e))) (q (q (ReplayFast.packedGroup 6 0x228406f80370036063c3fb85090a0e15fc2c282a30f9a1f2c41d87e30ea61d3c1d1867d08021b340b484b485471c5417482eb05460a847ab418f839e0c2438a87af0f9e07dc17482eb031e1bfc15183ab075928ee2f9884b030e228401e845711f628d4390814d1a9d00f6008800f001a00f41a88c051066061c00c83f110922d745228807001623ea2f9c8a107e200440078351001a239c2f98ae511f61c7451d863310fe115c215884894771c740c3863906762ada2f9c0ff1bc220f438888e71142003c0068011030e2b9439088fb06020cec192833d10fe23fc4088297018217cc6a2870d1a2a201c51d8c5d07463e7c6a74b358e2232bc2c18bcc94770044007800d11f603fc6f081870032037c3e487cf102e1fdc0158caf106610343fd48b7899222da473c535114122de39485831669115e14b80ff1bc21c64008800f001a00f40c3801906a2001c602890d10661324751442b864a0bf61e682fc81ff0044006800f01fd0fce21586fd07e5061e006800f002203fc6f088e7102222dc41e84571096061c47f80df0022003c00688471d92243426485831e8e201c67188a091cf14e45218d450b9e003400780110a72239c6f08a431a8a110c0c388ff08ae212c45b883d075e1c4c170877110fe23ec0e78d8b0c96335245bc4571096061c47f8011001e00340038fbf121a03fc6a28de1101a13242218847151637041b688fb06060a5c30e85cf0e1a22dc40882e110fe362c0d98a3a916f29f40608805101211ac3e88f17163a0b9a420ca7d052e3cb2392c0731a9d17ce0e78305052e030445b8b071a4d115e50b8d4e830f061c192800d0022003c74d418787e20d4452288fb001e0044006884b01fe3784450853519ee290c43f8d450e2a173c0c3845719c6353a22bc011001e00341f8835107ce3a4c17f41878e1a0044007800d000e30c4636890d100e13243988d5081ff14ac47340df8ed63ae44088bbb1d7220447458c11001a003c00885250ed6239c6f0884111fe1c6406f884b01fe20f47df8c610ee2351443f88fb039e110c361870d0366173c4108829102e032c2f98457123d037e75c8811001a003c00885250ed6239c01280df114103fe450876b01fe3ae44088337067e003400780110a4a3a2c608884114862f4c42381018ae2344a07fceb910223a2c608876b10821494008800f001a00941f88c37020203fc05a8135108e061c2b887251a262f4a75cc00d001e004429288e70a4e3782752c011001e003401c82ad1d8d3a2e745876b0a4a0044007800d004a0fc44738de10a4e22844088bb902fa0cdc19f88ff11f621fc38c8297108e11f42b8890d09921cd450588331d471cb448d48e7899e239a74fc4c912353a6e01c8e93908a353a587c583161d3a2e29287210ed505f6059817d01f93a26623857104961cd25f2c57109e5210630c8525001e0044006871d10811776028822314cd132e26585dd05c5281619a8aca919712bc7b346dd89ea1a262488062851b030c50285ff0bfa1a245f2404f809e0a3436e426b84d6184a3a0c139030511d631c82c481db14d4076428d88ea0154146457d80a215f2112c7450e82232c11283a30cfa0a9c2ef86751176223443e48f3842a0d321b9c37311e539764d0897b126613344c74e5b89a61c2a728c70509ba137c7d081df178132563178a6297f30da41b1815d19291b6e5fc86db1d3d227644e89ae9c7f1b6c46d4e3d89c613b471e4e058b321702701c3bb098601bc1bd4a6583c229926fdc571029d37e640183af1f6e2172582c4cf0a3e146c0b18b049ae335c41bd4d918a56023c6c883ba9bb33b744d3896b158a26026ebc7270e52270a6e9c2b31f4d36b675280569b531c3415f43bb8a56133c1dd4da18a56133c162872105c218cc19a8329011e36441ddc3bb1459364629584cf160a35c6037816309863732582c37b01ae13cc00a8579086d114631a82c4811f133c27a8df9011e005451684510a3d198e29c84d51609198633086629adf1ce433688249adb06545e04d678e6e1cd41c588249aab177c51cc6331471350e0b185b08b6f1c1c384842c8b6316c400385b68a8727ac4ee854313c934861c78e0100ad341e39a848f0b95172625384b30b9133b64348738820702dc19b85391b52040a518c309039e28c45884c9d8e6e1cd4643c5751879052615382d719da02dc1248056828f05240a382e6856f0adc4f889d3190b158c7824c1598e61b3424c85a2856f30544f88567056d30564e989f10ac21344641814f0e7238fc6428db90a6e28ac60a4a598ba2196c52c8afa97fb25d4497829f17f93086185893a982300447284145828a049460848338022003400788328b4709ec0e58c110801113e2d189b6884b10942274bfd933a269438c8c5d0ba230ea5f9c7f70a112e963eb8e4696e70d9c6594b45822e35b21a5c29906de0d2a592cf7913992c4e0e781fc95eb178c437465d847608b213cc2790cba1b1a537c3d70ea512c62f181df0961248e4c7897b074a26823bcc6a30e9d0dc671d8bd10ef20dc41fd48f386e21de2397c72f0ba22d923f3c5df0c6633722d4c9891bae257a2d3c9271e8e250a2d1c7191301164e4ad800b128515964e78965005625320cec739033a1cd22aec8f9010623d22a6caf513bd140e1ec821c82a7107c4d84007800e27c40a98b12850f) (ReplayFast.packedGroup 6 0x104143406b804605cc1968a17166203ec33b8d21049202d403540fb892a0392035c1e30ced008e196863100d6124c01180fb1662348427780e481f703ec0a44023892610dc3188673004621d40a48609016a0104748406b8c620aac15487090e0e080402a8489092a13dc05a82cb0082039433983eb0b6e39e4034c06b00d2003a1f5c6310ce60cb43058607040e0a0466b42018c6618c415582a5054e0aa4196838f040219cc5988677108a348414280b500823a4430586090b6e103c1f582b708fd0fae1f58410881f1c24383800708fe23ac3a742018c66052405b8a0b13e105ce0a482cb055202dc50580b5015e177c1968fa105ba05cc10042dd8926080602b81e38082222a0b9c5df19ba1c2402a848919ae10b43068041041505262ef81e3040233740a48d6502e50a2624984f684031c2426a84d31d5206dc7d04173865a2e3c3de867b0d2e335a0a4c1e3065a2e3c2ef8a0b11ae19ac4348a3d05ba3bac0a487090556211414484f7083a1d3430986a7040235240b9814102ba103a0f1cbb103c618c41968b8f0bbe3cc433d876b09261a9c27b800f111a1c242698ea9036e019a0f1c631065a2e3c2ef80710d52078c3c98f310cf6124c27b84d3099e31523c9cb8f0bbe19ac4348a3d0e12185c3cc84f68ed718c41968b8f0bbe3cc433d8cd709263aa427b81b709aa134c43e410f821e156a3a4ceb106991d1e19e87928e8314ec52147258b06272235acaad08ee168426b855502661a9c2ef8b9110a6329c5058f308bff1cac39889bd000e26ba2f9c6291299176e314895681ab381454385990ae6035465045d98b321d522d5c7410b81161e05a85858a6e2f922bbccad14a232ba2b6c31b070a21a469645638e561cc44d68007133d14162d685ab001d131601880331a4e230225ac62f0c66345222bc4c91de11116007859d1aad094e0d9870d0ae22f9427880a1085e094a215c5831705109e4a8832912fd0fc61ef800e875b1ce42bb8a108757267c42c894a874f344c41286650e6e08f42b1869918ce1cd432886530aea179423d4351917e1d442598752854721a42738dbe851b124c27841a9886e13d20c3c07107d103fe18f82d681f702dc50540df89e213cc24986b480e70e2439c80df0ace01ca06fc3890e6e1ce424a82a70026037c5088057166e02446d240df80a204f465d407387121cdc39c82a713fe08fc434403d854e047477683e9165900b61538389005900ee3a486f10e8d00b66dd8cf480372f04213861280331cb4622401194161cea007c76b001b037c008800f001a061c00c80ff1bc2006c0128d45005a20f43ac86871142212c42388a51066175c31083f5104e1fdc6888c850ff500b60168a63114100e601c8d66805b353c0128d4501fe37842218619000e2434264800f001a00440c3801901be00b441986b70cfe175c3a7857f168d00b601688a5114100b601688fb004a061c45086390a6a0a3201cca1f1add00b60038025001e0034008818707e20ae47b9802d1142211c64e8d93171a1adc3a883e11206204c4ff8738805b003c00680110e4900964508a63007200b441e800f002200340c3884711420094319887f08ae23ec51a814c80732adc4504025805a20f40c38011001e003401283f106a22124215884b007a202c31983291a9900b60078011001a006c0c380190e7e1d6401d88a11096211c31988a51cce1c14383802d10920c9401c402d90fe0044007800d00e623ec0c38019114a20cc015881d0f8a1c340d98297060a0b04050853517c9006e07f8de1001e0034008818700320fc445085f31096006c41e8711005a23ec7b988ff075e211c07d8a9310fe2e544198c89193903ee008800f001a0fc401688fb1ee623fc00d883d0be6212c0c380191a8a239c3438d1714ea202a01bc1cf0e862c3442e86ff113500b600d85f31142003c0068011030e00b44248ea503522122016c5f310960a8c43f830f001e00340088187003209ec07f8de1003620f438888a101be00dc01683af052e03ec1d588110a761c7430c83a7121a13243948583195a2c3c59a885d10be218406287ed10761dcc60a8504874f00340078011030e228400d883d003203ec1d588110a7611f46a742a3874e23fc00d883d001e00340088187003203ec15183ab803620f42f9884b075e03fc6f0871101be0044007800d01822d643e787cb108e1fdc42e8caf16a613143fd88330ada201a1d3c01b0be60ca4752401b914214d42f98011001e003400d880b051a29d447d428d851a0a8e1708810851b212c07f8de1000e243426480df0e421c7419486190c6623fc4068d450182173c2218509100a202423587d107ea2c64562401b9142003c0068011030e006c424872103532ee40a6884682a31cc4084816b074e161405f8ba502a1023614c84c9021602f40518587011a1f0a0c7c299155d006e007800d0022061c00c8a3b1a8a188c07f8de10e2a17cc425827b000e243426480df006e006c0e7818f0182030c06288110ee223ec1468cd507460eac3a887530cfa15fc15184450bb606a451842a38e2a2d6c2ff428d81fe3784062800f001a00440c380190c461c54003890d01be00dc00d802d0f9a1f3c23587f71492110c6c585d90519063e51d8d45039e17cc4258309001e003400881870032188c07f8de10e2a09ec003890d0992)) (q (ReplayFast.packedGroup 6 0x267206dc1b30e1a1c4406d899f134a262426485d10b521eec5af40db906e273a00eccf70906222c39c8b671b863384337801d098e190204fc09f00cd007638e85350906295c4458739072e338467b801d0db60f8c3328e330e3a149438f83011e7a370c202813702622d9c3378ec908a219041ff8b9b0b5e1c1426984d500ce036c386816709622db44bd85b9131d12c62588b7e8b732de43cd87030f6e01a442e87d10fee07147d68f2107d21b9475a401d8e3a149438f83011e7a222c6e18ce119ee120c52b8739026e2d9c1cb836d0cde199432c8007009a0d442dc877910fe19f436a869f00822db44068641098e25ec4c78965003a0e8c78e83a50ea61c344d2899d0afe2b1a320c4f7199e340c5b7401d8f42101400e81918e1a259200ec79b0e062ff403487d9105e1e5c3e287d115ae0714019834f069a0074790889d041206443208213034e119c2318a0d16be23e22dcc5b9196e1d3a2dcc69b0b720a0a450cdff11371a6c3a9488b890619c4434487f8ea205943a74779801e16c43bc483798f6263a3d0cdcb13261cc44e146e5877239ba2dec9b30b062702290c4050f7e309c24e44db880a127424d846f1b52250224dc95b128606cc38682bc89071cd439b813f0e3a15e402b82430dca16f45c943ff92e224a44af896312ba25844ad81b18b063d1a010c65b0c521d6457f8839103217445ca86e70bde069c3938837105a33cc52e84830e261bd441a8a690076126c50d80210fae294c29f85890a8a06c410a834f06da136c2908ad311f222f41ff4521923a23941ff44db91fa23041ffc373140506c632d86290eb22bfc41c88190ba22e5437385ef034e1c4c3888727106e20b450d8211107e1dcc13d8065036202444cb898b12e6263c1f7c52f15390246153838919320da4048812f005906c60fa89f1130a26644dd89d5055a0c7c29782d506da0fec1ff8043062a05a4595893c80cb1c9c314865b15fe20dc4168cf308c220e441a8a691032294c4b6806512c6136c268842f14ba1b9c7328afb0ace2b3a032ca5307de0ec41d988bd11f218a432d8aff107225b43938837105a286c67988190c7a07d42328a030f6606c403285f112de10bc2b285710b06339c4b041b1836206ac10c44db8c7a07d4785856487df18a432d8aff1072294c4b6881903ea2e54388871312c2256c31e86bd0aca25bc2978bb9029a1c82032c27b0ba2196c57f8b8510721b9c03243619c121e6213fc48d00a604e46bc417992ae254c4a6852f02f201bc22685971f52148426d8aeb0f4225643ac894682f3254c4a6852f149a21fc4ac8759128e31941bb8a5f114a25044a189510e1a1c4c32d86810e4e05e42bf84cf0ae213c469f842f128a09fc1dc836082f312340bc83ef189d21fe4a6852f0e3a1664303874e86333364576831908fd181e3038dcc90fb1d4c18cc3d1001d055615282f9063205541e248798d6a1d42424ca411d4e2122429c3cd14823a9c3a8859d04c2003a425c4e70e7509ae135860e89df0e6c27748498b3a003a423cd591ab62ddc007484581820c343ff8b07178920f62258afc9067354c3a781650b61204e3ac8b389023042c1a7480b85520aac0334807832228323fdc8250e691a6e2ce869a8f8718e438f47bd8ea61d4478c86b5896616c234ec4130832097c040469b8b3e003a244c6eb0dce0fd45858ccc88f71b9c3758fa2856b0ad4033442997e61eda1f4c0170bc62f02054c0ef01e2021c054437d8d361a74007421f82ae055417f418780de061a06ec64b162101a614f8c3b11b500f6153803d00d2177c69d403d86fa0a9c03882271dda0d8c1e9826d10f200f416d82d7043e14ac06e421f8e0a136426b81e38ca2195c244847a81bb01c41538c1b0e16147c0de81e30bca037402a847b043d00f61538eed044e0d8c1e9887907b201b4048812f007a133c29588bb145a163c60d8e5280d30a9c03482d505ae052c1b1836902ba1ad4007406986fa0a9c18f87bd029608a416d87af0e161794033809106ca0fa4007842900d10fa60378d5907d11ef61b183690c2605746ac800e8d6b0244097811d099e14ac2d08a7f07dd0df6153800306fa0cc40a582d706c605cc1b483c10786003c048812f10f20474267852b0a3e1ad446547af89b6136403347938e0a0e1e1c382cf09e6124427a476b87a6325a3a6c0b3027e13ca370c27b0c5207da353cdb90af2338234bc06f00e20f9a33dc9fb072119e666f8c8707590026004836481932f3c064461386d20d8c0ae83e88c1b1a1c66645ad890e3622277cb310e6d137e576847f09bb0f6c1ec800e88ff2bb43a98dbd0b5a003a216c37f198102b60568066881f0edc510806687d727844d6898712b2210c4cd43c595ba06121c7c2290dc10b764dc852712750b2e05b857309e50a1e49f8681126d092641285c119be1cd424786768403003c0f78ee483c709240de4173878a0d8a0a4c3c5001d03ee6fa861700d2143a035c4df09ba019a034c16516e1008e196802300d6124c24a814900d20e4c16a81b701f6019a0a4c0af09aa13da034c9f10c66293a033c06700d103ee2f08e5a80d70cb45bd838f1b59008e196802302e601ac07d84930cf2348405a82cb05b903ee035802302e61c241968673051603ec24a84f7016a0b2c7bf40fb80d6008c0b986730cf20cb46908057016a) (ReplayFast.packedGroup 6 0x1c0c046891f1a7217545ff827303b10d7e00e86350c5e094c3988dc108a2012c5dd861906be37dc213849d0ef228942bf8455157e1fdc2e7896509b71c3414c87b688ab14942938454893b37dc213887f07be19f434c875316da15fc6748932884f319c1f888a086bf007431a862f04a61cc46e084510886012c5dd82df1d921864241858306be15c429a8d130e422db422a852719d210ac7958427031e269222ac927177e063c494435f86be149c499435f9a2220042e78191175a2592026c443187e2afa025c49d003a18d4021835f0a4221c4025857f0c5e20341ff804d04a63b2430c84550b4e107c33e874f0906160c26d45a7803a18d4021835f093a148443883ff1d9220844148ae10fa2169c24e801d0c6a010c1af852110e2012c2bf862f101a0ffc1298ec90b06120c592874f0ae21b4224ecbb706bd01361af8bb7003a18bc1ff835f0c6a010c2908871093a259c4f0870d009914861af84cf0a41127600e862f06be3b2431a804310e216f4025435f9b820ffc764801d0c5e12744b3870d1b220d7c2de89e1142e013224ec5cf080a094c764801d0c5e18d46c8880d093a250c4bc89730b72256a24ec01d0c5e364440685cf080a094c7648635093a252c4a48941124e2514221852701821c343988428893b00743178d910b9e101424e89290bff34c44b0449d803a18bc6c8880d0b9e10141298ec90c6a186438681b3060a1274498892d0b731cc40c78a17109912760e7803f1a6207ec4c585ff01961c0a026c04d04a63b2400e862f0c6a18640258405101a15fc3a7881b0cfa2db43d0878508a21eec778849c80d30e9403444db929625e44e089cb133e258c14b81cf06120af46354253942e136c129852b098e00743178bbb153a023c1ff87210b5f0eec1768a8b0e16018468142539b82094a2d4c9b30e6626d2129cec904a614d44d884c9137d094e38084c71d92007431786350e420c042d484c91296258c4e08253137d16a638084c7129226cc4b082531361136e1ff84c71d92007431a80430c5e186450b84db0a72148422a88710992012c4a5896312f2270428083051685148629c8b150e42012c2bf8a2d167603d427984f50af21e6226dc01d0c5e186431a83ff142e3b241f584551b823642258c51b0a3e2c140b1837b09e911564ce8977129226cc4c58843057a37044b043eb8e021bf4264894b126225e469889c0872f26f426489ca86bf285c02541b596da1e84171404b803a186431a862f009601347138ec9036a225c4b388d9138225f44d1894f13c21c3439481b3075e0e5c4c8849d0f821eec32487d519620d7c084810b0f8e0ebc27d8db3158a2c9429787210ece0d043c78e0e872f00743178ce3139906d600e86350c5e012c0268e27036a0e5c1f5894712ea073c1828e3f07fe26221f5c04b009a06d41cb870d0b9e007431a862f1c4e3b246b483eb128625e44c3872908aa10144b9897b031e14bc263825288ab338c4bd43eb803a18d46b4862f00960134713845507fe0faa22ac2971d92007431a8619075e2b1423780bb12961ca422a852f19c6251408089510d1e1b946b9885d098e208c56c851e88ab007431a894c872f007431a894112b6257c421895d19c625920dac5cf003a18bc025804d1c4e18d430c87cd08d606d44b88ed51afe04044b241b5803a186431a81b5072e0ffc20241b58e1a1f342358ab10f92205c2e7894712ea073c6c581b3060a06d40fd43978f922b8440b801d0c6a18bc025804d1c4e35a41cb894309362c7c3c643978f9621740268ec9003a18d430c82bd129625641d787290e961a3c4a6810112a10af638687cd08d62ac43e488170b9e073c6c581b3123e06d622a8ae680970ffc00e862f0c6a012c4c58961133a25dc4a48a911365012e1ff8405003a18bc4068ec90c6a012c4b389911382268c24e8ecf0e1a1324398836f0f761f543f48785069a17345b682111a26199432a855f1bd9012e1ff801d0c5e20347648635009625d44ad894312e625e42648731031d012e00e86350c5e010c764880d072e14e41ff84b10886173c20280e11b1621dc47a894b128a251c4a084c90e620e947b4836f0e1a14843c287030fb21eec3e8894d1c8e136c15e8571020e01fc05081b50f123494240804a8963208457084b10992169e4b183ab131912c641487d1104e1fdc221850d164a02ec2b8817d14ae1cd2241c971133626b44ac89e11752063a228c98b12c226744a4818f13650e5e00e863506820e5c39043f3951615c452d8be4872f0074292862f0c6a186429a83ff080a0e5c1a8877910fe19f434c8b6d109a11444d7894b126225e41f989c088a31e845b68405068211444ad8cdb12ee1c3422b4451880a2db4426898f115a1e841d28c35101a13242d389651e8e063c49a43978a4a0e5c4df43ff8d4e2a2a1cbc9a112f60e5c4de893f12b20fcc4f0439792f610144d884c9166624ca1bac3b918b9036e4bf899312a2211449b404f98ce22846fb83f0803b1c7438f801d0906295c4458739072e0db46e18ce10cca1964764852b0a6a036c0274167933e0ea44c6404f803a222c6e1871f0906295c39c83970e3a14e41a085350602199432c804f129a370c4b2873906da338438681b3131e2fb45af404f8b9a2db42e889e91bee1a7c5a48faf009d036e180894d12ca036c4c583751536))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc4f78277019226dc48c88e1113e260408489a71a960bb4180833f066e254c4b582970e1a06cc4f68043149a274429d8451132a1cac78d885909561f043dd864914d21f1c3ea8cb11bb236cc71f8c93069a02ec06184ff09fa1d8c0e5821102fa1d2c23f87810cfa1a442e68a6713c512ae44f88e1123209dc4f78981134e25ac38681b313da26dc42c87c10f7619243e387b1196237646d98e3f1926030c3b181cb0f023244264847d1389114638682671ace00e44e286590222278c26485d104010bb639082918a76274207bc0f7021331fc4e840f78856001c06480f71b1e044462c83d7021103de06489ed0856010c07b89a712a626dc00389c509920bb432c873706da114422789810212278c2e8829108ff0a5c0d987851641114617989ec85db27b417682f385be16ba176c0c90856010c07b8a4d12a626dc00389c50992113c4c0810913c61744100829192d628d44e84201852e06cc5fb41098bbe1a9462c8f27169e09cc43f83d9040216c42558a2281ef1c345dd887112d5033629c87208193033431989530a66133c32086190192001c4e280fb13022464470889f09be1dc4714870b08fe26546c7837712d6278c79783a31e36269c0d985d110b23b8c54d87bb085e10cc218865f0faa198c6628e4703162832066c5330e39032629987710a662e8c3b284cf0a66032422880cd0a3e180c38e40c9867e293407d89a7067e254c29989ed099e03841488e770192271462180f70d7d032644f88e104ee27bc4b58981052e269c6a581b30e1a27b427d872905da265478d88590f821eec32487c70faa32c46d98dd9069e042408580c885db39fc2258b9f1b72311a148c96b0e1a27bc13b8ec31cfe099c22589c50a36147c394857f0176172207dc32b01a203ec384887b0f5d03ee195853317be27f4226829102ca03ec3838bd48523221436a40fb8a6627f42268bdf02ca2f5414882af056203ea13bc9ef0e2226dc38789db13d60bb46e687131302133c355827719a237d2176c9ef0e1e276c355827708a227ac38889b7099e14ac389898105da3b94226851f05e61c82176c9ef0e26260438889b7099e1c3c4ed86ab04ee27ac36886d50a56147c37882ed0e411bc64f78711136e1c3c4ed86ab04ee133c228870a8dab37d428c8a088da311442678165001e09b466880fa84ef27ac38789db0c66254c30c8711136e133c295871313021bd437986e70de22464470889f01a60ac4516851f095e182c6ce8d8705f625ac1d18deb02ca0c0419581b3162e269c00789390f520f4c01f81ff123e265413b8f1b10b227443e087bb0b1e19243ea89c51c7232c4723834d0866201a355c9ef0e2226dc4f58a6d13a118fe0b286108a0302d462d4241884e19cc12080b91e161a9a120c4270ce61aac120800702221b4419a83291cca25bc4c28e27052e1a9c785863f085e14044dd46d1884e275429a87228a0338bc5b689f513ce27b472c89df0c3629642df850111dd1aae00389d51c9214d4785833b155518fe2b085350b1e3dd45388c228483090429a86a68483109c61c842b13aa03b478585611e010706319832919a2010431f8a7b04820702353c42713a90aae15482aa8d3310642088157197d190622886031eed17264f7898104d225aa2decc8f139d16e61948c8a88a317842f18066885b014c5988e14884f099c581438d8276091c169839c852b15fc134c7131bf1044608880071c3e38cc133c56708fa1ce429c8db91f6a0a52088c7a104d2099c0888113084e36f41c6442b867e2e02213c7a104d2099c08885b902271d4c575811307b6003a133c42713cd0446133826913b200743d0809512fe1e84039896904d20f1c4d2830302221e8403989690df6311c0258d6706da0b8432c885112a1099e134801d0f42025421583c700e61cb44e0896312f2267c33f845100960b8413343c79a7e2e1c1e38495085916e61ec838d8d360442133ca331295025615683d714de1d442598f190d6e368c13388f706d60e3404a811c84d3375c4f4872d139507ce13481f28b5f00744e88bb9130116ae38b86871f3500de38b85f712be25044b88c03075e00da2d3c297075e1d646e745219b62277a253c7131f1100864b4895f12d600844b1449d8b92129c2d541838306120e0ab848c88ab1c243828a3884ff09fc4978baf125109fe13f83130622251a13fc95f062a25020c1c48d04fe060a228c1110f4110ae4e2872d13c5109e39689c887ff1aac356800e875738942268ade85570a941558df504d50d7e4d68711133909ce2ef8c590d4a2d3c0b285b106a22b442578ade8097007402541d99cee2ec44e7404b829a2ada00eca170096076400e82538a562a7200ec3ff009607645fa801d0c5e14ac26787210b5e023a0ecc3ff0096094c764801d0c5e18d430c81d9131225144c689911316173c5dd8715125a37046b58273090637dc213898e84e700fc2938443110623144808583085633a40e489930cfa1e9c3f586651a722f7422e41d98096094c764801d0c5e18d45dd8dc103b2252c4e0899f12c626bc49883ab0e2a149c3dd818f0f622ea43d08abf0afe206a0ecc04b003a18bc0ec8b751bee109c7a189cc83b31cc46e0804b17760b7c129801d0c5e18d430c845106be225c46c894f126a268c7698967007e06cc18987c10f8a1c341b782991562) (q (ReplayFast.packedGroup 6 0x258426484fe803314d438e840908d2044c0d68007003218d47c180f50afe16640da849b809612f44dd41b5901a1c342e784eb000e06d44bc892b12ee17242938c56836b173c38681b50b9e14d439083010936158e02589ba89370e94003849b0e6213fc498449b8e1a2454025893c836b158c4ba892f0e2e1edc3fb8c7d133903d63aa88bf0305006638685350e420c0438e840908d2044c0d684eb000e18e41a0801d0e0603d42c98599099e146c40d8439036a251c4d2801912e906d6386836f036a1f2432641b595c206d438b849a81eb001c0d684eb0e0614d43908301098e13243718599150a146c78a80f5098613d2381c97912962a444cf46e39d6626744bb82bd1291164e2e78639003a1b8a25ec4c9139111a623481ad8ea21d3c1ec869a8227044c0d68469881210120d6c1ad0813326c43f8f0f001d06b629a81ad148610240fa811309d63c9c4bf89810b2625d44038984881314d438e863312862ee40258956835b14d4204871d0e4218cc4a083011e4e14d438e863312a2174452189530cb6001c4a588b911ea21dc30c8721022613ac088870d18be252438c84c90f0a23bc40a8431086617bc59481ad141a11a41d18dbd0f4111a638c87030fb624547238927067a251a204c40908d2044c2758f270a6a290c62f89b5136e326c43f800b001e33644ce446998be2582204c75102263c9c29a8409148625bc64d85711af60672204c1131e4e102400e874f0d3633642b8819c88131c6479381110a6a001c38e8a430c3238bc4e484c908d208021e7c3cf0d361d3a1e8c3cf07a2003c34d8535097a1024390492d9b7213e407c8d068b93044439885c9074d0f8645f83e10a1e1ac430b49158e3233fa36cc6d912520c344ad490d803a277a034c1cf00d1226e6de889a8227044c7dd869a91ff14bc52f41db9cca1cfc0ed44a98bbe0ab45aa8bd9023a33bc11484a919f2003c7058a0890af215c26a48fb8b36351a18ec31d18a100365238915001912fe02984bf0922241a479c711171523ae56f80d305ea178430b48e78c62079430a48ad8a1e1852433c56f00c51e9622580ae8f431a6c3aa415b8f42056c00947a19d7e056c00a474189d6265a344c53113f9162629b84f8876716241d9874489d71a245dd8bb7131e26244b987a508562514275895d0e82265413d89991ad61c343d0899b0db61c4c3b3830313260db407b47a18f4a3c9c3d044eb8f4a13ac344842b05e51a26456899889d71e94275868909d2235a344c7a5063e2eec27582a505ae39ac344852b11962a4c4334689863e39ac15282d7048e30e40de801711961a2421b44eb97761e9454e852b09d6232c08e88d709ed236e18f82a505ee29140b08d8491970c7c15281eb119513ae18f82a509d60b5c735824710d2266246bc2a519a21c2c2f0806691970bdc52288c582c203620f6c1ed05fd22b6025898e8b6716cc03348a18a6a2b942678ce70596241c44ec48b051d225e405870a911b162c56047a5931e1e940258998911703dc6e38cde8f4b1e947c1898e910b2ee4025488383020c8c20b487b8f42265c403cc7f00951e864cb801d0ae20674332ca3500950e9e4cc83a707c7201c3d043a7874e0f8c6858b9c87c722941f1844513362c0c5ce43e3932e282c33283ad02760f8c2e2899b01da2e721f1c88307c50e9e4cd8999074e21ea441c99910f7265c7938f83009521c62cc851a88bf12e422f4851879a0c84208484d87662b2241bc68d07621d0a403c0071c6511162228d5b11351e9600e899885072d24318869f15460d4443f85990d3618fc28782830bc2376c30a41d78f4a075a3f4c5e10bc63aaa1dac29f0ec61d7c3c083b511e5128e0b18de8851f0a3c251859716751f662988bde8c0b18140f585ab823a1c2a2d1c3090b45074e38781d284031c341004095800e025213bc2771c31169e3ac85aa86070c0c2d3404d8e2a01323c7c01d0f791e260578e98857b18ac15e46e58e4e1b923bcc01d0c711dae3898ebc8ecf1d645ca460d8e1e18321bac29f06e911be38b846e89af135c7284115822a3eca3b2c7af1d391cce0358b68829b00740a644d58e223332158c2ad0ed5047626982b0815f0abc08e4067815e019a08ac11500cd034e0698066815702ac03341198232019a049c09300cd0ac626a8066823b0ac403340998132019a042c08500cd005600a811c82470054091401380260472391c0130245035e00980d681b3004c06c46fb93da27d44ef89c9127a26ec29388b68de3032449c417f82fe2fba36acfb113e91b464d98623129100362828f5300191afe4dd83eb0d573df44d544459ab60f7c222469d86621a72331c8ad125e251c18689748cbf263c4bd89a112663d1c4d845c98b8a0f6c1ec84448b8b1d4c3a886ad0d3516be4d1899d125e251c72b89748a67223445d806689ff149c7a3432f88320cbc20942b593ea3b6c731423b910a34ac033413d85660ad2016c13d10d2159c057823b005913f61e083831a7e1cdc09cc4950826104409c824500ad008e1c980230e6d12ae38382fb033e327a197c25f1bb90a4605a80e5065e37245c7886881930a440648b2280331c5c2eb80191e9511fe2e285cb0b3a0a3a228c33701990bce0218b1510e10bb605a8e7082fb03dc1c58a1f021321a439a40f78e7215ec508407d873601f2064c9ed05e6) (ReplayFast.packedGroup 6 0x1f2c49b837512fd123629a87210ae237ec623892d00950f86224842703d20d8439f84c9091a0f844da44a78a5618cc1bb8a5f15ca12c4760844b0c0639fa246c1e90892109c1b084c90e7e1a044db83e181263e721b0c9c50d02270a197c0190ef20cd40728a3f05c20d7a0f4c32f03d200642a889d083d319f419787510e9e12342828cd906c2013443f84a709760f842f0870703d218cc25e84d980ce2bd225ec4490cfa0cbc3a7848d0a0a013425384bb03d21ebc58a871b096112ee22585150c06225a253c67d065e1d3c246850519b20d843198019093625942758019129a273c00589a0893700644e8448d865e00644e88633009a126c179861908920cbc0268633003212342138111094326fc4a689cf12f62594264865b0ba21c64100449b88920cbc33e875110fe1d3c2bf804d0c6600642d8848d084e126c2b289bf126625ec40a84c90a4e1dd224ec70d09920c1c14b891486bf21a4672835e893701c400c807309de240c1a88b410e721cdc34e833106bd123600c89b086bf091434c404d865e2eec33e844910fe3c3c3a785050afe0064213861906be18cc1948b6d0e421494246849b038a15444ed89c5009a26da24dc2a515c6236c28b80d90bd22d32246c67d0ea20f5c3a78f0f0a0a13ac2bf842719960a6438683cb13c6276c4e289b71c2e132438a872e879700642a8435f889219f43a7887f1e1e003c257875107ae13ac28283cd074615fc00c8427022218e456f811d087a06742af89cf129a0d7c32d8f3511c2227c48c89c5134e26dc78d8859053213243df880e86bf17441af89a7153625aa1afc3c5133e26744af835f05323a7a1e2c00b12c90cbe224848d110a3e720aac2a502aa0cbc1e583c4891b3e74224898713d227bc22085d10cb618cc4ac84270c32044429a80930e420e5c5bc820118020bcc0a644838a4e15da234c01913a9115629a8ae48893275400c8edf13cd040e19b853902061402220cd9b13c10136264804c887b235c76843d9855a343c1ec440f9e66277a1ecc4d116aa307420781190562156c2dd800f14022d42115c52f09b235dc28f859b0455090e393868119e502061e683230302220c2098243010231dc787432f87260cbc16a43d18192012a1cac60d161628da1afc9a9072a0d7c00c89a0872b26a404989a0838311540e040ff854a03fa1b0c74f0ea20f6428242b58c9611ba01bc96712be250439f896b0eb2188c01b4093899e022c29780931aee147c2cd82b503060dec43342b5899e024c6bb859b0b2e003c29782c50e4209b4045801911fe0ca431c82b50ade15cc2b88e4906ae13d46818c0f0cfa1aa47b843579a3a34dc3b242b5811614bc6738c4d1b02172c704828e812714bc3908301058a09b4267808b00320ad404988ff065223ec31c8d81089a112c305848d001e02bc28c82ff07460f4c1ab836119cd0d5e2b88e4918a50ad6267852f1055024e162826d099e022c15a841d0f32380c029860301250ad629782c504da133c045808f1132180c22580939a6e024c385426d899e022c29782c50e42228454e83350ade18e40c181a98c0620f20c1c4cf0a5e35dc28f859b01f70dec11581a8811714bc3b8808a81f327d42538984811714bc04587210a5e313c2b880f90b962274673408b8032022c4fa40cf8a5e00646cb858f0305022e1bb8a6d01f618cc4d58019099e022c15a8985075e25bc7138e490c320324297826d1aee147421c83570176033c56287cd0f9611ac42e8c8f13ce306c78385e50892003c11386570cfa1532136c0191c4e0324297857f1b3209b442e42b58a5e23ec3ec85971abd09b641187cb135638d44ef884f0872147c34480bb130a1b54562408b803229b41bb80fb0c6625bc72484cf019213ac73d89f51356229c4908e3513be1484722885d10b610e4220843d0f96208c3eb8689146e022c4c240fb94da18e407d8e650032392415a801914da18e407d84cf0a5e190472489f512de26ac4c28e7f0896146c28f857f0b1e02ec6cb8268830715847b1403792be259c4ad8f69006d01a625b8683087e11942c084a08033006429a80690d3e1ac4357889b0d36003c037848280d3006429a871d00d21d4c13681830d421b5c7c8800e830714d4390871d00323e0c31c833b030601bc24e406980321a6c3518f8300d214d4390871d0c720ca4356857f0096390207ac3950ff501a62cc84cf1979006662f80190a6a2a7403480f5130906d63fe84ba81eb199400c4069803214d451a8ae500d2012c4d54069803228d42b18019146a0f440d684eb0a6a2a74572871d0e420cd40da8069192a03d42bf804b09fe24f21e8c007093506d62fb85928227132448a4019822600640da8c5f136506d60898019036a268c204897d000e270429a871d035a13ac26483d10c6a3e0c07a89350afe13fa1e8c113003214d4034871c836b044c00c85350e3a1c8419d8069921a18e200cc5350e421c742048469022606b427580070b9e006463f833b0c7200741e88e650b8a17640888069130a20344dd85cf07d6136c3c187f708d6110c53e8d8b124d01a64ad89290bfe250200cc5cf0a6a1c84180871d081206b427580070032258c4ad895f0b921c5c0da801d0c6a39944a08ddf00d210e422184c710e225820dac95f0812256c0038963022606b427585351f0624a407a857f0b32))) (q (q (ReplayFast.packedGroup 6 0x1162043c05900b6011c02e80450092020c5f0807900ea0c145894083923a021c47c826f008e0174024805b008a01640fe877f072e128c0418918810f03340fa82a5010e0bcc48e4087923a129c478804700ba012402d804500b207f43bf807900f61af40388087120a196c054862d0d9102a606682a712020a9447e88f1101620e43e584cd1212243c225822a810f07f435e8071019a202c20d82b904de011c02e804900b6011402c877f115e01e403a807710d601ec5278ae50c32149432d81550d9206ac41c879101e203bc05480870ec109be066826f11f20a9447e8375061a23c21bac0cd04de23e4152891d03ea0bca137c91d0602011c02e804900b6011402c81fd0efe1c7c565891900e2196c1ba40cd923a07f413781a7019a05541cbc629094d0556023805d0092016c02280590efe01e403d8bf10f5620e4490801d123201c432d86c8819b011c02e804900b6011402c81fd0efe09bc0d381f500f201ec18087ad0c3218bc48c80710cb60dd436488f910721eac4908721019a14d44788d39061a24140aa88fc84df09bc48e408381062bbc015426f808e0174024805b008a01640fe877f1242007448c865b03fa248400e8071123209bc47c837514c6243a1bac04700ba012402d804500b207f43bf807900f618643648a13005509be1cb88f11242247425781fd003a01cc1378919120224142018315107e1dcc71d8375093912be2518919124209bc48282358eb208d2137c39304dd129e48c84a3803a2482201c04700ba012402d804500b21dfc35e807100f201ec32d86ca872f247451a890e86eb0db41c98403120907f60fe8920825b04b40ad41fd86ea24640fe8397120a1d6413fc235123907f613f891d0f5a24741cb890506ea246431484a303fa100c1b684a683fb09fc2ef807900ea1f8c3f287ab107607f45418af8894f01cc480807900ee01ec39b86590d9e20e441f87ab0ee62fc420081a7093b0e9424e44a384fe0e5c4828375123218a42ef81f500f201ec47c855d0f522ac43d58ae10fca20e442c84030d9e2be4480836d0cb219f42ee873b0c1e193c50a85ac872f22944874375803a247213fc1f506ea248448e890f114a19e4482827f177235a447c437586ea0e5c490449d95a623f21cbc679121d0dd60fa891d0c5e246430c85df0aba1eac41c8921121e22941d6890506ea00643ac80be86eb01e403d8af90d9e19f432c86510e6a08f4412421b8bbe112c30b851b0946147a07ec5df0c2e37a417d40bf893a275c10d80bf06ea14d407e87210e3a0cd43198971012627845ba870d0b9e26f41cb844301fa0cfc194893f1082261a24ec9d71e16158429a8c331db2099c4fa435d91ca228c1ae43cf879e1d42220c65304222c741a64235924a006448741298be217bc219886518c604a411a877680d701ac3998b1b0ab510667818734821f01ac09f813b021e11e404f412b8ac2045c2ca8a96825304a409580f08823252c4b1802713190ec605584f4839b073434a83b11a090e1e09e870a807b133c1c3803c86970d2c4ea43cb93aa0ddc1a5c01d1ced03f607e89d6846714ac5218aa7011d03ee267852b1b9a147c0b180fa81fb03f44f7821b803a27d20b7c625152a2b9a092c7011a6103f635e80bf0c7a25643168043115623b44fa8039114a0eb433c84eb135a0db44b8827b03661c3418788590f821eec570864915621f1c3ea87e1196217d40fb893f177214ec04589870db62de44de8acd038e072c1fc80bb018605a407e875b000a04ec3ce87b5073a05bc119812504360d2a0f9c2a711760f2c29982290cea07cc0d243cb854e179c3c9806705b50dd600c8ba91b2e05f41d343638e4a26ea0f7c8570d9906161b183d507a6003a0abc6d10d6502fe4fa89e913de275c29a80bf12e2123402584eb176e31844d6800b12b102fe4eb85350ee2012c4eb40bd817e02f41ae40db86620e4c208841902ae330c0c2407180e2036c53141d98e9e18fc3a8407186ea19f406d81d907963e7422089d5000e04443a78751074605942d88071095e3ebc1a886150b9a178c03981ef0856112224dc70d12c111264d8897b137e259424e8932888319f406d81d91f3a1d3c3a883dd02ca1c7c00782ef095e18521bac0db14e60dd21e8c4af0e9d0dd606d837507a10f8638385e30bc213621e8ca4f12c90dd606d8a61057229341e5837502223e744d8800709410f2e0ec80db0cfa29b47ce871d0e9e1d4443f8aed0a2222b20ecc1d906ea0f2c220437583b2126c4f741d981b61cfc0ec43618e222134528858c850f2b5458041e98bc2178c03341d994c63e7206dc1e90e7e0dd45b18bb701b60a1c37840db83d23a1c1f0844906ea2d8c5db842706c21cfc319861907a21a0425389b50e22160c29380db064a2b0c25e815503b230043868ec081b726d45db84270222036c039848d0941129e22481e906ea2d8c39f8e87012614ac26781d914be2b944bf8c010e261c3425343d183d23a1c1f0844906ea2d8c21383610e7e18cc4a983d11f3912f61e08f9e87a32b0c049848d130226dc27585830a4e21121bac44903d20dd434083d117f607a2079c0f3195d12ee267843c86eb07a41ba8711136a024c4e7437583d2278c3ac8e870c662544224842706c21cfc4e7853501261c844da83010b0612342758aa1184a300442e8337153a) (ReplayFast.packedGroup 6 0x7ee38782fb05f207140fd43b584523b321d8c9551e4a260a1cbc0c113420ebc241437585a60b3c10741fb874604a20d5c1fb03550d763128443039e0304293830d14fa312c40486ff190104a66468d1a808b01141ae4003808a000c09440bd8006011405e4373800601141da4371808a0dca19fc0450cc10516001804502890cbe0018370861f011400185a283a701140e9427f800601145e8426f8006011450642538006318a0e4c0450006072211ac00317fd001600180048457000c3af41fd80061d8a0fdc0030eb507e60018045140507be00180450f0106c602280030ef9017e001804500bd06ae0228776832b208c20f40798c4a0fd201ac07913e201dc03c80350372209466f81ab0816166439a82490cee2cc4298848f0312171a03dc15d0e4501de03c8035037206540db82a91b3e01ec44581b10816311c65c8389187a0e6c166838d091e124c27c863b0a6e062403b85c707d215fc721407785f601dc17b41b180f606ae703803482070bec46282f6819713240d8407b93e201e601a81b900f214bc39082d11b3e313203cc017006a01e400c81b700f639240d581950196040a0d5cdfd1e1614d425f843682070bcc35f40cb948a22245dc88c480f7006405f801d00e601ec27581031f0218e43b68adb07d6237c7c385af0eb2032a081c01d0c7229b203cc035003202fc0dc81b7192a28d472480730cf22094275842700f214bc39082cd0e7a2cc433b848f120d01e67c088cb1f0e032c3ac899f128e01e449740cb8de2254c4e280798a4e13242c18844806b275401a89cd13a600741548199036e010c03981a71a76040c46589a113a225344d8807915aa397203cc5f5126500d615489d30696066438584c70bee06e40ca81b71a7600d402181030d562914444807787be036203aceaf132d00d600e88690e720b343e140338b2e166c007400380062392018c389188d00be29b8e890ae2311c2c384f10e9a2fac1ce400380ee233400188d9006600bc03c80cb0a4e235445a8bb7156a10ac46488b904f600c43d38b0103f20c3c18481a7117a0bb4460403180ee23340658527116a23545db88c900ea23b438880330f8e00c42c188d113f222f46998bb9118100c63d88a6900f201d44768077119a032c29388b5000623645db88c90eb21c44018803515f6309428688dd09d61be426385df10062d5446040cb91aa23a403c807511da032c45a8bb711921d6429c8077119a00c45dc848d08fa1b6c2bb88d0819701d44768077119a00bc01a80e103de15fc2c188d111aa3c2c2b084d101da10bc55a845b0fea032c0d58c0d0aad07be03b88cd00ea23b43888031006a142c4028ab103de22f446a81ab80f2000c46c8033005e115429a88c9187222e418a81aa83df00d403b88cd00ea23b438880310a162014558807900062364019802f0f72230446a8ac30a6a23242dc8311117206ae3168b0080ef000c46c852b1486024c46a400391ca000c38788ed00eb006446a400391ca06ac2e788e500ee2334019802f1a5e20a4065800303de22e403a8c49123e0c4c4648747116907be0018d2f10521f4447281ef06020ca426241ef80ee233453b88e4800701dc46688e5117a000c19a8a768007239445e8d2f105201dc46688b90006094c460400380ee23344728b15116a1f440658033005e00c418682e905d607ec14f81a709d6000c4648b01075e238400688ec83b3165c3ec407791ca01dc0d5c61b00f101de03b88e480f714d423e407991c2007447440778e2a00cc01880350d86209c3fb88d5003214d447688e908fa234426485830a1901d603a85f70c7101d630c8033005e18d445c891f18920c4c605405d80da01bc0c2861280b7271400e89c680b318cc35285df0c1e0f440ec4049855a3552023c9a11ec22742022c921123a007448c807b121201e402c805b008e0174022804900ee2f843108075121d01ee48e807b11ea36844904079923a01ec47a8921003a246411a89050676243c03c8a99121101e602c805b008e0174022804900ee2f8448e8921003a246411a890500f2249448788a50efe01ec47a8427121613242c18d0d05c223c203cc07b11ea2474490801d123208d4482833b00ee1c7c03c832f11f101e603d88f5123a248400e8919046a241419d871f078e240439085250c32109c4858da10e62016402d804700ba0114024807717c2173c48489130e2a132452a84da80ef248403b827f123a01ec47a801d154a24643ac890480ef01ec47a891d170209fc03d88f5123a18cc03c807706020cd419f833b065223e4478890511fa0ebc14b84010fc61f2c323890914da243a0aac5e3076103c6382801a810f021c066cd35036e0472043c0b51a6a06ec664407b80f62472041c2ad1b6901ee02c805b008e0174022804901062f84490801d1232188c48780190a6a2494387868700f6297c452845511fa1dfc47c81cf010e28bc710407b9242243c00e891900322494482823500f502a629c8a9d05e501ee02c805b008e0174022804901062f84490801d12321a1c3118af9106a29a441c88230f56206438781f50b9e28dc58881c511fa01ec47c855d0e1a34543c6830f120219645c3890480f701cc444890107461cac3a1407580b2016c023805d008a01245f0844300f201d403d8019124a1a1c57c81ef1072242c3f78f0b085e)) (q (ReplayFast.packedGroup 6 0x39940ae86330682055426981a90e6a1ce4667824b09f204ec1ce848d0321077e3868968835339942b8819082ab1c2c51385e102aa02ac681857909e5057603d8e65176e0506025819080f701ec0a0815d0a6a06a44ea8dc901b7036c072824510d106a60ae801b0c66050403d852b05b218bc0d4807316c106a6295853513aa320c4458dc90cb20dc20aec15d00f614a44e9415d828201ec00d89f10352047427281df02ba087e0db8e7483bf01ec0d484e509c20474384870513e226e40a0893b00361bbc3748983043e381c072863b135206dc0ef8c9905b606944cb836d042213341d28748843f050429e807a835327c40a0807b035207a438582c9046d06e661e84f7092637220d4c9f1028201ec29e8571188e13dc61e84931971057629e8e070c75050603d853913e2006c03d853907ba06a2078c2a5063901ee00d80f1066201ec05a814119f615e44348c3d02ba06a66e0863a82bb0ccc7004141866201ec05a811d09a636fc43484f9199e372203dc0f1003601ec4dc84cf0352147c0a082a51bde1c2a0a0c01b01e201ec4dc84cf035212c4198407b81e213ec16e833101e2048c1988f8f01e224ec19886ed132e01ec4c1812301ca26a47a3857f13a6381c744824880f703c419884fb00f6048e2b889d280f701ec6f3820d02c208c203dc33108c20574152801b0c0a01ec09182ff05ee08c4036821f045e0994382811d034a0b4416681b909f21cec0a08dd484cb1c2c3f484f2846303646c28221823a019c2794123866211840ae82a50036181403d812305e205841f080d90b55048e152801b0c0a0cc417d8221024501ee1528895041a01ec17f415d8ace3b62091c1230e0a04740d282cd037233b2091c70b0bc61784033809e80f7057403d811f0246014c13742218662052c132822f071232646768389047e088442580670bc22d52117c14b054a0cdc16d80b7045e015c11f884b143a1c2c2f18230845f01542bc8011045d0cde4458b3e866327c4078c0f10e410b6621e88cb023903c600d862f0c660cc418f833701e201cc641888b1b9219641b884cf09620b6441e437189d6012c4bd838106960d441bf8143126604f437786ed0dce1ba44e7894d134226fc04d889313623974491846308ca072c2938f470f9207e42a287d706e20d3a1c0c97b00e224cc4e8813d13620d164d084cd0f9a20ec57f894c81e3006c31780f10577024c4ea40f180360cc44d5831f130a0cdc49e862f05561bbc37689bb01e2149c26889d5003202fc1b18b32855711a472440f1866e24f400d89bb0a4e0c7c4c280c10c660cc44d5862f08c21bbc37689d5003202fc36a80f9166615dc2ef8b3d06c6049c76c401b80361c7400d8b610036298c078819085531c344b5426b8e1a258a078c01b10da0d1407882d90e160aac00d8a6301e20d1416c870b05760aa41358439149e01cc33184eb134225ec1d289b115d224ca16cc7070bc6178403382d909ee333c39a4345951e006a15dc0f100360aec547843c8577006c143ca63032103c61b284cf09a2006c531801d027a1ba415d80f11762293c24d84a113a103c6267801b068a0aec29c8f59099e006c1a282bb0a7203c40e28a63003a04f4373807309d6026e33189d1013624cc4d0894d007e0a1a1a2c71d00350d0e26782ba85d30d3410886548037006c750426f80ce30f413782da8037006c2f185e100ce1c144f882e909ee34046e442e98bc61784033870705b33694434426f9b4a06f200dc9f1003603ac405870908c215e421a84f709e216dc05a82c9089608de623853c81d727c461e89f10123311c4e9401b93e21c2c08e826f003630f416d838109ce212c02b823f034a077c0f580e50685006e13782370e16133c4dc84d1138e04744f8813d0dde1bb437386e90af2006c0e281df033607ac4aa80911306265c16c84f9016a24ec060830d05d21f243e687cf0f961f5c55887f70fc6274c70380e513d626a41a1827b16020e941b683f901d60d3c2a287fe85b3139463c82d9068a14dc4e9401b8e16133c00d426f8e16133c2698d6d023908de38584cf09a604746b684e909a2271c08e818b099e11844f888a30dde1b9c3748c7905b6326416c89a906da30f44cb83010902124c1b283e90576260c0e2819b12aa0e94289810f0f921f344f287d7046e119c137834e87d7085c137421d9d0a08721bfc5b1001e39cc3a9413d827a0dfc750801d0e1a189c4b543dd87ba0f7e38480cc87bb161c4e9437f827a0dfc31383d19b8227aa1bfc619003a2a3c5264365823a133c0f580f0857704ac08e42b788862ba2153c94d0c5a27420d1c625139904f609e861d13bd04f64f88e650c56189c4ab8a0513d904ae0ef83e8822f0f741f840d58a52035203cc9bb1a3e01e415d8c16822b1cd439b857914d502f610a82170179043e2f3865480df01c455d406b80da045c095806f002e04f403582a71eba059408a406b827a01bc00b811709a2043c2b3842718262a5c035846d056e0dfc6dc86710e7504f603784d11ef611e42f28c131b56088c741824b18d104566158a9680df045c0378a970ace043e09589d480df01bc09e84d102ca058c2a7810f182501be268813d00de2d140b2811706d6068c08a410f822e0d945a584711c1a043c02b437f802e01b42688dab045a304c27b8c6908da36e409d837f0741) (ReplayFast.packedGroup 6 0x26bc4bc852f02ce258c4e48a5f027a0dbc4cf4167817e1c444d7871312f20fbc4df41418d7a26fc0b384550281059e08180bf00c609ac208414180b6040c4df80bf00c6252c4cf81670ece270c1d689c880b727240a0836d020613ac4df80631296016c1c988a512c609ac4e181b3005620743e28b5f06020c4c390853b126105061b6810309d626fc05f80631296267c0b3814112f21c4c4e4805b0eb221543b387e313861efc33c885912c505061b689c9027b040c05f8167133e13ac4df80631296016c00e8bb904f61d64498831507f61f8c3f287bf107621644b18679138601c47b5410382062722096c325157a0f040968df0820712344df40fb817e04446cb80391739025e15680730bbe12a42d5866d03d608a468c4063812e0b84498403799ce00dc0314097937e006405f8535111e1c8438e833b06520cd430c86350c66267c4bc896304d6271404989c10eb20a5c4d786470886272404b81d281d7016c4e440978222006401c8b9d017d01de0f787a303a900de6b883ba801b00dc4ea8037001a26147328ab900ed006e1578102801b00dc7328077006e006c4ef8097001a0b7c075893d13560c2c07d801904da1b5415b89ba81f700dc4ea40dd8922035e3cc80fa812f00dc03b845513a90036006803700ee39942038956801b03ac01b80770036003437786eb127a26ac4ef8d3113762a9c732400d806e006c4ef813d006e06ec006807700e203ac16f88a90dde1bac0e78b1110521f446358140801b06ec07582df115200dc03b801b027a03744ef82df07da07d4376809710521f4442184eb001a1aaa04bc9df039e0b7c0fa8e650dda1bac3738b110bfa19f421c874f0ea2059435584cf0a5603ec006851f00aa0e7c06b837b012e32ea06ec9df039e1bbc37580bf1cb2037463541bb837603ac16f88a903ea00dc03b801b027a118437786eb0dce39944ef81cf04061f243e687d708d62c442fe867d087207cc33383ed05be1bb407d86aa83e70fb416f86ef0dd2193c32987070bca179c108814b00ce0b6c437836d041602fc1d7834d09d6089c0f9835506a608e438d8b8884170db432986ef0dd211043a8835309d5080e0e7846f18d60e8c77780be837700dc03b83ed055607d416f801b1d5a050623480be81d701dc01b84511cc900de03b801b003a03ac5d8814108a206ec1018019177200dc05f420380ee05042288190806f1ba43868036837701dc170814181d6222c0a0807682470ad472740eb8246006c03b80eb041603340dd878f0746109c00e819100e613ac45f8a9d15b618e403b852500e2006c4d88231139a0a9437786ed0dce1ba4221841f1042209c3eb87f70a1202ec53c82031c360db41a78545137d08c64e6813d02a9048e03b81bb0245082e03b801d0036368423a42099b6e1cd2075c077037603ac6d08209015201dc00e81bb01d614ac1048ae500e63684213801b027a274427580bf00e21b9c105846b10be204c4d0420b817e39dc37389cd09d614ac26780710dd617e42fd8439038a2cec28f857f02c602ec5f485b510ba1a5c3e588891e461b6c3318f490ece3ce2104c077032206ee00e85710a6a123462387350096092c5988771176e0e72075c07701d6048e08a819101b72edc06d40eb80ee109c5cd80bf003a01c400d813d0dd239dc2a9885d10461bac3738eb71361033600c878f003a20ca03bcea113e20f4403b89d280f7047427b407780f61af403b89f10036277409e8571188e32e41248c3d0736222c249848f13ca033433f8587046e13c203dc0eb0d7a01dc4f8807b138e006c4ee813d13e61a1c4e98571049226a424486371372133c62785290a5a13c4165893b0082048c39d82cf05a60dd4105825d198d048e37786e9092630f402b81bb1d7609144c18209061607142d340eb8d7a27c40758265081503ae4f88dc900ee03ac4d4832d04920394148835e81d727c444589e50d7a13bc6e480770036277437683ed13a615c472a8493091e03342c384f1127614a44dc81890eba3432066c709023a133c066890709ca062410f875d1c8501de4f8801b13ba255409187050e120474267826f054626a41648dc113d603ac03b89d31116372439c8e5513ca123c33f823108120bb478c8af71bc61a6c2e340eb93e237044f582a31352048c26789b90e0a255400d89dd08c203ac166841f104620e45be89d30cb232e2166c67d0cfe2794335864e85930a8c09184cf137201ec4e3801b13ba04f44f982c913d6102c3438488859327c470389d2854727c409180e504df0a8c08e412393e2048c132c9d3049315c4072412392aa27c409182490e7227c400d89dd13a626a44f98389132e0ea41b686e71c0e161c4f5840b12761a1c13d8813062a33c2124c12313e2006c4ee813d1b8227ac4e98587188e32e461e839b1116124c24789e509e219fc11bc5250a5206244dc85c70afe0552091c12313e108c64c189f10036277409e86eb162220a43e88e7d1f1e265a0d4c4cf1859057602a857c80f701ec4f841558dda1bac5e4407b99063a8200dc07b1d4201ec00d85350321006e00d8720829b177c5aa401b82ba01ec00d8e650c5e18cc23081550e0e1c240a68341035206442b8848d033908be386895e835303dc0be874d14160d641ce414d829a39920aac07b1cca05540a6c32b029a06420aac01b00f6)))) (q (q (q (ReplayFast.packedGroup 6 0x4142a584610cae19f40fd80a48357061c001801d017e1ca403885531ede09dc2d4885f072a20ec7b64187800600746b04183830e060a045c08b195906362678b55183617940698ec50f11053e20c8094812f27444d08965139e294c4a6407b804200e41a5403d812a109c1568039007a21a42bd8121071616ac39b85e9047e0da402e8014807b109c010809517362dd400e811102e200e473b8ee7007a2eec15680730e6a053c32c8b31012e061c0c683a300f5025600e8094812f007401089d08093012404b41838a7e2e6c03881710e5239dc26a85531e6e10ac03881711cee2e6c2a981c11e6d01ee0e08329030634ac03d418d90be20ec0388e770d8e09c442e881902e201044e78153030e07041948b6d030617bc27b81a71df604720c3c85d103215920c1cd371a3a17a42d5417b96da04444e684491362186c17084a082e302fc4f9416f88ce118c0d541658d0a3bfa0b1ccd915d621f2090c57b0241057e0af81ba82ab0f3417e8163019103ae07589c682930f0c0a4412d99b23a9c1e786af001d04a608e8aa90441049e0218b08824b063415082e4823311140d680950ea61ac434d40fb85663bca07cc6550ca21aec2568d4881e7033c4c140ed86a20332067c02112f5032643c8a408173000c4f840a593ba028e01089cc813b0ce40bd408b94a223ca044cf930849020e471850480f31abc3588df3022e003c50483670f5e32cc3d2852280cb045c02dc3ab089a1ebc4758522809734a41928a6f01062af42598d5c807b18645408a4c8073099c1c1812c8043000c0258019017e007429d8a3501162ee40648c610e422de4180833d084e016c07d8021110e08bc4ba894712be267414b81b30992160c48d89a5075a00e41b684eb0db62d7c3dd8a690f8e1e143a5876b0d1a1a2c06280c30079008600e80c91f0614ec390833d06022ee40458f8518c228d4246801900b602fc3ac8b79003a13ac36d8065128200844b0827b12d20eb4656836d19e1019638684b480431a0431e802112be0ea43ac806480d719f43b7807080bf07741da403d846a07e2001c05f000601e406789d48007000c03c852b0e3a18d403c80890a5611a4035800300be00dc05189d50ade060c21c87210daa277c30e89850b9e38d449e89f512ae0c340e7809d01f20a7c4cc803d1b16396441481290fa215fc5f182ea81470374119409d80d6261402f89df039e022449e830d00f200dc2e7846913ea26ac4ea8c6b0ade1f340c1846b0872362a03cc06b130a017c4ef85cf08d238d4044893d137601e44ab812506b901e60018635140d01ae02f89df0b9e11a471a80030d7a022449e89f5114e01ac4ea8ab919ee25bc7328e8f1496255c01f80791376347c293816f085e10c42198f0b00b60d8c26481c916ca33a43f5829b053a1a4c22e822b036901e600189d519ee255c02f8ac313562ae47478e6512de14d404489df099e023c21784bf15ce340c40e87c510b22d544cc406b822238b46ca82ad07b201ac2688d0f0ad236ac1be8c1d0cd2088c08c8653056211dc007405f800632544ea4003811224f423489f5114e27b402f89d51c9214d4561845514c61c844c2896f1cca1864180833b0e260a5c4ab8e8f057626ec060803f0a4e302405080a3014a03b402d8d97099232bc40088051012205c57082e315621e5c12981ff067e000a02fc2bb13da022449e846913ea26ec38889d50172255c2ed807907da2b0c22a898512de399474786d9007e149c06082971812348c05080a5039603b402d8d97099215dc079810d077e05c402f879e80f302e403c8089024e0b6404e41278172275429a846913ea26ec3888079011224f44c28f890daa03042ef85270aee2724268840d167a18f423486d5130a26ac4fa8711011224f42758e7b099a1f2c42e8cad044a36bc093857f09a203b41db8e2300cd02e64ea80790c66298a03cc46900f2022415d86fa80f313444f689df0c36173c234840f1c6a022449e89d50126158478589bb1a3e10bc619852700f2255c05c85bf159e055205ccf0b0a6a196471780b914e21032044c2e1177602220a3c1650a1d027623489f503b6075415684a90bbe245c67585ab19fa08a404e4089976e022417980f99356255c4c289df039e11a44fa871312de0af4699408990c611a44fa89850e26255c179862f12de399474789ed01121c14263870909a204742698d971dc2279c5db89ab055609ec730830304520db45fc8b2f030e078a044cbb7130a0bcc4b7829712ae0c14431862f13da3a3c732846913ea1c4c29c80e113561b5415580f904f639842ef8303070e0de404487a90f921f8442d86e1080207140a3821b137631d418740898c5e27b430c846913ea229c40b8ae10ff22c5c16086f70dfa028427984f50abe10bc43a8be70c12196419f821b0172094c02d8363011215220eac2ab00e23dc2053c0a70825074e35882c50a0a181a0ddc06d07b63d720b3c7b303f1054e006847a800b00140eb4141939a27444a6881f1c9904f60a989cc824315e443485671b7204846e9410387522e82075c05b003226fa031c6391755016e07589bf017e04f40a087591392267c22a89bf00b60eb44e1813d020613ac07d80631296258c13582990056246c40e84c70f8a14d4031894b03661c8418082c101422f9209ec10309d626fc05f87110e26) (ReplayFast.packedGroup 6 0x31cc19f849902d606c202cc021003213ac4d0804d017e0ea41a58063003a253418a80591d0225940c8836f0366373c13d806b8096274202cc021003213ac4d0804d017e0ea400e894d00c6038456589d1054e0164067871301361d9c0e289cf0a56133c01e821b0b65016600e84ba809b012c0108a7713621c7c00c84eb000e03ac3988063134200744a6831501c2274402680ed139e01c42e8800b12ca0b6406789231cba0a7c08987c9001a3bda026c639003b035c0258021136200744e6871500c600642758059065201ac00380eb0e621324001871f0e42186429285cf08860134740819108ae2bcc5b2404d936227342218619000e03ac264801909d61cc439f89d10e2a224c4458dc9009a273c06680f90cb2125c4108827105a1fdc50d88d30a12119c05e406b803a006427580bf0e5600844d083a90696044202cc01d004226c403180e1003213ac4918e5d0f96217402c80bf06961cac7154059803a000c01cc01909d6001c07587310042018c49189cd01c200e42e7888b0891007601089b100c603844d08893003213ac319801d000e03ac02c87310992273c38e86b91526149406789231cba3a044b2865f01821c643e487cf06de05442c087d70fee0d341a7821702161f7c1b9401d800600844d880bf0e22006427589a107520d2c319806301c200744e8806b084e16f4075885d0f96397419485b90a4a15dc04580bb087219ea035c7e70bbe007401089b1017e1c441a5863300c603844d0801909d601040958089019e39741cb87cb01d6217426b8b3900d61c2a044c63306523292035c5df003a006433e806b01121292031c021126602a4215802100c6000a088cbb51c5604f442e40a9804224cc054802100060444031c063139904863878bc70d0e2f2c4094111804224cc5dd80cf032200844a68003003a1bc401089a112ca0064275836f04f606cc0058303139e05c4076ce2904e5018e01089330bee006407687c905c2018c59240ed95c20b8400e85f70042268400c84eb129a374442c896480c700742fb8062815b1c540c740a38886022a039c21307d500e600c80ec80530b7c4e78923024500660018073015a008400c80cf01460a5c01c8121101a00a4088801d084e34fc1e3825b00e203ac2af80bf17360e8c4e8874b10ba216c41187f902ae13242a3800d16da35ca039c02100e62682056c003015a14e4010807313420cec69f835f170d02b601080731dae2682051c021015a000a04bc1970cb901ce1f680730042025c02580ad0555025e02582b900e60fb4010834b000e048401c802900321ef41d1817b13a101ce0258021024226c40018029012e090407584c90146274430d813300e200e45b680190242203408880cf068e01cc4e7896503220a5c3cd82e30f062c9c41788390f92208412784471f1a09e464981d102ce0862099c0290cb238bc6b389d1005238bc0398f350e1a00640678297012e09040758071014600e45b681210222196c30d84571369025e0148071014600e45b683ed003204844068111019e358401081331c5e109c03980eb1f563cd426482970e1a2a3404b8952826700e46b0802900e20064090880d0281028e01c80a28243012c06b803908e9035e6d080028073035c01c86590e6e000a06bc0390cb2082400140978cb6254201cc04b0052000c2138097004200e406b81110032033c0758a4d0241025e0018133005201c4010803901ae025c2678d3d0a56035c00c825b06ee0f941e18de5096104ce01080d700321a9c09984cf0a56137c1e58e7713aa096c258844d029104ce06b8a4d0052008401c8111003204cc0674105820a25aa099c0eb0243259407d810593c626dc22789530992174410040d78072041201ec52b099e00f406b84f4820b000c2138da1091a10ac319871d050e149407580290222006406789cf12ca26c449982970ba21c64060844900f60e8c2bf8753173503ee25089b0815b01cc4b24095892a0a3203dc4c91e5a141a025c01d000501265d88002807b14ac36e403980e6000a014c17d0005006600c8025884e000a00cc00300520f5c00c8f9702fa025200cc02907ae0ab401c804900321d44537886902fa12cc0af838b0a06009404a40198092047401c802907ae012c00c82ad02ba01ec09f803d11122acc0ad836b04c607c450e8f5c80f70f5c15688f715e204cc0ad82ff04c607c450e822c809300e41568121000500f609f83a0807300a400183d700321d44537814f02fa074c35786b51a8628241284029800600f4039807b01d600740248039005200840c189d080f710ac0e0402980060ab401485ab007a1784024811d004214ac0698a2d0a3e094460f403d800601ec295817d007901ee72f8003004200a408e807b007201cc00e80eb017e1ca415681bf0c722eac08288bb01f6063443484f309e230340568eab056200447a783a306a638ac467885d0cfa04f6411813c820b0ab42d580730bd2108c047803c81f70e2c3368223049a087414940f9939e27344d885d71d6d00a607c8003005236841948bbb003500a607c82ad0006048403d803900e60074010802900e2025a014c0fb1eca3e6401440fb8bce03ea07cc00300f600e400e802101d602fc39482ad038a07ac0cf819b03ba1c2c2638c29099e2dd40c381ab1e9a03e442d8a1f0ff22cbc1c782f505de)) (q (ReplayFast.packedGroup 6 0x3e3a053c0b50192055c02580a718660634075838501be34b20bdc0c902ae0064152830103720b5a00cc01902f60f7c2c3802082f705ec02c41978e22162c0cb418186da36e41fd83fd090205b60b6827e825703cc39f80930e8201d46ba40f58c3a1c9c347870f02fe175c77888ef009210bc267852909e103b639a87390496057c0ae8a2b1e3d03764058dc500cd027605c8021013a03b40c080dd01ea39a439e82851049027607680dd030204ac04e80b8832f10fc285409d851602720c0c0f3032e011a095c0dd01da02e401081a3030214dc09540c5818a030c0224119896e1a2c362811883630254535419f8302067c33941ab8b9e1a1c5e1419f834619dc247819e825720940cf812b091e015a0d1c285049639a20a0c14102bd067e41285ca813b19bc52b8a6b0139066e2c18465087e12dc64887ed0ed1065e183803c832315fc0ae418f8bae110c214417f8042196465c80b880b7016c0bf4147899e2f6a04bc29701e501b6036809700b904f60a3813d001d052639b8735029229aa0c6c15f1d2a03aa0c3c5e30bc202aa0c2c04701e603b414b8da883070294001841e81070ab41c4831c80b7045c357808300b5026600d809905f505fe04188810eae360c5b9800e82f703cc184806482f314dc06483f282e7213c585860c82cf133c2584163809e0a0a06aca9f01a903fe1eb80fe802714fc00940158a7e005208fc53f023d03ae2ad80ea82bf1554075415d8aae03aa0adc47301d5055e2b380ea829f11b407541498ad603aa0a3c5a501d505062c880ea827f163c075413d8b4203aa09cc47101d5032626880ea817b0f340644001800202f2099c759173104ae029817e82470a3c26041218aea341a08dc1171b450466388888c80bb05cc02e41158e520eca088c7170dc904163948b3480bf0acc02f40ff99c6046207dc2ad030903e6672813881df369c0a380d1064e0bea00fc0d10dbd000e001801e81db000c72540dd80060ec206dc0031d410246001809080eb000c03a40458006011206bc0030815033e0018256819b000c08d40bf80060b72058c0030a8502b600184848153000c1ad40a7800631c204dc0031c6d024e0018e6c811f000c71840898006387203ec00310e501e600187f280e3000c709406b80063502034c00317790196001895480c7000c4514059800626a2028c00313c9013600189ea8097000c29e4049800626e2023c00312d900f6001893a8073000c31b4037800618ea012c00313ed008600189d28033000c4c18c211351002e00185cf00ea26e448a893a800f000c4dc827d0ffd000e00180070016115406d8a3e800f0094025802101d6011c00c800713a100660058bb113a9001e0058325006e2a9401c80070032259474089b1129a273c264891b0e2200f40b84047801603ac0018bb1006e2a945268039000e045432c80fb149a00e40038105019d00fe0538416807b002c53083cd02c61d443048154807300dc0058007003213ac29584cf1486024c0018bb11b42297c3908071019e10141808319017e0ee43898039151228a4416800d055233cc0ef4039801614ac0018a5f006e00645db803d01421c841808405148636845d8809302f225944e8819103662ecc2b24037804a00e4295800b007e297c01b403f976e002a01bc52b011e037401b4039804203ac01c8019139a3a044d889cf09921c54221803f00d60644603403f939a002c1f681a30c42011c4a640398092002a003c01909d61cc439580eb000e05c2014c00701d5007602880b100f9002e010801909d6224c4d0806301c200744a68315009a012c4e8800b136200a418f80cf1246397414f871901821f243e787d10fae1e543fb800300b2001c07580390e620d44076837f139e01c40a18dc90cb20a9c04d803f0a4e1f7c0348345038e072c07781ef07ee20440fe4059809a00a418f80cf0042012c4e8801909d6018c070800b136239743e5800310ba1c6449180bf0696230c2de8d8d173500a6010800b1362007400c84eb005202fc1a58711032228a2014c021134200744a6801909d6001c0758731001626c426489650052273c07680ad139900a60258021134200744a689d100320f14275400b8042012c4e8804d00c6268400e894d01c20064275802912ca0d0402c89cd024205c4423800b139d016600e8029004225944a689a10096274400c84eb00b202fc3ee8bc680b3013400e806301c200a41a0808300f201943ab4029803213ac026831f019e0a7c010801d129a268402589d100c60c5402c89cd0052222c0014059809a018c07084cf063e00f416381e90e150136010806b0042013405f805913621c4400c84eb13420ea4395834b00c600744a68315112609ec2f98089106e127c42681f9036202a43f1883918e60cbc19f84b916ad02a602c8021009a0d2c05f801909d61cac4d083a913621c44044874500062e6c00e894d0ece273c35e8e2b0afe2ce433e806301c21f2c60c8e5c8113007401085f31342253400c84eb009a02fc13d805913620ea41a58063062a038442e88610f561efc3e5877310b239741fd896506da03fc56981a703ee071452288db00363aaa02cc01909d600844d0804d017e0ea4395834b00c600744a68315112601644e6870f0c3e073402589d1176a09ec409885d10be2184411883b0ee6213c7c586cd0802) (ReplayFast.packedGroup 6 0x3cc00d817d008e1d041b7872b052e013403180db019a009c02584c7019204746568b0f0b062e840c5885d10be09a40d585d30f7e1f2c41d80c3000a17ac12c404b8a6e15c42c284f1014230cc15f818d1afa1eea00dc297009a0144647885d103201bc0bf81530096006c0a3404b809a0144647885d0f960b9c393806f10b605fc0a9804909960134647885f107621743e588190e4e033408c8165024a031201acc331a061952018c571000e00c40808ce307c6010405f805901e605c401e8047009201b4060829500690106267852907e500d606480ec8063024c2b88007015205c40188c4f0a52006426784f10e5202840038047009a00f4079805900c6027406d80350e760db409d80e3030a347408a849f15c210dc3f0818100c100d6667841d02cd00c6003804701e6013401e80bf00922d6406087c90f9a1f3c3e58ae10fe21fdc3f1885d032e323c0288007008e03cc14b804d00b2018c04e80db019a03dc1b683fd057e019c074843308bd007606485711b7228ac5f58c2f01d500660648571189e04fc606815c800f001c0108019003a012c0358c46803300842b8888b0032012c0148dc1188e00c40208c9d1caa13bc1b6887b0cb2123c24080f3053e014406780348097012c003406d81e605c401e874101960122020c041193901ae1528c3d0af20e6c64e84090926123c06a89070312171c2ce859f022e046c6a48e971b0a036475584f680cf0fec1fe816b02d9016e24581228087056c0a04041816a14dc2c38039807213e2003c88b000e15c40104007800e008402080b501e214dc61e84f909263272020c007004200f46e08c47019e0e243a0839b073230f40268051054a010406680430092016c0148cb90812132424789070312171c2bf84b30b3e343408d84150149016e024804d02fe0144152805902e2022403783a91672054c3b3885d00ca2064411831b0bde060c0d38ca8808730f42678529012a327201cc421199d001e44580f3003201440bf80cf000e05c40148dc1004215c465c8c47006221ec216836d187a01d42408493091e00d405a8588806b01641d2872d00c600f448385290092133408987c9001a2ba43eb882d0c8a10ec039834e805b14746b1851a800f05fc02880f300b2026c1d78dc1009a01bc6478fa50ece054c42e806510321f2c3f68021000e0f7c2c340078ae21184079803d005a01243238701000e15fc2c180c902bd00b60bf8051099e14a4278801b885e0334463401980320a9418080590036008400e803d062a019409c802d0602006402c801b0042007401e831500ca010c1528c47006a39ac02d8dc10e1610240f4803904c2331a02dc01b0097008470380d6806b00842b88389071a2f5c27b401d8ae20bb40788537006a04a461e401b80320a94180801b0176007417680f1048e012c48882fa8097007405a801901e20bb41238869035201241cd8c3d0106038400d80bb054a0b7c18082b903ea010c0db831709ee1f4c21a878b010a027c0638143023e00a4053401d80b200641528301007a0c540328139003a00b661e8057016e0b5a00ec3010032016401e831500ca010c09c8869054a00b416b84f709e60e242498741003a00a465c80df009500b6016801900b200f418a8065027233b2016c02d07120e34180801900b200f418a8065003602ec1068139054a2d9c05d82f9194600e60208039041d00b600c8059007a0c5403281390211007602c831500ca05c41d4801d009201b4033401d82e2006402c801b01760c54032820d014a039c05180a680370064152801d00ca006c043802080370064016801d00ca04e44348dc10052016415283010082006c02d80df007202dc7a0812e803700641528301003a0194021870b0b9a37040668029009202fc264801b038a32ac035401b8602006400d8041054a010c385813910d2370417d82f7141e05840e18d850072180411084090095010e267811d07be006e0ee801a803b016400c82a5060207d418a8043007a0bb405a80f1003a091c0de8c3d10d2066438580d109f214dc01040d189c6124c65c8c5a805b016400c82a5060200b402484cf00da1c2c033806507c212ac18a80d10079019e0ab84cf00320a94180852d00821ce41c48c3d00ce13dc10f8c33086a034c0af82fb03c204f2033c2a5071a0634082814f00cd01b6267801900b20a9418080df016e02d401e8041062a019409c8869021e0e242b688b105aa004406e8b3700da005209cc3991d75043e02c801901be02d401e831500ca02dc1528301021e0b5475d81b7025f015c0978128821f016400c80df016a00f418a8065099e0c0461e838d021e13c4097c529004104160ee81051a55043e15284ed086a04a411d81dd020b0bec103816104be0f9a06fc4cf054a0c0473582d7048e0e2461e839b10d206a427984f7007a10d418a8065043e08ec0698e3d023e027a016c17100b20064152830109f61c440538583005a149401080bf0ae2021c17680b5010603c427c886f00ca052c3a08c3d186630942498e0710be043c026883b00a201bc7b5402d89f60a94082857707460ea43a0838901062cb467a82d705aa2254097814b005a08340088002814f05c438884fb00b20c040ab80c902f602dc05a803d062a01940538e07009a037c3a0818d075211847d28051002204e461e40df82ae))) (q (q (ReplayFast.packedGroup 6 0xef400a401d8012008200ac0770161001600080a50b9e00940078049009a03cc01180510cfe00140b8802909921cb40058047052e036c778400b80060e4c0484005800202940118051001e01240108727009a19fc07985cf000600242b884c90b0634fc3a0812b0222003400f885a8003008400a80cd003a011c001802d064213f43a08299025a05c400280db001e0124026803d017e002c0bf8051019e01bc00484c90b0623bc0cd800700f610c40004015801614dc00a402d803a000c096817101b6003c024800b00a2033c0378727001215c426485831a7e04aa008c01102e1009e50b800280472ec4001401f905a090a007c00f004100760118002801f14a4267800e80373a9c5328c6f11063a3200cc00314820f343a884b3002e006478c86b70d6a007c14083c91ebe214200cc00306420f3452087510966211c6ad83ff174e350c0ac80f905f2342420981a10caa121c535401780060c84520831903ca055200ac5710006067c39a40138ae20394001400f8ae2000c62381b10e69002e45280028013000c2b88d3f176203240a48c47049632d4535818d0511001e4188642800b1cac1d34003800603dc0be8007000a0084744839d02761114202809d1e4e004401480db003603cc02c8741009200f405283a50e62173c08940058006001406b81010041000e0018007004200440248009014a01c430e84430016013c0078012801700a4010801100921324028872d0ae2001c06d8047009a067459380ff012d00260108571019e05fc02c8007008e226c004887b033a2a6c0b180648013137435781ac8007001401080d719c60f8c0058b6d00a205c40528003197215c400380db008e338c3a0829901ea131c30e8a570012115c02080488017001c06d80050042035c67183e300b2011c0bf8741019e2a6c14c8065197218c41a1817119c61d041d48a570012002c29285370a520224024806d0b0613246b98b650cfa10e4473400b94ae15c45f284f1026a333c2e5841d0da622ca004c571002a311a002c021000e15c40028009009e311c07f8e890e6a111403086768013002c02080088017001c004810119c6002c0bc80db002d002e00380db0012338c080800b0192005e02c8171008e01243a080cf0532040a005c00701b602240048ce302020f8c2b8805902e2011c0248741019e0a641b783a900162e8427b8c3319c615c400380eb0e7232e409886710739003e2b8873916ce32e2004c0050012005c2b88529099e13c44fe841d015e23ec0ec800f189e02ac0f38ecb17be03bc2618037030e184200bc007000a00246278529099e23ec6c0801701b600642b884f1085e028402d80cd0b8615fc02c8171009a011c01e87410e520c4414c836f075236a43e087bb15c2192453487e10e8a00ec1fd86f30d8217b200bcc4f181a15c429484cf09e223ec1568b5500b6108c68185c300a600cc69b81af06ae0f4c15881ed0bd1002e02380a1007a30341888da90f7629a465681910e8900260448005000e018c02c8171009a011c02480090e0a1c24064811d0e52160c005874105320dbc1d48c250266217442d80650f7e1f5c0ee807d069a042c10881a5034e036c5d08b5f0586094c188878700fd002e00380050192012402680db0016005c052844302e5005e06680c9023a005c42e87ed0b061c24263804d06ca07ac01b8327172e0e441ea80bb195e143421c845301fa296402840178b061ca426a8f4d00dd002e08e8017009203242c187290e121c1402680bf116e02941b281eb006e0264102805f034a05fc02880cf00de08443218e1115f50026003817100b2001400480590e820ea4003804706de1cac14c80490ae2036c00585370b0a13c40598c33031a32b45d0885b0b9a033c3eb8a0b05d1002e00380db00b21d041d4804706de1cac14c8049009a02fc01e8311001613240458cad17420544046810d087621842ea80450ee6064a005c027001500262b880090a6e37ec2784009819a036c0248047009a05c404480bf007a002445b87290b061324052810d029a0d845aa817f00a2178c2f08afb14b22e14042885d086209d44488044801315c400e817d0e762cc400440278ae203dc00a8a0b0e69005609d813109ee30cc075400b8ae2001c0ce4009855a002c02a849309ee303469b800880170ab402b823f06d203ec02e8c0d19a6005402140058ae2001439a8c470022002c5b3810100f2001c009c09d0036004c079401b8ae21cd429b8039005d004626785290b3200b2005c079000a15c439a8c470052001c04e805901e6012426480111e4e282c50f866b014a04dc06d874108fe1cc41d285370015004600380110027012405f803d018200a4028872d0992011c14b80db019e063c48a80a50746226a008c02f023a1c2429b85710e6a3a2401480070cee0674598848f024217040bb859d0d36004c26e8a18800b00c429b80e1000e02742b880050202338c0bc840507c61b6c031805901e605c402380510e82004402481a90166295c65c401186de32b42c1885d10b6217c43082690f961f5c3b980c318d6391c1a683fd04aa041c0a28217042605a40b78691087e31043bd40058062024c003809d0ae2016407980a902e2011c00d817d000a01240d4814701660044505839d00c208f401a4005800e011c02c8031015205c42b8809d0126) (ReplayFast.packedGroup 3 0x403283130002001403281b3004e013437a86e700060244034836d16d600aa002c00b0006008400080db0ae22ec469f83e300ca011c034874103660a64013804d001200ac48d8815103a132453485590f8a01240088c4d00de090c0508a1b0a820b0c1a4874a8003000c007800100f20224038812d002d0006013800f00060014000817100320f34429801b1091000600080a5001e0124026868700460144003800d0486065441740078046000c002832105be000405285cf004a003c02481f5003a13242c1802109fa1d040038013008d001e028872702fe0134052868705322eb459380071ae620842238217042a)) (q (ReplayFast.packedGroup 1 0x2b4040802080130014003803d004e00040018009025a0c6466c807906460f3405e8175007d002601080050126001c01e80890002049c0014007808e) (ReplayFast.packedGroup 0 0xb90016001c01e8009004e00140008003011e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h36 h48 h50 h60 h62 h100 h106 h114 h122 h123 h125 h128
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,Z978,Z1612,Z2621⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3910,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1194,Z1905,Z2808⟩,⟨⟨Z578,Z3987,Z578,Z578⟩,Z1375,Z2181,(R u57 Z2928 57)⟩,⟨⟨Z784,Z4073,Z784,Z784⟩,Z1510,Z2393,Z3385⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3786,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1035,(R u65 Z1675 65),(R u36 Z2653 36)⟩,⟨⟨Z421,Z3932,Z421,Z421⟩,(R u57 Z1231 57),Z1979,Z2840⟩,⟨⟨(R Z631 u69 69),(R Z4011 u62 62),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1406,(R Z2221 u123 123),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z835 65),(R Z4094 u48 48),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1533,Z2419,Z3500⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3833,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1095 70),(R u36 Z1752 36),Z2721⟩,⟨⟨Z484,Z3949,Z484,Z484⟩,Z1293,(R Z2059 u100 100),Z2863⟩,⟨⟨Z682,Z4032,Z682,Z682⟩,Z1422,Z2287,Z3232⟩,⟨⟨(R Z896 u114 114),Z4134,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1561,(R Z2482 u128 128),Z3568⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3886,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1146 71),Z1852,(R u50 Z2765 50)⟩,⟨⟨Z527,Z3971,Z527,Z527⟩,Z1336,(R u106 Z2144 106),(R Z2909 u128 128)⟩,⟨⟨(R u71 Z729 71),Z4053,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R u106 Z2356 106),Z3320⟩,⟨⟨Z929,Z4157,Z929,Z929⟩,Z1581,(R u121 Z2528 121),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1000,Z1619,Z2627⟩,⟨⟨(R u1 Z373 1),Z3914,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1204,(R u70 Z1941 70),Z2813⟩,⟨⟨Z596,Z3995,Z596,Z596⟩,Z1380,Z2194,(R u121 Z2944 121)⟩,⟨⟨Z791,Z4077,Z791,Z791⟩,Z1514,Z2398,Z3417⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3792,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1048,(R u65 Z1682 65),(R u50 Z2660 50)⟩,⟨⟨(R Z446 u42 42),(R Z3936 u62 62),(R Z446 u42 42),(R Z446 u42 42)⟩,(R u121 Z1251 121),(R u71 Z1997 71),Z2845⟩,⟨⟨(R u6 Z647 6),Z4016,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,(R u106 Z2250 106),(R u57 Z3117 57)⟩,⟨⟨Z847,(R Z4099 u60 60),Z847,Z847⟩,Z1538,Z2424,Z3509⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3840,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1102 70),Z1783,Z2733⟩,⟨⟨Z496,Z3953,Z496,Z496⟩,Z1301,(R u57 Z2076 57),Z2882⟩,⟨⟨(R u7 Z694 7),Z4038,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1430,Z2299,Z3236⟩,⟨⟨Z902,(R Z4138 u62 62),Z902,Z902⟩,Z1565,(R Z2486 u128 128),Z3574⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3898,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),Z1880,Z2783⟩,⟨⟨Z538,(R Z3975 u62 62),Z538,Z538⟩,Z1346,(R u106 Z2152 106),(R u57 Z2915 57)⟩,⟨⟨Z739,Z4058,Z739,Z739⟩,(R Z1479 u125 125),(R u106 Z2362 106),Z3325⟩,⟨⟨Z937,Z4161,Z937,Z937⟩,Z1585,(R Z2537 u114 114),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1004,(R Z1635 u128 128),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3922,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1213,(R u70 Z1949 70),Z2820⟩,⟨⟨Z612,(R Z4000 u48 48),Z612,Z612⟩,Z1387,Z2201,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z804 1),Z4084,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1519,Z2410,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1056 u69 69),(R u50 (R u36 Z1696 36) 50),Z2680⟩,⟨⟨Z459,Z3941,Z459,Z459⟩,(R u121 Z1258 121),(R u71 Z2003 71),Z2850⟩,⟨⟨(R u70 Z667 70),Z4023,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1414,Z2256,(R u57 Z3124 57)⟩,⟨⟨(R u50 Z858 50),(R Z4124 u48 48),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1543,Z2430,Z3515⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3866,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),(R Z1795 u100 100),(R Z2748 u125 125)⟩,⟨⟨Z510,Z3961,Z510,Z510⟩,Z1309,(R u121 (R u106 Z2096 106) 121),Z2886⟩,⟨⟨Z709,Z4043,Z709,Z709⟩,Z1453,Z2315,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z913,(R Z4143 u48 48),Z913,Z913⟩,Z1570,(R u57 (R u50 Z2493 50) 57),Z3579⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3902,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,Z1886,Z2794⟩,⟨⟨Z553,Z3979,Z553,Z553⟩,Z1354,(R (R u106 Z2164 106) u122 122),(R u57 Z2919 57)⟩,⟨⟨(R Z763 u48 48),Z4062,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1483,(R u106 Z2367 106),Z3337⟩,⟨⟨Z947,(R (R Z4165 u60 60) u62 62),Z947,Z947⟩,Z1590,(R u50 Z2564 50),Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1025 u5 5),(R Z1639 u128 128),Z2647⟩,⟨⟨(R u65 Z409 65),Z3928,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1223 57),(R u7 Z1965 7),Z2834⟩,⟨⟨Z625,Z4007,Z625,Z625⟩,Z1402,Z2214,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z828 65),(R Z4088 u62 62),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,Z2414,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1086 70),Z1746,(R (R Z2696 u100 100) u114 114)⟩,⟨⟨Z468,Z3945,Z468,Z468⟩,Z1269,(R u36 Z2023 36),Z2856⟩,⟨⟨(R u70 Z674 70),Z4028,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1418,(R u106 Z2265 106),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z876,(R Z4129 u60 60),Z876,Z876⟩,Z1547,Z2466,Z3546⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3881,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1130 7),(R u36 Z1822 36),Z2753⟩,⟨⟨Z522,Z3967,Z522,Z522⟩,(R Z1319 u122 122),(R u121 Z2104 121),Z2897⟩,⟨⟨(R u71 Z721 71),Z4047,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,(R Z2326 u125 125),Z3273⟩,⟨⟨Z924,Z4153,Z924,Z924⟩,Z1575,(R u57 Z2502 57),Z3593⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3906,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1178,Z1895,(R Z2804 u114 114)⟩,⟨⟨Z565,Z3983,Z565,Z565⟩,(R Z1371 u123 123),(R (R u106 Z2169 106) u122 122),(R u57 Z2924 57)⟩,⟨⟨Z775,Z4068,Z775,Z775⟩,Z1493,(R u106 Z2372 106),Z3373⟩,⟨Z974,Z1608,Z2615,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,Z981,Z1613,Z2623⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3911,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1196,(R u6 Z1912 6),Z2809⟩,⟨⟨Z579,Z3988,Z579,Z579⟩,Z1376,Z2183,(R u57 Z2929 57)⟩,⟨⟨Z786,(R Z4074 u60 60),Z786,Z786⟩,Z1511,Z2394,Z3386⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3787,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1039,(R u65 Z1676 65),Z2654⟩,⟨⟨Z424,(R Z3933 u60 60),Z424,Z424⟩,(R u57 Z1232 57),(R u71 Z1991 71),Z2841⟩,⟨⟨(R Z632 u69 69),(R Z4012 u62 62),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1407,(R Z2222 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z837 65),Z4096,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1534,Z2420,Z3501⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3835,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1097 70),(R u36 Z1754 36),Z2722⟩,⟨⟨Z490,Z3950,Z490,Z490⟩,Z1294,(R Z2060 u100 100),Z2875⟩,⟨⟨Z686,Z4033,Z686,Z686⟩,Z1423,Z2289,Z3233⟩,⟨⟨(R Z897 u114 114),Z4135,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1562,Z2483,Z3569⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3895,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1148 71),Z1860,(R u50 Z2766 50)⟩,⟨⟨Z528,Z3972,Z528,Z528⟩,Z1339,(R u106 Z2145 106),(R Z2910 u128 128)⟩,⟨⟨(R u71 Z730 71),Z4054,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),Z2358,Z3321⟩,⟨⟨Z931,Z4158,Z931,Z931⟩,Z1582,(R u121 Z2529 121),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,Z1624,Z2630⟩,⟨⟨(R u1 Z379 1),Z3919,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1207,(R u70 Z1944 70),Z2814⟩,⟨⟨Z599,Z3997,Z599,Z599⟩,Z1381,Z2195,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z792,Z4080,Z792,Z792⟩,Z1516,Z2399,Z3422⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3801,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1051 u69 69),(R u65 Z1685 65),(R u50 (R u36 Z2663 36) 50)⟩,⟨⟨(R u106 Z451 106),Z3937,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u121 Z1252 121),(R u71 Z1999 71),Z2846⟩,⟨⟨(R u6 Z650 6),Z4017,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1411,(R u106 Z2252 106),(R u57 Z3118 57)⟩,⟨⟨(R u50 Z849 50),(R Z4100 u62 62),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1539,Z2425,Z3510⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3841,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),Z1786,Z2742⟩,⟨⟨Z500,Z3954,Z500,Z500⟩,Z1303,(R u57 Z2078 57),Z2883⟩,⟨⟨(R u7 Z697 7),Z4039,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1449,Z2302,Z3237⟩,⟨⟨Z903,Z4139,Z903,Z903⟩,Z1566,(R Z2487 u128 128),Z3575⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3899,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),Z1881,Z2787⟩,⟨⟨Z545,(R Z3976 u62 62),Z545,Z545⟩,Z1347,(R u106 Z2156 106),(R u57 Z2916 57)⟩,⟨⟨Z745,Z4059,Z745,Z745⟩,(R Z1480 u125 125),Z2363,Z3331⟩,⟨⟨Z939,(R Z4162 u60 60),Z939,Z939⟩,Z1586,(R u50 Z2548 50),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1013,(R Z1636 u128 128),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z402 65),(R Z3923 u48 48),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1214,(R u70 Z1950 70),Z2823⟩,⟨⟨Z616,Z4003,Z616,Z616⟩,Z1389,Z2203,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z811 1),Z4085,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1520,Z2411,Z3436⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,(R u50 (R u36 Z1705 36) 50),Z2682⟩,⟨⟨(R u106 Z460 106),Z3942,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u121 Z1260 121),(R u71 Z2004 71),Z2853⟩,⟨⟨(R u70 Z668 70),(R Z4024 u48 48),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,Z2259,Z3204⟩,⟨⟨(R u50 Z860 50),Z4126,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1544,Z2431,Z3519⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3868,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1126 7),(R u36 Z1801 36),(R Z2750 u125 125)⟩,⟨⟨Z516,Z3962,Z516,Z516⟩,Z1312,(R u121 (R u106 Z2098 106) 121),Z2888⟩,⟨⟨(R u71 Z714 71),Z4044,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2317,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z916,(R (R Z4144 u48 48) u60 60),Z916,Z916⟩,Z1571,(R u57 (R u50 Z2496 50) 57),Z3581⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3903,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1168,Z1889,(R Z2800 u114 114)⟩,⟨⟨Z554,Z3980,Z554,Z554⟩,Z1356,(R (R u106 Z2166 106) u122 122),(R u57 Z2920 57)⟩,⟨⟨Z768,Z4063,Z768,Z768⟩,Z1484,(R u106 Z2368 106),Z3339⟩,⟨⟨Z949,(R Z4166 u60 60),Z949,Z949⟩,Z1595,(R u50 Z2565 50),Z3658⟩⟩⟩,⟨⟨⟨⟨Z35,Z3780,Z35,Z35⟩,(R Z1027 u5 5),Z1640,(R u50 Z2648 50)⟩,⟨⟨(R u65 Z411 65),Z3929,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1225 57),(R u7 Z1973 7),Z2835⟩,⟨⟨(R Z627 u69 69),Z4008,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1403,(R Z2217 u123 123),Z3098⟩,⟨⟨(R u65 Z830 65),Z4089,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2415,Z3462⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1089 70),(R u36 Z1748 36),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨Z474,Z3946,Z474,Z474⟩,Z1290,(R Z2035 u48 48),Z2857⟩,⟨⟨(R u70 Z676 70),(R Z4029 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1419,Z2268,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z882,(R Z4130 u62 62),Z882,Z882⟩,Z1549,Z2468,Z3563⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3882,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1139 71),(R u36 Z1823 36),(R u50 Z2754 50)⟩,⟨⟨Z524,Z3968,Z524,Z524⟩,(R Z1320 u122 122),(R u121 Z2106 121),Z2904⟩,⟨⟨(R u71 Z723 71),Z4048,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,(R Z2327 u125 125),Z3317⟩,⟨⟨Z925,Z4154,Z925,Z925⟩,Z1576,(R u57 Z2503 57),Z3596⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3907,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1181,(R Z1900 u69 69),(R Z2805 u114 114)⟩,⟨⟨Z566,Z3984,Z566,Z566⟩,(R Z1372 u123 123),Z2170,(R u57 Z2925 57)⟩,⟨⟨Z777,(R Z4069 u48 48),Z777,Z777⟩,(R Z1505 u62 62),(R u106 Z2374 106),Z3376⟩,⟨Z975,Z1609,Z2616,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3721,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,Z1614,Z2624⟩,⟨⟨Z368,Z3912,Z368,Z368⟩,Z1200,(R u70 Z1938 70),Z2810⟩,⟨⟨Z580,Z3989,Z580,Z580⟩,Z1377,Z2191,(R u121 Z2942 121)⟩,⟨⟨Z787,(R Z4075 u62 62),Z787,Z787⟩,Z1512,Z2395,Z3408⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3789,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1041,(R u65 Z1679 65),(R u36 Z2657 36)⟩,⟨⟨Z433,(R Z3934 u60 60),Z433,Z433⟩,(R u121 Z1246 121),(R u71 Z1993 71),Z2843⟩,⟨⟨(R u6 Z635 6),Z4013,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1408,Z2223,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z840,Z4097,Z840,Z840⟩,Z1535,Z2421,Z3505⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3837,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1099 70),Z1760,Z2725⟩,⟨⟨Z493,Z3951,Z493,Z493⟩,Z1295,(R Z2063 u100 100),Z2880⟩,⟨⟨(R u7 Z688 7),Z4034,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1426,Z2291,Z3234⟩,⟨⟨Z898,Z4136,Z898,Z898⟩,Z1563,(R Z2484 u128 128),Z3570⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3896,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),Z1866,Z2781⟩,⟨⟨Z534,(R Z3973 u60 60),Z534,Z534⟩,Z1344,(R u106 Z2147 106),(R Z2911 u128 128)⟩,⟨⟨(R u71 Z732 71),(R Z4055 u48 48),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),(R u106 Z2360 106),Z3322⟩,⟨⟨Z933,(R Z4159 u60 60),Z933,Z933⟩,Z1583,(R u121 Z2531 121),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1002,Z1625,Z2639⟩,⟨⟨Z391,Z3920,Z391,Z391⟩,Z1210,(R u70 Z1946 70),Z2815⟩,⟨⟨(R Z602 u5 5),Z3998,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1383,Z2196,(R u57 (R u50 Z2955 50) 57)⟩,⟨⟨(R u1 Z795 1),Z4081,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,Z2401,Z3425⟩⟩,⟨⟨⟨Z88,Z3803,Z88,Z88⟩,(R Z1053 u69 69),Z1687,(R u36 Z2666 36)⟩,⟨⟨(R u106 Z454 106),Z3938,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u121 Z1255 121),(R u71 Z2000 71),Z2847⟩,⟨⟨(R u70 Z661 70),Z4018,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,(R u106 Z2253 106),(R u57 Z3122 57)⟩,⟨⟨(R u50 Z854 50),Z4101,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1540,Z2427,Z3512⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3854,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,Z1789,Z2745⟩,⟨⟨Z504,Z3959,Z504,Z504⟩,Z1306,(R u57 Z2080 57),Z2884⟩,⟨⟨(R u7 Z701 7),(R Z4040 u48 48),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1450,Z2304,Z3257⟩,⟨⟨Z905,(R Z4141 u48 48),Z905,Z905⟩,Z1567,Z2488,Z3577⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3900,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),Z1883,Z2788⟩,⟨⟨Z551,Z3977,Z551,Z551⟩,Z1351,(R u106 Z2158 106),(R u57 Z2917 57)⟩,⟨⟨Z751,(R Z4060 u60 60),Z751,Z751⟩,Z1481,Z2365,Z3333⟩,⟨⟨Z942,(R Z4163 u62 62),Z942,Z942⟩,Z1587,(R u50 Z2562 50),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R Z1637 u128 128),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z405 65),(R Z3924 u48 48),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1216,(R u70 Z1951 70),Z2824⟩,⟨⟨Z618,Z4004,Z618,Z618⟩,Z1392,Z2207,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z821 65),Z4086,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1522,Z2412,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1071 6),(R u106 Z1724 106),Z2691⟩,⟨⟨(R u106 Z463 106),Z3943,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u121 Z1261 121),Z2011,Z2854⟩,⟨⟨(R u70 Z670 70),Z4026,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,(R u106 Z2261 106),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u50 Z863 50),Z4127,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1545,Z2432,Z3524⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3875,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),(R u36 Z1803 36),(R Z2751 u125 125)⟩,⟨⟨Z519,(R Z3963 u48 48),Z519,Z519⟩,(R Z1317 u122 122),(R u121 (R u106 Z2100 106) 121),Z2889⟩,⟨⟨(R u71 Z717 71),(R Z4045 u60 60),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,(R Z2323 u125 125),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z919,(R (R Z4145 u48 48) u62 62),Z919,Z919⟩,Z1572,(R u57 (R u50 Z2497 50) 57),Z3589⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3904,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1172,Z1890,(R Z2801 u114 114)⟩,⟨⟨Z556,Z3981,Z556,Z556⟩,Z1365,(R (R u106 Z2167 106) u122 122),(R u57 Z2922 57)⟩,⟨⟨Z771,Z4064,Z771,Z771⟩,Z1486,Z2369,Z3341⟩,⟨⟨Z951,(R Z4167 u62 62),Z951,Z951⟩,Z1601,(R u50 Z2567 50),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3783,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1032,(R u65 Z1670 65),(R u50 (R u36 Z2650 36) 50)⟩,⟨⟨(R u65 Z412 65),Z3930,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1226 57),(R u7 Z1977 7),Z2836⟩,⟨⟨(R Z628 u69 69),(R Z4009 u60 60),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1404,(R Z2219 u123 123),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z832 65),Z4092,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1528,Z2416,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),(R u36 Z1749 36),Z2700⟩,⟨⟨Z478,Z3947,Z478,Z478⟩,Z1291,Z2045,Z2859⟩,⟨⟨(R u70 Z677 70),(R Z4030 u62 62),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1420,(R Z2274 u100 100),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z894 u114 114),Z4131,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1550,Z2472,Z3564⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3883,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1142 71),(R u36 Z1824 36),Z2757⟩,⟨⟨Z525,Z3969,Z525,Z525⟩,(R Z1321 u122 122),(R u121 Z2107 121),(R Z2906 u128 128)⟩,⟨⟨(R u71 Z726 71),Z4049,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,(R Z2328 u125 125),Z3318⟩,⟨⟨Z926,(R Z4155 u60 60),Z926,Z926⟩,Z1578,(R u57 Z2505 57),Z3598⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3908,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1187,(R Z1901 u69 69),Z2806⟩,⟨⟨Z575,Z3985,Z575,Z575⟩,(R Z1373 u123 123),Z2174,(R u57 Z2926 57)⟩,⟨⟨Z778,Z4071,Z778,Z778⟩,Z1508,Z2379,Z3382⟩,⟨Z976,Z1610,Z2618,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,Z998,Z1615,Z2626⟩,⟨⟨(R u1 Z370 1),Z3913,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1202,(R u70 Z1940 70),Z2811⟩,⟨⟨Z590,Z3990,Z590,Z590⟩,Z1378,Z2193,(R u121 Z2943 121)⟩,⟨⟨Z789,Z4076,Z789,Z789⟩,Z1513,Z2396,Z3412⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3791,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1045,(R u65 Z1681 65),(R u50 (R u36 Z2659 36) 50)⟩,⟨⟨(R Z443 u42 42),(R Z3935 u62 62),(R Z443 u42 42),(R Z443 u42 42)⟩,(R u121 Z1249 121),(R u71 Z1994 71),Z2844⟩,⟨⟨(R u6 Z638 6),Z4015,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1409,(R u36 Z2232 36),(R u57 Z3116 57)⟩,⟨⟨Z845,Z4098,Z845,Z845⟩,Z1537,Z2422,Z3508⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3839,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1100 70),Z1763,Z2730⟩,⟨⟨Z495,Z3952,Z495,Z495⟩,Z1298,Z2064,Z2881⟩,⟨⟨(R u7 Z691 7),Z4035,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,Z2297,Z3235⟩,⟨⟨Z900,(R Z4137 u60 60),Z900,Z900⟩,Z1564,(R Z2485 u128 128),Z3572⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3897,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),Z1869,Z2782⟩,⟨⟨Z537,(R Z3974 u60 60),Z537,Z537⟩,Z1345,(R u106 Z2150 106),(R u57 Z2914 57)⟩,⟨⟨Z735,Z4057,Z735,Z735⟩,(R Z1478 u125 125),(R u106 Z2361 106),Z3323⟩,⟨⟨Z935,(R Z4160 u62 62),Z935,Z935⟩,Z1584,(R u121 Z2532 121),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1003,Z1634,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z396 65),Z3921,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1212,(R u70 Z1947 70),Z2817⟩,⟨⟨Z610,(R Z3999 u48 48),Z610,Z610⟩,Z1386,Z2197,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z800 1),(R Z4082 u48 48),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1518,Z2409,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3805,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1054 u69 69),Z1693,Z2678⟩,⟨⟨(R u106 Z457 106),Z3939,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u121 Z1257 121),(R u71 Z2002 71),Z2849⟩,⟨⟨(R u70 Z664 70),Z4019,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,Z2255,(R u57 Z3123 57)⟩,⟨⟨Z856,Z4123,Z856,Z856⟩,Z1541,Z2429,Z3514⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3861,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1116 7),(R Z1794 u100 100),(R Z2747 u125 125)⟩,⟨⟨Z507,Z3960,Z507,Z507⟩,Z1307,(R u121 (R u106 Z2093 106) 121),Z2885⟩,⟨⟨(R u7 Z703 7),Z4042,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1451,Z2306,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z907,(R Z4142 u48 48),Z907,Z907⟩,Z1569,(R u57 (R u50 Z2490 50) 57),Z3578⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3901,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,Z1884,Z2793⟩,⟨⟨Z552,Z3978,Z552,Z552⟩,Z1353,(R u106 Z2161 106),(R u57 Z2918 57)⟩,⟨⟨(R Z761 u48 48),(R Z4061 u62 62),(R Z761 u48 48),(R Z761 u48 48)⟩,Z1482,(R u106 Z2366 106),Z3335⟩,⟨⟨Z945,Z4164,Z945,Z945⟩,Z1589,(R u50 Z2563 50),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1022,(R Z1638 u128 128),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z408 65),Z3927,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1220 57),Z1958,Z2833⟩,⟨⟨Z622,Z4005,Z622,Z622⟩,(R Z1399 u60 60),Z2209,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z824 65),(R Z4087 u60 60),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1523,Z2413,Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1079,(R (R Z1742 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨⟨(R u106 Z466 106),Z3944,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1263,(R u36 Z2017 36),Z2855⟩,⟨⟨(R u70 Z673 70),Z4027,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1417,(R u106 Z2262 106),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z873,Z4128,Z873,Z873⟩,Z1546,Z2433,Z3531⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3880,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1129 7),(R u36 Z1814 36),(R Z2752 u125 125)⟩,⟨⟨Z521,(R Z3964 u48 48),Z521,Z521⟩,(R Z1318 u122 122),(R u121 Z2102 121),Z2891⟩,⟨⟨(R u71 Z720 71),(R Z4046 u62 62),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,(R Z2325 u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z921,(R Z4146 u48 48),Z921,Z921⟩,Z1573,(R u57 Z2499 57),Z3591⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3905,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1174,Z1892,(R Z2802 u114 114)⟩,⟨⟨Z559,Z3982,Z559,Z559⟩,(R Z1370 u123 123),(R (R u106 Z2168 106) u122 122),(R u57 Z2923 57)⟩,⟨⟨Z772,Z4067,Z772,Z772⟩,Z1487,Z2371,Z3372⟩,⟨Z973,Z1603,Z2594,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3784,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1034,(R u65 Z1673 65),(R u50 Z2651 50)⟩,⟨⟨Z417,Z3931,Z417,Z417⟩,(R u57 Z1229 57),(R u7 Z1978 7),Z2837⟩,⟨⟨(R Z630 u69 69),(R Z4010 u60 60),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1405,(R Z2220 u123 123),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z834 65),Z4093,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1531,Z2418,Z3472⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3832,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u70 Z1093 70),(R u36 Z1751 36),Z2713⟩,⟨⟨Z481,Z3948,Z481,Z481⟩,Z1292,Z2051,Z2861⟩,⟨⟨(R u70 Z679 70),Z4031,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,Z2276,Z3211⟩,⟨⟨(R Z895 u114 114),(R Z4132 u48 48),(R Z895 u114 114),(R Z895 u114 114)⟩,Z1553,Z2474,Z3566⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3884,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1144 71),(R u36 Z1825 36),(R u50 Z2760 50)⟩,⟨⟨Z526,Z3970,Z526,Z526⟩,Z1322,(R u121 Z2109 121),(R Z2907 u128 128)⟩,⟨⟨(R u71 Z727 71),Z4050,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,Z2329,Z3319⟩,⟨⟨Z928,(R Z4156 u62 62),Z928,Z928⟩,Z1579,(R u121 Z2525 121),Z3614⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3909,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1190,(R Z1902 u69 69),Z2807⟩,⟨⟨Z577,Z3986,Z577,Z577⟩,(R Z1374 u123 123),Z2177,(R u57 Z2927 57)⟩,⟨⟨Z781,Z4072,Z781,Z781⟩,Z1509,Z2382,Z3384⟩,⟨Z977,Z1611,Z2619,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
