import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1876667 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 13422862408) (lf 548883) (lf 548883)) (lf 12550840499) (lf 119311307415701) (lf 132507057873069)) (node (node (lf 1220629) (lf 17046683665) (lf 1220629) (lf 1220629)) (lf 68723570810925) (lf 122060556427466) (lf 9445818464106941382832)) (node (node (lf 14832607389) (lf 125356808634426) (lf 14832607389) (lf 14832607389)) (lf 8412670172895966150788) (lf 9371954918371161194654) (lf 3326211)) (node (node (lf 126455045701766) (lf 136355146301546) (lf 126455045701766) (lf 126455045701766)) (lf 7315497035) (lf 13208364209916567371814) (lf 3318163))) (node (node (node (lf 1613957) (lf 16912449541) (lf 1613957) (lf 1613957)) (lf 4228309043) (lf 118761685827734) (lf 9298240007368015970476)) (node (node (lf 7822230220957885309060) (lf 139648178307096) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8523341879) (lf 68725987057693) (lf 2072701)) (node (node (lf 8191210140627843104918) (lf 138551887888456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 127007486173379) (lf 123709890961569) (lf 3260687)) (node (lf 1053937981860438178) (lf 1695823) (lf 57731139051561) (lf 3359083))) (node (node (node (lf 1679533) (lf 14362402902) (lf 1679533) (lf 1679533)) (lf 8120606761) (lf 53332287332377) (lf 132507192058031)) (node (node (lf 720660063086346376) (lf 12080037940) (lf 720660063086346376) (lf 720660063086346376)) (lf 5033730115) (lf 139103053717709) (lf 210015244632126)) (node (node (lf 2886000675) (lf 128657222615126) (lf 2886000675) (lf 2886000675)) (lf 119310502125765) (lf 7181459523) (lf 3359035)) (node (lf 15906349229) (lf 14966972615) (lf 1117024664621449416) (lf 3449251))) (node (node (node (lf 1450129) (lf 1187880) (lf 1450129) (lf 1450129)) (lf 105015911276699) (lf 136903762026697) (lf 132507192107241)) (node (node (lf 981871590655615122) (lf 14227767350) (lf 981871590655615122) (lf 981871590655615122)) (lf 55531042054213) (lf 123710025195727) (lf 141304358969569)) (node (node (lf 88253503491431971867082756) (lf 16107962464) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12175328519692063703115) (lf 13134550210374361710628) (lf 3178833)) (node (lf 16040583343) (lf 8855446076609772716176) (lf 129207851638955) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 14362386518) (lf 1597575) (lf 1597575)) (lf 12550824083) (lf 118761551593620) (lf 139104127639757)) (node (node (lf 99516071190675) (lf 102264782405656) (lf 99516071190675) (lf 99516071190675)) (lf 139100906021037) (lf 122060489179290) (lf 679987)) (node (node (lf 2080595991) (lf 136351925076026) (lf 2080595991) (lf 2080595991)) (lf 56630151028807) (lf 53332689952801) (lf 3482023)) (node (node (lf 10994520702001000833058) (lf 16913399932) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7315497029) (lf 128108608643271) (lf 3490145))) (node (node (node (lf 581639) (lf 1105937) (lf 581639) (lf 581639)) (lf 3691421737) (lf 53332287348821) (lf 69826438324327)) (node (node (lf 47832447049751) (lf 13422362664) (lf 47832447049751) (lf 47832447049751)) (lf 69823216705583) (lf 123709890977997) (lf 1711436585126035516)) (node (node (lf 53328528777241) (lf 123159530176596) (lf 53328528777241) (lf 53328528777241)) (lf 8486430125394151096454) (lf 8302034753247350751392) (lf 3277079)) (node (lf 7315234859) (lf 5302214727) (lf 136905372803303) (lf 3285391))) (node (node (node (lf 1302663) (lf 15435874311) (lf 1302663) (lf 1302663)) (lf 8120508441) (lf 53332287234073) (lf 131407411994831)) (node (node (lf 972865490711117960) (lf 117659824472116) (lf 972865490711117960) (lf 972865490711117960)) (lf 13624713411) (lf 9298167940976408625308) (lf 141304358887647)) (node (node (lf 11476967587) (lf 139652339056726) (lf 11476967587) (lf 11476967587)) (lf 119311039013061) (lf 15369789635) (lf 3350935)) (node (lf 7449468971) (lf 1712209) (lf 59930565173291) (lf 3219847))) (node (node (node (lf 1812111379) (lf 1187894) (lf 1812111379) (lf 1812111379)) (lf 855787295844221082) (lf 123709622395033) (lf 132507192074449)) (node (node (lf 4093911069) (lf 15301640246) (lf 4093911069) (lf 4093911069)) (lf 117111478853827) (lf 140202833862871) (lf 141304224686305)) (node (node (lf 810742502000967812) (lf 126459138850916) (lf 810742502000967812) (lf 810742502000967812)) (lf 129206375243971) (lf 130307497681093) (lf 3391829)) (node (lf 131953275027600) (lf 5704933395) (lf 1062978719843958954) (lf 1089543)))) (node (node (node (node (lf 873787397950718084) (lf 15301910628) (lf 873787397950718084) (lf 873787397950718084)) (lf 103915996995749) (lf 12617996333166656897046) (lf 132507057823917)) (node (node (lf 117110136283283) (lf 119856968712216) (lf 117110136283283) (lf 117110136283283)) (lf 851282596235411612) (lf 53332555816989) (lf 2039929)) (node (node (lf 12819112095) (lf 117661166649416) (lf 12819112095) (lf 12819112095)) (lf 98531217785703672605851654) (lf 12986944728738332016672) (lf 3195149)) (node (node (lf 102815948431523) (lf 139654889193596) (lf 102815948431523) (lf 102815948431523)) (lf 15906480331) (lf 1071984270166999206) (lf 3424613))) (node (node (node (lf 1630343) (lf 12080701492) (lf 1630343) (lf 1630343)) (lf 991287) (lf 53332287348809) (lf 69826438291503)) (node (node (lf 118208171548823) (lf 15033172008) (lf 118208171548823) (lf 118208171548823)) (lf 140200551866527) (lf 139103053766869) (lf 141304224522429)) (node (node (lf 123705863954585) (lf 16107864148) (lf 123705863954585) (lf 123705863954585)) (lf 1646665) (lf 1859683) (lf 3293467)) (node (lf 11611234469) (lf 7449862223) (lf 132506789388489) (lf 3391859))) (node (node (node (lf 1695903) (lf 1966215) (lf 1695903) (lf 1695903)) (lf 11584834534455804051482) (lf 119311441764505) (lf 140203773452495)) (node (node (lf 10404368998033204142098) (lf 126455917625396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 15235375299) (lf 69825498701911) (lf 140754603065566)) (node (node (lf 15235080355) (lf 128657491050586) (lf 15235080355) (lf 15235080355)) (lf 8560262142083443769540) (lf 15504007331) (lf 3342661)) (node (lf 11879702695) (lf 12396644407632502292496) (lf 13355929156955920744490) (lf 3441021))) (node (node (node (lf 5570224147) (lf 14362001425) (lf 5570224147) (lf 5570224147)) (lf 1548349) (lf 1794139) (lf 141303419347153)) (node (node (lf 10805813403) (lf 16643981366) (lf 10805813403) (lf 10805813403)) (lf 125908377182403) (lf 140202699612375) (lf 1157564759124345056)) (node (node (lf 1368103) (lf 138553766936676) (lf 1368103) (lf 1368103)) (lf 129207314800843) (lf 1062977070778040484) (lf 3359063)) (node (lf 3959857203) (lf 1744981) (lf 59930565189709) (lf 1089576)))) (node (node (node (node (lf 565253) (lf 15704563818) (lf 565253) (lf 565253)) (lf 103366241173652) (lf 122610110881991) (lf 139104127590573)) (node (node (lf 117110136348821) (lf 128653061865496) (lf 117110136348821) (lf 117110136348821)) (lf 1135011022027194524) (lf 53332555767885) (lf 17181909224)) (node (node (lf 14966579355) (lf 126457259802696) (lf 14966579355) (lf 14966579355)) (lf 118211393167559) (lf 141302345490641) (lf 3326221)) (node (lf 129204361715875) (lf 14832738501) (lf 1908841) (lf 3408231))) (node (node (node (lf 630813) (lf 13422878792) (lf 630813) (lf 630813)) (lf 434217) (lf 48934106505241) (lf 132507192090831)) (node (node (lf 963857191877664902) (lf 1966120) (lf 963857191877664902) (lf 963857191877664902)) (lf 1144019321196232862) (lf 123709890928845) (lf 140754468700348)) (node (node (lf 1008894837687255184) (lf 119861129461846) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 99135754527527676485877828) (lf 6778806307) (lf 3162419)) (node (lf 12685025453) (lf 16040730831) (lf 1117024664621465828) (lf 3252619))) (node (node (node (lf 270353) (lf 17046683655) (lf 270353) (lf 270353)) (lf 103916399648939) (lf 136903762043033) (lf 8855513644349823500462)) (node (node (lf 102815008776339) (lf 138550545711156) (lf 102815008776339) (lf 102815008776339)) (lf 55530236715075) (lf 69825364451415) (lf 140203706269886)) (node (node (lf 1351717) (lf 139652607492186) (lf 1351717) (lf 1351717)) (lf 1663051) (lf 1876069) (lf 3490121)) (node (lf 12819226795) (lf 132506252353737) (lf 130307900334251) (lf 3359103))) (node (node (node (lf 10403111059) (lf 15435874321) (lf 10403111059) (lf 10403111059)) (lf 68723570860061) (lf 122610379350219) (lf 9445818464107210014928)) (node (node (lf 10805813397) (lf 116560715481146) (lf 10805813397) (lf 10805813397)) (lf 125908377247941) (lf 140202699579599) (lf 3187075)) (node (node (lf 56628540137507) (lf 136354877866086) (lf 56628540137507) (lf 56628540137507)) (lf 1679437) (lf 1892455) (lf 3490135)) (node (lf 3691405331) (lf 12544182333624451366932) (lf 13429720636300764741676) (lf 1089590))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148170915) (lf 121510330671253) (lf 139104127639781)) (node (node (lf 46732801122323) (lf 10200875032) (lf 46732801122323) (lf 46732801122323)) (lf 103916399665325) (lf 122060556427418) (lf 9445818463007429755056)) (node (node (lf 8117414157133615939732) (lf 126456320278586) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8412670172896167501956) (lf 9371954918371161129118) (lf 3350935)) (node (node (lf 126455515504774) (lf 138554169589866) (lf 126455515504774) (lf 126455515504774)) (lf 5436448837) (lf 13208337187768711561254) (lf 3375457))) (node (node (node (lf 1105927) (lf 16912523388) (lf 1105927) (lf 1105927)) (lf 34638307680279) (lf 999917878962077846) (lf 9298226494919463764140)) (node (node (lf 1237015) (lf 12080021544) (lf 1237015) (lf 1237015)) (lf 8523341871) (lf 68725718556749) (lf 208915598770268)) (node (node (lf 1318945) (lf 139651399532616) (lf 1318945) (lf 1318945)) (lf 127008023044291) (lf 141302345474209) (lf 3293455)) (node (lf 1053944578930204834) (lf 5436465223) (lf 132506789404901) (lf 3391851))) (node (node (node (lf 918828892453732484) (lf 14630838362) (lf 918828892453732484) (lf 918828892453732484)) (lf 335897) (lf 48933972287513) (lf 140203907735759)) (node (node (lf 7969714099905612644488) (lf 102266661453876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 5033746499) (lf 139103053717661) (lf 210015244501054)) (node (node (lf 3422904355) (lf 16107880534) (lf 3422904355) (lf 3422904355)) (lf 128106595147973) (lf 7181459491) (lf 3391803)) (node (lf 8707709976289488486564) (lf 16040714439) (lf 1925227) (lf 3473785))) (node (node (node (lf 1712273) (lf 12080021521) (lf 1712273) (lf 1712273)) (lf 105015911211163) (lf 119311307448473) (lf 141303419363565)) (node (node (lf 2214830107) (lf 14362001462) (lf 2214830107) (lf 2214830107)) (lf 55531042086981) (lf 140202833862875) (lf 141304358904033)) (node (node (lf 99517413499043) (lf 136354475212896) (lf 99517413499043) (lf 99517413499043)) (lf 120410416455883) (lf 13134568224772871192612) (lf 3211601)) (node (lf 8781505959783715651750) (lf 5839167571) (lf 1071986469458690250) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 15033171973) (lf 1335443) (lf 1335443)) (lf 837768498751226002) (lf 120960574849172) (lf 139104127639725)) (node (node (lf 117108257235091) (lf 109961363914776) (lf 117108257235091) (lf 117108257235091)) (lf 139100906021021) (lf 1810525) (lf 203416228479026)) (node (node (lf 4228112411) (lf 138550948364346) (lf 4228112411) (lf 4228112411)) (lf 56630687899719) (lf 12986944728738600517712) (lf 3514795)) (node (node (lf 10994736874783114616866) (lf 17047617662) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14027432139) (lf 131407277777095) (lf 3514795))) (node (node (node (lf 1122439) (lf 10201653272) (lf 1122439) (lf 1122439)) (lf 3691421721) (lf 48934106603593) (lf 61030076833871)) (node (node (lf 84022336846697872777953286) (lf 14227767336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823216705567) (lf 139103322218715) (lf 1711436585126035516)) (node (node (lf 6509830173) (lf 125358553464916) (lf 6509830173) (lf 6509830173)) (lf 8486466154191170060422) (lf 9445746397716005126304) (lf 3162395)) (node (lf 4094009381) (lf 6375989323) (lf 132506789404873) (lf 3309935))) (node (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (lf 1531963) (lf 66526963769369) (lf 131407411994799)) (node (node (lf 1269787) (lf 119858847760436) (lf 1269787) (lf 1269787)) (lf 15235326147) (lf 1826911) (lf 141304358887615)) (node (node (lf 15235063971) (lf 123159932829786) (lf 15235063971) (lf 15235063971)) (lf 128107132035269) (lf 15369789603) (lf 3547567)) (node (lf 4228243495) (lf 53331750412361) (lf 61030076801099) (lf 3375485))) (node (node (node (lf 3422724115) (lf 12482723857) (lf 3422724115) (lf 3422724115)) (lf 855787295844155546) (lf 136904298930329) (lf 132507192074417)) (node (node (lf 4093878293) (lf 15435874358) (lf 4093878293) (lf 4093878293)) (lf 125907571876035) (lf 123710025162911) (lf 141303956250849)) (node (node (lf 1026915284114751620) (lf 128658162139236) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 129207314784459) (lf 130307766132933) (lf 3424597)) (node (lf 131953275011216) (lf 6107619411) (lf 1071985919098699946) (lf 1089553)))) (node (node (node (node (lf 1089541) (lf 15435874309) (lf 1089541) (lf 1089541)) (lf 99517816152213) (lf 12617969311018801217558) (lf 139104396091597)) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (lf 1135011022429913260) (lf 68725718605909) (lf 206716307046488)) (node (node (lf 14966595743) (lf 119860189937736) (lf 14966595743) (lf 14966595743)) (lf 113812943986883) (lf 123710025212113) (lf 3244301)) (node (lf 129204227498147) (lf 14027432133) (lf 1044962122311188646) (lf 3457381))) (node (node (node (lf 40134926082057) (lf 442375) (lf 40134926082057) (lf 40134926082057)) (lf 3691323417) (lf 66526963769431) (lf 13503516619794991923246)) (node (node (lf 118208171532435) (lf 15301640232) (lf 118208171532435) (lf 118208171532435)) (lf 105015844126878) (lf 121510733455517) (lf 139104127525053)) (node (node (lf 725166411895472272) (lf 136353669906516) (lf 725166411895472272) (lf 725166411895472272)) (lf 44535120453701) (lf 6913040483) (lf 3227941)) (node (lf 12684992683) (lf 14027448523) (lf 136904835899593) (lf 3424627))) (node (node (node (lf 1695919) (lf 16644104312) (lf 1695919) (lf 1695919)) (lf 105016045559987) (lf 136904298930391) (lf 140203773452463)) (node (node (lf 120407194837147) (lf 128654940913716) (lf 120407194837147) (lf 120407194837147)) (lf 1017924579749298371) (lf 53332690001951) (lf 140754603065534)) (node (node (lf 12013887651) (lf 16107913306) (lf 12013887651) (lf 12013887651)) (lf 8560226109437932765320) (lf 15772442819) (lf 3342663)) (node (lf 12819243183) (lf 132506252353743) (lf 13355938164155175485482) (lf 3473789))) (node (node (node (lf 3422773267) (lf 15033171985) (lf 3422773267) (lf 3422773267)) (lf 8389107771) (lf 12765570287955625001034) (lf 141303419314385)) (node (node (lf 10537361557) (lf 16912449590) (lf 10537361557) (lf 10537361557)) (lf 117111747322053) (lf 122610245099679) (lf 1157564758855909600)) (node (node (lf 56627600613411) (lf 139653278580836) (lf 56627600613411) (lf 56627600613411)) (lf 129207314768067) (lf 1044961022799544484) (lf 3408215)) (node (lf 3557187619) (lf 51132995624981) (lf 59930565189677) (lf 12080021509)))) (node (node (node (node (lf 1122437) (lf 1966085) (lf 1122437) (lf 1122437)) (lf 99517749035156) (lf 122609976533143) (lf 9298240007368016167116)) (node (node (lf 6641530511650192507012) (lf 16107372568) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1564735) (lf 68725987057749) (lf 17181909208)) (node (node (lf 12819095703) (lf 128656283091016) (lf 12819095703) (lf 12819095703)) (lf 127007486189767) (lf 123710025113761) (lf 3162383)) (node (lf 129205167055019) (lf 15906480325) (lf 57731273498697) (lf 3424615))) (node (node (node (lf 9887797121271134814212) (lf 14227767303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 434201) (lf 66526426882073) (lf 132507192090799)) (node (node (lf 963857191810515078) (lf 16643981352) (lf 963857191810515078) (lf 963857191810515078)) (lf 139650795946142) (lf 123709890928797) (lf 139104060407996)) (node (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (lf 99135754527523827993837576) (lf 7181492323) (lf 3227955)) (node (lf 15906250925) (lf 13893198023) (lf 1080992019110461640) (lf 3375481))) (node (node (node (lf 663569) (lf 17046757502) (lf 663569) (lf 663569)) (lf 103916399648923) (lf 123709622493385) (lf 9372026984762365821102)) (node (node (lf 120409073901723) (lf 139650057355316) (lf 120409073901723) (lf 120409073901723)) (lf 55531042021443) (lf 69825364418639) (lf 141304359002361)) (node (node (lf 55528088969251) (lf 125359358771296) (lf 55528088969251) (lf 55528088969251)) (lf 58829979623499) (lf 59930162520133) (lf 3162443)) (node (lf 16040452267) (lf 8265082710607389065360) (lf 130307900137643) (lf 3383707))) (node (node (node (lf 12013723795) (lf 15704342545) (lf 12013723795) (lf 12013723795)) (lf 8389107765) (lf 122610379350171) (lf 9445818464107210014896)) (node (node (lf 14832378013) (lf 117660227125306) (lf 14832378013) (lf 14832378013)) (lf 7822338331541218279556) (lf 140202699579551) (lf 3195139)) (node (node (lf 56628540203047) (lf 138553901154406) (lf 56628540203047) (lf 56628540203047)) (lf 5436448843) (lf 61029942616135) (lf 3359067)) (node (lf 3959840803) (lf 12544200348022960848916) (lf 132507057873125) (lf 12482723845))))) (node (node (node (node (node (lf 1204359) (lf 14228168788) (lf 1204359) (lf 1204359)) (lf 12148170899) (lf 120960776315076) (lf 130307900350669)) (node (node (lf 46732801155093) (lf 98966247473176) (lf 46732801155093) (lf 46732801155093)) (lf 103916399665309) (lf 999920078253801626) (lf 811091)) (node (node (lf 1302559) (lf 128655343566906) (lf 1302559) (lf 1302559)) (lf 1630279) (lf 9371954918370892693662) (lf 3416479)) (node (node (lf 2751782949) (lf 139653681234026) (lf 2751782949) (lf 2751782949)) (lf 6241787981) (lf 13208364209366475784230) (lf 3408225))) (node (node (node (lf 188423) (lf 17046683653) (lf 188423) (lf 188423)) (lf 11437260579116744491030) (lf 122060220711062) (lf 9298240007367613317292)) (node (node (lf 47830836387863) (lf 442408) (lf 47830836387863) (lf 47830836387863)) (lf 8523341855) (lf 68725718556701) (lf 208915598770236)) (node (node (lf 53328528793625) (lf 117661971955796) (lf 53328528793625) (lf 53328528793625)) (lf 127008023109831) (lf 141302345441441) (lf 3326223)) (node (lf 1053944579064422562) (lf 6376005711) (lf 136904835916005) (lf 3457387))) (node (node (node (lf 253969) (lf 15033491552) (lf 253969) (lf 253969)) (lf 991273) (lf 66526426865689) (lf 140203907735727)) (node (node (lf 972861642219094152) (lf 109963242962996) (lf 972861642219094152) (lf 972861642219094152)) (lf 97322144410151951708749891) (lf 8265136760400524181660) (lf 1720444884026638398)) (node (node (lf 6644129827) (lf 136353804124246) (lf 6644129827) (lf 6644129827)) (lf 119311039013063) (lf 15504023779) (lf 3440955)) (node (lf 1433647) (lf 16040845519) (lf 61030211084363) (lf 3506553))) (node (node (node (lf 1204243) (lf 12080783412) (lf 1204243) (lf 1204243)) (lf 102816351084699) (lf 136903762026649) (lf 132507192107217)) (node (node (lf 1946378261) (lf 14630469686) (lf 1946378261) (lf 1946378261)) (lf 97926681079912863791333380) (lf 123710025195679) (lf 141304224751857)) (node (node (lf 125906229436579) (lf 138553498501216) (lf 125906229436579) (lf 125906229436579)) (lf 129206509478091) (lf 13134568226422339960868) (lf 3342673)) (node (lf 132503030849709) (lf 6107603027) (lf 1071986469458690218) (lf 3539327)))) (node (node (node (node (lf 1597587) (lf 15033475168) (lf 1597587) (lf 1597587)) (lf 1482805) (lf 1761367) (lf 139104396091621)) (node (node (lf 99516339626131) (lf 116558433779736) (lf 99516339626131) (lf 99516339626131)) (lf 139100905971885) (lf 53332555817045) (lf 1859763)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 56630687883331) (lf 12986944728738600517664) (lf 3383707)) (node (node (lf 102816082665643) (lf 138555109113976) (lf 102816082665643) (lf 102816082665643)) (lf 13758980293) (lf 128108608413863) (lf 3375461))) (node (node (node (lf 1237127) (lf 327687) (lf 1237127) (lf 1237127)) (lf 450601) (lf 66526426882133) (lf 61030076833839)) (node (node (lf 87421443301523) (lf 14362001448) (lf 87421443301523) (lf 87421443301523)) (lf 69823216672799) (lf 123709890977949) (lf 141304224653533)) (node (node (lf 6509830169) (lf 126458065109076) (lf 6509830169) (lf 6509830169)) (lf 8486466157489772093574) (lf 9445746397715736690848) (lf 3195163)) (node (lf 7315365933) (lf 7449731147) (lf 136904835915977) (lf 3482023))) (node (node (node (lf 1695879) (lf 15704342535) (lf 1695879) (lf 1695879)) (lf 33539064487963) (lf 119311441764553) (lf 140203773485263)) (node (node (lf 50031738724379) (lf 123157382692916) (lf 50031738724379) (lf 50031738724379)) (lf 13624729795) (lf 53332690034775) (lf 141304358756543)) (node (node (lf 11476983971) (lf 125358956118106) (lf 11476983971) (lf 11476983971)) (lf 128107668906181) (lf 15772475619) (lf 3490115)) (node (lf 7449600047) (lf 53331750395977) (lf 13355938164705535475786) (lf 3391869))) (node (node (node (lf 1812127763) (lf 13422362641) (lf 1812127763) (lf 1812127763)) (lf 846779546229620890) (lf 136903761928345) (lf 141303419347177)) (node (node (lf 6241361941) (lf 15704342582) (lf 6241361941) (lf 6241361941)) (lf 117111747289283) (lf 140202833862863) (lf 1157564759124410608)) (node (node (lf 1026919682161262724) (lf 16107995236) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 120410416439491) (lf 128108474179749) (lf 3473749)) (node (lf 1466419) (lf 5839151171) (lf 1941613) (lf 10201636888)))) (node (node (node (node (lf 172037) (lf 15436128358) (lf 172037) (lf 172037)) (lf 103915996881045) (lf 12617996333166656798742) (lf 139104396091565)) (node (node (lf 117108525703317) (lf 125354526933016) (lf 117108525703317) (lf 117108525703317)) (lf 1135011022429913244) (lf 68725718605901) (lf 141303956185305)) (node (node (lf 10671579287) (lf 123158724870216) (lf 10671579287) (lf 10671579287)) (lf 118210990497987) (lf 141302345490653) (lf 3260685)) (node (lf 129205167038635) (lf 14832771277) (lf 1071984270166769830) (lf 3506533))) (node (node (node (lf 684626317392527492) (lf 1105974) (lf 684626317392527492) (lf 684626317392527492)) (lf 8120623145) (lf 53332287348761) (lf 132507192090855)) (node (node (lf 711652314142883974) (lf 15435874344) (lf 711652314142883974) (lf 711652314142883974)) (lf 139650796044462) (lf 139103053766861) (lf 140754468831452)) (node (node (lf 1008894837821505680) (lf 138552693194836) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 48933166964805) (lf 7181475939) (lf 3162411)) (node (lf 15906218155) (lf 14027448519) (lf 136905372803273) (lf 3473779))) (node (node (node (lf 927837191354318982) (lf 16912449543) (lf 927837191354318982) (lf 927837191354318982)) (lf 105016045559979) (lf 123709622509721) (lf 9372026984762366017742)) (node (node (lf 102814874558611) (lf 16107601972) (lf 102814874558611) (lf 102814874558611)) (lf 1613893) (lf 69825498701903) (lf 140754602934462)) (node (node (lf 15235113123) (lf 136354072559706) (lf 15235113123) (lf 15235113123)) (lf 8560262138234951729288) (lf 15772442787) (lf 3375433)) (node (lf 16040468655) (lf 132505178579145) (lf 131407546245323) (lf 3506557))) (node (node (node (lf 10134659219) (lf 15033573472) (lf 10134659219) (lf 10134659219)) (lf 68723570860085) (lf 12765570287955625000986) (lf 141303419314353)) (node (node (lf 12684861595) (lf 17046683702) (lf 12684861595) (lf 12684861595)) (lf 125907840344261) (lf 140202699612367) (lf 1157563659344281824)) (node (node (lf 56628003282983) (lf 128658296356966) (lf 56628003282983) (lf 56628003282983)) (lf 981897982156300482) (lf 1062975421309026468) (lf 3424599)) (node (lf 3959873587) (lf 12544200349672429731908) (lf 68726792429645) (lf 12080685108)))) (node (node (node (node (lf 1220741) (lf 1966213) (lf 1220741) (lf 1220741)) (lf 846776247694688404) (lf 122060287959238) (lf 9298240007368016167084)) (node (node (lf 7822122132367603810436) (lf 136349643374616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228341815) (lf 53332555767837) (lf 16712007896)) (node (node (lf 14966579351) (lf 16107765832) (lf 14966579351) (lf 14966579351)) (lf 127008023060679) (lf 123709890961617) (lf 3211535)) (node (lf 129205167022243) (lf 15906611405) (lf 57731273498665) (lf 3457383))) (node (node (node (lf 1417373) (lf 14228185172) (lf 1417373) (lf 1417373)) (lf 991285) (lf 53332287332425) (lf 140203907735783)) (node (node (lf 1253401) (lf 16912449576) (lf 1253401) (lf 1253401)) (lf 1144019321196232862) (lf 139103322218701) (lf 2089087)) (node (node (lf 2885984291) (lf 125358687682646) (lf 2885984291) (lf 2885984291)) (lf 99135754527527676485877768) (lf 6913024067) (lf 3408183)) (node (lf 12684992677) (lf 14966972619) (lf 1117020816129425608) (lf 3408249))) (node (node (node (lf 1187977) (lf 10201735192) (lf 1187977) (lf 1187977)) (lf 103916399583387) (lf 136904298930389) (lf 9372026984762097385646)) (node (node (lf 120409073868947) (lf 12482723894) (lf 120409073868947) (lf 120409073868947)) (lf 46734412161093) (lf 69825364418591) (lf 141304359002353)) (node (node (lf 55528357437477) (lf 126458870415456) (lf 55528357437477) (lf 55528357437477)) (lf 58829979607107) (lf 13134568226422340206660) (lf 3244363)) (node (lf 12819226791) (lf 8855378520966094717072) (lf 131407411962059) (lf 3408255))) (node (node (node (lf 12013756563) (lf 1966097) (lf 12013756563) (lf 12013756563)) (lf 8389107757) (lf 121510733373595) (lf 8892402629997261095088)) (node (node (lf 12684861589) (lf 119859250413626) (lf 12684861589) (lf 12684861589)) (lf 8412634141899923931268) (lf 9371954918371161194702) (lf 3219847)) (node (node (lf 127005338427555) (lf 139653412798566) (lf 127005338427555) (lf 127005338427555)) (lf 5167996997) (lf 56631493189671) (lf 3391835)) (node (lf 3959840787) (lf 12544200349672429617172) (lf 139104396091627) (lf 12483338298))))) (node (node (node (node (node (lf 1335431) (lf 14362001413) (lf 1335431) (lf 1335431)) (lf 12550824099) (lf 120960776315028) (lf 130307900350637)) (node (node (lf 83417800140907063963435012) (lf 10200989720) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 139100906021045) (lf 120960977551514) (lf 811059)) (node (node (lf 2214846487) (lf 16107651130) (lf 2214846487) (lf 2214846487)) (lf 56629748359235) (lf 1843297) (lf 3449251)) (node (node (lf 1400875) (lf 16644964472) (lf 1400875) (lf 1400875)) (lf 6241755205) (lf 131407277777123) (lf 3440993))) (node (node (node (lf 319495) (lf 17046741118) (lf 319495) (lf 319495)) (lf 450613) (lf 1777753) (lf 1957999)) (node (node (lf 47832447000599) (lf 12482723880) (lf 47832447000599) (lf 47832447000599)) (lf 69823216705591) (lf 123709890978005) (lf 208915598639164)) (node (node (lf 6509830175) (lf 119860995244116) (lf 6509830175) (lf 6509830175)) (lf 7896134315035445444742) (lf 9445746397716005191888) (lf 3277077)) (node (lf 1417261) (lf 7449747535) (lf 128108608659657) (lf 3342701))) (node (node (node (lf 9961593105864873607174) (lf 15301927012) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 991257) (lf 66526963769417) (lf 140203773485287)) (node (node (lf 972865490711134344) (lf 116560312827956) (lf 972865490711134344) (lf 972865490711134344)) (lf 13356277955) (lf 9298167940976811278492) (lf 1720444884026638398)) (node (node (lf 11208532131) (lf 138552827412566) (lf 11208532131) (lf 11208532131)) (lf 128107668906183) (lf 15772459235) (lf 3522875)) (node (lf 3154468903) (lf 8781650092566125297862) (lf 59930565173323) (lf 3187075))) (node (node (node (lf 1543675923) (lf 442385) (lf 1543675923) (lf 1543675923)) (lf 855787295844221098) (lf 136904298930377) (lf 141303419363561)) (node (node (lf 4093878299) (lf 15033172022) (lf 4093878299) (lf 4093878299)) (lf 112713432342723) (lf 123710025162959) (lf 141304224751841)) (node (node (lf 125906229502117) (lf 139653010145376) (lf 125906229502117) (lf 125906229502117)) (lf 120410282221763) (lf 128108474425541) (lf 3375445)) (node (lf 97318457409680) (lf 5704933443) (lf 1071986469458493610) (lf 1105925)))) (node (node (node (node (lf 1597603) (lf 15301640197) (lf 1597603) (lf 1597603)) (lf 33538661834773) (lf 12617996333166656897094) (lf 132507057823949)) (node (node (lf 117108525670547) (lf 117657945423896) (lf 117108525670547) (lf 117108525670547)) (lf 139100905971869) (lf 68725987057755) (lf 1851570)) (node (node (lf 10805829783) (lf 116561655005256) (lf 10805829783) (lf 10805829783)) (lf 56630687948871) (lf 12986944728738600452128) (lf 3178765)) (node (node (lf 129204361732267) (lf 139654620758136) (lf 129204361732267) (lf 129204361732267)) (lf 14832738507) (lf 1071984270166999238) (lf 3391845))) (node (node (node (lf 1368199) (lf 1105960) (lf 1368199) (lf 1368199)) (lf 450585) (lf 48934106603545) (lf 69826438291535)) (node (node (lf 118207768879251) (lf 14630469672) (lf 118207768879251) (lf 118207768879251)) (lf 140200551866543) (lf 121510733455565) (lf 141304224653501)) (node (node (lf 88521357631641) (lf 128657088397396) (lf 88521357631641) (lf 88521357631641)) (lf 8486466157489704943750) (lf 9445746396616225063072) (lf 3277083)) (node (lf 11879686315) (lf 7449731143) (lf 136905372803301) (lf 3359091))) (node (node (node (lf 1433759) (lf 15704580202) (lf 1433759) (lf 1433759)) (lf 11584834534455804051498) (lf 136903762043093) (lf 140203773485231)) (node (node (lf 10404224882845128286226) (lf 125356405981236) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 15235342531) (lf 69825498701915) (lf 140203773386943)) (node (node (lf 12013854883) (lf 126458467762266) (lf 12013854883) (lf 12013854883)) (lf 128106595131529) (lf 15504007363) (lf 3178821)) (node (lf 11879702699) (lf 12396576851988690042896) (lf 13355938164705535475754) (lf 3416479))) (node (node (node (lf 3422740499) (lf 14227767313) (lf 3422740499) (lf 3422740499)) (lf 855786745484361882) (lf 8265118743802991411352) (lf 132507057856721)) (node (node (lf 6241624093) (lf 1966134) (lf 6241624093) (lf 6241624093)) (lf 125907840311491) (lf 122610245099727) (lf 1157564759124410592)) (node (node (lf 1026919682631049348) (lf 136354743648356) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 129206509461699) (lf 1062977070778040516) (lf 3490133)) (node (lf 3691421747) (lf 5839151123) (lf 68726792478821) (lf 327685)))) (node (node (node (node (lf 303109) (lf 15704342533) (lf 303109) (lf 303109)) (lf 103366241173668) (lf 12617996332616565440534) (lf 139104127590605)) (node (node (lf 117110136316053) (lf 126454038577176) (lf 117110136316053) (lf 117110136316053)) (lf 1135011022429847708) (lf 68725718605853) (lf 140754200363224)) (node (node (lf 12819095707) (lf 125357748158536) (lf 12819095707) (lf 12819095707)) (lf 127007083520195) (lf 123710025179345) (lf 3293453)) (node (lf 102816082649251) (lf 15906513101) (lf 1071983720075411622) (lf 3359079))) (node (node (node (lf 900799099506311300) (lf 12483354682) (lf 900799099506311300) (lf 900799099506311300)) (lf 8120623129) (lf 66526426882121) (lf 140203907735787)) (node (node (lf 963853893275631750) (lf 15704342568) (lf 963853893275631750) (lf 963853893275631750)) (lf 139650796044446) (lf 139103053766813) (lf 140754468831420)) (node (node (lf 1008894837821472912) (lf 139652204838996) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 57729796874309) (lf 6778806339) (lf 3309867)) (node (lf 11879686309) (lf 14966989007) (lf 9150666052579048063176) (lf 3506547))) (node (node (node (lf 139273) (lf 16912539772) (lf 139273) (lf 139273)) (lf 105016045559963) (lf 136903762043081) (lf 9372026984762366017710)) (node (node (lf 120409073885339) (lf 136351522422836) (lf 120409073885339) (lf 120409073885339)) (lf 46734143692867) (lf 69825498701855) (lf 1153061708313116862)) (node (node (lf 8338730055520019054755) (lf 138553095848026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8560262142083443769480) (lf 8634112179769926238370) (lf 3408201)) (node (lf 11745452199) (lf 132506252353741) (lf 131407546245291) (lf 3539325))) (node (node (node (lf 10403094675) (lf 15301640209) (lf 10403094675) (lf 10403094675)) (lf 68723570860077) (lf 12765561280206010400794) (lf 132506789224625)) (node (node (lf 14832345243) (lf 109963645616186) (lf 14832345243) (lf 14832345243)) (lf 125908377215173) (lf 140202699612319) (lf 3162371)) (node (node (lf 56628540153895) (lf 16108011622) (lf 56628540153895) (lf 56628540153895)) (lf 1053955576194228418) (lf 1062977070777794724) (lf 3473751)) (node (lf 3691405347) (lf 12544200349672429731860) (lf 68726792429613) (lf 442373)))) (node (node (node (node (lf 1351813) (lf 16644087928) (lf 1351813) (lf 1351813)) (lf 103366241058964) (lf 122060287959190) (lf 8855504637150434525356)) (node (node (lf 7822230220957683957892) (lf 138548666662936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8523341883) (lf 68725987057741) (lf 140754200363224)) (node (node (lf 14966841503) (lf 136352864600136) (lf 14966841503) (lf 14966841503)) (lf 118211393151171) (lf 141302345474265) (lf 3244303)) (node (lf 837765199746654370) (lf 8707854109071898132676) (lf 57731273269289) (lf 3506535))) (node (node (node (lf 1679517) (lf 14362001415) (lf 1679517) (lf 1679517)) (lf 3557105689) (lf 66526963769429) (lf 132507192058063)) (node (node (lf 88520954929301) (lf 17046683688) (lf 88520954929301) (lf 88520954929301)) (lf 4228358177) (lf 139103322218653) (lf 210015244632158)) (node (node (lf 3422855203) (lf 126458199326806) (lf 3422855203) (lf 3422855203)) (lf 99135754527527676485861384) (lf 6913024035) (lf 3424567)) (node (lf 15906218149) (lf 16040714443) (lf 1117024664621465800) (lf 3424633))) (node (node (node (lf 1319057) (lf 327697) (lf 1319057) (lf 1319057)) (lf 105015911276715) (lf 123709622493337) (lf 9372022478413690945710)) (node (node (lf 837756402579759250) (lf 13422362678) (lf 837756402579759250) (lf 837756402579759250)) (lf 55530505183301) (lf 123710025195735) (lf 141304358969585)) (node (node (lf 55528894308389) (lf 128657893703776) (lf 55528894308389) (lf 55528894308389)) (lf 12175256455500821782594) (lf 13134568226422340206628) (lf 3342667)) (node (lf 16040452263) (lf 8855446076609906966672) (lf 131407411962027) (lf 3441023))) (node (node (node (lf 801725406134829203) (lf 16912449553) (lf 801725406134829203) (lf 801725406134829203)) (lf 8389107741) (lf 122610245001371) (lf 9445818464107209818288)) (node (node (lf 14832345237) (lf 123157785346106) (lf 14832345237) (lf 14832345237)) (lf 8412670170696942895236) (lf 8265145767599913156766) (lf 3227907)) (node (node (lf 95668720124038) (lf 16108044394) (lf 95668720124038) (lf 95668720124038)) (lf 6241755211) (lf 13208364209916567371846) (lf 3490139)) (node (lf 92484965266054652776169490) (lf 121510599237829) (lf 132507057873101) (lf 13422362629))))))
set_option maxRecDepth 524288 in
private def p1876667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d6646e883516af01544ef84fb0da92d56429805496a72b245a8c6610d312c7e58f8424969f14cc29a8974969b03d42434adf95622b7c56d471b8f8e1c6a5a5c2c906ed2d262bf8a6b0ab92d1e00e80fd14892d163458adf081d2d0e00e802108152d0607e828f080e113c46b4b3f87ea1db42b04b3d8b661a6259dc6db0da12ce62f786a2966f1ab434c4b3594aa0fd23b5c7c10ed51e463e08790965f2cbc3f04b338bc21222598c09104312cbe3ce857e965b003403c8acc965717841374b2980fa037a593c00d064602d42124b2580f209a236ec6dd0c7a1b42591c40f0afe2c863ce8776963f0ca4006800f059e2c76105868e96372b9435f4b1984f61a9a58bc08101912c563498a8307e92c4e102868e96230a7c360471f8e3e011a587c5a30add2c362d486988f131e2c3c44b0b801a03745664b0986e626f41328488960704b456d8b030a192c1e13886a6960b09d43534b0394da1e0a580c65d0bc52bfe100826895fb025c0644afb94fa1a9a57cca7d0d7d2bde29d857e95eb024410e4af395c21a3a578c5df04dd2bbe22c869a95db10fc3494aeb88ae1a72574c12d0a192b9e0bb85808e0b1c143d8473f8f821cfa572c7df0f371f043cd4ae38a9a178a386c3050e192b86005800d0aad2b7e3b987cf0f612b761f1830b05c2103c4e583f494df29bc5694adb814e104256cc2e107e92b5e1f183f495ab1b7c34c4ad387c60fda568c4ab0d712b3e1bb8480959b0ddc2444acb8dba1ada564c6dd0d692b1e1bb8486958b18a42bf4ac389a21afa560c3e309360fdc52a86a890c321841168868934b26943c84abf8616160a55ec6290b012aee16f855c957317bc3524ab782ee160a55ac5a915671b9434c4ab183ea1a2a3e4c6db0d691bee3e486fa8e231c440234aaf814e104a2e9c5d30b9e0e041af4aad8c521dc251cc08514711c3e387803a8f2702141fb46f98f26157237bc6f90ded2aae185840e8f570b84391c55d0eda0fd2319c0470c661c8c3c087aa8eb71f1c3ad429585920e341804293852a00f41494aa98d721adc2618a44954f01ec05a4aa58c8205f42c84aa393ca0dd2543c325150d2a861cc82fa953f0e641804a9d8c821a0254dc02d006210944204a99924616844b94a95952a25b254bc5450ae52a5648e85a111712a4e54889190b4222d2548c59b0b3a22a24e1c4b7138511a6234852c951f0c6c2c74a8d88a21082545c9db0d252a2634181d50cf12a1e31f858e950b17b42b74a83943a1ef2540c1bd00851dc615086c08e1b1c343b8840e94ff1a8c53eca190f9529ee3fb822d0fdd29e631b89ea94ef134453ac2a10d8529ce2688a5114e3283c20747758f821dd2537c9cb081d29b63ed877094d7281c3c64a138b3216a42d788131426203a534c30b0afd29262a3868e8e4b0e945244703808e1c0c3924a6784ea09423cbc7970fb61d52532c68d0bc9298e06e84888ed31da43e7878494c30b1c1944a5f8c5e1afa52ec0dd04dd296e307804294b328643c64a578f26280a509c019002e284a522c613148929564d2876a94a714cc2c14a5189a21b0a527c6510da1288618e858e938f1b4c51086d48edf077402a470b8ede1a9c38587d48fb3271c3ec4a4d891e1432525c5a90d2d29261d386be948f137c20f478f8f9e1e3a522c61500851efe2da86968b0b18a42c247078e0e1efa395c7c70e550ec636183b10d811cb63e4872c94870dcc2434a41881e0ebc35f4a3f850e09a251ec019002a28e251dc2f9008528e61f183f8946f09cc3534a3589de0dc42444a338c32010a518c63d0da528be3de87cd8f9e1f32516c44f0d3528ae22984e9083d282e00c801514151c163828798945313cc2124a278c4e1642512c3730911288e2538482944313ec3228054943f1c2c3b7479387f21db63c987ad0ed91d5e3ab8a1d8f9e1da250dc7bb14331f6c3ec4a178d1a085a50ac4f10849284e29985608e831c343a047598e161d62508c30f081e0ec42bf4a0f8eea1f043ef4a0d861e103a505c3e507f128263758696940f1f6c3cb4a058732010a501c2e10ac12806299855e93ff1b844fec46b0d3527ee1f2868a93cb0e3c4f249f9889e107a4fbc5730ae20e6c308804293eb15cc2b8839b05f527b61e189ec93e706742f549f18a6a17bc2e649ef8f961e863ed87a093db078402a49eb8dbe1b424f4c391036a010a4f3c391090d27961c886b493c7096c24149e1831a09aa4efc2b1055e01524eec6430dba1b424edc78f0f9e1ef23cec7ad0f3926a64d4800293b302041fb49d7856213ec36c49d584d2274e08f848293a3037424149cf939a239a384c7090f25273611688b09397271c3b849c9919a089c47349c78e1a1d9a4e2c1690ae9270e25a804293830a2c4dc49bf8bca17ac0e0839100851c7636d86d48e231c7437ec03b0dfa1c4237bc6f7000526f62a983730bd126ee001803b0dee1f1c38749b98c16182402149b786e226d627a848093670a9c36049b184f61a924d7c31d083926b6170891486270c4c4d5c36d05a526a602386fb0f921c724d3c71d008d269638387d093470b2c16485e29343025c204499f84620914452499d933a24ec2238910933b10cc21b89149337237c21b88e29333085c4cbc231047a23024cac93d0866256a4c9c993132a24942198928932b10fc216893a932724cc4a2842912c5) (q (ReplayFast.packedGroup 6 0xb6016801080771d2401d40038e92000a398c7810e61011e3d480468e031ea438047158f721c5237fc7b90dfd1cce3dc873283ff1f1c0ff47358f8e1cd239cc7c10e711dee3e787b08ef31f3c3be47438f9e1d0a390c7db0e411d2e3ed877a8e8f1d2c3a342c58f160b123a6c78b0efd1cee3c587788d171edc34547398f661a2a390c7af0d151c663da868a858b1d3416241ff8e7207fa38ac73b03fd011e390804680771c6401d47138e2600ea380c7150075000e38080028dff1bfc00149f38aaa27ca550c53316911ace2cd86b2953f01f45794a6180122c9a2c2c53b0b0928fe1008a3e93db15445524161802e0582055c02501550c46014831085cb006417243d180b60f421e7c05b079d021e00a80868e4716cc575406380c61c8a1f0c03114c100860108aa087bf008454f43dd805a2a9a197c031065d0c9e0188326865700c4195432d80620cb2194c03106510bfe01082fe806f00ac01b43db80c60f820f5c06307b5079e03183de8137018c1ee401d803a026a04ec01d0139027e00e809e80c301840f341e980c207a2099c06103d5017e02f8132826f017c09b4035805600d209cc05f02710bee01889ec816b00b405a40b9805a02e205bc02d016d060e017818282ff00bc0bf40bb805a02ea0b7c02105f5028600e80a0803f007c0b7413580be04d20c0c02f03010c06010830085fb008417e430380420c0a0b5c01f02d505b600f816c82d3007c0b44b71803a2dc25a5c38d16950a560108294972b04042648b9380820a625c8c37109012e3e1b885e8971b0dc42a686490bc51eb61b883c68f4b1eb43d24b8b8bb6121a5c4c4d9124d1e8e3e787a2970f06340f14b85823209a25c1c5ff0c02010a5c0c19504cd1c6e38d804696ff06d40d04b7d873215d2274c4e90da92bde1858af689af135c361471780761e0438b4b7b89b20fac2074b798d0a15725bbc48f124d2dd633d83970d012dce3e687728df71bec0014a6594ca099a5b8c07701e6027a5b7c14f029a099a5b6c48f0d452dae053888c96cf283c56d4b638362099a0bcc1790a7e16025b0c6290d7d2d760ce8266964b08245924b5b89e21b6252dc36f05a526fe1f589268c3b09bc13380f5137d18463088a5a8c37186c020861c96af07d4153825096a312c435c8b47890612040e080f513ca010a15bc11b023e27e215ac2b7009e0ad2554c7d10f0e128435380e90a190ab615684dd0d8510e6053843908252a6e3438b2f0d8127d626184c1008512f625e84bf0085277e36f869693bb10a456b49c78436085c07e809c908709cc48247ab93ea00842b94723872e0f6a359c5330f5502160428835045a20ba042c9dd10c21b7c04289c684230f9421e8722810b1b7c4308b5313ba2d1c042884313be084432281d30da213a45b38b1f16b619fc2fe8b4f0bda166454d88c10ff2237c47288e7148a0a3c35c8aa9091623841f2843d16ba07b43594a9b90c227744ef8a9b168308b44534a9b8dbe21845a989dd168e021442182110c8a074c36884e916ce2c7c5ad867f0d2207d41168a9a8f631ec43454a9b8bfa17b43f88a9b148a2aa40808b40963f16bc558c8e913f708b4459421190c2277410880548e0b223412188aa8d672d3c2f686b30c26131407f821d02b22cfc2af82e10f1a23dc46f87db0f5e2ac2108c6df09f61b44313811b13f229e443089dd13be210c5a38b53163e107c212842708b20c145308329059e1a3c0f68b51159608445b486990b321d5c35a848b0e091d5e44a824311651c165a78757154622bc455857f0e0a27ea551c243045a221a3abc92d129e246444b88b507ca0b8401983f50eae0cea54dca9316c1210e4ee88610dbe103427886d50da229e454d864500aa045c08d84830912109425a8b6a810b2d1c4ee86df16a62184206820d010a13c436a86d11536277c322805502362c7a042cb470dbe2a8c4218085108e28ae2d78698810b277443086df138e2d1c551884313ba1b7c43089df16de28ac213844f08b21ae4565848b0c1a25a44a6896b120224ac44a83e50a7607c404283f70ece1f6c3d789fa968f277443086df0c7a1b7452585a90da613ec20c85950edf00bc3b74aa393ba218436f85fd0c6e2b2c3698b4704aa277c2f380091545210e4ee86df10c2210c2278b5716dd210e4ee86df10c2210c2f68acb14562d5e5ac8b6d16ad210e4ee86df16a621845b1884316b3191415786d290872d644218b5693bb13e44ee4843969e212c41c8843107a166c5ae4b6396de113c36f8b5314562b2c30685fd0bda2c345498b6296df1b7c5a98a2b159618342fe85ed10c2292c34b85990cc21b442788b6315520074010840895b310f41f28ad896a7115c3df4a2b968e1914321863710c21b7c2068b53145613c425a86d51536015408b811b091210945b5c2cd06ed28ae5a981010dbe21845a386430c8a2dac0208b6d00aa13ec36a811b145627e42624b6d847220ba5b5cb53020208341484b698b5e15da5a9c6df16a62d1a5acc1f103de2d625a3c6df168e1a625b3c67b0d02184c1ed4b478dbe218436986d109f213ec27484f10b3216a42d785b516b60acc0e9867f0bda1acc2fe8b4716be2d8e5b18b6583e207bc46e4b6396c6089c4744b6384722d865a788a9115e2d744554b5f889e101a5aec2e113f6157438487b496b719bc1ed83950d69) (ReplayFast.packedGroup 6 0x14c4638855c9907044c02f4a339466157243ac875000e00143da4c818a7231fe0f9873897f715345fd4c7d8a7207cc3bd4c7b889e107263cc115016931de2a785510f5d28ee2038409020228ea63ac007001200b2639c42107820f82638c2d508092c3e17c8b0e98df0f9423a4c6d8f961d2c2394c6b8e8e1f5a634ca1f0d15319e1f188aa98cb0d0c16382fc98c7129c2034a338e121c62209c6171465009601480250825318629d877a98bf00ec3b24c5d88620c2c62dc57f0d0a103a62cc5a90d3909e625082790d4d2aa63c38aa901561c3a62bc2c918ab0e3417e4c5388c231225bec54716fa151c2ba85710cce16c44d1816e98a304ac076850c989f1144203418b8962101a0a2c1450315313623687ec989708b44334b2f8ae215d42d9816e94bf18bc1848b2f14bd312617b8408988f0f8c207480188da20024d7c457135d311655b8486987330e42404c438bf615ba620c7e90bd112460368250819b12440664c3f8aaa1a3a066c0cd08e930f6019833a9877046403f4c398232121a61bc0f300ee007261ac6030d7530ce0c385e4986309dc35281a9049d30be2fb87e6985b0e2c0f5486590ca001400480070f1530ae219894896ef126c5bb410994fa1b0a036c10900da0342614c0070e910f3600387b28157127c1e64071882a103c03880aa984f019c1f78410984b0a9c47845c98c5225e20c5c5c90315308e1f4808307ed29063ce871889b7136c5204c0f89b629c452f44d589aa303a610cc0317c1307e35c86b70c32270a60ec5390a6e1bea60dc4d1180930662a2854712ba305e314895e982b151c2b84c13829a067a605c46d181530461f189488e8b1c1c3a24c0f8e4a142a601c2391805303629a8940981716cc34b4c098476220a603c55503261792602c3e30821300e11388a498030024002802e97ff151c3038574867f00cc19f4b5182be15925a3c6b9168e1ad25a6c9b90d6d2d0e25886b90d6a07045a18b51169a180c30b804301ea03f4243840b17fb0ef45a547e58fca09425a6c4b10d721ad40e08b4316a22d3407e804313ca121c03b8ab6969b07042588b43080e102c230839b05fa010c1648b4c97f718d42c747e58e8e1f925fcc23f11412fde170876b07e91e4e1f383e90ded0cd6220879286670cd4199850a82e705d40b989a8879b0f342854bf58ae615bc0df816897e705dc55e4bf18eb61c3a5f7c76907e92fb63c4850a97d722dc5f4c22911d92f9e08084c497cb2f94494842b12292f962148431121d2f8e45f823911b52f86451822d11812f7e1858b2297bb14ec314877b0fba1afa5edc5450b4a163a5ecc99711ad2f5e17882d297ab15142b74bd3916608e44674bd191b209064c6824111790aa615582a90e212f3e0fa8752979b23645e5c23911792f26232869a978f0a7447a451180b601642884bc5915e2f0e11688e480070b940018750978307d44604bbf915608e44634bbd915a08e44644bbb90961d4e3bd87dc862300a41d4831100061d4a5dcc5ad0d31126624c82e307e92ede4cb8bb5917608e446b4bb3931e22fc12088da97632ec45d9894b09b224ea5d9c4cf09a224e25d8c967129213344ac418f831e179a5d7c409058e10824aac963091e25525d6c4f909f600225d5cb49059e10825d4c19d0c392e9e482829d04a12e961a4834d0cf92e8e3d982310f712e860538414846f08dc4528249110d08de11b823511052e7e47685ef11d12e760be859697372e0c2f14b9980a60ef42f587eb033d2e5e1e083bd05a52d26018802d08412c9e08e80b895e70f041974abd8a762af242bc85715bb0a7c3614aa7954e2b064c285ef12e52ade08c80de954f26144288972954b2d3c42dc5ef0ab9215e53a88dc90a71ebc3be88518a6a1572427c97f0bde25b2425c2a70d85211e4b988bf12fa23d42998ab6908b0f1432e8841809e141241ec5550a03080c34744fd8a02014427e4839809a012428248378cce19b42f148198aa61a3a225c44b103120d608e80ba9063153c2c7482f84061a3c0a5821680bb086410f820302d500de02e803690572a8c452822f110520a644880a711c9112e225893b0876224a413c823098e1012411c40901fe1012225c4330896223a40fc7b508661f1a40ec2c905da2032404c00b040a202240cc963128a10d444e4815807e037a408c031005e165a406c5e30fd618923f4c1490fd120260488805843608640de816a900316b434e47fd86e60b4a3fac4610fdb16cc34e47eb8bc606d42f547e9836205a23f3c15d14011f6e2148ac08f9f10ac56e4011903a00423e3c8090fcd1f0640287da8f731fe43e747b790461f1a3dac80d0f811ece40f87b88f63209c3db47af90321ed23d4c8010f651e2e3fa87b08f031fb43d7477f902a1ea23bec8110f151d263f8878080ab1ff43bf402b8fd61df200dc01b0055008e3f480228027004c3a44037803600da01ac01b006900260048054800f001c02a4005800a0152008c85100211f9e42080108fb720f400847cf906a00423e3c85700211f0642280108f73214c00847b790b600423dac84f00211ece41c80108f6320c400847af905600423d4c84b00211e2e42380108f0320bc008477f906e00423bec8290021012e025801080930124008403180620042017c02f002100ae01580108047008c00847498fce0042026c04d0021))) (q (q (ReplayFast.packedGroup 6 0x122424080f701bd362e01e84c89b1301e406f4d7190c21b546b886d0910b230411788849b0f166c48e4c7590c2001463a4beb97d6234a6c0c5331b01346e68d88d09b0b235411d889a9b0708ec44a4d818afe167445c4b7796ee24a4249894a9aff027c06443b3832e099a1c5c1e70912120407b83950991079e1d9838b03cd35f614a8489090203dc1cc84c89af703f414c4d79844e23626bbc22d117935d60f086589ae721840038009000a1eda1abc35506ae0e4c1804d7182360bea6b7c1df180135b6460823b110d35ae11d888e980321846004d698bde250431b89429a7f234411c88b49a3708ec44b4cd78b36335a68cc59b1a352a962e18aa48caf218407980428cab1954029865699831a1c6604cd78a6634625bec01719ad26a601489a8961f17ec5be481d85962072188c60f161d0b0e161831097330f145cc4ac58a762b12617c59d185d340631486c0973b15445ce4a118aaa34020d4c647142105160d4814497af15245eb4c1383ae304a689c3bb1a7d15a62b48d1299bb052466e4c7980f231e263bc54d18ed359e4308007000a00243bf4d65918208e44524a8f951e358e43080050012001c408476f90c21dba600c0071801358624d89dc9abf002c0b289c69abb05fc2c94d5b840e1a3a6acc4cf091e142a6abc2750d49053e0a7817e9aab169434e4d1b8a66346a6a9c14902d5354614386ba88c7118c2034b79943a1e3c5bc83f4839718c436081cb1a890076006801c9a9f2b943624d4d87c61c826a5cafb0d81352624d86a29a8f13441f1849b081e2dcc3514d458a66160260dc4291835350e2478a7f1a83133c53a4d3f859a0ca269ec5fd0d6934ee1f584d915552076178881c9a7319742f24d3787c62c5213fc27f094a1a9a16ec4a305ba0fd23aac30b02e61d5269ac09d0431136e5368a1909b534ce16a856e9a631f7c35f4a858fbe1f743b587cd07ea1a8c16a8a849a5f09cc3524d2d86e61202092c1250a1934ae16783289a531a4c4ed85609a4f03741364d258bde157a62fcc5f079d2f7e1f18bde9a47140c20f4d2185960c0268fc0dd090d347657286c09a37126c68cc2e10aba1c243e986a29a2f0b2c17e4d158f1e1dca689c2cb19d534460fa8a408ea70fac3a98cce9a1f2dbc0bf4d0d80f61a3a685c0c7019201d405d4d09812e101a683c27311b93416143820104cd31564d18c549a0723744868bf3120934060ce85e899ff080410b8cfd85060a140214c5b8406152c10d82170ae215cc07e839b0382010a317c20704121ee20b9ca0714da316c20784150c5e1a141f683ef02e5316e5038a6d18b533ee237803506a533e63a687e299ef113c2024cf5873a04040214c1d8402323a397c77908e631bc36183ad021601a407281cd008e1c7c4d3872f0dfe307406781fb0ef512fe67984bf097a291414486b699e71ae435a828b14892aee4dc828f0d71116e1ec845b0a4d0f2e2fa8aba81d302ac285850d079603a4388486990d2001c00280090f7133c600c80170ac9330666081f70dfd33be01d87a70bf1326e048809901c1217664d8482893b21740038009000a1e02095c12b093a14324fac86113e928161a680208fe31fc45024c8b8fe2322a63ac7f118e9104e3f884128c0b1fc43024b4d8fe22d32540c7f1150128ee3f88a3a968f1fc45a34c1f8fe2307a600c7f118012ea63f88ba880971fc402548398fe220e25cdc7f1173501263f88048805b1fc4016404d8fe20132017c7f1005d2d263f88b4880631fc401848118fe220425d5c7f1175527d63f889f48c231fc430844bd8fe212f230ec7f10c392e0e3f88b82938f1fc44e34a458fe229124e1c7f1138527a63f889e893ef1fc44fb49c58fe22712021c7f1008526e63f889b893831fc44e04ced820203dc1354ceb87360bf2674c2430e91339e23180c299cb090c3c04ce3871a0dd2670c0f501bd337e0d281c299bb06c40cf4cdb81ee038266cc0ff043128462a685968fcf1344285436184f61aaa162ca11061a0d84162415b94021f9c0ad4cd782ba056e0ad89ba95072a0c1fc4cd58a9a192c6574cd38c8e1b4a332c6650a550fce194842483ff0fac26c8410827f0fcc390806b027e07fa668c2a50e21333e26c86c2999b0fac26684109997126c56b4cc98902331e1e285e2998b193427a86d899871b6433386d4998307e41f4877a997f10bc56d4cbd89261a9a65dc3e509260fda65cc1e1057532de0cd82af04dd32d608780ba996705fc2cb44d785820d7a155c2ab09ad0e161c1838515ad32c627186d4995f066c2f2455b8f9a1a8c50e877b0ab60fd211ec23d0f651fe608f811904d51fc63f8822d0ff132b62c78cab8b2619040bf45398192031405881348a6f14dc29c86f6995314ac34a852888731a2c39d84388ed31da42864ca785c2057c59f4ca580a60aca651c5ad064d05ce2c180a502e5328639087ca939710a41f18adb13960cd264fc135021a32542414c9d8a762c8a64dc3bd090d326608b82b2992f030464ac1130269324e2688856992317dc13e86aa8c0b181c3028042991f025c10c4c8d807e00f43114b219642160a3cbc797067926a6186830f1351322e146828f0085281635b86b5051a0a3c5024a818d6e1ad42b881011501322606b8486990f0fac39c41c784d206cc1374189838e05040c44c8595fe09b40ec8b7e98e3) (ReplayFast.packedGroup 6 0x37c44584ebb9262235451c889a9d7323ec1f188f89d6f0d3475ac343083939c6738892a9d6722f44798233113d3ac645f8eaf91ea08cc4504ead8f221e6c7548eab9d0a3a7a754c96b127a25a448b830b15893a7e2b08aa51a2b234c0af88b69857248c4c8894912fa259c1858aa70862345420a4a59930225bc4bc898d1a02296455249db931e2644615869313b62a9a2e4ce851d3e3a9c69485c913013a9e4b5862912d13a9637185269d47014c74e4ea191a608ec44c4e9f8d821f7c3c887070ac21a4c4b74e9d80c23a6e377867e9d3305dc58d4e97909e262c4bb897f12da250c743862915413a564c8894709a22592739ce7312793a4e4ae84d1127d3a464c5894309a22582747c5510d1d3a3645a8243112d32764c5897712fe3a1c3148c9c9d17262c4bb8b1b12fd3a26121888a9d0f25dc185891c9c4f389c6e04e85969e25ac29d89689d07014415d4e8192ce24dc21489489cff25244b38d61126d39f624d8b149cf7060c0ab4e759316250c4b084d11ce939e64a284d112c530ae4b38c2b131d39de0f481c29ceb262c4bf896d0a6a1b0c52c855c9ce713444ad4e718936256a735c5351a51389e1038e270a961a3a713c4f51cd6081c005885d04c6095c06b84810d1e0d8c1df814b1c4e1b42737c6cb0d3539b67368e6f111a10d44944e6f885210bc4494e6d92762494220888e9cd7399c1b18e0f0d75399e24282570d752f662a58d5a8483264c5ec8e690482213c7334e698f7a1a4c478822b1139399e3e689b086930d241c9816e9ccb010c1b58b9a9cc708042f285ff1706370e67e8dc29cc3045403c80ba9cbf14d4519433986160f8c19c87590d15397601b80c89cb708241374e59887e10b44b384df1291395e0ba862d0b0138de0038e369cab0a3430a86b69ca721745a584869ca318e431d8c749c9f2b5c1fa83e5127111a61ec84689c9b07f43904e4b8c8e1b62724c68f040608140184e478d1a086a059c0b30849114604b84509c8b165c2ca85450b81390e2a8854f0f712cd61708b349aaf09d46ab8e4198d6094271fc323006138e671a8e389c7b35bc2c94e3b83a619fa3b4c76907ed38e608f83c503c238de00280090f6138d61e2811f03c2001a399c7330e2538ce1b98dda9c63002400280070f8d38be22f84b9080d28be5178a369c5b00dc0634525818a030407881350a4a1b42715c3e3168938a6459823511d111de24984769c4f014c028804301c20dc471281e90c36070a712c6750cda070a711cb5f19ee03f41cd80429c43120c24080d706d6010a70fc6990d3611b42dd4b8185122e02641c52f1906149a6cbc4610b6a277a5f7c48d05c22fbc6cb4b1b8c522c6c55e4e1d83ea238a70dc6b90d6a184e3098c8a833306640034e19915a090c4474e178b2e16442d383269c2b194c3694e1384da045c0704e11844e2322707c28b1c1b0a240214e0b8542238a704c28913e912fe37484be9c0f08c44714e058322099a701c6390c76001267accf50aa615543a44cf58bc617a40ed86391851118e045846290c3218467a4cff90c233fa67dc86119f512fe43084be99e721846794c5b90c2316a3f8c8610fe1322e4308c8a88272184209460590c218125a6c86116992a064308a809477218451d4b4790c22d1a60fc861183d2d0e4308b42975321845d44b9b90c22e6a003c861000d00164308004801321840044bad90c22eb2308c8610c2112f643084bc8c3b218430e4b8390c22e0a522c8611489270e43089c293d321844f449f790c227da17dc86105f5010e4308042937321844dc49c190c2270266dc26d04ce045c66d4c0190c230040028009000e00c42ca4e0190c212cc25780429bff0fac2668aaa88a311442044dfd812e37ee07d84069bf310b43494d258a6a34926fbc86119161adc0df821c879b218400483cc96ab218427a84f716a9335e2f78cd69beb0e6c1ce840a9be70a844c54df191ce05dc4ae4cfd90c233f26f7c101052d317e0e081bf043d31462858c5118bd37b624d8b38806b21842d680349bd721844dc85e48ccb198c3324c2990c200246144de9891228542408de781ee36226f2c0750169378e157826703b61b625c2c11f170912ee34685931062077c0bf44b990c212e425d80429bc310c45554ddf895e121a6eec2a10d89376e2f485e303b6067a02ac861000e001400480549bb3178c2f385551baf07640cf4dd590c212d425b8c8b16992aee4308abb0d69374e0bb859f0b0530ee346811d187537461dd82cd06e9373e10482070f15373632986d89b1304546c44dcb823e37126e4c5a30b21371e24986a29b8b045c2414dc381ae09b26e0c05100a60aea6dfc62911a536f632186d09b7710ac3e88db98ed62b5a6dbc11b00fd36d624d84d10f9e10a41f187df0fba1f8c3b587750f9a1e2456b8ad3081e1a8c35387e705c603ac18785f718bd36ce15381f5044936c6056804886a71a8c53e8a74806b0d441a9846d006936be22b8d129b5b2c4453e8d2e9b57114c20e4d9f85c2367a57ccaf9167136a66978da794fa2b72319ca190e961b0c35f8473039a0eb4319485b8a6a216a6d2c373064d368e18585ef15413686170830b1b3f166c5504d9d87c610ac3594bc19782230a6cdc38f06ed366611688a29b2f10a4266850a9b2b0f8c6c9cca10d453646453822911b9363e08d82b29b1b)) (q (ReplayFast.packedGroup 6 0x31541a68f3d0d361eca79ec009000a166440f8d290e92057c6ecc8651a12339262acc551bb20bf2722c4810906315c7678e449e37172403e88151b9607840c589a318aa0dac025834d080e3b3c24182b50122074c0ec86cd0d6a05b478d4815852a3b4c0c5881509022e641e28d211bb301046ec4815852a205279dc0411bb5062e0f0818f1bb101f60c5807d0ace394c79cc2610d1d3cde3d8804d09961ecc36187df0e0e1a4c21b84471c62137c43a4f3595ca340250dc7b30f621f043e386c3143637e2799c9d10b121202798c005077a347a797c3e31cf93cb611883cc95eb081457a4c3d923622dc4ba8941187a2262795c98311e625ec5f988bc9e531a9c24d89309aaf07c46ab4f27884a107422c8c789e4b087c76784869a07240c68188a69e470f6c1e34f219326138400480051c6210b43e04f1f8cb6358a78ec38d059205ba03ec07d05693c6e048808f0526070c0214c3d861630f278cc98f1302247c4a289791e2f34041858f1595ca2b12652c21f04152d065a088dc80fb32940c585671e2a13d45a585c90d1e121c03e8ecf156e03d4105856d043d3c560288b4b1da53c0e4cb889d0476235a120c68f0906120403e8588831709040c585c91ca603742c482570d7609846e582d51e2a3c0c15d4f158b320abc4da80091ae61ebc3be85350bde157438487d313622194647849d048630a277ec81f0d2516265a582c90099062e1208dcb0b12394c35a8ecf03160d3462b8efd09013c4e68484071bca024471f84209b7f36fc4684f1192e626444a48923158225f4787c30b15413c364ed86c30fbe1e44383869312de260442d898c8b13162415a434386863c1616383269df3260c733c62912f5162612085c91ca6045c7678ca509ea1b3c36684e30ede07ac2c48009000a037c01f82fd1c8b0d342034589822e3b3c14d859903a619fc2c4800d0596037c07a868f0416262410f81591797213c4bf890712da3be469245898196012c03e8589080e1194402888516ca2f2c7338d908b132edc5898407153e16241a68e449ccf213c6ab41eb86960e4c0f54ca59ca6045c2408ca51695214e33a816d0526070a120c241052a214c73386b50d9a3c1476982ba9e170f8c5914f0994321b0a429cf05052a3b4c2e4885305753c1e21e893a90a70a547698e2705aa16644da8009000a31d46b982ff0f821ebc3be8a150bde38c442987090f8637e41e685b500213c1612082950b92121c06e82611e07012c165868e9dff165c2dd424184820a5476982bd052a26d440ac4870012001440a830092c7132c27784e113b6264c36187df0fba1c1c3e68693126625bc4c0898d1bda258a120c2950902090415a86cd0d69090614a85c909023bfc1204ecf80ee3b3a120c295090e120415a804f1de60d340ee81e10d9a138c278869b05aa16644c982411d0a261c34987bd0f1e1f344c4884f1e0315744958d4912b50906730804f1de60d3c1a68e270b32165c346854f1a42012c01f80411d8601dc09a816b018608741204eff83a60784778867f1dfb1b3415a4efb909e1a9277cc9a51a5d3bde4b98937124626444be8ac11a32259a77acaa713213bce17f8303001a2052778c34b07260c0a775c3930cfd3b0e01f8041052d389e1a182c705fd17267138dcb000e17247758ec31de13bae2a5856d1dd53bc62e48e271b96001c1578e5304ae1aec5a584810996081c14d82d51d1e20bc777c5991da13bb63c8855c9da32f345f186c31dc61f7c3c88eaa8e8b08dc4c645c99c4e17246e5800703b207843b78eed0a9615b417b82f90bca055c7778b4b0406394c2408ed1019603d435d87450b5e11946c24a67845a22da3a2c76f000e07642a58157084e080c0f68599056a074c0f0829b0d9a138c0f5867f1312241c4c388d50d261d145334eed9d8617240278eed069a3bbe0058e531d9e101a776c04f001e002c17e803f01be394a761c5551dbd1726713800f1d8617242a5856d13323bac00380db023e12145a5836b033a05bc2f285a70b621972775c20703ba3ba60cb815693330abc15880068b933b0c713800f05360b542cc8301052a0bfc1c98a110686120408f8e35000e0abc5ce85c90b6a2664773c4cb1d0a262c77186c30fbe1e442ae8ee5909e26222e4c11f000e074c15785c913331aec12b84868b93166414d8a111db638d410385c902b2121c12b89989dc722cc4b4896b11d234045728bf29dbb238476ac22d11553b0e007800b1d86159c1808295007e31142404ec39c4e3b541a7834d05aa166476e856d0b6616c47618b4b1dbe001c08f8edf1b8a001a770ce910d853b7e0f081d90bc93b0e7688481023e001c3b781d902ae080c24380f1056a047c27184f11a163b0a76ec00f06020a5401f8ed09cb3132c2b08d290f1a28643618e59126d3b6e52c898e8b933a1426585990b7219fc37784df0b9215843c68a190d863b6645f8245131d1726495893d12e617242168a589daf229c12188889dab003c0b7803f071a3b467688ed3823e045c2424ed18016037c2434ecf81e6037a4cec99d123e25142188962957f25244be8abf1245389e7138ecd80a601441594a8395061a4a765c987048a22e2764c0c5018e03e404f4ec78a761602762c93107c6250a761c993130e250c34987bd143a3aea760c92f0a7624b275fc98d1d7b22f411a88f29be3) (ReplayFast.packedGroup 6 0x13bc3b7800903c2165a0f8c18b03e20bc4007800d086601f42b685670732138c366868f04161fc426480ff0202087a0f8c2b500fa07c41ff818b05ee129c219811f0ace13c436686cf09ea0d0c3b781eb0b2e1a6c36685bf023e26dc15941f1886601f40c5856d0ace0e642cc8021165e169c2d882b5023e122c16a84f109c61b343478b050fe2264c4cb81f0960b13c42718993130e301c34987bd143a1f3472c8b05126a25944ee89469cb313d410182051d7e012c78d4e3b9806231271cc92f1c7224da582cb0511a925e62158ad6886710cc1648e3b00f907c64998909130225144bc88d707c62b5c29d81f118d138e6680892c9b2303fc080821c98d70784368443380fa062c2b384330ada380425884b31bb20acc02981d903a62d2c0e1848905262c4c06f4433831615b42b3807d004216c42194c0791f23ae458a4b8f8de61fc45db485382ae012a222c445085a223a219c399165e3b2a15ec42d162909261e28008831710cc03e824908f2062c08f82b28493092415a41938326001c2aa8b8e849301f421982491cb20ba4201834f069a0af442985991c7239bc70084b10966129c245829b180e39a408d8117009201fc404868d03da179413ac1871aee2f846c88275160a31ac1274e69826a0acc0648edf0316012c05c868d08fa01fa71cc4b1094e122c37a86d103c20acc6c78111022e030c24485dd08961d16589883d0091112e3a2844b1112091c484444b889609cc3538e390f9a39a446b4e9b80fe012272cc29507be38ee00682b890a701f4219824906960d3c1a683990c6e268c180840309623804603863713d6214c1598d8f0222030c02488091e05214e31b81d903a63b7c33f8555009620244294dcb946e2402124c3990606315c17e84b30912003412442bd80fa0e6463282bd09e2372a15ec43300fa38ec08f847903160af271dc07d073231946e5cdcb069a10726e5c3990606315c25983ff132926de0f08e3a886710cc15a499588463624244443380fa26dc25883ff094e122c16a8599132a047c36686cf09e213d41a1876f03d6372c34d84329aef35dc4794a8b9dca1a8c3e887910aba2ac2219c4f509e21b3c366811f086635cc5aa881f8012001c00287af0efa207c2f78a8b10a110ce0e9867f0865372e29885971d09265603e8995001a0b2415c49959bb201f41cc82fd1b960aca219cee5130e20543de8693132a157438487d30d4625942198946902b3b9440a4e398d261ef43e686a7048e227a15cc2b9091137660288117169612226e5c07d136e12c425984a700a6013c0f08b4b0912037c3688a9f0b5a16ac37a49b780fa0e6414a83df1a42003415c89b709120ad4007800d0d9a1adc6e2cc8b163934de4958d3712dd2e463ca8709143e1f0c349893315ae25120c2c1f514650426265829b0b3204244b88983132226344c485350b5625ec45e8b1b030a3962084c1d303c2014c08f84cb09160a6c5c885050a2a19fc77286a30212262a5c8c1d303ba0784245829b0b32137c2cb8a1b1d36213a4dbc07d07320a5477883df06060d341a789b70569286e74286a30fa21f2c3c88a191dea157475386c0936f003415c8489023e1b3436784f109ea138c00484c903a602ec07f80fb0cfe030c34d8237130d20563e685c98d46262215cc0f70493045c06f407d853616642e4807d057209242b38edf102a0bc46e582f71b8a286c798804d0f522e442d785a50cba26da6e2ca1b0d9e179412f868e9437120c1308a48902b01f412485671dbe205450d811f0575286e03e82490572172469689d109023c742d88010902b09242b382b900fa205436789b78bca097c524481585720ac403e82490ace3b7c2b685c91a5a2744240804d0f720dac5978f2c88c733f410e42498492372c23182ba8493286c6e582b90492118c798807d0b921b3c27a8869134626dc62b834d0e9208a46ec446394360ae403e85c903c2076476f8815136e1a3406e836b18ae09b42318cfd1e0616d4672c8ef08b7089c46a42499436372c15c807d0b920b5469689d11c42120c240804b0efa01340168031032a095c62b86bb069a0d2c2118ce51b8a179429880110b6a0f343a4845b1c4a05b460e82490f01116e22d8f3c9b8b00c401684230f62012c026829b0b32189c62a83cd0d821f7c3838efd0a4e199c3764ce58b9201f415c89d11a5a012c0268dcb090600c4016834d08460984710803d00361204434868f0bba1b4411887b30dc21d2409a8d0b19c9286e15c807d0b920a6c14a8ed31a3e120440a89b70d9e38e41e280090c4e132c2cc82ff0f82013462a83cd0d82286c3ef84df0e0e2bb443a4c558b6a16b432e49b78bce098c243481583c2268c02542b9902a372c03e85671dbe26dc15c4b91800a3cda4dbc9b71b9601f440a85671dbe17241788b911732001436686cf09c617940f5819f035e19fc0084b919dbe120c5c880df007a375c2f282b9172218dc00849b780fa20542b38edf0b920b542cc8dc5023e2e640048c550b663c846b989b70d693c8608f82bd1e3700141e680090f8213c427187c71e423cbc43a4dc580fa20542b38edf0b9234b462a85b31b8a2e8c5c8cb910009315678e8f3b02dd26de36682b8902b3c6c6e582bd0b9201f440a8dcb1e3626dc00480050efa1dbc01881a91ace14cc63a8a1505aa391436786cd09c6)))) (q (q (q (ReplayFast.packedGroup 6 0x2402722cc5705fa0e642404dd9853e242a673c29f1209286e48488f1054e3b6a379c15f11b119d625883de8b6f001406f434b894e0f7a15ec4811c8a01445a542498aae055400381510c8a1b4c33a81e282131f0c349407d9b961a9c59c884280f7166403e839900f604241a582c9059609242df82bd0ada16bc2d285b70de63c6c15d496392ee18a44bf46f389160a6c4e1804301ae03fc24484631316132c36187df0fba1e6c3e68f2b0ddf2c6446a42bd80f60d2c12485bf05960b1c16486ef05d20af42db82bb03c2077477f42bd80f604241a582cb00fa1bbc70082490b7e0b1c16486f30576074c34782f705791bce1578f2d12c627ac1dc80088ddf01ec1a582490b7e0b2c164810900fa0e6416a83030b6a16b42cc85b70dde122c14d86f31435298e27083c69437262c7728a1b102a1e6479546f385120aec70382f70d1d1bbe14d89c30086035c77384888b6f258c79b434b821201ec03e839903d616dc1a585670ada16945978e010dde301a1a5c5b700fa0e6408481eb00f6122c14d8c6506020bf425384b3080612c4700834f069616b40ca86f3180e1a342aa8a6308f211f463d826d04e233f45e68be315f63b82531c5e703c231541e28a6300991bce15782b10f5a04d40028c751852339c121849c8b6f01f41cc810903d601ec2db85670ada2cbc70085bf0dde1bcc15d4acb98f6376421046f3821201f41cc85b70ace15b45978f211c011bbe15781e91e0516de03e8399021207ac03d848b05aa166418082fd080612c42d68ee51cd22f34289836111a9144e74287d10f2215744b642f784023a6a0f5c5af0b6a0bf2084c07b00fa0e6417b82c9058e09242df81090ada0bac0f589c309560a2460f8e070012144c1ed86f312c61b2c1e3451385ee01ec12485bf021215b403e81eb13860a247038acb057507ae17b810905e215b403d82490b7e0b2403e839903d6144c25680430b6e261c25680430dde0aec703c1d903a6070a377ccfd132d19ae75d89428b6f0abc4b1848904c6095c73b4513899203fc231844a83d704242b6807b05ee09242df82c7059201f41cc81eb095a010c289848904c6095c0e186770cd507ae084807d073201ec17b82c9058e09242df82f103d60abc7968009076e0f4c2b2c48901ee1322084c07b05ee09242df82cb058e0b2403e839905360b542cc86ef0212129c1ff84b105d23b941ed85b70aca381c73a424985960b242f48edf1346098c244811f0491042603e8ef10dde0bdc16382c900f616fc08489c309563d042dc4f439262250c13a89869e83159414486f30d6d381e219841c8acb0abc00484f50ca20f1a084c07b05ee16fc03e839906060d3477886ef05960b1c164848b05aa04246be84ad008616647a0848904ae098c20e89870576074c0e181591dca25b42b2870917221f4c70386a3085a24d27a0c2af00120f1c32885b89e77157438487d313122ce44bf41098212258e15784f500111bbe17b82cb059201ec03e89631c023cfc03e8963096201ec17b82c9058e129c17485bf1e7607ae37781eb05753cee1578f2d001219cc1db8a4f0b79258e17b82cb059201ec03e896313863cec79fc1950bd13cee4b1807b00fa270c2558399060616ac77882f7058e0b2416a85bf05123cb42cc82bb053607640e981c302b23cec79ec8bb045a23c279dce851e763b8c69485610f1a286471c8245087e22c279dc97312ce24dc21f8d2892c701ec17b82c90596258c79bcf39091119ae71281c3136e19ac797c3c70011258e03d82f705920b1c7788f2d00fa0e6418182cb05aa047c0848edf134618e40044109823e0a6c2cc896302120022796c2af0562002427a8643078d3c862b6856700f63c6e0e98f03857a1a3a77ec94109a2257a6ecc4ef18e916fe08f8dd885ef01f41cc807b0b7e100c70082f71dfa2eda606cc0d12793bf61008cfd08c606c40b1826d01b6037402582ba83d7014c0f589b69d37081c0b64e6f8d1a155474d4e69840233f410c42f780f601f40c985bf056239a417b8037094e12cc09a8403073215b47374eb591b208ae479822b113d39a603e85bf094e01ec25982b1026a3804201819307320bf41a78e6f1cd206f410082189cdf118c73447ad89ea19343d64e6981923c0a72cc4f10839118e1008462980f3b7c0ca85e50bd20dc432e4a05823631d22dfc07d07be00842d8856d00f60e6467f844b932e261a15ec25f04a6070a149c2010d1d09d61f182bc83e311e42f183c50cb9064e1ff8a0480f701ec15a418b958623ea03dc1f10316159c76f856d00fa0e642458193057201ec2d78b2f0962380434781ed08960a6c14981e904ea070a0c9c4790d9e178a03dc1f10316159c03e82b900f6129c0c9444b8e8a0aca03dc07d03e20ae403d818b180e0bdc20183ff096216fc0f8818b0ace3b7c03e848b0b3200dc2258d8f018916fe03e81f10572301c700840303160bdc2b38edf1cb216fc0c5856703e215b431b85e50366087a72cc647107a39246594c0783e2062c2b3807d03270084502834f03263b7c1598d8f0222031c78141938d1e20f41028ba280f707c40c585671dbe01f434782b9180e0ffc700841f023601ec0c9802c857300341b982b8980f00845028eb497f322fc5fc88da960b087c610451389c2145428989b7001107c60f882b48d9b12b40214433823e) (ReplayFast.packedGroup 6 0x28446a882ad090214141e28ea2855b0144027865f1d3908d67d6807b033e0a3c2cc82d51aa2347c180837901da3ec409f8a11136a3d6c1248292827f1ecc3e087490efe012c3be802300561edc02680490f6a14cc576843f093639f43de8d2907ce0fa450e87cd16fa0ff407586a681db3eb41808379033e3544778807b051e347c10682d50b323dac7d78fb11d4a04fc0ae8ed901da3b720e5c235130103b67c883e31d0a1d7c76e8f911bf210b43de87c30f7634a4076878f0f3a286453684db1e56005c552855d1cee009443d89750bee0ab40e587108ebf2964162c2a111e10576714896e827f092c23885c3142233d43d987c10efe1df4011801300561edc3e3853304ea10b46fc83e31a52129454187bd0f861eec3e2815d0e2600ec387877b0f3a29b43af813f058a33027d8cfad0b713ebe06d84e509093ba677480069f5b067c1008f9c9f2b080410d4ea589c63a9233ac5e31e96197221bc91d130e24c44a1843715050a3e100838d052a33f42b6826715fe118c06e8657032a06442c4419f9842067c12086750d760a3c645838d1f021a3c5e08f951c8d3d3e73a8ee2833f3d540cf82411f263d3c6104f898fbe1e6c681484180a621027a7c5b503d60e640208c571d863c1c200805c9e933ac45f5818b1dc2215c3148e929e0f2f042034beb9d761f7c3c8879b1a063da45528f4e953f3d245f587df0f2221445e9419f98423d5412082ff0b5a16d41a68301007e389c14a83df16863c1c2408487033e2a7c55b4f4f91d20a9c77149b38fa21f2c3c8879b143239dc4d98d029e0f3d5412082ff0b5a16d41a68301008200fc14a8ef107be2d0c03d8ec31e0e3e2479bc14b02d53c1e1ef82950602010401f8ec302663e240b58149028e002c2f48f4f1e6e195427081e31e8909061208f0709621aec17c8f1a9f57258c58887df1f533e5c7d2c79b12fe3e3e5628e87128509067aa85af16863e3c12081931f493e9e60188849f4b129c7d04241848230827cccebb132109067aa85a50b5e159c5a1824116023e627d1ca6711d93e662b68e5318722f047ce8f5f043d2c067a58853160109062b38f9916960ef41208f9c9f431bc434d4f9f917e08b447a4f9d8ace1a3a7cccb13107a3e2a7c7cf550ada159c59785b31e3a00842b6803f1d8630847c4cf81042d2d0e7aa807b16863e242d285ad18ae0bf417f803f07323e045e0868f080e161c7c74b439eaa1b6c5a186b50d6e0e641ef89c3037a159c5974f8f8d2a1b4a7c4cf5500f63e247c78f991f253e6e4d2855c9f3316d40f586df1986315c01f8ddf0da613dc27a86450b6d3e5e45a822d11d53e560a588049f2722e411688ee9f1f159c3478f8f18413e46456822d11c53e3e58982031f171d2411687b89f1301ec7aa82d50b323c1c1ef830105fe0a54713834d0b6a39646588f8b1f12057e49889c91f1e25c44bd88bd128e2364299815f1f1b0f8c7c64f8f9ef61f443b589dd12853e362148b3e9f1732c47c48bbf1392126c5e64f899d8600fc7c08bc104313c1e7aa85b30ace008478e856d165e00fc7c0868e97cb2f944888f0712493d367a6892c9f0f1ccc4a34f858936273a7c1c989093625827a6cf4d12f53e062438c39165132c63708cb09b4f369c51b4f7f946e29f45884f7d9ede28bc1224f6f91f209d447d4245848a3dba7bdc6a704e62c644614f799cb22d6c1e183289eef09cc13d88c29eeb3dc44c44f73926a09d44a34f71946e241a7b7c8ad1bf222aa7b6cbf311e13dae26f84809d773cac5728eba846b22dc11a88ec957f24344c2897d117e23d460881f502ee14ec55f87189ed322dc1218898984b30944c74f67853e23da22fc45f1a113d963618ce70c523c62120c20304813d8e03c802c978f2f1c4864abf8f3a2afa7b0c90b11fe126c47c4f19853e240a664cac311fd30964848c251e313046608893683172c440c588fe90a70dc466441998332214a663c371198d3d7e07a8b289ebb300c3c5489d86e2138424048538bca35bc429865c888b120c24384f5169510ee49f8adb112d10be21d8945126610bc44e443b888a249421d888c9eb713dc03d8cc29eb308c44344f5791be2aac4754e7d879a001c43a8d731cfa1f026f0c92d124a24a46f0890e90e714444394f55933e3cf2399c93b093624920b0c73302c12c5614e88e081db2a0c0768b149ea7358c5ce88109ea301d40164f4f89ca3cda7a6c49b12b93d2e2f181db0bd13d26477884b120d3d1e481884b11d53d160028f41800e00420cfc3df06020a5401f8041090e30e46c48ab70016108442285050bce014c0cf4a39928e24d446c8a39113d334e027865c8d93392c2a68b8d19a613dc36481a90bca075c6b14f37890a14a408680de9d370f8c51942bd857a394c74d84069e5b0efc5a54f21857a394c20384f71d9d3c6e6458c209e070a8446e4eff8aaa06642f24ef58c76380c31c8c29045a21a25e0c4811d36121a571cc570b7a18d4571423d847a1e2a123c781048e1eca5b2cb6517813b864a0895f19ce294274dc1191d9d353e490897b128e37646a78a68996b325406444479cee0a9c74d41099246263c77a89670e12111c08448098192202465a80c49db725cc4c289911dea269459c4ebb921625ec4c188f30c5226ca74dce9b120139de73b88e89d37216c4824e7791da2e7c4284e75853e)) (q (ReplayFast.packedGroup 6 0x2d8e35d82ed1c192b9e5738e2496c333f41334ae785ee099a2e0c2e90b81272e12486c290a729d447447818362085a3bfc18103c519ae6df862904f625ea2dec42d1ccd144e1f18aaa8503073c14043b3876e0f1433f42ff94ea23b2140c18d03b63bac02141999872214c7a5800882a323544b089431262057447789cb113502a62de819f01da0b542cc8199015209c40a8848109063ccc5b189e3071a2d2c12e8e8f051206f40f5805305023b945e685131df50a062b38e7a82a302a40cc85bd033e03b403d84cb17fa347c2438c3901ae096c12e828105121ad436d86950dca1b9c3478f9d18e23a3c0a8865505fe13bc003813303c50bfe144804305aa166405d83b305fe027c1a780c51cda2f8c4b186bf0fbe1dac33543b385e625fc4bb898b12c61afc3ef879b1f1d0a060cf80a903322ff4243825d04b6035c61c85bd01da01ec1408e8f076613d40038f9d0d1e05442ee877f17260c023bfce851dca09c416a85990b760bcc02181b903c62f343138efb0fa21e443cd855d174639dc57388b28bbb1b7c5ac43b3833e16f4054819917fa121c12d807b04e20a0474784cb05aa16641d98f9d187a258c35f87dd0f9a3bec4c443b38332067c07685bd01522ff424380d7172607aa140cbfd1a3e0b543d787b7050213c43bf428197fa132c2ee8280815306642de819f01da01ec35d80a91e662d8c1038e0481530b545fe8d1f187202a427a84f10f02081c1d980068f031ebc3db877f8f8e00442cc85af0b6a16a436f877d0f521dfc36985ef0616189c55040a981520a04103826707430554347428197fa39f2054cbfd1872132c16a85990b5e16d42d481eb06f217741038267032e001c1d084ef09c22f3469f80a9119e236c46288d3119236fc6d140a98eee02a475687810fbe2d8445b40a99102209442c89851db630f461589491e2223d42508281015218b438847819d5a1f7c35f862917d11dde4af89671be22c6a2eec5a91a3e16643d787b10efe1d2474c87b8833316f40cf807b0f0231544e88481090638844f180db037a066436c85dd0d1d06661c681eb06e2067c69c85550eee066269cc38d03d60042638cb491071315603d819f1a7237cc3c08c5518e2004262ac07b033e34e473e8c5500f6067c69c85bd077a2cac62b85ad1a521a3a62ac07b033e34e42de85670b4a214c6948a488f0316f40cf80ed00f62d747138e4513a212042418e210f1600b402580490036013401880d7032a29942128c5519621b5464f86951a1608ec3c04c558cba31542d28c569d3b09942f44e459c4e01ec0cf8b5d1c8a39f668f80109cd717a4132868e9c8b11fc1348e2984120042713c07b033e2d746f9c5bd0b5e067c2da8c571a3e03b4026804b1872296269cca1108fe04fa595c68d08fe2caa5aec20716b934a6104825919eb012c69c413f840e04fa638c4f70412037465b8f3098c722d431488b6987b25cc4c2842d13212e8e4bd8eab12d12e864b186be96c71204241838d01ae010a576c2a111d92b8e06d826e950716ac5714a5990ca1f161138868847b082411e42ad9cd621442f782ac8f870f041e285968f67081c3bbc5511dd205f40034755840e0a3a379c04b009a01243a4822910d116f60768bb6855b1bcc45e428f809601340248f1e849337cc4774247854223aa0aecf83126104fe0ce826e81db067c03d820101da04fc1cc84031c0233f45b18462827f03b40cf820102ba04fc1a6840105fa086c34780411e6d04fe0cf80ed027e08042038091051e03b420380911a12091c0cf815d00f60ab462b82fd1c8a377c12487550b7a20e23aac4ef065231e421045bd85aa067c0768d5102ba091c684807b080e0ab472284cb18ae092450882010b323ac4149815504ce09c421f8f910b7a10b445e897b1d3223ca2dec91b12be2264224858190f6213448d8975102e226445b8755187910fe47482a11dc509262658c39080e024468482011ef213d4347853104921ea43da877f0f021f1c2ab87b908920c2c5d087770f3a374c67a801084933544100859914220554124826713123b94138896d18e21c243e98efa855b02640ae820105e633f402182670d1e06440ca8556848f067c076813f040211746318091048e0a3e2d48e8f0021091e076813f08ba318c048809900f6117c0cf815d048e0bf41c98c830dd616ea123c20105e616d467e80431c0a004209fc19f01da091c1a68401051e315c68f85bd027e2e8a147c56d05f2118a123c0ed080e0244684819f00f60a3c09f8246851f05742de840701220264684820105e633f402182670322091a0aec56d05f233fa076c19f040203b41cc83df19fa15b410b40ed833e0804076834d1f3a0bfa076c19f00f60a3c68f8d5105aa16647d6830105fe3bc4713804101da16d42d6815d002228441568271046b3a14772896d0aba1c243e9823513110ab610082670292085a11acab90d56072e4e7849b125d057668f8d51040232c47d7801114223a1432a8a631e8a065c1338271131604cc4b1897703c605c42c08d770f321f3477d40ed9f5a0bfc076819f00f60a3c68f85ab002204fe1008e8e81db3eb41808379033e3544778807b051e347c10082d50b3203b47d8813f142208d41568481187213bc003819704ce09c40ae81cb1d7e10b655289a515710ab66a882d51a3e0c041bc813f0082) (ReplayFast.packedGroup 6 0x1f7c3cd8fab1a052a7e0548a39096225bc7aa85a5099616cc2cc84ab138620e4165884103e2262c01b800d096e11ec03d8289147e307c04f88350d2a03147468fa50fbe2e8251cc96f1eaa02a4265839914722a7c4208b050602348418185ad108a07c46a64b05953e02a47aa83ff159725bc7d04839815211ec03d8838953f28e44b78f55015211e4265839909160b542cc834b094e0b2c17383031e9616b476d8ba1102a1f7251cc96f1eaa02a423c84cb0732159c2d285b31472211442085e3153e35340b74a9f815211ec03d82f11c0220e60cf8133038e082441c4a399eaa16cc2d2856712de02a423c84cb0732122c03d84a7095a1384272816f0cea00244c58ba10fba1f345658f7492df3d54054839900f616bc2da81eb060600dc00683ff0966100c253896f147213cc5d78cb5016925be36f896e947302a47aa85af073216d418184a70962380420184b307fe07ac00680370b5211ec03d82d50b3228e454f8835192a2ade0618f48953f132c24581c704020a0476d4a3981523d542d783990b6a0c0c4f0ce01080607ac4de81b303622c124c6c8a9045a237a3bfc1db03ae165a2dec28913c114be41b86b688bf3dcc4c64133840e064413740a98152003416482cb041604cc24044458cb632ca115cbe5121624844bd894712ca23cc49a830b09a207d4715422388ca3422105c6bb090e30e4347825b19c104ce11180a905920b2c0cc8f55001e003403d82d50b3208ac0998cb1088a13d427b84f117822adc6708009007a03c4105845f069a0d3c17485ad02d63b9473080c30a5e08740f68d3e8a5f39b47428ee512da15743ca8a1f17c214bc51c445f888a2adc01f83031e421a5470a85ba841713dc222800d19c20b24007856d1f3a3c9410541338456088c05482c9059606647aa807b02650af604e880482670af42de82c905aa04cc22f85ad0b322d4222fc04f08bd068e7428d30826716f4164800f001a169432a8487156e00f40d181330efd0af62de804f00a6132c00782d505e20ba415e8505089e013c2cc85bb1e263b9454f8be2857b0bc422e82bc8b7b132c17385bd1856353427784f3001130ae16582c7001e0bc41748df30b7b0f1432d42e789c21394004422b988a02a4164848701ae30e411184cb059606647aa807b192a30ac27a84f1001216f470282cb001a0b542cc822b069a0d3c17385ad008608d40c6827104ce0804730809f1a17030c0a8422b9dca16642dd80371c2a1a543478d0b04022214115852f93621f443c8852f1b0538162b682eb05de3e7401b80430402096c13281c303aa1b4c34a8d0b02a130ae62280a90592121c06b822309960b2c0cc8f551c0a16f470684cb05960b542cc8c2a9c1b16642d28f9d131608044e587df0fba1e6c3e68f2b12c2235413d8f289c0b132c1648c3900120f142778d4d05960b1c00782f105d237ce65985ba9b47239c24d88e09a9b0b2c163800f1966262c16a859917421f7c3ee87910f361f347958d4d1dca3a147804d4d8b320bac7d44d3f92fe3b1472f896c988b02a416482cb033201ec7aa8223188934c63c8879b0aba3aa2622c2c9187213840048cb1090e035c16582d50b322b2c2658c2b8d1e08046158c3d9396262a615cee50fbe2fae3c8896d0a5f14bc42888d296a309247734acb801e169417786550302010c0c681e30372099c335c20119c916f616582c705e20ba41768043031a16ec347825b05ee070c0ea81d10b2d14be4288b51116d088e7aa85bd01520b242978f550b6a16bc0068223060600fc622422380f602a41648f5505960664111852f0b5216bc16a85990cd6119422786951e9225be27a84f70da61914004466b9eaa02a416482cb033214bc2d485af09960b542cc8f2118563a147a788571d761f7c5f587911a123a7a297cf550a5e16f637286b48a5f3d542d785b50a5e02a41648c3912de0b2c0cc82230b52132c16a8ef71dba0a4c2cc843f1d0a3bbc5e682471d3e1ddc3c68709093628643e98b3905fd14be0548f55059230e44b782cb03320b542de8465089e14bc75845bd81520b2424380d705da010c1658f55187225bc0cc85af058e0b542de852f0cd525be27a85dd001119ae7588d0917c516f6565868f03ca063412d82f7038514be2d485b50b5e132c2cc8293050310fc5e68ead0fbe1afc17f866b0b79088e7aa86eb0d6a02a47aa82230501146e375869a85030b2427285b50b5e0a0422fcef3090d0a0622e8f06844702a427284e100123d5437582c9090e035c140807b19620b2c7a585a90b5e3a1426f85b50996003c16a85990a5e146c22f8303008225bc1008267100a09c40408c3d087e3b747c882230856246c216892084470f8c1fc8767143229b439086c3180a088c7ab496f8532099c5f18e8503da2f3421f8e9f1dba3e446a6878c88bf1bac16a82ed0086079433f862700be117c5e68f111d5a34c2297c2c9090e035c65885a909be139427080090dd616d42d784cb05960b542cc896f1de214bc235868f04023ac45e68ead1da21f7c1238c558d7e18a417f496f8dd616a4007845d05da14bc02181810cee19a45c3485b933a216c484898d130225bc73c85ef1b51216e3498ebd0f7a1eec3c78a191dc23154786885b1ce534e629a8f9b1571315673a885b1bb130ae486899104e630f25f4cf650d7d2e8e185842b1e15))) (q (q (ReplayFast.packedGroup 6 0x9d609980a90732090405f82131a420a540af848b05aa16646be84ad00863cfc7728e851e7625b205fc133048202a41cc8301001a0c0c1a7834d1de20a54632815f091601ec16a85991afa122425680bf09d209d46c480df021a14b4371845f130e3dbc51b87d10e0e1a4c063842e84eb01ec054839902660904180815f1afa319405f82950912036c2dc881f0dc6002432286d6817f02a41cc813304820c040af8d7d095a0a54244800d06060d347788d2118ca122c16a80bf01be2654028810d0a5a09d441b867484eb166476d8655143507ae69b893c817f04cc0548399048202fc690829502be35f425680431e7e122c16a85991db21d7c76e82751f2102fe05483990266090469082950602057c6be84ad00863cfc181834d18ca01ec16a84230b72122463c800f0b323b640c0875f03d6199c23480bf1472265a120c15f00f616c42b2871d0152159409982c50482057c2d884b7059212241cc8213001a037c02781e9001e01444e1856d0ace19d40d28f1b038515962d882c504820b24099815f01520e6403d88391962159241cc0a90732057c09982c504820b242d88213001a159c2458599091203dc06f80510cea3e7c75d88391ee1235e14f88f89073258c3e887cb0f3628645888d028b6302a4099848b05aa166441c8f43026602a42d882c5048215b400782c91386003425b815f0912037c02788d7161e26f40d986b691af15b42b381a507322c746e28e250fe120e605482c504820b242d884b702be12246c482c708491dde14f8bc68b630b1412082eb058e0b24099815f0152122c2d88de905aa1664118c45f046224cc48f8909128a36ec51b42318eee08c44cd47779ede28bc3494673915a24fc4a088e302ee3b1a32acf7d08bd16c616282410592057c24480a902660bac163848b05aa166432a89a30c4e16c422f8f7d131e3dfc48446558912122c16a85b108be3df461245b181ee3624212451f8caa2502274c4e90a3e3962162c2c50ada02a41cc8cff19c90b160af807b0b5e330c2b6813302be02a41cc85b11e3a05bc163848901ee036c0218777058a0a2460f86730cce1bcc71247778ada33fa162c13301520e642d88f1d02be05bc24480f70992159c0218f3f058e003c245807b0b3206040f58627058a26447958ae50eed0b16162883916322342162c7cb1432265c5d982c50d8120e641c87990f9a265c58c88d69073265c4c788bb1eda260241ac8ab02ee238240acb1911a507ae24480db03d60a045c380088cab260413a892e85030f4c53141eb8cee0794797413382be01ec0998cc303d620e40af80a9073204cc03d8cc31c02100c51c8ce483d7057c099807b19860bc47ce819f040e38a2099cf5502be02a41cc813318ca31ec0f584b109660b542cc8281033e003416482cb05d2122406f80510cea3a5c4c442819eaa057c05483990266319463d84a703d612c4245807b05aa16641408edb102a1f747488ba08503380441a8195137904ce7aa80a9094e07ac70083ff02be0e6403d85990ace15b42d982f107b6067c09986550b92037423e80db13c20cac14083c70096081c77481711d223a2a4f0c6c9040e3e72140c65506560f1c7a041eb9eaa057c05483990b5e319463d81eb001a16d401b8c57094e12c4700840309660ffc245807b05aa166424489e10502362406f810d156d0a0601b80db1cc204d40618a3905023ac251cc463040206c45b04281887e3e445e68ead05021f442688b3912bd27867aa80a9073227824b7c53314d1207e32186d70ce60f1a1e6c81f079920d670081330d1a15540e380dd002104ce79f819508fa0dc409981c71a5209aa3bbc97b13062ab447946f3831a3cba364c031005a108a2e4c4890266071c1048588847b38042f4847d026608f40e343438b4a16b418142138b5e16d4181415f9eaa02a423c84cb073216644b7815f09e213bc10985c90b6616b469083428b93084c0af84ef09e23d544b780a908f2132c1cc85990606159c2d283438cea08d645c897711de05dc7454213815212c41ff8f5502be13c426f8aca82bf3d5405483990426057c4e186db0d6e0a245a1800d001e0b2c6e2415f842613dc27a807b1eaa32c44b780a908f611e41cc848b05aa16641a184c9007a03fc08085c91a420c0c18085ad00123d2c11a805d02bd08d61348201046a2f3413d88d48b9302a41cc807b1eaa084c65883430992040407f84f709ea25bc2b3856d0b663e74597800d001e0024652803701f603fc2658ced0402076c41a86d30d2a342a1a1c21309ea0d0c03d8f55196225bc054839909160b542cc83ff0966100c3bb86f30b5a1b2417e80371dca003464a883501861d5c75985c910a2299c73b45c98e121f4c2e446f392de084c3bb80a91c0201ec23d86f310732d0c17485ba8de7071c1008133041216ec17486f31b9d1dde0548e0100f611ec7ce82f1033e04cc714421392de3d54054847b09960e64245807b05aa166451c89c3096e12ac25888391082003400782cb153e0c0c1a6834f0b5a07c458281a5192a07a46108c8b0d1e070c109815901923a343bb8f9f167f3a147a78edd1f1a3e42582ce85099616640e38a3f03da027c41a80c51cda3a345f1843f1dba3e441f18bdd1a2a2cfa54fc0a9147212ac4e18839059621044b78f55099616642d285b303e2262c4b18a9f0d7e) (ReplayFast.packedGroup 6 0x18a435f81ab1e29011e185848b1c02069c02387df0fba1f8c3ba879b0f9a1e2462e84150d4e1434318810701d1011e185853314be1afc361884b055618c402d80470ee61e1439480ab0a1a01c409482a880b71e3c3e683cb04ed015e02d805710e20c2c19e427784ee199a2d5c3d70b5509de2fb82770d491d962aa81eb0eca001a3ddc00f0aa638ca3b2c63b1dfd1d8e2a983730fd51d7e51b89028e930904710471d86d62842383c7c109361ed2156c209055a36dc00247038dda0dac2f446fd8aa60dcc0f5824502111bb61008dc300850e8e095850b0dfa0e8c3b186ec8deb15541038ba88de7082415643a985460ea2376c9a7079e049c28746e3985e26942e046cd9c0238822d8c20119fa16c2349c0051851199e13c82a88cab1d841e745b184d2099c06b85b08b5717fc01085aa8b8317dc13e86a48b73154c3fe417582ea18c46a245b1832a010a2d5c5ff06d612a41cf40278052009c2c144d7938638821d5c1b11aa50ea613f8cd085c70b8c2fa855c870f0eac26b41ab8d7e1f743d187cd0fbe1e4457c8d25154a2ae44f88387035603bc1d48bf109ad15b608680f181e2017a162c7a30f9a2ce416289f08ad7240c31489048acf024420545658aca059c4e18c348acb06f4301854702ca322c1b58dda8ac32c44461452f89ca120a28fc7a50fc113a624480f70c090d1e2128347083d11a658987b886270264189433b8e061d9419d833d07060f4205fc56b017d117e700848288ab10dc490444b86ee347a21bc90f09362452217c4f51b79108e116874888070a244e143f394323c247498d011df90f361048d26869f35440b389c2869b0dcc16985e3078619d21a5ca7f0d810c4e700840a82bf080406e815f13a10c06241848101ae0d9c02142c589160d6424042ad81ba27440e38269091238041208101071e132214ac313009902a63f480a902d1091631d8cae848312a4366423d9a261092118c00918ea0fca0f5c3710c72178a0f4c16708c506ce0e38e00834b18a4591419f86da00220c9c0411b1501ee03d842482bf12241c78cfd02672bfc13681d90341037e0b38cfe815306f4135407b8a92152c016402181520e6405f80210b4a16b417e800f001a057c1a184b11c0212cc68b8c570b52122c03d82d50b32122434780cb03da04cc06f804f0326392c0d281e913123dc454587d10f961e443a08e77179605640e18271174e14d44b64193817e0084054839906860ffc25384b10b523e82099c0bf004202a41cc83430b4a16b468b8c5702be12242588e01080616a4245807b05aa16647358a391dca03b4351898312e214d479d40ed97d61f42010c15f01520e64245807b05aa16640768cc3026612c401083031d6e3d0a010c0ed02be01ec05f86d5026602a435884b11386392c36c8f2d0ca2330c6e6856d0b4e00840f4800f0212337a099c07b017e057c0768e4b0db23cb4328858b0daa330c6e680a9091604cc0c98de9033e129c37a419f8b320b540d9419387320b542cc8b0b0212064c1a5841d0912036c1e68d72826701ec05f815f01da392c36c8f2d0ca2162c6618dcd0152122c16a85990266067c6f482f1036719544c3413387322c2c0848f9d040e0042084c00901b61222076c0bf015203b4258839902120c0c2d584ab171d042605480ed095602fc2d18b8e81db02fc0af80a9073203b4084819f001a0b2424480f701be04340d98a830b823bc41818d7d069a04ca0d9c39918ca0b2424480f71b12003406f8a29021a0b542cc81b3094e0ba442d89da83673bc41818d7d069a16ac099c6ed0a59042609980a9073201ec70084031472112c099815f017e02a41cc80ed18ca0ffc20e84a700f638042018a3909160b542cc8a830b5604244ce8bb50d261ef43dd878f0f9a28640d982ad102a260a0d9ce7310a504ce07680a90732319405f815f09160b542cc82951a420c0c1a685ab083a35f422f84ad00863cfc4c3851f1dca1a8c3e887910e0e250c4288df9125503b60af80a900f6159c0998e0105e2067c07681b308fa17240ca823c836702a409980bf05e2067c2b38e010b46057c2448f3f01ba1d547ce4133817e168c2d3815f01520e64245807b05aa166478e816f001a0b1c24480f7099204cc6c480df145208c2099c0430912036c099845f130e09143de87cd0dde28e40408ec5086d04ce20e845514c102fe0af807b017e06cc38e80bf0366057c09980a90732090418183011d6e084c14a8489095612dc4e1800f001a348424582d50b3207ac06f8051009e19d40f481a51842322c34781c303da056413a8e850ac21e343908961167e304213acf4f12e507ae0af813301520e6412083031d6e02fc2558295091212dc4e1834f069a348424582d51e7e036c74281351cc21a3c06381ed1cda3b747c883e318d22b5a0d9c2410b7204cc120829501520e64180815f017e122400684b704ea037c02784ab18ca0c0c1a689951386348424581eb137a06cc29741eb93260c0400782d50b323a140d28b9118421fc46458e2502b215840f54275848216e40998241052a02a41cc830102be02fc24480db13860a247788c6500f61adc33386f315cd02fe099824102be01ec05f8275196235f213ac275026602a41cc8241017e084c180800d1a420a540af848b05aa16646be8489095a037c02886751db63aec4b189b300f9)) (q (ReplayFast.packedGroup 6 0x16bc2cc8027080a122c02d88bf0472236c4d08eae80b7016c03e87cb143201c677086290315016e63d830500fa1f443cd8ac51f45011e0868f550b5e3a142da859906f6016c0238903116a25a4424887912ba25f44ba891912f628b4749893f11d63d1c0fa87df0fba1ce43c887cd07da0fbc69283cb04f22df2023c05b06f604347aa85af1d0a16d42cc804713223be45168e951a9d011e0868f9f0b323d542da85af021a0dec02d82751d0a11c40a08071060e241440b884d10f625044af843109a2297c0238c21044625042688431061622dc43d884d102e22642c0817305be1e343e58c2f04ee09e4528870f0fbe1dd43cd841502ea029438d430788e216647aa85b506f616bc086805b04ea3a140a080710bde18a46d6830680e302ac038430791f629a43ce87e11991050663d83051f4617bc3148ac515421e6416a87cd19ee122c351405b86f63d542d785b50b32016c4b4895d12ea24b448c897b0bde0b846f689a510a1016e7aa85af06f604342da85991dee3aec013cf550b5e04342da8ef70e323a142cc805b13661f443e587910f3628645098027060e050448d8f671a0105060a0890510f6210c4af8ce707cd0c1e4b58e751a01050617085ef0c522a946cf878d0f2a1c24014830506120c1c50387a10eb21f4c20e8abd13e2173c6a4842708b20504458880b11fe0cfc449405b80b61e4c48d8923122e10dc35980ab15f11e4e5f28e850f2625cc49e85b71ce62f7a3c9c2e10f2620ec4a0895f0396211e26887ce907717bc31481a31e1e1f447c386a28f2739fc3b68aa680b73a14494892511f2200c437883b121e24ac49b84af09a22b0c52f87dd00b629821bdcf5506f6129c22e8527080a19bc010437b9eaa16bc2da859906f6240c4b48975125a24644bd82e104e610b238cc93511f224bc4958937095e1c621bdcf550b5e04342da859906f636ac1828edd1aee111e13a84471236248c47b86b30e3317bc6d6444784ea3e8c17085ef154a2a843c68629140e211a1bdc44706f50f461708eaa86f724444a38941124a24f453f82e10ce629ac552433f867e1e4c1bd876107a115ae00680b4888f3a145978abf0ad62ccc6ec8a690f321e743c7844711ae0f8c1708aad0e31291e2298a47168710746898b0e965f10347428abf0ad62cbc599c8a91236243c47b88df07c634445f94b2f9a3a29a2556c8e903ea24022b5c4af0d6615ac31483e3061622dc59688ec94ff2524314894094c33a1453487990f3a1e3c3f086c11c720b8455349ef9b7e236a359c91b0c52248a2dbcea712e512be4978629126d04367aa85af0b6a166436f86d5068e10bc36886270c8a1984010810d14c2122c25784b30b6e045c244835913de29fc4a386b30ce527be481896912ea25ec2f789f113de34ba53fce851aee29fc3e8807c94ff1e6c55646b38f321e8c7d189f1156104360868f550dbe1b441a385af0b6a16645f286270d663e1c5a146b3965e2f947428b330d122d4448288f9121623dc4808f610bde1aca086cf550dbe1b443308021021a3d5436f86d1068e1b542d786690c8a189c36f8e850b6a166453f82b309160444296842716862cbc5998b4116a33b740fa88f311d2237c5cf82e11e1d2cbe742890312ea2cbc4bd4b438c4e24444a38925127a19cc6b482e116f21e62599cb33167f0f8c76e4b338e321e74556ca6913191b5e30b84b50d69043636b866902191b5e55686d6965f25a4496893f123223ac2f782e103ea3a6a596c1f51482374a587c4811bce1222582c49b1b292b9e0fa82731a5e0a747204ae191f23ae41fb4acd837a03d4021433591ce23844608335110d2b2e467853311a12ade1e183bf05a6013232cc051009e1962556c4a714c11eee03c8b2d09120e3c24144e99a5a064c1b98d2d09d21eea517c547145d2a7e2598e010c0a2ffc0d885e49517044408d80c690db3b1443688ee95070e742404a2385621bcc024410d894e288c205852b021a3b3a53fc6690c8a14ac08882b294c70e3c2444a618906102c08b8ece945f179466e85748f7b058c10b43e78a66126c35387d10f220b8c3e587410ed610f41708a031a320fd41fe85f70d120f9c128824f01ca04f43de4a2984e61f343a18d2f049e17b4619486d83ea1dea02bc87900ae21b24cec00700121df21a3c4f1068e267250dca1b122d06ce23d81b2940b064c0af41cb8396260a1a3c993068e10bc66186451409286e4b4892b0a2624f2508c90311f623dc75c8aaa8b6f16dc0048acc933b13c44c9842f198619144ce823093c334bc480499d89e2046c08b899d0911276e0fa88f2936701f47b08e71039617bc697499d868e08f24cdc2af0dea012a0ccc55306e606624cbc0dd16660f324cac5e50d1a09ba189c03d062525162868944932713c4368498f928e3e1c51b88fa930f0ac44cc8009000a1f024c0c0af0059251651b88fe9267040402e491f937212dc484c9c10d7121d60ca83cc90b70374026483986d6383a41bc0d717161bb240fcdd515751ff662f8e008fe3222451b889e8fd719fc61685e68f7b1c3c3c9c7931c9a1bda38ec5ff0e391c0e0b5814b02921c0a394c1d904d1199e1f188e0867b002443a42a995c206ae104868e83131cd40c44129938611e423d80e8820f347c3e040e98512065479f868d04d902ae48884d1122901c63ff886d1236) (ReplayFast.packedGroup 6 0x3d84486838391f613442148eb910d61fec42b87df0fba1f8c3b587750f9a1e2457089dd081e1a9c3f38383061e09f46284439804e10e44ecc46d0d3910e60238335184210e476e486f8de21a6221cc7ad014a1eb441f8547087213a4347820519d120fe24d8a370faf1f2c3eb8a1903ea01c447a47d78fa21f2c50c80711822261429d8738845724a44928a7f091608aa3d6c893111e2284234c49b14810cd60238335189a3b5a19ac047066a1fb21c5cecd0db10cd6023823d1dba11b419a84390716111c2a384e90e8a1a3c7248469040a1eb40258589845a30a2223c439004e1f5c41f84470d1a0814594803f007a03dc3108589090120fe241848903260e3c2648def0c4203fc10c868d040a16262c4856e8faf014432c86d9022e16fc241848903260e3c31083770a9215ba3a3c49d0476219219ac3350e8e08ec4424747853a221a19ac74716ca09cc12880cb06691d1e3a387d71ef6126c6d1822f11250cd6241848b1ef61f443b588851ad60f8c11383348e8b151c27487448fcb1b8434c475f88a6107c6d586e11ae11d5e170842c82f708bc44a406d8e7e07d45ab8739049e01b40a2817b1b651a7e235869e808f3e4c023802700b71bac34c4047808e016c4c440479562009c34e805b0eae11642368edd008e250a3abc05b04651c6622c8d848923233411d889280b7016c11ec02715a905ce22b8231022e046c11e848880b7016c3788aa2814b08bc473405b939e016c052897b12fa3d3478c875f0f9628645288173127d029602d81730149111e04e821904363b0c5664297837a010a0b9c0270d3a115c3cb40a5814a242c49a89711322251c74a853307c62b743ef89db0e7102960138471014a3d847c38e710936128424f893709a209cc6d485f702e61a72115c483019608aa0b9c80310de1c3c39589371f0e134456e87dd0e861f7c3ba829f084e05cc236870482e73e1c22a8de106161a242488414814b009c34e8a47084e11b40528a57121902960b9883f0d120292115c49b1b4624dc58a81f514ee09cc3f2409d80ee03cc04e405b8456016c4e7422b804e122c14b869d08b23a3202dc0270d3a308411584590eae08ac22c8eb30456016c38c405d83da1a244ec821880b7064c6f7845708b2016c548805d088e03fc04e830500ea109238cc22b08ae016c38c42759352103a115c22b004e1a72115c48b154208ac3fd886b14e623ea121c8c914822362115c48b0455029613a80a50b36090a550ca7f11f120fe53f8aa114fe2a9c4b88e75107d2a9e53f8aa7128e3a54556c7cf12412a9e14f883e9547009c34c4847911a08ec463422b94fe0a5c52b8427045611b44234a5794ae2642423ceb3014a211c6d384d1045e223a423c7f710ce238c6da8c92845729fc14b884703ea08ac550c9731822248c541c53305c2235a115c29714fe211c0fa829f107e25c4299822a907f09d4052853305c2166c46b827307c6201c438883f07cd29fe49a89371482249214bc90312f60a5c4be4a47948e1fec43588fb11f229ce486890b12022374534cdb514ed291e7598a4714af25cc47a8c11146e14cc0fa8ca0948f3864520c4d11b4d05ce0b98900908f23d446f88e3108e23a2517c59f1165285e46888c7119e23246ce88c48f271e4c4bb4a138d360304237437b896a270c64581bf0d6d03d607a8482861330842d985af017e16641bd86030611267660f86d7191524ce55188b091af31a41fa423f914e08fc4444027804e3082441c8db124622fc6088ca690771b9c2558ad10d6a322c1c88a82804f3d540138f9310171b9472a89c31c35184e30986b884533024114823f110d1f8608688a9115a1f8445b480998ea001476447e18a762904534479d800a1df23cbc4830902344c7934793928624c44b68d9d12391ace0288cd28a030e7431244398a96140221bc0f716510fbe3cb857e86f72f944a18ec51d22327219fc2031abd08ce45c88ef0466226a184c5470aea0d340b381651bb60dc41848b1300950c2632e8a2e860f0b8449141b7836e06e410e418585c2061203ecd1900fa2c1216fc005133901f60fa88de808f24740ae896105c23dc452a89dc804f3e4c7aa85b50b5e00dc02388b5004e01f461088eb04f20b7a013cc211eaa011c45a80270dd623ac4fe82df8466225a013c04712f6009c7aa85af0b6a3d3402d8f5514f225f448182979d26369a023cf55004e29e47cf8d771eaa16d4023807d0b5e16d401b8c21105609e604b8465101101f6227807c808f3d5458f8b411eaa011c2da8a47131a3e4429986eb06162cfc4fe8aa3114a220c0fa843884ef1cec345422385c2086410b808102b2295a0a0c147005d02967398da6808f3d542da8047014a05cc5f285330b3209d414f814104e6090c59f822284eb10dc0558da6848709cc14f818b0447201c438883f07ce24920c5c30b14e505ce47d88f911ee23fc7b08846828322c449d892911ce0c2c1f18b2c821b319c45640a59eaa16bc01385b51842016e41e805b1a26122424080f703262e0c14b816b142e376a03ecb43083d016e41e8d7d084a3c9c2dc8b0f09063d441b5819312661322023cb1f1ea9009e7aa85af0b6a166402386950cda00840138903116a25a44ba891912f609cc11c842d11a20b8449682431342225a013c10d0b323e64023866d00423d543758695021a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x258c3bb87eb0d8d090e233869a80db3e4401384e31dba132c23883e304861a1c299897112e621dc40782731b4e36a414f8add094612943ef87dd0f9a1d0c618870f0e561cd403688e88487009c27184cb10da3b7401384e309c2139426587771f3e0f8c361807d0fbe21a447987751b52144c2f683d911bd08ae01384e309c2139426588d1118e219412185330a762b2c469822b11a9090e01384e311b6232426588c707c6230403ec1f51775000e0018f3c80e3184c56440678a8e310a02ac90311d62f3c7a340039f2e300c00188c300aa241a001c07d0a7614cc3438685004e132c601807100ce30840018ab1061215944c28be908721f7a001c027108a132c76e83ed0a761a1c29887770006259c4af896515ba28a43ee400380062622033c027099613d427b824300ce1b6c40f899d1d09019e01384cb1f223b744e78d77000710a429f853d0a661a14139849b0d4e1f443ea876b0eea1e246b08a3d15a6144c0128c050a16019c1c28002848714ec29887f310c6232446388cd1596234c43281c50486236436d8b14848710a429f868504e6126c35387d10faa1dac3ba878915a6301420784d300ce26a2038c02709960e0c038880b1dba090c1f6c3ed128d090e2998243139e16bc21487d71aed090e4b8897312b6126c6d34071918e090c0388aca87070e0c480c6df14550e0e2998ab080fb3e5c03e8b4080ab237447d88f911fe10a475c80270996202c4858f611606222402a890d0542062c1c14055899613d427b86df00aa2afc32281d312de2b8447b87cf12012a26626882a80fb300c03e8edc90db262c4e587eb90da1f7203ec07d1f25017650e87cd0ef62c1c02e47ad89a626a203ec02700fa13a426587ad0fd627662da89d88fd71ddc3f5894712ca264449083e303151fae1f68a8903ea1faa3d6ceb31cda1eb41f683e315be1fae47a8da31b4d090e46d88cd11b2126c121407d80fa202c5f0407d804e13dc27a807d163e2b5203ec6df14fe35dc4e7849b165a18dc36982b303a607643f585ed1a3201f44884b2d9f46335c4c6422b965a08aa597c53312d91c5e38b8737028908ae5978b3d0b5e08ac67389411666246a59ece75127a245c599c6c3141e144a597c973130a16bc1154b2d8bf60f62594c4670f7f1bac3df4a8987c61a2c3bd873b0fba144c59443d98dd616d41ec8a8896532b744914b158c06193c76f86d295c316bc60580638d02018c33d4adb84761272566c8a115b623d2550c00500122a8255fc6df0c8a1b4a553c0050012001c3d44aa38d362cf42374aa1800e1f0254fc46f0d3529fe36f85b50d3101c637285af00e21a5a4b7c5b508da277a1f6c6a11f0e369c4a442a787da0c345a2406d854e01b21d1c0290745049e1f2812687cf166c1f3415b8b3a056a430c42914fd1d56104875481d3182c074472f8b3625ba219c32308651ba62a98e6e88ef0f9423b45118a12218225ec6e91caa12f470d44ed8c8e1b8436884e30a9a13b4369811f0ede165c6b181d90bd63b7c1c88dd0874714441d14127802a1cba02cc059024d03b654a80ec82b733c40ad433988560ce2292cecf0a4920de41b804295231af44e542ad81ba0ab253fc3e317dd062e218818a8e9300f43a4430f861e303a3aac68d0ea904ce100813294e701046fb4a5784023212523c0091e8929062a38a9e82eb16740ba4a39808228e2219c54f0865266e29d8e568977003c25d45138856144a482c64f1335229e79889d085730ae469648618382388a423c4311bfd1dde12587768ebf137c3af438786fa0e1a188c545062120ee12d8f5e8e8b0b2467145098382218213ac6031829049e093850904e9134e26981270a190a8e15186310d8915962a386030aca15c2013c0271f25187e20f8daf084910ee21d88ea8c1b027410c43498722187a148c4590d3903d6255883b15a21ad40e080f5052101c63728c1f0c1a01c435a8549138606f40dc8b6906921a0a013c02709d3202c61040718dae1834540404796d62492013c02700e2011c229869c87bb24847cc859f117905ce36886d5085e19140b9423f923a167c45c40479aee273c013804700e21c8c34c823f07ba1bc441f84e90e3323dc482890d1206237445382a10b3e3e2468044e9804e01c434e84591d1a009c02380710d3a11643918699047e0f74378883f0e0a126c27485619f4618a47bf44e9804e01c434e845907ba3ac2223c22f11e90f7611f8071008e009c34e84590d321b7c22385470e8a13a434783dd1c92285211fc071008e009c34c869d08b21c8c42387190de208ac75a8d1b09222fe424d8f7b0f96286475086290ac23dfc11f471980e2009c34c86df0e321a72423c071004e1a7422c884693bb059462d49db873215ba435c62918c21f743604071804e01c4415846b0d390cd64bb898b12c62c443ef88ef03ea10e211ec69f105503c629580f1090908ae2a385fb0ade15c478e8c4080e335dc7cb8f93184208f419a8be5008e009c41f822b11fe23ec48684d100e2283c508422b804e011c19a8c21047a20fc5f2822b0fae24ec47383e303ea21aa41fc5470bf615bc2b88f1d02ce05946ed47d7907e1f5c7c8483f8a8e20fa3ebc49b146e1f443eb876b0bf634cc665486b92ce01c44af8c610fb908f611e8f928ff711bc34e44398e7214ec7d1433586620cd476e843911fe) (ReplayFast.packedGroup 6 0x2041bc8d1f0916162401483e30cea2b4c185876714da10ea10ac0dd132e0854244419792f62ab44b8402987c6065c33a8ad300520ebc3b38a1d14da1e145668873087618c438d8761079e1f9c4e741eb9842055c40581070d22000c3818183040206f40f5805101ba02b42bb808d010239b467f821700820dac1388e651a3e189c24581971db91c0e34880031842055c100880b020e059233ac3e314dd1626494893711c224d457d8a76832f2b4c3b3876b14321f44353819683d7037415d8005114e09a428481ea8aef037403f8b27055902b604480ad00fd06f631d819b1cc5065e38b88f282cb20641c187b1009601240b24157820e1a440018c2102ae10e40cb83ed037a142c1a6c869000a16220dec439000e26642b241978db6207a0abc1070d22000c61081570aa615540af89610de2004449880dd0852387c6bb818309360f8c7238cff01020dac56984890ece132c50c8a6d13962b320c1c3ab02d606f41e6415f84020a1c0af88751702012c02482ba82bf270c6a88609106d055e083869100063084100815f033a065c0ab818303ba077c30e41978d22000c610810702be065c3788961033a05640b187030dda17b4280839113e6189c422848501b632e45ae82710d3216646bb86a50fa21f2c3c88a19158625f45008972832f067410082871a0a09b406b89b9042e301c381415f8d22000c610820102be0d3410b8cfd05060dac0cb801101ba07c42448cc70ce90d363488003040205ac1d581bf037a301c133421586d633f20f8c6250a02279a0cbc373032e1894280839b1a5a30e45cb8504832f0dcc580834d1e9607c46be415f84020a1c10b820102d606fc6038b80820f041c4808691000630840cb87430f3a08542bb85b317ca24c43dc854b0402391c10b808101120a0c0af84cb131223bc4b083e309362b4c3b38a6d197e226a10ac215126115de61087b90a96152434880030402391c10b8cff0d3a0224141846f02be0bd45798577072e33ea10ac79d0a961a440018c210e86065c3dc8215139d1ee62a585490021085621481670d22000c10080dd02be04cc2658271042a01fc0518c050ee61f344c4815d0d4d1e763488003052630823b2c03f007a188222ac3e309362c0a1eac03d02ce27da083c45518421d943ce85af0d22000c0cb89dd1026010408385490d3a11bc17a83d519f62bcc0af8030820f183c2b787d70f72041a409c20119fa33fc10c8167013a04ca3dcc60f0f7111563b28455125a24a449b892f11c229dc3ef879b189a20d4487830b0b09041e1c682ef0732041a22ac691000630843b2819707c611544be896713223a044c288f5093614ec02e8799189a22fc49188078616374a3ebc38d05de0e6468f87b088ab0f8c3ce8691000630841a7860f0b5e27743b281970f7214c434e8c4d084e11544ae895f11ce3064458891505420c2c2cf8a9b10d511561f184d10fae11544bd8f4d14ee1fae02e87dc88ab0f8c1508a7703161f7422a805d12411f5e47688eb114a237c314859f17bd1ee61f1856f071a0bbc1cc82f51a3e2f943dc87b70f6a1c1c5428a768f3b1d9434880031842065c3ce86f115451e763788c0b17ca26244c5893112c20f8c4b18ac309361f744bb897f0a7601723b2cc210d22000c3a1c20114910d3e1008cfd19fe08640b380930085065e100899d050e15f439f81970d5a0d3c10b4197850e354420986170c32035c3768a3f14ae065c4e982ba8e7f151c301834f0aea00842b8473788fa09aa39ac1c703411cc62688ddc8e2f264474a8ddc8d8f226c2ee86df085e1a1c24e40678b5e019a343c4f70c270ac436a457d8db6307c36b8e0e87b3177436f842f07b22a8427b86d488071ad420186b6887310e410480dd196d159606d813f0a1514fe1578999056200243ce450b809e13dc51184a586e6042221cc64f033624142a9841786e617aa1f6c4f5198a0dc432689b50912064c28082630bcd0f661578986870b064c280438386e218e440c89f300990cd61048b85038e35ec03f405980b21432184c2c50fb908ae492892d12562384257890f0542166c53041659ae600146b38aa10012001c19e8e3110d21df4009802b14d1051602780db090612241c78b950326132413680ff055a05141bb800f034105161b9819d009101b64928929126a238449b8a7714fa2c62022c045168101561d486c2808b08ac02a806d008a3e5a036c6e713390116184823d004e132c03684e315ba1f743a187cd0d0e138427287771dba01144388807128e38c451b8d2f04e609fc61881c509461c5c12740458996138c56e87df0eea1a142708513066a05146bb877709962b743ee87df0eea1cfc02241458b662632022c7430f9a1a1c61886850a62132c2388a371a5e09cc13f8a290916128c2f6824f04a219740cc86750ae2032c0e2836b02ce05940a2804300961cdc39a808d00ca081403f87310146034420b80450afa1c3c6d987f6861308f401384cb00da1fac56e423d8dd616bc11e406d804e138c7cf40558456009c27184cb00da24b449f897d07c601544bd84ab0dce2aec4758e8500f901564968969004e138c4be893f07c613942708d6710f2204c42484cb1b4e36a424584a3094a17b42f785f70e1e25dc4ba87650332012c032853700a901b6115802709c6132c036880b09561b9c55d8e851f3e)) (q (ReplayFast.packedGroup 6 0xc142bf879912fe0b144c4450b80a2275c15885650cb112be028814482d313c436d8b3b033a1b543438d7505f60efc2af407b800602bc27880270afa2f643cb8193095e01ec29f850b046101ee00180af09e2009c2be8797032612bc1d181a102d21ee403d8b95079914fe5248cc504c228d2197c4f11cb20cbc20f831f130112be2be84f1055e10e437983a30f7205a21f3c4af12590f7640b884d10f61c420b4cbd90d1e08040b48571017e27121d1c39d0c4100b6018802d084902be057802709963e4c0018c2110160e8c2d783e705223a34391871907ba1c147588f850ac10e8e2bb85b5006e0e8c4c689cf0af60f3c29f457b88b2215c3f187890fba1f343ef876b1aee273c76e849b087a372c4a282e102462c5c1fe457785222bac1d1869d084e14fe38288570fc61e243ee87cd1aee273c24d87f1025a25121f3c5af0e4620fa1d1c90d178e25f449b8967104a21644408923132225cc13983e6815f3e4c05785b515d6000a1c1c72904d908a616882cf0abd01ee2a5854900060e8c018807a815f20ac00180af1f26091422c869d0b3216bc1148d771dee3b7421f898d05c20e0c4ae89751bda26945524383887e26344e7853f1a3217bc53342298402134c40c8383100a022463840af97c602bc2bb8d6d054208a446888a3118a27bc46981770b3e1b045728abc8aef2efc4e48f93048a02bc5e6849b0aee132c21187df0fba1e6c3e6881516320ebc46888a3118a167c5f945778006116401b841d083e344c058848901ae2dc409a80c8848b1b942018cf3096e2912057cfa71f2615dc00184d3006e15ec27784f308b2134c34e869b101219b40cd8245137a34ac5a480af084115ee00184590f2e107420f81931a2602bc0588e51005a12242a980d71cc915de372819c8abf3c9c24443838402206441e868f042a0e0c0258049046114fe47488e711be2e7c68c44d3840e30fa224c9711242260c2cd8a0314d62af2211cc55048e1b0a1e7c3cf121e110444543cf887a1124446432f883a107c689832e875f23cc58c88c0846b08fc11a43a3800628143cb4387834209aa1abc4891b36120a1aac481078e12d41ed42cb86aa0b2c1ab435f9e6a2b121a8c2271b310d262dd869c847f08fc4bb420b84161aec1b38e0e85df15bc35d82ef1c1d0cbe63c8488861f06fc00f430d883a344c24042ff95f6272a151c1c1053107c60e081f083d7082410384230c5d067648f84028253081c1048b4906e604a44dc86ad191104a60cc8129161101762a38b0100ba121a095c7371e7d041e1d58266820b1f64569405d81ae1812014c5dd0dbe10bc3438e3080073e4476e8c21020a202c08380291d0a1a44001805d0bba1b7c2178687000a001c6b98d67001221a416f8693067a1ebc01580130bde10a42ce81770936067459c405d820e3084082880b00521a440018201049611c46bb805d12d225f44ba812b11d5017602e89ce828710a44b988e912e239cc22a889482573d34749806f8bde0d4a02ec3e31d0a10a40f5806f0256126c582805d0d461dcc3c287dd0fa21f4c01287910ed61e9451e84991ac22b4c16d808100d6086c0ac855f028622044c288f509a607dc37f875d054627c4315862d0e3d0a8e1af8387141904ae21483e31042264474a8855130623cc53b8ef9061e2f743ef87dd0ed61dd43d18499081e1734186835f19821d72037c42903d60f8c742806f02562b042f7849b09a21fac17f412b88520f8c41089911d2a21fc42a898314ee2f742f985f10fbe1f743f187750f12103c095830d19821c4a0a1cd470af62b0a037c1eb00de257c2f7896480df07ac1f18e85041a01bc56085ef0bea17dc24d84d1102e21ec02e87cf1b6a1dcc3c282a30746103a037c3e31042264474a887f13063be418786bf17ba17cc2f887df0fba1f8c3ba87a30f12306c207812b00de0c34389870f0e2a1d6c0a185d283d70f8c742895b12e625c42db849b0fd62b0a082c9310052041c3488003184204140ab8ee51d0a25b44bb89611312057443e881b12fe23bc45c8429167216740bb819d8fa21f54582879b0f1207e40fb899b0f5a160a0cbc95b0fb625c20b2c1f90dfd055e10082870db61ae41bd8216820b00a4083819702ca1a440018c2104020a1c0ab81051315055e3de89c2820b041c0b28c210d22000c14389cf09a200a476e842912da003c74282011aa217b410b815902c6052437683491a0a0e6c1cb829b1da60aec08280530fbe0cbc3c8877502ae157c2cc835108da33ea0b2c029020e05940cbcee512c224c46bb849b0d461f2c50c898b09a2272a0b2c029020e1a440018c2104020a1c10b83ab02d634140df829b1aa2122c4988165139e20140408ad30ece28644c5810589a204120b2c42912c1055e1f18e87081d04164b186c48053041c3488003184208040ab880b015a00a421c83d90dbe29e431b881907c610bc36984cb09ee14fc43480051ae60cf46b3870708521f3c58187a912de1b1a056c2010aaa06740de8e630c72001c06d826d0e3a33f2014cc2102ae202c0838691000608040f58165042a21040ab8691000630841008107101607ac0b280291c06085426580dd0576001445381c704d20edc245850900c209c433e85890b6a2f940cb880501021c2c5694029842a132c06e8201020a02b45c2811f187639b41388cfd1656) (ReplayFast.packedGroup 6 0x6fc12085270a5611ac2b6418199fa095c28483910909041e4c88ef905fd02b60de80ad0b56154c67e83cd009500ae5ba867b03721bb2011c053065a000c019827119fa0f5c08384cb004616640158e8500bf060402f8937124625cc3ab898480bf10fc4c6822b05c23e44211842d00be1f7a0c0c947126a25ec4c889211df22e8a011c003006633f41eb82010dd61a7c01140338402015413340239f3e014c196804f00061bac28380230d0219e426581cf03ca06046468267048209c46418427006608e64c6822b04722a4c11eca2f12d108e621f82e11f2210b42c042138d8629f4352402b833616ac0c08213132a037401541818bfe2e0c18180d71cb600aa083c6eb046a09040c681e50cfe078c2848b6f030100ae37a85b90095008e375868103ca090411a401381be017400184bf0dd6004c19d8023040200ac3348239057608d42548cfd020e33fa11cc661004219a4028823d065a197c08880ad0b5616e46548cfd009221d4120402b8006017406f8023097e004c19d859900560f5c1e982390576001400480071c622a9c6b38e3710d216c41508f170f5d08e667e820101b609b402ac3ab042d00ae10086eb0056015415d82c5046a19fc2548241037306fc67f405584021bac0288055022232a429684a9095a09042358b0b19fe058c15e405581b608041628aff038e09bc33f8285048227a47d7402b815a16ac0158cfd0b6219fc37e82bb00c221d402440238046000c02e84bf01be004c37582bb02220154154852c80ab0174001802305761bac0b9851d0d35008e001805d097e037c009833b0b321bac01186270cd208f411a848b179a2f8c1a68639131a08ac21f82e107a21e343ca8a07143e25e433940238006017425f80df00260cec2cc86eb179a2f8c011805500c206ec33b81b9058a06bc0f68a6504d626341158235091608e421f82e10bde3ab43e8881480ab000c02a83c907a60b7c7188aa71542359c43488650a660b840f7833880ab2f3400180130dd619fc2f6802b131a08ac64682a300aa099c13581ed047208d611a846b0a4d08e6742848b08fa285c3e28281060a08e41a48ea707a20b843c68a33140e043411f83e31ba624fa1a4c27b1a9508e61238aed0c5208e43f0405596fe27a4007800706560a02015c7491705008e06f805d000612fc00986f30dd6036c01180b702421a6c290852e8047000c37589fc8027132c27084e505ce00146b98693000e0b7c7188aa71542359c71b86e30b3a004c011802b0a661f3c2898a5f09461dcc3ba87cd0fbe015219dc05d00b6000a17fc947126a25ec4b88da112410b1603081af0372099a11ec05102d2197a11ac52b0ada120a06fc003047a0172050c4a901be0902019c947126a25ec43f88551242260c77c8d73117a227c1f1830b0a7607142cf8033158a0fbc591879f074a13743ac833a80bb000c02e80459806011202fc77504690176001805f09ca1384265805d091611ec25580a1148e26244c582ff058a09c410083828143000c02e84ab0482017c25684790142151c0ca86050bd10d1e1438ce4865f11ac2dd869680bb017c265805d000624c44c5894307c623bc4e587df0eea32fc44d846b06910b1647789311396250c3ef83e311aa07bc39c8b2f12ed0a2e373819c846b24bc4ba85131235017602f84cb046a1d0c52484d300ba08241b98f5c849302bc2b78391008508fe33388e28143000c24584a90482037c4c5834704920db202fc00300f6017c49888ef01423b944c582a106da1f7c4c6823f12da0b840d140a191de134c05082090d1e085422d40a18022154c1b98d2d09520c0c40685b9156e0cb202fc00300be12a414580a1065e0aec0298b0b05890db64b186c0868f1f743e686ef13110cbe001807b0de60b165ec80110a9219ac347405f85162f64799848301ae12044e880a1000602ec008854906da0d9c180868f013602bc1008ca916e200dc02f846b01890a2e001807b0a8e0a2c25682410c0a3cfc0ca8c0717b20dc423e8373132a1bcc025865c85170a2c00142a988d620aa145cd2d13a2151c44e84831c422f6452482650c0e33d2057c573037e15ba050c00300f6036c05788ef13120284427898b05161a8c245848285171f2c50c823192c61dc20b9c0db0a5d0286028804f000601ec0988173046212a4256824109a6065400883cd055a33f4050423181b6120a0b9c00300f604c44778051009e134c00882ad0112116a057c0af105505a609880db0de604fc0244131809e014425240af800611ac01b8a8b000604c406d807b0de61ee4235803709061a3c25682011afd01ee37384ab15a2100c1458e0f072e279429585271f5e11ac02f4003800602bc278802700f6115c72c841f060a0c6418a8d710db61b7c2858c75055e10e45ad86f30c4e00b41038bd91bc63b94138896d12ee36043cc87cd13121aac16281ca80f7000c05784f100f61b7c1a381730d2d01ee00180af09e2009c03d81690a1608c41f682a9065e339410082910d1e02d41148a150c3e00b41e1848902962d6c12b809d04390cbe03d8003015e13c4013816904620fb447782a90a1614fc72c832f08b6344c18f882f0912095c7bc453f88b21a5405a899307862852118c003015e13c401381690a161e5c03d8231055e10e45ad8e8512da189c0ed897719da361c264838f0abe))) (q (q (ReplayFast.packedGroup 6 0x4c2d4802f015618fc2c783211ab6013205ac197127900be2a785510a8a31dc3d887b50f8200bc3e380310f6e1df424d84d10b2a189c57c40ab848a1bcc00985a900f6003c10389ed000e036c0e3826904de05240a68593064e02ac080848281570a644ec89c680f7091437980130b5202ac0a080b500f60b3408484890c82035c2c884c903a20e741ca867c828300bc0188592816b120424180db01be0b3401840ab8de602ac31a8b831022035c512407b848a064c00985a90b26163c3208d6f0342036c149806d972a09aa015c321135500a60b78012804f004c014802b0de6009c0288325083a109422c80b4804f004c014802b0de600cc0138d7d00da0e1403d8d5b03260a3c71f82d3071e1324676877f034101ee379816919aa0024003802c8057004c014806d004e12d4707802b064a10742128457164a00cc0a0402b896a00ac2a68b0b006500ae4e184b502561a3c58582070eaa00ac71f85c902b101b64e88483005600ce2a78551005900ae34782071c7e3c9a014c013006600a4346854f0aa2013406e86f313a2071c4e140298066014c0288027002601ec2d6831b151e0ee403680290de600ac00783df006900ae6be8294805301b4009803300a601ec2d6802b005103b6495814312b501ee0198027002601b407681410de601ec19080310eaa3a3a03dc0270282004c076805300a201ec0cf8d7d05a5050600980ed00a6014425a83030d1e081c1048755156e0c840cf835481db2e34095838480db00cc009806d00f6014c028819f090101b64e886491a5a1bd40264033802600cc379816f0066009c0098181070a01b42d680ab031a0c5c03d40ab8de605a466a8009000e00c40a0406d804e00cc0c08385034e262c4c48ee509161a8c3e58a1912da1a3c5488201015603b4170806d118d069e379801302d2335400480f0830300cc3788013177206020c6c5930b1e077c32d418180660604378818d06021a3c241803d0402327c7308b71006e284a0c6c07b00250606379801302d234b407885ad028200c437a864b000d050671e8f5281e30c9c7a9864b1e8100ce00980330187153404f84b5161605ba04fc01313a205ba019c01301e204ac3478755006616b418b84ba806703c4095801313861a3c3aa8207096e12d458580271c1e00cc04f8037060605040ac858d0b160b340848489009e0634730813503c606ec35b869501863e9a0acc9c302560b4c23e85bd08890506078812b0026270c3478755004e0bdc25a8e0f02b212ec0848305030216443138141139d06060c681d1166e070a0bbc9730a6a220a0a0cbe512863b144c5814111dd03c60098177030216b407841a38b2205f40a68ae3180106060bb803713a2004c3478b47090603c4100869501ae398404f80c51f4d04ae25a8e0f138612dc4dc819502550506268814081e31a3c240848301e21d520bbc68f09ae278c30586ba82df15440b1c54f002105664e182cd08fa163c2de865a828329c4398410793722c22078c2cd01b6037e2c98d6f0b1d009e00985450b4a009c5ec868f041200b471f84ba804f004c2d2886f002616942a28027005202fc029802b090102fe1df83bb0b1d00ae25a8e0f1a1d00a62c883c30b25009e00985a50a8a009c014873f005500a62d285450052270c05782eb00f71d5434740298906035c209856f00521aea015c19d0c0609d401586b10fd21cdc2f4402b8c0630d42b7802985ea383a013c0130b4a009c00985a50a8a12d44e1868f015e05bc78284ba804f15144e8848301ae104c2b8856f05de3c140a085928027004c00186e10486000c00984e3004e01ec37086d10c4e32c415882af0ebe00ac05f83d9085e29e40148aa71332002416f80051ace35cc3d785ef1b4102fe001801309c6009c03d802b0dc21b4465882b10ebe0cbc05f864d077e0ee477280f109161e4a05fc2b1015b0abc4cc80a18012017e0028010805700ac009800309c6009c65882b1055e1b8436889ff069a0efc1dc80a101e100ae001801309c6009c65886e10da2017c23580ad077e122406e826100561a3a056c2b1055e1d1a02fc4e319621b843688697017e017c1df8bd9091203740158ab680bf0ac41578a588027000c00984df004e114c20f8dab00f6017c67282010d1e0b3c056831901be23bc6bb8107131625b44b182310612299a083c2010d1e20f410a801081bf1a3c52487bb0f7102b600184df004e08046d58453061a344c2548241091233f406e821702c600c202fc4530a35004e001801308ce1efc7c9405d8a76173a02bc2a1042501161c183cd040e012a015c5490a960132012c20914b9004e00180130089008e549823d122d004e02e8003097e1bac06f801318420804011863b03b607840ea8e8504ce09c467e828507ae12a411a84cb004a166402f40258dd61a7c3418f9f190617b42138239020d008e001805d0dd6037c6108013038a12fc011829b03a607640158599015a06041eb866f19fa1bb40d38e0702b205dc7cf8e85087e26341158a030f1a1e543848a1914da287c3ac87d30d863e441d883e30856137413f8025147a015c16e871082ef3a1449a897b132223cc45e81770891060602e8003097e004c61080df0dd6008c0ec81d3005602b42cc89b70bda041c0c084cb1f3e10fc4c6822b05c2068c3ef8422830308040c08383042e) (ReplayFast.packedGroup 6 0x6c2d6803709ea132c02f8027055e012c70a854f0db61a541498ec902a1006e00f802b09ea13c4265805f002600b400d800d0412037400283830ca60abc21c8e1504e2009436d818703ae02ac2ca85310a8a0c1419388010e0a3b9406e82091cda02e403f8081016a01b40188eb280db25040e5867480632ae43e887d30ed61e942e883591a3e122c5698e18805b154410380071332194c0d1401b803e00ac27a8013003615140a080df0526064200dc01f005613d4009801b0db6009c1578e148037017c00f802b09e2006c05d84f50026009c32982af009620c42a782cd01560a4c01b8031005a1fea018c06d090d00b606b8b71192d006e00f802b09ea13c4265805f002601bc00481410062006c165802d08da055c56d878a80df194c0258317106100b6718800910d20cf45508d73085211540a080310036127423682ca8057017c009809f005a042400985a500be027c0b1805f013e004c00f806f004e007c0098651009a00ac59d8d7c813f004c00f806f001603744e88005091219441b883631676027a037c2af1b9900b6016801f0026058c0a0806f029a3734004406f8ca20c842c7405f803e004c37084e31962293c056401f8026007c02f854f0aa2153403780db023e030a037c16d02d2091400985a900be15342a8868d003e132c03780dd0256014c320884102b216543b780f082df050c5ca844a80df15142a8854f18ee390c3da87b10f821df43db849b00dd05b60b4805b002505a6009805f02de03742a685510d1a04ac1c182710026017c2a2854d003e132c1a38ee5034d056620c869c82570aec0c040f183ae0092061c04f009208240c040a195f61afa03dc3ab04d9017e00f801300be16a4122807b0142003c10389ed000e139406d811f170a04fc1498b9502862b1a050c013003e017c2d4807b048a132c14980a10c6a2fec01783051cca035c07884e509e6065c0a08373062e30e42f18be5091617b406189491822236c4c8840f16e60d82061c0c30fbe1f743ba87cd02521a8c6bc40c382561f3453a80c282571dcc53a812991c608fc20740f1829a063460040a18026017c2d48293048a007c050804f09ca036c0cb814101e20b3461c8193172a06843fc40f18026007c02f80a1009e16a46ae40a18b5201ec0a680a1028200140558024814316a403d800d0012067c32081690dd60564340407b87820f142c7405f80260424009805f035601ec00f84cb0526028402784e509e6036c08f80490256196c0948cb30b3216942d68305059a2f9461c848b01e224dc0bb8984825704ac521412980be01ec0508013009e196c0bf859081e32f9454887df0eea250c762840e8143004c34781ab003e0284078828b033a141434a812881e3004c00f81ab0d1e02841478f1f02da141471f84330efe06e42de826b138603c470741b9802606ac23d847f04160b4c1cd834282db1b9c2558ad11c1e20ec078c367090d02860a0819f01be1b9c25582cd15a220ec243405f80260424009829300f6007c0b685a500be03c40dc80a101b6065c024837318720e142f180210b1616e202fc01302da169403d801f01e2017c0dcccd50c96066c2f5847f06e607c4022405f89ca0b9c02f40f1803e004c0b685a50526132c46a898901e23b944d841a7931203c4352419f8a0a38fc06f416d82da21ba0cbc11d023e0cd20c0c73504dd05b6009829300f6007c27280df029a06040c680ab02da00940188191858e2fd20c6c64b033617ac01283730061060627282e7000a05020b6c01300f6007c272814d01be0a4c78f80ab004a00c416382cd02d205b430d8ee5003e132c07889890d463bec2458271090e070c06b804302b20e7a0b4c1d503a216420acc5170a321a5a078c7cb143230f2055c1d703b6164203dc01f0026014c3e1814f0d1d007e00f80131f26016e2d4805a806716a4656402f832a18042f2402d840e3a3c00940278012004200fc013003e16a412280270aa2153401780dd13a200b4244819300a60d8c03d402f806600ba016c0dd005a2742013c013003e16a401380f113da3a0c009801f0b5203c41038245004e02ac0a64145972a120a0a1c03f172503c6009801f0b5203c431f80bf0b1e1224190885a81e3007c1228027002616a40a680db015612241048049059a12ea04fc19300f713240d08101079900a60c8826c803f009c6e08013003e1534014809f01ba00b65318b0a803f01ec00980f10b4a00b40a18207001e004c14980ab0f66007c0208193159d050e00980f10b4a00b403d820700260a4c05580070f660c3c66a40f180f621ba061c8f31b460eba055c293028900b60138f390026009c061802d02861224241838f06ee0b340558444805b004c2d685a500f6009c07880db01ba098c0168d2d070a26f2078c0130b5a169403d80270912120c1c78373070a132476f80ff055a0124016c02d01e1030e03d802700260534061818d01b6004c14984af09120b343aa40c381b6030a0a6c0df0ede0bec2c840c380260a4c2418489172a0e3c1b984c9028203fc1048383055901ee00980c3004e004c084807a8287078432d41078b9a147c360407b83561a3c1308483091212dc03d828f059a11140f080ab83ba165a03dc25f020e37ac0248cb8804f004c01385a9048a1bcc0558033150e01ec084c2071d1d02ae01382450de6)) (q (ReplayFast.packedGroup 6 0x16b4772893112fe3b14477896d123a14d40c2402b9eaa001427180ab002603c400d8906800f059c2b84005815600140038f550026006c0158e4b0c8e153415c803517b6363c0188e49083e11647d340319eaa00d405580130b4a00ac3238bdb0036001472582b900620c9c2a68591000e05fc0a38a9706821a7201acf55000a02ac009802b0c8e1b442a68e4b01e200d400d80071932363c0258483083e02fc34a8590809702ac7aa801b000e0014009802b1c96191c01a80f11932153402585ad0b22120c05fc193070a304c2f2404b81563d5400280130056191c368801b1c960ae42a680070062363c1598327022206a42c786951966053c01b80c70016051c4e38fa6805700147aa80ab002603c401a801b005616942a280bf0d1e1204244843701563d5400980350056169405f8545000a120424481930746034c4ed8042806302ac00d8109002500ae0558f55002600140be802b025618f401a862711de00c436a80510036241c0b7829d03ea032c1ab8169091208a450a841d06b2028c34a81450b261cf40b8822480573d54055801300562ee40558f55006a001401580130da218f40ae80ab1eaa006c0be800500561b5408b8483006a064c6f7848906b201441ab800f00261b4431e8ee50c4e001c025816b02d900ae7aa86df015600ac0098801046500ae01a8f550dbe02ac00d80050056122c7b08483019605ba015c0ab1eaa1b7c01a81870c4e23bc365817d00a2006c00980050056241c0b780cb02d212242418359028a1cf41ab836705a207d414e84c90b2603ec0b88121014608920b7cee5030500ae0558035030e3d5436f801b0026161c498868f120e07b40b789890056250a0c3cf5502fa0014095c051015604ac009417d82fa3d54055801b000e0aca0becf550156004c00380050daa1b6436f8651148d00d60558f550026001436d8b3b0daa191c0be8117030e00c401a41878b4a151460f86d709061424540416f91ce07d40c34035800a3d5436d86d502fa045c0b780ab00262cec3238627149e1b7400d8007168e16fc02584890916270c1bd835903ce0a3435b85ed006a05b6498821f010225b45f28ec507ee1d9c3d0816d12fd061e5f2893b12be256c00883e30a6a235a0bec0ab1eaa004c00286db149e1b740038a4682df02ac7aa80050db6004c59d858b0d31053606d8356826b15142d1858e8063046c08b8169142900ae4bf8ee512da14d45824011925226b44ad4007800a02ac7aa80130036373432981d913d62cec3688007002215340b78edf0bd6169434a83850722189420f8483007a3622008cf55000a001c0558013009e194c00d8dcd03ba004436889eb00a604d41ab841f1d9e1a5422c814d0d1a15142a888051b09001e002804f01563d540098653003637340ee801100a6001c0b78ca30351001e02980ab1eaa004c32980051b9a0774027801b0022001c59d89eb1dca0a6c09a835701963b3c01585ad029a16543468551060a05f4018418393122b9c477417d90023acc6ab8ae7100a2302018c8f91d7223ec48588dd006226cc3e888010eea2abc444402b809e194c4f580370a4a08ca012c5451b910046006854f0b2e00261668d8c800f151470b4005815613d427b802b00120014003817d00260094008417d80562d5427b84f51eb100ae0158f5502fa2afc7c9417d8156004c2a6864f09ee13d427881dd03b205340d485eb0b5a3692031c8f31b4628da015c4f5015600ac3228f5500262afc36f85a903ba074c525859500c60d1454e402b89e2132c0558ecb0026006c015817d152a24c44b08ec5128625fc4b68907085214d40c1417d9d9600ac055801b002613c4265893112c23b144a1897f12da241c214853502fa060e40088ef15be226a0bec961128610a448e82e111de07d446b8a3309163e0c2f687c8805702ac009865309ea13c42d2854517b600ac2c8817d17ea3c141a08d54806323fc21488fa805702ac0098653003613dc27a84f10b4a15140c18bdb029a00c47828e15005615bc05786db0d1e1d941d18f80830715142d380df062e39220bbc95d12522454289893a82df013c0298e4b0a9a05320b4c169091105b629a85cc82d30eec166835682c7260c29a897082b3151c05741578a7a0a9a055c0ab1ea905464ba89411236201c45b40bf8a8a02fc5a5856f0eca09220a2cee50f9a1e8c4c48efb108627c44f04135961e0ddc1ab803f1b1100c627a84f7006104ae02786d9022e0d5c244800f0a9e0b3465941098ca20e2a07ac6df161903c631e89ea801313d427b8008816b04d407c8dfa815b119434e40ab90560084610409f81161022010c4651a12025c3fe84651342008434e406f8c9e0d3202fcc5700be179a036c4651055017e62b85690bd5012e15986cf022e12241ab800d001e0b4458e40258b520092018c32701bd00b637380f4805702fc16680de804f23ec47c8eb911ba32fc444401b8026007c00d84f705621a1c7258cb10db6042406d82b109ee013c0c08201090605140c983868037007c009801b0b521b7c2ee842f004b18f4600401b803e004c02f802b09e213d400d85a50b5a2f940168027001a082406e800503060e0c15784391c2a09c401286db0d1e061c0b7821b0a62020404487051dca02d475980311ed100b60078007064e194c5ce4027803e00ac27880bb0026) (ReplayFast.packedGroup 6 0x4b444d403180920804143803100aa085c10c809d00f5018e5d880bf1cda273c08288f5126e256403188a0820b24c404988e5091a04146674093845e226a02ac201050e08640498d510c32180c14380310092027419f81328063024c6a8828700aa185c0184055826a08041438054826b01340498d510db61b9c10082871a0a09b408b82190062326c1c8839b090233dc42082ba82571014203839b0cad024e02686db00920804143812919b6024c3c089f48127336469a404d850e1ae4049804d000a04a6258801e81270a1c35b86b9073a08040058cd9169a010c52b807714e5013614386b70d720e741008cdb036a3364021404984020a1c60e82170432006c0498089025206c402180490d6e0e7435c404984020a1c10c8089042e307400d8093025205247c581b100861b9c36d816300922ec4026804f034226e41b485530bc6189c35f86e7139e1f7c3b58201050e08640498c1d003602240948217029206c436d804d009e06844dc8f8b0aa6010c6a8839900a21b941b485e30cba067434a856f09161b9c02480bf176202040958134833b35541d5404d840203841c182bb15fd012610082190112024c60e801b08b2067402680490a061b220cec2010d1e2eac2a980b101c204ca094c201050e04a20b1c6db1f3d04d6493893908522b4a095c7dd0ef20804143821708ea032c03d41299c263412093c4cf15b904364dc86ba82130a1c10c40f78a2a1a6a07ac1ef04ed03b6204839916bd037e20d811d01bd03ae09386be810f113c02580970a7101ae178840b0a1215d2000c7cd143a0f9465e86a307ea06b407583890e1e1c0401d87270ea21e9c07a8001010e083c076812b0ef50006000806b0ab60b9207aca1d07ca0fd41c4877905c20b5c2fc80ed010e01ac034877b0b8e11da076ca1d07ea0e2461181090ded030626884cd11ea001447240bd97da1f8a03ec465009600842288d090732131a038c03d098d01b614d8afe80b724ec2458947091e24e418089d10f8d00260048c5880af28646a0400980da002201ac8e5045e2242015c48f12b20094109402791ce259c02b89648023122c00286df00e2053a004c0f50b520024148882a8013016c00485a9004e006c5d880a5029e01f4015893b12ce224c47389290d3a200453a8427002236e43ef402b80fa009c00d8009014a016c0a780bf176200ac49e8925111e2524471880114ea2f944888bf70fbd00ae00480270036016c5d880a500fa053c05f802b017a20cc3fb886711c223a4479888711ca10a4400803511be294456182e110c2073415283a71ac21c6c3b58aa90fa21702015c5a900b600247408991126e22fc4508801153200ac6b08edb0ece1c345fd40bd94ee20ac01ac7e30f121f743e687df0eea1dac02d814f001202fc2d4880117ca00dc208840f0a1a028c182812317f603040408035025224d44958b39125d01f6013801b0012029402d814f017e2ec403e80bd1cda04b42868783143203b44a48a7511c503b609680bd1cda14343c18a190f0a1f343c3876b01da2c0c41987f710ce238447a88f309b6126464883a914a1029610086e519e60a1c35b8a451b2203dc03d407d80b60292013cab5004d018e2468b02804f016c086807d10021c140318027114222244478469113d018e02d810d00fa20044994027831a3864223870509a229443ef87dd0eea1f340138cbf00c50436086822d047d01f602d80090b522ad403e8967132224dc24d819c80fb067c5f289cf031a134452887df0fba1dd43e6840f060a2fec09a89b302c601f4485419f97ca251c49e8733124a244459a898e833b00ac4868e7f14aa28da0c2c93d115a238c4888c0d0b4206120cbc4d9188d04d60cb8d0711e500d609a8034832723844928937008e249c0ff8a0f0d8102fe0c980bf1249065e47088e911da229446f88f3028216841708d38831b2f1c3bb8f0282832e7c4794135929a255c2f78950825332ec1fc892105c225c201ac9390326253449388af12a2244c29a82e10b421be2012c2a111c9002600485a913b900260a080250646050401282c700123162012c5a90269002658686eb0b5205040c6803508de2f9436f86e5001a15142b78135006e17b4308860f0cc60c14049834f004a05fc0278841017603040918009029e2ec40cb87750252273428687850f061f3450c8857132234bc48641978f0e1f7c286885712cd064e05f89be831b0c5c09a4035961a1bac36f81410a8a16a41ea831105e2010c2b7882301320c4c01a8663084e113c232840b17622f6c2458509060a00c442b87df0fc61dd43c48187081e10541f58828830f223c574893a826b15146558134828316a42a281410a8a2c4a0c1c1c71af609a20b6c16d1bc905f61c182ba82e32c4478186c08053081c014416f889e31cc4fc416d80a204741f08c7a813f119404f415d990e25620a7cb7712ae25942468934828b0f3c48a8443112504ae29b85410bf1042663e81f30bf2150c3bd40f1823a031a064c68d05a5031e27f80050a0902ae05f80ab07ed02fe1f283e3127102ae5bb848d12ad00d604c8c5311ea00d401b804b813211946fe80c8806b08bc45040318402086467f8099037e010a016c85714fa3dea015c937060e25ca002c02b000a1f947aa402b800a3d54055801b09c6004c01584ed005a03c43af85990b4a)))) (q (q (q (ReplayFast.packedGroup 6 0x62e36d86d2802b00540c540a7881a029a061c0d9018503862148d46812302447c540d581aa3e2a06cc0d91f15022e0458f8a811302247c540dd81ba3e2a03bc0771f1501960328f8a801b0034070400b801603820d5cbad083906a60318613069902de68680b6814f10ec7ab84111556029c445410f93fe20aa062c4d91c1502ee2fd8f92813f07ac5244087812a12cc203404b812e119401b804b15fa0314087809f010e02ec13c820505f2323c14b821a810f021c577409f818a119457e810f013e114405d419f98ae207467585e2831711d423980e5058226ea0bac6b909862d32043c4591a12021c2918afc828b123417085a10421034e23080d2824f257460b8966820b0a8413d821281bf0a8446d40c191ce030447140bd81be2882059c6e713f902960088f92810b0c8c418406f84da0e0c0d040598b5e277a024c4f91b79011e326806e806b0c2c5908aaa802300d40088edc806b073c415401187e2073455985a903521b9401a808500b201240528047184212f40088145017a06ec55881bd05c2189c1fa876711ae281c059872f1d1902960248035010a0fc455985b50dca12fc54f4049835201240528c20817b13a455985a903521b942988e851a7a17f431b85e3071e06aa052c059006a02141f881cd09d22acc2da85a90b3206a437289ff00222f9402381bb037a189c31b8e8515620b841fa88d701661d9c0528a070e5e253a052c3f105c2067c46b84cd17be23ac0fa890280b32acc2da898c809302946104035956616d401a88a91d122acc2da8035009212f471d4049956616d427480351226248c2d481a907e207343728915020a123402480a51c75012648a8919122e14cc45487ff11ee2b7457787df0fc624445f287750f361ce43c480bd02ea07f40fd8058806b07342748ab30b521b94610801f0092253c4ac81c3006a2bbc25e89390316252a01ac4e9006901264158c2103a2007c0e684e9156616d42d485990dca2bbc25e8bb10092252447a897d121a07d40e2404987e22f94093895d127614cc18587cf0092122c55d895e824f0fc42468ad90ece28645368127142107460d48ab0839b13a40e681d103a60f945e141d3839a3b72084c109124d074645783e5115507360e681cf88ca1b9434d41cd8dca13a40e68a2d1f2107361f58034839722a44568aab11690716215853306162d120e1c29f11f901fe03f8f8a837b1b4c08f86d083770d34063864513d5037e22b85ad063a26bc1e280de837322dc2f788b2817b02f456e41b199f211ca0d5c6b517ce1ada0d4c6e51455069e10182051f1502360468f8a82a70f140634045808a0e0c0a982091f15057622e8a0881a71a7434d85b50de100ae46588db1182232446384d909260d4a013c5fb170617f431d85d70c7218d42ea8637069a045c013802b11e635e415a807b840209b2015c6370c6a17f45c185fb0baa18ec31c834d004e045c33186610bae00ac15a826d04021a645d9402b8c6e18d42fe8b830bf6175431d8639069a009c088811f022e198c33086270bda0a6c24486990696122c0818665029e255404a8236804f044408f86270bda1424769866504e201ec6bb80d30536009c0a7802a81a70a1415a407b84e20a6c15a828517a21a943e58a190d822eca015cd4b12e6236c4be88f512b224dc29981ef00f5009e14d82b71762009c6bb802b1a961aac069897311b625f447a87d10a6607bc0ae41a58da21b4c5ac811f069905160a28b531cd9068e1cc8408818b119404b80c4833f24a447f895d11ce07d4541419d845e222a0bbc26d04ce045c15d416385620abc1a6408f811e3e2a055c7750ed602fc5f28177015637820afcdc714aa32ea0a4c48f18da2db206fc42101be107209ac5710ade059c17c804282670d340bf87c2825306fc0b54109899e24a2082c915099e248a069c9490142251a065c0d3090d02ce70e88fa80f70f946c94079999e283c0ff407587320404263406d891e1a143e687790d46171c239406389f613e41a640538d7e0734361404d88ba1a6a024c4d90349011e76686d3078a1b52018c39b0809007e143820100622cc403d829b009a011c2bc801f00621b9436d86e70092080414380790102027403a83830d1e014c15d8051170a02cc20f84571a55014e0318128808f007c02686e50db61b9c0248201050e1a3c02381050a8a292444b897d125a25744a78963025a110424684cf0a1a1e143c18779143231bc36280cb00d9011e023820100621a3c00f800b009a1b6c3738049050e014c03c8081013a02341368109026626e42a68d51112e25f4496895d129e122c096844107ca133c3b44109808206d42628d5080f30804084405380f600c400f804d0db61b9c100828715ea113c15b83ab057609b402980791a45011e00f8031009a1b6c373804904020a1c023807b05362cc4094c949127224ec5d88e6d124a12340c38f090f0504160188201050e2cc2023c04d0dce1b6c00f8bb100621b940248201050e01ec14d804712ce256445083eb086a2cc449b848d160623d200fc031001a002c02686db003e04a44e88d1f0ace057c5fe407b806208041438a3f00ee0862023cbb100f602fc73680471296224c4738b67199d011e05f8047006901ee1008b3080ab10d41f58b02808f333c3ef87e30eea1e242088055008e238202ac48d0a1a) (ReplayFast.packedGroup 6 0x3e7c24d84cf10a600ac21e8ad9143a1dac3c287d10a1a1a9c15f86c28057350446f400789361f743e6800b000e2f12005c3f10d4e004c00d8f7700123dc2003c49b1f3e1f743e680c30b861a9c35181ad0ef20f94267847308ea0e04073800b1b4e001c5a0400b901e07f2003c3f109361f743e684710d4e09c43ef876b15b209ec00588c48007273c7cf849b07e200ac0098bc5099e369c00189cf00563e7c1f88013178a133c1f2833109362d0400387d10f961f5450c874b0f121afc361805310a611cc23a8247075a042c29982290e721cb403980cf0072038c05e850e800f3e4c4ec83f10056004c5e289cf1f3e32f4138802d099e39b40a68057110a1b0c100829b0c1a09a2001c02d139e00ac7c985b51f3e0fc40098bc5099e31347368003110a1fb402b88570d7e1b0c21182010c4e0a6c03380bb0a8e001c30e8ba50336018202bc49b0fbe1f743f1876b0f12282c286812d000100b64158f930b6a0a42015ca890b5a2bac2d68331139e03047c985791f3e0fc424d8009177a2f4c016842907c6006c5e280eb032e0c1453d8bfb0282030c0a4802b02be1f440418c810585000e4e78f9f07e205340018bc5041a126c58c80571ad905361068f9f139e126c58c823b1ada1f2c0a6888e82d303e409c40b39aee02cc41540eb8ee61dd450e87df15ae0fdc16d80ea817b1c941128654800716cc00185450179059e1ba85e682b31b7c51840f392ba24fc26884cd1f3e00145e240c181e63e7c06084d11f2103ce0608005178a13347c840cb8daa1b441588643019503064e680c081af12c408680d7191207cc0b3409d863e296a044c6eb03a5002e1008219042e0eac03d8177013a03cc005800d011103f667b80fd16bd053650c8a76827f03240f54131899612145d840db81b6029c218888a81fb05b40b7406b88ca01aa06dc435014d01c602080708123024420340cb818e0d3463586d4815f225c4a788eb091e0152054c5470bc5027e2cc869c809f0254081403381ba07ba007c04f01b602bc00780fd006608040c0811f09120b44347403381fa02bc00780db006612c40528c39090607bc1b38ecb0152383c30a86ba806703f4057800f013e036c0278bb70066132c08f81810d1a032c09887dd0f9a04fc0f78404827f122c0618bcc826300147cf813f0845032e057800f01fa036c0278033023e06043468005176e04c42658f9f013e014423084651d66032c61c848b07fe030c16987cb065a286409fca910d7e05fc2d48a26819703f4057805108f22d2c20580a9007a0072019c04f01b603f45db813102e6027c057800f090612240b4848b05a22f3400280c30f9628647cf80cb000a3e7c2118033152104c60e7816918f503f6057813106e6154c61c8e01032a3cfc0e087f88187050435140af9eaa036c05784830962117c00281eb038e030c0ca8177050609c40b9811b0536122c7cf82b709a601fc0458eb30d4e1f2c50c86c301970304708822714ee2332057c0c303d6047c08e81b3015e30e2061c1eb01b601440a6811f04de0e8406140af81b609a40e3836b027e032c021409f813e3d52054c00f009e38040d08c3908161fe41b38e0f1af5027e06d804f17b202a4700845f1872047c057840b013e0d9c1b98043034203f43fc409f97b2027c06140af85e2027c72940a981b602a417881eb013e16fc0e340a997b2036c05781c70d1a08040548575038206d2057c0051f3e05cc06d80510536047c15b8483015e122c25885a50b5e1acc520814d13120fcc2a487cb05261bba057c051015e05642a4814c84730374243423791920fac465422b8456086a0aec5af02b908d6025882a840f250c26c895282cb081c0b241fd83fa33ba000c20703fa000200ac20703fa0052075c20703fa03aa0b0c1fd02c108ce10381fd0c65056e0fe820702b508c610386fa8457081c37b4229840e07f44d3422583fa081c38d403b83fa00ea10fc1fd0e25086e0fe870e826b16bc3088134842b38d4108c67f136e0182107c6d304de04640a9414591ca23a447388a5028a237a105c1150841082627384eb0699081e416822d106507de0fe848f16da1a9c2398475035a0e040738cee82cb07dc0b24177809e05da102cdd11019080e2b982c70f5507f6625885e83f70ba42024191832212ea003c547000d07ce1b981ea83e311947d341ef9e662ff4243417583de38240ba41ef92121ad2065c10101fa032c1b9807e82e7129c0b941ed81ba121c41c8166804b1afc01286c0818b254c2678960804b031401241e7971224920f2c1eb0d1d078e178809e812f101c202809513722d8a035c09700d5075e2278c7b084204740eb41e18116101a0efc11700150776400804a80ab133402a41db95de20aa0d3c5a517a9059e0b383830906121c1de834c82cf036c4ea406b80d6059c51d840904320bc40d3406b8436087c346806b034d070e2a581c280c71b4436982af00c5075e6f2856b05fa10220eac0fd04d506d60da826a83a70aa434d41a985c217bc727876d10a10006249800080931b7c2ee80490351074606e807e80af015c3e541cf89e613bc1a641418d4205020dcc009184105060dc8141117906e60dc8141845a050208ac1cf022a002a0e7cf63022a00320e6c83d012107162d78a088387152404841bd82de1022026c6e70099000650e80011975)) (q (ReplayFast.packedGroup 6 0x3dc2814025800e206412f82530aa6011400c8bc505360054012804d02ea01b45d88f9f0d861f743bc8027005a122c35685e906b211cc1138236805b04340278fa6804f044405a8465026d0096003881904be154c0228019178a0a6c6bb802d0bd617a431380750bda009c0288111023e0ac47cf81f1004a1f743e6834b0916101417482ed013601ec02b402d800e011400c829b05920dbc0b18f9f03e21014245800b86b22f1460188c9046e13640d88cce800f011400c81eb03ca001c2f0826d005a002c0a18375077a29e47c9402d82ea1ac40444007805a001c01682b1055e0d3404281e503d6018c36883b700e209b40ca85d904223e4a044c0691f4d01c6016806d056202140f5804504aa179c1518509011e01a405c807e80db1b6c0ba402d810a07940f58dc1001603a44fa802d069a046c374808f1372043412a85e6805b07641c189c10bcd002e6e081eb008a006414d8d7700e601b4016844f056e002a016cbc501821244016848f16322212036c1eb011601a403f8071023601b40be408583ca15340f5804500320a6c31385df00ea09b4158811b0dd21acc1388f9f011600446bb8029178a12442478d4a8107020405c8465034601a2040c44f01d901ee22e8528808b080440c84d30526073403f811b008a01d403d8255043101ee03d85e71bea33f203ac047197101162f0807b19fa0e3c1c6840a8033001400782bb0032076403d8cfd06d6377a00cc4d3001e001414d8dc1057632e40228483090e0dcc0f280690a9a0064039c45d1806146c46a401989a600640078005018e034c07e4045800a3e7c26980191aee122c2538e010ec60794022854d04e21424353818f0f9611e450c86c30182113c20e80d31a2501b6080829880d311940f040678f9a2db2032c7df0fc61dd43c48ccd030d01863e887d50eea1e240ff818680af2db4352827b1199014e1ae835b045500ee2268c48807305d43568a65032a27d2015c1fb005500b63e58a190d862fe2015c405080e0bcc0478042803305d4258801903d607b2014c45d0a35005600a882a803312c406b86af033100566b28019002a012c2da88ee803302b400ac8e100020294479400d80022f24496400b869a140c20f8de518f2101c20480750705000e0878f9f084e114c69d892480033e4c0448f93000229fc00086df14560fc40058be5000603040008005178a273c011801900563a140a08145002a00345a0401582820f9424d818503ea2d140ab87210d160c2c3c687670e761d3448b88a905c62b4c61380cd02b50036015800b00021b7c610820101962d64006820f0da6054c08c83a10301003600580010dbe032c6108201000a00ac0a080031d0a051400c83f117ca03045e283e5139e126c35086cf034a0edc006813b0d1e055401482150c4632341bc81df04da09c435487d10f961e443b5877501561ce43a583f51436072c0fc8c2f002900a601e828303be00a2006c00b00021b7c06586cf034a0edc6108201005603040018005139e0034020802d0102118c0db81290cfd00b61f8849b0d4202ac3e880c2801b002c00086df01961b3c0d283b7023e3084100802b028203040018005139e126c1f886a104223234016808101561a3c3e885570d520034138806e805b05ac7ca8c208057002c0008c210dbe29e431b86d3023e06ec1de802b170617fc01685eb075620f467f8b98805b15542a9808d1cd23b32015ca79076e0ef436f86370da6179c1d981af0421006600180011842008c1f8800b17ca030436f8005178a0f944e7849b12d2246456c81a90ece25d43a58a790c6e11cc3698359023e06ec00c85ed0bc6179c1d985310d1a15540d78dd704aa088a00cc9690936246456c876b0fa21a8a005c0010dbe076a001c0010006001e36f8f9280072c347c9400187e200045e2801303723e4a000c0070006273c1f8849b07ca002c00085a50a8a00ac5424001939e126c7cf800b0fba1f3435184cf07ca1de423983810d4e06b423a80e70fc61e243ef879b000e1564000802d00320b0401d875105ca10f41998d5912ee07dc19b8ac4805b000400587df0ed6273c1f2800309360fd421e891c8003002c3f187890fbe1dac3ee83e5000e000c4e7849b07e216bc00083f500572f9414883ce800316bc24d8f9f0f9a1a8c26783e50ef211cc1c086a7035a11d407385ed0ab2006416a82c1043600ec0fb8b690ade1cac3a8806d02961524172873900ca10f412680cf024a0002005c9cf1f3e133c1f280070006126c005802d00560fd416a8c3d00ce108a016c9cf0006001c0058f9f099e0f942ac83f1093616942a286bf0c4e2f6c2c883050406051c01685ed034e0b541fa802b887a00aa016cf9f099e014c35f86c307ca126c5b6814901c21f443e583ad0e9611d4085822504521d3c396802d109600e41fd83f705820df421e82e4807301a407280ce805b189c2bc8f9f099e0f943fb88df11c610f404283f511de08cc03282d70012172c1188c7f1181002e7cf84cf07ca126c3b3876b0e961f4435186a7035a11d407385ed08e60e041ac86c30d7e014c08586270b8a0eb405483dc800f000c4c68ab1139e126c7cf8003005a2f1400587d50f121f2c3a087d10ed60fc400d818d1682001c21e82e109aa05c415583f507fa1a241f4827304a2093c07281c901a21cb4114402d800e) (ReplayFast.packedGroup 6 0x1dc06e80d90bbe011c133802b005a12e451c8072805b122c1388f9f176200b426080a11aed00b670784c68057002c2698027004a036477a801500d2024a013c007001600ac012c8190402008e1a880148033002c00384d30046006401280d5005500962278823007a00fc2a982e905e20b2416381d71e96108420e8087012a38bc0d580b1078a140a00cc02309a6002c0038019008602040128027005707ac57881e4804f008c00c80430102113c40c855305da0da4100813f013a3d2c00e8315069a02c44fc81131c59009603b88190aa60da474e40198046134c2278007032a00642028b5f004e1a340f582c91e7d0066003844f004600ac1448195008200640e3868d03d63cfc4de82cd098e03dc20e4019800e113c011802b05120a0c0ca804109a6096c012801880570654133826b0d1a07ac79f89bd059a082a011c44f0016001c2eb851104d6008c5c18f92804700f4676812a8017001c37a800b032a066c0168bc500561a3410081eb005e113c01c85ed0062010c41182e905e20b1c210841d03ae047404a8c4f13ea082416a8d7700ae04cc7cb87d117a6008c2998eec80630e7401840398bc6268c1b48823008500be005802b03d608043468195005e178c4d18369008607c4411402f801600ac132825903d61a3400386f5005a066c022834d009e0b1c017804d031600e44dc84fd0816014407c80b7024100be01581eb009e0b1c005819b008a0d3413282010d1a001c37a802d032a00bc205840508ba1184232832d016e00740b48121007e13f40ac86d300b61892017c02b03d6013c163800b033601141a6826504021a3400386f5005a065425c839d005e010c230846501f60cb405b812109fa0564369850100b71a540c8404f8016066c022834d0bb617b4015826504b207ac100868d000e1bd4016819517ae032417482ed0086016c6bb819f009e03fc25c83ff01f6397405b869b02421b7c27e404f80be04bc027405f978a02dc02f869b0a36101c36f80f909fa048202fc42708ba100406081030246015c3ea8789149a272202dc02b03d6002c12c8201000e004401c8d8500a3119404b4045808a17b401581eb00160654003801500a20b1c1e0840b0db2122c4fa84b91f3e35dc060835280a3002c2ed802b03d6080434680070dea00b45eb80c905d20bb402886a1033e00a402d86df0da5016e7cf8bc50bda13f41e38057079219c433787d50d2e1e242138d59139101466bb80b30022062c27e8f22808b002c2ed802b04ca09640f58201000e1bd40168bc5008a0044026818b0072182409884fd1f3e014406483c705d20f6a028c015060a0b1c2028a91084e1f7c3ba8b7b1c21011600585db0bda00ac0f582010d1a001c37a802d002a35dc022881d172e1b647cf8207020a2352022cd770bda1a345e28015173603fc07c8051008a3842028c0c908021a6c28d86df0ce213f41e34045860a0b1c1e083b5080a1b6403d84271f3e2dec5b98056805f1014413839d071e178a015c0070dea002c0ca88190d1e29240178269008a014404884050056345c0a180070dea1a3c2a68045103201a4005819500a200ac07e832b080e3d440478a49080a345c1c9802f0bc200b40cd804d031613f409c83c702420d32028c0070dea2064022806900a2004400f8d8480a3001c37a8819005e014402f807e80a3117422780c1000e1bd4005802d178a1a3c2138819008a01a42988195014602e408e86d91f3e00540288063044201e2028c05b1276019453a4045800e00bc13482710dea2064005802d178a066c0ca848b020227d425c80431aee0e64022834d00a201fc0408409014636c407880c1084e1b647cf80610d4d018e1f58277082101460058007032a27d4017881900bd011600386f5001606544fa802f04d20404021881900a2011402fc1cd03050116041807e805f002c00386f50d1e15342988819005a2f140ca801501aa01dc12e80430432020402284b907320304204842708c211940174045800e1bd4347854d103201dc005819501aa010c040825d043214c40168bc5002a01a4203842708ba1184060802f977a2f841f580f5014d00b60cd8195001e1b34700834d077a217411c82651031002e00386f500160094346841703d5009640c80dd04dd002e00386f5004a002c013c81900ee09ba005c00b004a001c346820103d617ac164840508ca007461b81d4801700940038015091633b40168043004e07044dc8b830c0a099c13584c70d1a080408a8c37021e17ac1028a8d1f3e300c06f800a804f1bd453285e519fa383c346855300ee060a012c027004a00b61ce838f0bcd0096003802719da0092013c407081611840f1805e804b010c01281e51bd600bc40e840b081211742634025800e010c51c868d0a8e2e04012801980e6131a003c00704c2098c08b881909a6037403b80d5149201d4012801900da26e42608dc102cd0066003826309a6098440c80771492045c03a802501aa037400c8dc1021e131c1b28df50bcd0096203840b08c2017a00cc00704c6098440c84d301ba01dc06a811700ea00646bb8257002a058c7cf80250bce17b46fa8043037e087403988d5018a041200ccb830bce0064012c3750e8a0e3c20540199b820ef44f5400789a6006400388190aa6097c012844f056e01d42f582c9059a0dbc67b8c7b02c6))) (q (q (ReplayFast.packedGroup 5 0x25740058f9f0542350c109822f178a09ec44b802111a1002e0088d77003a00bc49f80050dbe00340574003803a00bc0018f9f000a043c005800f12d224fc4ae897700b2004423280af1aed003e00580031f3e043c0028bc5003a001c7c980111b2e35dc007893d0282256c48b80670ee6211a007cf93000624047cf400b801e0004005400f926200bc0018f9f001e007400280bf021e2f140038015002235dc0a780c1000224ac4928ec11252016402a8427111a11b44558835121e167c01a400f925a000401589768007002c0118015054200e43ef8775001e000c003814100d620aa001c0070282000400a82a10d7a0074017801b124e24b405f81e7126200944878de100060712012c007005e0f9c00d801d165231347368192801f005415080390fba1f343ef879b000200bc00e8007004a26c4007802d0036249c401892f125a249476086a30d4a1d4c0bc8107092e09f40fc8052805b001c00a82a100720094017843f002a0a8401c87dd0f9a26c400780250fbe1e6c0168d99002900b6017801d000e005403587f50ce608bc0ce803115ee225a007c0010d7a007401780071f260f9c2db8dbf02ba00b4100806b024e019c5e2800f0d1e2f6405c854903a100e600086bd005e0074003836d0d8238e421185b702ba0302018c96b00d62262012c7dd0f9a000400a82a10d7a00bc00e80070d461a94077827d004a006c1f38927100624bc4928ec1020e12541ae875302ca087a012c7dd0f9a1a9413e86a301de09c44d887a30fbe1e6c2cc86a1002a0a8435e80250402323c04f845d0d320864378817b005b02640e18134804b1af4017801d000e092c4f788d111a6233c46487f30a7601743fa8107118a0dfc185821b0312161200ec015003a27ec0038f9300923e7c0178025005a318a012cf93002235dc0128007003a050401780491f3e3a1400a82a1045a299c1a586c1020e1fbc24587df0fba0dfc67b82270f221f343d182d50d4a17042e7856301de04f40b040259f260044012401f803e02ca00ec01d006202cc2298001038a24c2018c7230016000400e802f125a20d4455890f005e0004496859f000e24bc00d8f9300923e7c0848b1a803b00740358022803b113c01882f10812208c2a48293003900c65ec803103d6113c00380391ea2101c01d803d020201ba01dc0391ea2020402181e9184100e6227802f13f210841e087f5065100c6227802f17b201dc7b1803b037900be00a8351004e0774415400b801635da016c22d002900ae0088d76800f001c013c00b004b35dc00fc00100333b5400a400b803e3082003c0190016189c00384d3004e00940f581e501aa) (ReplayFast.packedGroup 3 0xd4c6a182130fbe1184245849f09422f1413d827d0f22101416a82e90066158c2ae813b002e16740b04005803a00446bb80c1000e15640a0802f000a2f146cb83eb122a38ec033804b0ee6036a007c01d1f2600446bb800d000e000c2ac8141001600bc5a780150662166c185800f000a2f141f5801b00421dcc3cc88471be2294a010c59b0ab205045a7878f0f9a019c6308aa50796030c45881f905b2125c0ad401b92be05440338798801f002c18580030b360cc40068007005e2d3c00e80151f3e273c1508a7706be1f7c3cd8150801b00a47c9400b805e25dc0148007005e25d400180111aee17bc00e801501e6)) (q (ReplayFast.packedGroup 2 0x244158f93002227646bb82350002004c0a7892d121e28dc5e287d10eea211c0038924801300247c9400b800a273a003c0111aee000400c8011006e0014610807d10550016006801e8007009c00e8f91003a3e4c0088d77001a030400380030ab20504005802f169e005400780051f3e273c1508a77131a) (ReplayFast.packedGroup 0 0x133e000c11680011175000e47880019842002c00280031682))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1876667 : (runProg 6 (evenMask 217) (s1876667,get4 s1876667 0) p1876667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h32 h56 h58 h59 h61 h64 h84 h91 h96 h105 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1876667 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3916,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u121 Z1249 121),Z2158,Z2783⟩,⟨⟨Z421,Z4013,Z421,Z421⟩,Z1499,(R (R Z2323 u105 105) u125 125),Z2910⟩,⟨⟨(R u70 Z679 70),Z4083,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1744,Z2431,Z3327⟩,⟨⟨(R (R Z948 u84 84) u91 91),Z4159,(R (R Z948 u84 84) u91 91),(R (R Z948 u84 84) u91 91)⟩,(R u6 Z1915 6),(R Z2616 u59 59),Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3935,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u28 Z1323 28),(R (R Z2220 u105 105) u123 123),Z2803⟩,⟨⟨Z473,Z4031,Z473,Z473⟩,(R u32 Z1541 32),Z2345,Z3158⟩,⟨⟨Z735,Z4111,Z735,Z735⟩,Z1784,Z2474,Z3386⟩,⟨(R Z1053 u69 69),Z1958,Z2663,Z3801⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3960,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u28 Z1390 28),Z2236,Z2839⟩,⟨⟨(R Z574 u92 92),(R Z4048 u91 91),(R Z574 u92 92),(R Z574 u92 92)⟩,(R u1 Z1647 1),Z2372,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4127,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1827,(R u57 Z2505 57),Z3589⟩,⟨(R u70 Z1103 70),(R u71 Z2002 71),(R Z2699 u84 84),Z3861⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3982 u84 84),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1466,Z2263,Z2886⟩,⟨⟨(R Z628 u69 69),(R Z4066 u91 91),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1707,Z2410,Z3296⟩,⟨⟨Z866,(R Z4143 u56 56),Z866,Z866⟩,(R Z1876 u5 5),(R Z2565 u58 58),Z3689⟩,⟨(R u71 Z1156 71),Z2063,Z2745,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3920,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1261 121),(R (R Z2167 u105 105) u122 122),Z2787⟩,⟨⟨Z450,Z4018,Z450,Z450⟩,Z1516,(R (R Z2328 u105 105) u125 125),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z697 7),Z4087,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1752,Z2444,Z3335⟩,⟨⟨(R Z1025 u5 5),(R Z4163 u56 56),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u6 Z1924 6),Z2623,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3941,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 Z1377 28),Z2224,Z2817⟩,⟨⟨Z493,(R Z4036 u84 84),Z493,Z493⟩,Z1549,Z2357,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z752,Z4115,Z752,Z752⟩,Z1795,Z2483,Z3427⟩,⟨(R u6 Z1067 6),(R u7 Z1971 7),Z2678,Z3823⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3967,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u28 Z1395 28),Z2241,Z2844⟩,⟨⟨(R Z579 u92 92),Z4053,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u65 Z1673 65),Z2381,Z3245⟩,⟨⟨(R u65 Z824 65),Z4131,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1836,(R u121 Z2522 121),Z3613⟩,⟨(R u7 Z1126 7),Z2011,Z2707,Z3868⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3986 u91 91),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1477 u125 125),Z2267,Z2891⟩,⟨⟨(R u6 Z647 6),(R Z4070 u91 91),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1721,Z2414,Z3304⟩,⟨⟨(R Z892 u84 84),Z4147,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1884,Z2573,Z3708⟩,⟨(R (R Z1214 u84 84) u96 96),(R u57 Z2074 57),(R Z2751 u125 125),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1300,(R Z2193 u59 59),Z2792⟩,⟨⟨Z457,Z4023,Z457,Z457⟩,(R Z1528 u96 96),Z2333,Z3052⟩,⟨⟨(R u71 Z720 71),Z4103,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1769,(R Z2460 u64 64),Z3373⟩,⟨⟨Z1035,Z4167,Z1035,Z1035⟩,(R u70 Z1941 70),(R Z2642 u123 123),Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3948,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u32 (R u28 Z1382 28) 32),Z2228,Z2824⟩,⟨⟨Z507,(R Z4040 u84 84),Z507,Z507⟩,Z1576,Z2361,Z3200⟩,⟨⟨Z772,(R Z4119 u56 56),Z772,Z772⟩,Z1799,Z2488,Z3447⟩,⟨(R u70 Z1089 70),(R u7 Z1978 7),Z2685,Z3835⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3972 u56 56),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1451 u61 61),Z2253,Z2849⟩,⟨⟨(R Z602 u5 5),Z4057,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u65 Z1685 65),Z2388,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4135,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1846,(R u121 Z2529 121),Z3641⟩,⟨(R u71 Z1142 71),(R Z2035 u56 56),(R Z2725 u61 61),Z3876⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3995,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1481,Z2276,Z2899⟩,⟨⟨(R u70 Z661 70),(R Z4074 u91 91),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1727,Z2420,(R Z3314 u96 96)⟩,⟨⟨Z898,Z4151,Z898,Z898⟩,Z1892,(R Z2589 u122 122),Z3716⟩,⟨(R u57 Z1223 57),Z2117,Z2759,(R Z3906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3930,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1318 u92 92) u122 122),Z2201,Z2797⟩,⟨⟨Z466,Z4027,Z466,Z466⟩,(R Z1533 u96 96),Z2340,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z727 71),Z4107,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1777,Z2469,Z3380⟩,⟨Z1043,(R u70 Z1949 70),Z2647,Z3786⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3956,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u32 (R u28 Z1386 28) 32),Z2232,Z2835⟩,⟨⟨(R Z525 u91 91),(R (R Z4044 u56 56) u84 84),(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1584 u96 96),Z2366,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z791 u96 96),Z4123,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1820,(R u57 Z2497 57),Z3553⟩,⟨(R u70 Z1097 70),(R u71 Z1994 71),(R Z2695 u84 84),Z3854⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3977,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1459,Z2259,Z2855⟩,⟨⟨Z618,Z4061,Z618,Z618⟩,Z1696,Z2394,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z845,Z4139,Z845,Z845⟩,Z1852,Z2541,Z3658⟩,⟨(R u71 Z1150 71),Z2054,Z2733,Z3880⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4003,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1491,Z2304,Z2906⟩,⟨⟨(R u70 Z670 70),Z4079,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1736,Z2425,Z3318⟩,⟨⟨Z913,Z4155,Z913,Z913⟩,Z1905,Z2594,Z3722⟩,⟨(R u57 Z1232 57),(R Z2141 u58 58),(R Z2776 u56 56),(R Z3910 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3917,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u121 Z1251 121),Z2161,Z2784⟩,⟨⟨Z431,(R Z4015 u84 84),Z431,Z431⟩,Z1512,(R (R Z2325 u105 105) u125 125),Z2911⟩,⟨⟨Z682,Z4084,Z682,Z682⟩,Z1745,Z2432,Z3328⟩,⟨⟨(R (R Z949 u84 84) u91 91),Z4160,(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,(R u6 Z1918 6),(R Z2618 u59 59),Z3758⟩⟩,⟨⟨⟨Z88,Z3936,Z88,Z88⟩,Z1334,(R Z2221 u123 123),Z2804⟩,⟨⟨Z474,(R Z4032 u84 84),Z474,Z474⟩,(R u32 Z1543 32),Z2346,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z739,Z4112,Z739,Z739⟩,Z1786,Z2477,Z3388⟩,⟨(R Z1055 u69 69),(R u7 Z1965 7),Z2674,Z3803⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3962,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 (R u28 Z1392 28) 32),Z2238,Z2840⟩,⟨⟨Z575,Z4049,Z575,Z575⟩,(R u1 Z1653 1),Z2374,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z809 1),(R Z4128 u56 56),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1828,(R u57 Z2506 57),Z3591⟩,⟨Z1105,(R u71 Z2003 71),Z2700,Z3862⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3983,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1468,Z2264,Z2887⟩,⟨⟨(R u6 Z635 6),(R Z4067 u91 91),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1710,Z2411,Z3298⟩,⟨⟨Z876,Z4144,Z876,Z876⟩,Z1880,(R Z2566 u58 58),Z3690⟩,⟨Z1158,(R u57 Z2067 57),(R Z2747 u125 125),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3923,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1263 u91 91),(R (R Z2168 u105 105) u122 122),Z2788⟩,⟨⟨Z451,Z4020,Z451,Z451⟩,Z1517,Z2329,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z700 7),Z4088,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1754,(R Z2456 u64 64),Z3337⟩,⟨⟨(R Z1027 u5 5),(R Z4164 u56 56),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u70 Z1935 70),Z2626,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3944,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 Z1378 28),Z2225,Z2818⟩,⟨⟨Z495,(R Z4037 u84 84),Z495,Z495⟩,Z1550,Z2358,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u32 Z755 32),Z4116,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1796,Z2485,Z3441⟩,⟨(R u6 Z1074 6),(R u7 Z1973 7),Z2679,Z3824⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3968,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1428,Z2242,Z2845⟩,⟨⟨Z580,Z4054,Z580,Z580⟩,(R u65 Z1676 65),Z2382,Z3246⟩,⟨⟨(R u65 Z828 65),Z4132,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1837,(R u121 Z2523 121),Z3620⟩,⟨(R u7 Z1127 7),Z2016,Z2712,Z3873⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3987,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1478 u125 125),Z2268,Z2892⟩,⟨⟨(R u6 Z650 6),(R Z4071 u91 91),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1722,Z2415,Z3307⟩,⟨⟨(R Z894 u84 84),Z4148,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1886,Z2579,Z3710⟩,⟨(R (R Z1215 u84 84) u96 96),(R u57 Z2076 57),(R Z2752 u125 125),Z3901⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,Z1303,(R Z2194 u59 59),Z2793⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,(R Z1529 u96 96),Z2335,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4104,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1773,Z2463,Z3375⟩,⟨Z1037,(R u70 Z1944 70),(R Z2644 u123 123),Z3780⟩⟩,⟨⟨⟨Z161,(R Z3949 u91 91),Z161,Z161⟩,(R u28 Z1383 28),Z2229,(R Z2829 u56 56)⟩,⟨⟨Z513,(R Z4041 u84 84),Z513,Z513⟩,(R (R Z1581 u91 91) u96 96),Z2362,Z3204⟩,⟨⟨(R Z786 u96 96),Z4120,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1800,(R u57 Z2490 57),Z3491⟩,⟨(R u70 Z1091 70),(R u71 Z1988 71),Z2687,Z3837⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3974,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1455,Z2255,Z2850⟩,⟨⟨Z610,Z4058,Z610,Z610⟩,(R Z1687 u105 105),Z2389,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z835 65),(R Z4136 u56 56),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1848,(R u121 Z2531 121),Z3651⟩,⟨(R u71 Z1144 71),Z2045,(R Z2726 u61 61),Z3877⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3999,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1485 32),(R Z2297 u61 61),Z2902⟩,⟨⟨(R u70 Z664 70),(R Z4075 u91 91),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1730,Z2421,(R Z3315 u96 96)⟩,⟨⟨Z902,Z4152,Z902,Z902⟩,Z1895,(R Z2591 u122 122),Z3718⟩,⟨(R u57 Z1225 57),Z2124,Z2760,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3931 u56 56),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1319 u92 92) u122 122),Z2214,Z2800⟩,⟨⟨Z468,(R Z4028 u56 56),Z468,Z468⟩,Z1534,Z2341,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z729 71),Z4108,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1778,Z2470,Z3382⟩,⟨Z1045,(R u70 Z1950 70),Z2650,Z3787⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3957,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 (R u28 Z1387 28) 32),Z2233,Z2836⟩,⟨⟨(R Z526 u91 91),(R Z4045 u84 84),(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1585 u91 91) u96 96),Z2368,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z792,Z4124,Z792,Z792⟩,Z1823,(R u57 Z2499 57),Z3557⟩,⟨(R u70 Z1099 70),(R u71 Z1997 71),(R Z2696 u84 84),Z3858⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3978,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1460,Z2260,Z2856⟩,⟨⟨Z622,Z4062,Z622,Z622⟩,Z1701,Z2399,Z3291⟩,⟨⟨Z849,Z4140,Z849,Z849⟩,Z1860,Z2547,Z3661⟩,⟨(R u71 Z1152 71),Z2059,Z2736,Z3881⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4005,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u32 Z1494 32),Z2306,Z2907⟩,⟨⟨(R u70 Z674 70),Z4080,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1741,Z2427,Z3319⟩,⟨⟨Z916,Z4156,Z916,Z916⟩,(R u6 Z1909 6),Z2600,Z3733⟩,⟨(R u57 Z1234 57),(R Z2142 u58 58),Z2780,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1252 121),(R (R Z2164 u105 105) u122 122),Z2785⟩,⟨⟨Z437,Z4016,Z437,Z437⟩,Z1513,(R Z2326 u125 125),(R u57 Z2926 57)⟩,⟨⟨Z686,Z4085,Z686,Z686⟩,Z1746,Z2433,Z3331⟩,⟨⟨(R u28 Z953 28),Z4161,(R u28 Z953 28),(R u28 Z953 28)⟩,(R u6 Z1920 6),(R Z2620 u59 59),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3937,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1348 u59 59),(R (R Z2222 u105 105) u123 123),Z2805⟩,⟨⟨Z481,(R (R Z4033 u84 84) u91 91),Z481,Z481⟩,(R u32 Z1544 32),Z2348,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z746,Z4113,Z746,Z746⟩,Z1789,Z2480,Z3390⟩,⟨(R Z1056 u69 69),(R u7 Z1967 7),Z2675,Z3806⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3964,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 (R u28 Z1393 28) 32),Z2239,Z2841⟩,⟨⟨(R Z577 u92 92),Z4051,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1661,Z2377,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4129,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1830,(R u121 Z2516 121),Z3593⟩,⟨Z1110,(R u71 Z2004 71),Z2703,Z3863⟩⟩,⟨⟨⟨Z368,Z3984,Z368,Z368⟩,Z1471,Z2265,Z2888⟩,⟨⟨(R u6 Z638 6),(R Z4068 u91 91),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1716,Z2412,Z3301⟩,⟨⟨Z880,Z4145,Z880,Z880⟩,Z1881,(R Z2567 u58 58),Z3696⟩,⟨Z1193,(R u57 Z2070 57),(R Z2748 u125 125),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3924,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1269,Z2170,Z2790⟩,⟨⟨Z453,Z4021,Z453,Z453⟩,Z1525,Z2330,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z714 71),Z4089,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1760,(R Z2458 u64 64),Z3341⟩,⟨⟨Z1032,Z4165,Z1032,Z1032⟩,(R u70 Z1938 70),Z2630,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3945 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u32 (R u28 Z1380 28) 32),Z2226,Z2819⟩,⟨⟨Z501,(R Z4038 u84 84),Z501,Z501⟩,Z1553,Z2359,Z3198⟩,⟨⟨(R u32 Z758 32),Z4117,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1797,Z2486,Z3443⟩,⟨(R u6 Z1077 6),(R u7 Z1974 7),Z2681,Z3830⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3969,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1434,Z2251,Z2846⟩,⟨⟨Z590,Z4055,Z590,Z590⟩,(R u65 Z1679 65),Z2383,Z3247⟩,⟨⟨(R u65 Z830 65),Z4133,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1839,(R u121 Z2525 121),Z3629⟩,⟨(R u7 Z1130 7),Z2022,(R Z2721 u61 61),Z3874⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3991,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1479 u125 125),Z2269,Z2896⟩,⟨⟨(R u6 Z651 6),(R Z4072 u91 91),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1724,Z2416,(R Z3312 u96 96)⟩,⟨⟨(R Z895 u84 84),(R Z4149 u56 56),(R Z895 u84 84),(R Z895 u84 84)⟩,Z1889,Z2583,Z3712⟩,⟨Z1216,(R u57 Z2078 57),Z2753,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3928,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1312,(R Z2195 u59 59),Z2794⟩,⟨⟨Z460,Z4025,Z460,Z460⟩,(R Z1530 u96 96),Z2337,Z3095⟩,⟨⟨(R u71 Z723 71),Z4105,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1774,Z2464,Z3376⟩,⟨Z1039,(R u70 Z1946 70),(R Z2645 u123 123),Z3782⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3950 u91 91),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u28 Z1384 28),Z2230,Z2833⟩,⟨⟨(R Z521 u91 91),(R Z4042 u84 84),(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R Z1582 u91 91) u96 96),Z2363,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z789 u96 96),Z4121,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1801,(R u57 Z2493 57),Z3517⟩,⟨(R u70 Z1093 70),(R u71 Z1991 71),Z2690,Z3839⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3975,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1456,Z2256,Z2853⟩,⟨⟨Z612,(R Z4059 u56 56),Z612,Z612⟩,Z1693,Z2390,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z837 65),Z4137,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1849,(R u121 Z2532 121),Z3652⟩,⟨(R u71 Z1146 71),Z2049,Z2729,Z3878⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4000,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1488,(R Z2299 u61 61),Z2903⟩,⟨⟨(R u70 Z667 70),(R Z4076 u91 91),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1731,Z2422,(R Z3316 u96 96)⟩,⟨⟨Z905,Z4153,Z905,Z905⟩,(R Z1900 u69 69),(R Z2592 u122 122),Z3719⟩,⟨(R u57 Z1229 57),(R Z2138 u58 58),Z2770,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3932 u56 56),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1320 u122 122),(R (R Z2217 u105 105) u123 123),Z2801⟩,⟨⟨Z469,Z4029,Z469,Z469⟩,(R u32 Z1535 32),Z2342,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),(R Z4109 u56 56),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1780,Z2472,Z3384⟩,⟨Z1048,(R u70 Z1951 70),Z2651,Z3789⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3958,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 (R u28 Z1388 28) 32),Z2234,Z2837⟩,⟨⟨Z527,(R Z4046 u84 84),Z527,Z527⟩,(R Z1586 u91 91),Z2369,Z3211⟩,⟨⟨(R u1 Z798 1),Z4125,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1824,(R u57 Z2502 57),Z3574⟩,⟨(R u70 Z1100 70),(R u71 Z1999 71),(R Z2697 u84 84),Z3859⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3980,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1462,Z2261,Z2857⟩,⟨⟨Z625,(R Z4063 u91 91),Z625,Z625⟩,Z1704,Z2401,Z3292⟩,⟨⟨Z858,Z4141,Z858,Z858⟩,Z1869,(R Z2562 u58 58),Z3665⟩,⟨(R u71 Z1153 71),Z2060,Z2738,Z3882⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z4007 u56 56),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1496 32),Z2311,Z2908⟩,⟨⟨(R u70 Z676 70),Z4081,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1742,Z2429,Z3320⟩,⟨⟨Z937,Z4157,Z937,Z937⟩,(R u6 Z1912 6),Z2610,Z3735⟩,⟨(R u57 Z1235 57),(R Z2143 u58 58),Z2781,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1260 121),(R (R Z2166 u105 105) u122 122),Z2786⟩,⟨⟨Z442,(R Z4017 u91 91),Z442,Z442⟩,Z1514,(R (R Z2327 u105 105) u125 125),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z691 7),(R Z4086 u56 56),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1749,Z2435,Z3333⟩,⟨⟨Z1004,(R Z4162 u56 56),Z1004,Z1004⟩,(R u6 Z1923 6),Z2621,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3938,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 (R u28 Z1376 28) 32),Z2223,Z2806⟩,⟨⟨Z484,(R Z4034 u84 84),Z484,Z484⟩,Z1547,Z2356,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u32 Z749 32),Z4114,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1794,Z2482,Z3417⟩,⟨Z1057,(R u7 Z1968 7),Z2676,Z3817⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3966,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 (R u28 Z1394 28) 32),Z2240,Z2843⟩,⟨⟨(R Z578 u92 92),Z4052,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u65 Z1670 65),Z2379,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z821 65),Z4130,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1833,(R u121 Z2519 121),Z3596⟩,⟨(R u7 Z1122 7),Z2005,Z2706,Z3866⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z3985 u91 91),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1476 u125 125),Z2266,Z2890⟩,⟨⟨(R u6 Z641 6),(R Z4069 u91 91),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1720,Z2413,Z3302⟩,⟨⟨Z889,Z4146,Z889,Z889⟩,Z1883,Z2570,Z3707⟩,⟨(R (R Z1210 u84 84) u96 96),(R u57 Z2072 57),(R Z2750 u125 125),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3925,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1275,(R Z2191 u59 59),Z2791⟩,⟨⟨Z454,Z4022,Z454,Z454⟩,Z1526,Z2332,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4102,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1763,(R Z2459 u64 64),Z3372⟩,⟨⟨Z1034,Z4166,Z1034,Z1034⟩,(R u70 Z1940 70),(R Z2641 u123 123),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3946 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u32 (R u28 Z1381 28) 32),Z2227,Z2823⟩,⟨⟨Z504,(R Z4039 u84 84),Z504,Z504⟩,Z1575,Z2360,Z3199⟩,⟨⟨Z766,Z4118,Z766,Z766⟩,Z1798,Z2487,Z3446⟩,⟨(R u70 Z1086 70),(R u7 Z1977 7),Z2684,Z3833⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3970,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1450 u61 61),Z2252,Z2847⟩,⟨⟨(R Z601 u5 5),Z4056,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u65 Z1682 65),Z2385,Z3257⟩,⟨⟨(R u65 Z832 65),Z4134,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1841,(R u121 Z2528 121),Z3632⟩,⟨(R u71 Z1139 71),(R Z2034 u56 56),(R Z2722 u61 61),Z3875⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3993,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1480 u125 125),Z2271,Z2897⟩,⟨⟨(R u6 Z653 6),(R (R Z4073 u56 56) u91 91),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1725,Z2419,(R Z3313 u96 96)⟩,⟨⟨(R Z897 u84 84),Z4150,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1890,(R Z2588 u122 122),Z3713⟩,⟨(R u57 Z1220 57),(R u57 Z2080 57),Z2758,(R Z3905 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3929,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1317 u92 92) u122 122),(R Z2196 u59 59),Z2796⟩,⟨⟨Z463,Z4026,Z463,Z463⟩,(R Z1531 u96 96),Z2339,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4106,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1775,Z2466,Z3378⟩,⟨Z1041,(R u70 Z1947 70),(R Z2646 u123 123),Z3784⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3952,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u28 Z1385 28),Z2231,Z2834⟩,⟨⟨(R Z524 u91 91),(R Z4043 u84 84),(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R Z1583 u91 91) u96 96),Z2365,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z790 u96 96),Z4122,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1811,(R u57 Z2496 57),Z3524⟩,⟨(R u70 Z1095 70),(R u71 Z1993 71),Z2694,Z3840⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3976,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1457,Z2257,Z2854⟩,⟨⟨Z616,Z4060,Z616,Z616⟩,Z1695,Z2392,(R Z3261 u125 125)⟩,⟨⟨Z840,Z4138,Z840,Z840⟩,Z1850,Z2537,Z3653⟩,⟨(R u71 Z1148 71),Z2051,Z2730,Z3879⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4001,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1490,(R Z2301 u61 61),Z2904⟩,⟨⟨(R u70 Z668 70),Z4078,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1733,Z2424,Z3317⟩,⟨⟨Z907,(R Z4154 u56 56),Z907,Z907⟩,(R Z1901 u69 69),(R Z2593 u122 122),Z3721⟩,⟨(R u57 Z1231 57),(R Z2140 u58 58),Z2771,(R Z3909 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3934,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2219 u105 105) u123 123),Z2802⟩,⟨⟨Z472,Z4030,Z472,Z472⟩,(R u32 Z1538 32),Z2343,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u71 Z732 71),Z4110,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1783,Z2473,Z3385⟩,⟨(R Z1051 u69 69),Z1952,Z2657,Z3791⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3959,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u28 Z1389 28),Z2235,Z2838⟩,⟨⟨Z554,(R Z4047 u84 84),Z554,Z554⟩,(R u32 Z1590 32),Z2371,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4126,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1825,(R u57 Z2503 57),Z3575⟩,⟨(R u70 Z1102 70),(R u71 Z2000 71),(R Z2698 u84 84),Z3860⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3981 u84 84),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1465,Z2262,Z2858⟩,⟨⟨(R Z627 u69 69),(R Z4065 u91 91),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1705,Z2409,Z3295⟩,⟨⟨Z860,Z4142,Z860,Z860⟩,(R Z1874 u5 5),(R Z2563 u58 58),Z3670⟩,⟨(R u71 Z1155 71),Z2061,Z2739,Z3883⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4011,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u32 Z1497 32),Z2317,Z2909⟩,⟨⟨(R u70 Z677 70),Z4082,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1743,Z2430,Z3321⟩,⟨⟨(R (R Z945 u84 84) u91 91),(R Z4158 u56 56),(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,(R u6 Z1914 6),(R Z2615 u59 59),Z3739⟩,⟨Z1237,Z2154,Z2782,Z3915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1876667 ok1876667)
