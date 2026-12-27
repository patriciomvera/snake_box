import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 69826438324271) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 3490139) (lf 96218610196643) (lf 96218610196643)) (lf 35738222010401) (lf 123709622395033)) (node (node (lf 117108525670547) (lf 69826438225983) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315267629) (lf 3383707) (lf 7315267629) (lf 7315267629)) (lf 47834058006599) (lf 8265136760400524181660)) (node (node (lf 120407194837147) (lf 3424531) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 109964048269376) (lf 29140480991253) (lf 29140480991253)) (lf 129207314784459) (lf 141302345474209)) (node (node (lf 53328528777241) (lf 3309881) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860085) (lf 1884262) (lf 68723570860085) (lf 68723570860085)) (lf 6107603027) (lf 66527500738633))) (node (node (node (lf 13423149193) (lf 1144045712428351662) (lf 13423149193) (lf 13423149193)) (node (lf 31338833158153) (lf 3424613) (lf 31338833158153) (lf 31338833158153)) (lf 9445602264933595480224) (lf 104576584816600607743361050)) (node (node (lf 87421443301523) (lf 141304359002337) (lf 87421443301523) (lf 87421443301523)) (node (lf 1433647) (lf 126454038577176) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 52232909938719)) (node (node (lf 4093878299) (lf 3162395) (lf 4093878299) (lf 4093878299)) (node (lf 1556646) (lf 125357748158536) (lf 1556646) (lf 1556646)) (lf 14027432139) (lf 1925315)) (node (node (lf 1008911880453079192) (lf 3506497) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 103916399665325) (lf 1531270608053633044) (lf 1117020816129425576))) (node (node (node (lf 13825851550) (lf 140754200363224) (lf 13825851550) (lf 13825851550)) (node (lf 792726454291169416) (lf 3244397) (lf 792726454291169416) (lf 792726454291169416)) (lf 1613893) (lf 51133398294605)) (node (node (lf 18143619751945) (lf 3195139) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226795) (lf 128654135607336) (lf 12819226795) (lf 12819226795)) (lf 12101532530700077006856) (lf 122610245099727)) (node (node (lf 12684861589) (lf 3227941) (lf 12684861589) (lf 12684861589)) (node (lf 11511308769138242289688) (lf 139652204838996) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 5302214727) (lf 15906676901)) (node (node (lf 1351717) (lf 3408201) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 12617996332616565440534) (lf 16040943819))) (node (node (node (lf 1220629) (lf 14020088513050138345532) (lf 1220629) (lf 1220629)) (node (lf 129204227498147) (lf 3424633) (lf 129204227498147) (lf 129204227498147)) (lf 125907571876035) (lf 123709890977997)) (node (node (lf 720660063086346376) (lf 3227913) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97318457409704) (lf 136351522422836) (lf 97318457409704) (lf 97318457409704)) (lf 8560226109437932765320) (lf 1585320401457348688)) (node (node (lf 10805829787) (lf 3457325) (lf 10805829787) (lf 10805829787)) (node (lf 105016045559979) (lf 138553095848026) (lf 105016045559979) (lf 105016045559979)) (lf 16040845519) (lf 16040927463)) (node (node (lf 125906229436579) (lf 3277139) (lf 125906229436579) (lf 125906229436579)) (lf 12953575583) (lf 119311441764553) (lf 130307900350669)))) (node (node (node (node (lf 1335443) (lf 13503584176538449985582) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 3342685) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779502624) (lf 9150593986187843240088)) (node (node (lf 117110136316053) (lf 1720444884026638398) (lf 117110136316053) (lf 117110136316053)) (node (lf 90673421238059478307651620) (lf 3506559) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687883331) (lf 1826911)) (node (node (lf 102815008776339) (lf 3277077) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 123158187999296) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053955576194228418) (lf 8302034753247350751392)) (node (node (lf 10625756950164884652056) (lf 3522875) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977629) (lf 1917034) (lf 35738221977629) (lf 35738221977629)) (lf 5839151171) (lf 13282196222757368004680))) (node (node (node (lf 147339658756124) (lf 203417839091762) (lf 147339658756124) (lf 147339658756124)) (node (lf 89464347826477860678582308) (lf 3359079) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4765294659) (lf 121510733373595)) (node (node (lf 118208171548823) (lf 141304358772929) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449485359) (lf 138548666662936) (lf 7449485359) (lf 7449485359)) (lf 1035945575865442498) (lf 69825364418591)) (node (node (lf 6241394717) (lf 3490077) (lf 6241394717) (lf 6241394717)) (node (lf 12752044182) (lf 136352864600136) (lf 12752044182) (lf 12752044182)) (lf 14027432133) (lf 59930430971973)) (node (node (lf 2885984291) (lf 3457347) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 119311307415701) (lf 1925227))) (node (node (node (lf 3422724115) (lf 8389615675) (lf 3422724115) (lf 3422724115)) (node (lf 1044931881915941000) (lf 3285391) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 46734412128323) (lf 68725718605853)) (node (node (lf 10330428900450345598996) (lf 3260675) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040583343) (lf 139649252048936) (lf 16040583343) (lf 16040583343)) (lf 128107132035271) (lf 140202699612319)) (node (node (lf 1302559) (lf 3227943) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 126458199326806) (lf 34638710399003) (lf 34638710399003)) (lf 7449731143) (lf 128108474179749)) (node (node (lf 29140078338083) (lf 3162443) (lf 29140078338083) (lf 29140078338083)) (lf 35738356244511) (lf 12617996332616565440534) (lf 1941613))) (node (node (node (lf 46731190509587) (lf 141304224653501) (lf 46731190509587) (lf 46731190509587)) (node (lf 129205167022243) (lf 3539321) (lf 129205167022243) (lf 129205167022243)) (lf 125907840344261) (lf 139103053766869)) (node (node (lf 972865490711134344) (lf 3195149) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3959857203) (lf 109963645616186) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 1585320401323032608)) (node (node (lf 10671579287) (lf 3260721) (lf 10671579287) (lf 10671579287)) (node (lf 104466222637226) (lf 128657893703776) (lf 104466222637226) (lf 104466222637226)) (lf 53331750412361) (lf 131407277777063)) (node (node (lf 125906229502117) (lf 3473749) (lf 125906229502117) (lf 125906229502117)) (lf 12819325103) (lf 136904298930391) (lf 139104127590573)))) (node (node (node (node (lf 1122313) (lf 140203773485263) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 3342687) (lf 15503581351) (lf 15503581351)) (lf 141300197744829) (lf 52233044189259)) (node (node (lf 954862087519248530) (lf 141304358756543) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 15906218155) (lf 102264782405656) (lf 15906218155) (lf 15906218155)) (lf 113812943986883) (lf 53332690034719)) (node (node (lf 837756402579759250) (lf 3227927) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 1572928) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241755211) (lf 9445746396616225063072)) (node (node (lf 123708011454623) (lf 3162431) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570810925) (lf 2031736) (lf 68723570810925) (lf 68723570810925)) (lf 102157552558725185994768402) (lf 136904835915977))) (node (node (node (lf 13691617436) (lf 25233924152) (lf 13691617436) (lf 13691617436)) (node (lf 97318121824421) (lf 3506535) (lf 97318121824421) (lf 97318121824421)) (lf 5570617411) (lf 999920078253801626)) (node (node (lf 14429642899) (lf 141303956119745) (lf 14429642899) (lf 14429642899)) (node (lf 4228243495) (lf 105564391079976) (lf 4228243495) (lf 4228243495)) (lf 57729796874311) (lf 123710025195727)) (node (node (lf 85837127663781805736280084) (lf 3211553) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339638497305) (lf 119860995244116) (lf 31339638497305) (lf 31339638497305)) (lf 15906480325) (lf 1603340847951945796)) (node (node (lf 3422904355) (lf 3227973) (lf 3422904355) (lf 3422904355)) (lf 139101174472877) (lf 118761551593620) (lf 13355992209000642732106))) (node (node (node (lf 5570224147) (lf 8255266907) (lf 5570224147) (lf 5570224147)) (node (lf 58827831894059) (lf 3391859) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 68725987057741)) (node (node (lf 88520954929301) (lf 3416479) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416622121) (lf 116560312827956) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035269) (lf 8265145767599913156766)) (node (node (lf 6375612447) (lf 3424553) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115739) (lf 138552827412566) (lf 34638576115739) (lf 34638576115739)) (lf 14027448519) (lf 61029942616135)) (node (node (lf 55528894308389) (lf 3293515) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 122609976533143) (lf 68726792478797))) (node (node (node (lf 46732801155093) (lf 140754468831420) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944579064422562) (lf 3375485) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1026932878649893058) (lf 123709890928845)) (node (node (lf 50029725442067) (lf 3326221) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959840787) (lf 123157785346106) (lf 3959840787) (lf 3959840787)) (lf 58829979607107) (lf 123710025179297)) (node (node (lf 14966579351) (lf 3375413) (lf 14966579351) (lf 14966579351)) (node (lf 104466155389082) (lf 139653010145376) (lf 104466155389082) (lf 104466155389082)) (lf 114912858317001) (lf 1071984270166769830)) (node (node (lf 1026919682631049378) (lf 3408215) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200551866527) (lf 136903762043033) (lf 1135037413930401964)))) (node (node (node (node (lf 145140367032329) (lf 1144045712696983758) (lf 145140367032329) (lf 145140367032329)) (node (lf 31338833174565) (lf 3490145) (lf 31338833174565) (lf 31338833174565)) (lf 141300197728417) (lf 104576584825608357357961290)) (node (node (lf 47830836387863) (lf 140754602934462) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992677) (lf 117657945423896) (lf 12684992677) (lf 12684992677)) (lf 127007486189767) (lf 69825498701903)) (node (node (lf 981886983952621714) (lf 3408153) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12148048020) (lf 116561655005256) (lf 12148048020) (lf 12148048020)) (lf 7315529805) (lf 1876131)) (node (node (lf 123708011454617) (lf 3375425) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187765) (lf 139654620758136) (lf 106115557187765) (lf 106115557187765)) (lf 46734814781461) (lf 136904835899561))) (node (node (node (lf 148439304618014) (lf 140754200363224) (lf 148439304618014) (lf 148439304618014)) (node (lf 128104447402121) (lf 3441003) (lf 128104447402121) (lf 128104447402121)) (lf 1614019) (lf 53332555817045)) (node (node (lf 18143619768341) (lf 1157564758855778496) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702695) (lf 119858042454056) (lf 11879702695) (lf 11879702695)) (lf 12101532530700077023300) (lf 140202833862871)) (node (node (lf 14832345243) (lf 3391779) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023593) (lf 128657088397396) (lf 66524816023593) (lf 66524816023593)) (lf 5436465227) (lf 15906709733)) (node (node (lf 1351843) (lf 3211591) (lf 1351843) (lf 1351843)) (lf 7084401006900703232156) (lf 52232641470535) (lf 131407546245323))) (node (node (node (lf 10134659219) (lf 2072701) (lf 10134659219) (lf 10134659219)) (node (lf 96218878664867) (lf 3539315) (lf 96218878664867) (lf 96218878664867)) (lf 11953940561512800755778) (lf 105180088500219139439820828)) (node (node (lf 119307280507017) (lf 3547567) (lf 119307280507017) (lf 119307280507017)) (node (lf 97318524526761) (lf 125356405981236) (lf 97318524526761) (lf 97318524526761)) (lf 128107668971721) (lf 9371950412022486253726)) (node (node (lf 4228112407) (lf 3162411) (lf 4228112407) (lf 4228112407)) (node (lf 94905178124558541550665754) (lf 126458467762266) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14966972619) (lf 13208364209916567142438)) (node (node (lf 95119098552483) (lf 3211601) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 118761685827734) (lf 13429720636300764741676))) (node (node (node (lf 10182981059645553156114) (lf 2089087) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4094009387) (lf 3473789) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 139103322218653)) (node (node (lf 50031738707987) (lf 3260687) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579237) (lf 1523770) (lf 31339638579237) (lf 31339638579237)) (lf 120410416455883) (lf 123709890961617)) (node (node (lf 35736342749209) (lf 3506485) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026781) (lf 136354743648356) (lf 35738222026781) (lf 35738222026781)) (lf 114912791199944) (lf 57731273498665)) (node (node (lf 56628003282983) (lf 3539287) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 136903762026697) (lf 69826438324327))))) (node (node (node (node (node (lf 548883) (lf 69826438291535) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 3178845) (lf 11342766243) (lf 11342766243)) (lf 35738221944865) (lf 136904298930329)) (node (node (lf 117110136283283) (lf 1720444884832075870) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009381) (lf 3408255) (lf 4094009381) (lf 4094009381)) (lf 56630151028807) (lf 9298167940976811344028)) (node (node (lf 102814874558611) (lf 3178773) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286613) (lf 116561118134336) (lf 33538930286613) (lf 33538930286613)) (lf 120410416439491) (lf 141302345441489)) (node (node (lf 53330676293661) (lf 3359035) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860077) (lf 136354877866086) (lf 68723570860077) (lf 68723570860077)) (lf 5704933443) (lf 66527500738601))) (node (node (node (lf 368669) (lf 1007699) (lf 368669) (lf 368669)) (node (lf 57728185999397) (lf 3457381) (lf 57728185999397) (lf 57728185999397)) (lf 1153027620231053472) (lf 104576584825607806998102042)) (node (node (lf 10268893331) (lf 141304359002305) (lf 10268893331) (lf 10268893331)) (node (lf 3288719403) (lf 128653061865496) (lf 3288719403) (lf 3288719403)) (lf 963883583378350274) (lf 69825364451407)) (node (node (lf 6241361947) (lf 3195163) (lf 6241361947) (lf 6241361947)) (node (lf 1556630) (lf 126457259802696) (lf 1556630) (lf 1556630)) (lf 13758980293) (lf 1925283)) (node (node (lf 1008911880453062808) (lf 3522881) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 103916399665309) (lf 1531274456545656852) (lf 1049465172316979368))) (node (node (node (lf 1204243) (lf 8523849851) (lf 1204243) (lf 1204243)) (node (lf 1044931881915957412) (lf 3309933) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 42336097181763) (lf 68725718605909)) (node (node (lf 31338296188949) (lf 3219847) (lf 31338296188949) (lf 31338296188949)) (node (lf 16040452267) (lf 1376296) (lf 16040452267) (lf 16040452267)) (lf 114912455614661) (lf 140202699612375)) (node (node (lf 14832345237) (lf 3309861) (lf 14832345237) (lf 14832345237)) (node (lf 1531963) (lf 119861129461846) (lf 1531963) (lf 1531963)) (lf 6375989323) (lf 15369543845)) (node (node (lf 24741763391523) (lf 3424585) (lf 24741763391523) (lf 24741763391523)) (lf 9298023808193998979228) (lf 1540282755446358038) (lf 16040943787))) (node (node (node (lf 15944596496403) (lf 14020088513050138345532) (lf 15944596496403) (lf 15944596496403)) (node (lf 129205167038635) (lf 3449251) (lf 129205167038635) (lf 129205167038635)) (lf 117111747289283) (lf 139103322218715)) (node (node (lf 7969714099905612644488) (lf 3293449) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105564995961004) (lf 138550545711156) (lf 105564995961004) (lf 105564995961004)) (lf 8560262138234951729288) (lf 12986944728738600452128)) (node (node (lf 10805829783) (lf 3178801) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559963) (lf 139652607492186) (lf 105016045559963) (lf 105016045559963)) (lf 8781650092566125297862) (lf 15638257863)) (node (node (lf 99517413531813) (lf 3375445) (lf 99517413531813) (lf 99517413531813)) (lf 17114341567) (lf 136903762043093) (lf 139104127639757)))) (node (node (node (node (lf 1597587) (lf 13503584176538181550126) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 3162463) (lf 15503532199) (lf 15503532199)) (lf 11806208975238511067168) (lf 9150593986187843141784)) (node (node (lf 117110136348821) (lf 14093884496544365527102) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686315) (lf 3539327) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 53332690034775)) (node (node (lf 120407194820755) (lf 3293461) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782356) (lf 125357211287616) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1679437) (lf 9445746397716005191840)) (node (node (lf 10625756967207516225564) (lf 3178813) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311925) (lf 136355146301546) (lf 68723839311925) (lf 68723839311925)) (lf 5839151123) (lf 13282196222757233557544))) (node (node (node (lf 1417373) (lf 2039929) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 3408231) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033730115) (lf 122610245001371)) (node (node (lf 14429659287) (lf 141304224751841) (lf 14429659287) (lf 14429659287)) (node (lf 3154468903) (lf 139648178307096) (lf 3154468903) (lf 3154468903)) (lf 1646665) (lf 105784551419033653416149022)) (node (node (lf 4093878293) (lf 3408159) (lf 4093878293) (lf 4093878293)) (node (lf 35737953542185) (lf 138551887888456) (lf 35737953542185) (lf 35737953542185)) (lf 14832771277) (lf 59930430971941)) (node (node (lf 3422855203) (lf 3490115) (lf 3422855203) (lf 3422855203)) (lf 106115557138605) (lf 121510330671253) (lf 61030211084363))) (node (node (node (lf 5570207763) (lf 8523833451) (lf 5570207763) (lf 5570207763)) (node (lf 1400875) (lf 3309935) (lf 1400875) (lf 1400875)) (lf 55530505150531) (lf 53332555767885)) (node (node (lf 10330428896601853558792) (lf 3293443) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8781505959783715651750) (lf 102266661453876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906183) (lf 140202699579599)) (node (node (lf 2214846491) (lf 3309863) (lf 2214846491) (lf 2214846491)) (node (lf 33539064487963) (lf 128657222615126) (lf 33539064487963) (lf 33539064487963)) (lf 7449862223) (lf 130307497435301)) (node (node (lf 55528894275619) (lf 3195211) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956091) (lf 122610110881991) (lf 68726792478821))) (node (node (node (lf 46732801122323) (lf 141304224522429) (lf 46732801122323) (lf 46732801122323)) (node (lf 837765199746654370) (lf 3187075) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 121510733455517)) (node (node (lf 972865490711117960) (lf 3244301) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3557187619) (lf 116560715481146) (lf 3557187619) (lf 3557187619)) (lf 58829040083011) (lf 123710025212121)) (node (node (lf 12819095707) (lf 3309873) (lf 12819095707) (lf 12819095707)) (node (lf 104466222637210) (lf 1835104) (lf 104466222637210) (lf 104466222637210)) (lf 53331750395977) (lf 16040911015)) (node (node (lf 810742502202319010) (lf 3490133) (lf 810742502202319010) (lf 810742502202319010)) (lf 12819325087) (lf 123709622509721) (lf 1135037413930598604)))) (node (node (node (node (lf 40134926082057) (lf 140203773485231) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583082487970) (lf 3375457) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 141300197744817) (lf 52233044189211)) (node (node (lf 954862087519273109) (lf 140203773386943) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879686309) (lf 105563317338136) (lf 11879686309) (lf 11879686309)) (lf 118210990497987) (lf 53332690001999)) (node (node (lf 981871590655615122) (lf 3277079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 136352327729216) (lf 103915996881045) (lf 103915996881045)) (lf 7315497035) (lf 1892581)) (node (node (lf 106113677893785) (lf 3277119) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570810909) (lf 2064508) (lf 68723570810909) (lf 68723570810909)) (lf 1744981) (lf 136904835915945))) (node (node (node (lf 385055) (lf 206716307046456) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 3309929) (lf 92919941079177) (lf 92919941079177)) (lf 11880072519325024026691) (lf 120960977551514)) (node (node (lf 14429708439) (lf 1157564759124410592) (lf 14429708439) (lf 14429708439)) (node (lf 7449468967) (lf 109962437656616) (lf 7449468967) (lf 7449468967)) (lf 44535120453641) (lf 140202833862875)) (node (node (lf 10805813403) (lf 3277089) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119913) (lf 123159530176596) (lf 66524279119913) (lf 66524279119913)) (lf 15906611405) (lf 1603340847951945764)) (node (node (lf 10699336765825203077155) (lf 3293509) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 139101174472861) (lf 120960574849172) (lf 13355992209000642732074))) (node (node (node (lf 3422773267) (lf 8255266875) (lf 3422773267) (lf 3422773267)) (node (lf 58827831861283) (lf 3424627) (lf 58827831861283) (lf 58827831861283)) (lf 55531042054213) (lf 68725987057693)) (node (node (lf 84122774184073) (lf 3449251) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416605737) (lf 117659824472116) (lf 35737416605737) (lf 35737416605737)) (lf 128107668906181) (lf 9371954918371161194654)) (node (node (lf 2080595991) (lf 3457321) (lf 2080595991) (lf 2080595991)) (node (lf 32439015923739) (lf 139652339056726) (lf 32439015923739) (lf 32439015923739)) (lf 14966989007) (lf 61029808136231)) (node (node (lf 55528894341157) (lf 3342667) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 122060287959238) (lf 68726792478765))) (node (node (node (lf 46732801187861) (lf 140754468700348) (lf 46732801187861) (lf 46732801187861)) (node (lf 1417261) (lf 3391869) (lf 1417261) (lf 1417261)) (lf 1026937276696404162) (lf 139103322218709)) (node (node (lf 50031738724379) (lf 3162383) (lf 50031738724379) (lf 50031738724379)) (node (lf 11289668610479358230546) (lf 125356808634426) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 12175256455500821782594) (lf 141302345490641)) (node (node (lf 14966841503) (lf 3391797) (lf 14966841503) (lf 14966841503)) (node (lf 1548349) (lf 126459138850916) (lf 1548349) (lf 1548349)) (lf 123709085573325) (lf 1908841)) (node (node (lf 1368103) (lf 3424599) (lf 1368103) (lf 1368103)) (lf 17114325167) (lf 123709622493385) (lf 9298226494919463764140)))) (node (node (node (node (lf 110512261243017) (lf 1144045712696983726) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727649128487) (lf 3514795) (lf 57727649128487) (lf 57727649128487)) (lf 869299194305052832) (lf 104575551798932480008470554)) (node (node (lf 47830836371475) (lf 1153061708313116862) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906218149) (lf 119856968712216) (lf 15906218149) (lf 15906218149)) (lf 127008023060679) (lf 69825498701855)) (node (node (lf 1286173) (lf 3424537) (lf 1286173) (lf 1286173)) (node (lf 103366241058964) (lf 117661166649416) (lf 103366241058964) (lf 103366241058964)) (lf 6241755205) (lf 1925351)) (node (node (lf 864779649745649816) (lf 3408193) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557187757) (lf 139654889193596) (lf 106115557187757) (lf 106115557187757)) (lf 51132995510293) (lf 128108474212521))) (node (node (node (lf 1433759) (lf 17181909224) (lf 1433759) (lf 1433759)) (node (lf 128104984289445) (lf 3457387) (lf 128104984289445) (lf 128104984289445)) (lf 13624729795) (lf 53332555817037)) (node (node (lf 13745439023113) (lf 1157563659344150720) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819243183) (lf 123156577386536) (lf 12819243183) (lf 12819243183)) (lf 12101424440460528091144) (lf 123710025162911)) (node (node (lf 10805813397) (lf 3457315) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023577) (lf 1736788) (lf 66524816023577) (lf 66524816023577)) (lf 5436465223) (lf 15638241477)) (node (node (lf 11476983971) (lf 3227975) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 47834326425623) (lf 15906726091))) (node (node (node (lf 10403094675) (lf 1711436586065690716) (lf 10403094675) (lf 10403094675)) (node (lf 102816082665643) (lf 3252619) (lf 102816082665643) (lf 102816082665643)) (lf 11953940565911115702338) (lf 105181121531399715726917660)) (node (node (lf 88520954912905) (lf 3383707) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783085) (lf 126455917625396) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013001) (lf 1843297)) (node (node (lf 6375596055) (lf 3195179) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124558541550600218) (lf 128657491050586) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040714443) (lf 1612345848116068390)) (node (node (lf 99517145063587) (lf 3342673) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 999917878962077846) (lf 13429788191944845393964))) (node (node (node (lf 99516071190675) (lf 69827243663455) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234859) (lf 3506557) (lf 7315234859) (lf 7315234859)) (lf 43435608825923) (lf 139103053717709)) (node (node (lf 10404224882845128286226) (lf 3293455) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638579221) (lf 136351925076026) (lf 31339638579221) (lf 31339638579221)) (lf 129206509478091) (lf 141302345474265)) (node (node (lf 53328528793625) (lf 3522869) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311931) (lf 138553766936676) (lf 68723839311931) (lf 68723839311931)) (lf 123159329751244) (lf 66527500755017)) (node (node (lf 56628003266595) (lf 3359067) (lf 56628003266595) (lf 56628003266595)) (lf 35738356260921) (lf 119311307448473) (lf 61030076833871))))) (node (node (node (node (node (lf 548899) (lf 69826438291503) (lf 548899) (lf 548899)) (node (lf 127004935774371) (lf 3195229) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779568176) (lf 136903761928345)) (node (node (lf 99516339658901) (lf 1720444884832075838) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 3441023) (lf 7315234853) (lf 7315234853)) (lf 56630687899719) (lf 9298167940976811278492)) (node (node (lf 120407060603027) (lf 3195157) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638464533) (lf 117660629778496) (lf 31339638464533) (lf 31339638464533)) (lf 129207314800843) (lf 141302345441441)) (node (node (lf 53330676293657) (lf 3391803) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860061) (lf 138553901154406) (lf 68723570860061) (lf 68723570860061)) (lf 5704933395) (lf 57731139051561))) (node (node (node (lf 630813) (lf 1007667) (lf 630813) (lf 630813)) (node (lf 57727112224777) (lf 3506533) (lf 57727112224777) (lf 57727112224777)) (lf 1153027620096835744) (lf 122610379350219)) (node (node (lf 118207768879251) (lf 141304358969569) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719399) (lf 1245208) (lf 3288719399) (lf 3288719399)) (lf 1035941177416278210) (lf 69825364451359)) (node (node (lf 2214830101) (lf 3244315) (lf 2214830101) (lf 2214830101)) (node (lf 1360022) (lf 128656283091016) (lf 1360022) (lf 1360022)) (lf 14832738507) (lf 1053968771944300706)) (node (node (lf 1335331) (lf 3547567) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 121510599237829) (lf 1117020816129196200))) (node (node (node (lf 1543675923) (lf 8389615723) (lf 1543675923) (lf 1543675923)) (node (lf 1044928033423917192) (lf 3342701) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 46734143692867) (lf 51133398294557)) (node (node (lf 84626873552489231146975240) (lf 3227907) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819226791) (lf 136350717116456) (lf 12819226791) (lf 12819226791)) (lf 119310502125765) (lf 122610245099679)) (node (node (lf 14832607389) (lf 3162407) (lf 14832607389) (lf 14832607389)) (node (lf 34638710399027) (lf 123159664394326) (lf 34638710399027) (lf 34638710399027)) (lf 7449731147) (lf 130307766132933)) (node (node (lf 29139809902627) (lf 3457353) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 1540278906820018198) (lf 15772246187))) (node (node (node (lf 29138736029715) (lf 1711436585126035516) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816082649251) (lf 3473785) (lf 102816082649251) (lf 102816082649251)) (lf 125908377182403) (lf 123709890977949)) (node (node (lf 972865490711134356) (lf 3326217) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105564995961000) (lf 139650057355316) (lf 105564995961000) (lf 105564995961000)) (lf 8560262142083443769480) (lf 1585320401457348640)) (node (node (lf 12819112095) (lf 3211569) (lf 12819112095) (lf 12819112095)) (node (lf 103916399583387) (lf 125359358771296) (lf 103916399583387) (lf 103916399583387)) (lf 1712209) (lf 15638257831)) (node (node (lf 125905692598437) (lf 3391829) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117039) (lf 119311441764505) (lf 139104127639725)))) (node (node (node (node (lf 1597603) (lf 140203773485287) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 3277151) (lf 11745419427) (lf 11745419427)) (lf 11806208974138999439392) (lf 9150593986187708924056)) (node (node (lf 810733705035423890) (lf 141304358887647) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11611234469) (lf 92369177608216) (lf 11611234469) (lf 11611234469)) (lf 12027664488512367419458) (lf 53332690034767)) (node (node (lf 120409073901723) (lf 3162391) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 126456722931776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448843) (lf 9445746397716005126304)) (node (node (lf 106113677910169) (lf 3277117) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311917) (lf 138554169589866) (lf 68723839311917) (lf 68723839311917)) (lf 6107586627) (lf 136904835916005))) (node (node (node (lf 1679517) (lf 25233924200) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 3424615) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5570601027) (lf 122060556427466)) (node (node (lf 10671546515) (lf 141304224751809) (lf 10671546515) (lf 10671546515)) (node (lf 4228243499) (lf 98967321215016) (lf 4228243499) (lf 4228243499)) (lf 44535120453701) (lf 105785658228184424664121374)) (node (node (lf 6241361941) (lf 3522847) (lf 6241361941) (lf 6241361941)) (node (lf 35737953542169) (lf 139651399532616) (lf 35737953542169) (lf 35737953542169)) (lf 15906513101) (lf 57731139018789)) (node (node (lf 2886000675) (lf 3178821) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 120960776315076) (lf 61030211084331))) (node (node (node (lf 1812127763) (lf 8523833435) (lf 1812127763) (lf 1812127763)) (node (lf 58826892337187) (lf 3482023) (lf 58826892337187) (lf 58826892337187)) (lf 55531042021443) (lf 68725987057749)) (node (node (lf 10330428900450345598984) (lf 3326211) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1450033) (lf 105565196386356) (lf 1450033) (lf 1450033)) (lf 119310502125705) (lf 140202699579551)) (node (node (lf 2214846487) (lf 3375401) (lf 2214846487) (lf 2214846487)) (node (lf 33539064422427) (lf 1753174) (lf 33539064422427) (lf 33539064422427)) (lf 100949364644900102929465414) (lf 1062977070777794724)) (node (node (lf 29140078370853) (lf 3244363) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956079) (lf 122610110881943) (lf 59930565189709))) (node (node (node (lf 29139004497941) (lf 139104127525053) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053937981860438178) (lf 3219847) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 139103053766861)) (node (node (lf 1269787) (lf 3260685) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 117660227125306) (lf 3557187603) (lf 3557187603)) (lf 58829979623499) (lf 141302345490653)) (node (node (lf 14966579355) (lf 3277107) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844155546) (lf 136354475212896) (lf 855787295844155546) (lf 855787295844155546)) (lf 1513254010252525640) (lf 15503777959)) (node (node (lf 1026915284316102818) (lf 3539285) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 17114325179) (lf 136903762043081) (lf 1135037413930598572)))) (node (node (node (node (lf 145138219417609) (lf 140203773452495) (lf 145138219417609) (lf 145138219417609)) (node (lf 1384489) (lf 3408225) (lf 1384489) (lf 1384489)) (lf 141300197744801) (lf 51133398278171)) (node (node (lf 1237015) (lf 140754603065566) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 109961363914776) (lf 12685025453) (lf 12685025453)) (lf 127007083520195) (lf 69825498701911)) (node (node (lf 981886983952629915) (lf 3326231) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12617949348) (lf 138551351017536) (lf 12617949348) (lf 12617949348)) (lf 5436448837) (lf 1925349)) (node (node (lf 123705863938201) (lf 3309887) (lf 123705863938201) (lf 123705863938201)) (node (lf 95507501207548606221221916) (lf 2080894) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 51132995625029) (lf 128108608430249))) (node (node (node (lf 647199) (lf 206716307046456) (lf 647199) (lf 647199)) (node (lf 128104447402149) (lf 3359083) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 122060489179290)) (node (node (lf 963857191877664914) (lf 1157564759124410560) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 7449600047) (lf 116559507521576) (lf 7449600047) (lf 7449600047)) (lf 57729796874309) (lf 123710025195679)) (node (node (lf 10537361557) (lf 3293473) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119897) (lf 125358553464916) (lf 66524279119897) (lf 66524279119897)) (lf 8707854109071898132676) (lf 1603338648727093284)) (node (node (lf 11208532131) (lf 3342661) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 990910679573102740) (lf 13355992207901063725098))) (node (node (node (lf 5570256915) (lf 8255135803) (lf 5570256915) (lf 5570256915)) (node (lf 10994520702001000833058) (lf 3473779) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042086981) (lf 68725718556749)) (node (node (lf 119307280507029) (lf 3482023) (lf 119307280507029) (lf 119307280507029)) (node (lf 1369121227842879528) (lf 119858847760436) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 119310502109321) (lf 9371954918371161129118)) (node (node (lf 4228112411) (lf 3506473) (lf 4228112411) (lf 4228112411)) (node (lf 94902964506261946789871642) (lf 123159932829786) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16040730831) (lf 1612349146718330950)) (node (node (lf 10773132750418941878306) (lf 3457359) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 11732417495893935505438) (lf 999917878962077846) (lf 68726792429645))) (node (node (node (lf 10182836931263069331474) (lf 139104060407996) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288703019) (lf 3416479) (lf 3288703019) (lf 3288703019)) (lf 1026937276964839618) (lf 123709890928797)) (node (node (lf 50029859659795) (lf 3211535) (lf 50029859659795) (lf 50029859659795)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (lf 12175328513094859710530) (lf 123710025113761)) (node (node (lf 8191210140627843104918) (lf 3424565) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026805) (lf 128658162139236) (lf 35738222026805) (lf 35738222026805)) (lf 123709085573321) (lf 66527500755045)) (node (node (lf 25841275035683) (lf 3473751) (lf 25841275035683) (lf 25841275035683)) (lf 17114325151) (lf 136904298930389) (lf 1135037413527748780)))) (node (node (node (node (lf 11275534473) (lf 1076488969238724782) (lf 11275534473) (lf 11275534473)) (node (lf 26940786647049) (lf 3375461) (lf 26940786647049) (lf 26940786647049)) (lf 1153027620231151792) (lf 104576584825608357357961242)) (node (node (lf 1252017190694215698) (lf 140203706269886) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 15906349229) (lf 123155503644696) (lf 15906349229) (lf 15906349229)) (lf 118211393151171) (lf 52232909938767)) (node (node (lf 2214830107) (lf 3490073) (lf 2214830107) (lf 2214830107)) (node (lf 103366241058964) (lf 119860189937736) (lf 103366241058964) (lf 103366241058964)) (lf 7315497029) (lf 1892547)) (node (node (lf 1008894837821505688) (lf 3440961) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557187741) (lf 1531274456545771588) (lf 136904835670185))) (node (node (node (lf 1695903) (lf 17181909208) (lf 1695903) (lf 1695903)) (node (lf 128104447385737) (lf 3178861) (lf 128104447385737) (lf 128104447385737)) (lf 1630403) (lf 68725987057755)) (node (node (lf 18143619768329) (lf 3162371) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040468655) (lf 125355600674856) (lf 16040468655) (lf 16040468655)) (lf 12101532526851584983048) (lf 140202833862863)) (node (node (lf 12684894365) (lf 3522851) (lf 12684894365) (lf 12684894365)) (node (lf 66524279021593) (lf 136353669906516) (lf 66524279021593) (lf 66524279021593)) (lf 6376005711) (lf 15638241445)) (node (node (lf 1368227) (lf 3342663) (lf 1368227) (lf 1368227)) (lf 9298023808194401697948) (lf 52232641372183) (lf 15906726059))) (node (node (node (lf 10403111059) (lf 1711436586065690684) (lf 10403111059) (lf 10403111059)) (node (lf 129204361732267) (lf 3375481) (lf 129204361732267) (lf 129204361732267)) (lf 112713432342723) (lf 105181121517887267174711324)) (node (node (lf 119307817394325) (lf 3178761) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751783081) (lf 128654940913716) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769540) (lf 53332690051105)) (node (node (lf 6375858207) (lf 3244331) (lf 6375858207) (lf 6375858207)) (node (lf 94905178115550791936065562) (lf 1785946) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14966972615) (lf 13208364209916567142438)) (node (node (lf 125905424130211) (lf 3162451) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117051) (lf 122060220711062) (lf 13429788191944442740780))) (node (node (node (lf 117108257235091) (lf 69827243663423) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703013) (lf 3539325) (lf 3288703013) (lf 3288703013)) (lf 47833655337027) (lf 139103053717661)) (node (node (lf 10404368998033204142098) (lf 3326223) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834789) (lf 138550948364346) (lf 33538661834789) (lf 33538661834789)) (lf 120410282221763) (lf 123709890961569)) (node (node (lf 53330676293663) (lf 3178809) (lf 53330676293663) (lf 53330676293663)) (node (lf 33539064504365) (lf 139653278580836) (lf 33539064504365) (lf 33539064504365)) (lf 123159329734856) (lf 66527500754985)) (node (node (lf 1324083581899038754) (lf 3391835) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356260897) (lf 136903762026649) (lf 61030076833839))))) (node (node (node (node (node (lf 141841429446674) (lf 13503516619794991923246) (lf 141841429446674) (lf 141841429446674)) (node (lf 11745435815) (lf 3277149) (lf 11745435815) (lf 11745435815)) (lf 11806208975238779568160) (lf 8265118743802991411352)) (node (node (lf 117108525703317) (lf 1720444884831944766) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315365933) (lf 3473791) (lf 7315365933) (lf 7315365933)) (lf 56630151012419) (lf 9298167940976408625308)) (node (node (lf 120409073885339) (lf 3227925) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661720085) (lf 119859653066816) (lf 33538661720085) (lf 33538661720085)) (lf 129207314768067) (lf 9445746397716005191888)) (node (node (lf 10625612834976808796184) (lf 3440955) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977645) (lf 139653412798566) (lf 35738221977645) (lf 35738221977645)) (lf 6107619411) (lf 66527500509225))) (node (node (node (lf 630829) (lf 679987) (lf 630829) (lf 630829)) (node (lf 89462576903014139050622984) (lf 3539301) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1597507) (lf 122610379350171)) (node (node (lf 10671562903) (lf 141304358969537) (lf 10671562903) (lf 10671562903)) (node (lf 4228259887) (lf 136349643374616) (lf 4228259887) (lf 4228259887)) (lf 1035945575462789314) (lf 69825364418639)) (node (node (lf 4093911069) (lf 3277083) (lf 4093911069) (lf 4093911069)) (node (lf 12752044182) (lf 1638472) (lf 12752044182) (lf 12752044182)) (lf 15906480331) (lf 1876069)) (node (node (lf 2617548835) (lf 3391811) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 121510599237781) (lf 1117020815994978472))) (node (node (node (lf 1812111379) (lf 8389615707) (lf 1812111379) (lf 1812111379)) (node (lf 1044931881915957384) (lf 3244399) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 55530236715075) (lf 68725718605901)) (node (node (lf 10330320810210796666888) (lf 3252619) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16040452263) (lf 138549740404776) (lf 16040452263) (lf 16040452263)) (lf 128106595147973) (lf 140202699612367)) (node (node (lf 8117414157133615939732) (lf 3211559) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638710399019) (lf 125358687682646) (lf 34638710399019) (lf 34638710399019)) (lf 6375989319) (lf 130307766132901)) (node (node (lf 55528088969251) (lf 3490121) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244527) (lf 1540282755446259734) (lf 1071986469458493610))) (node (node (node (lf 46730922074131) (lf 141304224653533) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167055019) (lf 3506553) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 121510733455565)) (node (node (lf 972861642219094152) (lf 3178765) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105564995944616) (lf 105565599039546) (lf 105564995944616) (lf 105564995944616)) (lf 8560262142083443753096) (lf 1585320401457250336)) (node (node (lf 14966595743) (lf 3244337) (lf 14966595743) (lf 14966595743)) (node (lf 105015911211163) (lf 126458870415456) (lf 105015911211163) (lf 105015911211163)) (lf 53331750412365) (lf 131407277777095)) (node (node (lf 125906229469349) (lf 3424597) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117023) (lf 123709622509769) (lf 139104127590605)))) (node (node (node (node (lf 13020446866) (lf 131407411994831) (lf 13020446866) (lf 13020446866)) (node (lf 15503515811) (lf 3318163) (lf 15503515811) (lf 15503515811)) (lf 106115691421857) (lf 1794139)) (node (node (lf 954848893111279762) (lf 141304358887615) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12684992683) (lf 98966247473176) (lf 12684992683) (lf 12684992683)) (lf 12027736546106405347394) (lf 69825498701915)) (node (node (lf 120409073868947) (lf 3211543) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464594523139899412) (lf 128655746220096) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5167996997) (lf 9445746397715736690848)) (node (node (lf 123705863954585) (lf 3309885) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311901) (lf 139653681234026) (lf 68723839311901) (lf 68723839311901)) (lf 6107586579) (lf 128108608659625))) (node (node (node (lf 1679533) (lf 206716307046456) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 3457383) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5033746499) (lf 122060556427418)) (node (node (lf 118208171532435) (lf 141304224555201) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449468971) (lf 102265856147496) (lf 7449468971) (lf 7449468971)) (lf 40136939708425) (lf 123710025195735)) (node (node (lf 6241624093) (lf 3178785) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023605) (lf 117661971955796) (lf 66524816023605) (lf 66524816023605)) (lf 14832738501) (lf 59930162274341)) (node (node (lf 3422871587) (lf 3195205) (lf 3422871587) (lf 3422871587)) (lf 139101174472885) (lf 120960776315028) (lf 59930564976683))) (node (node (node (lf 3422740499) (lf 8523833403) (lf 3422740499) (lf 3422740499)) (node (lf 58827831877675) (lf 3359091) (lf 58827831877675) (lf 58827831877675)) (lf 46734412161093) (lf 53332555767837)) (node (node (lf 10330428900450345582600) (lf 3350935) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 26941189365801) (lf 109963242962996) (lf 26941189365801) (lf 26941189365801)) (lf 128106595147913) (lf 9371954918371161194702)) (node (node (lf 4228128799) (lf 3408169) (lf 4228128799) (lf 4228128799)) (node (lf 34638576115755) (lf 136353804124246) (lf 34638576115755) (lf 34638576115755)) (lf 14027448523) (lf 1892455)) (node (node (lf 55528357437477) (lf 3260747) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956063) (lf 119311441649815) (lf 59930565189677))) (node (node (node (lf 46731190542357) (lf 140754468831452) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944578930204834) (lf 3277179) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 954875284611965122) (lf 139103053766813)) (node (node (lf 32437539397651) (lf 3293453) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840803) (lf 119859250413626) (lf 3959840803) (lf 3959840803)) (lf 58829979639883) (lf 141302345490649)) (node (node (lf 12819095703) (lf 3309875) (lf 12819095703) (lf 12819095703)) (node (lf 103366643761306) (lf 138553498501216) (lf 103366643761306) (lf 103366643761306)) (lf 1513262256791076940) (lf 131407143297191)) (node (node (lf 1026919682362613922) (lf 3359063) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 140200551866543) (lf 119311441666201) (lf 1067481769849749676)))) (node (node (node (node (lf 145140366901257) (lf 140203773452463) (lf 145140366901257) (lf 145140366901257)) (node (lf 26940786663461) (lf 3440993) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728433) (lf 52232909905947)) (node (node (lf 47830433718291) (lf 140754603065534) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906250925) (lf 116558433779736) (lf 15906250925) (lf 15906250925)) (lf 118211393167559) (lf 53332690001951)) (node (node (lf 981886983818403986) (lf 3375385) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12617949332) (lf 139650862661696) (lf 12617949332) (lf 12617949332)) (lf 6241787981) (lf 1876163)) (node (node (lf 123708011454621) (lf 3350935) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899919622172) (lf 138555109113976) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 51132995624981) (lf 136904835899593))) (node (node (node (lf 647215) (lf 141303956185305) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 3391851) (lf 128104984289447) (lf 128104984289447)) (lf 13624713411) (lf 1810525)) (node (node (lf 1253401) (lf 1157564759124213952) (lf 1253401) (lf 1253401)) (node (lf 11879702699) (lf 117659019165736) (lf 11879702699) (lf 11879702699)) (lf 44535120437257) (lf 123710025162959)) (node (node (lf 12684861595) (lf 3326241) (lf 12684861595) (lf 12684861595)) (node (lf 35737953443865) (lf 126458065109076) (lf 35737953443865) (lf 35737953443865)) (lf 1695823) (lf 13134568226422339960868)) (node (node (lf 11476967587) (lf 3162439) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 1761367) (lf 13355992209000575352874))) (node (node (node (lf 82814444134824463330082835) (lf 114248139091603012690067514) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10994736874783114616866) (lf 3506547) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11953868503918762827842) (lf 68725718556701)) (node (node (lf 119307817394327) (lf 3514795) (lf 119307817394327) (lf 119307817394327)) (node (lf 1369129474381430828) (lf 123157382692916) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 128106595131529) (lf 9371954918370892693662)) (node (node (lf 6375596059) (lf 3522857) (lf 6375596059) (lf 6375596059)) (node (lf 94905178124558541550665770) (lf 125358956118106) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 13893198023) (lf 1612349146718330918)) (node (node (lf 10773348923201055662114) (lf 3178833) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 12953575611) (lf 122060287959190) (lf 68726792429613))) (node (node (node (lf 10182981046451145187346) (lf 1153060608667254972) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3020251173) (lf 3441021) (lf 3020251173) (lf 3020251173)) (lf 1026937276964864197) (lf 139103322218701)) (node (node (lf 50031738740763) (lf 3244303) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286643) (lf 128655343566906) (lf 33538930286643) (lf 33538930286643)) (lf 12175328519692063703115) (lf 141302345490593)) (node (node (lf 1318945) (lf 3473717) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 1867876) (lf 35738222026797) (lf 35738222026797)) (lf 123709085556937) (lf 57731273498697)) (node (node (lf 56627600613411) (lf 3490135) (lf 56627600613411) (lf 56627600613411)) (lf 9371810785588751483038) (lf 123709622493337) (lf 1957999)))) (node (node (node (node (lf 13423018121) (lf 1144045712696787118) (lf 13423018121) (lf 13423018121)) (node (lf 57727649128485) (lf 3391845) (lf 57727649128485) (lf 57727649128485)) (lf 1153027620231151776) (lf 104576584825608357357895706)) (node (node (lf 1252047977422446610) (lf 141304359002361) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 8707709976289488486564) (lf 125354526933016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023044291) (lf 69825364451415)) (node (node (lf 1946378261) (lf 3522841) (lf 1946378261) (lf 1946378261)) (node (lf 12819161239) (lf 123158724870216) (lf 12819161239) (lf 12819161239)) (lf 7315628109) (lf 1892515)) (node (node (lf 1008911880453079196) (lf 3473729) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139101174472891) (lf 1531274456545771540) (lf 1117020816129425608))) (node (node (node (lf 1695919) (lf 16712007896) (lf 1695919) (lf 1695919)) (node (lf 128104984289417) (lf 3195245) (lf 128104984289417) (lf 128104984289417)) (lf 1663171) (lf 53332555816989)) (node (node (lf 31338296188951) (lf 3187075) (lf 31338296188951) (lf 31338296188951)) (node (lf 11745452199) (lf 126455112319016) (lf 11745452199) (lf 11745452199)) (lf 12101532530700077023240) (lf 140202833862815)) (node (node (lf 14832378013) (lf 3178789) (lf 14832378013) (lf 14832378013)) (node (lf 11511056563710483300376) (lf 138552693194836) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 7449747535) (lf 15906676933)) (node (node (lf 1400995) (lf 3375433) (lf 1400995) (lf 1400995)) (lf 9298023808194401632412) (lf 1540282755446358086) (lf 130307900137643))) (node (node (node (lf 84672462880915) (lf 1711436586065559612) (lf 84672462880915) (lf 84672462880915)) (node (lf 102815948431523) (lf 3408249) (lf 102815948431523) (lf 102815948431523)) (lf 117111478853827) (lf 123709890978005)) (node (node (lf 119307280490633) (lf 3211529) (lf 119307280490633) (lf 119307280490633)) (node (lf 106114751766697) (lf 1474612) (lf 106114751766697) (lf 106114751766697)) (lf 7969930299079227113608) (lf 53332555735073)) (node (node (lf 86441664369572614550798358) (lf 3309867) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124557991190806554) (lf 136354072559706) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16040714439) (lf 1612349146650951718)) (node (node (lf 99517413499043) (lf 3227987) (lf 99517413499043) (lf 99517413499043)) (lf 12953575599) (lf 123709622509781) (lf 139104127639781))) (node (node (node (lf 99516339626131) (lf 69827243532351) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094042157) (lf 3359103) (lf 4094042157) (lf 4094042157)) (lf 56629748359235) (lf 9298167940976811344076)) (node (node (lf 102815008792731) (lf 3358995) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834773) (lf 139650460008506) (lf 33538661834773) (lf 33538661834773)) (lf 129206375243971) (lf 141302345474257)) (node (node (lf 35736342732825) (lf 3211577) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064504349) (lf 128658296356966) (lf 33539064504349) (lf 33539064504349)) (lf 5839167571) (lf 57731273269289)) (node (node (lf 1324114368627269666) (lf 3440987) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 35738356228129) (lf 136904298930377) (lf 69826438324303))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x251e0038947118329b446048c3918611345f04bcd830625265e68038918f00e447b88c7129207f26d6c7b70f66144c2794dab80da0c2a655c071195536a646d8a5d1059369e3fb8da583e61d5a6d1c32f05d20dd41844da184160ca2473c8e70051367e19a88309b3b0e2c1978d8f10bd2eae5d58a609b3715fc6ccc0710b3d365e3c084530e6136566398730917f110427048bd917e22f26c9c4850b7d36465338c770b3d363e53b88d391a629844184d8d87c6108a6c5c38b10bd3626038830a9b0f2eac5104d8588a6360e3988a230b39360601c880711f6283c5254d7f849e094c30e86191afb03cc07c8d7b89e213b45e14d7998d21cca4e4ca6b13910ef621b852308e90eee1de802b077535de0da83189aeb0dcc2124d738416091a63dc3b318f535b66b68d718cee1f9c4374d6d994235b26b7c1970cf21c2a6b6c86f10e219e463d47f38a6600c433c87f29ad714bc2374d699ad22c7c2f48b1a9ad317b42ff8b449acf14bc23a4d5b9ab62dda6b2cd610fce1fa45ed80311ac70ecc4394d6190de21c41d88bda9abf0cc46aec013019d356e5938785158535666ac8b230f0a2afa6acc7770ef22aca6abc6350c5a177402e866f02212f6e3378bda9aab0f8c44c4d53833203a2695c3af062d25ce69589729aa317942ec4bfd97fa20ca6a7c1f30455353619788309a972ffc4164d4994be20b26a3c1b50629351610183249a872a146a0ccc51059271652689c498cf319c4164d3f83c60c6269eca65105934ee35b8d39892e176a69bc68b0dc934d6339846b0b6934ce6358a5e9a63216c697cc6314e134b62f8883e9a5729d44a74d298d2a338c693cc3f0b7d349653189f29a472fa42df4d21950227ba68fcc291439264e01c83d511f229244c94d1d83e61d7268dc3b510e134662428754921b2434535892e99a314f46684a0b94d6282a68bc2dd083534561cc831491fb2844467c039119e23f2689c3c519c534461c083589a1f161c345861c9a1b25341154d0b821e18d2684c3c50645341e4f28a751429341621a84a49a07200c4414d01874a21d267fc10f06e133f61d7887292af23644ab495194c6254267dcc63143933e60b98cf7858a0fda67acceb10bd33ce6398c2499e31df441a4cef87ae0daa676c3e3064533ae5d48974989331245184ce99752279a673c3d7064533961f6836a99c71a544434ce18d96337e40a889499bb318c5094cdb858a010266cc8d3142d235e4f5885f11ae29ea5eecbdd14fd335e667899a99ab07cc1924cd38d321b9c668c53f1105333e53a8972999b1abc2eb4a1f94ea287a665ca67123b286c48e4cc98ff21d7a663c4670b5933164698a60924329ac4904cc394c2298c4ce4cc18f3a20fa65fc8870a96221265ec6b9113132ee01c80fd11ea248e5368922997317e441f4cb798ca221a65ac5bf0a92220a659c8db14fe221a658c3af083d32be1d2836a995b11b40184cab8afe16824a9c37b10bd235646a8952995320a44b88a81149d329e36085050c6932961cf836a9947118c2d64ca18fd200c264fc7931075327642f8c9b94be326653a8a72992f22c441c4c9598c625c2649c5e3107d32462f1883c981308ac6048a7e991f17b441c4c8d87ba2ed2645c68f110d32262ef86b90bad30e661c822a990f1b142ee4c8583ce0c52641c3a510e13206468830898ff197c317497b91b225ea468c97311a231f652f883098f70ec40184c798b4231de46b89ea98eb22b441e4c738b42288e5118a4d13d131c61868c6f93d631b650d897898d729d44f24c6997e225da633c88518cb2974631ca8114fd31863aa8c5f9852297262ec6c30bb9316e31e885e98b3120c3aa4c57910a315653f88db14ba20c2629ca5b12913146456883a989f0d5c4c1c8db13053136451886e9897126c61d4c399872254a624c4bd138f235c4e34c478fbe21c2622c5f91071310e24585bf0a961d52620c88b187f27cc5318a84987b23dc4ddca5b13751a762c3869d091616fa61dc5e10bb130e646a8a65106530de46d8a5d106530d64198c3397fa25ca618c8a3185f0ebc4384c2d893617b42ec4c2b85d20e041844c29950228a2613c52f00613096229873498472294610c6031079307e18d8c1d875a306e1d58030980f14946034c198bc6175a60bc55f1819305640b855f0081304e0e0831a98231f2c3d84c0f94e228d65408a34981b0b240204c0b8a4e0a440184c0995022532603c52710dd301612d836c98070fc4600c3ef00812ffe50f8bfd94ea297a517ca4d145d2ebe5d7800697f701842cf4bf987e21b3444e4bf7828a0daa5fac36b02e618ba5f9c10f0c5d2fc646a8a2297df208c5f6c4530b392fae2e1859f17d32f744f74be7890a2c7a5f2c6c917c71b1c0204be19182001a5efc8d113ca167a5eec8db13c52f0600381d317812f6e336803097b30ea45dd4bd787522f561d3803097a714040184bd190262f3e4088040979b23d45e5c0291793230c47448bd917a001a5e3c721178b1c8c0074bc3800e2f0601488bd14d6239a5dfc8f314d6275a5dec75b16cd2eee3f287e300612ee62828bb78d8e18b25dac39906d52ece1c5885c9763126c2e94baf8072230453688f4975b23d401c4bab90b62ea64698a76974f293c5408a5c974b02ac2ec4ba38eda0ca25d0c0890b612e7e5c88b770eea2e025cec1350061) (ReplayFast.packedGroup 6 0x24b64ef85908a9b27542a64433935210ca495c9a7086524a64d5843285e725b4179490192de0bca144c961051106ce49d81b291ff24e40d948fb927a06ca0afc92d02bd23e6495815e826324a409840579202015a478c8ff00ad00e647d803891db23e401c402991e200a2475c8eb005123364768028800f233400348cb9196001a464c8c9000d231646280069e7b1dcc3be8ac303ce1dec593846b0e2e1c6400780830b660c6c0a2874d053a14cc0184d7f90a635fa700c7851c0136163bb8d849bfb0cd46fe4f3b87da0c8a708c7791c2135be4578d6e9e73210c5d94f3790862212608c84518213cd63cb8e089dcf0a347734eef915a3bba742c5231d093cce3cc883e9e6317a441e4f2f83b6078c1364f2d85160b8a795c185065a101a794c1450d0e3c9e01783c29e4b006c0744f238a0a18b2790c57109bd294653a8a509e3f14142b14a3b949a28ea539ca7310613c7611984e09e37006c0754f198f7e18ca4baca6312e93c5e2c38d269e07284c3724a3794ea28da47ac133083d23a64218f070ffe00e447a8a6d11d23c0c3e987d100513c56234874c94e729cc52f4f1382da0daa788c587165d3c3e03280c89e1b098c1b44f0b825a217a479c8f300713c26148826c9e0f194c782c39310bd3c0e42e885b07260e4432880289e031a6c4434eff80da0e4c1854efd825a0c2a477c029141e23ba77dc69f0b0e16fa77cc63d16613bde22084b89deb32644f84ef390862172460c8c1000d26ce50789b2979300a45e489649de310c424649b194b626c24d7ca6d135d3bbe1cf88709ddb1e7430288409dd71e7441d4ee980b604d40484ee7836e07c2772c01b01c13b8e0dd83689dc3006c30280e89dbf211c31e885a9dbb0dcc539ca7514e6217276dc605107d3b66146836893df27bc4164ed78f3a323a76ac7f911052efe2b68bbf007139463478e509da709a41b44ed188821cd2767c6c311393b360b0813303393b2e3cc883a9c6b12742e94a618b0e2cc24f7ca5d150227bc5308a63150a38d44414ec9873232123f6c095064d1fae3f5802f0fd926de53589b69d8f082c1904ec5841e0ca2761c02d00561fba760c66910e63afe317862d053a3af609b8c0700613aee0b7817318313ae63bd8485105a37a42e34e6794ee285c3298e6710bd3ade35488869d6b209473188849d67032c06481851576004c58f4eb1858609b2640c82519013abe33e867b00613ab633b867900613aae3478dec9d531a4c373853b0b7d3a9e20883209d4b00b401783b89d4705cc1fb4ea18eea20bc62f875a9d3f0c6418a8e9d8282023a74dc3e11d33029c1914e9795ee0dec5874d838b02360a528ca5110513a5625686e09d270fcc44b4e9195d62ba45778e8f8b022fb2746c5e30b5d3a1e0e88e871c213a2e36683f511313a2609b863291e729ac4794e8798d20c22742c4370a113a0e5af85f916393a063aa8d1f0e6137ce4148df30b7d39fe44e889507ba22ea6d4cda913dd39f617483089cf7167451187349cf3227c44a4e77908a1f2c42d4e7590863712739c84310b539c60f9875a93cf298c4f34e6f97521cca510ca63144139b64fb8a1b1512220a48dca631235398e7318a869cd7229c41e47c58f8a18d2707c7791c1d270e53189c29cd317845d84e67824e1b92732c083062d398e51787549cc3002c02e8dcc9cbf212c4424e5d8f8a0dc272dc1850dd139464268e509cb3121472bc5bf0eaa30de51789f4945330dc5144e5598ca220a729ca7f110d39466a188829c9f380c44149f394ee298c4f985be9c9b326c4174e4b905a31b6699859c93d727ac636830a97fb0f2c44249e597fa2792724c32d1c8f0dd4174830a91ef23dc01c4e45975620b2721c4850b893186630882c9c83326c4164e3f807223e45248e3d9226027253fcc3714fd337666e86e499b306143728cd9106938ee4518d549433286c50c4e398016043c6e64c0f981e1eca71bcc9b10c938d641185c29c6738a43724e3186e6217a717c8490702217a4a9c84912a538b63bd882c9c570fb444b4e299a42284a713c08901d53896697885e9c47216c710cd2f1105387e1c58e1d8dca217c70dcc9914293866076861c9c2701847094e1781060c6a6a8c0ab1aa138561fe86e49c2711042d84e1183a21cca707c1d10e6938362f8883c9c171f243984c3d987a00e2704c5ed107d381e0c286e49c0b01c41864e03950a28b65318a2c9c0307441848c69184937fe5448c770b3937f60388d91106537ee05580e89bf30cec4184df78012002c3924df587c6225a6f9c9f114ea29426f8c57f090a114c2df8be90b3937be21e843909c137b619d818510621b9466cccd914c1348e6918dd89bd707441884beb8afe2faa6f4cd2114b9379e3c3883291b703a446d809513de170a6f2c5c31bc70f146f0c0950645377e2bf859c9bbb11e42704d4b8f02352c6124ddb86e621d26ecc57f0b3d375e0bd86e69bab297c4194dd39a961cca6e8cbff0e652e9e4148ba71065373e33188729b9b142431a4dcb8796322a6e4c8d10621268e545840711b323644d14dc78ff21d526e2c6951105370e2bf864d0b3e3706674886297532ea45104dbf8eea20b26dec773105936ee3fc87569b7311443984db7888e11f425e4db58b1222f26d9c8450f9621726d8c5830b0a2f0a6d7c7cd08aa1cc25f0c0610631)) (q (ReplayFast.packedGroup 6 0x151415a8fb79eee03ea7dac5c302a6294407d82eb1f6723144924fb195d62bc457785811eda18e44f88a15150616fc2e186e10dca221c441853b029a0ad446788ed13b6249c7d2861d13fe279c748859d095611542b64fa5829a013408e80fa8b8303cc07b89f1142a1b8437281770a1a14e40c3890d125e24c42e0841f084627244798bcb085e0dcc16684f504a20a263e782889edf3e8c7b48f6f15ca2b445568ad715b22b5456986390b023e9463589a90b3a187430c845308aa113407980f91f5e16fc4b78a89110e0d445284faf943e150452882ef118a3e644e688eb0ef213d47d6c7cf13f53e965688fa515a53e8e427885516c53dbe1748f691ede2cbc598858714a23e8a7d5c86f10e63e9e1d98bba9f472cc42c38fa29edf0ba47b48f6f157a2d945be8b4716ae161c5288fa69f530f441e58f809f4f161c31c894f13e2285454185c30dca221c04a8177029a0f441e58b0b1f02108c19880bd10760c9c166877303e608b27b7c2e91ed22d742c08f6f14a22adc7d2c5811f453dbe2c08f691ede3e547d1c9f11bc2170a7cfc7c910dd3e6e2c082e90c723e6c4f88a150b861b84372814d1f3e0cac198890d1f4318744b089fe921b053407980f9030e243404e4f9f83a21604174896112da20a44ff8c7712f6187430c8dd9147e39f4079850d00e20df47cec187119a24ca7cdc5811f293e662a0848f000e26f27b7c1d10b022d4c5a28c950c722c147ca8a151506221c1e983d11f020cc47b74f978f9218dc4374f9585d229427c9c64b1f2311542ce4f5991323d627c7cad71f1b2b543458ad29ee32ccc598868b165d3d667ac8f691ee13e2e2c38f7c9f0b2a747c08a9a9eb32e6457f8b531eb22d8c5728587105a21541748f7c9ee33db47b88b3d16da2b145bc8b5f15f62b842c082e9192a2c4c7c28f8992c22a127c3c92f030d3e1664a82e90b0218e40e8888707a60f447b783311f023e0e4b08a169f03160431c86e10dca33444768933030e04740928f7f8c3a167c4f389fe9edf221c7bf8a17142a25d44d48f6f1cf93dfe17486e502ee107c1b98ca91cf932561e58a3f192a221a7b8cf6d1ee22bc45758aaf15e62bbc57687830c7216044168e5114be29745338c6b135234846318a190b3e187430c85c3110e1b843728125008e054c07d8539056a3dde4918bac9ee33dc47bb8ac29efb294452f4f7786662b4456b8ad915aa1e0c31c8581105a394452f8a5d14ce31ac4d48d2118c6286430e888701ee0f447be4f719ee220c452f8a5d14ce31ac4d48d2118c62864443888307a60f447be82e91eee2adc7bd8ab89efb2b4456b8ad515a618e42c085bf0b3e1b9430e85c30a92049402380b9175a241403a4f779062297c1748f77168e2d5c7bdc58714a13dde4188a5f199e0ba452e8c63110e0f441e98a671432348453288d50f060744184837306fe0df420f841d02ee0b3411481f3064e02547bb8b31165e3de62c385c29eef3dd45aa8b450b02170a7bac6e519a6192c4a44f719ee23dce7b98339065e2ab27b9cab106662b327b8c83114be297466789a918c6221c1e58b0315622b345848b0b160a2c1c2bf82e903a20c2431c8f6f8692187251fc375147d3db6427884d15dd3da67b48f6b16aa1a7c5a24f6b8d1e1a545a14f6996e22d4c3458b629ecf09743e34f6596da18f45af4f638d963d8636680409ebf154c2ae84e49ebb022c1d683169eb70cf4009822e9eb32df43c18ac89eaf059c0ce4f559092211457b4f538f0633627a8c55d09513d367a68b8f0f962df27a7c16d02213d363988b7c9e971f2c3984f4997121f2c5bb4f478ac22084369c03b0dad1b3e369803d0d9d3d16424884315fd3d0e0b880b49e83119c26f4f3f88be137a796c1b906293a1e3b98cb91ab535b6088863294df2bc45738e07152127f653689fd14de216a652ca810d0a16b2540c5b1028616b253ac0b1064529be42e838115ae18f456a4a6d908e21245774a5580122952535c02d022128060db8a0094c707446154a5b945a34943bf84850b8e296604a875b14af07cc1934a558106294e18c8317053207b2527c5070a02189423885ac93fb27f4577884710b529362fc8a498f2220fa51fc2e9065607441844a1b8bf2283e3cb883e940b061419b840c94030a340f549fd95e218f457749fb839e1cca4fbc7791d0d27864578d6c93bf229479849dd87ae32924cbc2b71e5900a64cb8028800f265c0034937932e24da48ac997122923964cb88e48073283c01c48cb941e232a4e8ca0f13a124d6507893491c7283c471490b941e242a476ca4911d9233652488cc9193292446449cf9492273a4b4ca4912d124b652d892c918b296c462494194b62502488ca5b1221241e52d890691c3296c47049d594da28fa4e5ca6d140926ae53689ca92b729b44ad490594da241249cca6b12712646535899092b329ac4ac494594d625124b0ca6312c1015e5318056925729d449548ff94ea23fa4d4ca7513f9261653a8984927b2a0449e48f1950223c24d2ca8113f523ee4d288fa82bf26940af4989934a262248fc9a5123d24a650d89288263286c09849a7943628024b7ca1b13ed1536526854c886729342194289949a0a220d9ca4d0365215e537885690532964414496d94ae20a24b0ca53105124f6527882892772954414459193c2164249cc9dd0b21) (ReplayFast.packedGroup 6 0x2d745b585870f2e3f9c7f48feb0b7d3fa64f8896f18d62a2444383cb1fd22cec7f6c0710c72167a7f5c485164d3fa64b78d211512284c44383d307a23e0459d4fe78f1a2e027e5c1b31f962e4a7f2cce31e563f8e46c8a8a9f972e547e58ade9fc30b444a44fcb96d63da45a68fa31f962d727efc30b06b23cac203811d008e052c07e8077120e24927eec78d10753f6e3fc8a511faf2a0c4414fcb8b0e0ba47eb83cb1f953f665378b249faf161c1748a511506220c38985c18b823f365c48a6f162117063fc8b80859f161c5ae41b396ee1b3c1a182cf0b263da47d181b31f9a2d845b78ae3172e2d445638b9b0b0e3dc40e88c950b813f367b48fa31f9a2d3c5a98ab715a60ccc3c18f7103a232541748a5f14ba2c1450f8ccf18c629bc184888711062d2c1bf837d07a60f443ff8fd58e662eb43e68bca9f9b2b7c7b48fa305d23f345b18ab916be074464a83330f063dc45838a5f14ba29bc50f8ccf18c62d6c39983091fa7221c44187ff0f9a1f3c1bf8fd187a60f444a44fcd85d2161c49e8a5d1f9a2e647b88ac89f9b0ba42c38a51150625b44b78de59bca221a7b8c3331061170652f8a5d14ce333c4d48d2118c628642df85c31ee2221a0d9cf6903662d32144c0b90dc906ce5ae85871f462dac2e083c503662b8c5cd82e91f9506ce0d98ade83eb073c1bb82d3049e0a220d9c3c50b0e0ba449e896d14a224ec6f98a1d142625c44b789a71506170c4438ac903a228fc7c78fcd0c6e3abc30c86e50c3a35fc13984ef085e13b40a680f301f22f2c47588c5175a07d40d94fcd83a23ef455583311cfa0dcc43b883b0f923f263b987328b83170456f4fb181f22f0a2e0cac305d2161c7d185c11f623f245cd8fcb9f12338a7e4c2e90b0e24f44b68a5112c2284c4b889a71506261c3728a3f110e05dc58b8f8f1afe0d5c1b9841e9f630ba42c3893d14a2287454188871f613ef62fe883c9f7329bc55145c183a20ba42c385931f4624f44b68a51127637cc50e8a1312e225bc4d38a83147e170c7b88b170b823ec67d88b9a8b8328fc0e882e90b0e187430c86e506920c3c05c85c09f63074431b8fb09f6b241c4754fb190761dcc7cf87329ee305641e888830a9223b4479890912663ebc30e86e501e63dc27d7c2e90c7e18ec473837d061e39f4022833100ed3e3e5c78a6f162d3dc61a48187066239f27acc5f91e071e4441c4a6f9f5619f433d8bbb18f621c2167cf59078a3ec41678af115d62abc5798acb15de2bb457e863903a216043458a6f15f60ccc3c188311c9637f452f8a6514ba299c2298455089a287c63588d51a4228642cf85bf0dc201cc035853b0e663a44640828711d623844dd88c5002e123c0fb822a9d2326a47da861c94df2bc45758aef0b0218e45378c6b1d22167c0388fbf152129be5778af115da1a2c575858103a218e44f88a150b7e38ec537883d107618143b98ae91d2a39ea167c2cf1ee23e3c7dc8faf1f7a215455c8b5f03a23c0a7decf8f1f7a2d0c2bf8fcc9f7b16047e5868b169e3f2455b4faf9f363eba7dccb65168e1a2c5ab4faf9f1e0ba47d78b43168a16047de4faf85d215fc7dc868b1f5e2ae27dcc2e91f722aea167c2cf1f3721545ae4f03866632041ba8f02859f0b3c7cd8b3516f22af456c8b471f9f0ccc7e3c2e91f8b15fc7e24f9b9f362ad45988b2f15a22cf42c38fc89f770ccc7e24f9b9f362d3c55b8b4315a60ccc2c08fc69f3715fc7e58f9b155a2b8456a8783105a297c52e8a6718d6348450c85bf1f76170a7cdc57f1f363f3655c8fc916bd3e6e174857f0c723e6c562893d12da284c52e896f134e1b946a68d9f0b86243430e4fcb95762db456b8fc986663f1e1748fc59efa20c2167c2cf16ed3f0e22c800713690b3e1678ab516622cbc568858705d224f44b88a3f07c62c0a167c2cf16862b4c5a2858105d23ef631c8fbd1f8324f44f14fbd8b3e1674038845315323efc58d42cf8afe0b3c55c8ad505d23ebe49e8971147e3c0e1f18b06859f15fc7de86391f822ab457182cf18d626a4528859f0b3a187430c82ef05e2114c22a844d01e622f47d789031c7616fc03a8acd1a42061478142cf8c7215fc4f88a150b7e170c37086e50a7605347e189e313d231dc4d2861d0c3203cc07c842f0a1a25b4177834b06a623044628bad139a23ac27a82cf039e0a227e1c59f0b3a02e42298a8f1f7e2b3a7e0c6390afe0ba47cd896d18ee15fc2cf859d00e2114c5468ab31f7f181441e4fbd8afe2aec56b82e91f7320a44bd8a3f07c62c227d8cfb91f613eee4d486390b3e18642ce86e5024a0114217850f08a63ebc7ca8aac9f633da45788aeb15fe2bcc5658aef15da18e47b688871f6216045428c6b135234946ef8dd90c3a1134039806b1f693ee67b48fa31f722d045988b2f15a2221c2c38fbc9f733e8c7b48fb916a62d0c56988870b023ef27dccfa30afe3ee45b18fbb15a93ef67ca8a829f7315fc7dc8ad916fa3eee1748f89110d3ee62bf8fb915ca2ab456b88870c722a145418a8913ce34944d48a190b3a37642df85c30c321b942298455089a04940228fae9f733ee44438b711f362b227dcc2e91edf15fc7c44f599eb222647b48f6f15e22bac57f8af315962bbc57686391eda16047d88c6b135216746ec861d0c321134039806b1f6a25bc6908a891426221c44186e5029e))) (q (q (ReplayFast.packedGroup 6 0xc2c01b8969808e03f4493896905a9410e174837f1f1f01cc1854f77951623645418985150a25d417483cb06ea0d641ab830b080a011c07e82a31eed3b060d983431d82213c4298ac917362d045c786691d1221cc4378f8f17320dcc3ef832b186a2df2760c1b320863b045c950578616047c1ac50559d8a414e24f800ea0a31ecc28987b6a09f248c4ad825706ba011c07e504d92b62eb2820c01309813b061a18ec115922d045cc8669066621cc4378ebf06e60a7461a8b7d1aca1f7c82083b89d833b0459d4f5b83a238444028f5a9fab20047ea4ec195863b04823c33317213b06561866910de411c82686891d814136561866910e60dcc44383cb16222e4461a904b9aca2dda61ac1d10f0630d473e504983a21cda823c66910e60dcc3078a851fbe25d44698b131cfa35940e88b78a07b0ecc63d8c070a6218cc81e85b2a08706cc8218b929fbf2a2c46c8a83130a2a144ba82e907960dd47ef465d8dca1b9c28b802914121972821d043167532ee1578cba9d7f21cc75f886ea08b2eec438504386863a26334887310de0a747608e890fbe1f9c0189041826e050431985b3207f15647424e898cd221cc437829d1d823a240a08031180e18cc81ec05b1e9d3a2614e86690b5e16cc2fc853108e200c421b8e88836706cc56f4fa3917a3e464eb856c9f0736444184f8187a2200444245918c823e420d9cb6b172a16440d98fa315863e0c80c8f80a077193c3258bcaa0730ccc7fcc2e91ff13e065618333167620c452e8a6718c628647c08b5ca06f0c34803c5990e693e0644383cb07a20f4c8198f809f073e8c80390191f0540d604f80ca9f0b07140e68db09f072d747d18887078a3e0c59e90331ffe2a9a7c1cfa3110e0f2c1e883d305d22cec2c09033107a17c47c18f84a06718e42c082e9066201c46cc89e313da26944bd861d06920c2a638c33100e231c46cc5007950a0ba48038b3d1f722d7a803d00716b940c62c18585117940b6325900aa04b1e146125007950a279c59d85810c7236647e9c83d0be22a927dcc58112c12fb62c0863917d916465b5859115bd394e80b8a510dbf163c46245c187960ce4729434d8f6a0d3430f4591972a17040d98fa305d216447e9902506661b7c5bd8b5716ea1a3c5378b0b07960dd44438a85151625d466288d90612401c41746df86661e0c4178a5f199e28fc36f868f16c22d6c5378b068dbf074419982e90f0620bc52f8ccf147e299c50c891d14ba318c53288d5110e0f141e983d11f722d8458a86df1c253f660e88e111a063d6e39a8bad0a3a2f2a36fc33305d20c241b985930bca17845548b2b00263d6c166842102ee334c37386e5175a23cc2b586de9f7307441998ccf06120dcc18687830b6e40b42f285e11fb240c47dc80131eb60194166842102ee334c06688f71222027a818cb0f205f21c4439867d177540b6667830d00c2287c2d884410e6e40ae3e48870a0531474813c7db00522912812cb77204a1a3c6488b5ea04b2e4c7d18c951f993f4e2c88b950b8206cc7d18ac7157a2ae4560868f14de2ac41e58375110e2a145458cc511b23cac54685e5107a2b147b9882f0eea1c6c55f459195862e542e081b31f4616445b08b7b0d1e3f4c3b9878312722e5a7e9cfd319222e5a7e9c1d1066620bc52f8a5d143e333c63187331fa639f249cc5e3107116462c88c911721164617485930b6e3e8c19985910d1e2d5c0e88783105e297c50f8ccf14a21ccc39a8309061a012c3e687cf085a0dfc49c88e68b233e8c2c885e1204a1dcc3c1877d16e639a462581710e3a1c7c36a800f1ebe029400e50258bc20ccc174882f14be2ddc811c1d11c2516462c8878320431e1c590459186660ba42c985b7105e297c52e8a1f199e318c443888307a60f443ff902116ae2c740e888ed127a1cd4186804b088e1642810c333105e297c66789a9143e2ddc19982e903a21ccc18487c90f560dcc1a488770c6e187a709ca1f199e1cd4709830c8b8317045b5501f8bca407605585d68b83170480dcb9520331a3c5ae50178b1a294280ac1f903ee2eba2e0c5c117293fce2f285ac9cab395441745c19fe62e4c2e08adea02719ec7578c7b0fd221c2808c8e7201f18ec805500d8efa2b0a805c56b0dc140266d19007843e10122e0c5c1200b2a146628b911062400e1998ac2a0032e0c7b88abe8b833e8c38985c09ffb3ff44434fd99fb22c027d4cfa90b5d3ffe05583229ffb2a146628ffb905a2e427fcc37d1f5f073418446df920a18fc36f8bcb019a07347d74ff5845e08b40d381fe9fe732440d94ff196ba3fa63478b6a9f9f3abc4374fcb8b1e163407b8bae9f5316b4030874506160dcc43b45c1910e220c1e585c0836706cc7e58fa31fd23ea45cc8ac916a62d047e78ae49f533fa47b48fa31fe22cbc5a78ab716862b4c5a285810c720ccc4188a5f14ba299c63589a918c628642cf861d110e01c407b8fa89fe32b7c7d18f691fd21c541748ff30b0e3fc45b48fdb0e262d9a7f9c2e916622d6c2bf8fdb0e262d627f8c2e91f46161c7fa88871fee0f4c1e883cb0e9e3f6c7f88ac117163fe431c877d1fe53fe65608f7117153fde3898b809feb161c7c44ff394ce37f450c8f809fd33fa45ca4d7f930e27fc6bf83569fd32d347b48fa31fd220ea7f8cb31166e2ce42c38fda9fdf05143404fe995be) (ReplayFast.packedGroup 6 0x27a844c97717e24092842c8f3175a23dc46288e72076112283fc1bb04d53f262f8901c9d83419c6d145999062297c6678ff92086299c50c8a5d18c6213c0e290671f920f4c1e888811ee906ce76081b30b32213c5ca507d9ac62eec6b045998b322e5266bc37519ad41de2bf8b528b3316645614c71815641da2ccc59918e2411a83dc6c1008141de2f7849b0bb141b62508040a0b3114c2d0459998e20ba4307859907f22b0c8368b911062297c5328a5d14ce333c51b88d518c628648218ff91cfa0c34035807120ee41e41e983d1068e3dd434c88811eee23cc5d6800511ba24bc4b188e72076061c82886e90ad6005c16b8227202a35945ba871b16e53dd682c81871ee941e6174883114be333c186807100d63fe48218a67143229746318a6511aa261444288870d361a6483c8f7711e62eb446e892f12c6239c491903b030e03f4374835f0ad606b400b82d7044d41e615482af0566089c1af822901fa1e1c49288e1002d41c615482b3045141b6174860f03a207140e6906d1062297c52e8a67199e318c50c90431f92419c44083d307a23ddc66890710dc13dde4188a5f18d63dda833c83114ba318c44386990d36221452f8ccf208626140e282e920ce0ba4838c64b1f0b3e145285067a0d6419c2c18a50a0cf2324462892711ee03f4833506d9aca2de2833c2af06bd3f264188a5f199e410c52e8c6318d6220c442869b0d320f447bbc8f311ee2eb4473903b089241ac462459998e2183c7bb8fc920ce1a2434d86990d2a16645898b051062297c836888120ee41e48385077999e287c17481d10f0640dc7ca50719062297c6679043130a0ba4438886f06e618dc1ac835720d632ea836c83114be333c7fc904314ce286463582e9110a0f4447988f7175a24bc473903b089241ac46281c5061a01c4549818701561ba42eb856b0bde2c02835c58500d63e0a224c58308921672834ccc5130d16661ba8c710b3241ac73e45998c1e31c47bb90670d361a6434a83cb1f92221434482e907960dd466b906912f629a44188599154d41a617483cb06ea335c3079043061601ac2cc8aa71062297c4c290688b331664835c97b14d220c45c8459986ea0f2c174860f20860c2c0358599130e41a61ac8cbb06ad16664e18cc510622d3c05585dd0bae11e42f78b2912c23e142cc856b0976089425c50678c1e3f248345059925e24c4479903b209733443704fc9950a33147e4883116253f26542897520860ba454588d9150626141e5837520ba0d641ab8e7d061606a48334f7785d2183c5628ab107960dd482c8831110a221c52f869b0d32333c4c2904306160d641ab806b197531c65618c7106562c441748ac3066241ac6b0904b1eee28747e4905b8afe24f27e4cfd316993dde3e4907098e32b0c6388f7720da3f24344869511023584174834320b621cc1b98e7d12e2260c1ac80ed0c62301c63d505ba0961c9c3e48d6320b601c4186897717e238443998d5b169a41f45c0505b8cda416a7e4d04b1ac21f2483b887306e639f44bb8bf11f9220ea83bcac31ac241dc44383c520fd41de3e482e9150a28844ba907aa0db2b0c6388f7705d242143448695110241b44c3899d20ee21cc1b98359210f03b43175077868619b43378b1106ea41da842cac31eee41b45429068a103114c39b507d8bda3c0a836c9751cfa0dd45884f7783a2412c7bb81d120d21a24836907996ee1fa45ed8ebea0db0d0c4388ea5162221c4437866f06e6220434a8689068641b4667899b20ef3cac82d506d90e221bc337837305d20d0c185807120b72a9482d8b4ca0d341e44434f7783a2412c7bb83d320d93dde307907698e32b0c83486890d361a6434a8f7720fa22141e2908118e1420e038907588a6168a638c88507960f441748b0511da2eb483a89131d7e01c431b8bdb061a31c413989790b0a31dc48e809f0b460324065818100262f2c58084550bda2c2c3cb8838a0fb2a144ba8e7d06ea2c448258a8512ea39f41b988710f922884174907ba0f60c327bbd0690d2a1a6434d8689158607440e281cd1eee22141e2907d2103358475f907f90da107414b8bdaa0fb22141e583d105d22c2c58288f7175a40ec75f8bdb0fd221c41b9907500e20c2c4bc8c771b32160c2c288c49eef2b0c0e890690d321a6c8258f769ac719bc6b1507987962c427bbca8512ea410c3078f77162141a656182e911062a145458a2112ea23647fc906907a6417483c8e7d061a0dcc03888710f922c4483d8f6f1aca2a7c7068b46a0f701c4838d0710e6541e61e9888320d641b654588d920ba2c42834c60f1586220c5428a83130a41a44ba904305d241e48358e7d061a0dcc43988710c6e41b283cc60f110641de5428a83130a41a458850759c1a2a4a836d06d20e71dcc41d50718e4e1de46ad8aa5170241be3028f02a0db01c43e48a8914322a14510904b0e6e11547ce86e4a0d70744825506992ea410c17483cb06ea39f41858359038a419e03580fd20cb2494831c8c520c3160c4b04cd780e23cac66b830aa0b717c42eb85d30152029408886350aae10ec5e28508a0b32a2c46c8a83130a2a144ba83750796183c73e905d20b6416282fc57f0b8541761ba817d080d416e1be82e903a609dc55e83571aca0f2c5585059950a25d48218a8b11b22a0c4c282e907960dd47bb840506b2)) (q (ReplayFast.packedGroup 6 0x29dc5428e67217e38bc42e88830ca223a45e590d51715089e3448695203e2d3a05ec47b0c1e02f411380c187020ba44ba830b00ca3bfc73e81c514c63fe44a8882b07a20f4c2a68a7914e229ec51d898318c62864275888301824314473835d12b2436c47940c191060f2c1e883d305d20e04328904b0dca1b8401c8bad018215ac4a5896b14661e2482744eb87a20f4c17483810d32220447b8bad118a2f2c82784eb0fa21ec22a6c38105d225d418580651dfe01845318ff91cfa0f441e98e2f10ba194486288e711de432c4798a430d3215341ae89891516220c47487d88a9b25d477f865111ce23cc34c89590c6e071412b896111d21ebc2c4843111062a1c2a6856914ae3a345a64a57966a2cbc79a8b18844f25d41c082e90616295c53d8a19044e194c09286e50d121a5486f90c1907a3e762f185fd1531089e52b8a7b143229c463189751ff20f2c1e883d3044e3c3e34c904b19a219447ce86e6844f0e044ba82e9061623b41134a57870225d4174830b1ff238bc7838651119a089e48480770096258205ec60f130e285c53b8a85200225dc4b8897917e2235448e90c11c5e19441c0885d1e0e183c78788831a420e0442e8e2f0ca218dc78383d107a6183c474908b19a215243738b3b07960f441e983c5070243440e6828119222d342e38095017a295c11350d185d2239c47788eb124225ac52182d70fb207448688b4d0b8e16fc04b80bd0b1203f411388c5035a0d72868c5e3127216b43b98ed0a1170f441e988ed175a249c8714f0f87a20f4c17486990d2a1b744768bad124e244c5e5827b06ba03f48458f0ea183183c800897114ee38bc328863707022174783898707960f441e990c121a242fc871ce2f0ca20e0442e8f0707a60ba45e5827b21c30d7407e80551279437e54b8fc9165d400653b90ce88f7400453b897514f628645388c63130629e451d8cc51a4a270c4a8847aa1bb11ac3a650db8ffe095a23dc38105d20c2c418847b0ca63bfc0928aa7214e1b9223dc831167a0e0473e81c514c60ba41858ff90c1e436c31b865108f5436e1e583d107a60ba41c0904b11da00e447b8bad1266252c4b58a331796413c3e890db0dca1b844418187018215ac3c4c7f905ae1e240ff822ca1b71a2434a8881169e407c5538065118a13ac3d850019c5e3c1c31b8651200225d44e18d25198a11ea86cc5af167911ee1748ff9119a24241c0830b00c22f2c53183d107a620c459e8b79175a1a642d785b3088211ac594856921ae019400990cb08f612ea86bcb3d00ee2a9c02580450bca170c5a750018c1e433c4bd8a69150a261c1c0885d1c5e194431b8f0707a20f4c41890d1110623a45c5900121ab1f5c869c71516f1400654283d107a62f2c5d68d030e364002868c3d107a60ba41c086890d322eb45e5827b210e0d72867ca85130e38bc3288f0707a20f4c17483811cfa3fe486281c5179623bc1ae8bad12be1a6412b88e9110543261e583d107a64322866c46b0b59432e73e8ff9038a2f0a026c58b009a170a864c83114be333c7fc8bcb175a1a6485f50c788ca16b2862c2e91ff20c2c4668047124e03f285fca85142e24c485f8baca187234481c50c1950a285c493892111da24bc34c90bf99a2061c37340c7818e2e5285ac14f0dc9031e0d983431e8a031c85a8b6aa17b0ba485dc96114ed42e649088e6a16f0ba41c088ed11e6249c85b8e2f10ba195432b88e7189f3fe413d8c4f12e142de1748a7714e225d44c190b106b142d63268e2f14e2318c44386990d3622141c082e913060d5c157835914ee25d44f3860f215623b45d6892701fa01cc187859f03524232859c073061d42c61749043061601ac07e50ab8b0a01ac2cf40c7868606cc7a290ab018e2daa857ca2f1275416e41e87970c0d32d63538cb49a4f15242df43418d4e349c68140c787960f441e9860f070219347178a7714e229ec4f3891b12ea260c6318a19215e416c41582e9209623cc5d688f712fa248c488834100e2366418785a31bb216148468ab7013e06a40e5835d157a03f479a818115661ba425b80c6a0b70ba4185807120b62a32857c449066219347178aa514e20ba482dd05b107a17c45a650ab87960f441e983c510b20d0c8558abb158a2ac43268e2f14ee29c453d8cc518c628646cf8a8d21521a547ff8ab6a15742ac5b68333106242b619982e90702297c52e8c99199e38bc1858597127942ae1e583d107a60f1442c83430c9a38bc5388a7b18c62864224833306622c4c55390a721531b9444186e102ee14fc20f842311e60a5449783c10236061a853c3c50d2a3ffc5a744498c9a38bc53d8a1914e2318c53b897513ce0f441e982e9070239f48218ff906160714035844920971a64825444991e611245d641b383662b7a81ec66910de21cc81e8ebea14b21cc4378ea521470a743f750a180de033a84fc87310e21fa45ed509d830a2a3a84dc453097942664798bad207642648468f82a13301bc033844991ce112446048c3927a1cd417788c2a12f1a5482f41b383662daa84ac7f916d1424e19583750796213c174897112f2333c4c18c6318ee266c1ac8357110a221c203840502ae0abc2a5811d05a623cc5d688cf125e239c4918a11031203f435580710b163764848c51b0b4106ce0d98b92a11f40ec6cc908d8b061614460508b809a) (q (ReplayFast.packedGroup 6 0xba466b506780e20cc442782e91b3e297c6679067061942661e886990d362e4483cc07106620ba46cf8fb914be31ac667830d038a4262013c0271585411e34a8f65156d009e013900196762e44427888707960f441e98fb920023dd67b88a6714323dd2013cb3b017a009c82383f91171411e3078b910b330ccc427859920f1009e8539047004d429e6628f71214e2a9a823c69520022a9c7b28b4ea0030ccc4188c3320853d961e28ffe804f285c7b28fb9004e2a9a7dcc3332185009e8238027109e43248534f658d2a2d341e583d10d321a6c3448e8311e62f2c49781870dd215ac55280ab0bae17bc5934ef98706217413d83569d070f4c1e88bac957315a424084be93fb33442a484be92e71f5c4fd47898796030225dc33d106102f605e8ade8893221c1e883d310be216c370904b070614644a4435186ae0d6c17880fc844f17ec86641b394ee29c44d2861d06a22582060c37b017f061420340bd972a02f41a181b31e8a2164060822715762ae431e868f0e5238bc1e283d307a20f2c53b8a7114f62ac44f38d2518c628642248ab509762b147de8a8d107a178c3728ab7017e3de225dcab115762ae434783352151112634785811b3242a2113c0c1017a0d0c0d98f4506660cc411384bb16aa2db454e8fbd12e62ccc4438643089112ee1a18f450e522d7c54d89fd12e6234425d44499a5e38ba113cb6b01820cc41958333017a06cc2248789044d27f67de8a9a844f03041958333066206cc05e8449044e0f441e983c506863d1442c8f65162638bc5388a7b18c62864854444987a20f4c1e283431e8a216422488d11c5e29dc5388a7b18c628644fe868f1d0642a45814e8385d23ee24fecb07153642a44b9ce0d1ed123463268ef888930ba459e8b5f1eca1604216d0bb1c5d030605e82e903660e041a18f4501822aec55c863d0d1e38bc53b8a7b12ea34946628a19061620c45628fb9156a3ef441e8a8d0bc61b9455b80b91ef103065b580bd068606cc7a280c10e522d72060c4490b260d0c1e983d111a220ac060897712e225ec4e28d2114fa27f47178f070a3e18f47de883b153620f43b985e31d062d0c0098973179623ac4d8842c8183112446883cb07a20f4c17483811cfa3fe418581c5018218f43478e2f14e229ec4d28c63143243947178a7b143229c46318f87a0961b9447981251f0d03062c990011f7a030454d48d187960f441e983c505d20e0442c834311a218f47178a7714e229ec4ba8cc5134a318c50c8e7d1ff20c2c0e28831216e439686a806521c71a3c82586e1175a2f2c460850d0b1a186285bcb130d1e42a2469c13f01d523465af8d8f11a2234c867444985d20e042248729166219347178a711306318c1ab8885110e32fc157869b216d1ca631e868f097738bc22dcd2f110d11262248b3a817b02f45ca442da1b62eb42b48481097616fc25f8729085a116a870c159029e033225dc569090212ea86dc15d0d262eb286cc7790e6902f605e8b6aa1af0ba41c08e2f10ba147c6279057024604b41ac90d1861625d44c350578cb223345034973839a3fe41408973045d10c6468830a818f147c17483810cb2280c504892100523fe413d90e112e102f606381b3017a2b0c174838106863d1459d905706660cac1988227110e2a1454189751a4a26141ac83571932183c174838106863d147178f0710ba194413d8431107a435c7ce44318c1e2c4c55388eb119a241c49390d108622d3a868d01f1ffe1b14862c6c121830f7c02042278d2a43041138aa6a0af4314174838120ad431630782e90702431453b8a7112ea260c631830b06b2221c023869b01fa249448390d300ed431630782e9070238bc42e8651189e43444438a8515062a2448d8975130a286418583591796233402390c513b2242401a8153029601dc37380cd002615b286bc8e7119a23ac49089090863013403b80fd061e054c0e285c70b8610c446250579e0e29dc53889751306415a86acf0719d63bfa869c6990d360ba41c090d114ee29c44ba898318c60c2c1ac8357110a019465d50d18d321a6c17483811c5e21743288c4f179623bc5d68a4321a222145428a8312ea26148628358a1a30ba41c08801055e0d5c3ec898712ea298a627c2e9189d3ed67da8076817b02f4561500b94f6286437242218ca2402a028c5c70b7e014404e40bd818e0d0c0d98f45017a088459d83310f1320f42fe8aa48a9b01142c585c288f72f2c7878bac844306cc1a18f45018e02f41998b3d06622a9c11383cb16260f441e983c505d20e0442c847b12ea270c692854d14e229ec6318a19215218dc328865321a20ccc59e822103a20c3c03085ae8a9b0d0c7a2833306622cf423d8d25138625d4553822707960f441e983c505d20e047178f0710ba18dc32887891426318c2a688828f130cc41998aa7167a1e24868c5fb1652295c4828bcb21ae413e0e6830e94af24c45d681870f5f15a4373478986660cc45538fff169e08840e887d7061e2f2c4668931175a24240c380770b163aa2110c333167a2de486c90cd00c216b4594830f0882088c0e68221179613042b48bac8a9b0d0c7a2838110ba38bc3288f07167a11ec6928975154e089c1e883d3078a0ba44748b8b1ffe2d3c86981d10fae0c3c5e588cd175a24242a48077008a171a23dcaa7044e0f2c1e883d30702) (ReplayFast.packedGroup 6 0x2cec5ae8dcb0b023e227efc60f1fbe43ec5428a831516261446c9064a1ff181452450fd86e60d62858c0ab0be203a2832c975109e0ba459d8b1107960dd4195905d061639f41ac8047038a419485850fb909e2c4455283cb110e338c34490f99f922d327efc3311fbd43de433862ca1eb17b45d84fdf96762c441e58cd69f3b3e747ef8b92a1930cc46d58ff917953f7e2c98027017a22b48648fdf150a2a0c545897511b2261442782e916ba2c441e583750656101c1858e7d06b2060c02381c500ee240c80b88bc9fbf02f47ef80269b97213c5ae8dcb162143b61e58886a19302f401388ad1fbe2a2c46c90bf162140062a8857a9fbf43b44279019110d3e765c990c9017a009c45690010c1e164c42783431f3a3f7c58850f39e9e18ca7cec669110e338c3448f9d0c5e16bc853808700fa43c6088816b02d20c8a800c0bd004e22b458886690c1e164c4278fdf2002221c877c0ed209f1a24317437d85d20df482750c9817a432401350ed879643a2875c5f9219943a64568b10a1930f2c86450e79d1a429c31750e58aae1422864cb11115a2e4a1a4c3490c59009e01380bd10b222ca861c8c11d0532ee31f8cbaa17f0f2c85bc3751e5540262ae86d4a00b0dd48044027a00a009a7efc84f06563f7a854ca85198a3dc2013c02716d542660098d5f019a019404f4f758e32003a65dc0f30c39144630e85110c45009e5c880bd004e22ca403c01309790d7e3ff8f74804f009c561434982da18ca013c02706be32ec1a48806a0f31b948259047830e3f2e4768932900f213c44383cb06660f441e98f7114be299c6628ccf14324264864880711da24cc0c385178dce145c3724807a08e220a1a4c333109e221c1e88d9f1f72297c5328a67199e26a44e28a191b56201c5ae90791d062f2c31d86e10a1a186430f83491f96071473e50798d9e220c29b8d030daa05c47ad8b2718962e027adc787002627f2403c84f110e367c5338a190666297c6678dab14ca271450f8fb907a20f4c4418f5b208e3a0c5e58807164e1e1c2b590410a361b82403c6690bc2433440350479a063f663ff8b891f171c6c5c04f5b8cd2367c5338a1914ba348452f8ccf0666213c443888305d22d347ad85490ffe334c2e380b906160c341b981d117123e145bb4f5b8cd2367c1998a5f199e36ac53289c51f7202dc7418bcb1eb62c9c30587870ad616b422090409eb719a41998d9f14be333c6d58a37143e3ee405b83d107a6213c174880708d616cc03090a7061618cc1b9834709d221d47c287c90f6a2e2265dc333109e0d7c01382e91eb63f6465d8b5d1f1620c27ecc333109e221c4418d9f1f72297c5328a67199e271450c8dab16ba3f645938787002627f48078fd09fb3367c1998a5f199e36ac7dc9047169a178473485d30bae124c0588fd9001d419e10683209fb3287c427888707a20f4c5c0877d1fb21c645bb50479b3e297c4278f7b85d23dea7adc33305d20d0c334862f20f2367c52f8ccf208e213c44380b7214e16cc6cf8a6714320ccc52f8ccf1b5629746908a65138a287c7dc83d107a6220c17490670c162d3423588070a92334c2e380b9061a07445bb48078072292c8548b7703a23d6c7ea8806a1531e0c5bb50a7826a016c0465067909e178459387870026419c4fe8fd0a0f30ccc427888707960f441e9888305d20d0c55288311f72297c5328a67198a333c4e28a19208e17ec59387872132432485f90790ad624bc37088f30a36152425c5099909e221c1e583d107a60ba41bf8ee91f0e0c2a83ccbcb030e15ac373435f86be2e42800c2e906ea3cac1ac898513350d7e5c98ac320020cd44188a5f14ca27143478027109e3ee483c888516ba0cd46678dab130a1a2442782e9068619a4823862f01da0d7c34486690c5e1a545a682af0bc22c9c34c869b0d122eb48338bcaa0f33ee419a883114be333c53289c50d1e2d7419a8dab0d120ba41a190470d2a2d342f086890cd218bc34c8b271fa2419e05b8787002615ac25f84c108f211042ee85b3016204d404650478cd216b42d7862f0c5a018409a805b022210dc291830b007a0dcc2849033977621d2800cefd004d3ba61748ee89eeb07443c18fd49dfb1a543448cbb954a407c5a64027804e2daa4ccc2e906160d641ab806b02ae32ea013c02720322b0c8008b3b109e221c819907916be193c3258efc8b330dfc1854027817a009c2cc8ac313323dd459d4f858fbe21d27bac64f0c962e4477ec0710662213c1748d9f14be333c7c2830c9333266459d4ee986fe3bf24ccc64f1722213c44383cb07a20f4c7dc8f748b3318dc42782e90d121a6c34c8599158a2ad431780ed1dd2266454683351b3e01c452f8ccf130a0c2c1be903b1d06419c44249998d2a2adc34c869b0d12213c823888520ce261c662883113323dca833c35f06b209e4157903b1759166683385989ecb147c5e545998b322cea4ccc0ab0bae17bc01090988b331b7434a86890c6e166442782e9154e2d3c055862f0bae03b477485ef00423d9484c8b1306ea0d644c189990656101a84cc0ab01c23b0620a8ffe8b331a643078fb920763a0c1998f7114be333c4278ec10b31009e013909915862cec83cc84f110e0f441e98b91109e367c83c8a671432412a84ccac320cf419c59d4dab85d20dfc6d550678c1e42648338b9099af))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c2e08887150a2a2c4ba900486bf447486988c306bd401e3318ebe9ff33eac8228d6f87623ab24b2c67310e5230e344884f17222e4c1998fbb169a179c6b788c314be20bc3c189e116ed230e19983f909560ba450f8ccf20723fe459d90a916ee07443c1830d105e01c4803806b14ca297446188d511be259400b822f04560a9416b50a98bce42466b789e09ff319cc89190b31cd22ddc2208e0f17013eee42782e90686447c7dd435fa23a0d7c8694fd98052276a7e6cc47076627821afc84f17222e4c1af90a9110d0d7e1e2835f154a0664300841f076231ec75685770e210d7e7e68ccf06bd3f3652f8f7086bf213c50f8c6b22562d341af90a911050d7e1998dab1ff20f4c1fc82e91fb23a0c7e8835f167601c418681c5211a42447c1435fa2463f341af8b769fb3200c7ec512d8e362e22895c84f05d244a61a18a51223f15fc2c38b3b207a2d7288ed0d3223e4474893d129224d28364768bad141a1aac2c08bcb089e19042ce5129a24a213c1748b9116222c9c1e583750f0e20bc52f8a5d199e26146318da306160d641ab8cbf110a07140ab8047023e0abc4768bad1182249c80b80fca24f213c5c88b11164e1e1c2e0511fa1a6447c88e8d3511694496199832b1625448e2f38dcb8ce6433269ac84f05d21b6c5c88b1106660f2c1ba8d35224620bc52f8a5d14d2333c4c28c6311b20c2c1ac8357197e2214203812502ae0abc6e5512397222c441e591229a6b2e441998b1106ea30d45bb82e9224a20bc52f8ccf06160df40308b3b0be634d2892cb9122473dc45c8833314be29a4667900591b24012890c5f30cbe43325d8c5e71761447e427911f110e2a145458975198a23645c988af17220ccc4178333200b2e448028b10a23f0f2c588911d915e2e4a88dc3370f114466329838510bd445e50b8e670442239a88acd2513ce417c05c8dd8a2272a1454489e71a4a28646ec828920bd08b615482b30459376e31b8ddaa2230cdc0c2840aa21f07dc3ab510d8b5a442e21b852308e1434e8698adea213429c2d940bf879602fa805d00b1c5d440647088eaa1f3061403b50e794b612e2871c5810b39437e23e8218a1ab060c09686e4a1a7009c5ca50d188d642ca864c0610b6542ce2f085ac9fcf1c4c3d24fcb8bca16ba743c6690b5d23c60ac88f09b973f2c0c44027804e2daa309c2e90c6e184c746835900c24342111c975061502f63028a0e804f2b0c6e58027017a088c427872907023a1c34d86991fce19347178a7118c622141748a7113060d5c157835914ee25d44768bad124e42f42c2908d01fa07148594fe79fce3a1c34a868921bd3a1e4278887150632647434fe7909e3f9c864888699d733ac71750c98662213c17490d50e52434a7f3c2e907022a144ba8b3b06fb0cc46c4422386fa088c34486951f0f43e45524f0f99d60c2a111c84f05d20cc486a868f070206cc7178a7714f229c44ba8a3b130630ac1858ff904450df67f38e8714f628644278a7118c629dc4ba83cb07a20f4c7878f8706f93c3e7438a7b1432213c5388c6305d20e0453b897503662cec7878073061e0714864904b1d05432684689609e1f213c1e583d107a63c3c82386e49f0f06cc7c34fe787020ba41988e8714ee25d41858efd80e22cea743ce2f0367193459d40bd9b96216405e81b3116d398e40184831cc6340a275c46b0b6108662c485be8367009c6e581b30d1e2d7410c8efc844701940e284ea8433213c174833121aa02dc34a86990d1e1a245a690d30bc6174c60c8e8308f202c441f90e70ee618dc333866b1c5e02340188a770b6209cc4e18441098e2f2c593856b097106ce6e582190446213c5528b5d0c7a1ca471783c51ffe2d342c381b29c3738bc4d7ce1b0dc1110e31e8e2e8447213c174833121aa0e045ae863d0e5238bc1e983d114ee29c453d8975134a318c50c830b18563fe403281c521c508660138dcb0702213c22189af150a2a0c4ba8a2d193238bc783885d0c6e19441748aa50bfa16bc030837d06160c3c4778223043207445218b770fb236ec7f3883e94b734844df49af87f2213c44383c5154a26bc52bcfff169926be4278aa50bfa20fc3b9888707a20f4c1e2838105d226bc5938a57144225d452d8b810f1a2ddc0e8830f00c23b442d84a57954a0e044278a1714ee399c52b82211c5e21745e5863704e61f5c2d785ad16ee021c65649af909e17f441f8773110e0f441e9859305d212ac87f8a0f17022ddc68181d11d0623cc4d78e8714ee28844b08e110e6a16243ea84569d0f0e047178f0710ba19443eb88e68887009c6e58381109e0ba419890d508862a14541897519320c2c717806100ca18dc3288e8d14a22d342c490ca8887009c6e5860f1d0e110a845c78d107d110e4278883110e0ba419890d507022d342f19101107e2c9c3b98013211625d44e18c2b061627f40e280651d06230486484430ad61302743c331109e0ba486a8887110644041e28b2700263a1c4ba8a5b14c6441e5c091058e262dda743c3d107a629dc84588e91d0e440e38a8b88a19f1e345bb508b909e261c53b90cf12ee25c44e289fd211544062fc8a4d141e0e0442782e917022ddc68189f71d063e763ea87d71795335e1968cd69b972b0c01380bd1f3a372c5c950fb812a417a832c57f0b7d3f7e05683229b9722b47ef884f05d2) (ReplayFast.packedGroup 6 0x3c028d4c5810b3d469e4508894a34b468c2038129024a37628d1c12f025637628d0c5ef0bad467e3598898a33b22bc439519b840e0f7c193519983a60e1c1844bfd909e2ff26e8c7831ba1465e0c086e8a32b210c6c54dd1866607446e8882ea32705cc0b6836ca3230614203899d198a37e28c7c5e91f9942260e89089061925de24280130ee601c42bf897712e225e44e28d2118ee247425f8d930b3e357c2b286890c6e05dc8c6c70d106e1c22824cbf12091462e07580e702c6067a800c4e32002139a8c4c1851b36461e68386e4a30b0f744538898a3071d6c04c9014a30342ac0e981cb22ff01cc8bec45522f711345e1517982ee1b928bbc5590c65068e0d1819b0de2059444c517582ce067a8b9c5df0b5d45c60e98732a2df022418b516d8b8a45ae61b875aa2d312242458baea2cf0ed41db8030984f21c443783b5076e309a8b2c3a707523abc018853110dd458e744866910e621bc1d383a922c314c40184fed8b023fb28afc57f00e227ac2d0515d886a12a28adc29106dd45661b5828f06e1455e0b0870885570aac0d68254a2ab0dac1b782c11e11454e0e89150a0c7418c398515194421cca8a7c8fd0cbe429c3178a4f0c6545360b3819aa2970c94190805907d602d28a4c3ed06d1451e229858119433284398514585d625825e0c1cb1781450e1fa80b4a2830e443eb885ca27f0bac528513d979644ca89dc3810c8631be1858c6f0b3d44e63658815113944de4538e0ca26b22a465e51338a8e05745d651318b1211f42e2512f84160912895c06505da0c2a892c38b065a25d45108311061201b403282eb0e661cd43ea87d7088e2f0a656c5af0b6205146564c1b9eba306a3a4c7470e9214d286bc783105d432e23390b2a15b1a2438350a98d46340a61ac3331869424e2ec855d1a09418e22085ac98d331a486c50618d46220a7e9c5810c393ee602c808c989f031c5614c3380e2367c309cc33061509de0d4827704ad0d7e2bf85c31bd220c2063c35f21a6184c0634a638246415a309d0ad2126184c30185f5154a2cec1988a628c27184c7dc8a638702213c1748a6314ee29c44ba898318c630ac185835706b2221465f81c500d6055c157906311ed298e1c0884f05d238bc42e86550cae313c4778bcb14863f4c3ec8a6312e2260c631835706b2221465f8157055e2eb27e9c84f05d23f4c4ba9061061601ac8654fd3909e261c5428fd28c272cec309832b06622c4455288b11f79184e59d8381109e0ba436d861314ee29c44ba898306160d6403088fd16ba185c4b0461396760e044278e2f21ae1a7c3098b4ca12742b41c0884f05d21b6c1e983d10796424c30185f50bd217fc5528b3b169a2c9c1be80710d4e42a44bc88f314ee24744978e2f1abe195c0c550ada15a180c2fa85e9224944a60669127923e27e2892c381109e0ba45528b3b169a0df42bf8ca8a15b0e0442782e90db6424c4438a85150632644c28e2f10ba3be41ac90ad1f730cac7dc50ad8246147c475897507020ba4615830b038a011c4628e5320c2415a849c3cb1f733f345884fa9852a0b82063c35f21a63ea41c0884f05d21b6c5c88333186a3dc47dc8a5f14ba3264667898518c638bc42e8ee90a3e23bc52187d9018e3f4e1ab87ad1109031e52f8c991c5e213c1c0885d0a3e333c1998ee9130a0f4c7e886a3215a031a7d4c35f0702213c5c88333186a3dc47dc8a5f14ba32646678c631c5e217444388831dd2147c7e888ef0ffe290c3ec4989931229f277ec0f901e601da1afc35f158538060cc870a9b130cb46c4435f86be434c77e8e0117260ba436d8b1106ea3ea430185f50bd22a9459d8b4d06fa1a7c8494fa996220dd41e588ab0d12213c1748343224a2d7434f8b4d1f5225c44c183590c2e24f27d4c8ab10720cac1ba82e9147e2ddc7d48b3b06fa3f4a892c6630e1621bc439813d053a0ee2700ce011725448e74685b10ce2447e263911d886a11c247ec65f0b5d1aae47e86aa9c0322c41748fcd0c0617d42f485ff154a2cec5a68b2706621a7c5ae86631aca21cc5bb83731c013f36458883c9dfb0d7c8698fcd1dfa2e4a854c57f05d2258284cc67910e53ea63398fa8a12328b468c4efd9156213c1748b1107960dd41958c95110e2ddc5428a8b12ea28b446c8e7d0616101410f82172122180c2fa8efca12320e43c68b811b76440a7e6c35f21a622c45c98fcd20733cc45a64fcd91623fe4593884f05d20d0c88f8fcd16ee356c0e8893d143a309459d90058bea20f27e6c3431162447c4278fcd17123f6c7ee8b809ff322c47ddc5ff10790d7e1af8ac29f033eac33c8ff89eb71aec2e0c6b700810d7e1af912706be44742e090d299432fc449d4a0d8fce32822e0c2e917222e4c59383330f0e20bc52f8a1f199e17047dd8b4d141a2ddc0e8830d1eb617ac2ef8efd9dfa2a927adc33305d2074418680611a6a409459d4d358ce616ba506cfbb169a0ccc5938787105e297c667903914ba318c635884f0db63f346b28b8916ba1a8c3528d350bd6177c5528b3b1b563e045064d358d1242422e0cb9106662c9c3c3882f14ce247452e8c6314ca271452f8ccf07f2008442782e90db6221c44183d307a217045a688c3154a36ac7ad88f311ee24bc488818b2131230e0cc85eb1bf51706427912886bf434c1af8b931a6a2e44892884f1622)) (q (ReplayFast.packedGroup 6 0x39ca9aac4551c954d4e140828708194d4628f85190dd109fe13f82d48f5f1a643d7534f91be005a9a6c1ed0629489e1969226a69718e437253498f9636cc399934786e64d160e08314a6870c849a0c1b503d94cfe19c90d6a67b092412381b503e14cee21d84a4a67304a420353378bee389a99ac5870d3e364a999c887266305642e1532f8afe392a996c38f2657195c42f53298caa113c2ce53278d721c22992c4531c954c8e03080e0a6434a442034a11919e2844356531f80e20c4298ec459118a01242d0531b81321aa42e14d278a96349a65acd2118c632d298cc1e106354c5e67491f8a62b21241bd885ca6270e3420253118a0e18b2987c831196f213c1e58cb6a61b24bc0c4530b879a0f3c8e453098632016474f530782f61b92982c43d09494c0e02e862ea60310f425452ff8502101297ec8a110e54bee4168bff0e694be60bc8406a5ef043c1b752f58f961cca785cccf19320e4c1888c811e154bce30c87ab110547668ec882ca5e301f43054e4d9c9a216a977c12525db3f642b652eb945e2a1c73a52e98d124b9e2bf8e58a417482c20352e5830a3372971c43908e94b860878632a5bf380c44252dd8c9a361e2298d850e62208c6c352db80c2033a96cc43908e14b5e50f89f0a5ab10e493c52d38b0e3e2491142f391920bca968c7f70ee14b3e2b686e6a59b1a546f652cb811216ba964c4e522ba139a963c3d7062e04d45da4d798f0a07446bc8a3ea58b0e941b4528f908a326463588230c9a16748558073251e2192961c59f05f620c2960c325241e0c8a95fc00b011d4ae618c831502824ae295ec31525770e841d18030a5730a7401852b78d2a220c2df8549091d460e6148d21256a16fc2e388030b12162c8c152b598521d52959c6072563007427052af8d8a042c31752ad8bc616b2955c533028a00c236fc58d0dbd4aa60998110a54f26a442686191fa6221c2a28155008e047c15a88ed11ee249c46280fb05de2942952c84d0d1e20b452f8a5d14ce394472589a918c6286422a84531fa6221c82586e102aa0ad45df52a3874e21c27dbc6230c3205540918fb6a5432eec1db8872a53f288439a4db98faa36e24c8c38107220f544c888e6a53b088437086e50ad2049c4a4529b8d9a4a661f38898a52f228c94ac81707ca225a949cd8f10be1b748ed5291910a32fc0a782a917594a3e1428bc10a3a4a360148a450fb14a2e041808b022545de8bb862e9a0f01cc9448d071bb1273e27a89cf124d4a260c1864f0dc94a1e0b780b4a50b0504046528391323d0c194528189a635aa93fc4531b2908662148218a11f01c40c29259249e033c84788df003149f60a2813906d949ee2d98fbd011946068c08dd8a4f314c42385277909a1a7c44152758bf60232939c29505c5464619d9190a4e304dc088526f851a09aa936c13f033949ae09c8112a4d31aa41e78888a4cf1a543705263914221ba92fc38b10c92f0622a844d178124a6621848909ee24a2114d26124be498c11452658b8a151c2e1525f8e6627ec92f4229a02a2eb411482811795498e0fc90710ead3e064578f80a4c3073c92fc1c7178549762bf85a103a24964226830d06220bb48d18733118a0a1c475525b87ae3b1a92cc1cb05d60c32699cd330b4131ce0388c72a4af02cc191525591624012675cceb1855494e4068896a39f05a405a4c7388a631cc8e75251915617fc41c524f870e074c188524d890a492e2c3868b0b7d492616981cf0451491e37d862ea453004c914524586ea0ba44fb52438d4a221a920c0b3065148fe1c9806d062148f63538d02a4770ae4211513587c644d2918c587246148e61f080b4a46f1fe472f52358aca1382919c09519a948c634f85c2a45f0614064522d99a215ba915c8dd002948a623f84bca44f19349134f9f8c6e3e7a913d1d3104e3662912c3cf1291488e426869f110d48862c3868b0b85487e3b98d42a43b19346ef512f8f2644ba90dc57f14a1486640886c71139053e0a78151110d485e18f85dca42b0aec17152138156339a908c0ab0bd63332387c19b0e1d483e16282129dbb1d5c1b48edd145548361638212a41732644cd520990922172903c84510bd0a9615882a4a40b06bc0d38308854b0a9420252038a7615ba29ec6e90a7a15b2900c445178547fe1d2831aa3fb211452851fb8c86211c42f51f98b02190c2cf4faf870e3eba8fbc3ef06d147d61c3830923e709f420251f18712060c8ed51ef8c9a38ba8f6c5e50b6147ae3269194a3d30e1c18551e784ce0dc2880d101002947962a38754a3c7099c1f78370a3c3210c321869f08b646528efc38b08094776136836e9f1f0e247c751db9062330e661840689031a9c24085bea3b337a46c951d78f2620fa8eac887197e1aaa8e9c38b00e21934185897912ea31dc53b859f1046362a8e8c91d134127ae03889eb1b353e7e7cf8730a11301c484451cf83a240928e6cf0f10b9472e31b885ea3931ffc47951c7808e03ea8e2c2bf04d9470e41888299bd21712396c96d1052294463b897b14be1684186872d1065470633485b2a37f1a3c42688870c3a46f61e280ed06d526361cb88cd131946ee2a291b9885613ca8dbc8a7112d46ce2c091b2a16b1a5c85a51b5919a26341ca51b380e244ea8d8c39f06d146be1cc8368a35b0af4170505d879241728d5c84f07a6) (ReplayFast.packedGroup 6 0x5356300939101563ffc74d8d3b19b5534e3218620a9a300fc01e80310226141417287eb053d45862c086391f053d9674692ad028245825e9c62f0c5a041c5e942818716210c4ce8a77150a477c2038f391b160a0494881291ec9533e41d883d0c0a1e8aa66c5e30ba5532e1d38f0ca5fb19cc97e4cb98f3a32e2a64caa306762c3a8a6c711229a1c1a577c85310a22bbaa63c203001d53165068745028216d2a61c87110de19ec8b354c184164d9aa5fc3f3286152f60c783f5014e05d2a5dc79118a1393e3fc8e4f1b7552e64568a6ea96f326462d54b599ba221aa59c1db062952c600e84dea95f19cc93154ad902e225aa55c20f04061e92a54c36f02d6044aa53c3e9008152961ce839b006124ce4998188a9472f5c43a54a190e621bc1d48a0ca93f13b44a4549d874e3aba607cdb30f96303a97fc28725fd47ce14191f2a937044c018816b074e526612f836898b7183c5368c5aa92f01f49bc5495a92a2af43be8b72a92b1dd43c18abea9272dec3c18ac6a9232db431c8b5ea91f0a1c8da526b86de0da40b5926aa91b1dd40e98733050e0c22a45c4990ee152263ba8730a90f19ac3338030a90b0224a41c13f0b5d306e0448c1aa8b3322435c85df016202cc44e85d30abe0104a2c82c306e204dc0895481865a44aaa3fd16728d621c2a3ec6c900813ebe4608bcb05d63ebaa3dc7cb1b0d51e644b92dd065151de75787f0a8eb14c429985b2a8e731549114c1ba2de0c6460d9471853251be0a283bea8db0a74a35c29b063951a63268e76a8cf1e4427084dd0c0a0072a32c3c51139518e44b889519c205cca0d546180622f6c27e862ca8bf156ca2ec63518ba18b4a2dc13927c551661f7836905862272789c1731e25439e87385c4a8af16bc2d985f308e1515633886750061514e004832500b2294aa28c6670c65513ea268b9b108e2d8aa26c843109a2d82a24cb9310862e52a1fd43f2891512e4268b5ca8934a84a218f9aa88b51143e35447813a01d4482890ea88b1c8c160826a9f373e6c57c54438cda19bca20d16720894a86950886ea87f0e948228873287b050c18b543b915a41f2a1cc29b006150de61b85c6a86b02c41945433801602d2a18c81711394a963ba86390b024a929f1c16927c550be09d819aa85b05cca13542b8c8639caa14c78108a612e2a13c16b0c5d5096083836ea847125c2e9542186961872a0fc7f915b950761fa941b87e601028e3c6210c32055c8e3541984960a7aa0bca7713ce377aa0ac16f00bd504e32686951be215fc4218a8515062a244f38d25193228646ef8dd90b7e39cc42f926708aa04ac24587d725d94aa60b4805d255150460858ec5001d503e0b98322a81b17b499d540b97fa34bc98a4205840a0912a04c0af0216017aa03c5e90ba54fc622993f0a80b2944541888aa80721147108e76a8030a641b441b18362095a9ffc6a9110e05642e44e818ff23a029fec6b100814fee98a93f99a5e43b29fbcc63134a221c4418619056a15146c053f588a64fce24293f18eee3a026c2c57f1b094fbe2928508a7db1a2c37053eba176216a9f4caf303a22aba9f3c6350c5a04e408853e580561a1a9f1c05d02214ede44c93b711294f863bb8b26a7bf489c55253dd8eaa4f6e3bc8ac291a32344599864316a94f665b58b3b22762c9a9ebd3d50c6a18b409c852b0d0d4f562a785210af54f4e1de86350c5a04e42978686a7a306148c38d98a79f081c190522f80e20cb491753cd833e068409d801b01cd4f2e0a083c2a79305c496e53c787e64f029e2c6cb2787204444a53c19026225a9dfc2c910394ef66548a3ea777138c272852908e94ee646c8f2aa76f05bc60b53b58036092296ec2c700814a3e05985d6a2e303b41b84307860e4a3a4c8c38b1321361e3bb8d86818f0854063513b8eee4b72844c33121113d4e2c0913a98670cd46194c4f90f2313a013c2f5004d206e19c8f5290331f3c8b84683903200fc40d467f8cfe00b43414e918b0e3a4223dc84308f526461c98990818f21e40634c95909e325289dc2e92275313e17a8c4e9df3212477c472990921ca2013c879004d3f6e4258fdaa7671dec72c51b385d246ca66cc33b19b143b642790eca48b0cac92251d3865a474a7d7c32b1f5d446642491189977215465d49fb8ef227ea7ccc42f1f314ec64289016a70321249c049738ef225ca854c84d21514ebe2ef8d34a0ff0afc83f533b8aae4cea96ac73f25a949be0db926ea75b138c2a884e6a39f01748e753ab80fa017a9d4cb3f1736425c5a853a7873e21ca9d2c4410e994e8e6848886a7430f14442539f86e6018418b539d8012078474f539b9236254406692330455357e0308d5ea73301842d14bcd82fa2f329cbc8ad10dd4e56742862ca7270fb4190539181560c929c7c00901194e3674f930900124b029c5c64d1b1e39ca9c4c849070247329c3c79926fd4e1634c8d02a707022418c5381870221729bfc5fd107d4df64538fbca6f706dc0f653798bf616ba9bbc0890b654dd6044831aa6e7080c19042d5880e103415382d4a6e30f7444b536d80124db29b7c8a319f94db60da8e9ea6d70dcc6725369834e1cca4a3c94703f94d9e1f18320a6cb26541ea5363900a3cdc1588756a6c314744c6535f8382374a9aeca2d1ce14d6e005808ca6b3193473953578d2a15fc32685bf1dea))) (q (q (ReplayFast.packedGroup 6 0xc94a298317016a0344b065611877a18cc53584d709a618b4b0188b52c221b5c3888133033604449f1805b01cd584626983bd0c6653442ec805d2c1f10e40074f559eaa2bf44298b8cac1b017405a95e301d5582e7a4885cac1356dcb03cd432bd158167a68b9a94d711cc23b800b14d5580e268852908ed5806016802f077d5346263843508e543ce87994d1285a529aaffcf49172a221c5428a8314423264398885d16160e2c56c50f3a9a250b4020871921e557f62e584a2abf70f7cafcc8b710791cde39b8b76abef2174579838115b143ce391803b21e6003400495710222578c01695f5abb611c2879c71921e557be1f88040a1e743cca6883bd2bde05cca5355f39e922e4aaf8c87506c618caaf7c631021a529aaf6cb81246e2e22af3d5932bcd43ce00680090e7611d41de802d21e618b2af5cf45109e2bf2af4d5a9110d579eadc8b9aabbb4bec5bb4cfb99f62e62ae0c17302d618c2a68d4d12b825774269803d001245dcaf185aeabcb571c04581df0061578e09a8110abbb1c64aee55e18f32577e8698af8abbb00f4a68800d001211c4016811122ed393e5cd8b8d1c9e2e12aedc4d30b5d57661748d10ab831c64ae055d78e0e10543844d339a6620b2aead5d51675024607380e902760242aeacaf916222b7c5b58cd71549574e59d95d18afe2d32ae7cb3b15be57366558aa4ab970f8ca6d55c998f621d2ae3cc1d06295716576857f15d5570e6c98b4aab1b563459a55c1a9a200f41de8009001a11d46b6c02d1ad956fe5ba8b4716e62c84adec4851b8d56ee4168b8b16f23d2c5cb55b99086212c5c64cfb97162de45c18b97246e33ec7a555b797322e6c4168bff1e9956d65ba87f916e556ce7b98834ab6329745348c6311b2221c4258b6b161e2b747958aa2ab5f2e6497d8b7c9d032e4c7a48b9517022e245bb8b4d1fd63a02ad6cb9b16a21a545b755ab96ce1a545a455a9972a2d3434a8b6aab4f2d34ad2cb9517022e247f595a38ff2395aad0cb951702393c5c4559f8b7e3fae7f58b80ab2f212c7275593908621145c754d18e320fb400691772b2e13e4315854f08e2134cac987070e121054a68559387da45dc1b195970aae18ac00684f908e2134c2e9850510ea0f14220877317263d245ca8b4d16d61a54ac9559d97263d24acc559b969e1a545b6559995862ddc5c88dd115bd565e8bb836310ea0fb422087230c5a2e4c1e286890ee63d24ac955959a86221aac9cb9516ee51244438cfb0e61564643a886f073e22e2ac7c64d16d556363268b64ab171c7c3cf55898c9a2c22ac3c8451711534627c80090c5e0d9c1b1810710ea22d43cb879d03725342ac2c3a90061509695d9424ab0705bc0b48370ab032e143218b58897312142bf84b9138e25b284cc1d1065608aa514c77514521d5a4f0c8af21322782abfc7130bb2175cabec55d260955ee0bd86e502b60332abcc1f92aef1ff43ab557585ba0f7c211557397b60ec41eb841caae345dc7428632886316cc0308430aadf19a484f886f0fbe283409b814122ee18cc74285b2aadb377c2ce8581168508160ed8204aad714bc60e556980361804075556785e224f2406c80d113955962f292caaac717948f680890b5e14bc75791672ac3078c18e51ed811247b2aafc7710e261e9a7d8c0f31f6155761de84e0aab73d8c734555987ea1afc44e555782da0dc4789828f04d955565b5863d16b9554e3b794638d96518c4488f612a3f0844a8f555180820844a1a554f80820fcca3c5463a8c61dbc40b8f628edf53c4a84876f07e60fd4836476faa1222743b79434aa9b507444c554b815617ac2ed8cbd112a0fd460b5549924203eaaa3d54106e15516626887307662832aa1c0ab064d550615f8328aa7f10e42d6553d8bc2508aa9dc01f048154e64b582d4aa6f0fd402055358b622a0404655338156407ca98cf632a5f081c193552d8b6603542d6552b8dde1bb42d655298f2a522aa93c6bd234d5486a8486cd2a415366020849d29b154961fa80ad0651522e40a948aaa470fd405383269ea701c45738f531629537605994dcaa4354243658040aa3f50d4a78524187ea4902a8ec38b080d546e250951987d20fac0205517830a2dc2a8ac7110d6e15e2a89cf5708415446625950f816253c2a86d1870b3d542e2b08173181942860bf90a0aa1302c42ee550787c24302a82c94111d5540e36680b30ede1772a80c37318b553fe09e819aa9fb0844a7dd06d0bb9027e022809ea96f22ec44c50878c6e421a060c37b018252dc4cd5203897a480c26054f980820fcc96e889ca9ef091c122829305c553d6408889ca9e700c423685aca9e31c7ca77c71d001d53b674f94eb811e00ac0f654e999323b7a665c33d002620d466580ca98730cf40098c38a9cf0a4c17054e58bee51542d754e39936254aa70c21129bf0fcc19054dd902a205c020474986320c5c52987491839536e45d8894a9b33d8c2ee54d787da22729d9c57f1be549f615c82e0a39314cc45691c9084204fc018829106d147262998297006249f415b82e09c2b107420f82df027e00c266ec801239120a63fc93b2880315fc414882c87ff082c19243fb8d2a210c32683ff10be0fec4188a5d14ce318c50c8e1519c50fee34a83fb0802337467143ff8c9a210c34a8a7714e229ec6628c63143220c467183ff0dc9) (ReplayFast.packedGroup 6 0x590e0b99642ad23579cb24568fa46e56aab46c7232cc15a2e1f5907b0ba55a26a439687a57629ac14681df1ffa0dbab42c6c710223c7ab41c6c30ba55a0639b967f8e76359ab3ec3ed0c493d9e5c895d31ecd189639d8624ab7756ec5a952818b4a4a02b3dce7515d926264249663131238bab3ccc9d105959de4089536ac6b002c2839634aceb22b46b2567395922b941be8aaaace32dc45a08ae5162e4f44555566f8cca00c2b36ca5f193257ec5c9566b967e15fc5a8565f9672597c5a056699c5e2b7ab2fd237166d59760a1814506355946b1c8b90ac832bacae28e4aac7f2bac5a08c4f15a158e65c99607905a297c64c95fb95be38bc57c55af914635924f2c9e51bbd3d9e7258b3a8c4b10e4b2087372b5e18947b381732c7e521c39185ab0cbe189cb28852f08e2135c5f186d707ee003c2b087c700be49bc145831f2c4a0904aef4be382e62f8aad7d6512c821cdc297911f088258dc26984d709a258e432f866b0b5619a4a43845f2cbe59a4ad7879d0f2257ec16488210e461414907863527c60c92afdcf1f2bf6541c1fb55af91660f143b995af0fee0b241fb80410e3614143d0863505be4f8c0738ecd084a0a6412081f31ff6299452e8a2f18c61d5c5c395eb110956be1e287731e3e597466d82bb0e361e8412081c12b5e57acb038b90acd31c8cb33c16f02d65982b2fc7372c8258dc268852f223e597a4c4c98906ad59961c59190acc70e041bd8accacc3017c007565f87ea0fcc5e7965d9e3e0102b2dcaf312a62c2ab28d6410e6e59440b986250d823d9c02056518e6e14bc88f965109a6174ab28c52f08ee442c33585a52ca1596660e8316acaf0c74b2ac1df001d594e7aa86370ee65922b1bc52f221658dc23856518bb6593e9f18634ac831cdcb2086690c6e11043b98b932be63d5442d8a77144259363988b76ac9737dc08856499722591e6a495c1abe65702b22c55b1bee58d2b21c03d02d63a1431a56418e6e58fe29792e2ac7b22b4706563b8afe39eab1cc3bd1ace58de0059635a1e618d2b19c85b14ee29c45108c632c0a1cc4ada8884ab833264a85c85b172543ce09c816b02211cde39d873694d74aec18d4737ab8250b453596332c6e589c39b90f32c6a442ca85563787d229aab19ca6b0e6e43ccb15d3112bb72fcc00755c194d61cdc1de862d2a17542cae048218f222082ae0c7c706ce18ca535c73b14d53c8e791804094d729ac39b95c1285a58b4b19800b008245dc2b095e32bb658aab19d0f30e6e5704a1696332c6b117c0075633a21618cc0889631805a4b62b17cbb9008158ae885962b08e158b6316862f2216578caed4a6ba1e61cdcae08f670872442c00784d30b5e016453555c1877a57047b380410c5a1584971962b805e51127b3c2c91ece5112b14ce03246d589e020855925c11d265f987490c59589660e8e16ac4706cc42f562199f62e5221bc523086e11baaffc5d72bfe174ab0dcadf2bb22be2b0acafb1732313c570561194ba318c4428b94abaf2bec57082e906b156ee5768c4f15a556deb0b85d8a72b4c2419250c586f62c42740c2e906ea0d6267dcadf189e2be239bc73b0e6e43ccab8810f2c1d1d2621b800e8e6f1d24a16873710ea55c443795e3026e104474393e309a6442c316889107ee29ae16283248e6f1d248798a6b272a50b41ef8cfb27fa33ec3448f55285a0f142208773218a56ec26985a92b6e1cdc3c98e808e6f57cc7aa8b95110e2a14510873703820c6486993e9a7d22b2a67dccfb2c4250b4b088e850a9e575ab04c5df2c3533ee1ef8f55285a0f1422087732c2a588c67d960909a63a02b04d6110b5e10dc885800f0f3a01649604cfbac1233eab11d61b09a6178c3cf561595f218b421b910b001e1e5452a90d2ac235854318541fa83e2b6aaddd42d2c2156deadb8887150a288466295baac43134c885862cac37175c2e980412bff02c4aafc49d001d4e565358749285a43cc1e283f705920b149ca86892abe57fc2fa9610abff3d5422087731726586c3cf95ff09a6117cb0fc5af2c3b020c007561b8e3a55c400795e300ba23f41ff84d30f4d557e01f88b70dae557cb0c8c910f3d5866263845f1876585e058800eaabf22dc648961109a6172c2e683ff2abd5856af185aeac2316bcaf19570a72b00fc9ca560d80ba02d2afacb8d0ff22e12535d57102d629ac363941a94d71d24ab8816b2bc618b429184372be91d261de87492be229aab01c1ef053d570e6318d21110e208c4258b252b862dfa9cbc6331ffb043c0074a6b9ffa43cc535843908e61e443924a6b94d6579c1de95c1078a11043b9862d2c2201027fec3e90e930ef4ae090f32c1a1d2453583f70c5a1a249cb96131ff929ae1de95c12c291d261de95c12c060f1422087731eaa585c1fb961914d6578c020862d0d6258443ce87492bbd58661de8632ac2f0ef4b0acbb70081584634486b12b6e221c5428a83198a32644168b3d16f22e2c5cb946916d958361de86332c1a00ec53596110f2237dc9388874ac230ef4b06862d2c22584c3448ffd878a1dcc7fe5613ac26213c4258af6ac272bfc4298b8e9ffb3ff45ca5611912221bab06d0f307be5832af1c05b2bc558361de86330c5a0fcc01d8a6b09ae134c34482c5007e0f1422087732c221e745ca95f90d5e3d544438a8319322e4cb0595ff06e6)) (q (ReplayFast.packedGroup 6 0x16bcba1c7232c395cf6312826f08821dcc39d8d6708ea11cc1de94d109a61e74b418e6b2e7a5d04ba18af327d22bacb1d8aecae872cecba18b7b158e2d44571974583a258eaba1c8492e5e29dc4f38ddf16995d06b0096c9062d5cfeb298b36ae7b467cb9dcb3b2b1f563c5c95653aca62e128cfc8a5233d5ce664c9728a7f34fe44a9573788f2371ab9acf4510bd5cce4a98d2f17f95cc67a2885f2cc62bfc565919515cd5cbe42f96631596362c573572dad063b3c2af84a4ae57297c64c8b932e532be44a98b10905320b452e8c631a425af441495c52e522c142bf8b0290535a5c414972915d22bd457686951b2520a65828b0d10522c02b94c3cb2d1e43b2b93d0ed16215c96357862cad2f2d9c5789697161120a634a8828ae472ba41e58b00ae4317dc965571f910e5a543fc967aae3b175cb8dc55d09495c66030831aae2f0cd4552571580ba003ab89d3e30c655c4657e8af10c9a2baab3dcaf507962c32acdc1712cf52e66acd8b98acf705a43185077a0ee2d026e2cdc517fa2bf4b3d8af0ae1f021c2d7570d85b60a7ab85d17700815c2657897078d2a2bb2b82c3cb15f15c0e14a83c0ae033ba482b553b8082081c8cd82dd014654eab7cc6b52da618bab6cc5050d6218b2b60c62f0c661b1c74256b386ba0d641568256acfb0404018560790925b6247ac13711e9562e59b8b2f1b262c62a82c82d1bd2417a137c73b04dd455e0388d3283ab54140ea4f7d9a6604b472547a79efa20b2137d6072d1609bc01e83491d0a1404885887518f6134c268886f0f4e22e435a91570c5d1e9eb03968b04de0d241de910b09a63a1c01e8e850a0221d426b91670d9218bc0b0816901d2429a309c613105d09beb03968b0c4a09bc3d3958b10de58b4377967d11f95a9639196d4ab1709bc3d396072d1618941de871b0c5a1e8435896ec8f4f09bcb0386250f4e1e7c26984c72b163a1cb3ec7232c975b54191558bad1611d41de802d0c5a5bfc363804110265b023d3c71b04df581cb4586252d4a09bc3588e850c66562c23a80410f4e00b43d093e32a5d562eb5d86ef10dd1e9eb59847484df581cb4596a504de1e7c26996bb08ea0ef4016964b0c6509beb03968b0c4a09bcb4084d31d8e1e9a137c26f2c0e5a2c239879510de21d445c83af2bbd09beb03968b2d4a18943638e852d9259f443a8e8710de3134269888d008211c43d3958b041200bc752826f059608ec18c567d88ea11cc020802f0f2a4a5c40b82e70e3e59f2b29c64d16cd581eb0396892ca61ad4b4f862f09a613448ab5653ac0e1894b7c86b12ca65bb43d056538e36594ab7cd6072d1218b4b1683bcac0f1894b7c960702e20c8ab77cb112c3343b457c5607aca61c6c3cf84d3098e5be4b7796ff0ee658647a386d7007e14143e3872324de09ac14796070b565b22b03cb91172616bc18d86372c0d5866b29871b0f3e5be4b77871b09a6131cb7f87232c315bfe6b38475077a00b4017863306924f8c7a780090bb23d1c36b96fb8f8e00fc13556efaca65bbc38d879f098e1344b4296f90c4a5beab7ec2d904ba081c16556fb8d925bb2b7cd6532dde1c6c3cf93d309a61dccb6386370b56521c69f9650ad8f5b1c2d756f790be5bd64248af8ade70104b78c10b001d5bbeb29871b0f415bb69e78040adbf2bdc9c08adcabef57cc7aa882d14be287c64c8b930e6257dab6dc89d2dca18b2b29cf550c4a1dccb2996df2db655c4b4084d308e21e7cb59c02d2d655bae0f18314add31abc2e956e7916a1c340b0819aadb71dcc23a83bd005a18b4319834927c65b6c358952f00815b6e59d8b931eaa563cb2456538c4a1e9c26996db2ca65a06b4095712d7216bab72c55b1d095b8ead48e54adc30a3c18d56b3a7c65acab6fc6372c915b767aa9648adb71e846b38475077a00b431686331e9e0174b5956d987020d72b6bc5d92dab016400756d382162f126e2cb17160a2c24af58dc4ada300c4b67c081001d5b362ec96cb81622f12b64c62d2d7218cab63c62f2d8b016c5e256c3abc60c6ab60c3bd00821f1c31982bf2d7f4f8c19456bd96962da4b4a8ce2ad7755c474396b982da578ab5bc6332d6b37dc7a756b38eca0ca2701ce0311155ac61088328ad5f1b0436296ad94ea5aae0209067001d58165be8b8f173658145d48e76ad53134c2688706ad4f5794b0e56a58c5a5a041de56a38bbe3332b50caf307962c2ab4fd10b08e25a76297862cad374f8c191569995fa0f2c58a56978ff22ff2b4acaf707962c3ab45c6691acd5a2632f8d66ad0318b4b16803d1d0959f61378765059558ceb2d885f1cee3a5a966cb81164e4a0668c8b4c90432e043fc8b888c4b10e431247378d62158a312c73b25021cdc29792cd0c4a447c23a8471290e134413196330e462084685c5052a3120863e382c910421584685800eac670fbc1f8968500814a0639d9280a0f741eca6652818e6e14bc96692810c4a18dc2208773223e11d4238865f0cd21e441f695e72be60f14ae08a8307d25a2caf496331735599616082bb053d573eae78b4ca3bb0fa48ee52cd88721cec39b96812cfa14bc2d592810c4a1dcc88f847109ae0f5c334865f0cd618dc1e283eb07d25a2c0cf968901d659945c8882d14ba318caf48b6b10862d4458a92cd155159965b88b99162e2e6c572966515555a4e5a5869516d1) (q (ReplayFast.packedGroup 6 0x5fb6134800eadcf5b9c31857eb972a5fa64108884afcf1ce463357e595be2ecc58856e7916a1c1c30096e6afc7529467757e1a90e18babefc3a106295ebebd78b2aafbb041c1e157d99dea362abd7cb190c9a2c7ab13d62717e55a4ebd98bb6acaf2cac2428b5098cf1c5463355f18a02595a633cb951722208463387732be256445ed83a7105a297463197d92f5d57c6b498c670cc621d41d483a700625f74af8942d09f2529abeec7190c4a043c1b893cf04d95a4e633826f0ee61e94b49959117b60e9c84f88b907ae5ebebd78624ad271c64410866310de340443a88af07520e9cad9803114ba15dc63185352fb61a243158889078a5a4abedcbf30c495f661e28e5f17110f6e1ed83d900815a4e1b891c50641570e63195c32b5648dcb4954d186e20b2ca6857d79a0207a45ed4c678e2a319c5ca4d319a622212bead4870b655dfe317862d020e00c427e800e98cf1dcc633977f1721319e5c888212bce1894be583c518cd5dfeaf386892efd5f4e317862d020e13f401857d199325f3eb3f8b92af9b18dc274862caf97043c5f9915906d618d4a43966f028a149434357c98e2e003abe3c95b22655f16a4392758b6649d42d657c38e0e106438457c18e1a13643854e438afe390abd5ca5d18c629945178f372f5559be330966ea80350040f557bfa6761772bdec3d7064d5eee32f85acaf7316b42d980890c155a46004810f17e6020cb4886672f6f07a453557b5aa12189216bc8f312c60b5abd9c503001d5ec62818040af5f043c1b553e5805e4f92b48c6350a4a4aec8eed1dd06d54b8e99d87498c6a043c312c7171ee911d6020810d0c6909be13787490c4a4b8ca4396912c0a11d431a810f08725b1a971c7490a5e4b8ab02c7490a5e5814971c73b25c55e0ebc18212af5b459c18a57a9903a2272baec8a91aa932f665e86fb2d055a463149158acff217cbae8adeac0b5814b4884392cfd5a46b4884750e9214bc39d911f299a58143128899114e197ca4385ab0cd6169496c84d722b204340cf80eb2c1a0c8ab02d60504df10e41375605ad2211d43a4852f0e76447ca66865f0cd218dc31284410ee65ea4af396052b822a0cad4976eaf531c84bd456918e92197c334948708ea14bc31296910e761e7c22f826f22b2043c007825f06d25294a5b57ab96a22cac68c8b84ad231d2433486370c4a1dcc39d879f08be09bcb4897a9a90e1c8c7fe9158af4f1e343c88476af4b2b0c5c98b7715f22b7c55281d1066233aabd1d4a506d95e865618b3b16ee5d1456f54379a321214a1b579f915a3582bc1c2bf2f0530161d38c04af3b454c53b447588721d24312826f0a5e5e6c39d8474af37189c8ac9486af33097c1b8474988721d22bcbd5e324e20c5abc5d78b15c55e564538421235a225abc9d73b2e515e4636086c500815e3e0f195c6af1b158440f578b96562cfc5638b7b21122aa2bc4c369056e1072bc3d2712d855c7eb8f8882af0b212c5c44bd590ea118c5ea578385720a7abc0c373053d5c361cd825b2e195dfe6a08a852ede2e52bb8c57f1b255d9610682ca8e9309bc31297652ee21d22bbed771001d5dde5c4884b17295d9613797770c4a5dc4bb24e4fabce393abbdd73b10b55dde137977704de1c8c9cb86251cba09babbcc723272e39763158e5caeef2fcc5e2577584020b2abb9cabf0ff22b02bb8c1bd06415dbe4108882aedb06f4120576b97162e5cb578b78aed3212c72a57678e925d9681f9396aec70e9c43a576190423882bafc0b506455d761c58b10a93300c41cd9498aeb709a41b84ed9a5763b645355759873245bab89cb6b0c9a2ce2b63c71f001d5abe7a58ba91b655a2e08686b50c61439e24290e6acaf4b845e254d1821a0102239c6b30c5909be312826f2cfe1cec239968b10de21d441b88ab115a5344752847508e23a1cb40879d0f225b24b6385592d5e1b5c391817125815346239873b2d1621d41db91670a461894b89832288e71cecb3f826f08e65344b2b87932bbe1e4488584710a5e1e4cb9e85a92eaf1c7c52946d3807e1b4ab2bd4d104de11cc39d967f2cae442c238802d005e14bcb9e85e32eab18b431983491e8e3d3c36b80092df637daba8c26b0f8d5cf6b6485aeacaf5344b3f826f0f3a577cba8847308ce09bc3ce873b183a2954b9e85ab2cae521aba8d67f29a209bc26995f8ae7b134c23985af2e9e11cc2699746ad13084419054d184de11cc2fa88fd0e765a24a6896ffa2165b22a68d67f04de1e74a689620ad6b5b5496054d184de11cc2fa88fd01061cecb448bc52e9d11cea68826f0e7611cc3ce9750a9a309bc39d84730f22134c23a802d29a20ef46b3967f2e7a18b431996ff2d695cf6137873b08e61e7423a802f077a359cbaa96012e7a06e40f6575589a63f32ba9cfeb16995d46b3f9620ae9f5b24ab88e852e9300f4af1497792ee0e041be57418c063f32b9ed6c9063559fe13786252cfe5cf43c68791221611c4239852f2d9216bc3b09748acff09bc44f8e892cfe21bab9ec62504de5cf439d974f09a639acba0574fa21611c4b4f802d0a5e514436486c72d923d3c02085af1bee204cba4c837112d5d06137973d0e761e74ba0844115f22e04634cb7715862c4456f81d118d228faba0d749221611c42979740ae931e74ba485ab2e9b0c64ba5c1b914a55d2626996812e8f) (ReplayFast.packedGroup 6 0x1e7c45a882d14be28dc64c8c6b1676576c5a69719316e0dcc95d83a30aee5b9c27485012bce57cc410960b0f622e32c5bd8b72be662e69a28dd2b16f2fcc98894b3001d5c6631b86612cde376495d81e32e31576e2f395db316e4af2aedc1e303b659bcbe995dab16f19842bb8706b16b012c03b58b3aae2319ac58cc992e6962be52f8a1f1c164deac56c5fb25955816a369604b1575e3c01858a991ce559e81895671179629e23c875ab14b0d5c1ae83c901f9628e160836ab1430ba449e589fad5a174ac4ec25b06d152c63788199296140de50f8ccf206e2942c4dc009011d62665918b251dab212c76a5897860234cac4ac0ed1d01624e9b9989194ea003ac47c375065e1012c44cbdb0cda6222c46caed05d22b4ac45caf105d22b5ac44d1672dd5621e09482d4b10b1f5c6e982831de5620e2428637290e09ccc418a8515062a246928a2d1932286468c85c72e6a1b94402814d2539620e24288431cc6220c44391ab100a620c47689f1142a244c11086e500a206047e85883943e32646dc9848b1032b2c8768accb06b5294c1a553990860e2ca9c587f8482081c020587d8a9214fca1455399b160f3c82b8039025254e2c3dc3010b416126c399848b0f320645d49140b0ef1d5c15888849b63168c2ce80731b6161d61d096eab0e71f5c1c18ef2b0e3466c020426183b2098414f586f83321092c36caf512a62c32a0ad7cb282a0102a12d425006161ae8b38872b0d304348ac97e0b0cf043cbe58ca706e2619636282670081618e4218a77050261861e698269baf00a45e589db1bad617e401848b0ea9375e5d6856d1bad61762b686e0b0b707cc190585792e61f5cc2b58598faa6084c2bcba926b161564b98ba9307d614ea438bd2b0a352941eb9834b09f36fc19d8ded14be29745338e550ca6194464c8c631432200c402983f2f754bbe52f8a6514ba3264c188a2f18c660fc9b1983c8a2b20b45338a1914ca28bc52f8c6b0c6e392c370851525de200c29d8754a5df18dc5ed859f0dca1b8413992eeab0b60d4a659584b09b459c43a584b9a063f444435849a2323f427c8c8f31f221b9ac23c1072fc560d61b58369020e60d2c22cc993062609ac21d2ff0e6561065338a1914be287c0c293510dd21454a44583f8fae0e34779447b90861a6434d864d11e611ec42f89d7024e15b437456ad892e124ca8396acb07b210c34c869b175a2f2c329838f10bd60ee0fc9839900a1d5ac1bc51f0e6160d61318030b067198429a533994d2236452f8c99071e4ce442f58319932287c3ea94890a3639cac17ca5f143e608452e8c6314ca28bc9b18c9918d622040ae87550a8e210cc1286aab05b2f6c5e9582b8a0214d2989c2d326254cae1c9932aaf7700a45e589db175a15b40a786e6a6f717ccbdd4e0b8ee611047059604932b0a349bd43d5807245a44ca82ef07a960a69ac864d1cce1124a47885eb04f4cb491258258d522eb45e598238cae468c42f582188aa1f54398581f8a8646e22dcc7f9109620bc5148a5f14ca29745178c631b8e48dc2a383cd02ba00e447b894b137607f42dc81af14a13bc650f8c99269116e62a385b91de160762989604b03705849b2c1330335410e6e385471b7620bc52f8a5d143e333c63188191b5e48dc0ae82b1227a00e48219364b03316cc2fd90a6b02f26d422b581583a24bd2be6ca37193239dcbe68c10b027025406658118162124c007580f94ba318cbb7580d970236ec5c457c7aa0e0c8ab08d2b92c020c5290fc33906762a326b2cd4317f934f61e28d432fd120a64148b9498cf020c2d948298e2a2e4463396111052359469e81e706320c548b3866d0e2e1c64b6496d509f20c8c192942d19b535961d783150e8e07a45ed88749a7b487c41496111a7a1f9c3a392b89a7b319cb0997e92d2a5c7c3d2882910425844bf7980d22ce19b443788b90db615dc29a84e92cf61dcc416815d0c1e297c5328a37145e1ec43db8dc71b7609ec15681ad0a8e1aac2dc8a51069e5f1c12a4829b01e58444148c672c26487c6b288210ee65fa4bb783c50d1234f43e488670c5a13a441694ab94be518651b87b1171134f63cd8d3d10ea0ecc1d89461302252acc00d801001d604619393e30c5d34f66b2866d17b621ac0f282df053e1c64191862504e200fc73048298ee63504542980f18ce584cbf4967b0f365c8c1e2971f104258443b98d3d117255bcbff88289a7b183c36d8d3d02ba28bc68c87550eae120c15886aab01f319c67d580d90ea427c33188b8a09f1ad43174c67ac22319c506866f020e1f7c3b98b912f0a350c827976eb01728ec5435809ae3e2ff4b4b869516095846b088b948bab1abc2f385d4ac2358445c857e78bf62e82b08d6112fce57ac3b998090e2a20b452e8c6303ce0c64bf483c50e2e1c64b255809afe25842c03c0a3001d4c0e981800eb007177426585d6ac231c54b0857ab85d22b7ab08d7e72bd633ec3b98af92c2220b43cd88210ee6297c52e97ab1932318c1e28adf17265dbc717868930055846bf395eb0ee620b44109611300b0f14bff58038c6e1894c00d30306455ffe53a8624affb5f84a439108aff7297c64c8b9327022b7abeac08b2fa95fde46789db2fed5fe61c082e906ad5fde25e84bf0a2a15babfac17f12915fce32f9720afe31c5c38c873d2d6a0c62bf7c7452c09)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a403081770b461b9437484550d362efabddc663115e0664be086b10d6a55d4020499997222664414847b0f3e12ac3d082150ee616e2b83c5fb0b595ade413859e8b7320845c08b1115be2e2419785b8933326645c8532185320a54120499993325adc23d818f10521e7c3b98b1115be0cbc4178a5f14ba287c4c28c631c164c8445c886f17762f640a085b317a54c8630090ef10d22eec5ec819515f21c2c3449726a1df2c441b9960517ae2be442783cb05d25c9c877835893335adc0c78999117221ca5e9cb1115be4c841ba8af893335adc23d818f10b21dcc3078b8116222b7c197882f14be297450f8c6b199e26146319033023621d43e487332912074c5e98af9109e0f2c1ba82e917fa5c9c65f835913321a240768c7f16752f4e0ca802b02361b6c307810717a6051c3578061010e2d3459d845514123762b5bc47b031e1dcc3348bdb2d6e0dcc1d39320ad7b2c341978adaa6432c4456f8b3b15f20cbc416884f07960ba452f8a5d14d240dc5288c6311b2072c8469321311d5ade0c78663117219bc822447b9722063c23d83af10521e843b9969710ea1f246e981c1284b0ebc18a4f19820e3c64a1256978cda5e3c5ed447b831e20a43d0877308f65adc45c8c131042304cc448873074a584c4168a5d18c65af4b8f98092e0e5a5ab5bc18f08f620a43cf84ab0f4208543b997bb288620a43b9879f031e198cb5b802d309a1f249af981cb04b0414007581d876e0c52bddc7732f76459cc0e91670aee0e9400d86010cc6137cbe785350f924d7cb648318af9f13e427e84a8af77198c43a96e78f9262e2b5bc663177609bc43a86632542459c43496058aee60aaaedc875062e02145dd447b831e20a43cf87a108f6063c45c88290f42304cc448ebf10de21cc76183a522ce301cb5b544390422e045888aa517120cec2dcc84b0b723952912d01d27223ffc36086c519b5304ea2192a088f71dcc35786630c5e5c94255821524222e045888aa51bf20cec52e8c6308f62e242dc8ed488f714048b3984d0f921f946e98b9d1825063e0c78b9487ab51b4a43418f90522ddc1ea882917221e7c2558773031e11ea8cbd8ad01125f9cb02948688f72e4c5c0944916d656a45a6882d14be299452e8a67198a3264c188a2f18c62864733988530be4d8cbdd418f87aa063c4148b910f3e1e8423d84ab0ee62dac56f95db232e2a949128d9eabb717bc00d901d015637ec0b386c130e148965c094491726297c52e8c993062318c8a08f072ede221c6818fd10e420f149128af888f711ecaed56a9b0ea521aaedc4ab0ee62e4c5c0944916d6576c5528dbf14be299452e8a67198a3264c188a2f18c62864733988526c6340c6eb55db8ee6350c1fc8773105a2e0417a8a5f14ce331450f8c9930622864705982923da2cea23dc4ab0ee611ec8cbcb9317022dac55286990d3636fc52f8a6514ba299c64c9831145e318c50c988526c623cc4eb88e70ada194c8cb447b87f21dcc6a184ab0ee62e4c5c08b6b105a299423d8a2f26c555ae8f698ad2ad645ba23dcb81172602dc3b98a5f14ce287c64c98311432382c8f68b3b310a11ea1eac82907aa2ddaa9cc5d30926624a1eacb8107aa2e4a977c3df279d282601485d59412196a1eac82917221e7c3b983d5315e20b21eac18f10522e443d087730baa20b442183f90ee6297c5328a5d145e318c69093632ede221c68183c525522cec4218b4d2ba6417c2df8a5102b2013c1ea52a98e42624a912c72330ce003a2eacb910ee620b459d86db031e20a45c8879f0ee6183c52f8a6514ba31ac64c9831145e318c9b185d514ba318c52f8c991e6e6214c1745d59086200c2ea8b4d310a60922eac6890db6183c2db85e70d560524c4f418f90522e443cf818f0baa2ddc5c08b930ee6210c5888b6b25522b7c197882f14be299452e8cc525de3264c188a2f18c60a04681983f1e0e4d8c91252a98ee620b442184ab0ee6297c9778a1f309e382cbf38aa48bab063c4148b9117022ddc3b98b3b1726210c5888b6b105a297c52e92ef18c6340c2ea418f916a20a45c8879f0f42063c95486892bb62e045bb85930db608543b9860f1726210c5888adf065e20bc72a8a5f14d233144018805193260c446c8281307e54e2aedc5f30cbe5fcc47e85ad011613448a652a98cbe5aa49bd418f90522e443b9818f0d121abc5c08b7716762d344168a5f14ca29745178c6330be51242eacc991106221c588880517266214c22418f970220a45bb818f116a20a45c8879f0ee62cec2ea97c102ee4aa45a69449105a2994517985f14be29a446c8a5d18c62e4c64c983126c662145888adf304e0cbca8e52a98ee620a43cf85d5116a179c3838e9f8992174a2eac637172220b452f8c9928925f3a0c7c82916ee2cecaed88b510522e443cf87a10ee617545a6882d14be31ac95497c12bd6063cb008577062a5b9c0e085012be6374a0c7d5eb16764aa40c78e9f006157ae09d813d062d3a7e01581e303363a7c01e8161001618c4b7c8508831f180400d8195031e1c1c018857503c60c5414a987ea55318dcb378dd903c62f822ead5db116a20a45c8879f0ee61754af5882c8bab179cbe0870709921754954862eabd7297c64c88290f42576caf586372cde078c18a8e3117255c665488a9312a62aa2aedc82916ee20a43b98b910f42) (ReplayFast.packedGroup 6 0x299451788130fee1dcc3ab81f30e420104a92d525178962de04d80e3316d62ee0b2816f01d162dea0e889cb15f217c8628af8b13f026cc4f8dbd14ca28bc44787f717021dccc54d85b0ead627e071989f01353736c01968327c6124c6e643e787ce2272c4fd89f1139628616f841ab13f22ecc3fc3e52d370f9c02040e381365a6c45480e32be61dccc3f8b92b10b57ccc3fc82d14be613e64c8af9305f4c54588569b813660bc44e855b0c6a2edc09c969ab05f223cae5550b94ee542a071c09b0a0a60bcc3f87010fea2ee407188a927c9038e04d987f305e1e7c3b988bb0aea5a1426584cf092e038a380c5330c59038e01e88bb0a0a2ee431a86372cde199438093e32bc60a7414d80e30636613ac3fd82f0a0a026c408803f007a1e7c3b987c70e4649bc135828f177218d4015863727ca1bfc9f195e311521cdc37d870130060c6c26780e3309f20b452f8c6b19325c64afd9845967e2d446cd8ae2b05f026c4088bb90cbe60aeae5889cb053211442d582787e25f2c0075653966e594cc36580f8c5e1c34bfcc16100815f563268b36af7f07a4a4397b8af7704dc1df57558a4a18d2b61c73d2d8618bab7cc8492ff15b8e31785b302d6578ab1bc71904e1544e1cc97592a253d2e50f8c99146e3d2ab16d6372c5958ce42998a0ac0b0bbcc5451bb8fee225a7a5c8451cee3d2c6d987cb25ea146c1b9812f05060da4473824b13921ecc8dd87b4a887510c59055c980161422a21cb73166a5dc45a35379a302368a9b2cb37165e346458c520996164c5457950438d8605bc0b590430c69464e7aa96332e225634b8987cb262a2c0ca348b08a1df0dd419790c385d210c2821d8032f7d3f5eb3192089d3f58b45e9c62f2bc616ca3e2c10f0f8a4bda5dfc02b2fa92b6e1f386c91135026e04d8b949347021c9bc4929925222f2414c06b178117569d3903c8b7319a4439886f074a459c29885272d9216ca04dc82916ee026c5c844d9934648da264c8271f1d11ee5dd866f06ff2f64439418f8e662f04398409b97021dcc41487a10f3e12ac0c7847b0136132426c821506fe16e42ea43978b5e0e5c2d6498f91ca26d22eac77315be12ac5df8fd72ae2134c85385ae8b731dcc414879f031e11ec04d87a10956132426c837f15be08542559443177e22bc2f988fd26f64e9cba74397a14e55c21bfc5b910521e7c3d0818f08f6026c26487c917762b7c3b984ab09b22a946cf8a5f14ca29746e98a1f145e318c69081cb1c1652241bf85b32166429c0a095a9169a18bc8bb86330432617c36b87bf23262be4427981d2bd2162c861437f8f922a946e981d31b3e297c66783351776046c42c8b3b06fe11545e0834317b223bc8958873131e22e41fc83968b7320a43cf818f08f6026c26487c91776046c56f86db10b21dcc3078aa5066a20bc52f8a1f18d6382c399948926f6074c59d8455178200a42ea90aa89b308543348bdb0fca16e456d8aa11b3e297c5338c6b199e247426c44c9813611ec41487a1042a1e7c3b9826f09922f4c5c08e9f15be3f5e41084ab154a2e245df8335109642ccb714e9f89564dec56f8bbf90422efca214bd3899220a404d847b031e1e7c25587a10ee619a45c085b99042085456f85b9177f0fe459d8aa517120cd46cf884b14ca3954517904289b32a8419a86370cd22f6c3318b3704e62d9c0388dfd24b2168c846903108aa237c47380190302033a264c26f031e20a43cf8bbf09921364016802f0a025814ac8975489b31dcc414879f031e11ec1378bbf2b923a7c4168a5f14ba2614631887521de2b7a264cbbf04de063c414879f0e422f4cae4982b09921364b66437f95be2a945b58b3b15f2367c19a8071109e0ba452f872d206e184c63585830b0a072c0e9837f118a2f04475864b0b452f4e414879f031e2efc04d8bd31d3f22e44374bd38e421abc2f396f90c5e4d9474f8708977f063c5ed866d0cd218dc04d847b10521e843b98bbf18f60b7c4168a5f18d62b7c59d90ab17a53b9e13192f697a72b7c5528b3b066a367c0388dfd14be208c4138c6b199e40dc2d181c117820a7c6d5826315f12efe0c786630cd211ec3b988b917a627be3368bd710e1026e04d8b9093332f6c43382df08391456427981d1fad026e5c088290f421e7c0c789992f7611ec3b9809b1712212c28a85ef105a56a4c07451590521e843cf818f08f6266404d8b892f761dcc4168a5d18c63b54344901d2b51026e04d839f18f63e9c336850104de14d426c886f2d92106478d409b95be5eec3b9809b0a2a17ec2f7882d2b522d34ae98a5f14ca27bcc0e8a2f012a2be43ab81f32f79145604d97bb16d6006c3b985150fc62eec0c980eb01d2021c09a8095167620b452f8a6514ba287c5178d211c161d5484b8479169a137c653857a8a2b1dcc13788750cda2f6c16f882d14ca28bc3ab875503e611e412084df1dce4f542bd85550f8d026ebdd8b6b15be12ac3b98803100a2efc2fd85ef105a2cecad48b4d2ba6297c52e8515143e31ac6908f93212e21d43e48bbb1ba6522408d81d317822f2c04d8bacb03b213c7ca4bbf900a200cbdd8b6b00361dcc5df88751776064c07580e9010e025459d882d14ba348484b8dfb16992efe25587730c6e19a459d8723105a297c52e8a6718d6348450c8bbf012a425c5a68721301302940074bbf81ce)) (q (ReplayFast.packedGroup 6 0x20a2265d41b11390b36c63882c81c7038c04d87b92d2e2b2c16698d309963afc317862d111e156c96e87a50e7204dcb5f47a58f720b34c69809b01c65a5c565893f0f4a5fbcbfc95af0ee656cc52e8a67123a4de4b4b9803012a02acb2044cb81c619b45ed87b9059a634c04d96971596132c0f483b50e2e0c6c99195e30c69132e3b9893f0136038c3dc969715965fbc16698d32ff256bc3d2866d0cde132cc6395b28997517c6e684cb2f6924fe04d80e30f720b34c69893f1d7e18b4447855b2dd924fe04d80e30f725a5c56582cd31a656bc3938bdb0cda19bc0f28717264618d4af18319127d4c8e2ad8508927f08543b980ed27c6342449f473990ea28343a39884859b606407182cd0c5e026cb4b8acb26461c6439c887524e2017496058c7a6f22972c60c02d0a11606604d82cd01c618bcb4b8acb0ee66062c42c135063560de5b481851545606610a80ed2b5e1c9c991889d2bc60f1449f963783ce0c6249fc82d1a82297c57c8987133a333c56f8b1105d20cbc1ba8da31d02623c8f9835510a606a415181d704ae256449f42cd81c6026cb4b8acb059a2f6c3f495af2c0a2254172886b0e7a58da166cbdb0fd256bc3b981e5112a227443583c52cca58dc16698c11a822be44ce8adf311e2c42bfcc66917a55a5e33188a11d7d50664298b88a6f32be4815d41917112b2e3d087b901c6026c3b98acb26f2228cc428ebf114640f431b8bdb1ece0ec4b4b8af9205620b452f8c6b143e2974a0c8add16ea2ce45a591810e654de63dc8acb0f424de4316855b277e4f3c40e537995961e843cf87b901c6026c3b986370cd22f6cbfc8f672c9e20b452f8ccf18d6297457c941916ea2b7459c8b0f26f22d2abfcc6690ee66214c0180ab318a0254be0c82d14ce2474b20cb6b16762c4456f922f15492b2e3dc80e301362b2cb2056c3a3222a92565cacb0f426224071564f876a5baa565c7b901c6026c56596418c5e4c8c6fb92710222358676188749597038c04d8acb10ce2252565c0e301362b2c4518d609597026c565960587e62272565c09b15965536020932387ea2272565c0e30cde2b2c84ec03d0016140c088863495971dcc3dc87a101c619a457c809b113a0f1444a886b007a09bc3378bdb0f3e37dc3928111037e06e431a829f27aa155c166823f09be20b452f8a5d14d231ac667898511b24c8c565909d0bde506656f95d32c654276588988f06762a3a565c89d078a4c8c429909d0bde2b2a991cadd311e2c3a84ecb11311e102c84e8ad6a3e30a6409b80308f731ee438a87a08f731c543dc4857826e18ba3dcc0e301361e7c42b88a10cc65f048d3881110265fe431887b924c5215e42b91f10f8218b290dd8190b5947c604d88571022553442b80e30136223c33787c12c9e0c8a8bdc0b30081215e071809b10ae41f6451907ca10f146cc1b4dbd865e2c4242bc09b01c6215c60998c523e22272565c637112a227443583c522f5215e04d80e30f3e36f453488d914be215c52e90870ee6225444e83f52d862b2c8f8cbb928392b2e1e28985199e31ac31b8bdb0cde219c435963504e61c8c0cf8acb22f647c45818acd160a0ba490d51f1865e0cec5688ad3001e2a3c6ec801b01464c8a8bdd17b16062b347e38b04a2f709cc8bd8ad915ae2b44569857f1bbe46947e28f93089a58128bdc2e91b460dd4c4781c106ae0b34a0c4acb98d62bcc5788aeb15962b9cb2095c51f2642ac89f832f23e245ea42bc09b01c6421c44a889d07e60fd442b8f23318b2f6cb17c86b2dd5215e44e83f507e6297c3d4885910f2183c42b962f113a0f1444a8867283a297c4c288250a0a18d43e380ed04960d54bc0cb1106ea2b7ab61c7212d96600a42bcccf18d6287c412882315e62bd45788aeb15962b9c42b832f1f2652347c788cca10f19a43178e9f26225b4a071cb930136421cc6280e3318e5e04bae98d31eaa36f438b8a5f19325ca4c6486370ab65b0cc6ad6010a115e0684398c52f02631c04d87732eba634cad98a5f193257ec31b862d0ab64efcc68d2dd0641421e04d80e3318a631cbc08f552fe21dcc57c8895113a22a4ad983c514be2b7c688c2e919322614afd90871a215e065c998c72f026344c69c03d00762072c68c0e3318e189439e978131a20c6402c95e3064618d42ad93beb1a3026cc62975d01c6631cbc0862515f23d543b98d4131a229dc1e298c90646156c73057819726026c44a889d2f02038cc6298c70e2e634c0b594270c6a198428458d3a836026abc0c3c5007e00f4c62809b1152038cc638f550ee61c6439e827115f2634418a83192c0249ccaf181410c5e00c431b9780b1a3350456f9663130e29dc42f90872bb1633e4549298b19759bc317545f8abe517ac62d8c7318a038cc6593bf103a0b1c31283291cc3017473086350a4a18bac66c7170a11632ec6398c501c61dcc4168a5f172632642ad803d1eaa632639e86350c5a578c31b885f06e60c6cafd578183ca1dcc4168a5f1932217c39c9780b18f1c5407158c5b056026ac61c4972d05630639e8314b17b18dcafd56378e2a58dc14f5885b10a2262c5bc899313f0b24a9b40e38136038c44c8895059254dc40890f38ab618d43168df721e562161649043182e517c02040e39726026cc4f88a90ee62e04c42809b01c61dccc5b98bd105962fe74c8040b17b) (ReplayFast.packedGroup 6 0x574cb9d95fb109242f23c4d04301c60abc3cc962089a32b7c57c8b4d16762b0c5938977154911de8578d18855f0abcb9880e308ee410c3c4879d09a2577a3c4c0e308ee6214157cb9316ee410c07182af0f3a11dc26895df0bf22be45618adf31e60744588832b248a1e2467544d18cbe4dec268918d18fe058474f42af855e2e4a3c4c6370f9209bc2d642af8f122d345bb904315be3fac5938af901c611dc3d182150ee60abc68c8a2b143e326470595fb0c6e18bc2d685b30bfa429a157d8f307020ba442487730fee225444e8837078a0fd4b1685ad0b6218dc030972f131229dc1578975145a2584187875b0b12162c0e589468f132e4c5bb80e308ee583457c8f45208649ec3c48adeac1b197cc7e8e9f22160d223c4cb9516220f2c45b8b6b2bd23ef45458aa511b20cb43c4527b95f21dcc92a927b169a2e5459395a931062daa93dc62f1d3e0d24080810b221616b441b927a88ef11dc07190430ee663ccb98960d114a2254c01879d308a2bf45bd8ac715c62c54c5b9245102257cac22cb7715f2574c5618adf162221249dec2e92779600e5c987f715f22d34ae98b2715be212468c82e9215d5cc60718c0d300617b405880b30ba6125c2498041001e0fcc8334c0d981a038ab06d60d17262ddc3ce8af915865cec56f8b1103a20cac675560d97262ddc7ebcb4d16762be442498f48df32e5459d8b2710424fc223bd73101c658343ce90430ee611dcaf986f90bd23f345c98af91fae29dc5388a2118c6603cc6d8b7cb01f1cc459d922d88a62c9a37cd5f3172a20845bb8b4d16762c9c7f593f088ef5cc4071960d0f3a48b4c7b84770df15cc6071960d0f3a4f649e986f924595b6659d8b77164e5cec7c38adf2bf6114c0388a7713ce168a916c0e30f3a410c3b996fb32061b6cb6c8b9309732be47a28b4d172a2cecae98b77164e2b7c22982e9303a3284b9884b915061f5c28c86571fb248b2b6cc8b131ee5b642bc92ef301d5bee988862d26761c8ca84800eac1b410cb1046f98df25832b3bcb4d16762ddc6c28b26ac1b18dcb0695f31eaa410c07196210f3a63245c98af915be0ba4b3b560d81c64f643ce960ca7b357cc5c993d916ed59deae993ea9e3f1c8c3dc85dd260a157cb7d46f981c659dc3ce863720861be478f98c917265cc67a28af92e6229dc56f82e92c37574c4b04f1fa7ca640cc82872131261c8c007950926764c142af94448df3038cb3b879d0c6e410c3b999072cde632433288b105be20f461086f90dfa007c04995750846109439083c507c24c8425380410e4607cc18f8f1f001e017c3fb80ed0eae28ac6358985308a3d14b0d5845b08a2aa2c83c0e30f3a4f94c8199050e42624c1f083df008214143dc94450abe1772c82c5330fe9640ec788b94b2032d3459d89eb154959de3d180e32c1a17fc41e86ff0e421c8c960800f01461ee400e850509be02c4254560da086577a879c1e90631410e07198ef01c643ccb3b90432c1a1fac6fb826f177e63fc39281bd03720c94190831907ea022405a58ffa13a10fca0e98fb8f720c8ab06c72331ce1c843ce969f2c1a20dcb0e85b0ac1b583444c5677b1f61dccb3b8b92b1fb197c2fa85acacef59dc5bb58fb8e46639c390879d2d3e003cc7ccc67010634fca4350f381c643ccc77c7992fe163562a785210af1632e9ce92c0ab4b34bc9ac540b969a574cad495a4a1e72e4c879904328162dda821c0e331961e74606d8c7106e226449f889520864f1460658cb81c61e8c2f698030ba61ee424b8493276e229ca13872331aa3cb2a13d6d514a5502e87980e315f2509c3ce98cb2be64f648c78b1117122e543fc940ab197509cc6590f2b1cb114c59658cb81c61c8c3ce8721001e5424058933b094a0c9431a803d046a578c18c5427b1ce632a879cb9331de509c87998e516ed43ce071919f114a225487993beb1cb509cc65c7732cef63945ca542796ee63bc0719427233e2294b06c895102659daa13d8f901c6639c3ce98ef0ee62d3459d95d3164e3fac67998d7284e2f1c051807b064a08d418c54279e8a007c39187212c1a599ca1380610c6e376467498aeac1b0fdc103832526425834c6558d786460254c6b58f9b1ce63bc3918721001e63dcae3965903c601fc01858f78a02198431658ef97262ddc07198ef172a63dcaf98f550ee663cc8c98a7714421ccc0e08319062a01841b98dc3969a2cec6e18b6ab1ef63bc07198e70f3a2be45ca8b7710924de45a68b3b31eb2c9cb9d8453282e62ba9bcc8a711324de444a58f3914e35525f0c1c117c163be071877331e21e74c7398eeb1e32ddc43c8b4d1676563c59395a91be163be5bb98e5b1ca2e224bbc2e912ed63b64b7896c99e7114c18b831500c2070467958eb836a003a694c4851a5163a6a8396aab18f631c2eb58e78e465d3496087212da9621660c9885299963963fc97cd31c728ac5418dbb246e63860f983c50641637ea348ba90e6163767e4938cb1b72dd4b509236b1b329dc77958d7b0b645b2c64c5e9199a631e2e99885a6761ee2c0ccb530ff22d2aa0fd41f15c95bc659287f916595afeada8b7ca8b72ce43fc8b40a8371f7c437537990262044b4d4dcd8cd23afa49fc895127e226256dc7e70cda21ba565d8d315b524fea2f93be8f7318b4a2d86348f4b4c44b78862e81c7038c5c8473980e6))) (q (q (ReplayFast.packedGroup 6 0x1e2445588ad3206038c31b886b1c1661146968b9510422be45c08b3b2ba62c445c495a917fa3f6c54289e7310561167058789097221ac456990301c6611431b88ab115a2e5457c882116d62c4455295a925ca2ff2c08c5ed0bae60442e94e0b89721e24455990301c6642c7e4883f0c0a2b7c57c82e91c15642ec8184b90f1222ac4569909972a641e57c8b1107965752844cb7715be2a94593908915853e1e7c38b7cb20712e40719901913e20eac5bc30b2f2758cc4b8511586ea58cc4b88d888973038c88a84b90bd220fa923c77f158d12e688a84b901c620ecbc992470e3220fc2f88f35003e624496085cf2f6962460f38315082e0922bddcb270efe2b0abc9c0e3222a20fc2f898b7248f2e4c88a84b901c6491cb068f352f7620fc2f88b3b16d65e4c57c57bb8e2a12e2bc9c64d1e8a007c5ca8adf104257ec1c082e914ee29c44ba8c63154a01c418781c1189e221412283c504061c5cc485247972644540718b3b107e17c457c8adf2cc65e4c1748a772f7625d492357bb95be0ba458891d31549491e5848d891539445607191151e3e2e4c5a680e3097244549238b3b2c1a5eecc7ad8f731ea2daac7bc715104163d62bf8f450c9a39d45428a8313ce258464c988306e65cd2c01cb6b2e7656a4c7b8aa49b6b162c6da57bb81c64454b068b94a48f2e4c5a68adf15f2445407184b91076229c7a288b116762e5438a82e910422dac7b78e74a22b2e4c88a80e32f7620ecc66883f23e2491abddcaf916225eec07184b9222a1c54c0158cd8c0620fac01d66316762b7cae982e9172a20845fe883f150a2a0c301897523fa362455157bba22a22943c442238796088a88acb9301c64454b0dc8b71075445625c91150e2a600cb0d95e306320c5c0f497bab16f47c4b0dd61b0c5d600e01e98d3113a05ac31786350a4a633278fc8b1107512e65c984b91e3e17a4b7a58019162180c42044b99e3e12e4458878889732ddc5c098011e3e1b6c07193e10f12229425c883f0df6180cc5b422386f60ba411158019e3e17fcb7ac0e3107d5b660388aa49faf058c0cd4a639df2298c1ac4f1f9e3e63cc7eb560d914e20ea7ebcb9316ee2dac071883f2c1a17c43028fd6ac1b2e04b068af8ac3718d49f2852528de50f4343560d96761934b0680e3109262bc53b8a2113ce586c704864d164e1ddc6128be120e9586e59d864d109262bc53b89e72c1a586c413988323e2167c0308319053251bc317561b9676193442498af2c3629dab06d11501c63824c6385f116762dacb068af316162b64c018a9eac1b1934b068a772bf5583632689e715be4f7cb06511596d65bd459d91152a735eac57c51158c9a5cbc53b95d112c13c7e5b58f1f116e1e2278fcb8117263c7c07191150b6e577cb6c85ed2183175c2e995390166125c8605115972a63c476d8b3b0c9a2be45a6869515be2a94afd900b222a29da78fcf1f30022e4a78fc0e3107e17b49ec96fb01c620fc2f693e5320a3c7c2928687183a50f2c00cf45172a2cec5bb8b4d31ea1a54a0995e92ede0f149888723300163de8898e74b1eb2e5459d8f45169a1a54a0995e92ede0f14391872106465b543dc85252cb1088e196807104460a02c6dc7772d5d6326c0e8a82a3e3622418b83192c0247c2c5bc62f31120c6418b974d03c65eeac44c05b026a023ac22c83f0bda61122b5c56b1291620e4138bfb97f60c5ac22c3170286023c0059509016229d42528325058a00f41fb580385d2474ab22cce9244d5836580908315254efe2298c0c8f13038c41d42af8efe2af2071c0e3055e1e247448669106e16bc31785ad026a09bc5dd974e8f13038cb068789055e227c3cc88991cf21c5438c93bf0ab61ee4960560d8f12038c157889f1d7e038c157889f11320fd473c960d2c8a4efab98d677170158b65618af915be2c44bc0832b05d26402b06c2c9179d410e00593230c69215e3368bdb22ce0a6c438478981c60abc3c490431156198c6e7886f10ae2832821c0e30f121e64821871924f71c5c85ec00f215f02c496050438f2e1dcc38a940aa00f427c56d91669f0f2b945968ac921122aaa705caf9172a2cec4278f0e93333f8c85f498997b619bc336979f18f60b7c4cc842507c206723c4c78901c60abc705879d16762ddc56f89891156401a4c4caf9172a213c1748b2708a6038c157877316d63c3c2db98c71f0e20dc0388ebf0c6e41d44f489ed17e2236439890bf13113c3e5a695a91d3f3fac9d94e0b8f125882606cfc10b3926263e4979f16211e263c48b808e0322ac3318dcf10de459c29387008f131e2460680e30f3a26245bb4c0d81c61e7415798c7106e622475f498981c60abc59d8b270ee6574c67991670cda18b42808c071156502a4bbc29b0629251e4558fba8f13038c15784d131ce1e8c3b98af9172a2cec5888b8910422ff45428d25145a60346e381f308f20c94a29832102de1e242f685d28f1302545a680b5212e533c4558b6a89a35e7c4568cfd0a664ae414d8bda855f2e045c980e3055e5fbc268878931e61e5c3cc90430e2a3d5457c8c0d01c62b7c1c082e90ee62d345618b2716220cac4a388370b5a16c431b80611e1e5cba4a3c899112a0f143fb8d1114563462268c0e3055e1e5c3c48c0d20861e644a388a5184213445c949479726038c3c49043055e1e5c6068adf15f2) (ReplayFast.packedGroup 6 0x49162df90bb22d13eee42493152b12216a7cfc1e726113e5e16388969e1f21045c84e9f8cc622aca0d4df391623b2a5f3cc3f2ee1298e082814690832e0457c92b317ce1acc3588689108222ac531967516763eecc8e8b4c94c722ac331886f10e60a741b982e905ea3a941dc813d1676298c2bc87110c062d3474f884f165a64846f94a6391561f242ff8f0f2ba6298a787c7c9109e584c58b87df16fa49145648d638f3a20e2531c5ff16760ba449e8a1d12e23bac61082e910721e5c6b18e11323e2ac2420d2b317ce2e4c42482f50d6a1ac4359868914c62cec4588f0f10823e5c7cf8e9f168e1e64add4f9f9dda1e5c6278b7c9f2f3c3c4248f970f321e7474f8b46908322c4c008f9710821bc42ff801f00820b742118cdb048d3a7e1748e9e9f2f21241c082e905ea313c83b8ca92ce53c3e42482e92ba624f45288a71150638bc99591410caa612c5ca4a6385d21b6c3078a632f262d4c5828b51109e4fe41e583750caa195c8768a85150625d44b08c99130a16142c185971df20d5c18788eb035223126f9cb171b122aaa6b1cb0b1b122a7a531c2e916062d0459f8375109e4fe41e593fb21da147c5418c99130a298a5f3cb8125663e5c5a68af9167615fc6b182e91be62f9cb3a943b2f3e584c3e4893b17e23c3c5bb8ee11f3d37ce174857f1be659d4a1d979f115a584c3e4893b17e2649c9e0cb771f3f38445614be78d120bd48698ee117cd37ce5c9992316d5358e57c86c70d922cec3448d63169a229c6f9967518a239ac3b986051f3d37ce5b5857f114e37ccc3f960d1cd6225c3b986050fee395c2428b2a9be715fc17488a707022124326893d1be629c47f58863017a01047a48df587ca4f026b1c8a70d921b1c344992b2876358c7ab992f103a37d2c97d79f287659d445383e5112e0af42108c7b2556149cc96c6331bee49c2c95cb4d05d2229c2bf804130fe225c96e88131eaa29444f899298fda417ac91c2e90afe212449e89e30c9a366c5524be785d22f9c5cd992316553e5e7cb8af8b23b2ddc9f08f9e9f2f4acc59d86891f2e2d34bc9c57f2f262e52770c60500361e747af86d702e2059c7705793b1925c9a7cbd2b3167664743448f97169a15fc1749793017a3fac6f9885322055e4e5c9889f1f7e20ec3b98f9f96ee2c9c22997711be23e7c4f84f97a566647436486c716762e4c44f8f97213e0dcc5a6889f05d215fcc948a930082649c9e38ab1161e5e4c1be59299f2e227cc9382e905ea2a94b168d890c6e25c443787df20553e5e588889f324e0bd45bb8ac32c5a3e5c92259279dd66496303883c9f3f287c7cf5923890a213c9d9592192e23484bb8591f86ea0ba46c48a3f1519647657c8b3b2ba610b45b5591b8a5a15ea5f3c84905d215fc2168be71be5646616f81e52769645e14c874cb22b0f24740591380e6193c2cf591180e6167a953c581254d23a640088e8b0c321e4aef55e990f257a2060c343018153e605994f89313198c4c457f1a79e62fa08bc009022d4b4e42692d2a15f002485755578cd2555a61cc787187147260b991c890db21b4777568d8eee3462a69c7212d194b1e2c094d29ecb4aac7b24d7187464b1a4f0c8af13c235c463d42298ef208a2847c32d211d4fde42693f69fab1ffc7ea5681908661826bfc8511afd52c6b4085ac9e333c640185415821e50526e2c8791b8926264568988a9371c4cc774117a936045a1a0c48b06811bd637a94b0a43719a490d57898e265fc2b5dc3d92f11555eb5d984499971e1c66551c98076555a436c86d239151fe017947ea6c71dd49b14d078c9e341a914c77f2451031e17a80c6b0f32114c3c583b8ef260ea76cc02f1db15d3e2d5974ea98b21b4a624c0f908a303a645c84d1915534e42394d2a7db18e49f6545d8d865172a2cc3ed28b14e261749388934719ac4d158cf8d7e633ab03c2e92c0d5ba62ef96e8ac6b58d498855d990925762a5ec6bf29793d9614e8f64b2171dd4419554b8d72552aa3bc53328ed640e108906cb08b19a42d6581f8a1e607aafec55d2bf946e628791b8a5570a74955442d85d21934424842caf9f0f240be91daadf701cc3278dd8a56712e45c850f1a6e6080c1f994f6a1771a5c494c17d0dc920a6035857f1f2652340e588290052239c4e989289f470f3440288889c171a5476a4701a1765cba25cc4b921e2038c3808fa31c161c547048c1331ce6314b7d4cd7ae462c7c5808acf19ae2a52380d43b1156198c3808dcf10de3a945dd8137027a20e4318870d0bfe14142bc4fa3897243c4a1d99111f462be45c0884f25653e8e0718edb097243c438a84ab3222640ca1d8b6b15f22e0459d95d3169a2c4455295a916ee213c0c290ed150a2a244f38d2512c228647c985bf05de0bc43738ea909123e8a878c0e321e234b487884b90f1222ac456990301c620fc3028b951702584c959cb6b15f2574c5a68b11164e0f2c69444378c5a10dc3a687e7257143c6c2290f1256618bc316940d00ba1892a06c5d7281a1772959d0f1308a12e43c488ab01c64accc85523588f248d2959c83f0c5e18b4c4493d506320c5c0f3874322ce5f3c9595911b2062e5278ac8691e2a459a878d0f1308a18bc3169889087e1c940dc8318a1e312e43c488ad308a18bc3168df7321e00ac878590fb21a21d409b83b8b21b149c3f758458972)) (q (ReplayFast.packedGroup 6 0x2723a9cadb017a2cacbd7838b240e1c5459241a7842a566c8808071065a06143a989e313da30a448f897b213248bc06780970032237445e82eb0eae069c7024753a20206141968071042a1c9c3a989f513f228bc48f9099269d44065558e0b0e2a2a8a3a9d267042a1c9c8808071065a06146cd8cab0c6e192c3a98a31123a033c4c795a904311d4e3ab81f3064218941f48752a2034404554559bab36278c61489b2ab372b6c5529227172508961128b10a24f366c6558097224d4f7e242875d03e64e4a9a7cd9b1956033c325898ea2032aac84b809506461c5c38c83e907d6003cb13810f0cde024c02f509989121d524c7c019131e11626d2cb6f15524f7c91749b39b4a4e4a112cadf220242649a78b6b031e2cec4d9877f2b3634944f3832b12ea246c3938aa52b9e5904ad48071030a366c04b82190c96116406789ad044a22f41758e04abe302f4596534fa202426459d818f042a26ce5b58d250afe4d3c69289e70afe1c9c4158aa52b9e56a46cd8d930432192c3c58459136628ca880cb3b031e20ac2688adb22022b7aacdc0bd2f754406692857f220202f47f593f58b8a4f7e04a8f3aa24f192c7e15099a24e063c59d90991a4a15fc9a7d5a91b264b5e05e8b26a13328b448d9641012a4262933c64d244e600c55551279676063c41584d115b6449c56f52458d920fc444c5127945a440405e8feb0ea944065c98b6b13ce4f7a84ccda506492b6e44f909f144f2b6c5eb418f95be2ddc0c78b1092af0604372418f831e2d323a9c3eb2c4d08a6917912720bd063e59d818f045220ac2688b812b52440456181d10ef21d4cbb892d718491d4e1958b6b2b52341c5ca8b8110b249144ce8a17150a382c5c4925d2bd22224412875325fe409c28c851f24cd1d4e3bc81d1065615fc70889f7143a289451383871a4231dc4ab897b0b7e3e4c702875317964d3c84c525d878a532cac2872117b657c2922c77903a20cac2bf8a2113ce25444ba8d250e6a3e4c92e9097089a01ac03880951f5e237c00b832503e64262880c18f16762dacad48d0717022e542bf8215248a267450b8a851c162e249fa8feb27c22c9c2df8453205a27c44fa8a1f18d627143988c25195612f41429100a7eb063cad48b81172a3e8c5b582291056134425593f51112200ca348aa5030a3cac28b83871bad4fd63ce83c5107e532cac28323064218145ed85012b3602d41039626a48b08542bf8d251b262c9c922879d1db62a920c7cb7715be08a441584d1113e27bc23d87c916222dac0c78b4ca48b279c48d8975211d063e59d818f142e227c5c08b89248a18dc439837327ea3bac561832b03a23844513897b06223efcb6c53f5913e6474593868927ea1fdc73c52458afe36149228ac31c2228745128a271852348463b897b322642ac3bc8ac30afe5e8422a844d188655e47d78bad13b205f434b856d0dc549167759676831f227c2bf89e7322625d448d8a211702384456198270c6e21cc1b9818f0eee4f848479244831f38445618731031e114ca409245164d609e6cd9677248b3bb455249ef93de21ba114cadf105613441a18229248a2e4ac01d1951a5e39d2114c229172560061f89264845308a45bb51e3978e043c8f14229967620ac268822917015fb68a98abeaf2700ec3648475304d51a63028cc084532d345b58b112ba6563c1148a7728d22e24b39c3672837300c93280412827099c67f8bc6a4cb00ec364810d2f965d6c00784758a0e11d2114ca2113ce25446928a2d243a489c7c99913215611342298aa5164e18141f68323107e02543ce905f24ca2b0c34b832b04510d9e36392190a0a20445db863527ca64141b387c6a48b2dac5ca8b3b16ee2e045a6864d10864914a098ce3216a0564a0d8a16a48b15fc42192450682504c6718e75056a264a922c6950c9a15fc4218d8b14ee29c453d89e71a4a45146318a1921563e8c92247398e720c22ad2c03b021a18bc31a85251e524f94343836f02865054ad28509001a09b2ad2c5072fd94ace4588fcd2a0e48ee19086f124760102787caf91e1e2e0495984b90d125c9c5428d252b4a2cec5939771169956962ff8a0e9e1f2b7c78788ab0cc621cc8b38c07254212e435a992c9e1f2d3425c86b31e1e43ee424884f17353c3e59d84b90d621ad434492b317265c9c5418c99150a3494588804106f6582c78782c521f60c92959c4b90d662e52268c4d117213c3e9e7832320ce1c84a1344d1a5663c3c5c08adf15f21344b398b93169a2cecad298f51729569659d884909a212e43448b6b172a63c4bc98ee131ce5dbcaf995a4af272cec2688b6b172a212425c8f470da62ddcc019413104257a439183c506461c840b880412daa473c98485592cb218cc93785330f8d59ce25c86c70d9256ee45383e31f2f0c847cb8040a5672e0457c8f0f16762d3425c92b30da63a8c5888b6b172a0c8c42783cb19c60254542941b9a4a425a959c4b90d8e1b24959941b113e2b4c02095bb2cc70fcc9e7541b8d12227c56f9007283656ee8038c13299e4e3442b974d10e63a766fb8e9ca8373bacc8e52b397262d3425c86c90d8e1a24959941b16d5562638a98e6a83715fc424864d00820fcc19180950b8627c4718cc6b193229447189882a56715fc4248ad7159a0104b31864d0542217c3808a7714f60bc41778d251432) (q (ReplayFast.packedGroup 6 0x24a730c5d30bae39842ab86349b875eec5c0447b831e11ec42c87210e46003c6e198669f93174c99d862c9f870af41234d458156351223dc18f08f62e4a7e0cfc91ffe1f16360951888f711ec5e3810f1f82329c1b798650f8911ee23d89ee9f8321ac5eb850125c13cbe3908723001e29d46e1c10f01620fac6538d2399b60c9261bc5f11f9202ac36093050bb12b2e09e819c831f063c5a644d19f82366213dcf2f132908a63bb8cf2831f063c41584d1045209ec4538aca84f709ec1148c37031e20ac26888ad274e5e7c5ed82972ae508a613d818f10561344a1d8d23114e0d9c8f182289a47063ca1d8b3b172620ac2688b6b07f20d0c1eb8ce7306a02542858b950c9a210c34a909713e2349464c8a17150a399c9ac885f0dca39d4671948f029e0ad44c8427b831e348c41584d107320c5c68a81e91d92370c4538e6b07ba5e5406e827a9b872cec0c79675105613446918399062e1c545c995e700c22dac3268dd913c6318c5ca86952edd2f76421864d0d2a221c5ee8dd89a47063c38a8d23114e20ac2688acb87ba226444b8acb0d8e369696e93929a472e0459d818f2cea1c545b595e7172a15fc410869511062a1454189e71a4a326484b8d930b7e1224691864d2c462b7c6ec82ff1edd348e34a857f0e4e2b8c5c68fdb05d6449cacd8aa891ff0f1412592c4831f063c5a648df9de22a0a114d2450081063e41584d111be4e4c0de818f1056134446f93931b4a23fc1148d232be6294c1098061057e45241b98b93171221146e14da591be20ac2688da51e330fb49b94da5831e23fc11488df105613441f693cf1b4a09b414697de9b4b20ac26883ed0646348caf983712b0637dcb7691cf2d2618dca3497309a470e9444f887310ae0c5246fc8ff0452237c61bcb6b1676579c5ca95f310421a545f5c883150632649ac8b9291bf237c0c7882b09a20e9479648df8452063c41584d117d622dc46f92c114a6533c98491cf132a30a6189836e91bf22dc46f4beb845230a441584d1031e0e9418a8b3b03da0a6c680863725825d3404a80612b522faa614c8ff04521c9441584d1031e0e9418a831703c62f6c8ee97d331121a243698ee11e5e2e549628821078a22245428d25167615fcacf4be990422222519c3eb1fbd28c62bf8d2292df01ec050805e91ff08a441584d1031e23fc4b7967293e75e4c020497bb00201024b7c89f182523fe114882b09a2063c39087230f1622dc46f98e691c726540f6829925ed237e7758b9531e22e023c5c3a50f163b9c007478b97b634043f18f188ea71c840074229905613440c782290e2a0fb49c983230e2e1c6431296d5021e3b648e283708d274aec018810723b9192e95d92bd062e07a4c4491dc860f38c454142298e2a20ac268818f034e22dc114427ba0b620ea114c83b0ee61e5ca054225a5764af418b81e9010a00c20d3c715074a1c6418a97d7141a041c8aa418f969a2e045b58b11105613440c781a7044a1fdc59d822917262b7c1c5864d0afe535c34486c70d9201048c491e3154a2e2405e92071fd627ca114cb3b034e08a45ca8803100a2b7c34a864d232a462453b8a7b13ce349450c90ab212e42ec71f4229905613440c781a71726089656d98f71729069e58881a716d507ee8ac826c834f2b7c41584d1031e08a456d81a7044a29dc50b8b3b0c9612acbdd84850afe2e4c1c5864d24be217c85d882525ce34648e98693145628c4635896f32264ca490e90ab1bb21714222809d060e243c4898bcb118223b413d81fb11fd192e0c78229044a29dc59d882b09a2192c1c5864d10be20948e992d71549192e56d8b9284530894542818f04522b94705871515b908a60c781a7167608945428a7710561344114864b0ea639d4923897a8ea72e6c1c5864d240e1c545c74229967608940c78229150a29dc3a988df17361e2c55548df9cea2e4a3a9d5f11cea566a114c225150a20ac32584d0834f2b7c0c78225150a29dc50b8b3b105613440d382290ea62b6cac78b931b16211488147538c9615fc46f8d9317d21d4a46fd5ad0c9a362c38a95928ea71d4c326921d096a1b823a9cb9b11061c54adc464b972a56a4705888924ba2e22114cb3b044a29dc4ce818f10561344325875315b62a9411489ed123e36943c5c64d23a620946c54229954a085439382290d12366c31b83ed17e64dccbe4422984522a92325c1a7044a2a144ce8b3b031e20ac2688c29220206141968071042a1c9c415864b13da247c067801911c628cc3c5464b9b3618dc10a872704521a24bed42299b36192c655857f3226061419680710452025c7e180cf131e237c61b82189f87246448b8ccf1a42086422c8fc3136a0bac8f4802891bf00644c788dd11be0014244894517961d7c1c382a503f930a60c78225150a57c434a80bd0e2a62620d3cb3b034e20ac2688c290afe12149ef8a3112de4fd2614cb9512f71a5497341a79676063c10a8225150a29dc41584d1034e02dc3a9926713c630a469095f10afe25ea933c82b09a2063c59d822514ee2a140d387532be21a5444483c524ce27d451798a8ab3702f4595534fa8d22c9a933c82b09a21d4caf886951f4649a405b857f0e4e425c2df848b091223b447b89131362027403590ab0b42192c22c497b8d2a425c93485bf1f46122c01c88ed0eae252c48981fd0002) (ReplayFast.packedGroup 6 0x36949c6873d107d36960c7864b144e1c5469886f70d6a1ac438c92c10e2e473c020863307d23f041e1c50922b20f0a698cecb0dde3cca37bc18f0c96180c79980210ded289e4558a2710e51bde301883d0dee03a4607c0a30c49192e0c78367181e34c4af9909f031e192cba08ce7239e18ba698c64b07ae3692607c64b031e303c330966f294a3b9c5e34c37908634c2607c18f0e2a192c4588bf32622003c1eb883b26e61e8a4f7cc0f1621192e827818f06ce192c5ca88212be6579c5c989ef230a0f141f48c37110a2a0c64c960b10b60dcc31b8f2d0c5a5ec43925185a09e192c6fb818f06ce5df4af9843f0c5a427e31b9730a09f063c797c3671a153ca6421888515063264bf24d0b8e421c8c007810f2f96342c31a464b9b4a0f140c797db0cc218dc1b387152bce1c6432597eb1b9f5f44541464b844a192a6d2c18f06ce347ebe58624986f20844428a8319322c445c98c0f9e722b7a5fcc14f080d27be4c4818e88eb11d408697cb2eb6003a23ac03b007a11d24c4c10d07d64564b37904e878700b41e143679156198c6e789ef274e0ea45eb852d180e1c34383968b0c06066a0c7c18f034e1b0c25c83670bda5a0c2eb8497276e227c4c48da486cf063c0d386c3097246141b34989807a2fe41f8926531a50d9e0c781a70d8612e484f898929ae30dc3fb8d1f18524b9c7978da506ce156c5bb8adf0c5a2c447948b89071645241258c0e9b4b1b0c6d294d69e5f00f4ad24d1f831e069c36184b9186e007ca6b87f7213e0fb4be58899131249747979373220202cc02095f317025a4caff93e5106e0b8c12481c116ee4f843998d1f1365427e3618d6d913e2b6e1f688989313063c0d386c309721c6456d86c307da5f2cbe441a7831e262425c86c50d82069c922909f0bda502ca0680410fd64b5c41f826f244a42bc1ef801d20ce003c24984df27aa15ec2958d6ca81b069c0c7909f0bda31d284fd245031e262425c81a72816427c45686c50d8220f441d85cd30e21e8aa05c1a7031e262425c86c50d82502c857871731d1502e79985cd30e14fd657c838115bd4fbe038830ea48b069c0c7898909721b14360804107be29d483387529c9f00b401587f4935f5d8473947f18a661fc24c4c1a707ae2624436818f1ffe007419081f314ea18940de800f04261c8421c843d057e579c1b48373213e2dac59d85ed302247a426f86890ee6159472796230c9a26ba436c8ad10da4e9a4c4c18f034e339c05983d714ea3ffc922910126e601040078503093a18d4316810713121a1c29585630e421a0a9efc0ab1a463ffa9ecc207048d4eeeb298b849f83628c1b74c299f8242bc9c681b9001e1c5cba68995311230a2933c64d24cd4b9e59f8aa92f162b8c5bd8ac71656209c63952d78bda3302933d6452329497692283250bba503419182030c6a0fac66d810f2abd49168809790a31329dc6c54cd789ca138c294857a97d71e74696497999ae2ba20d3c18f17d622dc0d385ed1079069e8c48beb034e12e40c792450be217344bc909f31966422922d25d23132fac45b818f034e12e436286c10082081c19285cd10792fae0d3818f17d646242f6922532124e3492290af2e9a06e4a7552258bda48928c4c18f034e12e436286c123122fac92ec1a7031e4894c849247a24e4916c77883e97d7063c0d384b90d8a1b045f591898b9a3e1e1928cdb06452fae0d38beb2c26063c25c86c50d125e44799883f107a081c5ca877310422e04bb78a85145a1d5423c85d9016202acc8498c5272a076c3929797087e18ca5f5cb95031e25e42f68cc1034e12e438a98e72f22641c2f680ab0bb20c948578493041a003a4bcc1a7031e1c544bc98e70f4634b4c838aff16822b941748f8692f3063c0d384b92f22081c39183250e42585a23dca1912f1069e0c7847b034e2fac2f6909f031e069c45b87170e32003c0588ecb25813afe31a93ef0c5d2fae23d81a72bce22dc341818f1d7e2dac59d909f1dae46243448b952be620845f551898ba6175cc088497016654640208265041a0da48c482caa13f4f645c04ebf90721e5c3e2c7170e32585cabf41a788f6069c0c78df7213e17b45ca8b810be21a0c75f8d5b1676491434485cd1712565c0f987c5065149166ad818f10422e046fb8b771622491404a85dd08f210f43aa800f145e06f4543832917120f1491b5245831e2dac5938aa51586061419b8013019a246450f8c2503820744c6e8adea3a7604c2ee4ebfa202474cbc88ebea3a7173c21e94c706493afe88085f10bda007c2ee80b30082474c27c843f17ae003c10181bf29ee0dbc41b86291d7d474e31685630cda15f28e2c7551701427e0d3847b0d06063c84f91c5172a063cbc8868923a547a627184392775474e1f4883f06421dcc0f98b892b2e2e028e2c5d3087a003c0de81bf224e125ca8c94d106d2462614a82e6a24f1e8c41f509f831e11ec41f877322025e4484f8b94a2030fa49e7509f8ba611e421e800f26e60f145c48b811cc358a46e34d6b90ea14d45eb41a79cc21c6438b81a708f6063c2f885ed001e4404336866f17b635ac5eb8a0d213e4bdc41b828d0e9944060878bf325c21b042e6850900be00b4049505b8cde2f6c6b58a0d03ca1d32730c7190e2e069c23d818f001e043c73086c10d8a01040878fc101620fa402f836b0282))))) (q (q (q (ReplayFast.packedGroup 6 0x533e33485b910e6458c94285b2a98f5b042d94c459bee3b2c6fb8c4511321b0c3449479012a370c5c08b27286e2d32a53c6c719bd4a6645392990d8e355294cd2992b7531163cb8c44a8cf1fac1375299914e1b2494c5413915620e2971c4b925c609ba932d4ed14a5342e31a862d027242722e5c4b906ce172c36483f1021a20349328d0b06e149960868c0187e24ff22e5c3670972172c38f8c0124ca1b1ca06d4e100814bde1f794aca56757ac0cf526589720d9c8278009021e2fcc0208635102a141427c8e7924c9413e1f79430980353bc25c45cb86ce12e445286b3233e337c600436789720d9c38f871b0b9604340b993fc9acf08443b845cb89721c6c38f871d0b960f5c471d689001e043c0fd45cb89720d9c2e5876529e2238c36094a72869238e2e584b90f221c4ca7887930eca514c19280a325ed207e60392e08b970d9c827881f0aba1b5c2e5883e903f413c25c87130e361c7c38e8367103e00fc36085530ac2003c3b8810f2c4e07ec31b8d670416238c41d88b710d64aca827c4b90e361c7c38e83670d5e1ac4a0584a3103f413c66d881f0ee1413e82780410ee2003c15f8cfea09f5e34161904ea81717fc41f53fd807607ea712c8431c4a220a9f8c28b04d921b61eb886ca76f2d34ae985bea5c714c4bd341fb83f60dc2375c6eb0dda20e2737ce39001d0d9e737836709721c6c389871f0e3a003c5f98637276e1dcc3c987910eca514c9718adea76f20ec37d883ea5ef2b7c973cb3b2ba631ce5bb8aa5158631cc59352e396ee2cecaf995e71726216c53b8a210e624b8c22981d115654b8e59d922596ee30a697a8c288987130c3844e39821e38e45f94f27805a3c9a737c4b9244a00fc38e871f0e36003c0878bf30c6a14947379265a7ca1a1c136814525ed39be91284b90e3e1c74007810f0c6a155c2ad93d50e262fcc6b385250c6e39bc5ed8bd725ee0a34a8492b30f261e443b29453064a028c9328b3b2db22b7a964d24516ed4ace3b8831f0416017c18a946700c24996ae98d5b1676167c4f48bf1164e2b7c5bb8c2524bb07445615245a45a167291dc25f06dd38e6baa8e38a44b5464737481f8592207a84fc84b0f62602c72f4fc98932519a797c20905ba090a436c86d1e5322b464f4f0f915a4e9a737c4b90e3a1c7c007810f2f962fcc8ac8bda9a1706ec1904c29a1022c92513c03f007a5ec43164865af9653c2266c83f099a091a325d5f310ca39bc5bb44b9831e192c35984b907da467a3a4c55b0e911cde88080408df35bc459146f7a39e0c8a325c18f0c9617a47e6818f0c961abc25c85e9280e1bdc21e86f9198230a237cc18f0d5e12e4a0385e91f924cec330966f0c6a4aec087965506291bde0c7864b0d5e12e41b394070dee1be424b84931a161a0c6fb800f037e06f451383c50e6d289ea68836906e20a54bee46f9831e192c35784b906ce1bdc59d940708f217a47e486371e52579caf986f9078a3c3c513909e8df3192c0c786af09720d9ca0384790dee17a47e486371e5257ccaf3933b0c6a043c56f8f2f1b862ddc5c9885b14ee1be4bf6509f970e1be45be4f0f973657d47874f2fa6e610f40074f29831e192c3578f2f09713c3e5958b8527e22dea37bc6af0e32604435792e3280d192e0c7882b0c961bda379d88906dd192e0c786f31ff2192a773c2b706d126261d288728dff1ecc5c446f3a13e1bcc0c7864b0bfe251c4c48a0f1dce0f141f495190d6215d4c7386832be6579c37f8b93172a5fa45418c992c1639cc1b98637062a0c5cb13870931d6452c06883249dcf063c32585ff107e283c4a3832106463b9c95d83a10cc215dc9a093090632028c068918d0d620104b55941308ba13f43f59832944f5fa45418c992cfd1bce37983c5031e192c1f583e91e1e4894513818f0c963c3c91285ff19821bcc1f483eb078a1e5c38a95e7172a0074bf48a8513ce2b7c020857509ce110459d95cd16993c3e325818f0de60fa41f583c5017a30844558a2780821ac46858737972a57cc4108f2917251bfe2ba84912f621cda379c6f3031e192c2ff8cc10dfe00ec787801d244a504caf38b951042289c6fb80b4944f504caf9803f031e17fc19481f3057e4c048f48773144d48962ff88ab0cc621cc1d48bd70aee4532787cc21319a22ac3b983210646419c0f982bf0146003c39095f32bce2e544108a2797263b745c046ff8bfe330419081bd04251bce0c7864b0bfe1e5c787909f003a20e4513803f25921bfc37997da944f063c51389890c4a4ff4be551858aea1c2284fc18f0c9617fc660504f99fe003a787c0bd0c95289e3318a269ab349cc12442af9ab20abc5904ee786d234c64ca8314855f0abc5b94d2f9086221c4f7cd2f1de521068e783708e7b2fcc132825b2efd0f0e3128717021e0f0c970464b831e20ac32586f7908212e478786b10d6a4aca325c18f0c961ac435a86f711623f341eb923a8def063c32586b10dee189cb37951922b11bde37b818f0c961ad435886891a622e5477380412a32579caf98b4d17265dbc39e8a8515064f3c5108d25145a32646e189ef269256fa773c64b031e1ad435888ab10e621bc6108bd70a4e4b846d2cf431f0d34c60c7864b0d621c84a8c977893df2ce45bf977116491cf6bb78a83193227ba37bc6f71b4a526c41d46f7831e192c69886f70dde) (ReplayFast.packedGroup 6 0x582c74b8c11241159de4508dcca9635b8c44e54ababe63d54a558ffaa5e305ac0204d6797ca1b1c38e84a325e2205c6b352f180da1dcc97886370cd2132c7aa87132c914bc638f86b3099601b438e871329da52c400792f10b65531e57e8e811629132e38d84caa287020caf849f387de5e6a265c4cb209e450c32f8c7f0c5a2fcc08689f2a28701b4265871d228619a473f88151c725b1a8a1c4cb17e65b1a6d2c39b05b6106a265c4cb29da1b24363804100da1c7c35983ef295a369438e800f021e531c97885ac9b4b521c33386690c4e096cbd188ba8997132c3899143099640fc38f871d0e263692265c4cb2ce7413ca6b83ed102a61a40205655831a106ab22d7cd14bd4a663c087831565132e35986c90d8e01b42658041102e457410888bb0ee24a64c2244cb89961c7cb225653a94a0da2b22c06d0d6616cc2d6860b2c8301f4a7744cb87ba521c33386272f46096c5f2406d80da29342655623902a535a265c06d09961b0c60c94cd0942127cb11871b2c531ee42848ebf005a4f8ab11c06d0d86533424f84a10e3e39bc38d806cac0708243b855fd8306101aaf8ca6b07420a341b755cf830a2a7aae6c89d02d656ee38e8ebea97f2dac9cbce0715494a6638e95fc899701b438d84caa2871c74b4f4da5a5b2199c9cb4d7987e65ac2265c06d0e2601b42658d791b4a442cba791430b4a55c431691cf253220eca33c8910645450e41f8e8728cd369603684cb1af2007c6d291430d8e1b2494c883b11224f6eb448040a5331b243638837008245761f994aca28701b438f9299297e4f6c41d889f0fd653e41729143177e2954c7f800ea2870eecacd97fc9b4b01b441f85b122ba450c36386c91b49132e03685fd2116132aacdc2712c05548e4f993e6a9f3082ca7b53db80da20dca53920daa6e22628aec06d107e2a042d8914331fe5b1a8a1c0591fbf1d941924d7987da1c7c19194e1239e07ea265c06d253217f47de83d523ae20fc44f95f30fd609bc2d6863709963f7c58a8b2b158e2dec57e8d7915c53f7eafd8a7712ea2c4457c8b7715be28fc56149f3af625b1a3b0c8150ed2548c02044cb80da0fb4bcd8761113901b603686c31832132ca9e941d29f20c823c4d3db1701132e03686c3299a178cc4283ed087a5cb212ed15d19ad01b63c4889f114a01b450d8cb913e6639c39183c30bf24a6441f825d0d9222448e68fdf228609bc3dd84caa28716c4a9a805906453f7e7e1845f09ae003c03e80ea9f8716c403e8752949f473c19449f38f12227c3f5806d197217e494c883f04de16b412e86c70d922244020979b13e637dc03685f9228654d24f9c5f9107e32e43f5826f0b5a419ca4383d503de0eecbc1832084bb038ca6b9393037a4832036c789113e2e4c12e871500d9132e527973c84bb01b412e87230f12227c1e189f3107e132cac998e71f86442c2d28633239e4b027e1c721001e4b0402c85b3149f18dcbd244cb8f12227c03683c304ba27cc41f8723114a344452798e72ffa00bc2be8721094e5a1400792c10f7202b43e084ca949f1e2444f83c313e620fc6888723149e63e43a94d11ad3e16949884a4fa5321e2444f83c304ba27cc00f90f1114a5ff4017857d0e42129cb42941d1f863f7c00749f38f46564c071425d8f12227c1e185fd107e1e8c07186c70d9222444468a4f00825cf4103825d290d0f0e1f691e30e4648644f9406d8f12227c94c806d07861c646888717001e020c18c831703d21d0c5df83be9a231e24036959b1a220f0cac98dc311221c6431292c10642473c02c81f3298e18dcafd8a77145a2e045a695b99fd61d6aa75c32b1519344694c8789114a2c4456f838b00da1c641e1959b003e038c68897fd2b7200bc38b92c1001e473c31790430c6e2274afd83c514fa2364a754d11a5321e24452806d2b360f0c44f8f552dea2b7c58885a52db60f145b58af9154a34444cd90b6ab735ff40f28249052e1d32ad2c2e915f10f0e3c4889f25320fb4312810f2f963394363979b31660f0aacdc5fd107e5fbcacbc5b124bf01f4312406da5321e24588889f2be61fac03685fd07aa20fc56f87730f4609bc2d6863724be29dc516959301c6535c9c987f703e627de3ab8b8080db4a643c48b11113e450c56f89f72b2601b4a6b83ed1bee634cbaf406d8f124a6444f8b1122862b7caf98b8107162be455282e9065a01b2ac9c6c70d922244b7649f7871657cc5bb9593170236cc5d98aa31582209419689f6ab27370c53b91531585450e6fb9143037a003c21f9593040e10e45df8be531fe5aa4316559384260b1c90792c11e8622728a1c32522860c82831ca1f1932418c31b8e76a9071b1c28286350e423ff28e6c19f0276520a036caa5169a2c9c5bb8b8927c22114c3c96af1b6647342288a7700da45444b088e7039636d27e1c89d01c63f0c90c855b2b1f37dc9f34fc380824b747e1425d84ba0b64165547d80fa16c21eac5fd259602241ea85fd174209bc41f4be39c521b9a3c4c789278e2f8c44c921928f92f8e9e383f517c62f3c44a55738d8e300a622d10b25aa1f1a3c4cc450d8e22641f68c450d8e1e22622cc45103a51f444a555f8b665b24046843f318153b696a826e988b311474954eb96d63cac5524c459f7a31128b1d16330894a0e942836c988b00ec3fb82c925ba311444c86c32505)) (q (ReplayFast.packedGroup 6 0x3d545c98b810ef620b452f8a652e56613c51787d10fa62c445a68aa520ae346419d93390fee5192a68cc1f183659dca5886db0996164c3078b89164e2be45c98b810ef620b452f972b199e613c56f87d10fa62c441979700a963307c60d865f18fe18b408694d707da156cc684c1b9836474e0368b9086cb19a4316862f020e0d94a6b83ed258a5b9485391c0a0d311e425991d298bf22ec56d4c1ba962317c3338c1b0cd241a47aa84cb290e18dc60e8b9329a2216c53b8cc5105a5bac6e154d1abe607a4b128624983752c48348c5f0cd2199c31b8b112e5620c460d94c786762a929d2c1e9274952c60368c5f0cd2132c60f906901c6521c31b8af9172659a456f8a77198a60ac416883131a6370c5cf832f03ca2c441f182df04864b742ad98faa0d301b42658c1f18be521c834866907ba5f2c1cd86371726452412f800f0e2e2e7caf9882d14be3264a58506980da317c33488bb07da41a2a58d58710b552ae4168a5f19322e24c148b92a0d3307c44c4e39962a531c8348d4c9b4b1dd43bd8b2098bf36942658c1f0c5a4cec317806d18be177402e816900825a4c2ad982b29ae1c6488597f898bf307c316806d18be3734a5584cb183e18b43178da518be38e4a4ccbd331a652c271cc3dd17e6041c08697b1001e010427c949898bf307c316806d18be38e4a55d6e5305538e62658c1f2956317c036862d09d253445cf8e39305552ae62f806d1b4a307c316862f021a01042ad982a98bf01b460f862f0c5a132ca5594dd29a23a1429187192d264b5402e984d18be0c92a6ed10b2ae552ae60f806d1b4a18bc31684cb020e0434bd8836529560d8c43a92d50f922834bdc91c1308a1e7c39290a7037a037ca7b9598a9570da45eb84f900810d961b28c0b10e9369660f862d007e00ec74294dd07ca3694767889925ba0b0c5e98ea72291369660f862d007e3a1401d8da517a538e63fb94aa9b4b307c01f8e390c4a307ca6e862d007e3a1403697b9099637345cf882d1726297c64c862f1c720f9401d85b30b5a429c06e8da52fa6003c13283732a77561cb054dcd91463732a6ec06d29ba22ec60f862d007e3a1401d8bd307de2262a6ec03f183e18b4742803b0c5e132c03691c1308a2f4c09a805b07de1cf4962808d0bca18945cf882d14ca28bc5c094d70fee5d4c3aa54d1a9ba16ca624cdbf17fe5222132c04104ca300c1b44c1f80da1b0c35984cb0d8e1b24a688c1f0c6e521c33386690e2e31245c98b912aae5d3cae6953b0e3230740f4964d9c2e003aae6cb9116225cac41688311b860cbc0f2831915bd555e5c895572a765efc38c9625001d54eeafd8a77198a20b46e181e50e3254ec007555796225cac41688310ee6370c0f2874d2572497e1978ade98931b1c60f86c913e6010260fc6c300da1acca68964d2b9a5d3c2d7860b2ae203b423684650996110492f8b910d921b1c7ba810500ba010401887430e7e555c1f28c1f05b659fc14f8c49112e1fdc5c08b4d164e3fac3bd8c6098930f945c8888d059610640f980e100222e045a68b271fd61dec624875aacff2be41258b81164e2e4c56f877b105a41a4b0355578d66534492f806d2b9a1194ab88f750d921b1c45d805d2a9d497e0368b9100da1b0c35994d12c9a555c305925f2ae211b4232967f0e3261340078105141959fe03686c30d665344b2695570c16497c2328f7500da1b0c35994d12c9a56bcaab860b24be55c4236956f111a224436486c7099604140208a0d006221d414782950596317e0f98b81169a2c9c7f58b1115be1dec3ad8c5f1a99497e92f85b2ac9b5344ae6903f08ca4b847ba55cda9a216cc361806d0d6653762d6925f0c155346265806d173e5344a6e86370cd25b72a6ed4d10d92132c03695cd088255c4b248b9f29b959266fb92711ac23d3aae6d4d100da132c5cf86c30d665ee4ae695f3172220b4bfd8af8ab9b534435986c300da40f4ab9d7b9172243be57c8adf21de2c4281ec8a32079534603684cb173e534431b86692c92561c5c954d180da132cab98b9f17ca573422084390e4a09941b4837329a257cc5c9976b105a297c50f8c990e62582c4228b74a9a3132cab98be52b9a10e4392826506d206f496c802f25aa1b243639165189a2234a6896ed05cd573603695730d661b0c2d6860b2a5a0c8aa91d16510e55376af98b91255f20b452f9053943e5932265c71b0e26132a60ac6c3007e1284a8495228997132c3618c15102a205c9578667008253740b5816f20863afc643800d20a55376b5184cb182a205c361881500825734a6e85dcab9b127c75f962928214abeb5184cb0d8618b48858bd3255e53c260ad6a30996305436195cd0e3a5a7cbfc967ead47132c3619672982b1b0cb518c7f2dd205a4250849f182a58a46018ece9acf0fd466d44cb8e361c4c6b384cb2d52197c63f862d22165b1c5e956a9ad52199c6b396c1102a205c02096d90e3a4c8ab6cc6352d8f042ca7856c1ad5219a46b3967eab9b00f4ae656ab913a0fcc10580410aae1dc2b54c06d1ace132c31684e922165ee4b5496e3113a1fdca558d5b0996359c036862d22165ee4b5496e31132530445d56a98c5a442c3178dcd11465fe4c87803d005e5a2e38e8508ad073dcc309567f80da60aa3a2c74504dd482640b9431112a0f9445d4e97abe63d5464c8a371726) (ReplayFast.packedGroup 6 0xb6e34994870cd218dc1f381b908d61b243638bd31a1633fc936804107ca0b6cb36882d0ee6106c95599169a1701b434986690d921b1c02088bb07e63e5a67fc3e7037211ac2fd959697a71a4c1f6979a8d270f9c0dc846b0d2626b663386248d2706e41f3846b0b661b1c4d68be50d2643bc5e98059233640f456f8af92186306e9fa8b9297a711ac68590cc8d2706e41f3846b0b662f944d6869317a6016479d4bd388d616cc86685fb214e2964bf1469380da22ec1f3846b07de1a4c1618896935b06e41f3846b2b5e43bc36486c700820f9c0dc956f112211ac34995af0b66018486685fb057e224e5b58adf154a2c446cf8335030a299c48e87ed01911a4e67f8bd2837301b40dc8b908b73613493887ee83731b24363804100da0f9c349888d0b72224c36486c7102e2e7c4d68c1b08be119c81f81b90c6618dcbcd8f4e837337dc00781b92f0e4aec1324c1b80da1a4c40b8b9f07ce22342dc8893105a297c60d86372f363d54ae04c1b935a1b0c03683e70d2622342dc8817173e20b452f86c9177e5f9c0ce82bd11261fdc36385b318ce3d0c60d96c909d2108c74b4c1baa26306a4d6c06d0d26205c1f3888d11261fdc82985b90956164c307979b1359414e34982c3102e0f9c44685b911261fdc255806d0b26183c8298cff1359414e0368693102e2e7c1f3888d0b72224c3fb86c90d8e12ac2c9860f2146110422f8467001e26b413294a520a6297cb7695b2a0a757cc82950a38d26205c1f3888d0b721fdc255806d0b26183c85189ad973e486c41695f714be299428d8a2f17021d542148457135a2724941854123714a0e51b8c991eaa57cc3d896df1725428e34982c307ce224c5e9c5ad0b6617ec85392828b7319a42dc886f10e62f4c85149f387e64f3c52946938d2619a436386370d9201b402089f329c2486e5cf8f4f9eaa591a349c6c90d8e010436486c707ce01b47a7869318ce020c2339571020a0174018921b24e361348b3946a8d270f9c7a798ad0d921b1c361806d1e861a4c90dc3f319da306a349c6930d920f9c90d845f2ae2003c38f9648a4370f9c7a785b9112262b434986c31e8616ccb648329041a10fc0074f5188763d4281ecf7307ca0c8a7a7c69307ce3d3ca4b903d2ae21b0c8e7915d87e60c8a81ec06d0016002436385b32d9201642848527207a1c948ae83e52d61457645d915ca07b40f48e9cea510e93d3e34986c907ce01b48e9844108be55c40078f4f24e23b0c38f8875173e57da8e9c6c707ce1a4c2d68d0b8bf6557a602c7a125612966016846724e91a4e36486c700821b2436383ef180a296495d826506d2096c3494a5980da0f9c52c83ef0c1e119c63394f1173e20b452f8b8917263d2c5bb4c1b917651e2602cc1b180a342c6fb83e70d8e1b24a528265001e117cc2392749a1730141f38467005e00b46fb97c4983701b452c83ef1176225a602ca5907de01b444b871d11761c7c007810f19fe3f0415f8ea694b330141f783e71a0221d45eb83a70752119cbe28a592382002467f96d52a8130161f786c307ce1fac7618c05315a4b1465791cf2a8130161f786c90d8e0f9c52c8bd30a122f5c9708265001d2f4e2338527243618ca52cc00b08be5f1490d8c0487cf474c1f3871518350f9e60d83e70cbe29649888c7f2da629641f3865f1a162f4c60d4d0b87ce306c52c865f177259dca0d4c878e4600fc2828d0b001e1f1c041926f2dc12f4e988969f17a5132e0b5889c87cf296460d94db07ce5734643872329065a1460d8a5909961c8ca4198c700da01049e28bb9243222ec2d38411062d520e33487a52b0d321e1f3806d18362964ae6948329b6321c020968594b2306c036982b0e461c84b3fc00f0f82555e0858634a90719a438a93112d3e5ee2688c72329050f9e26595cd2cfe0f9c5c094b1105a297c64c8b931836132c52c98c70bca1c5468898bd179f442431743e787ce555c59387f7179d4a065a2968d16c92f3ea58882d14ca28bc94043e7ab9a321c5e78a5929b60f9c02056359b6a2942643ca591836132c5dc85051a16199c253857d2d092f3eae6967f14b2306c265806d11765a8c4088bcf2d522264b1a816f094a321ab54cb2709962964ae68c1b2d462e04a58882d14ca28bc52f8c99179e1fdcb548af910925cbc31b93110c5e042c007871916ee5a345a656a9ab9a59fc5c94bcfa9b6306c5e796a3ab9a59fc0368a59305559fe52c8c1b0cd2561c39187a4ab9b536c52c8c1b30a65734b3f83dd073611d47699483008159fe60d8a5930a65734a6d967f102225eab3fc06d18362964c2995cd11760fb444d55cd8cd21f94bb154db94b2306c40994db00da3734c1554db80da296460d91e3102600eca6d95878cd25fe498887152d3d29660368a59172155ce4518a6ea8cb02546764a59aaae52c436486c700822c9c34486c328ca555c1f28a591699555e2658b80a8cb01b45c8806d28ca1acc60d86c70d9222ec9e38040a9bb478c0205465983619a4a32956f10de21cc5dd8137028218cc88591c0a8cb132c34486c311225192a68c07d178951965938b81169a1dec52cc82d14ca28bc2428a591d71307e8f18be49837307c2658c1b0cbe18b499d96e9183e306cbae94649c0317dc70054b18ef62c9aa32c06d1722307c60d96770db6132c2c9860f29625344bf98b89164e))) (q (q (ReplayFast.packedGroup 6 0xfc361960525ba537a643d3d52ab92f961bb8bca8d871b0c5f24bbf885a2be205cc64d14be29745338cc518d6348450c8e671bb2419482f86e10dca14ec0a680b9208d24861bd8a5f14ba331464c89851a42399c98a87d30fa2239c4908a510b7e0bc41778bbe92432484413858b1b6a094cc524c1f8eea3d2a5dfc4891179298e5b3877b163d27ce6d28b230f022dca361c6c300da538425c48298e2612e2361cb910d862d3441489f317021df4b318ac293e71b0c03686892ba620b452e8d210b8602548ae4829972220a4882878315860fcc763496f80da2cea414c06d0d8620b452e8d210d122cec5a6905f012a35e23fac8290c251f063ca96028f4b2c9c74a93b68ed72c9c6cb8b768d9352c45c046c796ce2ccc58f97711689189e5e583c721b516e6a4a882e87cf20c4b5e83e71b7e2b62269c20b2915132e265863487cf36fc6cf8a9e87cb09b48a44265857e0da212ec3ef2f3106e61f9976482670fcc10683288223429c67240af865a4e22036c06d0d660f9c63f85f30c4e016c47e406d82220f9c099846b08ce01b436382650372020c1f283c301c61b24269876b007a042c2dc862f12de017c2d280af04ba2efc00e476b80823c8c4088c87290d134e1f3813308ce01b40dc81110d8e0f9426946c98ed61fd21f2c0090cd21e941f246c780da0f9c099846b0d8e1b240dc8009010627cc020476b853a0a6c70b43e581060f9c3349573309a459ca4b81a114c62eea036cc1f0ed606e4088806d07ca60ac40887c12aae01021f2c06d183e1dac1f28110983f1dac0dc8009022219a43d28f2317a7204cb024bc58f062b0a3b5c06d172201b408881330e360f9c2358b9f08821dac5bb882d14be287c39a925d15bd1dae08886c70d920104ac993c68b7359f4bf041b9822204cc1f3845f178904ce08883e700da04cc0dc94870cce19a438d85b92fce189c00580830b6217843b5871512f62efc5e98811190d2f4e2bd84a918092efe0418d3e92f74aaca35476ba3c63444a0a4627978e04422dcc1110e2a06e408885b900da1c6c3348637173e59422dcc111026606e42dc86691a2225ea2dcc1110cd2134e03683e5902660aa0dcc13302224c441f2813305b60f9a099c1110e2a16e403681330d8e06e4333857b0d8604441f38be50e364c042698c048b7304441f385fb0e463f0a269c207278e4d9c45d41b997ca044438a81110d8609940dc85b32d923d449ea850707ce16b42fd806d180a2f1402c84c587e654ba1f2cc671789099638d811083731b2436394dd022104ce36486c70d8604441f3806d0cd261148e085fb183e5b24280871b02662efc5dd984c82671c547a893d5180a55cc3e087bb10ea21bc0a083b911225bf4020411187ce01b4088865f0d6617cc63f91212cee18b43f581b91d0a09bc01e85750aae1c1c38484e5115204cc0cd97f3003656720dcc11126f60f9a088c06d172201b41f384c508d606e413281110b72119c2698441173e0f922dcc3e708d6119c3b584d3ae9e19a42dc44c5822209940dc806d098a189cc15876b09a637dcc69866727ce10fc991476b80da60ac90488150e3a1dac75f962925e20ca2313c71301c61c64a4c948703d21d3438b92ab2c99134e13281b9293113160888265037219a431797f906ca19a4138cc6729e104460368b9107ce09c42358265037201b408884c5305637dcc6996e527cd131608883e704e2117c13281b900da4824c15881500823afcb149643282104461f3827108d609940dc86690c5e37343168e85321e00f401581111bee09c40dc86690c5a5b941f382652e9e3a1c26984c50c5e03b46e6846b00da1dc4b6d83c504163dcc4188af914be2614a0c95990f922b7c43a82e921f909c60368b9103720f9c13882db0cce099438c8717001e01b4334863730564c8c82187b901da0c8c7aa83c507c6189cafd8a7715c7331441886939b7a2b7a313ce3915c509c603682711721132e2ab843b1d7d09c6132806d04e22e7c26586690c6e58e2138c1b90c4e18d49ea83e700da132c334920904ca1fac33394870e3e09c4a77800b2086142444a889d0aae22ecace8413082254a43ca8f1d053d189e03684cb0cd206e490494f10216010440a982a89970f9c0dc82da86cb634c26542dbae0e2f3a132c1b904ca0b6cb48862484cb0b6c0dc83e704ca117c23383650c4e521c2d596868c4f0f9c233845f00da33fc316436585b60f9c0dc8669315a0d92132c2db04ca521c33386930c4e043c8a1469383be4af2313c2db04ca521c1d0873d0c4e01b45e981b90d260f9cbf38041001e10f473f85552dd6301239ec3ef313909965e9806d03720b6c316862f021a099401783a10e7a5ec467fd3231cfd1cf639e91f684cb18bc086862d0b66319c0368b9d09f25dfc6018265073252da5e9c1b905b60f9cbf383648d2701b438f871d0d2639fc40a8e6e8d2719a4633800e85b706e41f382db08d61a4c33483ed1a3d0b6e03682db17211a4e3178bf3020e49d2313c3f1021a456216dc06d0c4e2e7c16d86692be618dca554627837259ca16dc1b905b50f96af992ae85b718b41f38bf30c5e041c93a96e529ad06e60368b9107ce06e423586890d2618dca4386670cd20b6cbf381e907ca1894b128e1725561d343b9882d14be3264b94971916de336458a43e58c4e521c1d08fc117c9) (ReplayFast.packedGroup 6 0x1b41a784b90d86227c66f89208b9f2614740434f869e2e421ded50324810d560868ebe869f0d3c361889306aa0ef4a2f982a877b0d54449834f0d860fb444c913911760ef4a6b87f70d2e07cc9b343558d860d3c4498355077a1c6401e8cff0b9e355ca9097b28b9f1b0c1a7889306aa0ef421680e30e3257fc03684970aae12742e7862d20b64b02216c03d18290ef63a494d686ab224c1a786c319fe0ef44088505278a329c5dc9219085a41f4a2e80ed10ce0f144b784a10f8e2e7c125882d14be261457c8b1115be0ba41ba8354877b01b4449834f0d8600f467f88531c7627dca2f80e3127e3b3c1e2958f0aae153c1de8c5d0ba65484055860d180a369caea49f78d8638ec4298893069e2e7c0368cff07da535c2ad855f0c5a3174a908bdb0cde0254055808f1db25f02449ccff00820fd41a78ecf0d86224c67f8041016631744fb8493176d27de67f834f13ee0104059930518b92ede391967e957f02a48d049f78d8633fc23a88938d8633fc1a780410e723b3c40e8853aaa60d3a39cc16f02d6132c62e434f869e2e4221bcc6b199e1ce42ce434f869e1b0c21b88531022572c90c47f581fa06a41ae4437869e1c541a7843710a601b44498b9f16762d3483e8af9162220b452f8c6b14ba34845328a2f199e287c53386c319fe25bc83e87a90c1e2dac5c08b7715be5e0419782e92df61fd46d1496f9022141444a803d1af22ee431a87c710d6578c937831a91271c6c1a74853869e1c541a786c319fe11d45cf882d14ca28bc42988930e4224843fb875703e65492490ccff0081224e3618cff08ea2e02429c6c319fe553223ad537101910de1a78cff0d8610dc1f6921908ea010221bc34f19fe1b0c21b442d902210b444a443787da4864a65958500822f6c280810d0c6110b62828bb7305a219c13187c6869f2e442168cff0d8610dc1f1889d103a156cc7d842d086e1b0c1f1889d069e5f2c9c981f30fee189434bcb9f105a299451789f6897757cc5cf8e44886f10b41a78cff0d8625bc1f18d553056205421b8f5516d63b1c0208e9915862a9425d87131b4a297a21bc04107c6043434b81fb041e3a9a216cb91169a342c42986c3112610dc1a78cff1bee20b47e1803d085a2afc6df877d1e9637e4585892115613d2e3be803d0d862e7c38c862512424b040518a8c924301b449081e727ca51bc18a4f23954a2b0c78ec07b2c6d2afe2168537105a20c42bf8f5500da2d9cb9f8b0d27762bd4b9c8df9067229dc53889f1142a2afc4f390bb1bb2377c030963716e624f43c0844d05e20bbc00388c9137a244c247809d0b8910b62bf8f1d16122b9c2168acc9e3b497c4184df79a16214c361834f14be37dcb9c86371e9660aa6fbc06d1932464c67f8d4d8d861c5c38c96f31d7d342e1a78b929243342cb1b4893869e224a313c89d07ea5aac5db4437869e214c7aa806d0c1e2ccc5978b3f16722c0c5758893166e37dc3288653086e189c19d832f06722a5c6a68ad08c4f0dec4188a7312421f4c3139292886f2cfc8c98437166937de6ce895315a229dc66288311b7e0cec19c8b35152e353655a8c5f83ce0c644d9c07b0c49224e67f86c31176337c9064853869e1b0c62f4697821a0fc41b54437993636fa13ec27d0f9e374a1a7c6c31c762e445c48b11169a0d3c5c0806d0d8633fc7e38b6b1126038c57c8d4d13661a5c3be8b9f086e2b0a34bc3c501c601b459d86971e9e18945db862f09f20414506984c8d2f01b459d8af901c614dc01e8b771bee1a5c5618da7112a156c9f34697905a297c50f8daf0afe214c52882ef05e229a446c8a65145e31ac19c81f5234a00a44ed86972af2421234bca5d1a421a5c78e97710ad9369ec62969303b6080c18a9273048526ce361834f113a26cc7cb8b9e9a9b2b7c8158a5d1a9926ce361882d14ca28bc6d348938d860d3c5c08cff29ae0fb43fb8f2315be35345328a2f112626ca7e3c6c319fe3f0ea9b97a89ea32074a6b4437a00e631421b90069b4f22746d38320886f079c7a884369f2f3d2c5ed866d03d25eb27a8c1e71e2a0c527a7d0070c6e2f6c43393a5265d3d2e2ad862c9e470e949628321062a06ec513c28d04d9224e5cf8cff0d865ea43a4889c869f1b0c71d86c300da33fc307889316762dac5a68b9115f22c445c495d310a63c8c17a8713144e2ddc5618339267e1e0c7e28a5f14ca29a451182f105de287c63581f511b20d3c40a889d078a469447388cd117a24242268e4b0e6234cc31b87c900ea21d41b99190869f4cfc53488d914ce286452e8d2114ca07d452f8a3718d61e0c5118b4d10a60ce47e29537113a1fdc02081491d322a940c28ea9069e46947f09110869f214c1e3834f175a1edc4d58bcb23723df2791c85316222b7c1978fc694473e4c5118dae944f3b1c1fa8a269e3b299c50c8a5d1a421a5c82f814d0dcd289e51380409d2f0bbcab34a27a94e01b41ff98c51d2e289c0ed93029d2f0ffc1058319062a4c2406992730481224e361806d19fe535c1f6881500820434657837103f606ec76280a716762e4456f8aa500e2224a73fc815008139be5bb8b2708a61e046a58d33038238e603091fe9c2f114c6994bc597222f145bb4dcd972236d65bb8781164d36965c9864d2b8135e63dd90f69a7f18945cf4d1f973e2ddcb22882c9a17578c3174cff8076)) (q (ReplayFast.packedGroup 6 0x2d3ca48868b1c664882449c82d11262972490cb3b17222d347b495048137017c04d48939a4222fa3dccb6b0f7220b452f8a5d18d634844298b2f24422cc2429c4951242167a3dccb3d16be2d3c9108e2927d912562c0857f168511860ed9424840b029c06a801b040a214c23080410922028c3dc446180361252102c0d5003601ec04280d108c25b5410284e30922010424ac2dd27b1118600687b8840b5b5422e8c1d00620b7c44940a181aa006c3ca820504120284020849910a6138c04496d508c247a2050c7950036081406a80a102de06340078f1b092a021427284e30a52035e60e98a10061035606b8a6d0036035c3ca820901aa0104b2c80d70f2a006c4d88a0a8413082416e824694db0284a784a0b893227de2b884e09363035c3ca801b040a1174c03493f9a4a22fe5ae8b6b0d2f48845a640d781ae035449f89b1063a1a5c1ee841b04620c8234bc93f0c0a180406a85fb0bde035c00d9637136227dc451831d00be0f8c20d823b05ba1a5c53688d1172262fc5cf805f105a2cec25d8a5f29ea31ac2a9855d117e55b234bcb8516f62e5c59f8b5116de2d846df86390d161a5a4fbc3e3083d26c649f805f01aa58dc2f785fb0c02181404a8373075e0e645cf8ffb14be297464c8d2113622d445b7922116c126c646896f6927f0354b1b85ef0bf618043028095127e0c741b983af07322e7c59d8b6b172220b452f8a5d193234849d4896f8c9a5cd249fc0950c0a18042fd85ef03ce2e7c5a68b3b172215fc4168a5d1a4256a42e1492191a218e45b04893848e0c7c20d4865807e00ec16e824719b6106a429c01b1e36139427181930a52203660e956100611ee6007874983b6080c122473997222cec2008b4c8d670b441e3911080cb0cd4176806506191ab650f92f50396206464c8e771b66421c17e839314a223ac36f90568d2f297c52e8a6718d6348450c8ddf24961b8422092348d0f01240958bc28c4f022c2fe948501d517561d788ad10e111d6455887110de11ce33b916687870c5c95e808b2871042e45786630ba901b65a098e516f9017e036805f0d66042c25c88a5233e18a4a53953682172e44085805f0d660f0c9e1810b07864f1c34343c38216017c45488a10786344457c8b9316221c6c2398a77198a20c44168df9065e0ce45cf87b915bd11ce4a9863717710f0e036805f114222a408586b3078611d45e98473169a2be45c98b3b17022c44a9b837b113a1fdc02086971062299452e8a69145e348446c8715173e1d5c15286268d2f0cec74c8aa488e7017c3598bd308ea45ec239462780be55643fb83f5029215fc36d88790c1e310c3ab8a1103e664a223ac80d07e611d2239c05f0d66333462e85e70df64c44252410b9722017c359810b0c4e1ab4239945f112911ce5a6805f0d665d74313805f0d66042c35694a70d2e21647aa806d112a11cc31b966f2e5229dc4f38cc510622cec2bf859f12c212ec03082fb21e62b7a239c55b08e6017a356ccff02161a1e02f86b32419189e085805f0d662b6a216c7d10fa623aa085cb890d5a017c454869719fe1a1c58888450c4e017c45486b30216038c1b2804128be3b3c908842d0bce1bec00f97250aae317418f94f71b8620b452f8c9915f20decbda960a885b017c35998c3318d042e313805f0d6610b4020873902d2042c82a8c5c8d0f1ab467f8627021a010402f86b30d0d1ab65c48b4d00be22a43568b108d872ac419e8a928d5b1a5c42c86c31eaa01b467f8af916760dec356832f06760ce456f8ac30e921ee45cf8e412c151ee679186248e9321647638713041654dcaf9960b2a5229dc510876a8d5b017c0368b3b15f20decae988591eaa1b6c43c860f106229cc52f8a5d2be61f443e98c991a424cb44738a0b1a9a14dc3568713170247f42448e968d872e245a6805f11522c44429805f0d2e216435986c306722b0c1f694d71e325f2c3fb800f0e2e347a361c85300be2e0403686db0d2e22a43618537167615fc422803d19fe1acc43c860f10623f1452f8a5d18d6326451b8d21265a1ee4b139693034a1d2432a83ed29ae307c3fb88650fa623ac47389b114161ab4242848926391ab69db91c302b61ab2432ca730dfe0dcc12591488f7318dc33087b92cdd1d2642288590e9212ea429c6c300be1accb1147b9908a21644188f8314be018464c885b240e2c44af9838b2f6e2b7a3a4c83114be32644228d9d1f06481c56f806106e64c62361c05f19fe1acc7a88cff0d2e010442c805f0d660fc443246979726017c35996968d0f0fb4a6b855b0abe32f4b924629902e2252313c05f0d6618bc26586fb0ba50d3e16394de80bf0d3c03684b90e3601b41a784b90e2601b4361834f00be00f425c96c72b75017e036834f0b9612e467f862700be10b40204627869e01b425c8cff0d860eee66f804080bf1a5c1a7806d097233fc361805f0f22010426993d327ae3f2202fc06d069e12e467f86970d861c749eb85cb0e92229c44783c50f721c7c1dd93e528de01042b1800f09f218a43438143062e017c05195d487771fac03685cb0c5e18b4af18041001e13e408280310c4e5d341dd88528c4f01b425c87930c4d214e172959a8f7301b41a785cb09721b0c38e84a30aae1ee41a7806d09721db41924749869e01b425c8cff0d8639fc44e46978d860d3c44f889907ea) (q (ReplayFast.packedGroup 6 0x2ac80f8d511a3e1574540984522ea1b548588ebb04720c9a6bcc84b109a2d6a69cc79319221e742f18d39255a35e467f4d57950a28b48e24d39992234e46ab8d79ac5e3aba6abc5e31922227c45687990f3a1e4c68f80b10166355c2e988ab1d1a022c6bc91671b4b5bac0184d798a62118c1378d01001e1b549b9803f1d45355e88f84351a0a003c33d8531007e4dcc68083f69a73178c3cc879d0f26347c69c8d4d8b5e19ec96c4d39816258c40464d1f8bc6424c60c4d11807a05c4685cd05299933fe2d8953500b2002c60c971b0bb133362fe947c997b1e044164c5d9d8242c2621c5f52825307e0f48030890711fc2418bae92af18fc4ab4c15885212325dbc8d116c22dbc31c8b3e96af2244a984ad995b22d5c5b28581144718e49e8490f899e0082449c8ab0f7321c443783a71d59143e6678a51227e0c4417688bd0712239a230d2ab298509ee5c086390d1637c49a7415f9f365cba07ac68b0db603d45c4815f172618f42309469164e08f413d8b3a847b45bc7de80890bfa4e0c41f8235047a0c8475387b901d5118607a8b890e461c9c230815f172618f442380f5016e161c3458a5300c2022403d8b3b001e376421389e3134a186430e8dd913d22fc44f18d211462417c026854102a6027448789ab304213d20afc0f517121a2c393815f0a1e20f444f88ad172a2c444268a23150a349444990ff31cd29b68b7808910d6459c23385b49447221c87683c515f21c8ca6583a52699143e07a8b890d1618142fe850f164d057e07a8b890d1651a4593815f0bfa143e59d863904f737c47c5415fa8d22c9c2c3883f107a475c3b9889f17023fac5ca8a6d109a27d46948a2f078a616c3ad40f58b0e1a2c2db87a90a1e287c6358c990b7a20fc41e877326922e4c44f80f5158651a48eb95a681eb16dc2878c6b0b7a287c41f877304f61ccc2db850f18d616f441e8c99143e20fc3b993491726227c4568727135221443d4815f0382073c18a80f50a16459a287c8510b0e1a2c2db89f1176e2e54287889f107a3efc41d8fbd0b7a2c9c3b98b3b13c627a4926863908a6288c67989a517e22e04b1d83a50c321874398879315f213c43e78ac3038e3ec25dcd1d704160ffc3c980d929ed143e5c9863d0e4e1ea4af989f110a20bd42c3868b14da2b0c2308bb921fe2e0476f93eb14ee29c451089a50e661cc44b986190c3a071c287842b1f62014c1794bb98e4e27c45368461172618f43d495f3176e2e5450a85870d162c9c91085bf012a33b44498e950bfa637c59d4bb7950627c442885870d163792536d469164e49345c0922113ef02541ff415f8c7e161c345815e84f71c9c3d495f30f9a1f3c2c3868b0b6e214463589a90b7a20f4456889f01ea18fc0afccbb0c3a2be407683a51f820dbc13d831481eb2e54588868b10a208543d488e711d603d487f88931a4a2a14443930b110503d65ca868b2ede2084ad08b81150a2a2c0f981f703f228b4190832530be42641e2809511e623140be80f502bd224e36d80212442025419180e90f7362ec95945bd8c1e18142fe8b271676114c31c956c88c31dcc76d8d5a88bb114c50f8c6b210208c65f085a0834f101420382d12fe9035e0b886d081a3233c4de857f20be16fc71f8003091d028605083ff0142035c06883af062a08d419240d181ae0ebc2de80a10036034416f82dd006234ac03d8461001e117418a823107c20c9a068c0d71a5616f49da81e30062006c12380d7075e034403d80dd31d621940d3845c81af035c03087b9062d1246ad486e488bb1174020849113ed1ee606b806101423b942078322834f08c40d340d78f7201ec31280d68f7302847728323081e0c5a2dec0a1010a064c77240d781a217bc2fd86010c0a035a0d3c3e12ca9035e5cf8b3b17222d34416857f14be31acb9d859e81a302847928a6d01a2028469c87b901a2006c05080e70112035c6a985bd00be069c04d889305be00c42b884f92d3a139a449c7b90142006c6a980e70112017c0d3809b00f6091c9da81b5001e079c24891e88f73035c00d8795093213942b8803103c60b7c9da45bd99821ee40508f2502ee006c073807b011201846a9862516d62e7c5db8893105a297c52e8bb918d634844298b2f166216f49254bb7967a2d7c5a7949110a61a2c8c340d18142006c073808900c22edc7af855d0aa61dcc3ca879d0136137c22080d09773297c5338c6b1432214c37288d1167d2ede0508f2514db0634c38492180f6003a368c6d100be1b5a3dcc01b0142039c03d8461001e3c940c687b9092261c23dcc01b0142039c03d80d708c2003c1d78d533156117426f8571323614ac43a40a181560282102c5330d01035e04280d583263c6a068cb3b172234cc2c08b5c81430284102879d01361dcc06a801b014e29b45db8061010a034449087b901ae2ee42208b3b1722125469940d78aea15dc02083df01ad2ee600d80d5040a29b43ce8773012a137c23c873892430ebc23083152daa078c11d803108361174a8384911e411ee65db80d1010a018453680a3014208143ce809b0ee6035404a801b12421ee41f1856526e6003cbf880d708ba124426f4bb794da0284102879d01361dcc06a80951e3605dc0cc889294db03540448a0b8b62596429798ac91272dac4498b2f167a2cc44d8cda92441224e5b5889316be) (ReplayFast.packedGroup 6 0x4a2ea838ec6a50736d441652759eba62aa938c5310b6504060808632a4d706643008f24a4bf3d6c2ee525d883e108c47a97029c3f2d745a68adf154a2dac5c9868b030a18f44238e1e8f831b2c366849b0f820102714c28b05c11c3ea22889c8d7338a464486b90cea02cc387521b8be64332906ca5d18c6297c4d492f2a41335a494e51f7811247a62fb8d34a3bf488c61f92309f6b072c0009259061204ac7da51bd909e21548a5cb1700be2c1a269c3f307ea134c02050e9934a29c26fdc01b203a02ac6fd816727993c5e34f8f169ad3220c15a888699671e64b064a338b0e11da4cbc0410d7a4f0a444c7b9141a19e41d488728f871a7cad147bd8bd2504a379c8730cf24112114c5310b59023e1d2808f1cca0e949039209115622b444f808f0f161bcc3de90e9132e0f148ef806100b20024c44888900fe2eec680863706de452c01885250a561d3c3e18a330b6e0c94c738315046a20fc96b8229172a4064659422996aa2d945998d690b0208a2659cb43150a2a244f38a1916d61b9459d81850b462a7c5fdc45315292d0ea25888694673da43678495168628cc7c3856308f216fc4f88d2518d626a45428b6b23ee46fc5ca47bd874a2fec3c5808f0012482445587150f7a22261d2836f23ba00ac8a546f38f16482444f88ad1156481c1d286f317f61c4c38a8b0d15422e1c59b8b6716b220840c286390d1e21343728a15142626a46318fd3237a2222379c6f3011e1e2c0049209113e22ac90383a521d232cc8ef8061311201fc1b7914b23ba2eec38d8d0115422e1c59b8b6716b218dc0c285810d1e54328a5c02f05221a046804cb3811e020c6d4974c8de71bcc5a64b4396a62d0c4268b451ed22cbc31c8e951966284a379c6f317f7023c1d28e648de70e94903808f0de6002418a831703d2622438a91dc8de74824455889f0f163da40479207074a43a44cb83c50de62dc45b18aab0b0e06147328b410c721b9450b89e717f51e2e047800b0012482444f836724322fcc9708c670f1640fa4cbc08f074a32bc3dec05b062d1bce7b48e65062e452c5b587bd16b20c7c1ff8315062e265437947bda4462a2450c8b3b0c724e5a047d207074a4834680899723d20c5c04798891d861ef41b751e9a3be483468087e90fbe0e944cb920731124e748ee51df874a0c5a5f4cdc32b4d265e9068d01074a265c3f383c2932f486c9068d0117d2265c680925d0fde14c4c2291df23d149765dd808b0b5d265e90488ad132e481c1d288370bf20c541e1801f036e26543f1826d057e091a5f4d209241a340444f9207074a4b141b783c502d60c5c1e1928b0fc6149c298862d255a611434485f91e5a003c8a5871d03e62e544108be9150a28b45c08b7727c21d5a91ac5ad0b5e14c45ce521ba41a34041d2802f07854836904889f240e0e9490c926b241a3abc1468314a41b50f40478316a4130e94439920d2412017c90cc66906cd48361d2887110e614cc004943d208a00c48aa805b28fd48261d2887110e614cc9358291287a00c2903c3a5062e021418a916f0b9601ec8f1828d036e003c903899522021c8413651e3874a478a903c3a5062e01ec18a81e12f9147f607a8b76a3ef2cc46ec8b42a3d30e9418a831714aa265404591e3a9524b128efc3a529665bac18b83c30106022c3f19155022600ec0b5826d258947162f1849b0f2239a466bcf5f19ad311e1d2887110e6311c50687e9027259740f091dca373229c6facdf5278a4a6c02042399a5a17c48299391015608e448785daa3431a3c876519f8fa60e4477951938caa1f44739498d861a0c240958287131932064128c810e664bec186812b050e4d828c8c0132fed457617582ed118a4054c1c88f6a2a32284931847310e1450e4288a509ca7072c7295121852e0b8a501ca030a3e239c32c8285263d44462c3869f1f6e16fc21784f4a1fb0cbc14050f782fe0b52877c3a5190923e64428fe323bd173e42a80f702f20f2435080990b9e23e2736d2310d3e39b2871c3e3064d436e97e8673053a498a861c5771e81372e2f98dcaa14731947054ab9a8ce3efa4e1c9c31a4a2ae486f8baea12716c42978e8c96c32d043268b9a963b3a5c8718b6092f32cb45678b010b261b6c54a897906ce2c742c090858c721a3c9e850819d86081283ec06f0b3d41de190832320b7083c7915055909a4a9c4415053a1623ffc0b292b2a087543c1ff503d904e0cd41854d63916217fc6b14c9d993a20ba815c05f16b901d664c8c6b108e16048fd885b0b3a0a1c095851d119a2424815807505fe2942815c04914a1401e4238003008e4b1c7e98ffb8a8613d27f0c74531f93f269758d189f8f11c47e1c52f0b5d3e5e8a898d89eab17d447e4f5180561a125f2c37917c93d3ec1b8b0e9e972c2455d8a9d066e3aca791ca5300b24992790c6d31d460c84191820f1dcb509c0058f429db70ffc31786330b9a156406b4ecf8d2a338c61f90649d831a7c8324a61a0ee017c24aca61092a2cba75dd1f90b423a5e595845316f5298624a8a609d2b2a645a28e07160939fe1bd88609c8b1aec2f485d69c531ae43834d23a03e3ffc0558d510aba3aec69144c7a55a131c6a84df7840e4d9a6f2d15927960daa09ec13d02c2067a090c121291d36a62f18d39107d369e5eb836a9a73324445588ad113e178c3ce87931a72))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a4a583cb0315262b347a98b06a697429484088e4a62318e45dc470baa2a1c2a6bcc7170e2a3b2c44f8da90e2612e45ca8d79286a080c0078a75078a1c54a458da90e2612e498887991a5a20844428a89162228645ae8aa516761a3c0c2934aa86b4c443cc8d2d25ae007c12394f70576419ca1a800ea9171e643de8b6aa90b1a3c76a4ce1913e3382a41c3c52ba951f67b1978ca8df13bca4f516b85d225b27d7c48522d6364a7a1c32306423d0c004821293b33a6c02048e590e23a947f74017865627644ed8bcb11ca0b4c00b822f129e31ac66790ab1f5d2a6e54b8581153551ae5778a5085af206416b54678c723032560cac1156656f455b4b5b912e05cc44a40ad815a003a577caef15ee21545ad5371914e4dc28ffc3a523fe0dbc02d813523c527462a1825512be274401c86a5303d517eb4d889899630c8c6588163240151766f09220a89b5a24190820f04d9512e4518e3b1d36510e9b288969dcf106c773828b06d13b9e77382e0860b309418285a08de73554c6786f2a87b06643008710a83729440d7875a97f72fec54b528786424a1c1925419875e22bc43b420590e608144384f61876e3d829e2c8ad075e3eaca1e90448de71af40204475a5421bcc95584749d174f149e38e8b00813e365698f8d0d2a017c57248d3810a234aa0ac8ab08ea4f641db8a0ca8271dcc3c687972b4d4b9658892e521d93fbe4378fef10e15046015868083d71c640f553eba8220ed41db8a0d27d5504645093d8a7eb021418b53eb9d5a498a03dc07b062d1f7652287dca7cf017c4508680a7b321c443987e91d5901fe03f800e8e871af43a153d78c06422a9e9c899112e634c9b2c5610da14c7e610883b08ea251c9c687470f454c464568eca9073229441c5239883e109415d82e08e871afc02040798e8616ca022c0cd019e011403c522fa49e0c3492c831105da0e248be450f865607443bc8a1f199e384439a924f061a14742268825104e143a8f3c493174933e67ff939119f208e28d3c8ab1841461e3cb883aa1cf22ac43750598bfe22da225c8c108962f2a80dc71b31cd3c3e1c5931e9a370fa48f344cd807a00fc1fb42c9a1fe1e741ff8ec704164c240b781e307ee485416484cd0ee1310674789e3163b2c4457c8c6321d911ce95084730de525de4bb8d1a847717d43018799106e2c746209309046a08ec5934c418f2616dc3cc85f5106e2c7425c84950ee6023c1918325078a08d418a831922ce018433b92a12c262e544108e1511162a144f38d25145a510c9b29059164d08ee2db823b0f2612e424a87990ee6023c9ca8321064a078c1e2809502de3ab41fb80b5254200fc02c96130db20c5c988918d0aca2d546208e158d3e2d72620cb8700da439a5aacb950b862084620423b875e34ac18a823b046a107491c8324963b2b6435e86bf2cc6010256cc4750c0663cc8d38899313e20442aa8ec303464634955867725352b5650b8a1513ce326475d939f23f5048656a92d702423b2456f41218cfe3c3c1fc85cb06862c9c80c944d16ba04848168b931772279c53b8e671ce6523c8fd41218b02513450b8a1513ce32644d48b1d265239cc8fd81210c392b562e58b11203221e42e58adf011e22dc96b8e0d1d962d745528bb9030a461a33fc5cb0cfe023c56f8b6b1676172c33f8ad9113e3854047863715aa2e5480c8b550b024f4a5aacb0715362d540c288230dca285c509891b18c648bc6f1888695ab2cec56a85cb0cfe2b6444f863717d617c479991d720363b5e2e58b9516ba213476b8b432ede0f143a9c7230ea53b5e54289e717732c9c7478b7695ab172c33f8ad910d6227c70a808f0c6e3da424a8bb92ce22b549eb8b0316662cc476b8a96a7af3da45b593d396224f445524ad5892a2a3c56b8ad5159a3b5e0c286e5142a284c4d48c63237d2ee676b85cb0cfe2b6444f8e15220251a45dc8b4d16ba2dac5ca8b271702382c9e1cc3f26693b5e70a910116762ee42e58b5d16d62d345c4827b139f1c545bb4539a1761b8407d8539139d2b665b585cb0cfe4f4c7068b3b1dae4f0c70a808f0c6e3b2c4bc910127b125e656c93d712f12b6654f8ad916154f5e9eb8adea7b33d8c56d53d788a62a945888071030a461c2d153d39dd6327c5c08b3b278618dc5938b4d1be23b2c5bb53cd9fb62e227b0cec310e12d5656a8b0716aa4f4454d4ce199c2300c6708899295a3d829e1c68915b64f0a9e5cd9915494f0e5ca85cb1fe138562e5867f115a3bbc299839f07ae38529ddcfed15bd1d4e53a8752a74b4e949dbd5e72edd4e969d284b9289e221c39183c506464ed60518752a74b1c849d2944f110e1c8c1e293a9801e028c19153a58e42633430198fd1fc223f4137853108e21c8cb6a8cc125814dee69289e7092a1b1c429958aa6c30c6418b8a5303be0efa9a7d31728554d36960803b02de084c190532fa4fa108a900d5eb0339019e2c091f90b3a4ca40378067240109a6134836ea63b20141e88884a623103ca7f530ba8aa53ca981c08b0cea16ba979c29b03d94bc65558a9b1cda2a62975cb1f0d1e2cb2970c4111d8d4b1e5c98b5d16763e6c6e0d1f90c86370295ec59f16754ace16f986ea55f1c7438f89211a554a9e82183ff1d8e34ac91cc05924714a762ee85d70936183294dc9770fdd4a4e6e98b7684e349d4298853304e1) (ReplayFast.packedGroup 6 0x3a262f88f331ccb12e438d81f09aaf0bd459d8b950db62a946ab8c5117265124b9d92d7164e007c1c88b5d09720d9c57c8c1b2bf60ba453b897527de070489743918d1e3fb44f18c6b13ce318c50a8a770dca47ec0bd83912411355e59d8aa505ea2e5436d8b113212499c2e58b9316ba35e496b89789a4709ec5a64cf79fda2cea3a2c3ed1ffd016625c883f0e8a16c402e805f107a3f8445b8a1b19ee578467380590c4933de25c883f0e8a16b4a43805d00be20f467b88b7075607a418a4cf789723f84633c1f10f4530b6a4385ad0b5e55c42338b9c94eb02248c54a598bf257e2209cb67077342545b841f183e201ec02e87eb08261dcc3ce826f00be0174c7e8b6b2be648641dc87e9169a4ab431b885b14ee29c45168c63172a25de5c48b8104133b541048dc68fd32e544108b271f922e02209c05d00f607c402f87e916d6324c5a6883f0bf22e542098b27150a28b45bb88212d1a2e023f4c07b0bea20fa3b2c05f1729104e34a93b6877301745c942098d1211e4a6641f180f6017402f87930126475c2fc85f5003e20ec05788b682cb3994a7840af82ca35ca040c09323ae17e400f87930101024e2fe91d680f701ec25c94f101460ffa040d12f1ae61c7c14981f080f7020402e95f300f6017c1b38b9315be2cec5528071162202bc57c4081877212e43c980810fd21d94209809304923cbc00f80410d8a43d2049c00900f612e43c981f10056024c96b801f0412502402047e99162327a3b2c0810772002403d84b90f26017410583ff0486475c8e781f127ca3b6a209c3b909721b042509508810312e4040816588263b1a040cc9f097101ee25c94f10972475c3c9883b00be0d9c02e807b0dde1bec45891f10c5d01ee25c807b062e01641ff407b80ba017c25c879310764b8445b405d80ba2f6c3f483b52dd6020463387e900f612e43b281648edb0ed441b89768ecb1c7c932876528a5059603d801d0102017463387e902ca198c25c805f06ce2964a78974d107e3c84a2998890c0e1db4643863494b329640408c670fd2059403d84b900be0d9cba6871f24ca29d4c44800b099a3afa52cc08118ce1fa403d84b90d8a1b04020821128a61c7c93247e982ca0174331807b00be02041b3990882cb01ec02e866d0cc62f6cbcf88ad18f6041614b80dd884a10740b2926c80f701743368bdb0c6e020425c810500f659d4bcf88ad2c7a314463a8c7b052e327c3b9842501ba51b459d8b2716ee2b0c5a68adf08a65d1203dc081097201745ed87e9076a0c5403d81df29dd1fa602e86630102017c1b387e9172a2c4457c95a92ba62b7cc6490ec80bb017404084b900be0d9c02f94f101460c8c192942d0eca0b1462883f68fd312e43c5c5f1174a1d8c6964105810243fc25c405d810212e43c587e914b222ac63381050012017c1b385091e4601743c98edb107d142602f8323064a50b467b410594b222ac3f4878b010212e402f83670a1218cc1a4862d00ba041461686c129065542616c60723ae5882082c05f185a041475183228a131fa402f808106ce1e2c00584b91a464c8c28485572c421e4c10587709a47149c8e94c67810220a252cc08109721c4c04084b900be1fa41b390a5193e21bc439829d321a5b24ba647e9810212e402f83672cea5e7c4568ec310e631ec603863327c63f7c41d478b81020ee6a7884b8821f00b4761984c820b017c369862c811b0d9cb10408180be4864334810f020a61148e085fd2d9213a43c588750f92023450687e901160204bfe868929e22e54410976f28c22a0a046c669021e04148e096c90f1621d429398450bfa296485383b901192966082810f0cd21e2c43a91c12d92149c94d478b820a61142fe8669021e4704b648e89106e4ab44568869072e1d343c58c67309a13f400781bd250d1e2e33496c9214e023475283b9a2ee57221cbc14105320c4c1dc4105821e3a2445686692e9e55c47438e8d0bfa20dc2fc91cf003e0e5c2368713020a459c09b83b905320a5438c824925810416334957108ca21d450681051ee90e5e334810f2e9e3a1c2fc910b0c5a3a244558e8d06921b44456805f099a55c42fe86f6821f2e2440f88ab0f16017c90c8b9522c62ddc52c83970bc617e40878b4d2b5253c45c088211fd65dbc9f08d5694b3348c2fe8e8700fa458c5bb805f172a1e2c56f881f115619a490c8b4d2b524a1438f976f170220845428a83144228b451b968d164e29645eb88750f9238443d88ac309d23b8431652858cd217f42d68e8700fa583a8b1c669250a17f42d68e87010e458a942c78b103e22ac1cb85e3021e18921cbc669072d043e3348009021d023604692851ac14866a1a805f2eed458e2368a0d29452fce587884b162d1b5e56e884b15c9043e02f810f17e645dc36986d7285a07ea40fc05f2432172c8b188730bfa2f5c40f94ce8c53226466f86292bdd4a8ea508eaf0fd24a8aa53c3ed15b6225c2b098d3103a51e4161914906e20ea402e8112a93f22ac44454998c722d72a4bc6db176e2c9c9df8b76a923469c5b5548b91622daa4bcc6390d1e25e2468c8d1262e362a874d0e90c392fee6cc859d17f62a7a5efcb5d154a2b7c8d98af8955b42843228bdf12312a3e5568a9329d62a3a556caad06620cb45584aad959a0cdc5565081a1024292a1acb5d10a22e227a9cb031b32)) (q (ReplayFast.packedGroup 6 0x57e40559391064634ec960820d1d463e1c2ed890f3175005e5c98017169a102456f8e0d240e227c4558cf888132e4c00b8b4d17d60bd47df889f2c422e4c7df88ab16d6227c5ca8017169a2fac5618b1106560bd4302819508122d74426868f015602f42de850f06460c940488d2d16ee0f140f980110ee6074460488868a1f02ac5d28e89121e34b2204c60509726114743846717ad005e5c98fbf032a24c456f840909722d742db95d316762c445c0889f11562e545b595a9109a0d0468386390c0a12ac0ca8b81016e330405e883f15862ddc3b981d12c76115422680170ada4fb450a8a130a1e318c82a49318c0a065405e8fbf16ee22ac5b58a6d097203d45ae44098b6e18140ca8593017a2ddc7de8cc1234e20fc44f8ac30ee656a42de8bc700ba0b3c2044701878a318c5a145bd8012028c960440983a22e542558b8124322e2441095a12ede3f6c0fb8a8505da2884516873321b2426428e8007800e605a1b3d02f074e2f647e74195832a27a45f8840916d60d9c2fe809318422b0c2de8b9321fe422c6ad871b16ee60545c445bd88120d9c04985fd132222b475f43678f161c0420495a916d606546358a1513c626946908c6313ce26445ca8b4d016e2cecae990970b7a2b7c4988b93115a43fc5888b2721da120457c836716ba213431c8fd31ad242ec0268e3e9263348484b8a7718c6210c733864d19c635a465a9195126116f62048b6b0e022e543c58b4d032a278c6908b3b212e574cad48c6b142a318c4f38991016e43fc59384810b7a2e4ca2488b72e76399c6718d6907f224c63728159208d16f63c58701081256a40ca89e318c626445ca88ad240e5bba204c19513ce29dc4f48bf113c6318c4c88701172a1e2c5a6874f016e1b6c458860311562c445c994490b7a2cecae98cb518264f5c8eb90ff16ee2b0c6ad840906ce2d749a4869f0c86488c1e793f68813279c53b8b1116ee60fc99689ed11b2278c6318af9315e0f2c1bd90ed0caa1aa44738bcb11e624c416881890811304e59d8b1114ee2b7c5d9838b23f62d7476d8d828b7b26444558b930c0622c42de8adf1c7a3b3c5bb45bd812606544f18d210e022e543c58b4d21fe0f54044802116ba3c0c073419598262b7c2de860327ae475c0ca8a5594aa53c20cacc1315be43fc2de860323ae00849eb8b77132222ac5c988b1164e1c043c58b4d1676574c2298ddf0b42190c0308b5d01d60d9c0ca93608b7b16f48824f03812a48c22decf030f16304c5b58c21167643fc5938b4d08a616f46ef8b5d2e763c8638d805c9e071e2c6098b6b1842574c59d8adf21fe2c9c4c88b4d2116475c5bb802108a6377c2d0973b00c222b48c58ee1876e0c5a610cadf0f162d342fe83d5211647f45ae4c13982617f4526908b0e3a53c4666807d1f8d304e4c88c13115a2e4c3c588b116d62d3459d921d0e2630845bb4c139826441276dc9910e022e541b38cfb1e66180c6ab88b69d9f17f48454c139322304c59d85fd012638f45c988ab1d7f43fc01087a51d130c8c07480e73176021c0cf4e878bfa01743348e87010e40ca71ecb1101262b0c0e889910e022e5442c838b116e1c9cc6687731f2e360e38d8f489827304c610c45321fe2c9a609c78b169a15fc2c98b1105ea26443808b95016e16742d0806b18262e4c4558b6b2b5218e45ae836715f233ec42782e92f020f2c87694691d9e2a145418b2708fa34948a28985212e23241ac81531c79304e2c982f513221c045ca88590c8622dc5ae860306ce475c67d49918e022e543c58b4d1f7a3f748378b3b16ee2c9c2298c13172651246c18adf132230845b549918d2a193490e89e318d6279c6318a1514ee221c6b4822110be42d44c84d838e02304ca248b931fba2ddc8378b271f7a2cec229878b169a2e5441e860316d65cecad4921d01ea278c63589e716ba318c50a8a771cce0d9c2248af898273f745bb878b169a52446c180f516ba304c02e4d839fba2ddc64f8ac315be07448378d5b29222c9c7de8b3b08a61e2cae98701172a33ec40f8b5d0c7239ea3b0c05d28ce2d72380c7011b062e4c744929718a20f8c3b088969d133a243e487011b062e4c438878b1fba2ddc02f8b5d169a3ef48d3883b29223fbc07a8ea527260fb43b488969d131c046c18b9320de327c3c58fdd1ab62ddc5938ac300be2d745a68fbd107a524459d85bd01ea114c4f4904915bd360e3808c210e02017c5ae878b16d618f46c18b1126fa3f7459d8b7707c6494c5c48e7714ee279c2de8f031771360e5b5805f16ba18f442387010f162d347de8b3b1b0618147ee8b77177203d44f3918915bd360e41e87019b061c02429cb3b16ba2e4c5b5863d18d601d44294d8387da0c8c3d2c0a329e11c0602f8b5d113e2e4c4528b6b0c7a1e2c5a6868b114e2c4457c87010c0a17f459d895314ee29ec4f38d2514321e946ef470180be2d7444f8b93108e229c4528b6b0c7a2be46c182e905ea1e2c5a685870e01360e3c58b4d15be422c8fe4cf599ea0c226abc71500b925e622090d88f0b18e422987851b050e4659d8b950db60bd47448aa51aae01c43b987930f3a1e6425c8b2716ee2d74229884d1fda18e42c0897918ee36548b587c915f23bbc1c88b929d132fac59d8e8916ba160431c8b95109a17c479986db177231dc8b58af91ffe2e9480e83eb2011) (ReplayFast.packedGroup 6 0x50dc57c8b550fee4dc229cc0350ad2061c3714391814a2cec07a8b2704f6180c5b585f1169a065425c8b5d0c722e04242924b13e231ac6ef844f088a1a2c6f88b771a4a2a1450b89a9146202dc5888391172a14e476597bb15862cec5b58b4d16ba18e4242924b13e231ac6ef844f088a1a2c6f88b771a4a285c4fa8a2f14621b8485d85690b7a172638a92188b7b26a42c08fd30c32506c02388c5202a273447b875d0ffa13d229cc89f10a50e4634586390b0221347e9861925123b54b9380470a7109ee0ca80a509722d7459d80f5164e0e442de8b95292218e43478c750b923ccc5bb827b18823b5c5a645c9872231d42de8b95032a029425c8b5d29221a3c59d863901ea2c9c8d38b81004202445a68485266a28c46928061142e45e407545bd8722227c41e43918722065405284b916ba03d45938b810b7a27c42e48b4d090a4cd49258b9510722daa2e4c3911a5916f66358195014a12e45ae8b3b1726190c2c080b700ea167a1c8c3910b7a229441e45bd814a03d459385bd169a06545c084b916ba02dc5b58931249916f61c889df072239ac5888773032a029425c8b5d16762e4c32181930b0203d459380911e662ddc5dc845313ce39ec53b81c123f6362c1b9831515bd02460558021215e414c04843919726065405284b916ba2cec07a8b27170202dc2de85c9169a02ac6738af91f9a2dac70683910f32008462e4391972a12e45ae868f16762c9c3b98b930c86064c2c08b8116ee1e8c5dc949730b2114c89d82150722279c1778e7b0fae399c0ea45c9972a190c242869f1d8228c403a89f08b7b06545c080f5164e029459d84b916ba2e542e48745169a2c445c9883d116e16f40ca8b8101ea2c9c0528b3b09722d745ca8745169a3ffc32193f915f20fac9ef86b720391d1634f8be7244517265ca80a51676065425c8b5d0b0203d45938b81078a0c8c41e8095015622dc5a684850d3e172461f93a48b7b1a2480e43d5890a08f62c387c283272e4c423902b289102962fe823d014a2e8456f40a5847a3ef42fe80f5014a2d34055901d03262a041ea8e6b16ae45d401090b087ab08f42fe80a5169a2a047de8193203a20fc07a83d522ea22dc8588d3900410f565ca823d0bfa02945a68a811f7a064c055883f18ea339c1ea8af90f32009a052c2f5047a33342fe883f0ee63ef40ca85b70fd22e542de88b118ea56a4a2480a50f3233ec1eb8973064116f63f48b9501ea2c9c0ca8b81090a08f466685fd107e1dcc7de874531fa2d7434f890f150a28b46e385bd1711243e8d38b95032a4e923a2c5b7116e56a4c228b5d0b0e1d123f4cfbd0bfa03d459381951702017c44f8e6b18462d745c98b1116d6211c2638d8b1dea49323a2cbc72b4d08f62fe883f0e76065407a87e9169a17f441f87731f7a2c9c11e88ab2922227cad48b950e8a2d74743886904dd1d165c08587109a34a4c708fae847b03d40ca85fd107e1e8c3f48b4d1f7a2c9c5c08b930e8a017c7358c23098e2d745888b6b047a211c92697d915bd1d165bb819501ea1fa45a68441164e2e045ca87452be620849f9474581ea17f43a247e98156347a3a2cbc725b201f47e145bd999a2f1a0c9d52b203902965bb85fd01ea2c9c0ca8b8126fa2e542de8b9326fe1e8c1ea802b010e064c2d780eb0c6e19aca2a8145047e2d745b5841b0d1e0f144438a851506349464c924d1cee2d345c480a5178d16f62fe8c74814b029468f8ccc87ab49545b58b9326fa2e540ca8b8101ea2c9c5bb87770bfa0f545e38b892be61fa48318b4d14562a0c4bb43d59d36333405193ab29da339c08a40f5832a181400b80f516ba017c25c89a307aa243c92a8cb9107e577c3a2877307ae56a42de49918ca239ca487cb95109e512490c8af917763bba26bc581167503d600b8605032a02f45bb8e6b09ae2b7c41e94691f9a2dac07a8b4d01564e447ff92c10822351a26bc0bd16ee06545c084d715861de417a8605002e31d45c98847172a1d145a6869f121e577c1eb85bd864216f44b9c1f3178e5682498c85313e1243e3028fcd002d1d160558ce71f9a577a26bc0bd16ee005c0ca8eed1ac632e44538b6b16760e4469140178c0a330400b44c780be2294aaa42398c7a2daa00bc2391586005c0ca80bd0b7a131c56f84d70e8a4e4c1f688a51132225c35f86bd25b91d165bb81d116220e2c0ca8b810ef22e547cb8bc71e91135e2638adf002e216405e8b7704722b0c588819517022dac26b8b5d00be296425c44d783a20cac1c58779108e18f46c58cf514ee29c441382eb05da28844ba9153253e26944b983110faa135c347868b172a1d145a644d78c3a186408f842b1785131e05e8b770472005c42c8605032a20fc2048b4d09ae2d7426380f516d5131e0ca801710b208e42048b4d0c0a20fc26b8b5d15862e0405e8b770ef2308c5ca869f274a2a0c77898e71711102630280ab1ffe0fb4a8c8d3b2bf108e62048b9500be2d7405e8b77098e2b7c6118b6b01ea2d340558ab90471131e5618af908122e5405e8b7700be2d7400b884916220cac9de81d10b0e16046758b4d167618dc2638d2c88132be46278adf0c0a065441f840916ba135e8cb84b88813005c42c80bd0c0a2be46278adf107e10245a68b110d3e4fe431b8643167602249b085b509ae189a204c01710f2216430281951a5a))) (q (q (ReplayFast.packedGroup 6 0x2c6058862488df2f9c00f803f007a07cc9ce832329b233b42eb85dd29fa0fb423c92c103ce0c542378ecb106e3562237c1e7062a0dccb1b806100be18349f596012c2211bc3a68773181220b45328a2f0eb62e02604cb5f167a2e5c5f5d31723f52f9e7ff80ab27220fd41f994d91ec653f438c82131e3a003a2edc4970bde176a121d143171107760ee824104861e6c00f4929a01a20ba385c6391251113e2c08641089e392a09dc67522e604ec3854bd3807e00ec3688bd297b722a49e386f2978f0cb45d04bb997022ed6593933516992e860528aa496ab01848fc4ab9814a27fa536cf630ba5295e0528606948358344ffce1f1621277e4d18997a78e0fd44cb49a3914a204e44c889710261d0a4bbc643167525ceac08b368dc71094371841e92635c4498a8fbb1605243e5b08b7090af38fc84b8b4c851743ec7a28afc84b715fc65a40ff8afe31b441840f583321804384408381ea2b7c1d78083233a03d456f808326de2e541d78315038234ac0308b91104a2dac07f8b3b0516297c52e8c6b18c65adc31c8b5d10ea1f2412d8dd316ee3e1450681350c5e1f0e38984cb8d125dba12dcb9104b62e440f38ac30efa3fda145cb9101ea2b7c1d78315105a20c414581e715860cf43be8aa5255e2e02145cb9104b72ddc6e68b9f0f062b0c05092a681ff03d456f83af062a2e448b78aa501fe20b4418833d1586079c0b28b9e81ff2dac07a8adf075e020c695808b20664dbc5ca8315104a297463180ff04b62d7434781652edd096e819887505362834c86828b07ae5b2207fcb9101ea2b7c1d78d2b0116020c18a81c110ea1f245069292810703d456f83af062a070469588591722209c412863701fe2be417882ef04f62dac12d867b1d5e19a48b796eb01065794139829303d22d745528ac3001e03745bb833d084e228c3c18831118a2e546e992fb14821a3c28e920d0fb509ee69583af062a22bc487425b967603d456f8d2b028618dc03083af1722209c5b596b71f06278c6358c63134a285452f882d04b62e5402f88a30e8a1a0212dc0f515be34ac1d7831501fe2be40a1863717220fe441388252356412c12d828b03d2079c5ed803115862d74285833d0f0e1a3c65d8d6904f50a2e5c88b77173e1e0c7638ac284b734ac0a183af062a20941e283e10f860f7c64588872bc601045a68b5d0d12329c5ed8857213a631479684cb03d2509c2ee40ff80c2243c45788a316d62e541eb80fe82c3050c757866901060a348f140ff8c6e209c41291b1176a0a340768bdb1d5e2d7459d868f1efd03d65c88827104a0ba41768af9073e0f5c4ee91b101da04fc45788a316d62e5407f863712620a2c12d841b02ee05847668041016e3ffc29b8b4d2b521b9450b8a131a4a318c2e18d6901ea221a498c637104e20945ed8eaf16ba2cec3478fd313fe279c66292c281ff0ba457c813f11462e544578b6b13ba03b41eb91b1073e0bb41758b91104e209443a87c912621ea43ef87e317766144769826716ee03fc0818b5d001e3744020868f084e2b0c29b88c524b627345cf8d4113fe188c28884f492630a443e4824b104a2e24a268b8110421bfc51c8a3b198a2a1c6cf8e0b14ae2a9209fc3d7073e4e9c09f8870921f0ebc67e88710286215c506829b177614cc3f994770d01214e19082b90de51656411885b0b2a1cc209fc533083e107409f8297006120e62db86db0d1640acad447e98f062e9a3a2d36f0a6621c213dd0471f21028e13d85fb1676028c52e8d210fd2025463187448fd31b6c2db90970eca22fa3a2c6db0b6e1d123e1c3c507ae338c3d2c84f15f11d1619183e3172a56a42de4303864a06f496040d1981e4b02051c27b014a2e4441680a301422b0c3c1877d220d028e56f827b014a2e447b88ac30b6e1b6c2fd80d1060656a441695d30e8a028ca788d3e8e8b2e540528ce715f20ba41ff8b81173e3f6c881430387c6512a068c27b0bf62cec36d85b7016e034402f8b5d10a61a2c4f8946520bd034636d827b0bf65cec0c98b930b6e574c59d84ab014a2e441fc80b7172a56a445980b9105a20c406889e314e2284c2cf885f0dca0184181837302ee2b7c212831d083e0284371c2bb29cd03466318d21196a39d44438d6920ca425c0ac875101a102e652e80b918c635a213dc27b02a51726044936f298651b47574153964e02945c88ac30f0e1b6c2db80b70b922e047f581528b932c9c0528b9115861e1c36d85b7105a172452e8b951a42017c1f18de1117d172634a8b27014a2e445618787105a297463187a50b7b339c57c884f274509ee0528b91032a09ec5ca8539a4b62be44278ec7078a338c5428cc5105a1c4c6e64391824e04bc372427ba98206565938feb014a2e445c0877b0db616dc05b8153905a2974690924d16ba017c5ca95a90ef61b6c2db8d930b8e208c2c58e63105a297463195e91ad203d60ac8e3e814b02dc0ca8b8101ea2c9c0528b3b09722d742c0827b0be2180c5a68b6b090a492c31c868b13e234946f88c6b142e2ddc6ef83910dc212d40a98cb30e2a569a0a9cb2709722d743458b3b170218e46f88b770b922b0c5c097bb07f22cec59384b916ba18e4242924b13e231ac6ef844f088a349450b89f5145e26a43458a310b023f4c30c941b023e011c45e88c5125e273429c85bd09ea05540a980f70f52) (ReplayFast.packedGroup 6 0xb49c796d51a3e39148368f3124f2442c56f88b1151e39148b980611156640c19483e9182e0b045c98af90f8e3d249c449a3814a18a48b992ad0bd258c445246bb8d762be24b9d2d90b6122969ad938f2dad21062f491228d774e2456f46298bd220f42f49303014a007c31494070bb21adc35d86ed2a5601048b9883f108233f43d14841840e4f3c15d824103c6076c01884632c2d18a62f4883f0bd2029400f86292a5616c42d6945522a621047ba87a290835bac990820704065822314c0a5223e19c429486290d6e33e2314c5e926063f3460c8fd72319180e09a816887df192447542cf859e2c449de8ac28777225c44a83ef0e850b0ea938b5b1d260102033c8a5107a019c16188a507e60fd43a183ba88bb31e48b540678bd22d343148af9058621e42f485f514c217fc30188a500be0f8c4ef83f324321d0c03388950fee2104765883b15b21dcc852845d0c6e25cc56f82e908ee2e024b9ca9516022b3c1748375065a27aa420c2c307e61d0c4528067112a1fdc4ef921907c618a457c88790bd217d453085ff0c06017c98f8dc308ba2e044208a9516022c9456782e922292106bd5847688bb2cdc58c8b3115a20ba4519406785860fcc1fa8041114a277c1f186290bd217d42ff86030db6117457c887914c2017c59d8b93243221045938b5d154a019c5c448419b862e045ae8aa5164e2e2476d8ac288bb14dc90c8af910f2298402f8ecb08ba27c4420959e88bb57cc57c946b05d220ec3b98b3b164e2ddc22e8ade9083017c4f88a2b16222e4c1bd884116462cdc4b9918a908321e45938a61090a17140ad8b770eee2cec8838d85142118a61f682c38bd2180c45289a3231218a444b889931a61d0c35e82c3108251e28c4caf9114a46248bf8b80a31317fc593805f16ba17d459d89a3231217a4452874f23262ddc3bb9197172657cc3219730a32f31b444c87f725d1464e4d18b89231217fc5938603154a017c5ae85f51676486443c85e914c222948c9914300ce0ba45c9941515bd464e593874f13e228ac6c9868911363b2c3fb8dc31a31019e3218c6b1932450c177806707061f4c431518b96e63d24229941710c536167a486431b0946262f48b4ca2ff52b46834629914a18a497b87429f932dccb5f8b2116fa3f245b2517987ae0c828bacef131c53b6e0098a2b1db51a862c386a10132170a03ac64300e92afe7b1953d157e0102780c3cf1e01458e35b953ca2a71aec947513b8a5e4b62883c75b05661d525fcc3cf17f143ee905885ea1f309bcc7e50f580fa039a1c8c68b0c7a297c52e8a671932348450c885f050e26a42c385c307221b94528861d029a013c473834b2a9142ee3e98ed5246e44f46e34f058c923c12700d4551c012e9e2c38ba6a16b15742ab862ca15f1c74b0b509d9062319493b50958d524cca837d5071ffd3f267e48b46a0c71d0c44d5049873235c41eb8ce7064205a41b682bf0376289c68a4169a09205a40045049ae2a05a40054d8d91523632823c5df0942174a81bc6e10dca14645e65007ac2e175a478cc63110e35a4479815511e1012e02590f89fdf14bc2384fdf9a06200c8f244c188a61e0497d8d9703a2074c0e5903111ba239c28f85190b46130403880148317053c0c5478f8f1e026a7e7c82d19364caa7e3c5eb17493f0e4018c589f7f1a941e788869f770e2c8fd4f979bb21674855917e91a301c44684e2791564012313c5f5192d106652680930bfa3ef4044938322de008407382990c4e389c05380310832067c45596009eff0c84192816f2865083e1078f709eeb1c7c38e961c9ee30c84192816f01693d16c8183289e8717f49ad4edbaaf23b6a048c5f101213cbeb0b8d1e83d711acc8d857b0e9a00bc0f54f1d9daa2a146928a2d0b8e48cc6644f0fac6e3c0e38c8ef58e2e5872777c32d1e7254749a983cd12913bb631e8e338d1638cc9264461a05e11849504edb890a161c4e089f10b8a1a7404c97f69daf23f4c7e865f2dfd3a8e3698ea31e853b3e3028c749d832ba49268aec9d7f5e745d94d238396348c89f4d3b8332108a577cd3b15dd3ade4118e9fa10e4d522a5c54b055223ca74dd39119d6081c7ad4a498bda292201ac581108e187430c900701f600d427a4e8987c61072743c781197a39fe5ff87309c7b195c0378f8281ff20c452f8c990caa03fc28e8e729c3f4cb48c988e72d0237ee66e88849a8f20146a34d67b0624d8c4a44d59879e3ada6a3c3cd1109350634d814f0dc934fe34d930680eb31ac03a91f89a77017cb094d398bde37ea186c2ed00d60c32691c823104e40da4cbc8a11027265c4094d078e862262225c7330e62072c2254cfd8e3a1c7cb6a4cf98ec64c1267ad4550b5915e62bc85510d6e174a675c5eb20393336256859c98db227c44b4449908611220d3c337034d192e42c864a82431b6c09040918f160242498c8591261319e02f94a6955b01bc55642c999720b2262ec879276d310617a968286cb05b41b24c2398ce026a610c84f2639304e1968f0e9813212473f4be782124ff2366c05f28b1044e74f805c820750ec02e400f8206003a084c109001d01f603e800e80b7016c00740438086003a005c00b0225046600581188013002408940b5801202d2237c46f0d9a1b2c66d97fe88df11bc6b397fe8c4b0cdc9cd446f88de125cbda446f88de)) (q (ReplayFast.packedGroup 6 0x2e845c98b2715862ddc5ae8b1116d60cdc0c280130f0a3b7c31e8b3b14ee29ec48d8a19019a1b9404a8689107230645a648e39726208406287730fee48640528ba117122e545938b8100be019c5ae8b6b0c7a2f3c57c8a3316ee238c58898af28f606141bd8a77167638ccb578a21169a110497a85e319fe4ab454081c1062a580434248e38fee238a6c2cb4d0b0e3eba519c821172a1fdc47180c524321fdc5c98821172a2f3c3cc8ac30e325e244108b9500ce2dac02f8b5d0c7a2e845938b81162206147198b4d066e02945ef8a3316752f3e5d08b2700ce2dac02f8b5d0c7a2e04a6b93710d122c440c28e330dca2d3450a8f63193244046c587a32f122b7a39dcf030e7616c25d4c5e31cd503163c88821172a019c5b58b9300be2d7431e879d15861e5c5c48ba116ee57cc3b987f72432238c588885b1d7e061419b8a7714fa2b7c510891b11b24bd40e08319062a01841b98a05080e08741e28de10189238e1f191b68a7f017c5bb805d0fd614fc41f883d0ee609bc45b85ad0c6e199cae381c10da757cc5c48b9517264bd42b5cba91ce514fe2fa90f9107d12460bd81f1158601745c995f31712017c5ca8b770a7e124456f974d1eea2e043bc91748a7f01745c9921900be2e541eb8321037a14fc38e88e28a7f06f40f98ac3170220841098779057e3b720bdc72302f6341c3908669290e199c7fe8b9304c661441b7849107422b7a0bdc05f172a2e8457c86d30c6e197c33494870cce2dac139871b17022f3cad492e502f65e3cc73417b97262be45ca8ba1014a2b7cbd28c1b1c36402c65c8e250a7e05ec0c08b27100a15aa5e7c7210e46178cb0b96cd183215743628f868da71c8436987bb2e7a5b242fc85b328ea11c2369cd850e36017c5ca8bcf0da632e4c738cfa979f1c8c05292ad0b665b24b0e96d50a0a2f3ca0786d08da71c6c391805f221611c4b4f8f2f005e3d1c36997509a0f1c846834d85b1fa3d542fa872300be2e54b9e85072216587465c8cfa9a0f1c8cb158ffd1a3618cc8bb8041285a39725facaf92432217c1b983172cd127f65fa8d4f0bc6361453e88d90bd2341c2e58af9172a2b0c5d0911b13fa2c426c2c5e30b9617a44fe97289a9f2d742f88aa50bc617b42f88bf51a0e2c9c6c28859289e2e545618b3b0d1e004c6a989e712a247e43148061062e0c641b981c123f629c453d8c631432221c37286e1078a030c25a8d4f0641354e50b8a77150a217c42d82871aa5361659d8859289e16042ce89e318d6279c6318a1514ee2a9442f885b050e2e546a9cd3f0d1e4822683c5e916d52fd642c85e30bd25cea4fec9fd007a02ccbe349fd831e27f4a8393da93fb1b0446dc4a12a1e177229cc44d0e69054e0a98fc12e15054e0868bf4802300445a6810b9aa2407c2ae906e802302945c888db16ba017c5ca815300222dac29c81948023054c46d8b5d00be2e5459380a517221b6c2fb810b2fe6064c68380951aa600446c2882d14ca29744e28c63110635a444389fd078a056419397f704163faa6c2c0a5172252c41ff8b809a0f064c5c98b2717223ae45c0925b18361c4c6da882d14be326467cc71b2c15054e46d8b5d00be2c9c0528b91158600840a9878716d620b40cc85f72fe6297407480eb2c422b7c690809500c20f5c77383330b860dcc413861291b72c9c0528b910b0e33e4561802102a61e1c5b5882d033217dc46d8a5c99f3029467c8b908b8317dc2e08b4c99f32c9c2c38cf9150a341c5c0820b1d8e4d9c1e292231729341ea5891d899f334942e185bf012a0ffc7f54ccbaa0e0104c508207264132b63ca8d728b8302ac8a9901f2336170263cc77d22863752170c3e3033234ec20f829505c246b474946e3875e1b8c18a4c3989564a0a60bc8a9252a341a47cc32b05a20f3440088f896633efc4798cdd20c12c8e7db8acf89e22302248cb1107160bd405285cb159e25d424885f531fa197c7aa8b23214e2b0cab88cb91e66453a248cb6b10b2017c45b819316222e8405284911662305a248cba116d606142e5805f05ea21640c980a5214e30e431b8d8b14f628642488c790b6112465b585e3092131e62d2883c98730bd405290a70b9616bc2d985f929da20ea60bc5cb182e18bc8bb86331d1a16cc06b94d31d09305e1c58637290e362c8ac8a7d078a4ee2598c38b05ea21648538de5078a0fac1f48f2b0082266c8bb8c9923952c8e2e58ba1065a0bd405298fd0cbe3d5403090a7062255c40e889ce959f172c02f8b9516222e8419682f5014a21644ce8a77150a0a041e283cf159e3d5456cd0a71bc92b3e588838b10b2064c42f8bb30a3e2e545b581850ca63bbc9c28b810e26360a519c5e31466178c567846b2afd2b3e2f1883f0bc61e343cb8cfe946728cc2d88a8126b65b52519c4652c2d284618c81e9195a0c5a4f5c68b0d2a452a0f5c46b0f2e17e427384e30aa207aa4d1c74b0fcf3abc1da87e68e97268c506808b076e16cc3a5831a93473c0c4d149df999648cc61c49a38b6611b4c26407980f21f9e75781e91e060c6a03ccd01141a1f9c045807914d50a2634582892441159e346863b0ace1b82314cb5d27762e82160c0a50bd218a479882c10dda19c433a8c19299a3ee488e85b0858318a405285e9255a45cc4d1843508e200b49c796d51a3e475c95689a3086a45cc052862908e2) (q (ReplayFast.packedGroup 6 0x2b7c0388b1104460e2c57c85cb17d62d7216bc82110f2011441f82d7208627f216bc22f069a2164af98045107e20ec59d80a510421fdc5a6820f05ae1dc4105974d1e460184191934f078a2d745ee85cb16d622c437d850885af0294410820f045e574c5a6834d10b257cc16b8b77008a20fc41d8b3b08f24d5c5b588b10bfe2c9c00f84a308a600fca7c8a531ab601846ca42d78e3a2082117c8210e26029416b8821008a08bc5888a4d003e20ec0578a54869b1c4c41042d797420114410822f1622189c5b58b8915be0b5c50b8a77150a23a469f91ab0c7a2be45ae871309210b5e022882110f208bc588862705ae2d34ad48adf149a2884692834d08f2171c77d809516ba339c67d871303e10d365c48821008a1fdc3b8871304162ddc6ad981515850b5e0228c92845f011441f887907f2216402281ff8bea586a077cd59187e4c6a062c71f2c39018e67391cf19dd01165d0834d03fe018c0228b11018a178c63a40c581de20843c88b2700c61e3402e8b5d069a07fc0228b110f262b0c92a801316ee2e243ff8801115a3ef43b98b4d018a2b7c0e8833110da2be4c0e9633129e27c450e822f0d420b5a022c34d03fe018c71380ef17122e845b5818510421e44593806300ba2d74347879315860cdc00987ff10020d340ff8593243214fc5a685bd013223cc481868712aa23544a8891d1432267c25f8957201e2814022838711cd1a1e0778b8910021ffc5d0806300ba2d74410879315861e445938013066e06142de80990072252c04b80950d1e1e345bb874f0ee648647fa84bf1386071c66a822a897f285c54284be8b7b44a4918453f81de20841a681ff0bc61c7c38e87632b6d0d365c480ef00c601745ae85811676161c41388210f222c9c3c68b770f261dcc90c880117422b0c5a680130582178c5b5834d15be07441988e13129e2854541822f097e31d458844bf8d1e0b4c598895720210d36077806300ba2d7441087910f1a160459d8587169a0b045b5868f1742178c3c98ac30b1a163c5bb8773011e2be463a8b1125ca468431b863f0c762a14956926114423b420ffcb8901de2cec25f8063069a2b7c0478af905de20843c68b770f222c9c22987930e9e01743b9880117422d74561801319e60dcc8b383af0a162c4419b8aad0462253c4cd89c1017e480c4eb89db005225140ff92488463287c63582310e6912fe5c480ef167620843c68b770f221e4c031805d0ee648645d08b5d15862c9c52891470026114c4e087cf0f9a1d8460692030c8a3f621a6c0ef10421e4c3c68791167602946394105a6222daa078ceaf25560412077cb95014a1fdc031889f16b63a4c73c8f630d1201743b980ef1d963bac3c980f103e60b3e5938b811b0a2d72078c3251efe02d439240ef80c61fdc63683ed15f239e444f8e931ec60f8c1e2806700ba03bc07882cf219e2b7c5d08b2717022d745b58b11169a49344fc88d9216d0b3e73c889f1d263d8c033883d0c0e5e24098ca550f4503c63cb8b7681df018c3fb8c6d07da2be473c889f1d263d8c1f18b5b00ba486439380ef0f2203c441e85f90eda4e340f69341016a0c92078cadf059e2d32077c7271cf2227c7498c6d07da2be47b183e3078a1a2402e87a301de2954852863717122b0c56f8b5d16222d34bc08a3f05d2161c4ba8d7e81df227c0339924818b32c437183e12401018e078876500af238c3c680f116ee2e245c995f30f2603143b98b271586015c5a68063302a1cc456f84531676178c29f406380ae2d34471878d01e22e4c3f5826f2be628945f889c714f2018c7398637255a5cea031c0f100ae2d344718793158603145938ba100261e345bb87eb0ee643e43579407167611e484d405791c603c43c6805715f212442e5405797122e840628b270b6e238c3c98ac3002603c402f87ff10021e345bb8b932be61fac3b99219068633ec09890f916d656a49fd8b11069a4bd46dc81c7039e4d2453b8a7118c6338c8d585bd1fa2270c04a858b00c60bc40778056869b28745128bf118c6286453c8ce304426122098c5b71676574c2298d950e6232845128bf105de31dc4e38a79265236dc77998730d0d03c65c48b9311c61e4c56180c5164e03c409888e30f1a57cc90c8ba10f1a1e4c3b980130fee4dc457c80670e9e2ddc5ae8b6b0f0a2cec1a68a3304a20ad425f8adf302a5be44c18a1c897f02dc4538e6b0bc60f8c676820f1dca226a1a6c63d0ad21a342778549097e270464c89a9146e0d344314a3380ce2dac3c28b3b0c7a1fdc9b88af910f2202c52580391466287453892f51b72218c0e7838511dd28ce3fb937115f203dc0338b6b0d2218f44d2861d0da7161c5d48b4c826303c4471878d2be61e4c062877324322ddc5ca88010ffe2e845938ac316ba04c45198bf113d22f3c32186d2979f2c9c92a8e8f167528ce39884530da73f342fa8b3a82632ddcaf98b6b0c7a3b7c3478d530da629ec51081cf143236e469f8957129103c65c98b1111c61e34519806716ee1dcc0628793171257cc90c8ba1164e2b0c5ae8b95066e004c75f88010ffe2f3c53b8a7114f6288463192f50e6236e47df8b31038e073c22388f711ce23141c7864902fe03c40318130979f019c5ca8ba11ce660fca1586490c8e23345e588e712122eb45988179150a246c0224a3391c61e34af98793018a) (ReplayFast.packedGroup 6 0x241c556cb3b1b122e82483cc991e72465428f89850796576409182e91df20e044248ccf2df22ab4475890711ce011c03086370b263a3403b832d185606a45add63516992ab65e3830a9483018418781c10e9a1c54ba749af935e362a519c649193928ae4578a6e944b4e449078ffe940b20b452f8c6b2156392cc89917c93fb117c9ad85b093f3078c18c89c78e4258724e1c37b19392706220939890c717848f690b30b622a0400e961d0062124c43149af8c6e16d24aac7e726ed1c2e348870a91c70bbc49e437f86fe21ba080c1450282040428396608f7b5a24c5f460580fa16c22b5c7d1217510268cd83232f22541c85a85dc8177081405d879111c502ee046840916762e5425c8b5d1726190c2b598e7017515ae5c98b9516ee500c80d8b888813023459d8b95040a2c4425c828b0d122b0c5bb8ba116ba2e4c5c0877930aa0cdc34f86a50d46190c5a6856b0f0a23cc4738605110210223c2d83b100a0f3496f456b8faa15acc10460582fe0e3c87d440996225ccc57c981108124db419083c5186e406caf942059ff202345ca86050ee61e4425c820505162cec5b58bb71fe22e4c5618b7717422d745c098570b0261647188a1514562a0c69f895730764e144a44205875e22b49e28f61040918160468e09107e18144aa878506421ef419149559c121c6c4aa4999aa0e41da145d44f0b960a2a4aacb95011a31444aa90ff107600744cc89af0d12083c83b8a531e46541c2089889064a126418a9341190e4f9431849af972a02ec90c89af15062e4c64c95f324325dea4d7c8831729267e1e2907693332e5404695f3017648647b48bb71c462e4a4aad21909723da4af98bb7135e2e4a046cb950f2e02344cc8715243202944aa8f350e3220a424a8713133e2edc7b4976f150a2a0c6928c99269a41249609433012a5b542e18bf516a1267e2ff8c9692ab2e5447d8999230e22c438a8b9512aa2cea4cdc62916d52666046879711c524fe2bb846909cd238e41d9059107d02365ca88e3011a2cec49f871512ab486405d8b6b12aa260e4f3862892ab2a1480c888292a3526459d494f8f2e323a49fc79724a10236471808c91f7172c67d48e39aae2e5404787970e261c646289415107e4b042f680951ed25bbc49f8a8490db3abc1d382630e420dbc391805b0b61218e29584de8f7b4db4791478587c21ef4a1987848f7b0c94960936d036a17e418a841110791e1605a94268edb16bc2d6808717762f523b0c08914211bee0e08e7a8d0f47ec9cf91f88c4b061419b80cc8b8f01f42d7428f851e1f1a2dec16b001115b6a8c83688a7f1e5c64945098132025c5d744bf807e00ec368904e896b134c76344b3a25e082c6b9832105264852258d61d062d128e4f3950a892301c493f40458176011490c8ba1172a017c0338b5d16d664045c9863d09222b7c251960d1622362c53b89e7244e324c59d44a3b202017c03380a51481124605d8b9500be2d740338b6b243201145c49901172618f45d0960d162206142488b4d0d16161c3728a15193226a430c861d0f5603b4604886126d62be2248c045107e2e8405d8b9500ce2dacb068b11030a1fdcc808b9300be2d7431e8c930bda2cec593858109225ca453b8a7b13ce28642ce859f26221ba425a84b700c20c64b1b81c10c4a2b0a248d4d707da0b4e2e68322839b381c58841c3967618e4b1640bb845e2e4c02e8b5d1742011490c8c51162212446218b6b030a1a3c05d81c3078a52d20e1c0bb045e2e4c5d0805d16ba01144108c51162212446218b6b03862b7c1268af90d1e061490c82d30dca285c50a8d2513520732169c71d0bc61c7cb0b8be71e8a17620e6cb4d117e161c04a861d1d8a03b4b5881fa81772e841178b9300ba2d74022882118a22c442488c4316d6070c56f832d0d1e06145c487ff10021d3c90c86370c7e18ec2518b311f7e221c4eb88e700720f141c3894b1d8e2b0c16981cd140a26744d0895112ea349450c831100c23a345a68efb24621b9c05d856d09623fd2251c8210946475c56180a5003a2a2450c8a851a4a246c5108045045e2e4c2488c4316d601745ae863b0c7e18dc0e18adf0d1e2e846288b11030a1b9c2b284b3169a47147468d5f164d12ce052801d045e2e4c02e8b5d17121ffc4008ba1104201142c38efb263611e4479871309ca239c5bb8d5b1031128e5448a19150a34940e18adf045e2e4c02e8b5d008a12446218b6b0d1e2e846288b11030a2e2440092190bc617e43738b4d117e2c9c2c38efb2636025c25884b3228a270a126c9992341070e1178b9300ba2d7441080450922310c5b5868f18a22c445c487ff10022e8490c808f107e2be42f185f9079646849728b4d164e2a14545863f0c76161c8ef8d2501de025404b90df11e62eb41ff83251182239c56181f3049a0bbc0e188fa892301141178b9318a22c4402e8b5d17422cec248808f10762be44558b6b0c721a3c972449195be08bc5c9805d16ba2cec2c08ba1008a12443de908516d5124656f822f172601745ae8b3b0b022e840228b4d0d3e0b5c5118b6a85af22ac41d422f845e2cec5d082d715be01c442c8821092233ec60d87132be607c49634491892208bc59d8ba110f20b5c56f80711042172c92d8ce716ba02542518d4f23f22d344f18d212461128e022883e892308bc59d8ba105ae))))) (q (q (q (ReplayFast.packedGroup 6 0x32865618b4d164e32845c04c438ce617d44558c4327b253148734d0b8daa342a520c79b0cfa290247ec79b21a223f4520ca0d1481394e365953c9c8b00bc7a84e3183b60c62527c3ed149e3392714c8672e1e2eea711c8391699386e1d7919c9c2b5994c4e4e1395f242fc5524e098f122dda703c0892c6d380e9c38a1b003e62447654de7834a587260fcc1f2b8d1ae62ef86b89bab3f9c3a64db583ce1e6c86e4d91a43e36426cacac923422aba6c8cde71585313662688710cf631ea572d88115c936262fd85b49987061419d8cc3106936160228b909a2f00fca838d169abf357c0204d7f825e415a080cd7f0e4204026bfc101001a04346b9c03b1abf0fac0fd4355a92a39321a4cf4910b5040608681012fc20fac8ac410186aa05cc0b8979b02020d221aac03d06aa05cc086837117ce06ec0b88173064d0406086836b22b21404bad81010061335638a957097330c9419181f319a91f463e987d111cd2d7e5b68b4f17321a2c02f8b5e9aa7188c30f86df0c7e23aa68ac1e11a292ede50b8bb686270c4c1244cf9871257f266ac3c51c061d5a658ce15169927ae58489eb160928c62428a3099431dfc68c4c8f8ac21b62498c93110b530fe94c9021157930ae30092b0984f20ec41e85ed0f45306e3be8b80982f248418b42b7856e38a2606d00d17012fd656190d716ed2ede6b48e6720f102e642180b8884b109414b923897530f8c60b42e191520b825b1c6b719d52d6e2f084ea95ab1e6469681e71e1e11bc9ca4a4583ce309c3a64a41a1ba07947574941965e18e45a2493f87fe33f418b492d9f1a2b5a483c03d0ad923f62f0846b150123d60008c7c91970a4491a4865833218043cd926b00363c6cc8c80a7127e00c40a0814310ca01042ba8f5f01e91fd652f990a8f1f212c44345c183ce50922cbc8a907c637dc831454981124e0c0f194e48a7b17f480f90b102ce4732246c68f2edd110e2c08ad4885b117c2d64409905a18e42c08d9087df227c04643c191ea05a21c0cb5d1df62d32187d8072cc107de00083331ba9065688781f70eb6152424640fd8a7a1b9202ac0550c92191c477405590be216c1c787d511dd00ce0189455198d009e45b8c9e80030f045ca800100aa32644248381032a217c66782f51ee610b4013400180aa32644248381032a217c6678215000236f4774400199324e04424838110be147c1878285130a0ba4466892714a203f41e983ef006600043fa40fd993221241c0885f061e2614b7c95d90352185401940559932241c0ca938110920e0442f851f061e0a144c282e916260f2cb7c95d90352048c46688e7140e294430a9031006608545d44033861e32649c0828510920e0442f851f11de257c4758941119a249c4c282e903ae36ccb59805501fa00cc0aa8442832b21242cb82e907de2d740ca8b6b0812164c52892112ba510265b58b5d120e0d0c1e082f52c4232649c088490702217c28f830f050a1f244c28ccf05d22cec82b85f70246581c2e081a908122ddc3c78a4111f910261428985193221246d996b314a2257c2c585891195065606383ef16ba2164483834307820bd4b108c99270221241c0885f0a3e18dc18782850b2e0ba436d91ef1e0e5cec47588e714a206540e58b5b015610220cac94116ba0a143e481c116ee075c3c78001000a437449687130329165e1878907130a333c64c884907020ba45c88aa5018e4e0442f83ef066a30cc77f912b050a147c46688eb20ae165c49389411b3e36cc0eb8a5d0352318c1ae91ab01f9165e64c938110920e0442f851f061e0a144c28ccf05d20cd477f88cd11de415c946892712be367c0e596b314ba03f463191aa885b3ba442482e9061e32641c0885f2702147c52882850db6333c185859720ae0fbe1878c9927020a14424838110be147c21683ee861f0e046678e7d120e2e4419a8aa51b462c44174830f193221241e0885f0c6e01845228b3b0b2e21247ca4a458b5e17ec2f285f70de756a4008442d993221241c0885f130a2eda1e0cc990702017c1e0842c888709dcb7c442d96ba47ec59d43c1999e326422183c10de636f4424838110be3ba49c0851f18560a140148a4511d61b6c2c99057162210b45b187d88de7241c5c843c1920e2e4422188a90de60f045c4844311524f1a1e0c4431152216417a834317ea0ccc19a8ac3154a0f8c0cc8d3b24ba107caba82df297a0f043a1804120c605142aa870c97eb333c615805f16ba10b664c884907024e0442f8649085a26144248bb785d22edc5284beb88d616ca5dbc6150dbe06a4b03444380be110a5b1cccf10920ba47298da286fb2f541be8c9907022edc5b191fb16812ede5ea8c9910b2019c5db4bdd8ab21f1a5eac05f06fa2e525e3c89719da204406b44439932110a483c37d19322e5402f806708872dac2218b5c86fb0df45e39255120d2f1e1be8c9910920e041a18bc70e4e582c5b58c5b179f05ec5ae4bc7978e2ddc1be887914360d0c17a8b8119f61e6464995a9169a3fac38a8f1d17112f1e64c884907021c4c67c437d86fa326442c973b1c5d0df659d8907178e12e466788b105d20e0441d879317420df45614907920e2c425e3cbc716b92ede5db8e2e978f2cec64c838123f52ea664c9195130a0f2caec81231e72147c42482e9004e294436d86150cb1241e1748ccf0702) (ReplayFast.packedGroup 6 0xae406f4d4f8972216405d8d4f248d32a6bc487a298871c6c3898946933f1e2c55690430e361c4c7a4804516d62e543268593133e30da556cb6b172a164c5568c4314ee279c47d862898872ab442c8ca91886383445b92132bbd32a65b588590b260a2c32687130e360d22621cb6b172a193442c85930516217c1b984b916ba16043478adf154a61846c58fed1622278c67789a51c312ab65b58b9510b2164c145864d25ae2ab4739885f050e410c5938b6b172a164c25c8b5d0d1e2164145864d17022e8431489e318d6279c6318a15222e4e146b48d3f11e52ab653b89e70b26410c25c86289537011c08f80fa946b2a144f39310928f01147108348915701c403a488b98c626948df43078c9a216438a8c5d060e2b7a40fd371114e2b6c8bc8ce70ac24f22248c3851fa111d654a8a97153e2a6c54e8639277d0b5e3d1871b214908ee9ad92788227044c033823b05ae2be44a38b9311562b7c59384751c4e2cec798805d16ba16040228b950796213c5a6869f11162a0c41d877328262ddc229823082270b5c57c823b1726019c5ca881f02262d74621837505d2213c2484893972a1e64627481f84760b5c57c837505d22e4c4a388ab16ee2e84593832d1c4e2cec229915f2071124659d8aad0b0232a216bcb93011e251c593849105ae2b7a248ce2716750b5e5c9949f05ae02945bb88ab103e2d742c088930f92124455242d78ee60b5a11dcb93115608ec58886fd903e0e7c1e0423b9622463c5c98b1102062d7411d86e38b0e2d3211dcb93128e2c4411d806702063e04455883b16ee2d343c6877316ba2e5434f95a6847728d492a8103231e125478f87731f9a0ebc39380a51156509474e823b0f461b8c10786fd25e6506274ecb1b19e62cba51ac8ab200a2be459d80a5154a2c9c033810316ba16045ca884f08bb114c56f807108b9093e51a893d0f621ecc17784f109da093c5e14db791823a0c4454947928e2e4a4aec8c512b919064f88d2518d62a146ef859f089a415222ac4550c82377a4a6cfbf1ad22eb248bc3191d3a0c52115d2bf0e4902660c287770d2a0cdc00991831426253448b89bf0a2e18940678db7012e026486a901524c208aa727ccdd11cd02be3c980ae84cb06f4132821284df178c0f88c932bf21c8c7bf8f2f04de3444231911f1eca393c0ce8d1720f53dfe2f192ad19fe199c93a4f6d82e6336a7afcfe10c4d3536b1b92c0978f35345e393789a9b0f8c453806727a506d60da82128c4b004c3124a6fabe6019c02f8f7f14de178c2978cff1db616c2537d2d91ebd24e67d4841e8ecf205c49c8f630ece53324e7cf1d113923c609b81688c07180c18b46f386e60dec18b8af90c070fb46728603064501ae03580731785114642c8ab8882f40ac5ca409f80261acc488809e882b2c7c9408b668137026c39189c71a55039e1d79573145652e420b80e72b223abc13191ff02c234aa073cf5d1775026ea5c8b91297228acab984150de6353404d839f082e20b452e8c6314ce286422886371d5e09cc5938b6b154a2e047f88b5d01ce403c69f90a912ae20144a44451945610546a6809b073e20b456f8a67143229746318a5f143e105cab994b92b2240cc7c287c902362d744268b2716d62e047f88b77201e340c62487330882111c0e581d30b66239c4758061117a1b7c17688f0882f19a4819810702a5026e56f94b9145610543798d4d01362e447b6882d14be29745338a1f199e318c50c8b2716d62a945c08ff115f22d746459385066a255c80782e91fa252344e7409b9a9a1bcc00f94b9082a28ac334809b1f0a40cc43a811b0f922e443d28af915be20b452f8a1f14ba318c66782e9164e2dac5528b8116ee46ac9c2833518423124a4688f308a2239a04dca6f18f60ecca5c809b0a02514438a841727c60c0a20bc3b1082e4cf26a6d57317291bceab98a2b01ca1bca20ad4b90e2a3732073cb9116d62d747288b9481cb17946a68a6f0bca38a4ab98a2b2972039cac8839f1d5e1c8c131872100fa60241b4841501c9039e2f280e715f1353638a87210e4601f46a6860481cf3f6400d87230e4201f4c0480e69fb355cc51590d281ab021c06a400785d60bb40038734822f19ec757866917ae045c91d4a75b00e0c924d7c3cb25a5234e00d88d314e9244648888f689cf0e2c188830900c21cd44128441135d0a4e00d82930082081c123803108ce139c29585ac814f029c792429380363f6401893ad08be091c101980721e9091e1228293048d3f66233857109cd3f5e1c6935314e50f0667383d7078233ba7cad39f10bd3e366a795f89eff4ab47468d1f08725a927afc5e3255a2a0434242b99e6a1e64696801f3121037e0f38f330572007c06f8318817b02f42f88f33004214f40484a01940250027a8c01f0573079c3cc824504920ae49398314978f46e403383e3178d3d1e03383e31c7620f463693d31ec6173416390e297c72f8c6c94f1d807e00ec3684ee182863b8277fd14d03364c9c45a4ef98a96239a04fc185066e189404f80ce9de70944127946e9ddf388c5b54ee990720b3a772c16306453b7634486311ed13b6e39189c69d7f0dc415f81fa9d1f178c799927a8aa358749a6943289c711ac27184e70aa24c02688cd111a3d39eea0e888f1122158a73cc689299a56a272ecda919725d4a147c28f2889)) (q (ReplayFast.packedGroup 6 0x2dda065c08d0b2603040338b9509722d742c0837d13e2032c3b9883f0bd232c4acf8b4c8197037c046859309722d7432185810c06164c25c8b5d019616040468b2723f60dcc6798b768c0729dc4f392c881bf030404680cb01be180c38987170e321bca06fcdf301bd1bce85e8b4c8c07164c38984b916ba03040338b950e2a08bc93b837d150516f63218593092a2c9c5a684531bfe49da145c5930196030445884b9193e3c7c97187732e82023442c8f490fd60a2c5108c2903820c5460e899909f215ccc19428b8b26032c06088b10972327cba0885900ce0a2c5ca8a85274241da1e0c08d0b02190c922437d819631ac64c86868447488c5a640cb8182019c5ca8593044623ec5ae858104460294065808d066331cc56f4223811a029406580c100ce2e542c988591cca2d745528adf0b02190c0388ebb13ce29dc717919523f62be4588837311620f02065cadf0182019c1be86030f3216f44498af917422d743218581011a03040338b95016e01c456183310446339c04a859f13c627b4690891f2462032c0098b1a8c0716f45ae80c1231e029456f8b110c8616047dd8a7713ce4f2a1bec5bd16ba2b7c0608f1f174201c458893171f7503ee34f8c63134a32d44a6861d124603ea111cb5d0c86160404688590b260304033828b172a088c1be8a93160a1a7c6cd812113c50df632185811f7629dc53889e71a4a318c7df8d990c86160454c8a9523c2120491890ab079a38fa111cb5d0182019c5ca859310b20d0c1be8b0715060f2c1119223153117fe03396208b7b164c414408d818217fc03385bd0b26330404645bd90b2164c06080670bfe16f456f86030de62be40608067172a0294552822316211bce42c85930182019c2ff85bd0c062be46b18adf15862e842c980c10bfe0cc48d98b5d192e1e4425c460381823fe442c85930182019c2ff86030b7a172c5ae86430182019c5ca8b4d15be02945528b111b3633a48ca4603818217fc66088590b26030430185cb16ba190c0338b9515be463c588919514ee25d40528aa516ee2b0c0e88c128c0717fc03385bd998202ea228c4f5238d057e2de836e81871b8474a85651bba4192060c0a50182030c0af9463018603043b7815e877b0ef40204235a9c23d8c11a904306460c84237905a846b236ca0e415f8182030c02f8b5d16d619342c9823502be47ec1b984510c065ca2228c0c30182164c11a805f08a1057e2c980c30182057c11ace6b0c0e1e44b06415f96d6193477782348183030c5b5864d01823bbc325823501860304052864b00be2d744238b6b0c9a62bc8fd815f06e6180a0afc05f23f6057c1b983ed0dee3392325c8a7178d128e02f86f3162108d653d81cd943206060e68ba082ab3ec417940c18186055473580a50182017c5b5864d0b2608d46608181107e4e343b9864a83032c44061805f16ba2dac3268a31108e060211ac0c302aa39ac05280c100be2d742c08b6b0c9a164c58884a3046a2b7c5fd8ce91f7508d641f80c300be2d742c08b6b0c9a1bcc8fd8a7713ce167c03083191c6208d419283212c2e50741f9849d14d9128e0aa80c1224d055605280c10186017c5b5864d0b2617b425188a702aa356c468938d0c97070458886f331ce192a468cadf0186017c5ae858118e5055606184a3114e02942f6801f106e43c4060805f16ba211c2c08b6b0c9a164c42c815507da0fcc1fa98af29ee29dc18f89e729b22fec2cf8adf00c247c4b304155818617b4060805f16ba211c5b5864d10b20c8c19080b30b9a081c02094f51e920552251c0c101863a2c7a485ed00be2d744238b6b0c9a21640aac4a32621030606180c1226e02f2060c0c1018605546598b1082ab0304061805f154a2c44b06881f29362b7c5ef83311585030606180c102aa2b545528545866e2b0a060c15516d6030c02f8b5d0b2611bc9c9832115f20f140608aa48303362c56f41558186017c5ae88470b262b7c4688aa48243318c4d28887110635a430c861d02aa15144c940c396d6164c061899f0972260c5b581211dde030c4cf8aad0302164c5ca88590516310e38a976e8303164c25c8b9510b20a2c3268adf169a06044a38a310c9a217c8f78d8b06e62be458883691da6339c8bc826706d6084ca3491ce955b2e54090899f0b2612e40618b6b10b20a2c1e295e91307260c5424a31930629da4cfc59316d619345ca81211dde21641458c42860f39b45a640c390b2030c1838c9f004e110e7638411127d0c1e0908b6b10b2164c145864d060e2a1454189e71932217c1b9831700c257442cf43078242164c42c80bb01863bbc1458b95014a221c1078607078a422c7918322818704847778b6b172a21642c9828b0c9a12e45ae83070176370c22195e9078a2c9c5c080a517422b0c5a68feb064238cc518938d0026460c0f980c303823432221c59309723bbc5b58859051619345428a8326f632647ca43078b26048425c8495172a0bd4777885905162dac18381211dde2dac3268b4d030251a4552911316d621645a68593097212545ae8eef172a0a2c32695e9078a0c8c04a90970c822dda0c0c64d164e2e046f88b7682432dac5ca88590b260a2c3268aad05ea267c25c8b5d0d1e353c09092d715f238345938a3517024e145a1844307a20f4c372902d11e62e845bb818111ce1f5c6c34e0d9d96) (ReplayFast.packedGroup 6 0xb3c2c38e59013227c4159913f01de231a2dac4791fd653345a645678bf23d642da834ba71e4d6c39243458c722cea0fac2f114ca07d453488d914be26a442a8379068a0d2c6bd86dd08160b442b346dd8c461b74310456794be26a450f880b0acd1ace53281f514d2236452f89a9143e29740c286b3080e0de42b386df127a0d2c178880b918a13c431186210d221a3484389488acf299c50c8a5f146e291c47585670f9a13b440587b0991f3654558442d9d5e10b243fc32f23310e26412838919f20c2c43f90d48f5f409c3ed8cf90306290c1e783cd0f5e00e263fc82332263e4c6cb8d4b050a409a639c5170dca239c09683890615313e4ca914891d30e948b387e315dd194e192936d25810a061c5832f1b3a20c453986530ca2297466287d318c60a045e58f01079a23a24ccd16905da2662617c775065e0bac92c81cb26d2523486a902925f530a63ba832f291a0f040e982ed11024bec46084290ea930063be985b1b752fee038809c97cf1c6c38f871d17ce585ca7e83289323399c28b88e6924760f4201d35113210d468b393f51b4909d61e592910806248c5e5827506a12fde0c28ded0dd21a248344bdf8fce26b623689ac93671c6438989b3300e3532365cfff283a02ac36585da97bb0fb49fa8ce502d20c8a5e3c49700812ede43a837308612ed643a8a3d86d2098c757498b85da2312474c8e90d322eb2474ca5f14ba326463188e91105168e94b8f62872b228c94b8cdf28bd04ae451901311465512093c2b1132503f6143898b13ae28f41ca80250256049c3ec85a308a603f25c3c1431a552d668a494d704ce3d8a08bc67d022d2d0ec398d66960f04dc0044ad582da3002556c3e31146438c0b886c28e5f3df4039872f245d166e0f99240886f20946678f8f18d6287c4118eb7155a166c6ec9181086e374c1c390268b37166c9278a08955b392c39a81d31411146e6ec924f0b42146c22688e7118a0bb47c7480791e648acbfb47618bee1d82216c42d100d07963cd81e494fb0e9449f4a5b885a587a518d205118d26962b688f191e20dc24cfccb7105d26662c58a5092d31df4abc8fdf246e3b540ae899292ab622467747f3915e3e046178e1b05361fca47dc577287923e604494e507565582469cca32c3d230e01088c291a33f7c6b348998142205e2fd88d331590a4e2fd80d50526029e0c680a6877704ac8da421f91e20da20a5c8a1132e0eec6338899102e1d0a092c37505d20cbc5428a83151625d4662898511b2368c185882f06ae3a0420391f5080a087c09282a3029625a2449cb8700be2d62420c83114ba210c65a80ff129120a659f8b3d1b3a2c0a16dc6891ed2521c16d413b805a177c09d48078b5a16bc23396d08edf299c50c847f2096264a380ccc508fe2eda37bc77b1a31093e4288a5105e2093a379c75b220e231a28cd0c70b5e1c6403e44499086285c53b8a851cce1b8442d885f08921464a4746eb88da2552361d4431aa919d627686188c07248c54d45e9a43e1b0a1b6d1cf06d916f60cc839909b30f5c77342098412044a23fca67143229746318d4087831dd497f91f31ba50df69c287ff16fd0a2e56c85af051616c20f2c1e521b90a2e297868502722fda117cb1104132e04065822f00ce2e541be8c4f15f21c8442c820907822d342fa82f50e4611fc2f486890b7a1364593828b0b5e12145ae8de5078a3c5c5a145e980ce032c2fa8209172a0df46278af9045e0f04390872308fe2d342f48c7f055e2c9c3d18b5d19621214c6684d9154a2b0c2d684411df6296c403447f972a2d347fe8cb108fd17a617a885918fe346c65884d90b5e01f4b678de507d601040cd91848b7b1c8c3908067172a0e2c2fa82f510b21a2423f8d1b09b216bc2d68d072d9e379423383c507d600c46978041191e098c3e48bdc89b318dca2a865f232a45643808a7088ff210c0768ffd00b62d742d785870c6e43a48ca43c180ce2e546278af90bea0bd416091630e46454cc08872100824f7cb668d1b214e45cc42086ea86fb032c2fa8cc1019617d40338b95045e082459382c1169a121441f877305162d742c3837d24460f14c6b437da7862d72145c65f31fa3d5468396fe845f08240338b95019621647a48f3914e2318c14581f100ce2e5462e822f19610a2e5c08067172a08247a48f3914ee28849e0422f99720b02104c0cb0bea3ccc0658b8100ce2e546278af905ea0a2c38a820916ba0e2c2fa8843014a2a945618b89151e23e41be83c1145a08ba1e0c179079e13621bec38b108629dc542919510ba037c32487d0845f25d4692822f21d62ed2117cac31d1a43340308b271b860c2c6e38fc308fe4572104c067172a08bc6278af905162d741c585f505ea18dc33a91951c4a29dc53886890d3e28b463180a5169a2e2460c82091f7213ac6e1428b8bea197cc7e8cd5218e1c647fe40df9f7e42a447940cb80f62cea060c38b14ee25d4a40832d1442384453e88d90eee1cc48928db9088e074c0e588bd12c643dc473408d8e3e1c74490975680f7037c5bb80c1011a032c1be8b5d0b26172c57c871b01be01ec0338b95045e3d2414583c1144248b439843c194ee60ba1bec0df16ee03040338b9501be032c38d8f49285629dc4f383c080f703040338b9501961c6c11780df011a164c3b98d5b107e01ec2f48b5d0b7a))) (q (q (ReplayFast.packedGroup 6 0x18742c38e948133030c0908b9302be082414f85e3002e1c8408982e5013240cc43a96cf03434b542d9409981860a7c2f181211726044c0af820905ca005c39084a706ce20dc2fe801f0d9e2e545eb8099258202548e780ad2daa08bc68d80410b661fdc27d85290ac50266159808f2202068200bc0c3011e1c9400b80990752358214fc20902422e4c061815f053e36a41b08725002e54fa1b0c0c3053e04845c9811302be08241728b5d172a2134390839d0b5e01f41b0439d8cf64b64436436181861c8441f87731b520b94159808f0b5e16b4b6796d520660c8c1928373078a0d840f995e9188a2a143fb8a2d082a1d5c56f8b0d16923f94550429f82422e4c089815f04120b9406182b3011e2d745ca884d03de1e8c9bf8a8f073a1c8414f86ff1d5e16bc2d680612d9e5b54819832306e60f141b095e9188a2a143fb8975145a105456f8b771bd62ac455b8fe515190e76061808f0e4a10e467f80170b590b9606182b3011e32e42fc81ef085a00ac14f8725013227f42878016853f0e9c3f28263053e385417242098186286c0908b930186057c38a80450e260acc0898b5d172a21347478f690d9e0824bb79101270e1e64542801f145a53dc0f98b810b6a1d7a104c1210e261c540898b5d1ed22d342c38be882bf1c6438f812102262e545ae8b6b0d1e04845c982b3162206f40908b93172a2d74426830702be0e74104415f950628dc391815e873b0ea41b1816906510c1e391976e84131c8c0908b93011e044c5ae8b95109a5dbc5b58a83151628dc46c815f06e606fc1b883c515be3cac5d0415f8186045c43a8ec302bd048627f81210e2a08220b1c16303390826673917907ae082438b97151d7d08260dd8ee306e2560c1ce8008824313fc8bc81f319ce0c1c1048b5d172a21340618ff116d618f40908c930ee656842e5c7212d95048667383d707f22e544268343169a251c2c38721024229c442f83731da65c5467744ff841221645ae8b95109a030c7f88b1116d622dc31e8fbd154a061427f8b4d0dca285c5098d2518c648c46f195e889ff030c104885909b722dc64843c3a5760f0a18fcb8910b20c7c42c8b9516ba370c5b5868f18ba2a145168dc70d9e16d2198ca851512349450c92211d290c1e3898209172a2d74426871b16d618f43478946845f2d7442683068413082488280c324aa08bc1988adf018617d479984d5af1220fa198cb7704131c9c0618b5d172a2134415833109aa136c1048b4d14aa2b7c6c18bb314e2318c93b871b1b09082619880c324aa082456f84d510b20cc426d8b950f1232c427f8b8911be317227fc72731cd136e06192550bea2e545ae8cb923ae2c9c5c0820919622d343bb8adf0b0e61d4ad394550e425d1a26ac727018617d48a982c122c601041f483211f0e0afc4d2433181864954588431f9f1a2e4a061c5670186172c24a885902260acc0478b5d16762c445d08adf16d6388c51142e39fd63c5c91140d993362cea061c0d910b2044c04785cb16ba486406180ef172a2dac34783312edd030e2e580c281b3036438d82ce818733845ca80c316750b3e3918721217903662e591010ace216404782b3022619fc36e86fd059e0dfc405883701b235e496b8d2d003e068481988750056448499e41a1874e49cc99e40d98ace2164089867f0dba172c37e82cf0e2a159c06c94690342473c04a8859022619fc36e85cb0dfa0b3c1bf880b106e0acc047910116ba1b1c1e2937329960dac171933d17ae2f6426a84db063e35ac02084ff01591b1e3638b948343159c06c946910b2044c33f86dd0dfa172c7b482cf06fe202c41b8b5d167616045ca884d0566023c8808323078a0facaf4873703422a1454189e713521c5418f8bbb17b225242cf861d00c203b40a3494996ba18a631c8b6a863f21d41d38bd724e64cf42b884fb09aa35aa06cc56710b2044c33f86dd0dfa172c7b482cf06fe202c41b8b3b172a0acc04791010c0e18a406c94f7063e532c1718c0f2679202e2b38859022619fc36e86fd1676172c1678b95011e20fc66087730dfe3da4314809516d62d7436383c5064207cc7748b4c8d8f477c5a6462996ba213419183c52bd22a144f38d250c521b1a37fc7230e42585cb8e96cc8dfb227c1bf80ee8dbb172c5ae871b2086082c76383ff27260f1404a8b9523be030c597456781962e4a198c98316750b3e42c811316d62cec5ca8b5d0d1e0114047884d1306220a061c07b17260114159808f02262d742c08593109a0b3c87f879114923da406183ff012a39b49788b45160a2b4c4a093d0818701ec0228113003a2dac5a6863924ee2a1454489e71a4a28646ef844101850b3e03d8b930e26023c5ae8581059e410c3c58330859f01ec022811316ba2d3493b8a8513ce0412159c8ad0df9057e022921900ba21d43e4815f04961bfa0afc15f06d1026621c85ad1e8616ca00bc05d10b2044c0778f6924322e5404c976f150626a445686cf0d06023c31b886b0cfa19ec08b8725087a10fc1598fc11abe158c2be85f9002e27f2159cb5d01da1b8c30e409980ba0264757867d022e0e9c438872505220dbc483800a8133017442c811301de1bf48398fbd0d9e2d74047886f2a463b0c2b3809881df227c6334099972a213442c81130c1e2ddc7f88adf16222c9c5d08b6b1702398c2da8b4d0702) (ReplayFast.packedGroup 6 0x112211ac027046a0acc2f182ae856720fc38a87a303b6271c2d8913b0b5d0abe02f8b5d172604c4777828b0c7a005c57c884916220dec70e8255830a2e8211acedb0631009e38980268303354c31d861e804f08d40c080271b522952013c235208606045bb823514922c9c59d845305162c440138d5b036e2b0c7908b5d0c724c445d0801305162c4400b8af913d227b463589c5123e236450a90412af615a404f4235804e2d32107c7b31de61ec20c0c027169a0604098820f0f261e34010905304aa295411a425582622e4c03d88b719222cea107cd2d026220ec6498235116d06065248b9300f6009c5268b2e804f1c4c2db8255014a009c5ae828b1072005c59d86390302083c50b89e71bb24c44030879114a612d41644027814a017c79082550b6e04c401380bb116e649212ac2af04aa16dc38d813100be2e5400b8af900ba57cc0228b931b8a2a0c64c982e855f095402f81310e2a1e3402e961a84ab1c6c00b841904aa02541ff829e84ab2d7414592211a4a2a1414f804524ee09545ca429f8e262952145c13116d5099652985512581095e0988da909b509563c984b5003e12ca117c13116d62e045a68b2700be2d7492689f5145e161c00b8af910aa370c5618adf277a2ddc38a80451a3108a62f18cff1a3e02545888131002e2be45b58ac317422c9c56f8625123200045c9889f192102460988a8f017a02443d1937e841304c400b88e483ff370c00b8af915862c440db8ba1164e061400981ff172a213c1e580bf06e60c540e0939b150a5624bf441ff8376159c2f18c930e761e8a0ddc89f10765e24613415f957a2a7c3128b208263044c03d8b3b0262057c2fa8cb91e660b045a6415f826217d400b8cb91e663b5c00b8af900ce2e542fa813123ae2c4465c8b5d028b0f2c1714131828a04c42fa84d48263057c2fa8067172a005c67d8131107d057e0af8b11036f15145d0415f828a286c2fa801715f2044c4248067172a293441f8b110796057cbf488870d12038c65894071832124c391942682bf044c0338b9514362934588801715f22b0c5bb8b8130aa21243c28ba106f60f2c2fa883f0ee605145428a83151628b464c898511b236ccb059315315e101c0bd8b5d0a3e18dc0bc805514b6069c4af81a51006095c3aa835b090e3ec20a9cb95002e33ea0a2c0170bfd04860db8a26823b413412a41018bf21e5c27140efa4ee2d32061cb030c722c2204cc5330451023e2c398ed0b85016629985250f8d015e2f19092802f030c00b805f02022e5402b87211a0e1c8c334865f0cce521c7fe8b9330a2098c45b8b1116d6456468d884306de3ef41e2804106e64aec5528ca715be3f945a64057811e005c02e80c300be015c50d85f9149a20fc616802f0fd643e452c83d722f252941324057802e030c02b8c9329da4ab402c80990ec6308a04cc0c3002e040483d94cd07d25e6a02cc7190e263a3a02bc0c3002e03bc04780990e321c4c38b830300b25b5402b883b023a1694bb3411d802e030c38c87171ffa017402f85b30cce5f8c45b40578e26017c02e80ef1dde48645ca80572ede2a145168ca081df17d4c7e94ed107d026600b805d17263bbc90c80c300be2e5408080990e3e1c747fe80ef078a0fa402091770c6e116c1a440efad1207ea04cc08f002e030c080830301320f1419081bd0e4a50cc611937e8133005c02e8b9300be023c1578fc91dde3d2490c80c3172a570c6978a1d14e20dcc3998731069207042208637062a16cca9690a702a5023e00b805d00be030c65c808f07ae02640ff883e81331e643c98c22811f440400b937303f63ff438b81f0802f005c1f6808f22023c64191809903f605a4056c02b026e0f9204ccb5d01322e4c00b881f07da023c19180951e32019c39085cb2e2a601c0568eef19ca2f441b98897098e211c42f8a7714f6349450c8f791d29026600b83ed011e3b1c061889f06ce03ba047c01707da030c0478099023a227c6368d6d1d5e0d9c2b08ad5074e1cf4020411d8132023c00b83ed00ce391408e814506420c8c0b48371057e084c38d81fa823b0fb48a48ce5027205a419482bf04261c6c136408f823a1c8c0618017023a1c8404783ed103e019c117871b0e2a639c56c828b1d1a16cc2fc8bd325b2084c7938a4e823b005c1f680670186026408e81212c2e10e4956412182425c548e784392a5904861b8915903f63ac44e7411d9e76005a04cc01707da0c8c00b83ed272606ec4788ee2811f0fb403380c3113e31b46b686fd06ce1d9c40a936501ae3b148e4401796ba030c5ca884d02422e4c047815f002e1c6c38e8045023a2d3404c822f1cda025414f90a70412455443a4209841204845c9808f0186005c040809902be1c745ae871b008a2e5442682b3023a2d341178e6d012a0a7c0308a8f24ee2a144ba837316ee2b7c6f58ac2853f030c2d785b32cc217e496a887506c60c8a117c5fd0b8d02660908b930186005c38d8045023a2d340898b6b1d5e09cc31b8b9516ba0d0c04c411d8242030c0af80170e3a1c6c08985e32c2e30642ec91c9201102663478587109a49dc54489a70c32187450c8e6d0dca1b8408e8fa50a1a42e200bc20902be04845c982b302262d745ca884d01860a7c2f185fd1ed2005c1b380990c6e21ac757826329960dbc1e280ed2bd22a0c54489a91432)) (q (ReplayFast.packedGroup 6 0x1743c5802720862a3c05e828b00f62e4c00b8af91aae2d742c0863901832e8456f978100e20ba463740bd817a009c00b8b811676063cb10805d28c6533460c84a10166503205ec05d004e0a2c00b8af90e9e02f425581450376017c5ae81c316222e8456f97811676178c6d48f33172629bc5bb80c118b5073610482c92101070e05585f1203a2d5c41e41bb828a017412b8b3a828b017401380bd09561d3c0988017004205145ca963f0bc614f467f8d1f012a009c145801715f22c445d08adf158642fc8e88624828b02f4255874f00ba009c0528229167502f659d80bd19722c9a05ec027028a1d3c05e801717260a2c09895df00be2d7431e8b272f4a0174098937f0a7a133c6a840bd80ba178c0138131002e2be479980bd003a07ac11490d2828b01740a2853f164d051602e8da9028a01746d4874f0bc6009c00b889f1f7a3a2c852867d069616c42208027002e31a457c405d814a0174098801715f2073425c8b5d10aa12540dd82e903862e547b48f892e4d070e02e81cd038607fc1718eca83ff005c57c805d039a12e45ae8855092a06ec174813103fe2a4c58180c309a107fe02e8131039a12e424a8b5d0376005c57c822f15322cbc4a0832d03fd08be02e828b10722cec02e81bb039a070c00b8af909722d7442a849505d20a2c098807b0c722e4c9e8889f1dd611d20e1c28b004e12e45ae80170385073605281cd00ba04c430391d7004e0a2c00b822f00be070c5ae422f804e04c400b9908839b06ec02e828b002e2be487f822f16ba017c5ca81cd00f63c845c941cd96062cbc54b8375039908be02e828b068a43fc02e8235172604c400b8027045e227cc84422fa1fe017400b802705163bac0e141ff85d22a64582807106ea31ba0ddc02715bd01760138adf037601740c78cb9042a009c1458131002e2be40528b1117425e045938b4d1dde3fac0c281cd172a017c5ae89ff1f36173c2c3924d113e2f8c4f889f5107615a4517877328361bca0e6c84f07963f920ddc05d1702063e013871301010176052805c82033ec40c0405d9622009c56f828b169a20e4080805d15850406145801715f22e54b938fe31c2501765a68027003a017400b8af900be2d7411788550b0e04049de8b7680bb01740a2c017004e588202ec0270262017c02e818f1eb101760a2878d0516009c00b82af113e0b5c31b8b4d107201720c7c89f15710516c8082ae80bb2c440138adf002e2be41458b7717422b0c0c28a3f08f61b92013c0a5028a4864013828b002e2be40dd805d042a063c02281ff03e22d740db81cd1b52324c5c98a6f0ee62c4431e837b181229dc53c8a7b145a28ec50c8aa517121ec43d984ef04a6094459381850c7a396c5c08b770dca636c34884ad118e1d620e6c05d03fe05140f8828b16ba0d1402e80270376063c0ff81b7028a07c42b3889f10761dcc5ae8b3b0b022c9c5bb84530df6245a0dbc2570581063e0a28027036e005c90c8b9500ba0734b8f8a851a4a06ec098818f17722d720ffc05d03763d420c7c18f1e1e07c20e6c1311ddd06de02e8145051604c402f8b5d162206dc5c98eef0c7a08d478795f329d228549cb41b7828a01740228027026206ec02f8b5d0516227c41d883d0ee6181c5a68b811072161c72e8e5680bb01745c9807b02622cec0db88b719220734098805d036e22dc0138017172601ec0a281bb16760c7c41d8ea301c506de0138b8100ba2e4c145805f16ba18f4013807b03762cec5888ba1164e2b0c0db8185002638cc5a681ff0bc6324c4ce87a312364b6c508405d8516051402e8b5d05ca227c5ca868f0376009c6e1801715f25c9c54588d903fe0cc65a685872b4d0b960dd8027195220ea0ddc1bb0f2e0b9441d8a1b07de159a172c1bb0f2e32e47758c8503ce3c542b341bb837607360138b808377009c0a292190516005c57c833116ba0b942c9807b0c7216045c98045039a194c7048f23034a4db41908f71078a05bc0dd83f7172a0a8434796ef280a2a0c1788eb513523f4c30c80f7085e15045d741cd80f62e4c5ae828b0c7204c400b8eeb25ae227c7b48b952dde07345444331828a009c098805f031e017452c42e5828a48641458131002e183c1728b3b0bf220f441f87730662227c5c995f30c7a128c4308a7714422ddc39987310382110418a960119490cc60a280450c1e009c1458131002e2e5434796ef150a28b43ab875503e611e41928321099a05bc36a94cd016a0992172ccb916750956ae78b0a828b09540138145014a04c438a82c105920b8e44f8566859320f4745860685830a2c25c8b5d172a1a3c00b8b3b146a5bba12ac017004e051425c8b5d014a0a2c098856704aa125438a98e71dd6227c5ca8f692dde2a144f382c1012a0c94191820707ee05aca69806112a24af2160ca851a4a48c44a0833084ab009c96b8f3531cd08d6098807b002e2be4581895314f628641458a97030a3bbc3724145828a1c5465c802731cd05160138145046a36a4ac442358516009c0a282c108c2227c00b8b951e1e1c8411a96ef150a34947878461113e2e5472e817b070108d63448f6b2d3e5d0c8e04145859205145c9805f16ba009c5c08b4d164e0a2c7768255162105161648235002e2be40138b9505823b2c5888b4d028a2f3a164cc91046b04c411a88b68583009cac442b39a4a) (q (ReplayFast.packedGroup 6 0xca4065820b040607ec1b28725015a002a065c01707da0ca405e81bd03f6084c38e805b2be6294cacc40bd87da0c8c1f6805f017a23c41b440bd80be0fb438c80af01770afc9c940af83f609b401581688127560c04940a5802e2e42049c369160e0dc2048d22116a101ee6f48dbe80a7017c5ae89a90c32187464c807b069252545288053161e2a8c5c68cd925fa2da2029c05309e213b40aa407b802e2bec6be8b8a80f347b4297916f2706558c95d947080cf17ec271405d865e367c5494057808a5984084804107d20c8a022c1bd2a320ca2013c3a500f1005e05d84ab00ce01ec00b80450832007c01380570e26011202bc057015e327a02bc06700f62954022cb81017612ac02b82150e9e01143d1807b00ce05145a680bb00ae1dfc013807b24aa16dc777805d172a1d945ae88a70b0e024202ec06700f602ec2558057042a1d3c02287a31e0602ec5d08057002612143bf802700ce01ec92a85b7095608543a780450f46024c5c98eef00ba460c4df84bd08820bd41fc90f30b6618dca4382b30701024e03d8067004e22b41d780818fce21ca02ec02700f649545b54045804e019c03d925519263bbcb06874f172a015c10a805d008a2a14ac4976e808b02ec040806700ae1dfc10a874f21225624022408180f6324c5a6405797422b0c04080b70e9e009c03d925501962e5404980d9014a2d345c98b6b01c60174033802700f602f45ae863d128e49d476d805681c7009c033807b24aa02f43a780bb095609ba06cc067004e01ec05e858716ba05ec0f840cb804e01ec02f86d316b9020605b802700ce01ec92a80810196229cb068c91156e4d9c1f182371eba058a065cac3004e019c03d874f010202dc5ca80a5169a324c3b98c9124aa2e4c04982f5017612ac1fc805d002e2be415c8b6b04de2d7431e84491cc6258451682ef05e2032c50a8a831a7e35a424186f28197017400b8af9193226a4a1096f6817b1e6470140a5804e01ec4568c911699024e3448b95004e01ec92a80171dde324c0718ff08103009c03d9255017616dc2428093172a02041e28321064607cc04a85c51a4a2a1477780bb014a1ddc7d740a5972a1d3c02e8c4316ed024e013807b24aa16dc777960d0ee6229c05d80919cb20f8c8dd4081804e01ec92a8b6b01760174694407b804e019c59d807b172631441d78081062a1d1c2ea408196ee019c0138b3b00f62e4c628810316ba160405d8773075e33ca033c0670102032c0894081812202ec2558067004e020479480932c7a07fc59d90890f1a3142049c027010202ec255806714ae31d2040c56700cf024c0488081017a024c048801719f62e5403380d9002e33ec5ca806716d6017c5ae80a5172618f4bd241319272108a06cc02718a20f8c1ca8c6d0ed22ab2060c5a3072902f601385e31cd6024400b8b9519f61e4c64940938122009c05d84ab017a229c5ca8017012633ea05ecfdd0123024405e84b90e2a05ea05ec091017a2dac25c80bb0956009c7af8c230c4d02f6013809102062e4c02f8b9500ba005c57c80bd2ede2b7c5ea8a82817b024436d84b9002e1a2477780e31925024605e8b3b004e03045ca88a7012252e47a340c196ba0304347887901b202ec2558027012252e462887730661024606c8b9301822d745c080bb002e2be45a6924d01222b7a06cc0c1004e178c63a8c930ee61b6c06c8b95017612ac00b80a519fe11046888d0b0a6e04c47998cfa82632e545ae80c1172618f434780bb002e2be456f8aa52bf61ca40008a77142a2ddc510895704421cd40e98fd081b3178c0db40c196d602f40608b3a817b2d7405e8b770e2a01ec089859316ba160400b8af901b22b7c5c4963313c502f605d858100ba005c57c845d174102ee59380bb004e583473587910bda192a05dc0bd0176009c3cb81ba817702f40e181530176073409884b9004e159c42c8ecf022607ac0ce83b1076649f40b181bd241d07fe00b953882c7009c19181630845067642c8113004e07fc7d58877084a3b0c0ce83e11dc907fe06e927d005e50420f5c4b9064a025445f84b913e231ac06c41cd804e08140e1c0270f3a06ee62885668177009c3c894bb037602ec221883a8377009ca5d8b9300f61e44a058b3302a62cbc5ca805d002e2be456890d30002082c5418d130641054e2f6802718ea159a05ec02700ba02f459385f903762d345248cb902a64954ab58a1b192600743b981cd06420c8c0f980b32d5a533473c95a102f6070a0e6ccb9004e55ac00e85f9107a541c208953d092e154c18b8f411e7e5a9a0e1c6d5007e154c0da8f412b8d054e65c8152837717e40dbce6b004d05162f1873b1925030692a8026817b009c05e80c124aa2c7a060c5f9018104c6013801715f222c445390d28183009ca45883c817b2c9c05285b70db6009c2fc8a0f002e2be465c8a4d1cd6434c13281bd1ee1024e0138093193e007c0574091800227c202ec01715f221544278416804f009c00b805d012217b46609621012202f42c98145097201ec5c9805d004e04c400b889f129e3a2c9a54091817a164c145805d036e0514013809109722d7431c8581002e030457c41b7814a02f403d8b9300ba35e42c981450972009c0988017036e227c0e6418f912a3a4c7b1414580ba02f452490430f16009c00b8af9028a2b7c1749088828b) (ReplayFast.packedGroup 6 0x1d5c10b840c82bf2c9c0528b1102aa1f2401783b5309a08ac31b85a7243e364418d8a5f14ca299c0e08a1f145e247450c8b810eaa0c4c0af8b64862707b439a84ad095e1ba40668a9c80df2cec0528b1102aa20b452f8a6714d231ac50c88d9020a12ac5bb81ed298e4d4c5c48aa516d61f3431c86e922c201bc9764105820a2cea089c55f0156177206cc0d916ed040e0528f6320562274161941d020602ac80f85db16764a0c52f8c6b0209040e7b1889d283a063c16187c9051e38ec089822b22ce21ac1db92730ae254f40bd801f062653dc3a485b3020610d439245719ec62274a0e8571313638c22b8cf630e4a10f421f8a6d0ac615c40e6422b90ea0c5418b8ee103b6078c757822a83db2a940c28b6a82272274a0e853729ae2bbc71d82c3078a063c0528b1102aa16dc3e4902b02c60074331921f2a7a125c59d882d190e16045338a690ac61e9c50c88d90aca15c497f984d0c6e4f9c0898e4b1f06046c015965d009207b40d2917c8cc72c9c0aa87c91b2229a446c8a671432247490f8af915862a945b58013013e330c6ed957a851f3d8c8158e8b051e1c8439197432c2e598419185dd02d650741f6888f0aae0454015870e851f3a2c147866197a2223c92b465f8e46084a147c9971ec62274a0e94d70e461c84b0b85dd0bae125c2ab81cd051e1c3c51289212ac114ee39184a688f748845b543bd95861e1c59342d18d1619820fac71b0e9e40ac43c853b077a0f141f1941d07da14dc40a952715de029432f8b89169a2dac5888eef15f2161c3898b770f9e1f343308b2708f60d14561882d0f4e0ce452e8a6905e20bbc0fa8d2111b21accbe7922105a21012330c587197a1e0452f8a5d0f4e26a469088e305e232ec86f8d7b0201197ea0e946311b50ef629d861d077a029230ec8a122fd0ef656f8713077a3b1c14f43bd877a3b1c38f8b3b10f22984815862916760d144168a5f18d6167c0308a528c371c7c38e980707fe023229dc71b0e2657ca1ded46322722274a1883bc8a1b5ce452f409d94be32644bb9728809b14ec2c3848f137226f44d58915013a013430e861b10a2143427a4353946e26a441388250f6a0d4c31042d185a238fa325ce5308ba17843918c0317ae10b43f28bb4854b0a94abb46418ff6316231ac79b0e9918ce1c68bca8c6320b43218baa8c5f0ba4c5b408d8e260232316c7811c2d18ae2f38f5b28460102162d391058a3ffa313cf5b19d513b634f84ec832b1de40ca4055908e0152312c2eb1f6902e634a80b88c3f552c35c40f18ce603c2307c549113118364518c4c8c171c5c4d9414b87da052a304c6b7208d128645184a08c0f183c36c45ff8c1e1a122fec60f0da917e630786808013183c004400b8c1e002a08cc60f0231045630781148beb18cc5ae45f18c5e2d722f6cffd16b9178ec128b5c8a07140c5ae45d98cce2d722eac66b16b9173e3378b5c8b9718ac5ae4107820e2d72086c10d16b917263348b5c89fb13f45ae45b58cda2d722d1c6c516b915f635a8b5c8af31ac45ae45698d5e2d722b3c66516b915463318b5c8a8b19845ae45418cbe2d72282c50516b914fe3608b5c89f313e45ae45078a0e2d72280c50116b914f642c81931e0d149642c819310bd143e42c81931b1513fe4269110806b190c01a44ed8b0e19021c8c8470721138e42286ac841f21441074195800a0652160c85905810a06422828089b721344a644d590962cc2164c1550591134e577971e89230e0c24840df909a037a00bc193002d13461f186c281e3219c07844cf8af215f2266c76b0149131e42489c2806717cc019405f80be2f7225ec33d1ab912ee3ba8dd2897330ac26e44b5909a3efa259c02f2be108264168208894f3d6cb0440d58bf60352251c795096912861d78744892b0b1ca3e44879146172223dc79509a511d62f990c288bb19ec86542c391420b0a22dca63046d0886a6482208887524c104442591d2064a20cd43f0325105e05583fe8703006c1c044159ffe3db49c843ef8c5a2d721f2c63116b90e063ca838087632054a0e439d8c6a2d72028c77b1c5a121452e8d21256a0144401880512210e061058cad048e48547634363909e221a1b0c0ab2a5d005e00b8828868b005c5e24331802e2d7a18fc0171ba90b9600b8efe85c7005c94e4083802e020a16bc0171b990b2600b87388583005c25d42b9802e3012159c0172b310abe00b982a8517005cbdc426f802e3d9a136c0172bad099600b961484af005cac84255802e22d2129c017158908de00b8b6c846b005c589422f802e22e2114c0170c11088600b8b8a843f005c4594209802e2e5a102c017117507fe00b8b2883e3005c30541eb802e2d3a0e6c0170c19070e00b8b3c8377005c57041b7802e2a9a0cec017170505ee00b879e82d3005c5bc4163802e1e820aac017173d054e38d9304828b3c046b488f282673de42c3804f009a3e8205dc48901764262084d61d0211044e5b282550dd10426b0f8fef0b61040e7b192171139038e2d785b30bc249e206cc781264901e603c95648177441c40440af83b6271a048c09116dd02b63a1975c812702f41f6805f012600ec056832902660afc108836906e21c9409b800a815b024c01f83ed00be02ec4d2409380be0fb405680af037e024a065cf4914e502be0fd80af043d02b605e83ed00be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f8c06297e88e8b17248198f85026a1cee88585b281c7172443a85f107de1cec8198f850a0e041c09a87a501c657a239dc52708761cecbf48e691ddd1cee4258b4b0bc2174a212cc8b0b9217c4443878f0f4a041c2124559878a322c1e185c90d12221c3c787a5073e0f6c2ac852b084b40cc5c443c38b9221e4117887310de0dcc1e18689110e209421287a50d26548c1bf84310dad0f0e4378873053a0fbc75e85f082d717241e2887907861e94443868907de17c40b595e30b66148c63d92d510e90f0e2e4825707b60f6439d81f10b5e02641e190a70be215642fa473b8b92127c1f785f109f2140c08383c30daa28349c780e28e7314141f744f38f6a1ecc3ff84f28e6f52ccb0e44b18e461c842584701831a1c02394c71501b91c3e39085ed06dd1bfe45786ff1ade50f42bb8c7a8dff22bcc37887705be3ab22e1c1990fd622bc37f87ef0a5a170a380c0a90bde3c9237fc2df053a61ba37ec0310df7041c2f846e98a0a1b762bc83ee8d772974631868f0c7a1c02332c50107dd170e4578ead0e2114ae08385f489d70d144fb85c2898b161c42692771ad2425495b8d27187910462f090b323da126c734801d09be14ac2a9857a83cb150490d40dd81ba29045f58713098a019c38c87170e965b3cb6a8a0d10de21d40f284eb037606dc1968411046913ae349841188220c8a0f2c0dd14821c645f587172d9e283443a83730f3611ac3a681c10e9601840528dc915bd037638984c500ce1bec37480dd24361b740528b95032620c452e8c631dde5dba06ec0a50dfe13ac03087190e2e016c33280dd28aa0794148829d0f920dbc37d86bb1725037638984c50df61ba4052806708d6037441881e50df9199638984c50df6019c33246ff8df61ba438984c500ce11ac2f980a501ba079437e866510611bf65ca8a5d18c60b6c62e40dd8c6e029410f87c90fe24aac14b86fd1062037434946fd972a297c52e8c9918c639ccad68c5c8df711ac6da8f030b6625ec3f846e9a0561c4c26286e3014a1ba456f902b01262e24ad2914318f91ba638984c500ce1b760528665ae2e2b7a265c1eb066a2a62033c79b0e26006c03344c591fa2d6c78185e108d61c6438b96d7216618dc02d84972daa175c34484c509962e54c3f95308997064c4108883150632645c98e252bf60dcc1ed836a898b178438c8b5b0e2e5b542eb868911fa3c0c23590b30c6e064c26288211b9e220a262c5e10e322d6c38b96d50bae2e542628f628497212c23485770a6a13a427e866504961edc38c8a3b0daa2a1c26546658cca0dc22a1c55107dd0cde31b91a90aa1086eb44917b064500de01b85470a86371c66487b7055606b41bd83cb03fa0cdc10d84048db31c64b6b46d58bda17c2342ca77150a1a12369c8e32acd1b3e6b484d48d8f15142b380308d8b578c2f846c38016016a360c5850b060fbc27487b7055606b44ae46b98af21c2235ac5511a0110ee21d90e48c0b1a242f844958bc235442498604831f228c71d83e3031e1254aa146b38bde4072358cd512e36407a357c3c506d11ab638c86611f82357c24f97b5073a125c99d42ada94221c42da8bd6823b0ab408e4685ad0248da2d1c5cf0b451a062f696608cff17b42fa4027804e0e9418b831531120482337c0930e26535c47e97b50abe4c122ffc5e108d642cc38c8a810fce218c01785fe828b318c65a81448cdb00a43ee466b8d1e1122334c71324f5199e85385b308ca199638c85ec8cc713a41f746618e2e17b2327c3d706d245e4b5d841d1dc64fc22adc84b1cbe20042ad45a38b6a00c22b8c00b00122482090c36f1f8204822adcf01197e2eb22aac03b0242241a29dc3a5195e622418b4005975a26ac42587b71b5a00142178dc719921de446344ad90963c046fd449f8b4614fc02043f390e221bc2da8c7a869f193c83e42e38e3a186cb0b82e28633541c20e431382da0452062c5e50bba429c24f80c485cf0fbcb5c85f4859f40fc74297490be108ae38f9640842f17ec66341b983f63c742f8415f97ce1c7ca8f871d0a7e17b46af4105974a02ac5d1410394be29746358d211bb2170c030809506320c9407082330369040656f87c92be645445b580a500de07d40aa902b17122d347778b8116ee21442c387cd0f9e36fc52f8a6514ba26a45178d21249648842448095064a0c8c0f983ed0eae2be43d588e3020101be0fa8adf00de0d3c3e48103022602948a882c507e64f3c00e816305420554815889d112e1a244518b11243e057c19480950b9a174466b8b27106a297c5328a6718d628bc48e8a19171204145c08641042e10e496c8725005e06fc17381b8842f16b42d886371d5e018413990371e95057e34482c5041a1c9421f8439014a2c4490f81550f9220d45338a1902be21d431b94be82bf2c443e4916710d614d40f685650dce2daa089c3f3279e0b3a081c3f3279e0b3caf9406f83ea2b7c7b1806f2be62e4c0818ceb00de57cc7b1810317b60554815811329ae556457c853b014a2a945888b3b0676190c263411380de57cc3308e8a82073a2c10282af19da02cc5e8406f9ec605543e4902b1c760a3c58880a502061fdc40e85370abe15542ad811322a201bca9e85d30bba2c9c04a815f1d5e613443a853506e6110423185a90e4a38c490f8d9114ca29a451788d916ee2e0497d81ed1586) (ReplayFast.packedGroup 6 0x13a43e3828d0ec502063e08053813e029404089a325fa014c04485fb11324dd40e085b108820d14aee4053862e02044d1809f00a63abc33d85ab0b4e4bf439e40538102268c04f887310ea02a40408875134605c45bb8b110f92029404089a325fa06f47ba8155027a20d452f8a1f0e6211046e98b6b02c6007452e8d212056027c25582f5034e1fbc29684e11bde11e4b0e924b034a2adc0e78052834f055441a8b6b02c6299c50c8a5d1a42297c25582f504e6069c6f3805382aa287c398902b0b2610a45a68aef2056161c3458052885318ec31f8029136a115c5a684292495069e00e8def0aca2a940c28e230dcd05c643a8f7510e6593c39b87ef321a10f40b8852d1cf502068b787871d5e027c04081a7045e51fa3cccc550f2f49dc441868f16891e1e04f8081034e1baa310c5f5207e17c20d3c6730be616ba040c787013e020404581a708ba00c4b7587970b5600742f086208f2f1bac3c3c08b013e069c22e80310bc219cc52d81df06290c4e12f923b120e00220d3c09f034e02041898eaf0cf616ac2d3873dadd6007431046b996e22c5c5be8aab15921f7440d4691968a1f7474a4621a0023dd40b14313834e1baa167c0c51729069e04f80a5027a19cc2f98a5b034e084c6e594b3068a1e1a109c2e7059e16b20d3c09f0ce617cc52d808b0066097c91d89070ada606c00485750d71027e8b7809e82c320944138620813f058404f87b51d5e1f9439187e70ce60a3c39081f10211058604f84610f6a19cc1174153862604542ee803d02a5027e8b787b50fce027c16b80a505ea0584080831b03824a4a0b0c0a5027a1ed43f382d70ce63abc31b80610b4e0584b758b6b162220d4533891d154a33647598689012a175a0b0c0a5027a1ed43f3809f05ae19cc41a8a5d14be3abc13985c90c6e0bd4b758f7516d62e24428816115f22d342c3868b11c6014a0b0ceaf022e293c39e8212813f45bc3da87e70cf64b6409e87b50ce602943f38eaf2dd630fc41a8a5d18c609cc33e85c90c6e05842d8831b03e207040ef85b7013e12cc2aa87970f3d027e53488d914ce247452e8c6314be287c61f81a7191e1e645968b1715562bfc66c86910d1a027a3cccaef14ce286452e8c6314be287c645868f209611fcb5097232d2a35a4441900f0dca3f545e689571525069e5778b6916e22c2454e8b6515762bc43cc84b51ba60f2c5fe851d197e069c1bc8fd48f2f0c6c0ef84b31db2155438e9715078a0fa483685dd0d121e5c64587e28f2f2da43c78b7082c31ed43cb816106291e5e3da85c90ce61e5c5ca47e3962e336455547dd8d161a3c5a947c1a066022c18b47b5814a268c43a82d70f9262e45bb47af9d662a923d1cfeb24951e8616b8e7f10691e7e00587248f3b1a3c2694799a5f62d923cbc0a5027a1de441a8a5d18c61e4e5888b6b0f23468457c478d8e121a245ca878b95f229fcb9347898a52133a3c3c8350f0b2974631877f8ed62e523bcc2d71e1e0ef23b5cb11169a1a7cb0c4769904203ba36ec5030db91d9e64592231689020611780808e9b02243a6428f8e36044e089828e859708bc23040578bc21c84ba196cd2c2e125c02b96610626175a15fcbdf22cd06f6527914907da3b8c15f8f088153117472985e10fde50742d78a5b05220a5c05481bd111a0b2c7b147658a020b9a3b1c7212e860c6a3afc5010be91d66729873d18063d8caad97a8827b029409e874a82e30c8ca1998d302e222723a3c02d1c6216cc231961731265984b3381148dd708bc439455983e216ba09ec7470cf615649c1808922de1bac0ed85b308c6601cb30813d01c208cc53a474d88ce3622375c7470dd64e0c044974a8ab347dc3a580a4848b007c0bd8559048a081c939474ba98e2c423a3c0a522ce45bc18b8315011600c40f185e88ab3007c0bd824887ef21cc60383a505cd0aee11789888483080c7b8416f84064dcc192824102de0aec1fb4425846a2c2c65e8b00876717248fb98ad045e0a2ca61853130d50be65108cc512c21ccc17c882e85b30574998425d84b2429c2fa85f10a4654aa12cc5af0b661bbc29183ee84032c9458787af16d10686437949d10e105ae09a8155106a297c50f8b7720561cc43e495f3295e454459d8adf0b02455c552413582aa2dac5938b7717022a9474392fb205620d452e8d21249a2d345c48b770f9e06145328a2f0c821f344288a6911b2299c50c891d020207440e581350c7e255c5fb86910de504d647588ef0dbe25ac49e82fd05a9038e3f780e2815311744508e530af617842eb85d309265b54054813503b25eb2054c0a50bc2175c2e984932daa117445180a922ce3cb2054c5e10bae174c24996d5005601848158adf0d263ee40b580a9157e002412e8af8826b00ac0d081350bae3ee4b6a801b157e076410082d90481068624989fd00363cfa0b5c2e9068a5e043094135911a3d8c16c87c1026a096439241359ec6224444697750f821c92071c0311d5e16bc0a08874818b322c2e483c301c631ec1cf83b30f4a221c442868907de17c4291850127c616b42d98821018a3bba071c0e3110e1e942128c8b0b9221d42ac813520661f8c0838da6826b1e3c5c440e39916172443a86890d2a0fbc2f880e30e8a3bbc0b58a0d026a06820b5c5c90be20fbc1e18ec32216302c2d685b30bca05ac85392c50f4a)) (q (ReplayFast.packedGroup 6 0x2a12054caef051a5fa202ec00d0ce601742fb851880bb0034389867300a602a402e87df1f0a0e9c5eb83a908da4c2c18185b280bb02d45428cc515be017441840b58ed22e52054d2a30ce602a47c28875016a04660838a0c801b00342fb867323d216b48858119076a0b9a08cc673001a17dc8f481190456054c3b694d082a70b5c5ca813d904203be6a180ee823319cc00685f70b5a442c8f482bf0bea15f42bc804107d200ec5eb846320ce01f2040c82517e61b5c1978612807721d4465856c801b054c0298673001a3a9401d92d90b6500ee0298153001a3a940a0935b08e204f2006c19f02a6020416b882d14ba318c339902f206600b4015823300c216cc2d794570e0a00340a38119007609ac62287f7172a1e9493b8885160a0f2c5764233833e054c04082d700a620b452e8c63172a08cc34f96ee8467623456984cb160a08cc576413d972a014c3398153027a067c04082d7105a29746908c6324463bec38d9723090a59ea09ed88d15a6132c5828aed06ea10c2040c67300a604f41fa8ea5177621bc96c85b32a5602021fac141026e16cc88585f4827b19cc81783b322161d1409e43b385ce0fbc37785ae82a7014c0cf815305ae20b452e871b172a2d346908feb1df50c0e1b386730e0a1c0c377887507522f5c85385a91f72346c6b584fb00820fac0ba415386ce19cc05481532065067e16b8053105a29746908c6314be067c1d98244833f0c0c0cf83b585ae1e14416419f8ce6014c85286ef033e02d2181c2d700a620b452e8d2118c6297c339830310ea02a41d9cadf172a2d34426869f24ee48c477d85871ad22c9c693847d227e142455243039d8619cc0298303015221a45eb95230a5a16cc853938f1ae650bc3868607007e07ec1cbc3c504250c0e181802f0a6216cc853938f23b90c0e018829106de15b448390a728ae002c36e42d190aa2be2165c367042e38a4a5142bfa21a0fba15ccbd701c6456c43a42a98b5e0a9e85382a702820e9c9c7842c854f40cc134825d805610b2122c6730b5a34d411dd0a70c4108ce1ba861283473b0c11d419f87de05ae853873a82a714ac083910b027b54ac2f840e18c4216ca05ac5f10c4254aa054c67317ae09746039165221217d2040d0a70be1014e09e80a500a6459c1da83b70cf60afc05480890e9a559404082d723ee20d452f8a1f2706070405a809501c22d1c76885b281c30b5c41a8a5d1a4211ec81540b586460c941fa9341033e08cc070408180a6459c33d80a5015255943a680b7057e0ed41d2813d016a2c2c58b8ae7237a2c145808781106a29746318081161227ac67191ab00a20f149c18b0d1d8e4d0a040c0a5027a014c8b3867b0152559405a8b050e9a2c0415f8b0b0f0220d452e8c63074a2b9c58b808901021a7cb9340b5816a0b2c09e80a500a6459c33d82bf01521d34ab280b5106229746908c632706070428583a502a605ac1e2819b0fba51745a990ed15d9066e5b883cb15e105ae5778a5f14ba29a450f8c6311b21d9c5be8aff165a2d4c5c78b7105a21e04c2141538152014c8b3867b2aca0eca05ad1f70153014c8b3867b057e0e94052813d015240ac05a819b08ba054caa9883114ce2474588816b088216cc0308397048a0c0c04a87ae83372c4402980a9016a07b409e80a500a6459c15f80a9205602d40cd81a7106a068c5b58a6714d2236450c8a5d1a4212ac2858373081a2d34153858705b21a2c15c41a7868a128c0aa41a3814a014c1b980a9016a069a0cdc053015202d48b3867b057e029409e81f111a62ddc39182f502021e84220828a816b459c33d83b711424544298852d0c3e45340d1870d0d7a1afcaa79433016a5b542d940a98152014c8b3819b074a029409e88310552297215ccea91f210aa6631845d0efd02a6054805322ce066c22e84670cf60afc1d28373014a04f42d9806105ce140427e961d034a1c7c1548b17161e2c245828b0d214620c2154c83114ca297453382a9145e318c48e83c505722df45558aff16a62dc444983c72f9e06143ba80c9012a025c19391691ce10ae61e5970909a50aa652e8a6918c623642038f4f05525a3c2694153876e0e9439187212e86585c0a9966084fb29745348c6311b210142038f4f055212d46458887110a2a745b28b1f0a9605fc3c0827d11cd09d652f8a5d14d2261463188d9080a101c13a82a9aa2e2aaa13ac887110a32fc0a782a90d5606140c1827515210a3e33d809f0eca16ba0cdc0a900a6459c15f83a5014a04f45ca82d7045e20d452e8c630f2619ec1fb9475298502a602983b7076a00cc0cd80a900a60e94146cb1104b35c145ca4223b01a2e520cdc05322ce19ec15f82d7076e0e94052813d0bbe16b48a9852903361e32054c053057e0b5c052813d106a297463180a90427088c5ca40a9a2ce19ec1d2808101520b9c57784fd2c3a1c7cbf541a7ad862daa054d1670cf60e9428082e70101027e10985ae810319ec2d982590a62530a029d16f00a6118404f80810ce63abc33d87e710ce5bac38d801d01520a3c0b18763051a10a40d382b90b4a13920d3d3010aae069a214c57b27aa069e40887c682e32a947778cd8815304f405280810ce61f9c029871b1d5e5bac2dc8a67143229746318a5f1352118443387230cfa172431b809f00ae1a4435c8587109a1a7c3cb86190fee) (ReplayFast.packedGroup 6 0x1724040816f010e1784859823b0b5d021e00680450b9205bc04080530d26164c42c80871062297c52e8a6714d2333c6318a1911b2041405a816d078a221c3c795b117e60e247a783870cb905be10b8bd70dd505b604085c900a605b45eb83a908ce085c2d990a7271e06e20b6c5c90dd505ae083836a820b014c56f40b5801a2daa043c5c900a61bac1d38bd708ce0b6a022cb95008a021c029800d016a041411a81ff037605a457c823702d60cac1968253036e105c2f28ba5015640740ce84790aba17f48d0877702e62a149ae832682d707fc029800d15f208d411b868f079606ec174884d0b26325412691a121a606dc5428a89151617945d2841712ea28b450c88d908f206748fa900f20ba1ddc73186250de5041605a804500a60034082816b15ce109452e8c632e4d05ae029800d008a02d4349810502d620c452e8c630f210416349884d0d1e622c5848af115ae02a40828375105e297c4c283590c2e607205ac045010e014c006859310b2172405a868902da05bc0db8235037605a457c8237065a06141ba90bf133a26844ba8a191b5639f40e9865c82df014c3498087008a20c452e8c630b9202d434496ee82db17247e58ff322160b9a0b5cb0915e204144cf4045808a2e520a9c63b30810116022800d010104165b28781163d011605280530d263154043816b0bca054c022884d110e0f1480f8ba5020a55f20b5c15300a600343498045109a021c4188a5d14ce318c50c8887078a2dac0b58181214e05b42fe853702de21345808b25152a1b3c6f6818513ae18ec967416f80a61a4c4188a67109a297463188871ad228641a1900f02de21340298693106229746318887078a0b4c2d7418186e206fc8e481fb007e17f20b5c08700a600340228153109a1a4c4188a5d18c6220c44383c516d6299c6b48a1906862f9ca0f837d0df256d43c0900f01b605ac0b7c6371d5e1b943b78273179905ae4268053001a1a4c4188a5d18c6220cada8887078a29a446c8a671432297c4d48a1f10b216cc220843925f61cc439281cb03a608043d581bf22e2060206dd0a701b60dc40df81fa82a7014c0068693008a021c344868f25d62d943c0882f14ba318c0a98eaf0cfa045c5b4816b08261c9472f843d078a17748ac80b3001505ae5f3871d07d20facb0b94fa82a71a24043901f001a01143478b6525d61e040298ad716d21a4c4178a5f143e206451b8ccf16121a943518689109a0d0c0438a9d02a616cc220873125f61f243e681cb10ea0dcca40827d11020f3408e8bad159e1eda0a9c693105e29746318a65145e297c6678b6915ae2d94584884d00c249640a9841316ce397c6dd8d47078a3004463415397ce33f4a8d85dc81b7429c01f83e91f82547c98283a91f721772022cb95001a020402280a4810308bc1b3404580a6003434980870b9202d4344859310b201144128bf30dae2dac4258b2516ea1e0465e8a5f14ce29a46678a1911b221fc1c4865d1e9e3f2c03086eb06e60202022c00d0b9201142d9822f2a45011600680870b9201147f986eb17ae118c03e871f0d61011602985c9016a1a24349883114ba318c44383c5093e14fc85386210bea16b42e6815f2a5e011421f96b4816b0afc2f883ef0bca05aa054c19b1611021e0298b95016a021c2e480a90149021e05a800d045e014c06d902f10de2eec0a081370b66442c76e80a5172a1a4c043883081b7014c85240b5801a08bc5ca8053034202943498831016a29742e48eaf2556318c3b382910d5d02d6006822f2a4616cc030887306e60d9c05a82d7172a014c34988310102297463180db0f2e08ac41040db80a60034349883114ba318c1179523016a54b45ca8d09078502d602980b50b92036c05a867b1d5e00340f8822f00a62f5c0d0829112e6429c1b740b5801a07c411780530b5e16b405a886e81b70ed402e40b583462eec0a0902e801b014c339800d25fa052c86d9263132e3a9401887ef02821cfc2d9405d846a2e540dd81eb15f20ba44d7403b95a61a7c572400d801a00ec05586730bbe16b45d2843522a62d8c02093af00fa0834192403b801a4ebc33985df0b5a454ca17803b1b96431c3c487090d6e1c4c25286d8807700349d785df22a650bc02986730b5a00ec02e845f01b61a240528b950d2602d4b0b871f02aa1e2a06dc4c30ba502d662585d702aa1a243c5405d80a600349d785df22a650bc01d86730b5a1e243848689014a0b5c029805d1729021e58e8a5c80774ebc85386730bbe16b48a9803b0f1210e496c8709005a3d6c9c78fb9114a0fa468d8f450e490176b778a85198a1a4c417400d8ce600342f980531a6a16b422f803b00ba2be41328235172a06ec0f582e9109e0dd41e580b5010e01f400d803303b205ba05ac1bb00c206dc853832d061625c463192230c0a221a02ec053001a00ec33985f30b5a117c69a8dcb172a017403e8723001a19cc2f98d351b96014c01d8b9500ba027c3b58a85198a2b7c11581551b7a20ba02ec05300ba02a605a876a80bb34d402990a70ce609142f8871b0d125bbc5428cc507cd00ee33985f30b5a117c2338d351b962f5c43a805d0596021c03e822b0572038c01d831305360a5c2ba857907de1c2421d80db09ca5db40b1405d8b5a119c15390a705710036052800d0e2a017400680530e262e5405480b595c6))) (q (q (ReplayFast.packedGroup 6 0x9cc3ac8b81169a20c45338a1914ba348452f89a90d16161c02e869d0dc22e2497688510ce903a6003871308d6014c43a90cd0b660ea42fd80e3a71e4d6cb5a40db800e011c06392a310ce21a486890cd0bf606f2063c0070e2a2c9c00380530d26011c04f80b501b620c40718a5d1a42031c5a681170c6e03a42d287c481d303a46f68aa50bca565a074c68907da19bc500831e81c721d45eb846d0b661c5c38c83ed2c95036e59392a310d2219c4188a5d1a42031c5a6873f0b663fcc08840c7a05649345c0409f8e26001a023c047162101de175898a808f014c0068693000e1c9c2c98b95045e1c549518aef15f20f2c04f82e906ea031c5b582cf150a2a0c5458975198a261446c8da3061647d46fc8e8106ae33e40d481d7008e250c4858076813f014c006869315ae3154167408790aa03dcc8a4007814a001c5bb403b86ea0ba442a8ccf130a405c5288da306163a041ab858f0c2e03cc30a81a91bda232448498b4800f2c440438053001a1a4c01d902b02aa20bc52f8b6b000e215404f4007800e2be204fcadf06ea30d4174902b0b26333c528887f1b460c2c2c7858d03961b7c4648909009620c44b3837514d2236416a404b8306012a043c71b0076554c5a680530d2620c452e800700762b7c81580818b0e01f657c96331711001e052803b000e01f4325845d17ae17843ac80e280fb2c4403e800701021ac421e8d5081032c9c01d83ed000e1d4c03e803b17022a9400681ed16d6014c34982d7105e299c50c891d14ca28bc0038135088202043448ded0dce18dc25b92db0b6502061f694d701b61fdc2d987550c6e2fda03ec03b2aa6001e0528007169901160e592fa800f0034029869310622974690803b2056011456f807d16d6488404a8a671432297c66784ab16ee2c4402e8007104a214443f8b890e3605545c0869d010e2a942fd82cb204618dc5618d37003605dc074400796ee40ac91080950b0e16fc50f84ab0686164c89f808102aa2e0424487a705da3a4445e863b11ce074c0034081a27e26a425584bf0e3602041a283ed1b4102063a7902b0f4e0bb47cc871f07da188c07681fa80fb0294029800d0d2600ec16b807d20562dac4288b4d105e2974690902b24962e2438d8fea80fb2c445bb8053001a00ec34982d716d601f45a6882f14ba34843d1902a80fb014c006803b0d260b5c4178a5f14ba34840228b6b14ce28644d48adf205612fc38d83ed0e3e1c7402181fb01da016c5a6858724960174687913f0a22188c31b842f0b6622f422088e703a64bea02ec1830c7e34da022c00d1ddd00ee5ca8081008a0034029803b046a06ec0b48af9046e213c1e5805d00fa1a3c4438a85151625d446c8a3f217e094c69c81b680fb011402e85e100a600ec0dd823501022be41e5884f0b92027c2d7806105ce141403e8689110e2a144ba8e49082a06da03ec5c92166117c2f085af013e5b142f8405d80a600ec0dd823501022be41ba83cb109e003411b8045066207ac86990ed1fca2a0c0db898504da03b402e85fb0b92027c2fa85f10a0a1b4406b81671e4900ee5888053001a0114040803b00fa04140b6884d0d26164c0a98a8515062a2c4ba8cc5130a23644178df902de0ba41e583751b463a04c47830b06ae06a407c82a31dfa240c4ac88bd276209da0b7caf315221dd46388af482a7014c0068045010200ec03e810502a605b44268693110e43b478096a12a221e7457a90a90eea1c8c4178a5f14ca287c6678a2f02de18dc6f68a911a72125464793e912f105be39185e1216616bc22f80612d6a5b3492c821508f21bca0b6c69318aa2b920a9c693261e2bc2082c84d0d261a243478e6931162c245b28af115ae02a45b38775105e297c4c28a510c2e3a0203ec0810f4a0414022803b0bc217242d780530d2602040a98a8512ea3314417807d159a2c2c6cf8775152631c4586407d80a61a4c4178061008a1724859845f010237e456f8e4715e62a443ba807d0e3e2bd20a9c49f0d121724859845f0bc216bc04f8887078a5b3438d87230ba254bcb5a4105808a00ec2e485e10b5e014c2f8901d214d00ee029800d0d26020402284ab1062297c52e8c631a420414426803b0ece1e5c054815315ce3dec5824153856a220442689a921da12d4576924b0b0e349c0c0410580a60034349883114be020452e8c63130a1724b779709109e1a2449689eb2e1217c41e59894810302045ca408794ce28640c2815312ae4bb43734081814a014c3498c55010e02d4022808108ba2f5c2f0800d00a6322c1e28105147a05bc154410588ba2f5c2f0805306d206fc216802b020a1c948f389fc820b42bc6254081810e2134029800d0d260114255883114be297463187670f2e05b404082b5110220c45338a1914ba34846318a5f1352333c4268343020a066c5828b4b168e606425a86cf0ffe2d245d688f70e3a1c7c021819d104e1b7c43f81cb18e60ff4184419d935244fc591419b856a22046908c63135221342c38efb05b232d40c0c8f71376000c95b8173a27e2662001c003085e3eda082c2b511022b4c56e8e0b0ffe21342c384c5000604120b6c84d18c61e5c15a88811a4226a45848b4515ae12d42c38efb227e32d447b89bb02da1c6c4cc8b6682db0ad41a18b6908260ee438f848f0e3a010c082c4f11f6d021e022800d00a6) (ReplayFast.packedGroup 6 0x1c74adb40b5874a011c09e85e703361f2468086b50f72067437680b50ba610f4392419b971204f402380070336055434188211702014c1e283e907d6427c7308f5b008213a423c85750ac5066e0cd819f94fa0d120cecd010f721bb45d8419b83362ddc9af80a483370e9418a413d969a2e5409e8859000e1b6c023811d014a2b7c3498b3b16220606052883114be31ac52e8c63199e15fc5c48b7710961f3c3e6913f1f2e06048d1872f00e61cac18841819096239c504869f0d9d04761a18181023a02920c1c44d00ed04765ca8b4d104205545c48b3b16ee574c5c08adf10960d0434982f91f8a12ecbb48a39150a0bac0e986a90f66047491b4181814a2e545a6816d96222e2459d8b7705662b7c42582150d2620c47e28a5f14d20bb41c08c6b199e23645528cab00e21134917924f00ee0bf45e0896721ed04f6052816d03021ad45ca8155027906060b687c9074a2ddc5c09345097505b60b68d010d6a18dc0528b95074a29f40c0884d000e2cec5bb8b4d2ba613b434f84eb2b2905b60528b9516220e9453e816d03030f1469892c482db1f240038b8916762ddc5a6884b14fa0d14561882d2b2a374c19c8a5f14ba29a435481cf143e31ac63188d91b5e397c8d28e4e808f011c052416b943e31ac528987b1849011e5ca8047162105a62be804082a71b6c355961882a316042c841118d525862082c5510a8614042838bd700621b540838268808f011c38a8b27000e2cec16b928316ee297c229810506720cec1978ac3154a2b7c74d95d30461041642c80070db6011c3d4815315f209644278b2716764a0c52e8c63197e2ff453488d905ae56545bb81050b6e05a408884b502a2154407b84070a025e043dd984c82d330847c54105964e2cec9418a6911b2297c6358a1f0209054e003804702a60f141e783cd02d2532c4188a5f14ca297450f8c6b138a318c690816d0e2a2c9c59d86db10b20b5c5bb845302d606040c18823109a2fbc75b8d4b099a3df41428a08830739546688547285106062db8b3b16ee114c36d88cf13b606042b486ab1caa33ac411816e83032cec5bb84530db61604227856f285211e47e3816f96762a9429d915715bd05ae59d8859169a574c24089e524ee3df44768a070cb6142c5eb816b006105b61e294cb1d5a2cec42c88810e461c5459387a905ae2ddc229987d0072360452194892ee2352c1428b4d0fb6113c2b481578e421b520a9c007008e1c540b48b2716761ea442c82d725062ddc52f8a5d14d2114c50f8c6b18c623640ab815282d30ce419d832f15862a9456f83a506a219dcaed4157964e2ddc53289c530fa29a446c8a5d18c6297c6358a1f05ae1ea436d885902ae16dc09a8111100a3e2a0abcb27020b2ddc22982d70f5221645a691a5020a27920a9c88510462fbc7be8104826b12d408cc5690aa203dc2f88501020e2f5c819411188a620c453488d914ba318c52f8a1f00723604521948907821f6c75b844f23a904165bb82d7164e352c266908723e6409a023cb89008e044408241178aa221d2088c0a501b62c4412c8b95014a2bbc416810f94ba318c38997e8820b0b5c0238aef0db6001c42c80a5172a2c445938af9167609645bb8c392b2a114c52f8a5d25f6287c4c28c630382012c6d78bfd0f9e1eb440080f9020a160426a8f7d11cd04162db868915de1b6c2a891d50be205240ab95e31d020d6c56f8373063503e659d80a50ed6574c1378f7d1411011e02380a481ef15a42a140b590ea3ab433c831280a73ffc29d4047808e001c5ca8b3b016a16040298adf013e036c5ca8b3b0b022b7c04f8b11164e1a4c4188a5d18c612d45328a2f14be2e244258713170260348a18dc71a8e06bc1768482813f2cec5c4884b013e2dda029c007167602d42c08b89109639bc06d882d14be29746358a3718c6014c68087c90e262084bf488ff0f6502d6593800716762e244258b110b6e1b6c42c85690aa20fbc2f88107021a02d456f86931062299452e8a2f18c603dc506887517ae13e438980410d922e04bf4976f05423f0c0ae86aa81ef2c9c59d883114be333c6358a1f1712212c16b8b7708a620646918daf1b62027c2648a08816b2c9c35a80c70f920b5c5bb8c3908a639fa023c0a5172a011c06d882d14ca28bc05a80f390424b32074c6fb1419036e38986c8818f046435a40b58e26011a029cead066e07a471c40478db6001c42c82d7014a20b45328a2f00a60e940238b3b172a56fc9a28d4b164d014e5ca9785014a2b7c5bb80531676160404fc2d70f4e2c9c6a583010c59014e56f869305ae20b452f8ccf143e012c5888b271676352c2298285169a09bc2bf851f0e5e2822025c4cd1675011e16b8007105a297c52e8c6b18c6011c756855116760cdc03083971db1011e003861b021e0e9443a8317001b626cc449154800f029458880070e2a001c023800d016a014c56f902b0d2603743898b8915f22e0456182e906ea24a43be8c4114be01848a18b5b0dc500ee7608af4801b001c38a8053001a011c05a809f16d62bbc56f902b0d26164c5c08af917122c9c3bd8e2d05d20dd43098a5f14ca29a480b8a510076333c51788d90b1e0f241e38da30c822eb401c8905118225ac02581c9038a0b5205ac0070e2a036c05a8007008e031c06e871309564a8c029902b0d2603a431b8eaf10d6)) (q (ReplayFast.packedGroup 6 0x3ec5a6409f824e3b0c299809e826700641178133026b528415685cf141904ce00c822f024e173c2da8bd710e2027e07c80070f92027c018829b2571049e07c8019045e001c0938d0110ee2f5c2858b770d2620c452e8b11172a2b7c52f8c6b013e2dac5a6857f2df62e2434a884b0f9e0514473412781f2001c3e48125013d04768478aa4813f2e5456f8b4d023a15fc04f412580320aea08cc33919e1045e3ba87f9109a1a7c11e848b09122e6404a9231011e349417782f1150a36da074c81911cd01a62c086453221011e086857d0be1006605280690e2a011c00c80690e262e545888af915862e044108bfd067231944944047803201a40238007020a1c543898b9516222cec12c80e8821f2cec56f8c33154903a656f882115de22145418b1115f204942c0981c818f208462b401980d21c54034801901d2031c7b940e9803201a43898b9510422e245618b811252299452e8a2f18c6397c1e28c00803301a407480470bce043c38984ab000e43bc3498b9516222e245c08adf18aa2cec2c0884d042a16dc76a8d4709aa12d4854868911da2374675891300322a94418807114be299c8a1891d05da40d2087c5690162175a074c04700d203a40528693020a182c2f441058f3658dc0f38c8502823c545068a44818f0e948778317062a17a4042812103c2155460b800b018d03a60528b9500d21c5458880e90f4a01a412c810f106103a60348b89169a212c4188a5d18c603a434f87132edd03a65c4884b00d2011c2a8871310425dbcbf48689078a03a408b824b17ad03e60038b3a81ef15dc234816c80d301a405240ef82ba049a05ac5690ba501a60778b1100d20ce419d818080d32ddc5888b95008e02d40778105105e01a452e87a504b2318c65f8af90f4a001c2f385b70f521b6c4178a5d18c643b43448bb1170203e425a80f70bae141cb6540f9905e29746318885100a29a446c8a5f18d6287c59d885923aa2eb42c089d511c6294417888c1089a522497f81510fb501a607780b5008e046442680f9105e01a452e85370d46318c4438d03078a086c5c040f983360552034c069000e2cec05a80ef023216044268b770b6e011c255882f1caa297c5328a5d0d121a9450f8a2f18c622141e283cd00a623dc56f8c5313762ec45c087550eae294460a8e0f01f101a600380ef016a011c2558105105e2974631813503462e044028bad11ee23cc49789bb105e2974631813514ca28bc52f8c6b167604642c08b770b6e1b6c0a8813d158606540998f7d0c8a11347c18069118904ce4178a6911b2297c50f8b7702662f2c05b89fb03124d4a09ec8e1105e299c48e8b3b0232160410a8e9b00322a94850813396ee20bc53488d914be287c59d8e9f17960f041e2887d00a605bc3d3818315bd0446205827f080d03be5ca80a501de011c0888b11027a04cc5fe8af882232ddc58880ef016a068c0aa8b4d105a29746318007167620b452f8a5d0f4a1ea408896ef0d3e1a9c2bf8af91702238c4028bad14a226ac178916911821134495819f189104ce5428cc5105a04cc1a241a38e3602d2077c0ef014906865d689ab11ee15fc50f913f14a2266403b844d12561cc40cfc51309ed03be0778b1082e7147428f8dde82db140429a40f9835e07f2077c0b50f521b6c003885916762ddc5a695d301de2b7c349883114be297463180f924ee49a438d8155170210dc6308d4702e503e65bb80f9020b1c6c0aa40f9969a20c452f87a90db6216407c884d086d03e65a6883114ba34846938c6314be333c635913f1ab21c6c5c08805133223cc47688f714a21004489851b05da2fea077cb4d016a011c07c810524ee03bc5428155068a3314099c1b9106103e600395d316ee2cec05a8105109a03e40cf8154820b0e942a886b520661f9408381051f823c4c2bc804081f32d344168a5d1a42349c6318a5f135231ac1d287a91ab21c6c5c08805175a26acb738b4d0686340435a86370d3e084c22a813309fd02d602380b501f202945ca8b770bce05b40aa871d09361c7cadb416d96222be40b68bfd150a33146fc933f03032a9474d8ac282db20840b68a85198a4cfc41781b9158505b64108af92e4e1a245d840f9816a011c36d800710b203e45ca816d046a070c6c281eb03762be45fe857f319105b61668b3b15be05543498b11169a06040b640f9972a02d407c80a5104204f60aa8b111aca2be207cc0a503422d340038b3b162202d402386db10b22e245bb82590f9e1f340d18b8916ee2be42bf8aef105a56543d38a5d0d521a9c17782f118c62ff409e80f8837b11345d741a1816a2bbc023800716222e2459d8b77169a574c57c82590342068e1a281a303732c4419d81b787022a920d1caf910622974631893f07fe0d8c3b583b727c61a242a885f0834320b4aca87a714be297435486a705de0bc450f8c630e622ff409ec44d10022eba05acb95008e04f400380b5033606840528b1116762b7c34980a502aa20bc52e8c6314ca28bc52f882117122ddc5c0819d0446212c72f8d231a8e08547ef83cf118d06860038047027a02d40cd8343104205540528b1117122cec5bb8adf1702212c3498e55105e297c52e8a1f146e348c6318c4910321ecc3d88d4713a106766678a1f068a2e245bb8ac310961f3c0e88d23061a1cd48be8073245d066e24d85e70e3e) (q (ReplayFast.packedGroup 6 0x2982013c0a5001a0024349819b02aa20cc006800915be265c0a58af905d22bbc815800714be135c5284009814a002438a811300be0034004805d004e044c9f5902b14be31ac07c858116d618e42cf80610e321c5c058966106ca04541db813906361d0443a405d8226017402fc009106220b438c805f01a217a202fc1050d9101765338a1914ba348452f89a918d6017c003800d10f22984004802715de4fac81581190c72167c02e8ae713d62c140b8905e80bb001c006902b10f2298402f811914be31ac31c859f14ce286417a870b169a299c50c8a5d1a421a2c910805d05121534a234119801a00249f58b6a80bf044c004800716062cdc02f81191c5a2ad40828b1880bf003400493eb000e2ccc8158b2f0d16009c5758113166e2c0c59c887914c22bbc52f8a6514ba299c4d48a51145e348450c8cbb05e20bbcac5924b020a122455a88bd06721df4abc916902fa5f3c28b819c804f00341d2805f004d044e3898008820727ac5828f790dca053402641018e162d34026c6390b3a167c345924b24424fb41448219199a0132004c00d020240ac08f80f90b02060c52f8c6b0b3e01840048e8b0e36044c43483168013065407c800d2056160408f81010012060c5e9871b02aa040a0b8c6e51fa60a24486410394ce28645888eef169a05c43728177020506761bb88e6832b00245b5411f81f20034004862920550406004800d000e06545bb8b891676060c5888aef2056160452f8a5118d605445338a19146e297417a810115f2238c1788b6b0c721c2c1a984f109de1b4c46089d7175a09443d987fd023e2e04aa98e22832b003400383a507da017c29d4009801a2284239800d22a21f2445080071ec2002457c82c3032a2dda0cdc2c3076218720cac7f71676060c52f8a5d205631ac2c08a1f1712093c2668645034e167c5f08dd283074a0c0d3882c80134544450902b074a21cc756829112f64b141b783f100121b0a092cc6b215631ac2c0859d089a44fc7d9812483031dd44188a5d18c629945178a5f143e3f7c691818111ee3ddc03b81d30a71006600c85f10b9e00c20c0c775106229746318a5f270a348c3d3908d175905be0ca81c71a9505b64d488510b02186409284f100ee2492092c58118d6049209ac7190e2e02c42f681350daa127c1f49546826b04d443586ac828b2c245828e0b161904ce50f8053103231ac6918132827b027c162849e826740c452882ed22fa168418092fa824f16142c18a65145e297c50f88e724c226dc8188c25032904964d4859f15363f4a08fca671432297c635863917da617208ecb691daa2d9a074c04b2a3e127a04fd391015607ccc5385dc80a736bc074404b8e3e0b8a006c00d014900662da8664801b003438a8b11023a00343d48019172a001c42c80530d26027c5b58155105e297c50f8a6911b2299c50c8a5d18c629945178ccf16762ddc5c08adf1452012c2db811f1caa4a247d18c2f104a3adca4688ef204e252c6e881fc823f31846678c6b143e1a6408f88251d6e31fc1c4948d1796409c4dc8c152911047e6308ccf18d6287c69188851a8e44cc8468c2932263e4c89e404b967620bc52e8c6314ca28bc7778b4d1f46617c025409f80a600645ca811d15be001c59d800d0d262dac0aa882f14be29a446c8a5d18c608bc5bb8b81254a027cb938af906fe173c2da8bd72089027e40288030d3621ec4408d2319f20f047bb404ba54a20bc5338a1914ba34846318a5f199e31ac50f8eef169a574c6c992891f26027c412948d25da012a04fcf010341014e08e8155001a00641178b95000e014c59d92a10c6e10644168a5d14ce318c50c904b013d047638d800c813f20b452f89a92542106404f86371e02468434784091fa6180c26d409fa542173c2da944080972f34373400d814a2c44006809f00962e044168831023252c434981051585027e5888a5d18c6012c00c8b95001a20841178bfd013e014a05fc84d0919027e5c48b8115f2521409a405380322daa025c00d02aa20b45888019172a0034003882114ba318c5fe815514be287c53488d914ca28bc51b8ccf16d62cec5c48b7704462be45c0884b1c163b5472f82b1254a3f7c7808b4d078a2eb4002805312b606b456f8c2905550036389800d0032001c5ca8b3b1622027c5778b6b17122ddc12c8af900961f343e780bf14be2974635898518c62ff4256855b0f5a239c5f2903b06ae0d6c08f96b680972e5404f8aef16d62e2412c8af9017e29746318f01110e2214256868912c6012a05fd2831bf231c4552404b90022ddc5b58a5f14ce29a450f891d11b2012c24d85d30bba17bc04a8aa503da0cec05f840b022203341bc83770f0608747ea409f9622027c5428cc5105a4a0c6fc81b70689027e5ca8eef2ddd0036389809f003208bc5ca8007001a320c3498b3b023a2dac56f81250c6e2ddc4188a67123a297c6678c6b1622067410a8417154a420c84741258032095c006c09f0032001c3e48ec3023a0e940928533006225ec38f800d0e3a248208ec2b316761a4c4188b7715be2c44533891d14be333c6358a1f042a2dac2668d9718e2047204fc343003208bc5ca80f9026621342c0809f2942311c31b813c813f03e4099858100322e544268343045e049c31b809f190604f6349883115be31548358f8314ba1d9c5888073079e) (ReplayFast.packedGroup 6 0x7040048b7716d61c6c073815517022be441684bb109e297449e87c9003221d475795d2801f00245528b7716d6001c1fc885915be367c19a8a5f14ba299c50f8c6b199e26a46318a1900ba0d145618cfb21a607444ee8065190203b4853800f17120acc40c92fb0f9a11044c6882705d6021c59d807d0b662d3431b8d0f0b9101f62d9807d017e1722043cd9f14be31ac19a834f026501f600389dd01da0f5c2d9815f0c6e1a3c4ab8d7b02c1003e047800f19ed01760048b6b154a2b7c6cf8a5d18c6085402e8b89000a410c71180870f1d00165c4884b14ba318c5328a2f14be28dc5bb815510422e0411180bf2fd25dbc9c282b102ba00140d688c680bb001c0418aa515be367c52f805d169a1c6c0aa81172ba6161c0aa8b8100122dac6cf8a65145e2ddcc2f8a5f199e287c19a948d14ba318c003809b018a01f42e48c7b1f4e119c5db4117b03a1e9c57c884d011d01f62c58587011e172457c88751b563a0c3e4844a80bb00245b58aa515be367c52e8c6314be333c19a8b770e362e0403e8b3b00ba2be44278dab184246ac0c0407d800e1c6c03e809a822b31c40894105800e34ac391810482270b140da9390821b541c3de41058e422482081c007075e022c2e490328203040432987231e4504060038d2b01361174af289c68033001c695942503b60ebcb75806125de271c59d98890812127c00c40f9800e0f5c8d840e7800e0f5c073853a81a320b47288a65093e28bcb9b85dc818702ac061870123362f1a061c5ef174902661478c7b2065023e003839f07ae2774769806b8e4217b202ec007073e01740358b3a810f0f14763407d800e01f42f087232a0e10b424b802b13fa5b3203ec5e131264dcc12e89fc801f001c4ee83d7073e3b4ca658eaf0e3640cc2d9809b08be003a039c49f00bd01ae2c08639111501a6350899280bf1ce42f8810d0081017602e8007073e173c2da8bbb0062098c16f82610e1d0176003839f10ea40cc29585050f7e0f6c8d8405396762e245c08af915be2b0c2c082e9200631e2004c00713c20022006d2ef158500260348b9516ee017c0048007115e2cec5c4884b001a05544108b8100e62b7c03e990b00ba297c53288270b02160c50f8ccf146e348c51785510ad236bc40c9031044601ac02985990d8101f619a9003154a0664aba862680e7001c0398d2b284a160403081c1010624ec4b68bf118ee021a006cb8916761b6c42c800d15be023c02e85810ad233ac5d88aa505ae2c9c038883314be287c6358ccf1b5e206483a807d2079023e19a9003082e2a92043c733066e1f24a0c407d825e282202fc069172a017c004800d104205540038b772ba62d3456f8b811712212c02e9003066a020c5528477164e18042e186fe80e7001c2a88e1a80bf2e540038f8100be00340048007115e2ddc56f807d20060cd46b78ead25662a9202fc06916ee01cc004805f001a017659d8adf00ba2e22039c06916ee01cc2a8800d001201f600388af027e2cecae98adf00fa400c19a8a1d13c6082c552808705ae2c9c2298304810f001c457879511f6006c37f82470fdd01ce5bb800d00122cecae98adf00ba01a45c4405d800e212c039808300b901ce16b8b271066114c0b58a5e80d33e04003405f8b023c4202ec84b0fd22b0c396806100e22a940cc9568801b001c3f994248013001c4f08007115e19cc9d38009275e177c8a9800d00be01a48b1950700823ffc977805c80d3177c2d6813b0f121c1c38886b703323414452405f8bbe4ebc3398007283250940458099287101761a28b7715f22b7c55282e9066a2b0c5fa902314bd003600386092a0e177c8a993da8013001c515800d001222bc33993a7172a2ddc5c48af9169a045c5c0400d801a00240038a2b115e19cc9d38aef172a2be45a68adf05d21a7c2c3808f127a025452e83ff20062fd2026cb9517122d3459383d51701009e1a28b7715861cc45ff90d6801b001c3398e1a8013001c4578673274e28ac1f989e112ca0a74c868c7b05ce49c2003c0a51622001c38a800d00121a4c4188a5f205603e42c08243004e440c0034027801a002456f804d20561a4c013883114be29945178a67143203e48b082ff0e1631ac31c8fed05d60bb41748a6911b205b43448b8115f22a9471194d70d661fdc3648b2718c20a94241404d96222dac006800915be1a4c003872720562164450888927b20b0c4cb82d106e61fdc57c82e901f216045c496331276258431789e312e228ec4c3807300e20c240438aa5041e552c1428b4d02e619b2013cb11001a554c81580090d2620c452f8c6b01f216045338a1914ba34844d4874f02022dac0cd800c800f02945888b7701f2009c0048693000e003456f902b10b220c452f8c6b02a201a42c08a671432333c0aa8b6b0c724584385906b0b3a2f046d1804d00ba21fc8138dd280bb31ac2c086390b3a11340a880691352209403b8125124a27343468450809b31ac03488510265001e00480270d26003481580070e9e017407c805f16162d944188a5f14ba299c63589a91a422864385804d2aa62d1a02fc0f9000e0034004802700ba1d3c3498adf205620c452f8a5d14ce31ac4d48d211432017c58480c31ea62fb45808c710205017e349883114be31ac5338a1914ba34844d4874f20562dac385804d2aa62d3202ec8792aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x15d42bb8041199600c40a08d1681e30554078410380962342080c04b031503e60008af881e3021c06e40ed95be03a40738b7681d3400c19a820b0e3e1c7453a8aa481cf2b7c4188a5f01ba021c000834501cb496c57c40dd800a2e4a06dc04b13e60cd4041882d1f9e297c5328a1f18d600044e280db01ae29442608ae924262a5206dca9d24262bc206bc04b0c9a0bec17b88d72d6d021e0258087106103560258dc081a3025467340c580962014c3b40c19b8e36ec91b82b122d102fe055919b0c4d00560258775105a29945178a5d18c64d8c7ef8a5f193245044e28485013216242c5875b104e02b46b388f32fee405404d88dd066a0052056c04b0d5256540ac8eb88147012c89f936319324504c18800113521a7c782922311ce359c7db88bd085e4ffa022c5890b16011204dc04b072632740968612808b00a447389b5117a115c022409980961dd44168a65145e297463193631fbe297c64c91411a42333c3d3913f212a0bb48b48d670b8a1bcc71f81d1066648fa047c82d0afe29746908e43090a29945179157088a441c284408393e6023c02589f3105a3f3c52f8a65143e31ac4e28083227e15fc2608b1a811f0014b358b2b1d2e023c52f8208811f012c0b5408794be348c041c04b105a297c64c9141143e3f3cc1088e720621e9c176917d312e4bea02ec05d10590206025883114ba34846319095108101f62b48cea80bb01d452f40538ad22ec2025c0050325001e0c883e1084500160528007009609ec0258007000a4dbc250902b00a62e1c2fc4053800a012c0038c3126de121c078404b800a012c03e8053000e278445183e309a2225c38a98d280a7001402e807d000e012c09588a3205637d4633805280bb0014003804b13c2017203ec005000e012c4f088a3252e03041ca83e300ba13440b38130809700140038adf114621e403e90030102020c6338aef010e44d457c82e900962984528808e8097001456f8083000e228c0408c67010e2be4174807d200618344b2867306e631ec298804b011f297c5fa40878106001c00288a30102319c03e902b00a6001c45183e3112e634c71d9365031e158440e82bd0c1a3b0c18c8c7b255614c41a585b2810701f40408163000e001471d88a307c6225c2b087f715be400c1a2902b10f22f6c7459573278e29844ec8bf5003a08a45328a2f010e020c9ee847919ae4b9a041cb65166a020c54f408796ce2cdc55080838c7237f2040c007000a38ec45183e3112e158456f807d200640ac5d480c124a6035c5fa8ce714ba02045a6407d800e001402e8df7015901760038e3b11460f8c44b856100ba01f4c69881d26ca0d8416e957515963a2203ec00711460f8c71d88970ac23a2c06b832280bb001c71d80c104162ab2025cccf21920c2a002c0051729003e95f90bc801311942f14005800a003c305800f000a0024003805d00fa2dac04187151712012c043871301862e0471195d31fb5021e5c4834d010e2a1466280db1059021e4258b6b1cbe220c1e28eef06c202ac20b8b810d92034203ec05d001e001400480070b92089c0858eef002101760028009000e01745b58b3b0d1e160403e8b8901063f6c7fb407d8e2a001202ec84d001e0014004800715be01748018cfb0e2a484c38988210f310176003800f00122dac34780050e2a0374008400f800a00240038b6b001e0ebc2e0942503c207a4041805d0b46268c38986691f0a2e0471195d3279901765528005000e003c2e08ac3067a34ac030800916d645844d18b3a8097017467d400f801e2cec03e800916d62a9456f8d9f14ba318c52f8a37199e0cd400280070e2a020c5c4834d021e38144258e5f11060a0c77786990e2604d457c8dab068e41447e8400f80fa2a9456f8d9f14ba318c002871500962bbc3e1800e80fb00245b58aa515be367c52e8c63000a1c5438980be80bb001c4ee80f9020e283412b85a304be1982007c5c90be2429c2d9873f001d012e2e480070cce277200cc84d0f2d003e00383ef10ea148c63d4005800e2ddc0078083000a0ebca12810522de07045c48b3b1096352c59380a1022a0d14ae987a6800b001c007808316ee00245b583f910b22b7c0028345158633ec869900303a20e7c90984d921ae388c0bb8a5f14ce333c50c8517131a374a002c007001e020c0048b6b042a00640258005169a2dac7118b8910962b7c92d820b15f2017459d82cd2ba64ecc3b9851508f24b4202ec0110f2a0a4a025c21516d6105c002401995be001c007808300122dac00c8b4d01461c6c0aa882d14be045cae98587013603542e4808f0131006610a8adf16ee001c072871b242602ac59d815517022be48cd92a5105a213c24f8a6514ba175c2ee8a2f18c617bc23c91ab270a2c9c37981cb1a95003e5bb800916d6001c552800f284a020c00c834515862654416833d01f2297457c8c63109e01743f4804b1c46574c14f976e809700645618b77154a0cf4003800f284a265407c8af9109e01741a281c125f611044168a65145e34ac03089df164e012c1118d3d30b5012e0038d2b00c200245b5841116764584074804b07be127a02ec00f000e509400c899501f22be44278345010634ac38d8101169a1e9c2c381032ba50066003800f075e00245b58215003224fc002c155000a20b200cc007001e50941d796eb0106) (ReplayFast.packedGroup 6 0x11fa12ec04b0edd096e0258968802f001400b4259800a2b6207dc04b01f5095e0258fd684ab012c1aa425380960d22128c00505c9093e02588e2849b012c726424b800a595a123c04b1261091602598228487012c8ea423d80963f7a11dc04b270908de0259094846b0014a38423380963c02118c04b1a8d08be0258ba68457012cb3c4229800a243a111c04b1ab1087e025825a843b012c3f4421b8096387a10bc04b2835083e02587a6841b012c64e4209809635a2102c0052cd508060028b6083ff012c6ce41fd80960b020f7c04b0f6507ae025956683d3001415741d980964ce20ebc04b1b59074e025932a83a3012cbb741cf800a56b20e5c0052e75072600295f4838b0014b8841c3800a57ca0dfc04b1ca906ee02596b28373012caf441b7800a5a620d7c0052c01068e02593b283430014221419f8096471a0cec04b1f89066e0258fb6832b012c9964193809632d20c8c04b2521063e025923c8317012c539418980962eca0c0c04b068105f6025904a82e3012c7b7416d809624f20b5c04b14a1059e0258cd282c7012c4414161809622120afc00504a90566025888682a3001410f414f800a2c520a6c0050409052e0028aa88293001459f413f800a2e1209cc00516dd04d60028b9a826700145954131800a2d42095c04b06b50496025835c823f00141df4119800a2dea08bc04b10b5029e02587b08133012c42e4073800a2b1a032c00515f900360068b7680bf1504011805f0a02099cb294045800a2dec76f8b64804715041f74015809632642878f390a3e00044d48ccf14ba29a46628c631a42236487e923d1ab2351c5d688f31356272c4ea892f0fb2008c9a982850cb2062403284fe801b03945c0800517261dd400a882f14be003456f902b0036164c0228b6b009640ac3ba882f14be32645328a2f0c7a029c76f95fb10be0e441b98b4d16b21fdc5e8859b0ead011664c8f491dbe138c5b4400d81ca2e04025800501ca055400a882f14be29746318a65145e2b7c5b58b951fbe00345888f011726012c64c91410a7a359a006c005002a039456f801b0b262e4c0258b9502aa20bc52e8c6314ca28bc0628fdf14be32645b598310002450429e8af9020600345a68099015a0112006c04b02aa20bc52e8c630d365dbc4438a67143224749098aa51a7e375c87086370c7a004c0068072814f012c3ea86511c99026e24f8505073901de0258a5d18c60fe43b786370ebe5f8a00ac04b01ca006c00a902b15be2e043ba809b105e297c50f8c99199e037478280f922822c4402a8bb312961f544758077022e1b345a6407787161dd40e890d909ce0c242f98077088e2c9a04dc0e517021fd406e80151152204c0028adf0002024c57c401581ca006c053821501ba2b7c5c08b9502222c445c085930db605544178a5f09c6000457c8a5d1a42318c5328a2f1712028c2a080150ad201cc1f7826707b21404b29401582aa1b6c5a680150136209c04c4015809620bc52f98311932450400a40a3809605547ef800115f232648a080a31e0a2d3408181490d4a0c1c88084a6822f012c3ba882f14ca28bc52f8587227e294403b84891d42441c0fe411180961dd44178a5d18c6299451780c514be60c450f8c99021e29a446c8115029e0f3c99c8bc90221045602587751fbe03140818039071e25acc438c9c821f012c3eb885d05061cca085c04b0eea20bc52e8c6314ca28bc52f8107070a28ca083c04b193261cc3ba8fdf3062359c7e8924281e3177c97780f0814f2e5402580dd15be03942dc8a5f19324504a4a8a5d18c629945178ccf0db6006c2c98b81018a60c456181d1020e2c448ca80df014d041e00d80e5292a037456f85b914be287c5c08ac303a243642208a5d18c629945178107169a177c08585410b59042e025801b0bbe2b0c50f81d121b211046e887c900022be464c9141292a3c1408181490d4a0c1c0f784a72e1a33d2083c04b03a260c464c91410db6164c7858015802a011404c40a38096161c52882ed0145037e025882f14ba318c06f88e7071e28ca034c06924450416025882705e242548b488cf175a3bec4e988c109ee10ca078cf5b0ba5039638d800500962e4c56f80e516220e2caf98a728197012c06540e581e22b7c06e883114be000407240f196ee001456f834517262b0c4178a5f143e605489640a7814e415a076cb4d01cf012c6908c630b0e1a7c93b8cb5212a35a46c040db896a135466e83cd1e6d029e096812f0621021e0978733210e0a0c82b401b80360292041c04b17f1006e59d8b770106055400d8adf01ba021c34980a7205616043218d490096055464c913f228228145b540a7866a400c197815516d62e5455280db105a02e40618b4c810f2b7c0aa808681072cec5bb8adf01d2001406e801b15be039c4188a5f2e762c4464c850e80372cec5bb801b01060554053902b15be1a4c4178a5f193203747dd8b10814f055456f8693105e297c5328a5d198a28bc63180dd009632648a08b11172a2e04c188fdf30c5020e00d8adf0d260374041834505ae2c441c5838100962a940388a730e563722041c693010d006e5bb801b01da2b7c04180f120060cd405f8aa4803703b456f801b01e22dda00dc0ed02aa2b7c8018335154a18040cc80c3014e49ac00d8f1b169a0254030857f059234cc23c844109be)) (q (ReplayFast.packedGroup 6 0x2c440f6823104ae248a028c0010d2663dc0064017972a019c06e801715be02dc5ca805100021a4c4188a5f19320034000808f01d3143c588406780ce00043498b9501ae037456f8ac318360004349882f01cb297c64c80ce81af003406b85e5015655fa06bc5e5001a11acacb4067816e0004349800d172a035c072806701ba005e56f80010d2620c45b581b3002d033e0008b6b019e2c42072cb9500a31b245c08eef164e01445a640d780021a4c5ca8d390d9220bc52f8c99018e03745b58b1115be033e8f58b3a818f407c6a8855d082902f61cd8f0c815b15143f080f6814715a436386650df9000600080a4811f18dc113407185ce16ca01acffb006901a676f81170c862cca000cadf000203a4000805f8e260392000c00101b9011e2f390c08077179c15980b48023011c374804080032e0456f8001200624a452e8c6314ca28bc561800d02ea00ec1a183f9015a05f45ca400195be2e0401d83f900220cd4552805f10ca1b244168a5f14ca29740008a2f18c62be40569213172a2d340c780ef2205017e56f8011066a2a945c0803b0db6006c0aa882d16ee164c2fb8a5f14ca29742718001145e318c6908b8915f22f6c1eb8b950146017c34480f08023085456f8b8100761b6c1fc800d10621c9c52f8a6514ba299c6358c99000228bc6318d21123a2be40088aa500d22cec03882ad03a640ac5ca80d7169a574c6cd818f01fe32ac31b80bd018e1dec242808e818f11644c789b5019e24dc08040bd884e122410c91c30d12025436a82032f7901a656f883114be000457c800d007601a45ca80ad97b602f2034c011154a20c452e8d2118c629945178adf14be00040068b8107f2031c5a6818f015a01a4402909c815b2be45c0803b07f2150490d80470d922c9c7f580ad1b8e2e2437483db0082017c15086891326024a063cadf1062297c0008af9018e00ea008cadf1062297c0008af9007602dc0cc8011172a40ac45483dd00ea107c2118b3b07360b743a18e008023004405b8adf1062297c0008af914ba318c5328a2f138a003410a8b8100761b6c9098865169a574c3648b27031e3fac05691c3100e02544028d1d2f79004656f883114be000452e8d2118c62994517800d170200ec39486c9164e2be41fc921307ae00445a686890d4e4cd4077805f171103c62a081d104ca03c203bc6a907a60d8a01dc0dd15be00ecb8b800d00ee40ac5b5863d1062297c64c95fb03ef1c54002407780ee2b7a0bec25b220501de01d9717172a003401d83f916d62a946cf88f50502297457c8c6301ae3bbc5a681b903a2082405c825d00ee2cec31b866681af0f5cbff403b81ba00ec06b817d000a484c9c981a397a6197a0bec03b15be05d65c08af915861df40fb40d78076035c8018ade81af2e5406b921310622974631800d01f33bbc38a81d081af2e5401d8cfa818723d457c403b818621e48158adf07c64dcc06b803b000a4ed4673403b81ba03e401d817516d500ee364803b105905d60338a61177e2cea07cc15501f1035e1f180ab06c2624ca6c8f632a6606340ba83650e2a006a061cadf16d603740619213052609ec5ca80d70d9205c641698f70579035e1fc80671676035c15d882d17023bbc5a681711cea1d440d140c385262e5405b80c30572019c0be8b6a85731b244168a5f00020ae457a417d96762be4326800123de27c450a8a8314ee05f48d581b913ce0f4485588568187030c36480f981f220b215fc28115e10a4e5ca83f916d605544168a5f14ba318c06e800105022be49098b4d03721a540e88265041201ac03b427b972a09ec15f8293242620c452e8c631dde0742149c29301b90afe38a827a857b29746318eef02c50aee05c8b4c85270a4c364882f01f303e452f429387f21e6c14980c31062297c000829715e104ce0e78131027e014409942b995da5c245748051815a014215ac3850c925cd20eec20303b90ace24984972a0e624a158cc99223246ac081422f8ef608ba01dca5f14ba0004690803b15e106de0db922302610abe1f59256845b363c29240a794be297464c8a3718c639cc05386111da907e68c8801303f208b43ae42ad98d622ac8fc42a9906231940b142a78b02190c07f883128e6060452f849131610a9664c8a37022e029c31b866285470e2c52f8a6514ba29a464c8ccf145e318c46c81890a1e467c0c782310446147c01c905712d604b4094830b05aa0bac176877d01810a76580829d161d085e04186aa811f085c047429f802a297a14dc29b15810a2655a8b390efa0a2214ec77b047a03ba14dc77b1565005e0ff801701722c1214bcaeb00ca02e457642919fa248da058c7190e2e02c4b5a8680851f297c64c83911dbd0a264178a6514ba28bc631825a85032974631868f0c7a322c104825c828b0514587415d96ce104c08e845b16d22c7c5848e5f0eae0574320838b054a28c213fcae715e20a0438a8af681df48dc76a80ef1b7503c639085c6818f03c41eb80c7093a624a0fdc047040e080c02081fb0dba17b213ec3d706d109ee00680a484ef0f5c9098cef06d23b3415b8420818f339c977917a8097012c06340038096000a13ac04b0da509ce025827484df012c35d4037809600da136c04b09e509a602586308127012caca4005800a024a048c00501210996025830684c3012c4c8425f8096) (q (ReplayFast.packedGroup 6 0x20c0a940d7849e1dd4517985f05e208dc74f8c21018206f4082404980920372067c0010be6296a024cb7717022e543ba882f14be287c64c810f14ba318c5328a2f15f2006c9b1804916762d34ae9808100cf195c1c28524809300043ba882f14be287c085983114ba318c64c810f14ca28bc15880cb1e9208f4533891d138a019c2a0972100762d3455280771ace0e14106812d02520122033c00102161dd411e936330622d1403b8d67119e0e144ed820d0ade18dc09681290076019c58f828b090a3bda033c001315a2a74024cde1019100ee1e2950702b21a2439c4037801a47ec1dd91f8803703745bb8b950076006c01b8af5161a59ec59b815506f620bc2638a5f14ba29a40ec86551932318c46c987321da2ff40418ef9080900de01d80670db616dc3ba882f14ca29745348a2f18c623649b1823d006e042c58896ef218a085a01bc00d00761dd44178a65145e2974631823d26c6297c50f8c99021e299c48e983100ce1b6c00d85b715d62b9c01b80df2d02065403e8159048623ac4778127152205e40ad89bb02d603240b78049120100ee5bb8b81172a1dd44178a5f143e29944e28a5d00ce1b6c00d983100762be4085807d15862cec55280b5164e004c2299025240648a40e381eb13ad02d62f391532d5a02d201dc0010eea20bc52f983100ce1b6c00d8e9b25de3d6c57c810b0076007c0658f49167605ec5938d4b0382092416f86c70cca571a065c775105e297c50f8c99021e2974126809929120e146bf844d11ce165413a406781ba006c06594950b72297c64c8067019e035c0718a5f1932091c3ea87d714ce286452e8c6314ca28bc2db9363047a0394158810b161202a409e837b04e503961238af1038a2b9cc1e90368197006c10a80671062297c5328a5d193228bc63180cf01ae1dd464c824701ae033c06580e395fe08a42638b1681af5634b2d40cb8fae032a067cb672faa61b2065c11115ce0ac4584406782aa2e544178a5f14ba318c64c83f90036019c5b58b3b17024e2c88c91ab047630845d6808f9f3a2dda033c00d105e299c50c8a5d18c629945178a5f193231ac57a8aeb15e20714579936326b208ec1068e7701fa097c479401b81ba2e5400d8067011e2be2063c0010bbe454c97792751eb6010433887470ba615cc24e97c30e6d023e5c0810b16ed019e2ef85410b5e15a48a986c48037037400d85b9292a297c5328a5d14ce33145178c631432017c04780c506f6019c047801b292a16e452f8cc514ca28bc52e8c6314ce286402f80c5098e326498a851f06f616dc13983cb1729031664c8af515fe2bc45798a91018a60c4c1f823b04660614057d83d11e60982047c01b0b72297c52e8c6314ca28bc02240518c7a19aa022c04500a1017e000811327050116a4a8c99008a3d24129808f01322dcc5be8b6516ea0e141c1823d0ca20a42022c045000101460008af515fe2abc12d8af7008b1c8c390961d14a5006e10a801b13e620bc52f8c99008a0fe401b931500a23d22022c001003627cc4178a5f14ba318c5328a2f1932017c063806706e60c5418b80af1e92023c02240af815e0002063c2bf15fd017e02f80170187000464c927525de142c2ec849f0cca3d24047809916e62df45ba8385070608f4148408f8002326450f8ef116fe2e3c5b4810f0561017e0008ae715e649d49778ef10bb2127c3328af68037085400d801700be00da033c82f041a297c5328a5d0c7a19245178c6316ce2dc40838b6480bf0dec065805180021c8439197430962585c4fc9661026e047a01bcaf515fe0444579401b800222642f092751eba0acc00a84671876174c85980b30bfa154c7ab863709be13740aa8151047e35d41064017961a2c2c5738b1716121dd46df8a5f14ca297464c8a2f18c661cc15840158bc24bbc159849f0ba5003617a8001814a0034000869300bd003605280dd002a000456f8693001a07dc0614015814a2e5406e80010d26005456f801b002e1b6c0008b8116222cecae98b4d0716060441880ff03fe062c52f8a5d14d2331432b8ccf18c62364c3182230462095c14288f318264c3200dc83100022c441c5801516762e0400d8727002e1b6c52f8a6514ba29a464c8ccf146e28bc63188d9032a3eec28781890462020c03e8655154a63dc6098a0302c60a144a2895911e600dc946401581ba2b7c2c980170db6014400a806700021a4c006872717022d345618929053e1df43fc97690d3e0a8a00ac05100021a4c00687270b26005c36d87290d9220bc0338a5f14ca28bc5c08b4d002a2c9c3fc86f680cf0004588405180021a4c006801702be177c03380d7011e1b2409d882f2616297c0178c99099e0142033c0170bbe0004349800d02be1ca4364813b105e4c2c52f802f1932133c0638051a29a18dc0744017814a00043498b951062037452f8c9915be033c56f8051172a037400b8b6b169a0004349800d1062297463181b9078a1a5458896ef03fe096431b8beb0ab101460288b9501ba2b7c000869301ca20c2028c0dd002e2e5403390d315be0004349800d011e1b24028827f037e3fa4058408fa1a22d6c0a180e280cf2b7c0008693002e0034394883114d2236452e8c6314ca28bc52f8ccf0d9208545ca8051037e019c38a815c80cf0004349883114ce29a446c8a1914ba318c52f8c991702) (ReplayFast.packedGroup 6 0x326463586871675001e0138713000d009e06680f1004e0b5c4178a5f143e0b5c7a4980f16ed03c6066802705ae020c1b9800701df0594000406d80da3d32072ccdd02c1037e000827125164bbc93a880f005e13ec3e3926f04d64e0c12040cfb112203203ec00107fe33f40784027800e0334067883114be32640138b3b0c861c4c1294027800e1c4c00380cd019e20c452f8c9914ba037c7a482532a7604bc1b9807500fa0e0c5618b771676574c013821d049e0bc48be40df80a61c4c0e58252819f033400387131e9200040778164819b1c6c00340b5998a03945ca409d800251543a6803080fb000457b8aaf15e61e0c7784075927e0002003c00701b9012600085f3048227e49818032802740ac004c0b700b9001e0038013001240ac024804b95f22c4459d804b154901260098009205602dc4188a5f00ea2cea003c07d0026002400386c9106629746908b8116762c9c0248b4d28ca390a024c00108de4d9a003c0090092004c03e809d000222a41f1936719da037c429846f2612307c6c6800703ce06d42349433007e0b1c25486f51135027600480b3009101f600980092056055403e809d105d02ce0cc88a907c6214c6c6407d82aa004c0248009115240ac1f18bdb10a6070c20e83731676190c71b88328027000405a80490ec2002400980cd0d9220bc53488d914ba34845328a2f138a235436d902b17022be45888aa5164e03d41bd863700fa02cc5a684850d3a07e4561963704823bd2059c0010bbe322405985ad26061e2412840cd800202d4024801317022be45888f3d098e18dc90d40b5819e004c0068155105e29945178a5f1932287c52e800920562e0457c8b11019a2c9c98a82ef045e02d2075d7210001033e024801302aa20bc52f8c992e5218dc06781a50012287c5328a2f14ba0336006902b2e52192432381551a4221e45bb8b8115f22c44087837b262a36cc02a88e711d601bc52586df169a05b434e82f1017622f2009c0010092002445480f917023cf407e80eb164e2a944198a6514ce28bc48e83e326ce33b442981f3012a36343ab81770fee03342cb8013158503f607c80490012000445480df183e00bc01940f9801203e402440eb800217dc044819901d6152401040f98002055445483e326ce33b44098f5d10a6108c0f98095038634ec20e817707562e045bb8aa500662c9c4198a5f14ca299c50f8a2f123a52243ad84af0199020e4178c9b2a75012606e800920562dac31e8049010503d657c84c71621020e286883080932dac04186c9105e297c64c800901f229746908c6b009203d207ccb6b01ea020c004902b0d9220bc52f8c9918b60dcc07bc001062a0c5c0f08ef4810703d400480831062297c52e8d2116d632646358049800240ac9b38ced08de0254024408396d603d40048001205633b47878095010620c452e8d210d2d03d60048155105e03ce52f8a5d19323484065cced012a2dac006902b1dbe488405ac06f169901260008c5b24420dcc0248b2e815b02b49b34069a0564d9c36580ad00d2068c7a440ad800202246bb8a52811708e4b94405d80ba2cea025c64329c637e200dca5f193201a2004cb950012006c146804a80371c5400d407fb0361c3203ec3c925f10136476893304ad002606e8009172900ae000807d0ad202d40f3963725de571c984988924be151499d83e48013002404580cb15f2006c0158b81169a0a9c59d402b80023d7460f802f0e2a00cc3bc804c80130004045801b001202b4016802b075a159c9fa8317273a2e7403f883114ba318c079850705cd03ce30281d0815b000400d8af90196022c60f80ad0d9220bc5328a2f0e2a030636480f2815b151400480ad0aee208406087c90a4e03d434482a881eb00041f280f5311203c618b80ef86e6062a060c57708d202b42a287190a6a13e427e84a901d212e43b98c5500862084af683d3106229945178b4d17022b0c5c4910f018103a600081e70c6900260008541001226b460f40e580a22daa045c0cb1062297463180f9003500260008541032e0eb404581470b664c6400440cb803620c452e8c63019502fea6a80bf1185038e00080df183e00bc1908fff064602cc984920103ce4cba06fc00100560eb4af58c852471032e38a98052bd9032630580008153019438c8668810717fc00040659e1e0002028c00d00a101265aa83168037006c0248083027e019409a81190262053c3ba882f14be299452e8a1f18c634848768bfd036e1a240e781c90152052410280d7033902a600085410046141c280974328ad020e5ca804901062dcc41896a115e62c2c52f8a5d14d2037c64c8c6311b2596c98a923725fe147c94640838092020c57a8b0d2cf60dec41891db0316297453480df1f3a318c46c81910809020e024801b0eea20bc52f8a6514ba29a450f8c99145e318c46c810f26c608f405480c902160ac404180770206019c06f8b0281932bb457395c515d606541118840815300040248775105e29746318a65145e08f49b18a5f143e32640878a6911b2299c48e9831130a006c57c810b0562032c3e5808300ee2eb4081895b070a083431b812d024604a4054972101be2a4c064809701c6209c2dd81bb024a06b43ad40e39a4226140b5824f036245a40958755110216fa06fc3cb03b102a658480a903b1020e5828b4506f6)))) (q (q (ReplayFast.packedGroup 6 0x4fa00bc001002a33b404a94c1205602dc05080ab01661b2400b882d14ba348402e8090802f000467680ab0166530405086c9012a40ac703882d14be297464c8d210196024200ac007002a005c00f403f81f22c0a00fcb1106722b0a00bc007002a1d2c000861b0002182c00b8af902aa2cec00f8e9b008a2d3200fc15515f200545ca8b11105a0f2c5328a5d012628bc6318689005606e200bc001016e005403c8e070a92183c16b8b950266005c0834015800e005400f8020804f2ad419e8a96803f00043058015000e00845ca80dd016e00541a2801f00ba007c01380bf002a0d144168a5f1932011c0868537007e2cec00f8015068a20b452f8a5d1a42318c64c8a1f15f22c9c5bb95d3169a019c6dc9873046e0334896403f807e06643008575020a1c2431b871b04a5011e013801f002a2be402380bf1699011e59d8345008b2e544168a5d1a42318c5328a2f14be287c2bf80450232031409f40459932019c0284027802a001c010802707f2007c00a8345105a00f65ca8b6b169a2cec05c80dc804f0004013928314ca28bc00a8b95068a3ffc1e280930d120234015c09f1701009e5ca8015068a3ffc055906f078a176c3448092803f0054003801f00432a9419e8ac2803f000400a801f004200ac3058026805700040cc9336804f037400080150112009cbab8000804f005400f83bd008a20b200fc001011217ec505401581ba009c00f8713002a00f49418a5f143e0b5c015871b00d900ae015801f004e005401e87132506297c50f8a5d2086090476383e107fe50cc0218c9915f2025469082d7164e2ddc59d95d3169a61cc6dc824f00ce44c45e1403d9d8e0f1438992ef2516082c38d80750f2a12642ba81c31d4e103c3b887f72f1a1c3406e8637186e2e52015c0010c36007a013c001003e3b1c1f0928b07fe1c4c00a8609004e3d7493a80df048250cc01781c32daa00cc18b82d706e600f2013c8f90001007e06e8001004e016400f963700c2321460e8373005611a407487c90a4e4aac17380d5167500ae364882d14ca28bc38a80c11729009e02c801f002a00ac9778f5b008e1b24416802701b901660008f0f003d00f606e803b905a326c04c401f802a001c57c81550076007c59d882d14be299452e8a1f18c6348401e8b4d0afe016409f8135018a046202cc155105a29945178a5f193231ac52e8245172a01460aa8c63193201dc5c0810116ed00f69778f5b01ea00f431580dd16762e5429b8155105a297c52e8c6319322c9c028802303fa57b4a9d865509210146321858101b1008e00086e90a0a159c2a280cf0739007e06e8b950002055493a80150ce2001c7ae802f006605ec57c803b003e1d24469882d14be287c52e8c6314ca28bc64c85df169a164c36d8b27004620840e195bf03fa54ec93b80868047297469087a900464cd40734023800249d4338850100460ecc08286f12ae900ee000800d042a0fe405b80a1017e152419f8b4d16764a0c4c08a5d172a318c10f8077007230845c04015802a2e543898ec707fe0f1401d82d70126543c777403b9d8e0f14389928b04161c6c03a87950932070c1b987710fee05844f780dc802b2e5400a86c900a205c4000805103ce00ec00a86c902a22e5405481cd105a038c9848a5d078a175c631868902b10146006800100760054364801f172a0fe457c8b6b02f620b43a48cc500a22d340f8869501ba112405c86371676234c93a40518002007c0bd874907f22e545b586c9105a331452f805114ba318c5328a2f25de03d424f8059039a03f480340598186037200ac00100762e5400a8c851e1e079c1b98c1d26121c54234832301d20f143e495ed1506326404c80dc802b00340008b9507f205545b5882d14ba33146318051002a2d3434a81d101ba112405c8637167649d4233850100e100561fc8b9516d605544168cc514be014457c8a5d18c646ac64c92ef01ea14dc00a8b3b170230845d680dd2232023c9ac405180a2037201dc00101421b2405b8b9500b200ec6428e0706e620b40998a5f19322dac4b78b3a8077000402c80a10d9202dc5ca83f916d620b4099826f0075016600080a10d922e541fc906f1ffe02ac6a283c501e220b40498a5f14ca29743448c99145e318c2ee849d01ba248405a963700b22be207cc3391569035e54f833b161501ce0a7833900e5005e000882d14be299452e8a67198a32645178c631432005c07c950122dd031606b820e802f001c00b833b018a2aac07f8a9c820f000440b916f270606bc11a81e307ea00c203cc079000104162bc816881f332645b28af1056a03e2022ca5f14ba318c5328a2f00890406c398102808b0fe4022403b8002003410a83f9000e02dc050833f13e625f44bf8981105a24d452f8a5d14ce32646318a1900760a5c8d59119030e059c20188f317963084c398b7280770004050916f270649d41b981db0bb202641458f4908c600ec9d440ffa356326488c8aa1153e08ec5a140fd8a7e38d207ccb67020e2dc2078c0010bca49d4965852f23d9016600092ef093e03d429b9391015635140f985dd08f212742af89212cc2178c406802f20fe01640788bbc80b3016433240f5a2f65f1a078cf492232094c04c82012e2619441c191ab0199001e00380dc81cb20040b040cd91ce3f4407240818afe0202013c00114be) (ReplayFast.packedGroup 6 0x3d2410a8009000e2e045bb8b9500161d2c0888b10801701c406f400981ba01bc02380310012004c003804501b2151438a800b2056057c02e8047005a2e5400f8b8900962084bb486010aee42b2022c031008e00248158047008a002c0188b3b005a2d3401d882d14be31ac8d18a5d1a42318c5328a2f0afe2e545888b8116ee087c11b838d1acd00c600980d10062017602e80130182011c022826916750176815805c80bf06ac050405d808e0114016800b172a2c445c08b4d105a00ec52f8a6514ba0dcc1c6838f145e318c06a822302062dda023c05d02a9011602f8009000e011c06c80450f9200b4009800b205615140af8b950096180423485770e3214d438384fd0b9602ac187405f808e0344009404581a6011a018c013000e01140184047808e017c0e18009010e1c8c0454047805a004c005902b008e2d3459d8b95105a2c4452f8a6514ba32645178c63043e0654111807996ee2e043eb8d6680bf004c0608b3b038600240168013000e2d344168a5f18d6017c31b85450d8e376404780610195017e880801080bb034c606402d8026001c9c88fff055e2d8c66d402b8146098c03b8056802701bc015800b000e053400983ed15b638ac74c93648027002c5ca801300562cec5b58b4d07f62c42009c0b506e6004c01680c902aa2dac31e822a805b001c05a808f010e176401685b308da00c2009c007016a023c1b980ad010e002c034805d018e030c00981c316d608ac31b863d0b661404231867e8057032402f802b02aa0022015c155105a299451782c5093e00aa02fc00b00f2017a02bc7230e1d000602b800081c71d8c00040df8962000206cc225000101be30d8000801b003403740d78212000206acc850001034e62f800081a31d8400040cf9eea0002066cc1f0001032eab08000818f38c400040c5a35e0002061c817000103062a48000817f003417940b9862a000205bcf03000102d68b780008167587400040ada7060002055c921000102a69818000814300340ea409fac6e000204ec00d23690256c3a800081274e740004091801a523a047d2bb000102366b880008117294c00040899d920002043c0890001021618e800080f70c5c000407787420002039c3a3000101c61cc800080db0784000406983ce0002033c1db00010176000800b102e45bc4f980508097011c005882d14be29a446c8a5d1a42318c5328a2f19321b6c05b8715009a012c0b0965f2ee6065419c931300ba2d2402c857f046d017640280813031012e4168a5f14ca28bc64c8a5d079e016414d8339009501666318b49166e2dfc2bf819304361f4c1c6809880970f3c1e6882d14be29a446c8a65145e326452e8059032a012c58d9819169606fc32086aa80b32c64597945b1a3101360038343053a2c32025c21f009a0202023c0010a825c82022c001270645bc14c83a3013900de5858b7316ea0e3401b403f96962d2401bc23d0d0900c60008089187e45bc529837300761c8c7a4402d800202242fd98ad0b6217542ec845f006229ac0ef85ed0965005e2b483ee8027000430d89f28017000400383990026089468a8c85062e00b44908017205632341ee800b235e063415b841a802f00040038399002632142de8001000e0e640098c85002d004e0038013006e00041cc902b191a0f748d78995056e0c7420d8085031a15c201bc0010026001c2de8013000e005e0a8800107320f5c20e82b704f9004e06e8001000e5d6405080b7002640ac16b805c802b31ac64c80368027000405082d7000e5d6405b805d0002003405082d7000e5d6459d83f906864a0c52f8a1f1932004c7a482532a76195c32a91b505064892009c0010142001cbac8013250629746908b3b0e3605ec5938015169a2e040688e42802b00041cc85eb0ad2028c0f182df2ac2092406985d68027000400383f92eb2028494192130079001e0008007002a40ac00b80130bd200fc0229637190a050408f829503ba012c77a8000808b00fc00b8013002a40ac0258001002e00fc003801301ae0054815804505ae20b452f8c991de2022cb9482210c6e1c842589743035e515a022c00d002e00fc003801301ae00542f4902b034e20b452f802f193201bc0e18049011500fe0098017000e053c19d814a8027005c003801f0002317c009401b8002321438983730d9208aa009c017002a40ac003801300e6006c01f86432e5229dc6628182803700040098345000e005c039938322de08d40758017002a40ac720808a8027000405b801b0a92004c02280dc8027037400080150036128c0aa85490025006e02382d7002e005400d902a808f005c00a902b034e006e4168a5f1932022c06e4017800e005c01080c9002e0054815801b034233b41708095015604e44d881308037005c00a82e1001a00548158047016e005c1a280450036060c0fa8a5f193201a2023c017015a0052022c2d7002a0174815401b803620b2017c00100764d1c6e94017800200546768017005e3e7c02380dc805f0004787800124ea00bc7ae801526ce07cc6768095298240ac0aa8045008e046409f81310b0e45b4125803300f60242023c015298205541f1804711522f6c42981c31d1201461b9803a808f0554079882c808b0054a60815526ce07cc6fb902b018e3d8c0f4882d0fee297c5328a5d193228bc69080cb0eae)) (q (ReplayFast.packedGroup 6 0x352001c82f14ba318c0018a5f193206545328a2f246e08f41e788f3175a1f44126818b0caa18ca009c7190e2e1b52002c82f14ba318c0a28013000a56aa009c009028a00640098015082500164178a5d18c60074533800714d2236450c8a65145e297c51b8c99198a0d0c1188017168a04745b484130446063c3448dbb21320a9401c88cf0fa6257c4e98004803b00245508aa31532382c54e4017846208ec0c2823304ae00ba005c82f14ba318c5328a2f001201340058013002a2da42098b6714ba318c5328a2f046215ac05340158c7a3aaa009caa11546521454e400d800e01c4004895500f5001615581d68003000406e4003879a0392000c0070006000438d80048007000c4168a5f1932005412989770002000c4168a5f19320054129953b06e6003400b8007002618dc00481cb003a473c010810504220fa4194402187de007c290854f2d1500767e081050be1005e31b80090396014c2b4801731aa17c400e801f82be01fa00ec009000e33bc13e9889132a0212009c00700e20024031400d800220b452f8c99003a002400383ff1d8e09048e783eb28665b5438d953b06e604840424003803e004c0108013003e003400a8f4900021d3c0048007068617a4417824d0106297c52e86490c8e287c001838d11ce2e5463180db01d90086004800700e202e41eb8ce7132a0db2009c01f000e004c00f800d002a3d2400080090bd2093431b863d16d6033c8b9401f800200547a4801d0012001c1ff8ec704820faca1980b300a201ea00ed043000100360008015000e003407785d9011d005638d800080072ac45858003161d003638f80cf0e3a17b4070400b8c920e3c10640039f5a0272000c001000e0014000902b0f52000c0038001001620b452f8c99001a02641b98c4f01c500365bb800b0002007c00680090bd220b452f8a5d1a42299451788d519321ea4003902b10f200741a187d515861f5c5c08b1100aa292c5a683ed0b0e1a741478721041e02ec5b58015017e013c02191c31da611e47f58475011d005688781c720e22022000c00b000e0d0c0008f4916ee008404182550b7204bc52f8a6514ba287c64c8a37145e318c0878731210e027447389c9172a20840e88015303e30445c440218012008200ac02301b62dfa008c009000e0d0c0138b4105122cda000c7a900220004001c015167500060088009154a1ea4005801f0bd22c442dc8a5f14ba26a40008b4d172a3484350858718c6001c1a1821324621a7c77d8193079a025c26d8003033626ac27a80250c8e03ea000c00b0012007c2f485b914be29a446c8a67143229746318c99198a00440008030802300240058029169a00ac59d80110bd22c445ca8b81105a297c6358c99048a2974631823116ee60fc0404011805600a45a6882d07f200f4003802d008a18dc008402b972a2e04005800900522d344168a5d18c6001c0098b110446297c6628c9914ce286453488d90bd200c42a0801104ce0a840c788f316ee60c4c1f802b11ce0e3c116402b8db6164c53488d914ce247452e8c6314ca28bc52f8c9900122a940039831307e415c08a811b02fe076409683c5097a0da45938077006500a60048007001620b452f8a5d14ce29a46628c9918c6286446c80290bd200ac01840298016001c03880350052028a01ac00700e2054413b4031962200245528b6b172a0614119825702ce00bc1188b80805f100c057402984c6015a011c4b5020500062ef80a90e46000439080d6803f001c005801380e209f44ca80b88017001c0098005002640ac3d4800b002b16043218007068620b400a822b1c96297c1c7838d18d632644d491f9022e147401488cd13a6249c0cf842b0069002e0058b3a802700bc7a4801f001608540048031105a00ec52f8a6514ba331450f8c99146e28bc6318253002604bc01186430caa0e3401489d3008200dc01f8731089a374c110826d03520282020ca6100822df201fc01f005e3d240058031007608544168a5f0026008c1c68c9904a6195452e8c6314ca28bc6628037007e044411180588083374c02f820e806300bc7a4801f001608540048007055e4404020882d0076297c1b98c9904a6004c31b8643093e0fbc2f88503311217b40338084805f007c0058009005e2d343a58b3b008a190c0184045967620b452f8c9918d609142bf8a5d18c6299451780070686045c1158b9502e60244111819300f100c600387230c6e19340ab8b6b0d1200441af83e9040e1fb2017c01f00121d2c4178a5f14ba318c5328a2f19322a940058b3b000e0abc88080410a6e00bc3218581002a045c71e8b95096a01e2017c72300d600ba009c009152e2c0c5a08b3500262cda017c2af1a36026c020401f80160fe459d801f00473d240038343105a00ec52f8a1f193228dc12986570caa00ba00fc007005a0024005801f16760fe44168015007a004408286c700460f6c05e4015905a297c64c8643002a045a00fc01f1e92002c59d8269000e007c03883d703fa193c190863703f60542017c09d021e09e45be8b752b6a07ba00fc01f000d00b61ec8267018900562c08643000e0d0c416822b1c96297c143851d0029007e1eb92a88017002c0178b7680173d24005902b16ee1f540068b4d105a29941478a2f16d62d345c0800700124e4c02481f32b71004e19d81108017) (q (ReplayFast.packedGroup 4 0x1c4c00082d7034e000c3898003000a3d24003807d00121d2a003c00d000a3d2400082d70006001c7638075012a0f14a88837300e600ccad48d2f1729001638d800380160014001400b81ba000c000800f181a2cec005801114ee00548fd401193ce47e4030809e8017000c0008c0d0d92001c00580110a8a004a008c0070022004e04780d48023001c234871901d21c5c2f685270be9002e0018001181a01a40078b3b0d922dac5ca864d001620c4116938b14be0dcc3e48c6b010a2704074400f800600040328c0c80070554000c003000200160fb800680070374002800300170024006874a800b000c00080050002002403285e8800b001c03880f6800700043898005001e2e542c9800d16222e040018b88800b2e54005800f169a2cec4178a5d18c60004004800703a220843449277002200142a081e50be20fbcc6a801e802301c4046807b01720334677806d00b6176427e83ee801f1c54000400b80162e540008593001e2c445c0800322060002007c009000e01c4044808d00f6024c007400b972a000459d8011105e000438a8a5d18c62e040e88689002e000438a882f14ba318c0e88689000e17842ef800b0162004c31b801a802f000438a882f14ca28bc2e984791b8e2e22008c715000e0fe4038808900f602dc008401586e6) (ReplayFast.packedGroup 0 0x5280dd00021c4c0014001800a0d1400040058006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h89 h91 h92 h105 h120 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z3739,Z925,Z925⟩,Z1599,Z2267⟩,⟨⟨Z454,Z3231,Z454,Z454⟩,⟨(R u6 Z1073 6),Z3881,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1751,Z2377⟩,⟨⟨Z610,Z3405,Z610,Z610⟩,⟨Z1277,Z4090,Z1277,Z1277⟩,Z1886,Z2477⟩,⟨⟨Z752,Z3586,Z752,Z752⟩,⟨Z1488,(R (R Z4154 u56 56) u120 120),Z1488,Z1488⟩,(R u57 Z2070 57),Z2661⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z2857 u120 120),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z965,Z3778,Z965,Z965⟩,Z1637,Z2301⟩,⟨⟨Z501,Z3293,Z501,Z501⟩,⟨Z1110,Z4026,Z1110,Z1110⟩,Z1789,Z2395⟩,⟨⟨(R u6 Z641 6),Z3441,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R (R u91 (R Z1370 u89 89) 91) u92 92) u123 123),Z4106,(R (R (R u91 (R Z1370 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1370 u89 89) 91) u92 92) u123 123)⟩,(R u70 Z1935 70),(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R Z790 u72 72),Z3618,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1512,(R (R Z2141 u44 44) u58 58),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z3104 u92 92) u122 122),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z998 u92 92),Z3813,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1693,Z2334⟩,⟨⟨Z538,Z3319,Z538,Z538⟩,⟨(R u71 Z1150 71),Z4043,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1825 u44 44),Z2419⟩,⟨⟨(R u70 Z676 70),Z3491,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1400 u27 27),Z4122,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u7 Z1971 7),(R u113 Z2574 113)⟩,⟨⟨Z845,Z3653,Z845,Z845⟩,Z1532,(R Z2192 u44 44),(R u113 Z2738 113)⟩⟩,⟨⟨⟨Z421,(R Z3182 u64 64),Z421,Z421⟩,⟨Z1037,Z3860,Z1037,Z1037⟩,Z1722,Z2357⟩,⟨⟨(R Z574 u92 92),Z3353,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R (R Z1212 u72 72) u120 120),Z4060,(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,Z1848,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3531,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1456,Z4138,Z1456,Z1456⟩,(R u71 Z2004 71),(R u113 Z2621 113)⟩,⟨⟨Z880,Z3703,Z880,Z880⟩,(R u91 Z1566 91),Z2251,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2830 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z3749,Z931,Z931⟩,(R Z1611 u64 64),Z2272⟩,⟨⟨Z463,(R (R Z3236 u59 59) u64 64),Z463,Z463⟩,⟨Z1079,Z3885,Z1079,Z1079⟩,Z1760,Z2382⟩,⟨⟨Z618,Z3417,Z618,Z618⟩,⟨(R Z1291 u58 58),Z4094,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1901 u69 69),Z2483⟩,⟨⟨(R Z761 u8 8),Z3596,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1493,(R (R Z4158 u56 56) u120 120),Z1493,Z1493⟩,(R u57 Z2078 57),(R Z2668 u56 56)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z973,Z3784,Z973,Z973⟩,(R u1 Z1644 1),Z2311⟩,⟨⟨Z507,Z3300,Z507,Z507⟩,⟨(R u7 Z1120 7),Z4030,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1798 u67 67),Z2401⟩,⟨⟨(R u6 Z648 6),Z3456,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4110,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,(R u70 Z1944 70),Z2553⟩,⟨⟨(R u1 Z798 1),Z3627,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2158,Z2700⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u57 Z3112 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1003 u92 92),Z3823,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1698,Z2339⟩,⟨⟨(R Z550 u44 44),Z3323,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1156 71),Z4047,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1831,Z2424⟩,⟨⟨Z686,Z3501,Z686,Z686⟩,⟨Z1431,Z4126,Z1431,Z1431⟩,(R u7 Z1977 7),Z2583⟩,⟨⟨Z850,Z3661,Z850,Z850⟩,Z1537,(R Z2196 u59 59),Z2753⟩⟩,⟨⟨⟨Z428,Z3199,Z428,Z428⟩,⟨Z1048,Z3864,Z1048,Z1048⟩,Z1731,Z2361⟩,⟨⟨(R Z578 u92 92),Z3373,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R u57 Z1223 57),Z4078,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3548,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4142,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2016,Z2627⟩,⟨⟨Z889,Z3712,Z889,Z889⟩,(R u91 Z1571 91),Z2255,Z2797⟩⟩⟩,⟨⟨⟨⟨Z141,Z2846,Z141,Z141⟩,⟨(R u91 Z942 91),Z3757,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1617,Z2278⟩,⟨⟨(R Z472 u66 66),Z3247,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1093 70),Z4018,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1773,Z2386⟩,⟨⟨(R Z627 u69 69),Z3425,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),(R (R Z4098 u56 56) u120 120),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1914 6),Z2487⟩,⟨⟨Z775,Z3606,Z775,Z775⟩,⟨Z1499,(R (R Z4162 u56 56) u120 120),Z1499,Z1499⟩,Z2086,Z2681⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z978,Z3791,Z978,Z978⟩,(R u1 Z1655 1),(R Z2326 u125 125)⟩,⟨⟨(R u91 Z516 91),Z3309,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u7 Z1127 7),Z4035,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1805,Z2410⟩,⟨⟨Z656,Z3470,Z656,Z656⟩,⟨Z1389,Z4114,Z1389,Z1389⟩,(R u70 Z1950 70),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u1 Z809 1),Z3635,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1522,(R (R Z2167 u105 105) u122 122),(R Z2721 u49 49)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u57 Z3122 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1019,Z3835,Z1019,Z1019⟩,Z1705,Z2343⟩,⟨⟨Z554,Z3331,Z554,Z554⟩,⟨Z1168,Z4052,Z1168,Z1168⟩,Z1837,Z2430⟩,⟨⟨(R u7 Z695 7),Z3510,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1440,Z4130,Z1440,Z1440⟩,(R u71 Z1991 71),Z2600⟩,⟨⟨Z860,Z3668,Z860,Z860⟩,Z1549,Z2214,Z2761⟩⟩,⟨⟨⟨Z437,(R (R Z3206 u122 122) u125 125),Z437,Z437⟩,⟨(R Z1056 u69 69),Z3873,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1742 u66 66),Z2366⟩,⟨⟨Z587,Z3380,Z587,Z587⟩,⟨(R u57 Z1235 57),Z4082,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1869,Z2468⟩,⟨⟨(R u71 Z730 71),Z3563,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4146,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2038,(R Z2645 u123 123)⟩,⟨⟨(R Z896 u66 66),Z3718,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1576,Z2259,(R Z2803 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z2853 u120 120),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z953,Z3762,Z953,Z953⟩,Z1629,Z2297⟩,⟨⟨Z481,(R (R Z3260 u123 123) u125 125),Z481,Z481⟩,⟨(R u70 Z1100 70),Z4022,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1778,Z2390⟩,⟨⟨(R Z632 u69 69),Z3433,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z4102,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,(R u6 Z1921 6),(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨Z784,Z3614,Z784,Z784⟩,⟨Z1508,Z4166,Z1508,Z1508⟩,Z2126,Z2688⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3099 u122 122) u123 123),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z987,Z3805,Z987,Z987⟩,(R u113 (R u65 Z1676 65) 113),Z2330⟩,⟨⟨Z528,(R Z3315 u120 120),Z528,Z528⟩,⟨(R u71 Z1142 71),Z4039,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1820 u44 44),Z2414⟩,⟨⟨(R u70 Z668 70),Z3479,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1393,Z4118,Z1393,Z1393⟩,(R u7 Z1962 7),(R u113 Z2568 113)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3644,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1528,Z2181,Z2729⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3158,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1031,Z3841,Z1031,Z1031⟩,(R Z1716 u2 2),Z2351⟩,⟨⟨Z562,Z3339,Z562,Z562⟩,⟨Z1190,Z4056,Z1190,Z1190⟩,Z1842,Z2434⟩,⟨⟨(R u7 Z703 7),Z3517,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1451,Z4134,Z1451,Z1451⟩,(R u71 Z1999 71),(R Z2617 u49 49)⟩,⟨⟨Z872,Z3690,Z872,Z872⟩,Z1562,(R (R Z2220 u105 105) u123 123),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3211,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1065 6),Z3877,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,Z2371⟩,⟨⟨Z599,Z3386,Z599,Z599⟩,⟨Z1271,(R (R Z4086 u56 56) u120 120),Z1271,Z1271⟩,Z1880,Z2472⟩,⟨⟨Z745,Z3569,Z745,Z745⟩,⟨Z1484,Z4150,Z1484,Z1484⟩,(R (R Z2060 u72 72) u120 120),Z2651⟩,⟨⟨Z905,Z3724,Z905,Z905⟩,Z1587,Z2263,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z926 91),Z3742,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1601,Z2268⟩,⟨⟨Z457,(R (R Z3232 u59 59) u64 64),Z457,Z457⟩,⟨(R u6 Z1074 6),Z3882,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1752,Z2378⟩,⟨⟨Z612,Z3412,Z612,Z612⟩,⟨Z1281,Z4091,Z1281,Z1281⟩,Z1889,Z2478⟩,⟨⟨Z755,Z3589,Z755,Z755⟩,⟨Z1490,Z4155,Z1490,Z1490⟩,(R u57 Z2072 57),Z2662⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2924 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z966,Z3780,Z966,Z966⟩,(R Z1638 u92 92),Z2302⟩,⟨⟨(R u91 Z503 91),Z3294,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u7 Z1113 7),Z4027,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1794 u67 67),Z2396⟩,⟨⟨(R u6 Z642 6),Z3443,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R (R u91 (R Z1371 u89 89) 91) u92 92) u123 123),Z4107,(R (R (R u91 (R Z1371 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1371 u89 89) 91) u92 92) u123 123)⟩,(R u70 Z1938 70),(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R Z791 u72 72),Z3619,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1513,(R (R Z2143 u44 44) u58 58),(R Z2696 u120 120)⟩⟩,⟨⟨⟨Z368,(R u57 Z3106 57),Z368,Z368⟩,⟨(R Z999 u92 92),Z3816,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1694,Z2335⟩,⟨⟨Z539,Z3320,Z539,Z539⟩,⟨(R u71 Z1152 71),(R (R Z4044 u56 56) u120 120),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1826,Z2420⟩,⟨⟨(R u70 Z677 70),Z3495,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1428,Z4123,Z1428,Z1428⟩,(R u7 Z1973 7),(R u113 Z2577 113)⟩,⟨⟨Z846,Z3654,Z846,Z846⟩,Z1533,(R (R Z2193 u44 44) u59 59),(R u113 Z2739 113)⟩⟩,⟨⟨⟨Z422,(R Z3183 u58 58),Z422,Z422⟩,⟨Z1039,Z3861,Z1039,Z1039⟩,Z1724,Z2358⟩,⟨⟨Z575,Z3357,Z575,Z575⟩,⟨(R (R Z1213 u72 72) u120 120),Z4061,(R (R Z1213 u72 72) u120 120),(R (R Z1213 u72 72) u120 120)⟩,Z1849,(R Z2457 u44 44)⟩,⟨⟨(R u71 Z717 71),Z3545,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1457,Z4139,Z1457,Z1457⟩,Z2005,(R u113 Z2623 113)⟩,⟨⟨Z882,Z3707,Z882,Z882⟩,(R u91 Z1567 91),Z2252,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2831 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z933 91),Z3750,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1612 u64 64),Z2274⟩,⟨⟨Z466,(R Z3237 u59 59),Z466,Z466⟩,⟨(R u70 Z1086 70),Z3886,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,Z2383⟩,⟨⟨Z619,Z3418,Z619,Z619⟩,⟨(R Z1292 u58 58),Z4095,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1905,Z2484⟩,⟨⟨(R Z763 u8 8),Z3598,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1494,Z4159,Z1494,Z1494⟩,(R u57 Z2080 57),(R Z2673 u56 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3052,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3786,Z975,Z975⟩,(R u1 Z1647 1),Z2317⟩,⟨⟨(R u91 Z510 91),Z3302,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u7 Z1122 7),Z4031,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1799,Z2404⟩,⟨⟨(R u6 Z650 6),Z3462,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1386,Z4111,Z1386,Z1386⟩,(R u70 Z1946 70),Z2554⟩,⟨⟨(R u1 Z800 1),Z3629,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1518,Z2161,Z2703⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u57 Z3116 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1004,Z3824,Z1004,Z1004⟩,Z1699,Z2340⟩,⟨⟨(R Z551 u44 44),Z3325,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1158,Z4049,Z1158,Z1158⟩,Z1833,Z2425⟩,⟨⟨(R u7 Z688 7),Z3505,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1434,Z4127,Z1434,Z1434⟩,(R u7 Z1978 7),Z2586⟩,⟨⟨Z854,Z3663,Z854,Z854⟩,Z1538,Z2201,Z2758⟩⟩,⟨⟨⟨Z431,Z3200,Z431,Z431⟩,⟨(R Z1051 u69 69),Z3866,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,Z2362⟩,⟨⟨(R Z579 u92 92),Z3375,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R u57 Z1225 57),Z4079,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1858,Z2462⟩,⟨⟨(R u71 Z726 71),Z3550,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R Z4143 u56 56) u120 120),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2022,(R u113 Z2633 113)⟩,⟨⟨(R Z892 u66 66),Z3713,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u91 Z1572 91),Z2256,(R Z2800 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z161,Z2847,Z161,Z161⟩,⟨(R Z947 u67 67),Z3758,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1622,Z2280⟩,⟨⟨(R Z473 u66 66),Z3257,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1095 70),Z4019,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1774,Z2387⟩,⟨⟨(R Z628 u69 69),Z3427,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z4099,Z1312,Z1312⟩,(R u6 Z1915 6),(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨Z777,Z3610,Z777,Z777⟩,⟨Z1500,(R (R Z4163 u56 56) u120 120),Z1500,Z1500⟩,Z2117,Z2682⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z980,Z3799,Z980,Z980⟩,(R Z1661 u49 49),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u91 Z519 91),(R Z3311 u120 120),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u7 Z1129 7),Z4036,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1806,Z2411⟩,⟨⟨(R u70 Z661 70),Z3472,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1390,Z4115,Z1390,Z1390⟩,(R u70 Z1951 70),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R Z814 u49 49),Z3639,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1523,(R (R Z2168 u105 105) u122 122),(R Z2722 u49 49)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u57 Z3123 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1022,Z3837,Z1022,Z1022⟩,Z1707,Z2345⟩,⟨⟨Z555,Z3333,Z555,Z555⟩,⟨Z1174,Z4053,Z1174,Z1174⟩,Z1839,Z2431⟩,⟨⟨(R u7 Z697 7),Z3512,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1445,Z4131,Z1445,Z1445⟩,(R u71 Z1993 71),Z2613⟩,⟨⟨Z863,Z3670,Z863,Z863⟩,Z1550,(R (R Z2217 u105 105) u123 123),Z2762⟩⟩,⟨⟨⟨Z440,(R (R Z3207 u122 122) u125 125),Z440,Z440⟩,⟨Z1057,Z3874,Z1057,Z1057⟩,(R Z1743 u66 66),Z2367⟩,⟨⟨Z590,Z3382,Z590,Z590⟩,⟨(R Z1237 u27 27),Z4083,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R Z1874 u5 5),Z2469⟩,⟨⟨(R u71 Z732 71),Z3564,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1481,Z4147,Z1481,Z1481⟩,Z2039,Z2647⟩,⟨⟨Z898,Z3719,Z898,Z898⟩,(R u91 Z1578 91),Z2260,Z2804⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z2854 u120 120),Z187,Z187⟩,⟨Z958,Z3763,Z958,Z958⟩,(R Z1634 u92 92),Z2298⟩,⟨⟨Z487,(R Z3261 u125 125),Z487,Z487⟩,⟨(R u70 Z1102 70),Z4023,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1780,Z2392⟩,⟨⟨Z633,Z3434,Z633,Z633⟩,⟨(R (R Z1320 u89 89) u122 122),Z4103,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1923 6),(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R Z786 u72 72),Z3615,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1509,Z4167,Z1509,Z1509⟩,Z2135,Z2689⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z990,Z3806,Z990,Z990⟩,(R u65 Z1679 65),Z2331⟩,⟨⟨Z529,(R Z3316 u120 120),Z529,Z529⟩,⟨(R u71 Z1144 71),Z4040,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1821 u44 44),Z2415⟩,⟨⟨(R u70 Z670 70),Z3483,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1394,(R (R Z4119 u56 56) u120 120),Z1394,Z1394⟩,(R u7 Z1965 7),(R u113 Z2570 113)⟩,⟨⟨(R u65 Z830 65),Z3645,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1529,Z2185,(R u113 Z2732 113)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z3179 u58 58) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1032,Z3854,Z1032,Z1032⟩,(R Z1718 u2 2),Z2353⟩,⟨⟨Z564,Z3341,Z564,Z564⟩,⟨Z1191,Z4057,Z1191,Z1191⟩,Z1843,Z2435⟩,⟨⟨(R u7 Z704 7),Z3519,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1452,Z4135,Z1452,Z1452⟩,(R u71 Z2000 71),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z873,Z3696,Z873,Z873⟩,Z1563,(R Z2221 u123 123),(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z450,Z3225,Z450,Z450⟩,⟨(R u6 Z1067 6),Z3878,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1747,Z2372⟩,⟨⟨(R Z601 u5 5),Z3388,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1272,Z4087,Z1272,Z1272⟩,Z1881,Z2473⟩,⟨⟨Z746,Z3570,Z746,Z746⟩,⟨Z1485,Z4151,Z1485,Z1485⟩,(R (R Z2061 u72 72) u120 120),Z2655⟩,⟨⟨Z911,Z3733,Z911,Z911⟩,Z1588,Z2264,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,Z3743,Z928,Z928⟩,(R Z1609 u64 64),Z2269⟩,⟨⟨Z459,(R (R Z3233 u59 59) u64 64),Z459,Z459⟩,⟨(R u6 Z1076 6),Z3883,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1754,Z2379⟩,⟨⟨Z613,Z3413,Z613,Z613⟩,⟨Z1283,Z4092,Z1283,Z1283⟩,Z1892,Z2480⟩,⟨⟨Z758,Z3591,Z758,Z758⟩,⟨Z1491,Z4156,Z1491,Z1491⟩,(R u57 Z2074 57),Z2663⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2925 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z967,Z3782,Z967,Z967⟩,(R Z1639 u92 92),Z2304⟩,⟨⟨Z504,Z3296,Z504,Z504⟩,⟨(R u7 Z1116 7),(R (R Z4028 u56 56) u120 120),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1795 u67 67),Z2398⟩,⟨⟨(R u6 Z644 6),Z3445,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R (R u91 (R Z1372 u89 89) 91) u92 92) u123 123),Z4108,(R (R (R u91 (R Z1372 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1372 u89 89) 91) u92 92) u123 123)⟩,(R u70 Z1940 70),(R u113 Z2537 113)⟩,⟨⟨Z792,Z3620,Z792,Z792⟩,Z1514,Z2154,(R Z2698 u120 120)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z3110 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1001 u92 92),Z3817,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1695,Z2336⟩,⟨⟨Z548,Z3321,Z548,Z548⟩,⟨(R u71 Z1153 71),Z4045,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1827,Z2421⟩,⟨⟨(R u70 Z679 70),Z3498,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1429,Z4124,Z1429,Z1429⟩,(R u7 Z1974 7),Z2579⟩,⟨⟨Z847,Z3656,Z847,Z847⟩,Z1534,(R (R Z2194 u44 44) u59 59),(R u113 Z2745 113)⟩⟩,⟨⟨⟨Z424,(R (R Z3184 u58 58) u64 64),Z424,Z424⟩,⟨Z1041,Z3862,Z1041,Z1041⟩,Z1727,Z2359⟩,⟨⟨(R Z576 u92 92),Z3359,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨(R (R Z1214 u72 72) u120 120),Z4062,(R (R Z1214 u72 72) u120 120),(R (R Z1214 u72 72) u120 120)⟩,Z1850,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3546,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1462,Z4140,Z1462,Z1462⟩,Z2011,(R u113 Z2624 113)⟩,⟨⟨Z884,Z3708,Z884,Z884⟩,Z1569,Z2253,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2843,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z935 91),Z3754,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1613 u64 64),Z2275⟩,⟨⟨(R Z468 u66 66),Z3245,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1089 70),Z4015,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1768 u3 3),Z2384⟩,⟨⟨Z622,Z3422,Z622,Z622⟩,⟨(R Z1293 u58 58),Z4096,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1909 6),Z2485⟩,⟨⟨Z771,Z3602,Z771,Z771⟩,⟨Z1496,Z4160,Z1496,Z1496⟩,(R u57 Z2081 57),Z2675⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3787,Z976,Z976⟩,(R u1 Z1649 1),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u91 Z512 91),Z3303,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u7 Z1124 7),Z4032,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1800,Z2406⟩,⟨⟨(R u6 Z651 6),Z3467,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1387,Z4112,Z1387,Z1387⟩,(R u70 Z1947 70),Z2557⟩,⟨⟨(R u1 Z804 1),Z3632,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1519,(R (R Z2164 u105 105) u122 122),Z2704⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z3117 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1011,Z3830,Z1011,Z1011⟩,Z1701,Z2341⟩,⟨⟨(R Z552 u44 44),Z3327,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1163,Z4050,Z1163,Z1163⟩,Z1834,Z2427⟩,⟨⟨(R u7 Z691 7),Z3508,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1436,(R (R Z4128 u56 56) u120 120),Z1436,Z1436⟩,Z1979,(R Z2593 u122 122)⟩,⟨⟨Z856,Z3665,Z856,Z856⟩,Z1543,Z2203,Z2759⟩⟩,⟨⟨⟨Z433,Z3204,Z433,Z433⟩,⟨(R Z1053 u69 69),Z3868,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,Z2363⟩,⟨⟨Z580,Z3376,Z580,Z580⟩,⟨(R u57 Z1226 57),Z4080,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1860,Z2464⟩,⟨⟨(R u71 Z727 71),Z3559,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1478 u125 125),Z4144,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2034 u8 8) u56 56),(R u113 Z2636 113)⟩,⟨⟨(R Z894 u66 66),Z3715,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u91 Z1573 91),Z2257,(R Z2801 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2849,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z951,Z3759,Z951,Z951⟩,Z1623,Z2283⟩,⟨⟨Z474,(R (R Z3258 u123 123) u125 125),Z474,Z474⟩,⟨(R u70 Z1097 70),Z4020,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1775,Z2388⟩,⟨⟨(R Z630 u69 69),Z3430,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z4100,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,(R u6 Z1918 6),(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z778,Z3611,Z778,Z778⟩,⟨Z1502,(R (R Z4164 u56 56) u120 120),Z1502,Z1502⟩,Z2122,Z2683⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z981,Z3801,Z981,Z981⟩,(R u65 Z1670 65),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z522 u67 67),(R Z3312 u120 120),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u7 Z1130 7),Z4037,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1811,Z2412⟩,⟨⟨(R u70 Z664 70),Z3473,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1391,Z4116,Z1391,Z1391⟩,Z1952,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u65 Z821 65),Z3641,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1525,(R Z2169 u122 122),(R Z2725 u49 49)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u57 Z3124 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1025 u5 5),Z3839,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1710,Z2346⟩,⟨⟨Z557,Z3335,Z557,Z557⟩,⟨(R (R Z1186 u8 8) u56 56),Z4054,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,Z1840,Z2432⟩,⟨⟨(R u7 Z700 7),Z3514,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1449,Z4132,Z1449,Z1449⟩,(R u71 Z1994 71),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R Z866 u2 2),Z3684,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1555 u27 27),(R Z2218 u105 105),Z2770⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z3209 u122 122) u125 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1060 6),Z3875,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1744 u66 66),Z2368⟩,⟨⟨Z593,Z3384,Z593,Z593⟩,⟨Z1269,Z4084,Z1269,Z1269⟩,(R Z1875 u5 5),Z2470⟩,⟨⟨Z735,Z3566,Z735,Z735⟩,⟨Z1482,Z4148,Z1482,Z1482⟩,Z2042,Z2649⟩,⟨⟨Z899,Z3721,Z899,Z899⟩,(R u91 Z1579 91),Z2261,(R Z2805 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z2855 u120 120),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z963,Z3775,Z963,Z963⟩,(R Z1635 u92 92),Z2299⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z3263 u123 123) u125 125),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u70 Z1103 70),Z4024,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1783,Z2393⟩,⟨⟨(R u6 Z635 6),Z3437,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1321 u92 92) u122 122),Z4104,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R u6 Z1924 6),(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R Z787 u72 72),Z3616,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1510,(R (R Z2138 u44 44) u58 58),Z2693⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z993,Z3810,Z993,Z993⟩,(R u113 (R u65 Z1682 65) 113),Z2332⟩,⟨⟨Z532,Z3317,Z532,Z532⟩,⟨(R u71 Z1146 71),Z4041,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1823 u44 44),Z2416⟩,⟨⟨(R u70 Z673 70),Z3486,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1395,Z4120,Z1395,Z1395⟩,(R u7 Z1967 7),(R u113 Z2571 113)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3651,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1530,Z2188,(R u113 Z2733 113)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z3180 u58 58) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1034,Z3858,Z1034,Z1034⟩,Z1720,Z2354⟩,⟨⟨Z566,Z3351,Z566,Z566⟩,⟨Z1194,Z4058,Z1194,Z1194⟩,Z1846,Z2439⟩,⟨⟨(R u7 Z706 7),Z3521,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1453,(R (R Z4136 u56 56) u120 120),Z1453,Z1453⟩,(R u71 Z2002 71),(R Z2619 u59 59)⟩,⟨⟨Z875,Z3697,Z875,Z875⟩,Z1564,(R (R Z2222 u105 105) u123 123),(R Z2779 u56 56)⟩⟩,⟨⟨⟨Z451,Z3226,Z451,Z451⟩,⟨(R u6 Z1069 6),Z3879,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1748,Z2374⟩,⟨⟨(R Z602 u5 5),Z3390,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1274,Z4088,Z1274,Z1274⟩,Z1883,Z2474⟩,⟨⟨Z749,Z3581,Z749,Z749⟩,⟨Z1486,Z4152,Z1486,Z1486⟩,(R (R Z2063 u72 72) u120 120),Z2656⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3735,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1590,Z2265,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2829 u56 56),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u91 Z929 91),Z3746,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1610 u64 64),Z2271⟩,⟨⟨Z460,(R (R Z3234 u59 59) u64 64),Z460,Z460⟩,⟨(R u6 Z1077 6),Z3884,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1758,Z2381⟩,⟨⟨Z616,Z3415,Z616,Z616⟩,⟨Z1286,Z4093,Z1286,Z1286⟩,Z1895,Z2482⟩,⟨⟨(R Z760 u8 8),Z3593,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1492,Z4157,Z1492,Z1492⟩,(R u57 Z2076 57),Z2667⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z2928 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z972,Z3783,Z972,Z972⟩,Z1640,Z2306⟩,⟨⟨(R u91 Z506 91),Z3297,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u7 Z1118 7),Z4029,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1796 u67 67),Z2399⟩,⟨⟨(R u6 Z647 6),Z3446,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R (R u91 Z1373 91) u92 92) u123 123),(R (R Z4109 u56 56) u120 120),(R (R (R u91 Z1373 91) u92 92) u123 123),(R (R (R u91 Z1373 91) u92 92) u123 123)⟩,(R u70 Z1941 70),Z2541⟩,⟨⟨(R u1 Z795 1),Z3623,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2156,(R Z2699 u120 120)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z3111 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1002 u92 92),Z3821,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1696,Z2337⟩,⟨⟨(R Z549 u44 44),Z3322,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u71 Z1155 71),Z4046,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1828,Z2422⟩,⟨⟨Z682,Z3500,Z682,Z682⟩,⟨Z1430,Z4125,Z1430,Z1430⟩,(R u7 Z1976 7),Z2580⟩,⟨⟨Z849,Z3658,Z849,Z849⟩,Z1536,(R (R Z2195 u44 44) u59 59),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z425,Z3198,Z425,Z425⟩,⟨Z1045,Z3863,Z1045,Z1045⟩,Z1730,Z2360⟩,⟨⟨(R Z577 u92 92),Z3372,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨(R (R Z1215 u72 72) u120 120),Z4077,(R (R Z1215 u72 72) u120 120),(R (R Z1215 u72 72) u120 120)⟩,Z1851,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3547,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1468,Z4141,Z1468,Z1468⟩,Z2013,Z2626⟩,⟨⟨Z886,Z3710,Z886,Z886⟩,Z1570,Z2254,Z2796⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2844,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u91 Z939 91),Z3756,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1616,Z2276⟩,⟨⟨(R Z469 u66 66),Z3246,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1091 70),Z4016,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1769 u3 3),Z2385⟩,⟨⟨Z625,Z3424,Z625,Z625⟩,⟨(R Z1294 u58 58),Z4097,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1912 6),Z2486⟩,⟨⟨Z772,Z3603,Z772,Z772⟩,⟨Z1497,Z4161,Z1497,Z1497⟩,(R u57 Z2083 57),Z2677⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3789,Z977,Z977⟩,(R u1 Z1653 1),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z513,Z3306,Z513,Z513⟩,⟨(R u7 Z1126 7),Z4034,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1803,Z2409⟩,⟨⟨(R u6 Z653 6),Z3469,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1388,Z4113,Z1388,Z1388⟩,(R u70 Z1949 70),Z2560⟩,⟨⟨(R u1 Z806 1),Z3633,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1520,(R (R Z2166 u105 105) u122 122),Z2710⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u57 Z3118 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1013,Z3833,Z1013,Z1013⟩,Z1704,Z2342⟩,⟨⟨(R Z553 u44 44),Z3328,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1164,Z4051,Z1164,Z1164⟩,Z1835,Z2429⟩,⟨⟨(R u7 Z694 7),Z3509,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1439,Z4129,Z1439,Z1439⟩,(R u71 Z1988 71),Z2594⟩,⟨⟨Z858,Z3666,Z858,Z858⟩,Z1544,Z2205,Z2760⟩⟩,⟨⟨⟨Z434,(R (R Z3205 u122 122) u125 125),Z434,Z434⟩,⟨(R Z1055 u69 69),Z3870,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1741 u66 66),Z2365⟩,⟨⟨Z586,Z3378,Z586,Z586⟩,⟨(R u57 Z1234 57),Z4081,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1866,Z2467⟩,⟨⟨(R u71 Z729 71),Z3560,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4145,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2035 u8 8) u56 56),Z2639⟩,⟨⟨(R Z895 u66 66),Z3716,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1575,Z2258,(R Z2802 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2850,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z952,Z3760,Z952,Z952⟩,Z1628,Z2289⟩,⟨⟨Z478,(R (R Z3259 u123 123) u125 125),Z478,Z478⟩,⟨(R u70 Z1099 70),Z4021,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1777,Z2389⟩,⟨⟨(R Z631 u69 69),Z3432,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z4101,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,(R u6 Z1920 6),(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z781,Z3613,Z781,Z781⟩,⟨Z1505,Z4165,Z1505,Z1505⟩,Z2124,Z2687⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3095,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z984,Z3803,Z984,Z984⟩,(R u65 Z1673 65),Z2329⟩,⟨⟨Z527,(R Z3314 u120 120),Z527,Z527⟩,⟨(R u71 Z1139 71),Z4038,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1812,Z2413⟩,⟨⟨(R u70 Z667 70),Z3475,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1392,Z4117,Z1392,Z1392⟩,Z1958,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z824 65),Z3642,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,Z2170,(R Z2726 u49 49)⟩⟩,⟨⟨⟨Z391,Z3129,Z391,Z391⟩,⟨(R Z1027 u5 5),Z3840,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1715 u2 2),Z2348⟩,⟨⟨Z560,Z3337,Z560,Z560⟩,⟨(R (R Z1187 u8 8) u56 56),Z4055,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,Z1841,Z2433⟩,⟨⟨(R u7 Z701 7),Z3515,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1450,Z4133,Z1450,Z1450⟩,(R u71 Z1997 71),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R Z868 u2 2),Z3689,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u91 Z1561 91),(R (R Z2219 u105 105) u123 123),Z2771⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z3210 u122 122),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1063 6),Z3876,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1745 u66 66),Z2369⟩,⟨⟨Z596,Z3385,Z596,Z596⟩,⟨Z1270,Z4085,Z1270,Z1270⟩,(R Z1876 u5 5),Z2471⟩,⟨⟨Z739,Z3568,Z739,Z739⟩,⟨Z1483,(R (R Z4149 u56 56) u120 120),Z1483,Z1483⟩,Z2048,Z2650⟩,⟨⟨Z902,Z3722,Z902,Z902⟩,Z1584,Z2262,Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z2856 u120 120),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z964,Z3776,Z964,Z964⟩,(R Z1636 u92 92),Z2300⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3291,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1105,Z4025,Z1105,Z1105⟩,Z1786,Z2394⟩,⟨⟨(R u6 Z638 6),Z3439,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1365 91),Z4105,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u6 Z1925 6),(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨(R Z789 u72 72),Z3617,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1511,(R (R Z2140 u44 44) u58 58),(R Z2694 u120 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z996,Z3811,Z996,Z996⟩,(R u113 (R u65 Z1685 65) 113),Z2333⟩,⟨⟨Z533,Z3318,Z533,Z533⟩,⟨(R u71 Z1148 71),Z4042,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1824 u44 44),Z2418⟩,⟨⟨(R u70 Z674 70),Z3488,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1396 u27 27),Z4121,(R Z1396 u27 27),(R Z1396 u27 27)⟩,(R u7 Z1968 7),(R u113 Z2573 113)⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3652,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1531,(R (R Z2191 u44 44) u59 59),Z2736⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3181 u58 58) u64 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1035,Z3859,Z1035,Z1035⟩,Z1721,Z2356⟩,⟨⟨Z568,Z3352,Z568,Z568⟩,⟨Z1200,(R (R Z4059 u56 56) u120 120),Z1200,Z1200⟩,Z1847,Z2450⟩,⟨⟨Z709,Z3524,Z709,Z709⟩,⟨Z1454,Z4137,Z1454,Z1454⟩,(R u71 Z2003 71),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z876,Z3701,Z876,Z876⟩,(R u91 Z1565 91),Z2250,Z2784⟩⟩,⟨⟨⟨Z453,Z3227,Z453,Z453⟩,⟨(R u6 Z1071 6),Z3880,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1749,Z2376⟩,⟨⟨Z609,Z3401,Z609,Z609⟩,⟨Z1275,Z4089,Z1275,Z1275⟩,Z1884,Z2475⟩,⟨⟨Z751,Z3582,Z751,Z751⟩,⟨Z1487,Z4153,Z1487,Z1487⟩,(R u57 Z2067 57),Z2657⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3737,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1593,Z2266,Z2820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
