import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3195163) (lf 548899) (lf 548899)) (node (lf 127004935774371) (lf 109963242962996) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 129757943210148)) (node (node (lf 1302663) (lf 3473751) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 123159530176596) (lf 12684992677) (lf 12684992677)) (lf 98530627489893313900199942) (lf 132507057873101)) (node (node (lf 1253401) (lf 14362386518) (lf 1253401) (lf 1253401)) (lf 12819292327) (lf 13893198023) (lf 132507192074449)) (node (node (lf 8191210140627843104918) (lf 12215001142) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 8120967193) (lf 141304358756543))) (node (node (node (lf 565253) (lf 3457321) (lf 565253) (lf 565253)) (node (lf 10920724719606218129416) (lf 117659958689846) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115557171361) (lf 132506789404901)) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 139652339056726) (lf 16040452267) (lf 16040452267)) (lf 128107132035271) (lf 8855504637150434525356)) (node (node (lf 828750302635262088) (lf 17046683653) (lf 828750302635262088) (lf 828750302635262088)) (lf 35737953542169) (lf 132505178595529) (lf 9445818464107209818288)) (node (node (lf 7084274890716363292816) (lf 15302008932) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021037) (lf 69825498701855) (lf 141304224751809))) (node (node (node (lf 79791760533807327459983364) (lf 3359031) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 125356808634426) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 132506789159081)) (node (node (lf 117108257235091) (lf 3424633) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783081) (lf 126459138850916) (lf 106114751783081) (lf 106114751783081)) (lf 129207314784459) (lf 110621361578709332567638062)) (node (node (lf 2214830107) (lf 12886007872) (lf 2214830107) (lf 2214830107)) (lf 136901614297241) (lf 1745044) (lf 17249018089)) (node (node (lf 29140078370853) (lf 102264782405656) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244535) (lf 140202699612367) (lf 3195139))) (node (node (node (lf 1417361) (lf 3522881) (lf 1417361) (lf 1417361)) (node (lf 1053944579064430763) (lf 136352327729216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 129758144315562)) (node (node (lf 47832446984211) (lf 1106053) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387141674136010772) (lf 138554572243056) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 13758980293) (lf 9372026984762366017742)) (node (node (lf 4228128799) (lf 15704580202) (lf 4228128799) (lf 4228128799)) (lf 11584834534455803985946) (lf 8120885333) (lf 1711436585126035516)) (node (node (lf 8412490009117514285188) (lf 102265856147496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372719) (lf 140752589668512) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 123157382692916) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238779568176) (lf 1892455)) (node (node (lf 1695903) (lf 3162463) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 131955623329876) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 130307900350637)) (node (node (lf 88520954929301) (lf 15033475168) (lf 88520954929301) (lf 88520954929301)) (lf 1515577) (lf 16040714439) (lf 132507057856721)) (node (node (lf 35736342732825) (lf 12886089792) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 14899962010) (lf 140203773386943))) (node (node (node (lf 1613957) (lf 3309867) (lf 1613957) (lf 1613957)) (node (lf 128105521160359) (lf 126456051843126) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728417) (lf 132506789404873)) (node (node (lf 10403094675) (lf 3309933) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 15705260138) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044949476249747652) (lf 1957999)) (node (node (lf 120407194837147) (lf 1187975) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119897) (lf 132506252353741) (lf 2040039)) (node (node (lf 8265006124671490523280) (lf 15704662122) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139101174472885) (lf 123710025195735) (lf 141303956250849))) (node (node (node (lf 7379382255801213173892) (lf 3522871) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 136351925076026) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 8855486620552901755048)) (node (node (lf 99516339658901) (lf 3187075) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833321) (lf 138553766936676) (lf 132503030833321) (lf 132503030833321)) (lf 129207314768067) (lf 132507192090831)) (node (node (lf 4093878293) (lf 14228185172) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 1761367) (lf 140754200363192)) (node (node (lf 88255274378863047984037892) (lf 117657945423896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211743) (lf 9371954918371161129118) (lf 3293443))) (node (node (node (lf 1679517) (lf 3227973) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 117661166649416) (lf 3288703013) (lf 3288703013)) (lf 125908377215173) (lf 68727060930667)) (node (node (lf 87421443301523) (lf 10201636888) (lf 87421443301523) (lf 87421443301523)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 6375596055) (lf 16644104312) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 6510272537) (lf 17181941948)) (node (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 1876069) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 131953475846196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691421881) (lf 1612349146650951718)) (node (node (lf 139273) (lf 3375461) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 14631485526) (lf 7449468967) (lf 7449468967)) (lf 8486430125394151096454) (lf 132507057823949)) (node (node (lf 101715631349909) (lf 15436128358) (lf 101715631349909) (lf 101715631349909)) (lf 66524279136309) (lf 62128917192783) (lf 132507057660081)) (node (node (lf 123705863954589) (lf 14228267092) (lf 123705863954589) (lf 123705863954589)) (lf 95509714830349899919622172) (lf 68725987057749) (lf 141304359002337))) (node (node (node (lf 319495) (lf 3309873) (lf 319495) (lf 319495)) (node (lf 128104447385737) (lf 138550679928886) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933595545776) (lf 136905372803301)) (node (node (lf 29138736029715) (lf 3375473) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416605737) (lf 17047437438) (lf 35737416605737) (lf 35737416605737)) (lf 1044949476249747592) (lf 62129856897103)) (node (node (lf 102815008776339) (lf 11275395112) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 8855446076609906966672) (lf 2089175)) (node (node (lf 11208532131) (lf 16644186232) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 123710025162959) (lf 9482770506747171700960))) (node (node (node (lf 630801) (lf 3309885) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 116561118134336) (lf 129204227498147) (lf 129204227498147)) (lf 55530505183301) (lf 1925227)) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855234388183685070992) (lf 136354877866086) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1679437) (lf 132507192058031)) (node (node (lf 12684861595) (lf 1785991) (lf 12684861595) (lf 12684861595)) (lf 136902151184553) (lf 1540282755446259734) (lf 1040491)) (node (node (lf 99517413499043) (lf 126454038577176) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 53332689952801) (lf 3482023))) (node (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 126457259802696) (lf 7315365933) (lf 7315365933)) (lf 8412670170696942895236) (lf 62129722662957)) (node (node (lf 118208171548823) (lf 12214902838) (lf 118208171548823) (lf 118208171548823)) (lf 103366241058964) (lf 6376005711) (lf 1657386792662171728)) (node (node (lf 12819112095) (lf 17046757502) (lf 12819112095) (lf 12819112095)) (lf 103366643761306) (lf 6510256201) (lf 2089087)) (node (node (lf 56628003282983) (lf 128654135607336) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 195719848296484) (lf 3293455)))) (node (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 102266795671606) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389089) (lf 128108608413863)) (node (node (lf 1187977) (lf 3539301) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 128657222615126) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 139104127590605)) (node (node (lf 720660063086346376) (lf 16643981317) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772715033) (lf 114912858317001) (lf 141303419117745)) (node (node (lf 106113677893785) (lf 1786001) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472891) (lf 12839492374438441746460) (lf 141304358904001))) (node (node (node (lf 1368199) (lf 3424565) (lf 1368199) (lf 1368199)) (node (lf 128105521160329) (lf 116560715481146) (lf 128105521160329) (lf 128105521160329)) (lf 9445602263833815416992) (lf 136904835899561)) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 131956428636256) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416455883) (lf 69826438324327)) (node (node (lf 837756402579759250) (lf 12214919222) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719529) (lf 5704818709) (lf 1761463)) (node (node (lf 1351717) (lf 17046839422) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 140202833862815) (lf 9482770504547611443392))) (node (node (node (lf 630813) (lf 3375425) (lf 630813) (lf 630813)) (node (lf 129205167055019) (lf 125357211287616) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 131407411765419)) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 136355146301546) (lf 1482805) (lf 1482805)) (lf 6241755205) (lf 131407411994799)) (node (node (lf 846764701413228692) (lf 15301927012) (lf 846764701413228692) (lf 846764701413228692)) (lf 9150449853405433594024) (lf 14430036119) (lf 2072701)) (node (node (lf 125905692598437) (lf 138548666662936) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405495) (lf 141302345490593) (lf 3211529))) (node (node (node (lf 9961593105864873607174) (lf 3211601) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 138551887888456) (lf 15906218155) (lf 15906218155)) (lf 56630151028807) (lf 68726792429613)) (node (node (lf 7895918115861830975622) (lf 13422862408) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396149973103861782) (lf 7449862223) (lf 132507192107241)) (node (node (lf 14966579355) (lf 11275477032) (lf 14966579355) (lf 14966579355)) (lf 35738222026797) (lf 5704851481) (lf 17249067231)) (node (node (lf 88858040197222780681601030) (lf 139649252048936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751548574) (lf 130307766132901) (lf 3211543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 116560312827956) (lf 100617059377319) (lf 100617059377319)) (lf 35738356260913) (lf 127558718357668)) (node (node (lf 1433735) (lf 3490135) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 125358553464916) (lf 15906218149) (lf 15906218149)) (lf 113812943986883) (lf 132507057873069)) (node (node (lf 18143619768341) (lf 1785861) (lf 18143619768341) (lf 18143619768341)) (lf 12819292311) (lf 14966972619) (lf 132507192074417)) (node (node (lf 1318945) (lf 12482723857) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 8120770585) (lf 17114718431))) (node (node (node (lf 1122437) (lf 3522857) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 14631223350) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728441) (lf 136904835916005)) (node (node (lf 1812111379) (lf 3506535) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 15034171488) (lf 12819226791) (lf 12819226791)) (lf 128107132035269) (lf 9298240007368015970476)) (node (node (lf 1269787) (lf 17046741118) (lf 1269787) (lf 1269787)) (lf 66524816023605) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 8264866511433774596240) (lf 15435874321) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100906021021) (lf 69825364418639) (lf 141304224686305))) (node (node (node (lf 79791760605864921497911300) (lf 3408183) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123400) (lf 126456320278586) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 136904835670185)) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849705) (lf 128658162139236) (lf 132503030849705) (lf 132503030849705)) (lf 120410416439491) (lf 110621361574202983892762670)) (node (node (lf 2214830101) (lf 13422362631) (lf 2214830101) (lf 2214830101)) (lf 106115288703145) (lf 14295793812) (lf 17249018041)) (node (node (lf 55528894308389) (lf 105563317338136) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244511) (lf 140202699612319) (lf 3219847))) (node (node (node (lf 1286277) (lf 3547567) (lf 1286277) (lf 1286277)) (node (lf 1417261) (lf 138551351017536) (lf 1417261) (lf 1417261)) (lf 125908377182403) (lf 130857655943338)) (node (node (lf 47832447049751) (lf 1187845) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363464596172608667668) (lf 139654083887216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480331) (lf 9372026984762366017710)) (node (node (lf 6375612447) (lf 16107044871) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 5839167513) (lf 141304224653501)) (node (node (lf 8412526037914533249156) (lf 105564391079976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691372703) (lf 1153045214564843680) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 125356405981236) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779568160) (lf 196819964190790)) (node (node (lf 1695919) (lf 3277151) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (lf 127007486189767) (lf 139104127639757)) (node (node (lf 84122774184073) (lf 15301640197) (lf 84122774184073) (lf 84122774184073)) (lf 35737953558581) (lf 16040845519) (lf 132507057856689)) (node (node (lf 53330676293661) (lf 13422362641) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 122060489179290) (lf 1153061708313116862))) (node (node (node (lf 1105927) (lf 3211569) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 128655075131446) (lf 101716705222821) (lf 101716705222821)) (lf 141300197695665) (lf 132506789404841)) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 16107913328) (lf 1450033) (lf 1450033)) (lf 936859236700815496) (lf 62129856929895)) (node (node (lf 102814874558611) (lf 10200743943) (lf 102814874558611) (lf 102814874558611)) (lf 35737953443865) (lf 132506252353737) (lf 2040023)) (node (node (lf 1335331) (lf 16107044881) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 123710025195727) (lf 141303956250817))) (node (node (node (lf 7379454313395251101828) (lf 3359035) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (lf 55530236715075) (lf 9150634525732254580904)) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 139653278580836) (lf 132504104607917) (lf 132504104607917)) (lf 981897982156300482) (lf 132507192090799)) (node (node (lf 6241361941) (lf 14362001415) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 6376054855) (lf 1040509)) (node (node (lf 95119098552483) (lf 14630977560) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956087) (lf 9371954918370892693662) (lf 3350935))) (node (node (node (lf 1679533) (lf 3293509) (lf 1679533) (lf 1679533)) (node (lf 4094042157) (lf 14631370824) (lf 4094042157) (lf 4094042157)) (lf 125908377247941) (lf 68726792478821)) (node (node (lf 100615582834835) (lf 11275378728) (lf 100615582834835) (lf 100615582834835)) (lf 103366442524836) (lf 1062963875027697860) (lf 1974385)) (node (node (lf 6375858207) (lf 16912449543) (lf 6375858207) (lf 6375858207)) (lf 104466222637226) (lf 8120885321) (lf 140754468831420)) (node (node (lf 30239321546787) (lf 14631108648) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 59930162274341) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447494) (lf 136351522422836) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691421857) (lf 16040927463)) (node (node (lf 270353) (lf 3391845) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 123159664394326) (lf 7449600047) (lf 7449600047)) (lf 8486466154191170060422) (lf 132507057823917)) (node (node (lf 101715094446217) (lf 15704342533) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558569) (lf 62128917192781) (lf 141303419314385)) (node (node (lf 106113677910169) (lf 14362001425) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187765) (lf 68725718556749) (lf 141304359002305))) (node (node (node (lf 581639) (lf 3326257) (lf 581639) (lf 581639)) (node (lf 101716705222793) (lf 139650191573046) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595545760) (lf 132506789388489)) (node (node (lf 46732801122323) (lf 3408241) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 125359358771296) (lf 62126769446957) (lf 62126769446957)) (lf 1044949476249731208) (lf 62129856897071)) (node (node (lf 120407194820755) (lf 12080021511) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719541) (lf 1744981) (lf 2089143)) (node (node (lf 11476967587) (lf 16912449553) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 140202833862871) (lf 9482770506747171700928))) (node (node (node (lf 237573) (lf 3277119) (lf 237573) (lf 237573)) (node (lf 129205167038635) (lf 117660629778496) (lf 129205167038635) (lf 129205167038635)) (lf 55531042054213) (lf 7449976939)) (node (node (lf 7822122132367603810436) (lf 3441021) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497320592) (lf 138553901154406) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5436448837) (lf 140203907735759)) (node (node (lf 10805813397) (lf 15033171975) (lf 10805813397) (lf 10805813397)) (lf 136902151184537) (lf 14967038151) (lf 1040443)) (node (node (lf 125905692565667) (lf 128653061865496) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672815) (lf 53332555735073) (lf 3547567))) (node (node (node (lf 647185) (lf 3293511) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 128656283091016) (lf 11879686315) (lf 11879686315)) (lf 8412670172895966150788) (lf 68727060930637)) (node (node (lf 118209782161559) (lf 12482723845) (lf 118209782161559) (lf 118209782161559)) (lf 846777897163456660) (lf 7449747535) (lf 1657386792662171696)) (node (node (lf 14966595743) (lf 10200743953) (lf 14966595743) (lf 14966595743)) (lf 104466155389082) (lf 8120967253) (lf 8523604031)) (node (node (lf 56628540153895) (lf 131952670539816) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 1603340847750348836) (lf 3326223)))) (node (node (node (node (lf 73733) (lf 3309863) (lf 73733) (lf 73733)) (node (lf 10920724719606218145828) (lf 105565330604086) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197744825) (lf 131407143297191)) (node (node (lf 1319057) (lf 3359079) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (lf 44535120453701) (lf 139104127590573)) (node (node (lf 828750302635278484) (lf 16644087928) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524279136297) (lf 123709085573325) (lf 9445818464107210014928)) (node (node (lf 123705863938201) (lf 15033171985) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665325) (lf 1826911) (lf 141304358772929))) (node (node (node (lf 1630343) (lf 3473717) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 117660227125306) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 128108474212521)) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524526761) (lf 136354475212896) (lf 97318524526761) (lf 97318524526761)) (lf 129206509478091) (lf 61030076833839)) (node (node (lf 981871590655615122) (lf 12482723847) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719513) (lf 51132995510293) (lf 1144050660230742198)) (node (node (lf 29139809902627) (lf 92369177608216) (lf 29139809902627) (lf 29139809902627)) (lf 9298010295745849426076) (lf 122610245099727) (lf 9482761497348356702400))) (node (node (node (lf 630829) (lf 3408193) (lf 630829) (lf 630829)) (node (lf 129205167022243) (lf 126456722931776) (lf 129205167022243) (lf 129205167022243)) (lf 117111478853827) (lf 130857723322570)) (node (node (lf 30238650343447) (lf 3473791) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387141674337476644) (lf 138554169589866) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 7315497029) (lf 140203773485263)) (node (node (lf 1302559) (lf 15435874311) (lf 1302559) (lf 1302559)) (lf 9150449853405433594008) (lf 122060220711062) (lf 8389501021)) (node (node (lf 125906229469349) (lf 139648178307096) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405487) (lf 141302345375905) (lf 3227913))) (node (node (node (lf 1302673) (lf 3244369) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 139651399532616) (lf 11879686309) (lf 11879686309)) (lf 56630687899719) (lf 110016824881924623630434348)) (node (node (lf 7896026202252887867526) (lf 14227767301) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396146674501730326) (lf 14027448523) (lf 132507192107217)) (node (node (lf 12819095703) (lf 12080021521) (lf 12819095703) (lf 12819095703)) (lf 35738222026781) (lf 8120868889) (lf 17249067199)) (node (node (lf 88859811084653856798556166) (lf 100067638165556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751483038) (lf 128108474179749) (lf 3277079))))) (node (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 117659824472116) (lf 127005338443943) (lf 127005338443943)) (lf 35738356228145) (lf 129757741613220)) (node (node (lf 1695879) (lf 3195229) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 126458065109076) (lf 15906349229) (lf 15906349229)) (lf 118210990497987) (lf 139104127639781)) (node (node (lf 2214797333) (lf 1785989) (lf 2214797333) (lf 2214797333)) (lf 12282290327) (lf 16040714443) (lf 141303419363537)) (node (node (lf 35736342749209) (lf 12483436602) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 122610245001371) (lf 17114718399))) (node (node (node (lf 1220741) (lf 3162411) (lf 1220741) (lf 1220741)) (node (lf 101716168335525) (lf 123157516910646) (lf 101716168335525) (lf 101716168335525)) (lf 106115557105825) (lf 128108608659657)) (node (node (lf 1234000593027235859) (lf 3539303) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 16040452263) (lf 15302606948) (lf 16040452263) (lf 16040452263)) (lf 114912455598217) (lf 9298226494919463764140)) (node (node (lf 1270031589472165906) (lf 1187847) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 31339638497305) (lf 123709085556937) (lf 9445818463007429755056)) (node (node (lf 8265006124671624773776) (lf 15436226662) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138605) (lf 69825364418591) (lf 141304224686273))) (node (node (node (lf 110512261243017) (lf 3424567) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 128655343566906) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 9150666052579048063176)) (node (node (lf 117108525670547) (lf 3473785) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 131956697071716) (lf 132504104607919) (lf 132504104607919)) (lf 129206509461699) (lf 132507192090855)) (node (node (lf 4093911069) (lf 13422878792) (lf 4093911069) (lf 4093911069)) (lf 106115288703129) (lf 14295793812) (lf 16712016057)) (node (node (lf 55528894341157) (lf 109961363914776) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956091) (lf 140202699579599) (lf 3227907))) (node (node (node (lf 1417349) (lf 3391811) (lf 1417349) (lf 1417349)) (node (lf 3288703019) (lf 139650862661696) (lf 3288703019) (lf 3288703019)) (lf 117111747322053) (lf 1941613)) (node (node (lf 84022336846697872777953286) (lf 1089553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 138555109113976) (lf 103916265447589) (lf 103916265447589)) (lf 14027432133) (lf 8855513644349823500462)) (node (node (lf 6375596059) (lf 16107233392) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 6510272585) (lf 17181941996)) (node (node (lf 8412526040113556504708) (lf 109962437656616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117039) (lf 1153045214564843680) (lf 3293453)))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 126455917625396) (lf 127005875298467) (lf 127005875298467)) (lf 11806208975238511067168) (lf 196819964190758)) (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 138552693194836) (lf 7449485359) (lf 7449485359)) (lf 127008023060679) (lf 139104127639725)) (node (node (lf 101715094462613) (lf 15301910628) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813353) (lf 8781650092566125297862) (lf 141303419347153)) (node (node (lf 53330676293657) (lf 13422960712) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 14698496154) (lf 141304359002361))) (node (node (node (lf 73735) (lf 3244337) (lf 73735) (lf 73735)) (node (lf 128104984289445) (lf 131953610063926) (lf 128104984289445) (lf 128104984289445)) (lf 141300197630113) (lf 136904835915977)) (node (node (lf 84672462880915) (lf 3285391) (lf 84672462880915) (lf 84672462880915)) (node (lf 35737416622121) (lf 16644784248) (lf 35737416622121) (lf 35737416622121)) (lf 8560226109437932765320) (lf 69826572574827)) (node (node (lf 120407060603027) (lf 10201653272) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023593) (lf 8265082710607389065360) (lf 2039991)) (node (node (lf 2617548835) (lf 16107315312) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 140202833862875) (lf 141303956119745))) (node (node (node (lf 237585) (lf 3391803) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 139650460008506) (lf 129204361732267) (lf 129204361732267)) (lf 55530505150531) (lf 9150666052579047833768)) (node (node (lf 117110136316053) (lf 3342715) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607913) (lf 128658296356966) (lf 132504104607913) (lf 132504104607913)) (lf 1053955576194228418) (lf 140203907735783)) (node (node (lf 10805813403) (lf 14362402902) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 5839052823) (lf 1024107)) (node (node (lf 99517145063587) (lf 123155503644696) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956079) (lf 9371950412022486253726) (lf 3416479))) (node (node (node (lf 918828892453732484) (lf 3342661) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315267629) (lf 123158724870216) (lf 7315267629) (lf 7315267629)) (lf 7822338331541218279556) (lf 68727060930661)) (node (node (lf 118207768879251) (lf 12080021509) (lf 118207768879251) (lf 118207768879251)) (lf 103366442524820) (lf 1695823) (lf 62129856946225)) (node (node (lf 10805829787) (lf 16912539772) (lf 10805829787) (lf 10805829787)) (lf 104466222637210) (lf 5839069209) (lf 16980476092)) (node (node (lf 56627600613411) (lf 123156577386536) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 195720318328900) (lf 3244303)))) (node (node (node (node (lf 1597603) (lf 3162407) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 138550545711156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744829) (lf 131407277777063)) (node (node (lf 401425) (lf 3424613) (lf 401425) (lf 401425)) (node (lf 11879702699) (lf 125358687682646) (lf 11879702699) (lf 11879702699)) (lf 8486466157489772093574) (lf 139104396091597)) (node (node (lf 101715631349897) (lf 15704563818) (lf 101715631349897) (lf 101715631349897)) (lf 35737953558553) (lf 62128917192777) (lf 141303419314353)) (node (node (lf 123705863954585) (lf 14362484822) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187757) (lf 68725718556701) (lf 141304358969537))) (node (node (node (lf 1122439) (lf 3375413) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 105565599039546) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595480224) (lf 132506789388457)) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446953) (lf 126458870415456) (lf 62126769446953) (lf 62126769446953)) (lf 1663051) (lf 69826572574799)) (node (node (lf 120409073901723) (lf 12080701492) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974313) (lf 6241820741) (lf 1892567)) (node (node (lf 11476983971) (lf 16912621692) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 123710025162911) (lf 9482770506747171569856))) (node (node (node (lf 368645) (lf 3309887) (lf 368645) (lf 368645)) (node (lf 102816082649251) (lf 14631305280) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 131407546245323)) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855301943827497287824) (lf 139653412798566) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6241787981) (lf 140203907735727)) (node (node (lf 12684894365) (lf 15033491552) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 122609976533143) (lf 876603)) (node (node (lf 125906229436579) (lf 131951596797976) (lf 125906229436579) (lf 125906229436579)) (lf 96114251527134608856825886) (lf 141302345490641) (lf 3383707))) (node (node (node (lf 385055) (lf 3342663) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 131954818023496) (lf 11611234469) (lf 11611234469)) (lf 8412670172896167501956) (lf 68727060930605)) (node (node (lf 118209782145171) (lf 12483338298) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 6375989319) (lf 1657386792661942320)) (node (node (lf 10671579287) (lf 10201735192) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 6510256153) (lf 1720444884026638398)) (node (node (lf 56628540137507) (lf 136350717116456) (lf 56628540137507) (lf 56628540137507)) (lf 7084410014100092207262) (lf 1603340847750348836) (lf 3522835)))) (node (node (node (node (lf 172037) (lf 3326247) (lf 172037) (lf 172037)) (node (lf 10920724715757726105608) (lf 109963377180726) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691323553) (lf 15503777959)) (node (node (lf 1450129) (lf 3408231) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (lf 128106595147973) (lf 9298240007368016167116)) (node (node (lf 828746454143238280) (lf 16912449541) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279136281) (lf 132505178595533) (lf 9445818464107210014896)) (node (node (lf 123708011454621) (lf 15033573472) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665309) (lf 69825498701911) (lf 141304224751857))) (node (node (node (lf 1122313) (lf 3506485) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 14631256122) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 136905372803273)) (node (node (lf 86321931657363) (lf 3375481) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783085) (lf 138553498501216) (lf 106114751783085) (lf 106114751783085)) (lf 120410282221763) (lf 69826438291535)) (node (node (lf 981886983818403986) (lf 12483354682) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184567) (lf 1531274456545656852) (lf 2039929)) (node (node (lf 55528357404707) (lf 98966247473176) (lf 55528357404707) (lf 55528357404707)) (lf 9298023808193998979228) (lf 140202699612375) (lf 3162371))) (node (node (node (lf 9887797121271134814212) (lf 3440961) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 128655746220096) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907571876035) (lf 130857723322538)) (node (node (lf 47832447000599) (lf 1105925) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387141674337476628) (lf 139653681234026) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7315628109) (lf 140203773485231)) (node (node (lf 2214846491) (lf 15436144742) (lf 2214846491) (lf 2214846491)) (lf 9150449853405433495704) (lf 6510272597) (lf 8389369917)) (node (node (lf 125906229502117) (lf 98967321215016) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405471) (lf 140752589668560) (lf 3178765))) (node (node (node (lf 1433745) (lf 3342673) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 117661971955796) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 132507057873125)) (node (node (lf 7896026205551489900678) (lf 14228168788) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1396149973036613654) (lf 14027448519) (lf 132507192107185)) (node (node (lf 14966579351) (lf 12080783412) (lf 14966579351) (lf 14966579351)) (lf 68723839311931) (lf 8120967241) (lf 141304358887647)) (node (node (lf 96218610196643) (lf 102266661453876) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588483047582) (lf 130307497435301) (lf 3490073))))) (node (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 14631206964) (lf 127005875314855) (lf 127005875314855)) (lf 96716463925156082222497824) (lf 1062977070777794724)) (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 128657088397396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007083520195) (lf 130307900350669)) (node (node (lf 84626873552489231146975240) (lf 15033171973) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 855785096552431766) (lf 14966972615) (lf 141303419347177)) (node (node (lf 53330676293663) (lf 12885426193) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 14899962058) (lf 17114587327))) (node (node (node (lf 1351813) (lf 3244331) (lf 1351813) (lf 1351813)) (node (lf 128104984289447) (lf 125356540198966) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728433) (lf 128108608659625)) (node (node (lf 10134659219) (lf 3178861) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 15436824678) (lf 16040583343) (lf 16040583343)) (lf 128106595131529) (lf 9298240007367613317292)) (node (node (lf 102815008792731) (lf 1105937) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119913) (lf 132505178579145) (lf 2089209)) (node (node (lf 8265006124671624741008) (lf 15704342545) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557138589) (lf 12913153249393488019486) (lf 141304224555201))) (node (node (node (lf 6198790635083801870468) (lf 3473719) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (lf 111063963566275) (lf 9150666052579048063144)) (node (node (lf 117110136283283) (lf 3539321) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766697) (lf 136354743648356) (lf 106114751766697) (lf 106114751766697)) (lf 129207314800843) (lf 140203907735787)) (node (node (lf 6241394717) (lf 14227767303) (lf 6241394717) (lf 6241394717)) (lf 136902151184565) (lf 14295793812) (lf 141303956185273)) (node (node (lf 88253503491431971867082756) (lf 116558433779736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356211759) (lf 8265145767599913156766) (lf 3285391))) (node (node (node (lf 1417373) (lf 3195205) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 116561655005256) (lf 3020251173) (lf 3020251173)) (lf 125907840344261) (lf 62129722712165)) (node (node (lf 84023517438318590189256710) (lf 1187973) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 139654620758136) (lf 103916265447573) (lf 103916265447573)) (lf 15906513101) (lf 9372026984762097385646)) (node (node (lf 4228112407) (lf 16643981319) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 8120967255) (lf 140754468831420)) (node (node (lf 8412526040113757855876) (lf 116559507521576) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117023) (lf 140752589553824) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 128654940913716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11806208974138999439392) (lf 196819494158374)) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 139652204838996) (lf 4228243495) (lf 4228243495)) (lf 127008023109831) (lf 139104396091621)) (node (node (lf 88520954912905) (lf 15435874309) (lf 88520954912905) (lf 88520954912905)) (lf 31339772813337) (lf 1712209) (lf 141303419347121)) (node (node (lf 87046200935750735069642768) (lf 14227767313) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 122060489179290) (lf 141304359002353))) (node (node (node (lf 188423) (lf 3260721) (lf 188423) (lf 188423)) (node (lf 128105521160357) (lf 136351656640566) (lf 128105521160357) (lf 128105521160357)) (lf 7121298999747529801888) (lf 128108608430249)) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 16913219708) (lf 62126769446959) (lf 62126769446959)) (lf 1044945627757707400) (lf 69826572574823)) (node (node (lf 120409073885339) (lf 11274616839) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023577) (lf 8855378520966094717072) (lf 2089191)) (node (node (lf 2885984291) (lf 16643981329) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 123710025195679) (lf 141303419248833))) (node (node (node (lf 368657) (lf 3178813) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 109964048269376) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 9150666052578913616040)) (node (node (lf 117110136348821) (lf 3391869) (lf 117110136348821) (lf 117110136348821)) (node (lf 7084346957107568115856) (lf 131956831289446) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053962173398221003) (lf 132507192058063)) (node (node (lf 10537361557) (lf 1785863) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 52232641372183) (lf 1024059)) (node (node (lf 125905424130211) (lf 125354526933016) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956063) (lf 1843297) (lf 3449251))) (node (node (node (lf 253969) (lf 3162439) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 125357748158536) (lf 4094009381) (lf 4094009381)) (lf 8412634141899923931268) (lf 62129722662989)) (node (node (lf 100615985504407) (lf 12080685108) (lf 100615985504407) (lf 100615985504407)) (lf 101167217803412) (lf 5436465223) (lf 62129856716849)) (node (node (lf 10805829783) (lf 17046683655) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 8120885273) (lf 140754468831420)) (node (node (lf 30239724216359) (lf 126455112319016) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 195720318328868) (lf 3260687)))) (node (node (node (node (lf 873787397950718084) (lf 3211559) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 15638257831)) (node (node (lf 663569) (lf 3457381) (lf 663569) (lf 663569)) (node (lf 11879702695) (lf 126458199326806) (lf 11879702695) (lf 11879702695)) (lf 8486466157489704943750) (lf 139104396091565)) (node (node (lf 6789122479188201341064) (lf 16107217008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023607) (lf 101553310987325458780586000) (lf 132506789224625)) (node (node (lf 123708011454623) (lf 1785873) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187741) (lf 12839366271999003951132) (lf 141304358904033))) (node (node (node (lf 1237127) (lf 3391797) (lf 1237127) (lf 1237127)) (node (lf 128104984289417) (lf 109963645616186) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933327044768) (lf 136904835899593)) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (node (lf 91880723694654925561987088) (lf 128657893703776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 113813212455107) (lf 69826572574767)) (node (node (lf 120409073868947) (lf 12214255623) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 6241820693) (lf 1892535)) (node (node (lf 93469629776035) (lf 17046683665) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697948) (lf 140202833862863) (lf 9482770506746634698944))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 123158187999296) (lf 129204361715875) (lf 129204361715875)) (lf 97926090784102505085681668) (lf 130307900137643)) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827363070096) (lf 131957099724906) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7315529805) (lf 131407411994831)) (node (node (lf 12684861589) (lf 15301640199) (lf 12684861589) (lf 12684861589)) (lf 7084382990303170461848) (lf 14967038103) (lf 1702429936700964922)) (node (node (lf 99517413531813) (lf 136349643374616) (lf 99517413531813) (lf 99517413531813)) (lf 96114251522628260181950494) (lf 123710025113761) (lf 3178761))) (node (node (node (lf 647215) (lf 3178833) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 136352864600136) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 68726792429645)) (node (node (lf 6715326495144419672198) (lf 12885991488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396149973103861798) (lf 7449731143) (lf 1657386792527724592)) (node (node (lf 12819095707) (lf 11274616849) (lf 12819095707) (lf 12819095707)) (lf 35738222026805) (lf 8120868937) (lf 17249067247)) (node (node (lf 56628540203047) (lf 138549740404776) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751548590) (lf 130307766132933) (lf 3195157)))) (node (node (node (node (lf 303109) (lf 3408169) (lf 303109) (lf 303109)) (node (lf 10920724719606218145800) (lf 116560447045686) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744801) (lf 1071984270166769830)) (node (node (lf 1712273) (lf 3424615) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 138552827412566) (lf 12819226795) (lf 12819226795)) (lf 110514274869385) (lf 9298240007368016167084)) (node (node (lf 828750302635278472) (lf 16912523388) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737953542185) (lf 123709085573321) (lf 8892402629997261095088)) (node (node (lf 123708011454617) (lf 15301640209) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021045) (lf 69825498701903) (lf 141304224751841))) (node (node (node (lf 40134926082057) (lf 3522869) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 123157785346106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1450199766641705027) (lf 136905372803241)) (node (node (lf 99516071190675) (lf 3408249) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849709) (lf 139653010145376) (lf 132503030849709) (lf 132503030849709)) (lf 129206375243971) (lf 69826438291503)) (node (node (lf 1286173) (lf 12885426183) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 1745092) (lf 25233924152)) (node (node (lf 55528894275619) (lf 100065759117336) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 122610245099679) (lf 3187075))) (node (node (node (lf 1286289) (lf 3473729) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 131954281152576) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 1071986469458493610)) (node (node (lf 30238650327059) (lf 1089543) (lf 30238650327059) (lf 30238650327059)) (node (lf 1387139475112755220) (lf 136355548954736) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14027432139) (lf 140203773452463)) (node (node (lf 2214846487) (lf 15704342535) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 5839167561) (lf 68726792364093)) (node (node (lf 6641602578041397330052) (lf 100066832859176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117051) (lf 123709957996704) (lf 3195149))) (node (node (node (lf 1695889) (lf 3391829) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 14631469140) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 139104396091627)) (node (node (lf 7896026205551422750854) (lf 14362001413) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 14966989007) (lf 141303419363561)) (node (node (lf 14966841503) (lf 12214255633) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 6510157849) (lf 141304358887615)) (node (node (lf 100616656707747) (lf 105565196386356) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 129757943210180) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20825c5c1db05d52e261668438907f1f4c41f4b87875601b25c2c8bf11a220dc16f487f91a221fa5c1c5f11703225c41d4b7f917a2df646b88d496f72da445e4b798dea2dde46088c3116911e623c860a96eb22e4462481991762062425c7d510952dce00f801d05bd2dc623484b290e322ec4384b6f8f3616cc2f24b5996b220da5b6c3a908712dae41a8b6991ae226a5b0c4530be12cce301860109d21a4c0364b1984b6198a483c4c904b6005a3bfc4e304f201b20d4c1a9156e1d345518abd0efe2c64483858915451dfe4838aa30b1206a455b874d157a0e8c4ce8909074201b41cc8a57120e1dfc3a88abf154625541b281370f161c9c397878f0b0e2aec55a8ab9097a1aac5998016920f06a455b8aa316c204bc3a88abf133a1d3455e890916d60e7c1d0806d16d20e643b28a570e4e1cbc34a869915762ad455c8ab30d562ccc0f2890696d706a455b8aa316c21d3455e8b1996321db25b0c1a9156e1d3455e8751157e24244ce8aa312aa2cfc1f78b6116d306a455b87510ef22afa5b0c36d0eca0e8c1d0806d16bf138c2c6477f83522adc3a88abf0f0606a455b8751157e1d3455e8aa3133a25545b0877f16be14142c583650ed12d865518b6116c714142c34b3383522adc3a68abd06ea0e7c1b38b3314112d860d48ab70ea22afc3a68abd154626744848b6316c20e8c036877716cf161c5b2c4e30ec92d86551899d12aa0dac1b682a116c12d8e0d48ab70e9a2af4551899d12aa0e841b5836d04962d8609a808c96bf0fc41f7808c96bb1cc45754b5b91262d6646888be96af038c0708b3696a3211c5a1c8b911412cde0fa81f716172c2c0014b3186d2163a0d4cb31157e06a43988b56965f06e430241a996a22af45988abf165e2d0c32b825904b6094c4ce895512121db43b28b3706ce0d8c1cc83a3002e01b425d84e1011a15143bc80a7018206a40c04b3196862cbc12c825b133a25544848b31154613242638017011a04dc5aa4b578e4e2baa5aac36d16a705fc2c44b5196862cbc12c825b133a2554484874b157e2a8c2648b3f002e2d3e09b8588969b0f741b64b4b918a17b444bc7d1112d2d2606e82f8968b07cc17b4b43965e09644ce895512122d0c5a28abf0e962af45518135025e023458b8b478cb6142c2c34b45965e09644ce895515462cfc2c34b438b1a2a8a59fc5c30b82023259dc7cd106e0b72593c003038a2c9a597c955133a2cec55f8b3f165a198c5978aa3098e02345a0c3ef06e52cfe59d8abf165e0fc41b94b3d87462c5a59dcb2f133a24243a58abd16760dc4598c74b157a0e8c5984b3b8cc22c5c1d18370965f26744aa8909165e05445518135166a2cb455f874b16622af458b8660966b1974331828509c601b2597cb2f121225544ce836b02ee2cd432e866309c62cdc00b8aa3025e131c036808d05062ce615181b6966f13245514b3582ee26744aa8909054e023436d8505157e19843a58abd154604bc58b4b3386461cfc45e88bf0faa1f3444d88370c1a0b6c0f481b9036d2cc64ce89090e962af455183a1098201b2597c13715452cb636e86db01191fae3f587df80ba1f0e3e187de920f0d9c0a88365133a242409a8137165a241c55f87510e962adc58b8abc965b0dd44ce895512122cb400b8b25156e1d343a88667157a2afc1cc83a1073e295c0368a09097a0c8c2c3873f0b8222fc460808d0f9a1f3c41b8893116a0b6c2f681c3089227b4275850f0de21bdc35486ab05562ad410282a8965b26744aa81b7165a2adc32e86610a0a0a940464b2d83d20dd43a68abd07320e7c52b8a0906461cfc45e88bf0faa1f3444d883705b6070c4f68201156a2cae355860c8f7b1ef40014b2589921982483c13506ce05442f486eb133a2554484828500da138c2c385c1011a241c34f86dd0cc5241e0a8899d12120a1403684e309d2134409b836706ea25544cd8953120e0e641cf8a5714120c8c39f88bf0f9a20dc59282db05ba005c0df81c5015e10ec2a28a81016602e4594c003164f01743de88c90fb92c9633288930bde06dc484899d025e2c5c55b8751157e04d44aa8b190b0e0e7c2e08a09011a070c0fe89ec96470bdc45e8b2191ae210258cc751157e04bc09b8135133a25544848b19011a17042c384c30972005c036824f05060dac1df83ed07be289452b8b210e4e2aea590c3170e7e22f43ea884105ee07a40db4b1d963a1fa258cc751157e04bc4ce890907de2c64271806d163f09e41b54b198ea22afc58c85870b7a1da43c68aea96331d4455f812f026e04d44ce895512122c6404683ef06d6092c12a806d1636005a58ec8c910ed2c6e22f853e963326744aa89091632131c28184c309722adc2c4874d0ea21d5455e8abf147e04dc097801700da093c1d0836b0ef61da258cc99d121216342c385c10a162afc3a987510e9628fc55b8abd025e2c5c3b683670cbd2c5e346868b00d92c562638b138b82161a588c39306d92c3e2418b0d8986111a585c0790f82232c3f54b098fd601e2583c4430cb52c1619f811e960703342a14b018646286a57fca1b15fb0cb44ef4afb95d614fc2348af995f22a4c2be8a6895f3159c2b58a6c95ef28742b58a2095eb2bcc50d832313f52bce188831713fd2bc654a856715652bae5758aef95da29f42b38a8095db15cc2b08a9295d72a2c54e855d1575) (ReplayFast.packedGroup 6 0x143c54384ab076e156c0bc865b0a160232661c36d198e10ba434ca8319a629f4022811f032621a466a8a8d14fa1d2c3988a8e90d3011408f8cb30c122524216842910d2190412182450362085414e836a90d323f4022811d023e054c214872b151610b46618cb3143e10044a4898f11f626445448731151e1ec4434873f0622280c05f836b0fe606cc13a801700da1db4242845909ce12aa434c6af0932085c45f88c51996234445c866f0ce2224c45b88a117722eec0f481f708ee08ec0dc85f1089210f422b84ab10d2143c45d86f5105a0ada66fc2cd151133760ba836c99af0dd42138cd699ab01144a4899111fa0e64218843305820b1c0cc808d00da122428c84ab09d21daa669cccd19a6335266dca890f5e33662c08a8099af0b6c0dc823c99ab2a3c62783991966252463c80f702ea05f42c48a7e99a729f40768ccd151e155c6688a8d07320dac483c94911fa1d445438a7f120e161a668c74b151d333e0cc8120999b1cc453e4ccb917e231446888b9112622dc45085ef0de618340dc82ab03d208ea664c72b14f9331e0b6814d034533160cb81350301330e0228be699671cb4545873914fa32f4659872d0e7233065458a7d15d615bc4e38cbf808a2fa2659c72d15161ce453e8cbb196632f62b58a66997729f465cc56f138d32ce65983390e5a1ce447e80eb008a2bac0cf8433195e048265bca89196b1ebc5754cb38e662a3c396873915d61e9c627c74b1519226e627889a996316ec53f4caf87260e5c06b4cad8f5e14ac3914b8b87262e2a655c4670bfd32a61b9836b02a22cd2653c3090622280c1c9842e978f199437b469f8d262f1a34ec69d00d61a7a437c8c910dd329603480670d41328e3b483f98b12161c142815116ca01b21fbc3f9010e0fda640cc810c213286150825e993f01a403583b2993b05fc1fd4c9b85de0bac0ab80d299330c4c64bc3c105ed32560e78600976b00e45da4c9385861b543914c9192a20232646c1c3191a30f2647c96901191fa646487e8991b2e0416d4c8b888613325e9c60b17a617b2644c02502ae2eaa643c02500521512642c1570a81320e2a48aea99032d4417b4c7f8c7a31da63ec2b50ded31a604f809908ee11ec63448959186225263dc6b918612126431884898f302ac1b64c77813e0264494807f096212cc22d84969843027c04e86a90d721c8433f89a8982b027404d83bf182a308421b4c15813a026c60a4c758c8612c2624c3cb05f130ae6248c2b130131ce31b8b7098e322e445b4c6f8cce17ba5b6c09d01360d1c5b64c6d85f22d5c17b47ed8fda01e2635c6210bfd31a6255898c98bb31744ce4c67815e150a632c5731321318e06c82f898c315844c84c5f8cda17b262ec73118b7159c4ca4c59837217ba62bc6650c0131564ba80cd068a0482629c3230e7d31463c1865a96e3027c04c8b70989f235c4584c4d8dce196a625c3bf06ea10ba624c09b01320c24188831d12fa25d40668120988f16044ba4c458d56182a621c6650ecd308e23b8c22980f02bc6034c41818e0bc261fc359019a0d7261ec1c30bdd30de31e8c369877188c3734c398cca17b261bc5711319123604f8099091a18b42584c35816e0b7a619c64312f230c60f9860c908b230c4224c2f91b2227e461889e96c3070c16d8b8116c130b6079833b023d30ae04d809906120ca44ba8c2981e6047a613c1c30be1309615a86f298471aa43054c21867a260260fc3750ed930765ad85ee98371e3c3b348618f1e1d923e9c7d310c1306604e809b00fa01ec21b872d0e4e0ffa60bc5150ded30561df83d1086a0e644c24c138d721832608c3330871303e06e8c0d87820be2605c7a30ec930263d1876e980f11242a24c058cca1db2601c1f30c1d30063ce876497ff199c2f647c191961f023f5c7eb00f12ff61378269081d2fee1bb840a97f307a43064bf786460ddc16d47dd8fba01723dfc5ad13311ef63df87bc876f110c2708472876b0edc03383b497df1e945f74bbd8a522ef2103c339040e090a5c3c3ad170d2fce5f98bf58d321d925f9cb8d0ec92fc60ce85e097db1d9434c869b17d92fbe3b286970d2a2fb603683ad0ed12fae36985210e452fa61a78be7833e047a5f2c3a905d920862d885dc8fa320843e88be3918a1cfa5c4c19f17112f863928bdf85361c6a5eec1fd04811f3641b87cd117e1cfa5edc3990ed12f661cf876897af03342a04bd5856a08825e9cb691121214e3f788ad10a52f4628785e2979f076c31a8600979b11ec305488b86862e22444c8c911111fce1c982ea8f9701e43e587f28f8f1fbc3e3888b0b4d2f2e1cf876c979304dc1b94bc78d2201b25e2c3a90ed1208e3e988229787167c3ba4bc18042007c2f84bbf88d217fa5dec6910e492eae34a8baa97771abc3054bb98d5e18325dbcbad103d2ed6151808c976711dc3054bb1975e216a427c84f07212e165c2873e975f234441b4bad91a2224a5d5c69700d91ff644787fc91ab119429f48c19082235c42c47cf8f9e23023ffc8c90ffd1f5646a87d5117a1cfa5d4c8c1118621725d3c7cf11821cfa5d2c17f07f92e8e1ba87689003232c4004ba18cda17ba5cfc39906d92e76166843697370e7c1b64b9985d218125cbc8c5172b2d0c3064b938fa220825c8c5bb098e163a5c7c5a90b112e3634d806c919f23444674b7596ea)) (q (ReplayFast.packedGroup 6 0x33b6343860099830634190840a996701ac1de47958f2a3302483c4c70b0d1e563ca8a810f4e241c54647959966173c3ca8cdf8e6a2baa3cac79507be32cc1ec8cdf0e753396263866099bf25244c8879507b60f7404683df19be2a3a671c5190955337e3a88a8714fe336e26385bb0b0d32de3d5863f0e9132ce3ca83df151e32dc54087ad196532de65b872b14fa0d442b28ce914cd32de3ca83df196d33662b28a6699ab067c2f34cb38e9632ca666c4c70cb5331e0cc84389983241c659cbdb15192fce5f98a6698af131c36b865a97171a143b64b3f808a12c2596c4c70a19241e3ca83df19a1235e1878b489187011409048b98cae163241cc8c3107122de0a68432912705e41b648378a52178a415c6810d0601b23cac82b15161e545338c57106d21a6129836a906f20dc4498ce510562a2c41b88931966287c5c58a0306221cfc46288b9116e21a446b82ab0de619943a58cec91af20dc4498cda90d320dc4158a8b0f2a299c4838bf28fd31fa403c484184f2097a41bca8f10562a2c3ca8a6718ae224c6598a1f10562a2c3ca8b8b14060c4439f88bf118a22f446888b911ae20dc45b8841198e2a043988a7d10d20aac16082c719be2cfc37a86f30a1e199467686651292264447e866d0cd22a0c5438cc1032e023459685b70f1533062198375072e0b6c03681b919822cb42dc85e290d325244c888fd086210dc1ba819f05b6271c02481b901ba21a411d4cc790562a2c3ca857d14cd330632d84e10c092e2e4158a8b11261e545338393086615f4540819f171532c6149829105ed315e1a78b8b8b06271a1c7c0b5071e0b723e3c7c700f1241e3578b8a912720ac545879514ce241c54687a71125241e4838cd08fcb017444687e497e715ac53e490790562a2c3ca8a670f36224a450ca67112715f4540486b8e3a139c391482b90562f6c418ca8d0e4e3342415c72b14fa1e5453387ad0aca2a023cac79506a20d3c54589c70ade29f45c58a7d0f2a0d44545834f138e20ac4838a8f10622a241668641132223f466a886b0a561c946608c4e906332c410b8cb3143e12643ca830906a22a2c1a789c70686280c4158907151e264439f88bf118a234445c8893116e228466a8831150618ec62b843517e621aa62bc2ab0456315a5f9c99111fa06745f98c4e90632eec5dc8cef03ee17b421e883099830e645d5819d086932c63ca835115160d3c4e38907151e2e2c35486af15120b343208cad19b1241e2b78ccc8f831f04001486b998e10d2418c401131e23ec67785ef0bda071437986f1056e134c4188457111a21aa415c79506a22a2c1a789c70ade1e542118a7d0e620db41b58a8f14fe04dc3a88907150e096465847c3856e01743e1882a995f0dd41b5485386ea02bc16e479590a632bc4e3879519c5219e46588668f2b1e546744caf8f2a214c2a48ce9195d2cfe4a489910d522cfc3c54caf808a23f45758caf198133be332866d19db1dac5464ceb833e2baa674c6430e911dae1cc876a99c715bc5454caf833e048465784329973190c575479590a615243ca8cb91981315e62b86f299bb02a40a780d699af06cc0f24ccb808a045a65cc727196f1e846644cb58a1e11dc2584c83836a0daa63cc045023d2cfe59f8a7e8f2b214c2a48cb312921e5463c8cb30c7625244c888fd19962a3465a8397072a01b423385ff0d0e1d34543479590a6152465989490f2a31e62138c7919ad1e563ca8a8f19062a1439488530a9232dc54589491966214c2a48ccb11fa1bac3d88cb9008a067c090842f195f029c6574ccb873232d62178c7902de03fa653c27506d5320e429854919062a243d58cb499072a0c42986af19ba2a2c64187a7151a19b465c8cb3143e01140cf8ccb194e1cfa66ec7a1189d1e5642985490f2a334a66bccdd01fd334e3cd8aea90a729f44298b8b8e6a2a12434c1e905f5214e53e8cb3143e334c4348b8b0e56280c545831110a61cc4547873f118a22e445b8cd508620aac1668a890d5e1bcc332874b0ece2a32621c1f50c19214e3958a8b1966287c5c58a0306221cfc46288b9116e214c15582cd084e2a243988a8f0d5e1bcc332876d1991214e31d8b8b140632cc50f872b15160c4439f88bf11a220dc62188531322338c664cc4f151d330e29285de90a7271c31d872b151632cc50f8b8b14060c4439f88bd11ae210446288b9114222fc468883708020d7c4c7894713221dc43cc879b1512330c66b81e905f60bdc06d860d07ab1ac4359807910a60f52621c045023a047c057842d05be06e4122486994fa21a4664872b15161cc45478c4319cb2a241668cdb886233561cc8c4e9887271c6598a1f063a1abc39f88c5117222dc3a58a8d073210c41558c430de5331e663836c999321a46698a7d19922a2c66a8731151e339466d89c699cf13042c34b1d963a01e2672ccb3143e271c18e873f118a22e445088b7117e23444498a830d5e2ee40f48ce50556109c37986650cda1db45464ce59506264411e81b90bde19b45468ce387321e9c6614cd5951632cc50f89c7063a1cfc46288b9114219045448731151e1abc5dd847719a932c64a48991196202342df8a7e99c3096c1b54cd5951e19045448a8b138e32cc50f831d0e7e231445c88b7150625244c888fd0e962a341cc87a719860db415582c1046e1bcc37a86650cce) (q (ReplayFast.packedGroup 6 0x1a3c48a86ad122d365656286ad1585364e52e86ad14bd2ec65d882dc9b23094432e418786ee061c20543818702363e05c82dc9ae734ec1af8753137235cc5744d8d801e002c01c4d8b807e087a6c4c58113b1361e2fe85449b0b1a243024d838a822a326c0c6210c0135fe33785130de135f60e18d7b8f9a0b6a6bccbad038617d26b7c3ad170e2d94274858d1ade15126bbc2dd1aeb02bc2a04d7399462a3a1fcc76907f21d926b8c5031915328e3b48765050a321c651854102ae01b45b2858d1adf02a4683437f864e0dfa6b6c57314fd35ae23b8bba9ad32e0416f4d6781e6046a455c67b00ba22aa6b2c7391461358e4d1895b0fd535860e18c07975a2ebc2f88c0705bd357e39c8a229abb15f45354d5b990e2fba6acc6030bfe0a0c0ef4d57856a10221bfc37f1aab070416d4d53856a1bd26a8cad70a2a29ca6a7c6850ec9336666c8a810abe29b266cc55d19b1353631886009a9711a429f4d49856a0c7c2044d4786a61d226a2c3d105f1350e2b38aa29a831cb45104c91878229924ccc999192134fe5418ab30aba2a5269ec2b5124d34ee3a98ab09a6b34d453f4d398eca1da41d68b169a6f2d9422384e90ec934d6551855d15212e560f98b949a6734cc196832313b934ce4f1832713fd34c639f8d2f9a5e0c6c19389fa9a5f277418889de92730ddc49c4d2d8ea628f2695cab1154616745484d29849a197a693c4ff0a0e12c2692c25b1951348e28985110fd5348606783a705d9347e68f89df066226fa68fc31d063626ea68ec1730345346e34f806d08d6181268cc2a1054a06da68bc25b1056197268ac82b0cb5344e04585030cc624b412e4d118e9e1d345224d0f8a0e140c22340fd82fa03f2686c507092d342e3a68aa89a130f141e88a1a9a0b3414335cadd0cd62b2a683c179027134162f68aca9a0719ac2f646698cd22b5c3358ac49a0327e456a8c03146533fe28586e7010e172a67ec027004a0bba67dc0850102172a67cc6ff0e0e196a67bc74f19df1d2c526457f8afe33bc2be8583139933be5368581138915fe55d89d70afe29da66bc465095525564b08954973f05f407f404981320122334c6690cda2b0a4b8cab30b02273a4b6c9cb01ba288a4b0c961152615bc4e649698e9e28f24b2c2730cb925862b38581139125764688567123d2566221845f12912506008894092ab2aec54e856913ad25465048a050ace284a4a6c0690271252632d892d0d4d25163028929836624a24a0c0c705de0bb414081e0927b1324260846f0a7d24e618f81c305b524d61e08313081124c62648446925b196c13c8662925309d40ef492787820c4c0f982f7118323042044017922e005a48fc9011261241647e892c91f323dc49448eb91e2249a46ec91f11b9234648488d0919b246c46648cb9246232a464c915119122ee47c88ba915b23bc456488f91d2223a446c911111922164868884910723ac441487391ea21ca432c90510c9239e1ec8b9e811b239c046486391ce218a42bc8e510ad00d601180348057237c015484d80322132470c02719ad012e14a8cee8093008c02540478046011a021c023009100b6048802c80830244021402d805a0102021c02d00850236470808c801f003c046400d801a0232005c00b0119005e4b280169263253400b492d9292005a494c941002d249e49c801691bb25b400b48d192aa005a466c969002d232e4b880169193258400b48bb928a005a456c935002d223e4968016911b257400b488592b2005a441c931002d21ce49e801690cb254400b48639252005a42bc927002d020e04180168103020400b403b8076005a01cc039002d00d601a8016805700ac00b484d91ba005a042c085002d00de01b801680bb215c02e483390ae20ca40ec857103901e6446807880072234001482f911a21ca3f1c8ad0fc51f2645687c8904b22b441747c591761f12408c8bb10211f6e45d87da902b232c442480f9196203a3fbc8cb0fed1fd646488248fe3232440a443f91a210fa3f7c8d11099029643180a48fcf223c4414757919a1d5a21fc865087d02963fa80a480f31fc403c47e38fde01e202ec7e700b91f863f0805c8f931f8c02e40038f92000a3e2c7c500050f5635783d496af00bc5ab4b3780622cda57dc73d15f533d63558bcc99e70d5467442b986aa31e2073c02f01cd063e04a82b88177024c0c7401d803a02ea15bc095056d071e00f81c68393007c0e440e5805e03920fdc03103f507e601881f8890300cc24044578042115a28bc0970a2d010600d80408087006c0214cd784ea335a678c3470fe533be04e8cee96db1e845b644978076125a249c03b0925125601d8494892300ec2484471805211c2025c035009514b604f852c8a63027c298452f813e14ba068c02501a1035601280d481a7009406940d7804a035a168c09d05a10b3e04e82ce85ab027416a42d7813a0b5a0d0c09b0341069e04d81a6808f00d40234049806a01220d1c09b034503de01b80f681f300dc07c40fd806e03f207dc03701f5084e01c821281ff00dc07f446d805211b2169c09d05a5079e01381e6834b026c0d242118072084210ac0390429083e01c820e88e700a4239446f805211ba23ac02908e9079601381e483c3009c0f041e3804e078a0efc02703bd33760128cdc9917138464543b780520eda677c27305a5) (ReplayFast.packedGroup 6 0x2a841a987db8ada276a3ecc56313b508763958c9100822b2c2348a8f08ba1ca43a287431542158c4ed855d157e14ac2f385dd022a3434258404195d23244224872d0e521cac5508309005a0d441aa8a6513b60e2474d82dd1076225c02085ec816b14ac258404195d21f64184872d0e521cac5508c91089200b41a88a6514660d544ed80dd07121f6c74d82dd106a2c8473a8baf10b6071410b89b7124219dc10e80410ada29ea020c3090e5a1ca43958aa11922112401682170932010405a47d98cda3a72083c441092d02d63968a3306121ca43958aa119221124016835114ca0d544ed80dd07120b7441a8b2105f20f2473a883d0ffa1d143a189b712de248405a81070306063455f8b830cca19b433b8ae30fbe1f642768b0897071d0c74e8ae3105b14ac2f347db95d229941c4844906122e0c16d47d995420c24083818d0ac62afc547852b08b61c9424b8233096102d605a8189020d08761c487d90fb61f7c4168189031e103a016cad5146626dc4b789f903e6070c2f8889111322da459088231a02183417d821d08f611fc65880e301ba00b2648c72d14660b643948ad50e8a1d0c1848c9115d23aac1aa835313f229940f98ead07120b6c41d883517262d0c59082f7077e0f045268ea515963234332866d0436183457182ab0d521c72752c6031ab2074c494836b06e63a860a883bc99231cb4519872915aa1cac55087450e860c2475089f91d5a3acc5268ea50ed219940f989b912460dd416d8c8d106a2b2c5908b8d05ee0eb46484ea593f23ab456a8a3303e61d9c1ba82db10762e4c5a1821d1d4a3402759c7431d661d9275acabf0aba2a3a759cea113f20c244dc89230cca3acc1ba83a3191a2e345654eb38e861da2750c72b15420d547504ead8372070c7564ea19d42276a758c27906e13abe17c8b3b9676210a756c60315953aae4ed872b1d422a82754c53f151d3a9e1b6837304ee0ef2752c47708f600f42578a7a9d470db413b83729d3b1cb4519872915aa1cac5508309136e25bc3a783d513f20d441aa8a6513b60e2474e85ed08923a8629f8e9f8ac62a3a74ec899107e0b7474dc0af016e37121eacc3d191a07cc448838916d22c8430682fb05ee059c1ea4e9986fa34f274bc6f11d2b2ddc39f4e9382da177a748c36d06e20a7c4204e8f83b61802746c6ad0bda3a2e6128e89975a22ca743c2f91cea0f243f4493d8a82378449e858c9d0b1d943b48285190a01b427385dd0bce1084741c17303413a061f6836a9cff06a451f4e7d933a003400588d0964f06fc5934e7b91361bca73cc3450fe539de0ba80f69ceb0be414782fa9ce718ec738c045095d39be56e8b2b15a939b62fc85fb09d539ae006800f006d39a60cf81209afb0c9c6be48218a462082733c5830ada2a72732c4490a7d31ae2358c6a9cc71a3c3b24e618a52179a605c68f181538360e1873f117e2ebc7064e5f8e7e397645f8e5b975e35da72cc0af0f99395e16587209cab16a41fc4e53932223f45f78a5084cf1e8c3b441af835e099c1244e5181661f12727c7ad1c8d393633686f09acf067c6b34e4b8ac2251a724c73f1559359e19d8d669c8f067c2f04e45850a0eca27fc5e10bce13fc2974c6f838631ba721c56113cd39060e1821c9bff025c6ff4b8d8d322e3271fc45317fd38f614881c3133d38ee2b58a6a9c73054c2f34e37804e00a43024cbd8ac232f271ac09b013e179a3ebc19f185900b63f487d7005938ce2b08a889c6316a42f04e2f8a2e017443e4e2d8af62a22715c739143538a6193831f14c1389e2b08a509c4b34cc39f4e238656063420641ed83da1832710c53f1c3f110c70ec4e108dd24d649a8e1b8ea6285a708cde10a8924d63a789349b8711242f84d7394f6370c55f49358ea62afc6b98ae91c2224d46cf8a8e9c331cd456a493593f21e84532879d15c60ad41bb8e19175e216c49a4e1993f21e84532831f06ee35da49ac9351b8d38463a98abf15ce384470bc573151d144e28984db0de137066e08abe9c2b11a4709c57d14f538463a98ae70ea627e4193873f117e2afc2be8a7b1ac2352c5654e0f838638366ba82de9c17032c2a04e098b022afa703c4e10b19381630086050c6e11b2701c7391295380639c89929bff025437a4d23812e348a6fec1e9177135261bb8d489bf711dc2234df98a0213326f3cde70b0d37de33e85fe9beb18146f9c9290cc137c6310868f0c0137be1bb8cc09bdb16246f5cde10a8137a61ba8c049bcf05e42c64de58e7225fa6f1c739143937860a780a901a1377e1e88dd09bbb1ce45294ddb8e7228926ecc573143d375e34286049bab23145a186109ba716044de4dd183e62c8e591873e9b9f25f4005800f001a22b26e6c5671541372e2c88a7e9b932a143578a889b8f1cb45194dc58a822a3a6e1c72b0aca2a826e0c57d1a9629ea6dfc5970f92221a3e6c7cd05b936f600688829b7700344664db98e5a25fa6dbc72d143d36d639f89ae9b6703cc08e4db18afa352c4c54daf8e7224da6d6c4630a7d36866d08abe9ae735cc1af8cf69adf1d943b48d6f07f136ae22a87ea9b5315cc5044d739ae6369e3a98abe9b4b157454f4da3903e086a6b9cd730ea636862b98ae71b3f15743958aa09b3b29941e08a328523024404a8220851b0a34148821a9b371ca44884d998d5e296a6cbc90d0d0a)))) (q (q (ReplayFast.packedGroup 6 0x2144477806311ee00940048007000a009c0118843108e21144248bad10fe2d0c42e88c70e7e246c17782f106960d341ba8883111e102c20482ad056a0ac40c28189122e23a4394888d0052243474e88e511be0064307860d09ee2c243ef84550bda1374082853c805300a401386310c05008e0048007000a008c42e87cf1d5623c417b82f910a223bc0128009000e001401382ef06960d34441888f03e603744888735123d008e47882f7004623a448d40238e7a23c417c82f703d2036442888ef00c623dc01280230012001c002802705de0bc41ba840b0812060c1558119111e0d7406e818d047e247c484806511ba0024003800510ca00a401385a91c62156c2ef87350f461d8c25086050c8901960028009000e247c398806491d3214447788f1004a00240038005004e0bbc1a58d971105214671b890111d224240048007000a21426aac3851aa93b561c282db1d9709a420440a581660292763c567119938de0048007000a3a740028007001223a4484872b0ae6233266dc25906e523f62aa84aa91d323a466d892291d30014003800907220014004800711fa247c47485a910c923a603188f711e2336c49183cb000a002400388fd123e0c2c474879f0f46233400b873f118a22f45a18b2105f203640048007000a156c39a847717762232474c06311ee23c466d8923079638dc47480050012001c47e891f06160094011872b0e6a2334446873f118a22f44638b4316421f4c3a882f91192036408c855b030611dc20583750ece19fc5dd80169cd30a9c1fe4cdb800a00240038ecb11fb23f466d8d9b8e4e248a5a0c2591681336e0048007000a0e4447e806311ee23c41e58009000e001471b88e90a9239a41aa88830616336c17b8d9783e6366a66dc79f0eca199466d8009000e00144218847175e31c416d81c3121a365c3478c25002d321e12f837091fb321c47e8009000e00142b088cc9b1f0c2c1e480e305f12fee1c38d8e910f0c2c1e08bfa8b331f2444385989cd300940118005023a04840b7c16f01fd38de002800700123b54002800700121cac48080250ac615044824cdb8012001c00283750712237448ac79f0ed123d6336876090a3157474e4063800e00140048e9d00c6246c39589010aba158c4848e6911d102363d5863d0e91018e47a8025004e018c477839305e1018e47a88f11d8e248c0048007000a018c04683918e962372046c009000e0014441808d121a38dc48686850ea22452046c35f0012001c002874b11ba0e640e183110e7e22fc5d782df05b63a7c0a48005000e002446e840111ca00643328271072221443f2866f122e1e943b3406380c63b1c032c74b1245018e0048007000a2374031888f190e15ec47e406391e20c4439f834f004a008c08e88bd16420d3c47a839911e20c4403280630046001c002802701b20be417d83bf03d20db41b5823b02ea0a5407f813b04be336c0464ed59d3a001400380090af62332734c353004a008c73448f59d8e248c3a988f49da716044474ed188261da2767c7311d6f3adc4804ecd8e622572763c009000e00147638ecb8e62247a764c5c30b0d3b1e0048007000a1c9c4668eb7805200940048007000a158475b4ec583e60c6c5cbcb970e7d3b0e1cc836a830f0f0c0c34bc38d6a2f0a760c6b50b461dd20a2c40d028a102275fc2af19621bca75ec7a70ed13aee10183e1060d3ae60cf895c9d6f150c4824eb384b21972756c3cb05ed3aae39f88cc9d4b05843f54ea1833e10da74fc1c3183b307439f4e9d990e241273dc2b503e639ec3064c1798e2305a74dc563111d39d63368016965311542278b289cdf140c2c64e5b82e6069233cc67907161d82676c1c50bdd3246344868700d92c2e1a68927819a0bb241ec06900ce1a9240fc63d09651ff623e847f161501061d783b100d900b6394872d0e562a843a183091372248c648844900821ff44ed8355005a2b2c6a78add0eca2e343b48755074629323fec04119221cac55087431d3e26e44918ab1043b328c3b481bb8eca0e841d184e900d90106648872d0e562a843a28041159606ec3328601043a276c3fe89db05b226e44918357039e07642b18a8f08d6118c03688cb087703142a0421d80822b2c3a281bb0cca18040dc8ae90e5a28cc16c872915aa0c241aa835313f224a453281f307120b6c41a8b2105ee0efc1e08a4d06e60dac0e0c2811d4106ee0208acb15d21cb4519872915aa1cac5508745061226e44db896f1246248410e8ae30382207c421885b113a22cc41e835506a627e453281f307120ad417d82f71cde249c10d86f3043e103c06c80e101c60efc1e38a4d037206ec35486b1007a060c654860119da3494584811904f21f04036843b017a232a41ec041159632443958aa113b61f6c72d41c180822b2c5748c910e562a8418481c113b620f453287fd8ffa396e53d84691d3d20f641e8e9e83832ebc467821d15c601045658ae9192211243968a330e522b543958aa10e8a0c244dc89b712de248c490835506a627e45328389056a20f416d82dd124e1d8454781b9038206ec05980b9149a164c3a6860115621f8456e84e90f8a1a2423e843f00da12d45c1c12f0b190876574872d14661ca456a872b15420c2410e8a7b08f61ff453287db06aa27e40f9860f113a20f42af8a8e907b0e2472d47fd8e56) (ReplayFast.packedGroup 6 0x316c4d84efb9362081c77d47bf8aba2652103c2070136027c3df85de9e0b051c205497d815e0b74066897c9e070e2416e495988c62562780c25d0dce1972103c9b9040e3baa10ec2af043938d633a82b30de52f5618a80b707122cec77f403f807e0cac5ea44f981a60bc2278c4f109f21bc2103ce350f3e26c43c882069dff0f2c5a44efd8992161a103c207137130161cf8c04840f027c04d807d00f601fc2ef82071dde265277dc573133909b613684089df31e443b44ef78cca1bb477ac76d06ea1022779c66717a53bc609b83709ddf16a44cc42e386ea0b8a744c1370b19318628a84530de23a242f646b7861a3232103cc61134a15842b58991131a1adc10389a08d6f18945b843d387a61adc3ba4eed8242047c05380fe9dcf15f44ce4c618ac2159c2b58991133a26346308c699a962682630cc611c69081e10385610ade15ac4c88975131a31a45eb897c98d322fc5d6809d0132150429f80c10892116c43185f10372070c4bc862f040208fa103c549013a026c04c807d00f601fc39f83090ac215bc2b5899112ea2634090811f019a03046e780ff06460c9c4c489790c5e081a630cc691dce3182634c73d18d23baa774c4b1020e12ca634c8bd16fa23145a188bf175a3bb44c4809f013602643d185df135a166c3578bb917761dd423b847b18d20f2c4c68449096217c40d68ee89ddb1e9c775c74b13693ba645e8b7d118a2d0c30485e9124a027c04d808f0f46177c4d686470b361abc5dc8bbb042e1dd42d2847f079a01e440d81f89dcf026c04c807d00f601fc39f83090ace267471a874b0ade26d44ba87a70242262406683231b9d3b9634384610cb614242234ee3859a1c72770c3ad122d3b7e1cf836a9c3b2c1c70e4edd84b61982767c2ef05d6055c7674edb85d63b661cd839d00d93b5e17782eb0c02180c0ab84e91d9f0a140364eb78f9622ba59cc65505062ce45c34eab84b21b7432e4e9d84b20dac153865c9d0f0dc42c286609d0b0d2c1a680469cdf0ad439f8b770de539ae09985889cab053409c4e378ed21d941d18b349c47245c1d887689b3715142fe82f09b2f14ac2ee4d8d93020034005800f11d535ee29587af0bcd0086010801f0be935be39f8b5b17fd34e673785889a4b25d4006800f0016223a691c30b05ed346e5a28a96843b0acc3f54005800a08720ddc0050375010600280409a2f00147354b8d800a2e32648c005192134560028e5499fb001474243f9800a0fe267dc0051b1932a60028d6e9937001468d4c59800a34e260bc0051a2d2fbe0028d24810700140414bed800a33ea5d5c0051a2902060028080806f001401b4085800a021201cc005007100ee002803a8d3f001434f4b87800a32a2415c00510552cf60028c9a966b00145d54b33800a2fb2593c005170d2c5e0028bee8eff00143bf4923800a2cca036c00500d9246e0028b34922f001458b4911800a2cf2486c56513290f5618683d4921313a4237490189c2132a47bc27d05a523c60a8813891df09d412e48e9978a1e4c46583a90eda13cc44d48e58ae6241242fc153086921361888d7a89e713cc002868510be23344318b1707621a34332876911ca23e4477884d0e7d2146482857311a1213600288bd164223146388685110a19fc00b885f119a218c58b83b1027e1a34332802b10ae21343b488e50f2223e4468873311d6214474b86f31afe144415782b30fba23a474348df856a388c44744f3800a218c58b83b110be233433286850d1a19fc00b876911ca23e447788cb09e623ac39f88df0d5e1cdc44648ef86120cbc17680c9111d237e00288cb0cca1a143468863162e0ec43b488e511f222f45be88de89e7001446586650d0a1a344318b1707621da4472808101060bd41fe875309e621ca472c79311c92146002885f119a1a144428863162e199442883170e7e22fc5d683b10ed21e4446885ef03720bc40648ed290a319fc00b84011196214447748e9800a0c5c39f88c518e204fc01b80350056213474b86f3184a0acc4418d2301b6223c1a480c90239217e0028863162e0ec442f878d0ed1217e002872d11d6218c58b83b10cfe1a2c34686850cca020404188cb11ca0ff447c83cb10be0bb40a78b9b11dd217e00283b1002e00ec01a8085069a0d2c447888303c20ad417880cf08e61da43cf88d10a6212ac71188bb182e217a472c3b11196239446687a10ed12396431828f11d2239446848e9917e2eb447488ef8ea621ca474c3b111d20d0c0f082f1029e1da420d8b9a91d3221462c87f291cb1cfc2b983091a422412147c005051d237e00288630ea621cc1cf889b0d0a1a3458b88df0eea166c432812f06e2195c2c548df800a0e7c01c8037077e0f2c5cd88eb029e0c1c178833503c1226e3a888c88b4b16941e7877490a3001446580810106218c35786ad111a232458b873707fa13ce5cd812f10c9112e3c8876485630e243b042ad88aa113c593428d83e20a34306428f8f4e34e20c4c6d91d650616279851680cb0ddc6464063889617c2014c50b0cb5009e44d86f4800b009c48d872d0009009e00287391d6d009619a82ee80330a3c00c4023835a0b6a00cc28b0811002609a8588800f0e7c17840058012001c002801900462334478806311ee0f2c7678922804723c403188f70796366a00cc01910a223bc1848cfc8033)) (q (ReplayFast.packedGroup 6 0x3b3a76cc561154136f618b873e9127017c76c484f81920d1417647f78fee2022411c05f122e197227bc05f001e36f2135c17f1125059e18681f3038617c4448889916d22c84411883f0c1a183c17b82fb051a086c16d82df09ee059c135840302921fa442747bf8b3617043df8ae8985f1dd4617860c8f7f1abc3df8bb89e630f2c3ba4f2f95623cb63a58aae9e572b843a58ae29e5317bc5524f2780be002c00784f29e4b198432d82a104b93c8e02f800d0016003c4394f218f0a196a78fc3c11e3b0c5c6364f1b853e0972711c05f1c461d9278cc05f0f42316278bc74b142932de1a88cb6898b0054262825e9e2b017c260806d02521622789c1cf1a3103e600980f898d705d46354f1182a60682787c17f1df53c3609783709e17094c32e4f098ea2283a783c641186d3c160228eec9dff0c744fd4efb82ee1622775c1f303ea071a773c38b05661022772c8c70fa622fc467838d1e0a1d8275fc7dd1d7e1fa275dc19f0bc93ade02284aa85fb0f4417e4e5582ea02ac72a4e8d8dba39de3a58a169c1f09cc1674de980be175c0ce882b0e41369610082409ac7141c2464d5585020daa68bc05f09921304097813700da2ce40414d1388a633ee23d8bd298ff0c2c6064c779482070c4f04c73948e19b45204c6b815604e2634c05f0016345a632c4fb09be14c262ec3b70b0d2d260ab83bc96772cec5a44c5b80be0034007800b11b9315624b8c4b895e12c42728472988f01141224c37808a090a61ac2a5040d30ce2ba89c8840f017c1034c2d8cce3a32615c3151dfd1b8e02f814f00d91b86370808b0dc50ab600f82ac8ffb00cc3fe44b7896e3b9260cc3271d3d243e4878d6280cb0c7c0324c15863e35525fcc69118d52ed62858d1296e30ce475d402d8e4e00b24d8c5011e1123be0d988ee934302ac73b44fd895e13f4259499d80be0034005800f1119263602f800d0016003c47c448d80be2ed2103c00d19f501866d28a8c80bf081c4ce805f134212344c680610c6e2fe44d84061840e267403089b1091a263402f89a116e23192030c207133a017c4d0848d00c226325fccc65091a263402f8c68967b0f4417b406198e601824c4c01103aa2cf2246c989091a26c25d9c38916db0c2c16d4b6b879607cc69149b986ea21324dac7a10ec926b6494836a934b00440684995819a26461a482ee9313081c773498183b625f61a182ea87ab0f2c691405f80be26e439383d492f306cc0f04975976612aa492c25b0cb9243644b8be287ab0f544d848e38022035a361c349019a230a1eac05f1372081c62e409f8cda0f5204ec72712a9026e73285ec8133116c29f407f835a17ba03eceb70d85017e04f89b1040e267402f8c4680f70e643b6405f921a22f459088bf175e01fc03e807b11c6373c04f89b100be2624103899d013602642b98567132226546168c2b130202741a78e0f12f1027604e809b0132047c09080d912fa312c17c490d80fe01f403d88e31b9e027c4d88207133a15cc39f8567132230ac4ca48e3813e26c402f898911c62644103899d013602642c08c5491c7027c77d4853975a17b204fc09f131a1236103899d0e56243204fc09f1322017c4c48729134a12344d6874b0d5e26d43d08c150e5a260439589a5040e26744ca8c770b3a30cc3dfcc2f0ee912363958c7e813f081c4ce809f134a214c4c6848d0f7d214e10385711339027e02f898900fa01ec03f809f0e9626d45b68dcf11c60c2419e835106a626044bc897503e6070c42948e380be26243a589b50f42027404d843907323062429cc3516d6183204fc05f1312081c4ce809f013a1aa435789ad0f5630dc391459f866e0baa02fc207133a214c4d885670b3e017a429c72d00bd167e39c8994811f0cb439f405f840e2674492808f11c626041e5805f12f20c4c4298b23134a1ca44d8873f118a22f44638c7116fa2c843e98bf90eea3ab44d6859f0b4207bc15a8c251afe1fa40a28c218ce21f72591c313135307cc3068985914a2124756485390a626943948981040e3bac02f897906260f2c200877113621cfc46387d3130a26b43dc82b5174610224c2c98100be25e41898eeb00fa01ec03f89851b9e070c74f8de9109926163a98751130a26a41cf88638cfe1db2429c9811dd6017c4bc831307961abc0f989ad18421e7459189b080c3264439587be80bf027c04e8c5b135a3c1c354805f136218fc391879d1dd5017e103899d0ace260462d89ad1e0e1aa418b873f117a2c8445f8baf132a1cd44d286b913523bac03d807d00fe26044cc83cb0ee210041fe867f0cb61974264805f0ea60be44c280d904b62e6c4318dcf015a214c1b6405f80f6017c030801104b604e2030c07d00c2218c09b825c9e1311142484f0798b626b44c08f0713620c5c3ea8bf993020c5c1e5807d0ee201ec20083fd00fe1d2c3ba87510ea626d42cd89a9130a266433f85870b12132409b886304b63b7c32e836b1b9e1b141ba89a50e7e213446281b916862fe40db4f0798b626b43a889a90e9626d43ce8c758cfe1d9262dc9810796081c4ce809f0132316c78389b10e561ca44ca89a50b3a1dd446c889f0aca2eec4c6847718e93c1e37583cb040e267420087710e7a0c5c39f87b9117a231c5be87d30e961dd44da87650ed219941ba8e970ba2102a62dc207133a1abc4d287290e6a) (q (ReplayFast.packedGroup 6 0x40427adc34b1eb540468088a78a0270d2c175500d9fae18543948d3906ca1db40978369044e0d7c00a80110892161c25c84c708de01b439584a70c861504068c0d103a21cb47f08c2f959225ac4d98ad313ee28c40b38a148f7f07cc617441795d22a7c2ce8abc85ab26dc4b789f915962b5450b809f146503460458089050e0b5420b841d07b233c477680d08c2b3f5c11380150f7e18dc2fd846d0c2a01a42dd85ab20191f6e3ed8aa0a01b18dc31c80492019404654f856515791f6e3ed8a7a9fff1cb410981b68f7f3f5c113801508e60edc238806900d61394253849d0c5a190c3df8ffea01f1d4456147bf8b5616ec76e83bf201a079c5e5872d1fc22b8456989f7146207cc3df500d80223f9404580890e5a0ff45cf8cf106a6035c08e500b836e0c041094eb59d6a2a827f0c74b0e9a2b727ebc22701123f842fd8fd71a7211a4235836906ca04bc0db806d0c2e08347df8287058e19327ebcff31fad401e54f8a8d200b158c4ec4fd79fc2089c7f7861509463f5c5754fff9dba1b8428646159fde17ec113801508da18642708edd0b161b841b48615036d3fbe2fd808b002a1ce42c385890e6a12e41b4846d036e18ec1094fe1844e34e4802858509f63f847ebc5dd0bbe107c7eb4fe1844e34e41b48365200a005425c846f025e01b480384c70eda3fbc7f086469fdf18bc7f78fff15c22b9456d8ac9142a27dc3338c18a01327cc5628adf18322842803c08b01121cd439c864707fa072c1638286a00b34e41b2876d044e3b742c390038b7616ac800cfed1fff1d2c6e64ffd95e22b1a6e6cabf1b9a2b9a7f7c1d11fdd3fee56c8ff98ea22b9a7fac3b71fe93fde3b6876507321ee27fac5871fe716ec2d58aea9fe30bac178834901a53fbe30b81b69fdb2ba47f5c75115b53fa65478fe78ea22a1a5ffca9515362ffc54c42278e4e089a7f2cfe51fce271c2b48a809fcf15742b189cc9fcb2a4c6198a7c9fc73f8c25c8f4e9fc7162c1b2876c844f3f8c2fd8fe51a7211a4235836906ca04bc397864d036e01b411382869fcb3f8c2fd85c107da022c3978fe50c76084c0db83690b113f9600a846d09c2161a30cc5fb002a11b427084e50b1614341b484930c3206da7f1cfe306ca34e27f1c5c10e5e191c3228c5d1a7211941b4812f00da3f860e58287044e06da7eecfdd14253f7e5708a6315b62b241918d6e9fbb27ec5088a0f14162bcc6b74fdb95b23f663a68ae49faf16241b2876d0e821eca7eac3a300d93f4e2d781710bbd3f460418081010a36ec39a8fcf8ad6247a7e6c12f02ae0dc259bcb3705ed3f2e097872b0b1216a42df800b1cfa36ec0058573120a150406585811a493f267c38fc78e96316a7e2c06d09822eaa7e1c65d0d0220ac786c8931e193f060bd817506e53efe15183fc9f7b05d405580fe9f7701a403583ba9f731ebc75d4fb78ae62afa7dac633177d1aee2b98561157e16a455041f183e21aec3064f87801a3e1a730c7af1cc13ece27285e69f630b041f084369f5f0b3431582429f5b34e4645858c9f572b9c1888fa986ea397a7d3cd390b1a322c2a24fa58d921b2c6344fa38e421c6c14a82730c6a0b3a70ecbab105638727d0c459095a3e7e26f84469edf01b41d28f6e9b4b07346d24f9d8a5617927cdc1d705e5355e1968d569f3303b40564f9798de199c7454f9584060c1a7c9c2c104753e461c4840a9f133e147c44f8f87b20db27c6c52f0bcd3e2e593876e9eaf1d947ab82669f1305fc28582a71f0f002c00788ca9f0b142c0bf82a700193e0e391871b04fe0b3a408c8110fc13e060aa81a09eff003c005800d123d0b4e121824104f60b4a7bec06d1ef711ac29f4f7980d2054c29785de9eef09ec1684f758912156a7b9c04902393c562d78f149ee3067c08d4f6f81920bb27b6c51f0bbd3dae045808900da04ec2638f6905aa1a741434f698e2a1c1c14343a5874e0e940364f6789d201b27b2c5890b0e04bc260806c9ec70e844344f619ec2270c18b89be9ec30cbc18e8a1a9d07179c74185dc9ebf1d5451e4f5d839e180a7adc1cd05d53d663b487651eaf1a540204f55808e12aa12bc2570019083610681ff0c993d4e5c6876c9ea30e5c1ca806c9e9f1db47a6c3a31e970e840364f498ed21d941d18b8c9e8f1e3c71b4f4585d630fc17842718f4638da136c27104d93b2e1378eca9e8704ec036817707423d06127836a9e7f0c241778d2e9dc303042a0405f80be3b8259cc05f16713a1602f8e849d9f017c7674edb80be3b6a71bc05f1c6d3b5e02f8ed6851f017c147400580be00120ddc05f0375010602f8040971b017c5c64c9180be324268ac05f1a2933f602f8cfc87f3017c1fc4ca380be328a654c05f1951326e02f8c9a98b3017c62c4c1780be305a5f7c05f17dd2eae02f8baa801b017c006400b80be002a007c05f001d1a7e02f869e970f017c5c3482b80be20aa644c05f19112cd602f8b349ab7017c6ad4b3380be2cca593c05f164d2c5e02f8b168eff017c3bf492380be248a023c05f008d010e02f804280db017c036491b80be246a48bc05f122d244602f89109e7b0b6c16f85f10292136c3f04f3b838a17bc13882da8c3f18a4367848b0c3d30a619f8c289e7319fc32f4f3785de073401b4f3582aa249a6ddc05f001e36ea647c05f0b82170c6474f3380be076c747860309d2) (ReplayFast.packedGroup 6 0x105685084151a21435e524874f15c9435657390950e7d434e2d58260a1a329dc54e856d13ad433e53d90cd8afa2afa865caeb0b56003c00590c99efe431e2b08904a18b247c46690c38ad622ea5f9d07917e542c68588a8ea1831384221846ca17f29243a98ae69a37288468d89e8a17b0e9417850a1a14241b285dd07914a142e652590b78ea62ba285ac753147542ce5468a9f0abe29e2858ca7b0abe2a82857cc8b0b0d42863c390a0a15b29f4533856d138d42ae48288d10aba247a854c5ad15d5429e49a8a4ca14b1d4452e50a3951e276c2bd8ae6a1431ccc2c4858702ee322c04583f4a13f03447d68137213a0d943b690330f0e161a84ecc8b0886021284dcaa114f615ac5735099821e150284bc57d15cd31de63b89fca12b28cc1888a16a12733ec56a5091a1163eb2847ca6f152a15b44e7508d86920bb2296c4a309ca14b2845d0290a8142260058016a10f15c45495085920a420e46690818ac23dfa83fc1f3165541f65808a2f06162982580caf3160141ee2b98ae6a0f315842bb8a68929b1634007800b129a11ca83bc4130bcd41d6478876ca0e72a842b08ae6a0e30544635506da0da41be3a98751148941b6526875515b941ae5739055142d106620d8418a05302a48144d119a22292c3aa8ada883310642f35069951a15cc55e5067951a41962b08a9ea0c729cc2bb8a8688eb128c2728474a0c315cc559505f8ac22a1a7e9c49d088211c2068c0d11e1e003481a8fd2a0bb29641c48a0aa0b70e24646505983a20a1a7e9cfd301a23c3c00683ef1f5a0d943b690329fa703447878fd30019415e53c856b153d41565658add15c628cc1888d6ea0a72afc825c58113b5409653d8ff58ad62a82334c66920962b227e9d035010e3f4c00890251f593f4e06880151fa63fd42fd904120a2003409a817f0b16322c260825b08da197431286330dcd4146151904384aa06da820c3ef07e200327facfd301a200542248473076e11c4034806b1dba129c2c3817f001a123412a83ef20863fd43219040a0972b6c3338ae09feb05fc00683e907de0f6c12a848d0b363b7400883bf208e2f2c06b81b70372079c1178641209603fc08e8fe920923fd4826904f953a158c4eb504d9ec21cfa7fac8bf117a2eb45be85f11fea1dd2825c5a90b1a1ee41b2876ea093411457350479dba40ca822cacb15ba29945718a33062e35ba682cae91a0a40aa821c2550c5e41060db81e7179640ca81fc75115ad40ce7f08feca05f27a40478a52a05727e40478a649fa7034481784a3093a40cc2fd86372056322c81a800d1fa605fc81a800d02f6156c575503d99ee40ee3a98a4aa06f292451c857b138140d6153829f0cb940ae815903702fe40d281cc5ad0b7a2baa81bc58b025240d6006848d053e06da819c01508e60edc034902aa0631ebc39046bb8d762a3a817c01508da01a4270902ba05640b60bf81770b1540ae00881390b19409e813893519dd40a60a78138a04f24d4525426195f229dc54e85651575034613080d10112004469c90258272053c2a05023941a28145078cf5140118660db873304250986068808b0112005430c85fb04c212e427d85031c0a408c1ff83fb0e722bac2ee841f0bbd408e3988aeb0ef61772810d01f0ac228ec3aa8a98a03f292480ec75515b1406e08e811f02a6035a7ddcae515c22b6c4fb8a3115a626263558ec484c318642fd80d10116022400a801116260ffc1fd8fbb1c0a0cf4034806b0272162c2dd85ab0a16196c13081b705fe26d403486370c720124008898905d6035c08e8935146e28ec2b689c09f770344044808b16260ffc7f98fbaa0232c9c3b6500b874a400e19982ea9f77022400a80110e72162c09c8069029a400a4c4cfbb0826047c4c4500388da128c2ef8aeaa003362455e461981a2022c0448015002211cc1db806902723f8c1ff872d01a202241db8011002a11cc03481390c3110563b684150ec93f8e2e0858a8c333fcc2c540d18116034469c83690c3217ec31a86212015186606880150c3218f423784e11626161c2dd85ab1dba34e41b2876d0c7a4042681c5f11a06283c0e189f095e3159455f46198c3234e41b2876d15e2140c76e80d11fc6400a7f5c74b1fd53dae1a2892695e3034430c8d3906ca1db47f1812f06d2005400885870972140426384fb08de01b4314864115e217743d78f6b03a2089c7f08fea95e31db41af844920021db42a08af107b21cea578cdcd1ffe4034699895115e21cfc45f8bad0be2070c80cc74b13ed403606689549a0b2d6c6825001811200442ad85410e7203dc0668c2f0e96089a7facac30d722b027f1cd39025e022400a85c1162612e427d846f094e19043988fe31fdf1e5c2ee4fe387da01b41ef81a50a8230fc7768de103a23b6a30cc0d1002a186431e863108e118667f980d11fea403400a863308da138476e84e51fc63fbc30c86ff0bba400280bcae7202b3edc547500d8c6617043698fef0c313ffe3a88ad89983231c3e98751035229745078cc113a53f5e54f866b8ace2af2113c22715d1185616787b50e410c060db83010e75089e57389f9159619ac60c8a1681a3022c7eb8d3906d21ca406885fb0c723ffa068cfd70c2a1ca469c83650eda04bc1b4822706be0044224900d0b76140c2d58edd2022129c32184650a82034403650119fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b48ad8614a2d704a4099910ba2b601b2813ce0f2122458c314849d204e45ac6f383b70a82442c2df873aa21716240a78c6b2215459e1db865aa04f383c848916322c211942a0873922d6459c37f91750b5e409a8bad143204f4564813517399ee292a8b3c44922ba16bc8b389351492290463b8d3322e31cfc8b7cb5b0be145ae84891631c1e45842a09165098e11948b586cb22db40f47c3516b8cba459c12b9169049a0df462d516980da09740628082a2cf033c063806d1b2240f446551658b0e452c2c651639c3e192c362865aa2c311cc1db806900d6161c8afc58d1a0e454e0088f2486fb002c27b8f231b76373c442837d1af9383e84886c7013e2c548a984a31c1e1e643c58e570e42170c162865d001a0972707d1530c82128c84886c70cb6197426083b70a8245743bc8721052a383a8aec58921de1b8c054915b9b2202028aac88d11f2220c43988cd11d60c5c8aa515997ae25528abd02905e145561e08dd0a2a745048a8c5ad0b7a09828a7c6bb15cd45367d68541229705e48145149815215024e4c9c90ad627128a3c75314914246848906ca28b1ce46e64af397ae1aea2bacabb13ae15d4545494195e641f44fd416f824225040b7811ca287128c2ee51419c3e161a89fca4b078a298a897c1c31429424689784a31fde1cc4848513d858a1c8289dc5c10b861e1289cc00b02713fbe2d68feea12344dc2e1909115d544de89a8c5c9c73292c57289f71462298c18d83c11c7144d62c390ef0112322a899c3fb191d44c65438573156d44be3978e1f08de192c03484e50b1a2c4c76485870272002c36a82c3225b1de4390512ba2561abc3568acca2572b3c35c8ad6a25316ac28651278c6218f42375125853e0a6414351238abe2a72890ca870af6274a88fc5bb04c1321e1f48c86a23b289c1888a0aa23715cc4f65097a12e2afa88ccacb15c6317c57451178c6a190423751158e6e191a889c661098e1d2c7c3511188d23f7e3988260965b170436d8b2c9d8f3dfc7638e7c90a719a47ef873f0e9a22fc4298ac2a21f40d4129865d0cc2443626386e6a217156c39d50b58ac242d2884d0f1217e441e2b090b51541441639c8a3aa2071d3c52451018636374287fc7a1166543f65458a770ae22aea87dc73504c12f9e0418be6a1f30bc4175833701a543de5458a9d0abe29da811d023142143d61d282eaa1e706dc04150f1947243b63a98a8ea1c715ec2b089c8a1431e4c5994ebb8f363aea827d04f151533961288ce500190df61c1837d13fd420e05680809c7328c45698ae51ba227da703c3a505d92ed63d58e5695db06e42f84785991e105600783fb801a43c2068ca8d153e1584572409f81a210541fd809f0bf640d457684631e1e11a42358785176a436c04288bb21c218c4311852f0dce1974129806d0e823f2c2e58c3b9c7215025dac785206a2d3c7b28589010a094c1b2865d050e1c0c30986e68f0b1e1c3c24b0789c21982576c415013e40d41fd80d115da2ed40bf90db1876119c31b845d160e436261dcbb502fe0fec20a809f206a436c57680d12182196c285800f117630ec8704bb5882a027c81a85fb07f6034477e8b4f0b0e3bec4828085006e00ec2608e051b76156c8504aed8f0e0fec1f88415013e40d42fd80d11dfa2d3c2c38905010a13043988e052105237e44982f0813f0fec703809f15da3c3c1fd8bb521da436c20a80d111be116c743c39111952c1e86d80850e720ff47e5806d04a60e5474348df9c3e16341b48660813f2bb478783fb176a43b486d835f082a034422483ed07be1e043c485bd0b8216b46c6898d160e196c70f872f133a1d94442802b10ae39f41df8c5b21e6233431e8643002e220c336809f0bda373c44c8bd70fa6237a16ac2d515c540b62b789da976b3c3c1fd841501a23bf45a78f650b12161c12983651c3e1db42518bb50cba00ec01b855b010602143168dbb12ba177c2ee841f0dfe1eca5dac41507f61e167b282530f0a1972576c3fb082a03441db902d1d12161c576865b0f12142c0078471120a02143168dbb21b216a42b98e7c8c5b18f431686e695db0a9c583808287f70fec576846301a211a47878415206a43bc5da800b1176438c1ff872d21c3002c87050e395da3c3c20a83fb206a0344231846921de2ed400588bb0b7a16b448f85651cf930ee3188c3a95db10541fd903501a22bb40bf8bb5001e253431b817f0016003c5f383ff0e7243625f3c00b1b7616f48654aed882a0fec81a80d11dfa253424e86371df62bb401b855b21b12bb6483800a929b4304871846c88333bf448285fb0b0e162426090c102723814251814d119a177c57643fba1da034420a894d1e1e43bc1fd800b211634e21fdd0ed01a210544a68f0f21ea0ffc1fd90f7094e128c22d8739010a00dc5f68f7f08321cb46dd856f17ce223a87bce1f0b1a04e40338f24a1eb034420a894d1e1e1e1c87750f3801e43c6005895ca1df422c2c450eda06a1052875c7ad20ed43a616e89fca1cf1f3450b50e595ce427e3a58ae4929b0edc816909f129a2ed42c3494d876e2532871c06b1e49427e153865a882b427c20a4e078eda0d941d083a31c0e01b2870c085119a15ac2be8f7f0b5239f286fc89b1195214642888cca1bb2d3c84e8586a1b7002c2818e88a187430c48f50d9919a2414850c561123d) (ReplayFast.packedGroup 6 0x46d61e58a34a3671d3c57451b182ea162a8d7c5bf04c146b600590e1117546ae3a9874b149546a638085e2a34f10648d2ccf7217146862d7858b02da178a8a9d1530b11465e705806c968f131c5a3518d857a0a1a8c0c257215d00a62638028a2ff285c1918a649b33366452f5169866a0baa8b0c3110f993476860846d129a196c330918b00d2004468e80890dcd441e85f90f1220e41c62d49070a2bb033c2a050718b1241c42ad51538b521cea888ccff0b0d43ce87485af231a1622874c4c70b56161a857c65d186a43cc373441982f210642258731215d438e2c4858d0b82322a857c261209f11a45754cbba09e438c65d5027825201b220cc4190b8605e47dd90270e5e021c04485fb1d921624270816d026645ac04086590e621ddc30c863b0a5e178c13050278b8602248574fbb8b860224764858909c2322c363916a883310647dd85ad21dd4086005812d230e01b27ddc179222210625b9cf230e9e316a476cb7311d922de0a888b69bbf11ec4628b43180510665ae85ad02f21cc43978587218218ec319873308323eec810874f1471217e0ab885e88332c5459684670b1210643bb917d0cba0974036918722710976033812d01060972628ca4913ea2b4456f8a611d3228ba20ccb150e62027c3c586dd0016003420c4be798a2161a596d0c1129a462c00648118b822f9a3d8c811038d05e63d88ddf02f202246f38c8b0982387c3b68b2709461d9459687b90b5e3a4c2c44b2d8f6205e46f383b70a821d940448c8b0982170c3bb915c82f31ec46ef916922c22cb48a9876d21de0dd42d58541015e45940ab84c11c3e01b402084a704fa0a0413b81790c8e208c61a823b061242fc873873f117e1d4c5d790e882f31ec48a9876d22d24584877854122ca130402085ab06ea05e4813800b001a373c6dd84f71afa22128a9d16908e60edc034806b0b1a454c09c5161a2d21ec46ef917f0c8a4584232876521de40443bc87b8814f029c01b517fa2d2315c8c090ef0e6a1cbc2e551698f6244dc83687790ec9457e3a88a2aa12316bc8bf4d1d8272095c285858a8f631ec468e85af228216242518e929a3b377c84887b1165a027c68e85ab0b52457c3228647094e128c7e4844923160edc7e4918b098243942a09169054a0a6c8cb873f061208ec8d0806d0396020c05391a3860e1cea8d0c15302ae179c21787b2a2d3462c260917d0cba09348b4518b8cb60a84330515fa1221ec45968d1d0b56377c8c081790c9e1194813800b001a3a1a813c6d922fa197412691690a8134762c390ef076d31ce1888329137d31763a98a40965b16b48a085870b12128c1db85df02da43ba3d8d0911bbe31cc0bc864518ba2cb48af87b10112021c2df86e71a3a2fb481385409a3b11946c8806d231615023d8cddf212231cc0bc8c5d165a1ec467f8ccd0b951ec66ef909118e605e43228c5d165a43943d88d1ca33f3a34357919d8ea6291a746c753148534760bc915f08ca027c22485410b763f2468e8e8ca337072c11d4d1d8e72019c126865d054a464404180c11a3a1cfc8cbc8bf175a40f488c4f01849a465c0414e8d80da032c0678157018a054c0578f010e723a32780c00d1e013a36041917d0536346421a81b91ec2413445f8baf05be3a3450a515f88e60edc034806b22bd2cb659690d6a33300344ae4b2d9bbe424463981790c8a12742518b2d0e6231742e18aeb08ca15048c5806d12aa3b844ae8257039600348cbc1fd036d464e5139193141546565168a1123270c4416e4c5f8016317a8c5c0cb12a9460e8be808298bf316c006888518be005a62ecddf212231cc0bc91830c8a3174232918aa323072c0db518f823204741a781a4a31b021c373916aa317161c263854121de45748c4c0870dcd461e36e824d0cb946160998080a30742442c4858718e605e46ef86450e62317423284a70a8243bc8ae86e3015205b40ba86590102072c0db8229023e25520bcc62f18ae387c23791410cb6163403486d902f244e2639d0911bbe193c32391810e6a119422491830e5e31cc2a080c7019e184c5f68d9100d931ce85c8935217e29044f08c7713fa31cc2fa83271219460e8488ddf0c9e191c8c084650a82184c8ae518198ae11cc1db806b0cc2379c12b8f24a2ff162c2ef816d0271424689a9090a2ef075c1755171a0fa3f7268ec3091a3a3d841608436a12342441db85871fda1d2c8a75091a1220edc81c8586a26b453489a51678a0a322a885c5af0b560032848d1351f5a15042e19028a0b30edc85485869bbf45dc84891631bbe31d458b876d0dfe459c23285410082055c1d982771045409e06089549c1f28d41e58a189bbf409c70790910892377c6f384c1076e387c88b910b0e0619648bf917120b215028bfc1971af5416606780c7074a01b482c8080a21742446ef8de70982445c1db8e0f089245ac2c485410b5e45c406780c7221545c649a8a491482278463b89fd22db0c9c8b84ddfa2ee377a818ccf715d1377e70790911bbe1b2c364916c9bbf42448b186290946409c707916708ca19742a09165098e45f48b4824d04e609d40058f87133a3c8c8188883119a24d48058bd711d6347c6ef517d84ae19728bdc17d015945e6128866092cb25943905027a04e45de88b864109c211c48bad1650a81456e6f384c1010e45ac2c4817d0b5e)) (q (ReplayFast.packedGroup 6 0x3a6c482447188da05e40c4872f18ae027c238861709c216141b6837304ee01b40ab8fc902fa420a30bce891d0d11c60bc8625169e3412236c46d02f211c431491411c3e379c173862b1d12185c237806b03ce3f442dd90d2a08f2b645618a0f13e228ac0e1884c8c2f112446688ad110a220c0e1916c88e311b40bc809f08e23eb409a81370e5e437c30b862f228243ec10085ab001a3f4412a822d23a1185e7d6812f0c9e1194036824f06d60a0430b888e9fe716b42de8083227511c6236817905ce11cc23883b700d618bc7448de70b0e079c39790df1fe63f463da820b00193d063a888ca88db05e42368fad08d604bc036872f20663b4e1d0876c911f093c0db446d8c4a189c02481790e6e18842fd82e708da43040348e890b1a161c06b872f0e6a185c81987650eda3fdc3d385d906ce0d6409081b7111e24142b1891e9af344bc4fb4cdf845a0aa2653c66d1af222fa514ca5b079628a247cc25b06e513e64498ca711bd0b9e27c8541018e3b4c0bc82e711f22f2c04f8cdf22821c9c3958bed05ce05e427c8bcb11f2027c2a08cdf1c3e1c9c8234cdf818e033c3938cde9da713e41738541018e033c04f872717ae05e447c8bcb19be387c23791411bce13942d58e87001a09541b583932121337e232889300da3d0474348f98bf611ac3a28eda8c2b0e4c7b542e782f213e404f8bd70a82033c06382e70c2a11942bf4615912601b41b5824f119a3b4c46842e789f2150406380cf17ae05e45e5809f0c2a0b9c47c86291c3e11bc8a08de7237a139466f8e671199337e2d591df001a1c541628e8291f3027c0bc84f917960b9c2a08615018e23e470f864f2282379c2d58cdf1a0b3f4445d4cdf839a08043da48f985ce150406380cf17ae1194449806d06d6093c39a88cd111e15bc48f42e78a8218540638bd711f2337c70f864b008645046f391bd0b5643140e6800d04aa07f4161836b05ce08ea66fc54111f2033c25184651fde224c036836b04a640ca47cc615018e033c3228465112601b41b58253049e3a1c2d690dc8c2b031c067846b112601b41b58253049e23743a688c889f305e404f909d0c2a13e2428cac90e9a2b0a30ace8917961c9c8238e8689f3214466f861508e22144239806b00d205e45e5809f213a3a248e9908521b223e41c9836b09f2020c12f44f987260dac74481b309f123e6317862908920b5c3d98d05228616ac8ef88831192221400b8c2d11f1477e006820b04aa474630982a8a1b346f482c508582f2027c84e91d3237a3a2462b8edd03124212428c1791796027c84e8e8921b2214476e91d1206544c68988ad8a3bb00343da8d19052e1c828ecc00d04121ed28e8d0d916b946864668083010a0204743873107f5436630a8179179611d404f909d1d1246f48d08fef21b240ca682cd0515cd436676e90d8a34305e404f909d23a618545e58fd308ea3a2432391d11d0e3b740e686e1225246828e9c1350b5e162a8d0c7b503fa3f22870ca852087158454b4d818ac22a5230ac179013e427430a86310c463a245e5872723b118562fd8179013e42747448bcb0c2a1894236806909ca13e43978cdf0bf636043d9862502f23a242ee91a10b56185c3da88bb010643823dad043001918562fd8179013e42747448bcb23a618cc31a846d00d201ac27284f923be478c8f28aeb0b0e16ec30a86e91a32020a30ac7b51f46185439091dd010547967448edd120a22ec2b888d0a3c705e404f909d23a63a242fd863323be46f42c385ab0b5e43148f0c00d04aa06dc104873aa3bf18cc23684e50e623fbc57544f9872639e427c51dd852e06da8edc6c71f89474e0bc8bcb013e427474491d323b340cc8ebcedd010a475632d918b0dcd474e0bc873115d6027c84e91d18b5a161a8e7ca8d0aee29e284ec4e1076e224c2fd836b06da237c09b86e304a6093c84e51cd8aba2a5a8e5cad315c227dc5318a3123931abc5914e999d322ba2848c7411d0505e68488179238f1d043b251c58d5e1842848d091234946c64ee8c3113f5469e8b28fad1916441e0449028989b462c5a38c4c9d33293456a8ae313f2299474c8a32a1231c9c0bc5087957a2a7c2b489d89f5728fc51c855d1475336666c8a69210e29f27b9c2f105d60d340694e438e72250267cd1c31471326639f832d075531462b08a52965b07cc64c494d8e66314220ccebb19750eae72189e882f310648368419217e33e462b81790c4e188420c91a70eca1db4883894d0f7240441d483ab075a108c270846b1e4a2cb449a80112362035c7b99036929b1db41ba87650f4e253423580411f561cdc68ecd33233a1cfc46387d30ea634744f04fab942e3eac39b8a32929b315c860846d129a2cb403484e50022424268eca3514320f2c6ab4cf982f210648d387650eda441c67c86351a3a11ac85f87650eda2c9c3dc8b47092241c48128753146e15ac51d4cf98eca1db488385fb0c9a1bfc67c865d218209dc6428c9aa20f127423484670c662c9c88387b8a387158451d51c18e2e10da733c9c91cce15bc5344147828e103a8dfc5731569430e00590c2a37b16a42c3497d874a25f28ddd0c10b0d448e8918a8aa373128c24e85a90bbe156c0ce8c6b0b1126265718ae715ba2b544fc8989146546de547857714f5389e7138a52815702ac01b4d9d9b3a29328d8c17d2361) (q (ReplayFast.packedGroup 6 0x176430982a9046a08dc2bd812113912c0650181c313cd2bfe3b6845f1e9529b60bc84430a5a1884238845908be09c487e901510a71d44831447182f2110c2c6812f08e214b2230c46108e114b60bc88530b7a16b4536852d20b2116c39786448a5b05e4221858d025e214c2de85ad1bce1704007852d0e5e2bac53686d508b6117c325806d057644b2536c45d04c1092e1ca824b231928a651783cb14c123462b9857714d922b657f83170636278a434c56b14a5214e0bc84430c4240ca408c24b06d518b62b08a8e8c43379c5a3918b001d0e461608c9a82f30e448e383910e4e05e481946179532158c4e9446d8e4e40ca173c47b0d522f4a0bcc39102f211b41738b4f0b0e16247b2813506ce0a0439384e1224e131c0bc86171fa2460230bc4e1224e131c04186170cb90b9e1c891c708da05e4514862d013e05e417384e10b0a18841db462d813e05e41c882e70c6e28a486084e10b0a18867a88c851d4d11b60bc809f0eda11b44348f648c2f1b9c31686231c3d11b61c88727013e05e46708616872318840bc809f10a60e4451484e11e9a337c65385ad121a46821c8c46d0722027c0bc862110a6337c5a388111d12475432d85ad0efa1dbc8d04811813e05e458088528723027c0bc862110a6337c4688811222e1384744858d06ce197c36386ff11961d941c8481191a2027c0bc862110a6337c408846d05ce192c25188ac99bf3b742c288f8915b112451484e11e9a337c363890d0cba22b4129839700d9337e514858506e6094c12c865900da0e5c0ab88ad22b6436a468c62102f2027c67088530c4205e404f876d0c2e1b1c580865a9023214c310846d02f2027c5a388110c6a18ec4688a2909c23d348a88ca79452161447c837304a6096403681571d0e45ec86d48d1a2a22fb2408c5fb10a618840bc809f11a22e2c4088633194e096c64181b6994f454430bcb010c2d204631088d1168e17ec429846d02f2027c326846910222fb68ea8b018b0a0db2468c8530c4205e404f88d10c6628a427090c1145216141b98253190a01b2514c58d06ce1982468c5fb10a618842368179013e1934251846908ce3d345a3881123aa161447c8b4706e6094c12c806d072e3f2c0aa81570f66179c5f6917b0b9520462e1890d11a22042486c5c3026e2d0486d48538c4211b40bc82e7013e11242c385891eca329c27084c704a6214c514911706d6094c09a8b4f072a0a0485781351d5636ec6e787331602243462f4a2990a60b9c31081791eca094c2c481350b0e131c04f844906d62d3c1ca8281115a23465f78d19001922b646688ad110a220c71281c322dd214e310817908da17ec42986350c76161c2638589026a3d94129865d186a2d3c7809191215e36ec45d87311f9d214e31081790b0e131c2c481351eca094c32e8c350bf6329c5a7846d111e233446e885308d218cc48290af0ae61ddc8a188d090a7020c32e864d0d8e444a310c8530c4205e404f8cdf1ae216346f38d05145219043b681bb06ce09c437f87151936447c0064c9b83fa0aa2514cd0502f2337c6b8858d025e11b464d8a2905ce192c3b6844907420e640368465229e3ffc71288bf175a1d445618a0f184e27c2682cc9b2065337e64d81790c42027c74d824f06d60e848194853993640cc3b6809f02f20b9c2368a290c42326c4298d711bce163481986e10c8e0d9c7fb85ab0b52003439d81fd19be4762429c64708923a6c127836b07420e54872919103fe3f748b88852993718845148179013e438c09a8c9b1a0a190470f8b13001a1b5412a81fd05860aa2682cc9b02f21884514846d05ce027c32584a30e6234144308fef21c604bc89d86d504aa0dac6aa83bd057e44b26aac6d50f3244f2682c179013e3a6c1278d551e81326e0bc8621145211b4173809f0c8e191439890e3026a326c2e0800d03fa04bc82c846500da072c4474c9b88923a6c399824f06d60e841ca8fdd22e2214c7ed4a2988da05e417385fb0c42004468286350c6601247a09083162e09c43b6837507420e8c64d8e9b1cb6430406b858d1bce0d9c0db81e9223e47641ac812121463ffc69888c519822d0c5148c132241420e23685fb0c42341431a8f412065413e54790238af6276a7f9ca991f7715ac5394f4182f23eec7a085c10b5a1de429691dc9e83161c74d8c8b049e022c30c4d0582f218842fd846d1a0a40cc7fb876d07423a6c2d585a90b5e478274dc5870b121384097806c9aef28ac1e58a5c9a0b05e431085fb08da0b9c04f90e30e6204d468285870b8216b43da800d03fa413c3264d05a1c604bc39887330bf61384645806d0116093c30c836b0c760dd41d0839521823f6c4a0873f117e23145d78b431aee408a310c17921ba35c474488c91fe63d02238ced300d911b60bc809f08da315c0c484711a0a188412d800d026a0dca682c6290c56458a310c46d02f2027c31086130eda3d8c32d83a309c201b2653c1791da63d92310c46d08e218843178e1f0c26196a310c46d0e5e11c40bc82e7013e112431086130c2e197427083b70b0a094c036854102ae0db2310cb4f119a22b400b8883110a23741938ca70e7d11c62368179013e11c43098bee88e311b40bc81890e6e1cbc31286270092188462b82e708e22e2c3b28ff707320e841d183591eca01b42ec85a90b5e11ac86d8f7f1dda) (ReplayFast.packedGroup 6 0x2872867ca030622287a806c57b13793f8e39c8ed89f1f033c2a24ea58e4240f2736ca010ad62812650c5f7013d31ee3a88acc8e43083c332872120661a1c648813f025e39b463d8f8f1fc618ec650837521ca34cc71288bf118a231c4678baf18e21f4c80689b7124225bc56a8ae913f2299450b8ae30ec231f415a8d5709aa1bcc2078c1505261ac4752500d918a31c43a58ad313ee298c57082b50d5e1bca7f1c73921ca3f8c8124f8f9ea23e3a7f1c74b20ad39b60978893194131ee107903319221a2434387210bee31ec8724ddf8e962b9a63dc12f18f636ee7a88ca18b1a195c1b84c7b98f63d9429f86ba98f7250439f88bd16fa2c7c2cd8f64963f3cac3a58ad31462298c3578f30962740342a24395872a2c7a514c4e30b0d1c86107867d20651c5e5148ae68a3b04bc2c444c3825e0ef2108c6330c6a083c04f86050a3a075410883ef07da0f7c1f884c30aaf436c5a744c389861c82108c09f0c0a14740ea81dd0c66083c2ab889307261c5c38984eb04221de42c44211912612e41c981d5026e04d41b382108e2f083c38b83731942137c2c64717826e04d41b384c304231ccc319863504221c8436a8083055212f438b8e6c8e43003c6c6899d1b7613dc4c688bb0e6236f46ef891e8aaf434c1b58137025e097c261806d010612f422387310929147604f86050c6a083c49490cf03be14742ab8799219204bc3bd83728aaf077c00889290aae0fbc1f683df06ca2c4c1678fe30da613ec390455783620dcc0978135219231ec00685c10aad31ee36a82c50551147663d851ca19f18d4494820f0502074c7788e81098626b4589c3bf07de0fc486744c389862c4a867cd8d133a36ec88084f6a13721146914cc1801a097a653c56d1a4931ee3bd836a8aaf1b4c3c5451d86e20dac09783ef07be410403682cf0da61474390420f813e083c2ab860517961d9437f90fb18f62e2c1d1806d09823a248eb4c7b85022e2a37fc6350dfe24a432e48538aee2a3a2abc85315ce083c04f860503722f2c50b85570c76426c39c876d137228ca2abc85315ce155c32689890e722a846a5862c90a7155c107809f0c0a214c653863b039e076453b87651fee1db41d1806d18f623345a7853f0b52448a653c85315b22b44107809f0c0a155c370864d1fee27d45e5892914261d943b687a707460e8416b8a611c5201b40ef89850a4a06c451784eb0972444c5f6c3eb07d20032429c09f17da18ec29f885298f73f0425e85d51cd92fb6107809f0c0a2f2c2ab86e10c9a24a45f681d303621d947fb876d0f4e0dd41d18d3305ae01b439f8525118e13ac3e984b922260efc3a890a515ae355c4f845578aae083c1388ae70c66433a2abc5571ffd26160f9898518f5155e31a809f041e18145e5892904e22c5c3198049194e00440e981b10eca1db438986ff0e2a0dd41d1806d09d612e488983bf06ca16240bf85cb0e72155c1ac853f20363304826511386e60aa409a800c994f18d4107809f17db18145e581df05021db2107c09f041e40cc8898ca721f6232c5a7802917da40d40bf8f86a2273b7412d90e30982131c32e81d300da1b9c097903511f1329e819820f222600a45f6903502fe3f1a5f6c02923aa13242608ca717d9444e04f820f206618145a7911303a63d92889c09f21f6021404186e721fb19741298f64a1f71324223865b0a124752871cedd04b606dc263865d054a1b9a861cab70ace2a627e8c485088d3f062c48587025e12f40364b0f961e02124a2c09f0c090eae1ca8c83111d083e319903320f23acc1078f8705ca16bc8d742e5a0f23acc0048f86841f0eac8198eb30c6618d404f89450c0a07541078fc102fe05f42df826b05ca468a7e0ceb320f2003c8d64f6f868a3dba4a2ceb320f2251433085851f8e05fc1b943aba0663acc83c83ab001212460058dba875740cc04f83ab0c0a07747b243aba06618cc31a809f09220eaa7d2c00d001e430a1d5c6050a7e0eac494865d0d5223145a1874b1fa112463198635013e251483c8b250cba12442ad8fc11f493ace3658eb2a0f3131c364865a87570eac39f9079064e280a86cc09f0a7d130e26180849f47130c0074ca199423e8a869c36d06e20a7c12f50c985020ef2862c00f026a163a0bcc967135e2b444fa8179158d42ee0eb8ff0a15f34246ce50a3948a1d4452640d181a242763a78cf8a1232a0428a8a66a10b224c7f8508391263dca83ac00d2191416629191289fa32a7c53c8bcd15a53f3e0fe91909f9729cc2be8ab69e9700ec01b855a9e832b544fc8add14ca28cc526907f16a22cb2683c9e7150e2a0c5288f97140529c631b8cd893cb28dc4f28a71143a2cb45274d058ae229da0bcc167145d027e04f91c702f1337e2d585af001d29b63218cd893932a2454d856313a911b61c9834711e105e60bc84430c4211b404f49c58e96472a478c36b052a10c245bc8b71a0d23463958cd89143157c327c5631389184e7a8836a813f05e4221809f0b0d14b6478915688e3326485d4235850e3da438b85e2813f05e42218013013e08d42c68de720e9118646888a0846b05e4221809f0c42344204fc17908861634097852d15fe40e42968a6d1fee14b404f817908861884238858d025e118422c8a6d0eda0d9c57f8fe91796004c06b8de70b5616a400790731ffe191432782050eca)))) (q (q (ReplayFast.packedGroup 6 0x2c0600584f691572d6433f809f18221d6432886eb205e263c47d8dd114062c0472984db98320cb404788bf175a2ebc16d8c150be20e1c26d88aa9ba319fc3814c5189de182a608c67f0982149c2754c0b9a3a3d8c7ea470380821db20f6c1f1137607b480c426d8ae6295a0f6d00b03e20a34325852b1ca207b4184832d06360c9c1988c0b04da16a42d785ab0e05302e528867b138d1c0e62887af0ac232ec5108a051efe067c1f083a5086509b613688c516861d2c2958e5114c61c0c50a426d8a5639446088e2a83db0a340f8864b0a5639440f685a90b5e16ac605826d207a1d2c5318c5b0f5e3d4436582c507b637a421a4c0b931e15844c9426d8dd6313c200873f118a2d0c61c88bf175a2f04328903d0e9609b462d8a1504b2224c7ce836b1ba20fa451841ed83e21cfc46387d3118a2e4c146864b18164194627873f118a2d0c61c88bf175a2f042958e510e96298c3818f57142a1aa40f64f3d912634761b6836b025e3cf2605c52b1ca234746055065989e1cfc20088c5168630e445f8bad178214ac72886510dd61d2c1368a151f3a3744518873920c941a688d89e6a05f15cc73fc7531cfd40963a58ad2a047065c2f14e518d02027c728500b8e9641a27dcc98f0ae6266a715ca511c5615848174c118a561ebc7ab8fb90bca1b2436581971a491c0e3d783a51eae1aa438186c90d9630c462d8a31032e30427cec3bf227e224c1b58ce106da094c0f086e305e1137626e85ec9a3b02540488291043e06e40f9897f1a3a402c4c34d1d812a024c68e840c9eaf14ac3d78bf10d06395a5f8cbf100d93cf6129806c9ca31a045994d1d812a024c1df83c5081e260c1ba8ce106da04dc77e885699331ce450f4c39806600c43074c0b92f60c9c71e4b598f4631d2599c4c109d52c762bd89ce93771d2c5644989917e2eb44c0c53f12f3112461c809e91bf09d44bc467b833e35ea146c751051a40cc3b58ab70cf622a62b98a86914f158439c8a988cef115433b85ec90a71ce4515476b8f463d5a33dc62d1eb10dfe274809e85c7067c7ce428d83e21bac81987590ea2269c4af891315862b3450789f11832070c19386650e7e027c45f8bad175e17c417184db150e09b452e87a5051a0dfc3b58a44851b0c9c33d88a90fca02e416f41ed83860c9c39f88bf175a17c422788c516862ebc60c81ed1e76214a136c1c3064e1cfc45f8bad0be2306426d88c516862e4c14688c70fa62ebc46f86bd114e0f3c136867b11522fec3f248a7864e1fa44538f3b0cf5239e1c3840a91bf070c193873f117e2eb42f8844f118a2d0c5d78c1903da3054429cf3d1ca20b7a171c5450eda02bc171472182da1bfe0a681a08d731e8c6cb462d8e0e436228ac52b1f710cce242803a845f0cb419789ba841f290c35c8a4483e308bc3908ca103e22ccc3d383330d0a083c3028b8f214e07640e791271e490cce39081f10a2a0ea44c0822f0e4207c428a8333162e262228ac22f0e4207c459987a7157e2b9c28a90a70c76384a28ac22f15ce1c840f88b1715c62b5456e86ab16661e9c55f820f0cca2e3409788e71312425431d8e970a2a29ea0f8c22f15ce1c846508a6503e21a141078605149a06e45c78a1718a62d645fb41f1845e2b9c3908ca103e218ec53d862d03b618145c68f8f10a518b611781f10c7629ec56a8add0dfe2b8c3558ae722fe4094836822f15ce1c841078665171a3a5c09785150b1216a455f41f1845e1bfc5718add15ce1c846508c0b11be3d040f88b8d0e723e3c1e1c62d154107c611786ff15c62b543558a6513f2237c526864d09322b9c4b789b70e421db41ba804109a21d943dc85cf1a96326446288c718e22d0c3e98d5303e231146ab84ef0a2e0f0c58e48df845e2b9c3908ca1041e2e3434c85f91f1e237c54780c92045302e1178a650dfe2b8c4fc82b515ce2b5456e86ab142e314c4628c710de61994107906c8dff08bc57386ff0e412e3e8918b8a8dff18cc53d8c0b219908be5c7914719421c8489086850c0a1bfc5c78d1d039e0764118822f1e4a13045c58765202201b43dc815702aa44b42a28739024232ea896c4c100da05448a94d1d99421c8489086850c0a1bfc5c7864d1a3a44b41d48b8aa25b1a144948661224f13048084d1d8d0a1db41ba8d4b224643c468e87392169448e140868503aa01042608f24a2432e3c836433386660ea417585f90ed9447e3a98a3899331ce464c8e269aa314fc2304ad795ae2adc6a886f0a14746f455d4b8f8dfe1c84650820f0d0a2e3434c85f9025e0e8c3b48b8f000e3e3c76d8b9b1d22032420d90510f7240c41fe8739197540c62d78588971f1c841078b8d074604bc37f86850d361994818863b171e0dc41b6829f07d6321c69c800c979b1d4482f4b8f9ffe31ec895875115ae29cc5078a2b06221cfc74b88c50a2a2d0c0d48bcd171e2a62818c721041e2e3409786ff0d0a19947ff912b2062239c699873f118a31c43a890a515ae30944f85031a2563a9669888c516861d444f88a2b18622b3237fc72119421a3c10786ff1d4a18140ee81d51e4a2e2c26080409d4b1c84347820f0ea6428a37fc7210d1e083c650906d0d1e181437f87648e431c847529030a22f16a42ad50fb81d600da719ce3315352c4e5898aeaa0bf417c54c50db946e15dc51c4a1d8dc61512500ca010622) (q (ReplayFast.packedGroup 6 0x2ee43ba81e91fd640f41df8d89191215844c48a8c9b1316a426d8dbb1d0e096c8c88f6482d705e43a5822703e2439432286470b3605ac4c4873f1b12285419489d9033e128e2ef84a30a7d362646a8bd712fa27642b78c8882d7166c0bc874b044e07c4872864702d61cfc8338c158e7228c41888c151429318e0fe8f9282d705e4627874b15c2089c0f890e50c8e231445e8b4316422eec5dc847709ea318c50a8e55136625ac2e78549222e1ce406c8a31163e07dc0b54c638b3630561a1875314963e9c3f9497d92fa14fc7d391b8963f0c4417c47738af62752113c17903e243943228647044e40b44dd90250e962b845318abd1b1228541918c53118a22f45a18b7d16422eec23b8417163e1ce42b38c88882f166c20b8c150ee6318c2ad4d898e962af45318d890e7e36f42c08567061228c46d989d89b131d2c55e88bf175a25e46c44db3991203340228db2a05b089c80590e4844f05e43d981f121ca19141138c4913761d2c5318a151312314a624cbd70a8214fc06784a31d05089e87282270b5239546274227844e43946278e5503e205e432287b321ca17742508739222e250406c873f117a2c843a58a63189228c2815cb4f1f4e16246be812f2109089e62790e5044e39562b08c88844f05e411387b303e219142f085dd0942445c72a85889e03075c26d90651d9e00448bc8d911e024432113c1790f6607c487286450c8e089c5418fa71afa3b6c1a48b1c844f07c40bc90e50c8e19143d98c4f044e1cfc1848d7d1db63e9e0eb81cd1f822d3c7434d7d8a4a1772113c561044e32263a58a9e844f22fc5d689791fd6136c5a785e10b123d948748e8702da0e6c0eb8fc920a233820bcc1791912190453d822715ce453c8d08fa70f464332644c227162e35f2172cc890ec9089e0bc8ae7044e190453d90cd02f2089c3208a7b05ca2b9c2d48ff4844f05e417281f115ce192c1138a4d1afa40ac55f89352346405a113c1f10c9605e44fc82e515962b545738d7d205a453c8d68a17044e0c9c60c8e530e7e19947a888c5013e2d0c8918dcd0b7616fc8bd51ad957e1854825514f85ca05e48a7502d9afa05e40f8864b05ca2b9c815c5a9154235ec0cf902c9afb07c40bc82e515962b9c81588bf175a25e429f914e85cb35f458b82e4a3472f5c8254b318d0230420d9c1e103662cc26bec17903e22b2c8d1837515ce46b450b917f1afa1cfc3e689f9117e02bc5d689790a8a19048db51ad85ca468c0208695013e14fc17281790ed6405a8d1c2e523431da4383876c85cb05e457491a119ee2ba43a68add05ca0a147b242e595d21d341728adca34305e45748cf702f22ba47f08b4f1dfa232c12d8ce106e205dc097918d9056449a8c0c25306e145ee8938f87119609647784c3b8e1230ec59a51578be22e045b648ab825e163428188ab06d9418614f836c8df312e427586f90a19222e1668e5122ae222c830848d033a1c4c03651538ed23e9e63a8765166a32240a88fa69eab067c7aa509f801e39f26a8cf5107b610d2389c34303ae08ea316d14d0a7d05e63898fff0e26427c0bc8d5120da19048a9862d1c6d45c63a88a729aa305e4320909f22e21c4c6a881f1226e14fa8b8c4610f460fe26a8d09f03e205e43208d5122df38842c34d518c8209c42304713a13e35448a3867f013e1c4c431516d84ee1db2389c4c109d61c4c3b24d51a13e05e433f809f0c822d646a8509fa066427c81e51639c4246f26edc3111bb5448e2648b832245427e84f81f102f2190429f809f1c3e2e0c415498191b222544c0515b8e9629e2890c3d91239427e890909ea2af394416683430f5e0e942184e518a5239428a9c4610b522fca7ccc0c11f3126c663589b10ab544fe38485dca27b0654814513b873645da897c02303f144b6527857714a105ae0b587c6943b16242c384c11439449e83c800d0d9645f2445c7af1115448e264844718462eaa890c1790e9619048e7511b8396094414350a7869e067c21c5069899224b2832cf4b017e2642830c7af032e222a786c6831ec930ee0aa85e29823130476e4b3183da13043304717899241e475990c483db3c34036417983da05e461d867f1ffd14e6020876882f307b47ff8c3b013e07b40f8864b182205e43b6854502ae1d4c03683a1149105e661d8b1703da451c0f8864b03da30ec04f8c110eb20d7c3818a130a7205e4605817f07d241e4248453983da30ec0f8864b013e30443818a1306be1d640bc8b31181505e64fa8e29158e070c5308a8b15a228bc38b817903e6348c4218baf0a720b7a817c74d15b12cc61f583e90922131c3648b310cbd36ee09b8b4f17220dcc2df825900151af635e847f0c1530ee0f6909e91570f6c1ee8490851b0fac1f4849083db07c414681ed115619fc4dd44db89923f420f6c28d03da136c33f90d889b707c4325828d03da394c37588ab0e0e1c244158c3b22ba24d433290191b76136c7128b5b12f140664fe8c1913c136ee0978dba9fab054c2a04f9d8b02274248ecf511a39136e328874b1cfe24744d989f714c6362450a8d7909b536265818d889ca71a04260852708ca13aa715c58112e537a62c089c09ba3024c04a840c982b359420b48ab813e14fc0f6c28d03da2a148128b59237d07b60f8828d0c9607b44558a8316b24182431cf4d10c522ae5ac88ab20d1) (ReplayFast.packedGroup 6 0x24443b24f279e4e24448a34f27813e26ec721cf4d228d36260bc8b5702d63c9c0b58ccf122e1a346c491469b7f236446d8895113e31c46df4d89825e3d942d585af092209641b84ccf8eda05aa5abc16b1b12333c721817916ae3d9e3dc876502d53c06140827d04752d5e6678d8902d62d5c721c665122e24447804b5783e205e43228ccf1b12191c02280c302d6027c4dd8f4d0a7e3a345ab83b30336055c090811906120cfc06c8dbb8e7e22f45908753146a27f46dd8a1896af390c357827d050222fc46288bd175a31c45a18b21178237fc5dc8bbb03d211dc11d9071067e1d4c51a89fd1476286435e847d07962d5c58f4ccf9b12030c0b581f102f2191452f8a1106461cfc45f8bad12f23d9c3dc8765122e055c2a28cce9ecf3d9c488919c9ecf26ec7a6919c9b1305ac0bc8d891e4f1ee43b44dbb87962c7a6c4c16b03e205e432286471b1235ac3b686651b763c067468e0b1cab07c40bc86450c8e01140618e111c871cfc7218e5518a6389a72aca030ac22812708c6af117e23145d68c71168636fe378850f12e936ee0cd806700d201140978f6502b216a42d585af01961da42ea8db306121cfc45f88c5175a2d0c87089758d5e25e44ba4db3823e3bb463483e91a3936266b5919d0336019c0978f6502b216a40658e329ad7245c3b64ccf957226462b98a88844f28fc2b98a38818705ac0f881790c8e089c4c880c31ffd26461138fff044e05e40b581f10c8a388c3dc8b1d1322451a2a9d1bd09c645dc35042319c461ee45998b1c844f05ac0f881790c8a191c11383a91d7a333c624876d194a25841a182eb0462154a624c3a91d7a0d0c3b68ca51ad60bac0eb8c4900d935ae652804506860bac2a9c1d700da139c27484e30956154c2c34ccf82d6089c0f881790c8e030e1a180c307520baa061c343039a2f941d4876d0d16245c34688b90186459426488e8917304bc45c81ec86ff0d0c1d480450eda245c0648cce844f05ac0bc822706fe1ee43b28769008231262748b1286ff05ac0f881790c8a191c1bf8bd71892150429f80cf013e119458e87630d42075c4bc9169112e2314826437f82d6089c0f881790c8a191c1bf8cba9acb3fc400881371d212646034870300ce302c0f68f65053e096c2d585af1e4d0dfe1a48045166635ac020837f008214941cf8b33008a12ac25e84eb0cca35948b28990897b12e425e84969ad71db433282eb03ae3d9c6b2c1b903ae17bc03688910a4a2da42558e331ad6438258ec917013e2c743b64b33869203240cd88c2963b388c020876313771494599449d873e2f2c84680c9122d089e0b581f102f21914323822702d605e43dc8e23093a1dce3a88e7f0b02274a24ec16b02f21ee40f886450c8e0d240228e2307f21d943b485bf194a0e7c02081a516ca459409042278b5216241138bd70a7e127429dd1170e722682113c5a90b1246f41db82270a761dcc39c904d1342231488b8751168611dc5dd8acc8ee716a42c491bd09b6130402087030d1a245c371812d05e207347a5453b8ee62a22113c5a90b1246f41a4822720da0e7c5e5812f05d6138c20bc1d700d9089e1a485a90b1246f426080411e021b8c846416ba1ca05ac1138abf209605ac11384170a76451486a453b82d607c40bc90e515962b8c5748ad5044e2afc3238645082e15cc54788bf118a22f45d68b4316422e844bc874f03722934819866b0a7637323d9c92d1ec914ee29d84db119519ae12d81b703d207fc3068a33212a1aa417b83bf170d14ee09b8f98882f2afc872857323462a3a113c16b15d205e40f890e50c8e191420b873f061214ec1138a1721aa0ca44ed819f008a1ce408f8aa101de1584547903319ee43a41ec8d891f0d089e0bc81f10c8a43940b584170a76191c33589db0ade15ec5508a8f0b52089a335c17903e21914872816b082e14ec574864717ae1aec67b8fa71cf114ee39f8a650f6645fc6de8c4914663f8c547441782d607c456590e5117e2eb44bc841715421584754441783e205ac56588bf175a25e4574817915c62e8488c88bd1642233c2e7866d21ca191432385a9082e285c3a781c5149a14ec81984db0cd6276c2bd8a8f1c221622335ca17069e067c02287390242047c5199095015e036405382f90f9a096c1df8cae8a77285c49089b714ca45fc1c482b10f9a13640a5853b1b7d105e0f8817902d62ba45658ae3175a2e840dc8647082e0d0c3f98cf6882f07c40bc86450b5205ac57486470f661d3c624902b149905ae0f889bb02d6439420b874b0cd632224c0cab50ace2a5a20bc16b21ca2c74872816b13021d2c50a84170e7e0c446b2441783e205e4323864521ca05ac4c08f2b082e1d2c56986af008a22fc46288bd175a31c45a18b7d12f22eec3ba84771fd640f41df84ab09b636ec2878c651d0e1bc43328edc882f1ce43a58ad3142a28c4188873f118a22f45a18b21177611dc20b498193022c7260acf9d15692c763a5900093132ae42c089d493032f5c805416b83e205ac4dd497d963a2a0a0b5c16b2049089e46a897c82d7089c0bc81f121ca1914323874b15c21abc0b589890e7e0c2460a8c8920ce15bc4ec8bd7033e011450a811f062228c44c080ef033e1dd47f5903d077e43a46348d89858210bc46a8f50982b16a460a498995c21abc45f88c5117a2eb45a18b7d12f2))) (q (ReplayFast.packedGroup 6 0x154c4ed832f183a06e46b245538692154c76c423195ba1aac3338a650b9e25bc4db8499013e14fc5478231142e45fc6298c1d1ade2e5c74b88c5117a06fc22a844f18e22d0c59086f3188a0abc26dc4ef0a2e21dc3f8886f0fd207e46c7848084632f2c83641c580a629940f88acb02f22b9c4b78921136e05ac3ac86450ca2136c3328917027e08c450b917f18a6307445f81c5175a25e42f6853f151e0adc22a80b300ba1f341bb8756846305ac0f881790c8a014c57384db122e191c118915d209d136e532809f0a7e26ec5478703142e45fc43689db09b602dc446ca4d06ee439a436cae314ca027c4dd8703142e314c46387d3117a2c8445f8baf175a45fc29f8a8f0b9e2b2c4b78921136e040426d8a4d06ee0e0479d90e701660adc33787df1012158455087391466221c63f883382be02ea2facbdb19510dfe3b48765073e010427484e3018745942a2405383e2014c807805303e205e4323864502d62b1c061897100a607c40bc86470c8a05ac56380c315822b14357804506fe17d44198917033221b446c87cf0e7e3ff4614911c90db1a34345886d0eea1d4c1df8c0b148121b62cd8f6518b920ce0f881790c8e19140b58053158e030c559809f0ae614fc54145f58f721d4c52085111fed0dfe0b581f102f21914323837f0461030e061900e8a270ea475e40c38186282c28989cf06521cfc46288bd18e22df42fa8a590f4e20cc2888c5c90671e9c04f89bb1f1517d64e7832915822b1435787531482136c33289170d1a244428886f3025e3d942cd85d90eea05642018e588a272b1456080c314161abc022897514b2314c45e8b7d0ea6290426d868b122e1a34488819b1eca166c2d485ab0b5e3cc46d9833f144d136e04f89bb1e9d030e58e8b3322ba25f2029c0531ffe014c0bc816b0186136c48b868d0a26017c8a388ab1ec9144e3dc91470a2324443b443018a8a3fdc80884c122c90ade2f782ad0bd9030e0298ad102f22b7c35780c311fa05ac0f88645056e199448b868d060232ec2a0853f1bc20314253845b0b1223346df859b0ea61dd452483bf11f10c062d48f65228d0ade0b5805302f207c4322809f1376390c3b6405380a631ec0b5805302f229140f88645018623f460a8917141a2744194873f117e2eb4332857b150a150429f8de1018a112422d85890b1a3a342fa888d0b52195c0dc830111f1014e06188fd0a22014c28989c680a705e40f8864502d6030c47e864709322914288912b10da199410b85cf207e014c39f8c5318e60ca44e187a70e72260465d4053917e231445e8b91175a31c45a18b2100ae013402980590bde17b437986f118722eec5dc81bf051613bc28b843d10ee21f43f8886f0fd220cc0fc8481056e0c5c1e48c6c9303150429f8bdb234d21b64e685138a8214fc6f08fac8a2307c40bc8645093205ac06188fd148a199448b813f1302374c4c485110e7e258439c8c728a231abc45f88c517222eb46388b43178217bc2f68dff0de2144c5dd81c50a22017421e886d10ea115c2ae84809313374c0bc88fd1311374e0bc81f10c8a05ac06188fd148a199448b813f130212642e78dd317221cfc6298329051e270a5c8c6af117e23145d68c7116862f042f785ed1bfe1bc45dd81c509a62e426e9c9d506521cfc45f8bad12f214fc7164981942226f44c0857b140614fc14784a713fe3844635c32f0e7d2e462778e2e948b23f404f84db0a7e29125abc7a70ec927368068a02938f27345ab89c6939b15ec2b989cc948b29142bd8fe696af16042bd8a80948b1d444e944db91fa027c26d853f1975136e0b5817909b6404437fc4c11899136e0f881790c8a05ac47e84db0a771ee43b244db813e136c4dd85a921e6162437f85df094214ea4c0cdd3141125061298ef091fb23f45ab8ffe853b0a740da821491fb07c40bc86470c8a05ac4a08a4518f625d44c08975069e01145c8868b122e0664090811f0196053c47e4b91869e01143b68399164e0eb4260858d22ca31ac08e4a4583e205e4323864502d6030c4a08a4516ae376c5c88975069e01146fe8aea972325d41a78045172215cc7f38dfd8a7e11944bc86a111220b1c1418b691bfa08ea6edc17903e2191c322816b018625045228b571bb6027c4ba8e318a7e2baa6edc09f12ea01145c8853f199f15cc7f34b91956e28243338e111bb61cfa5abc1f102f219140b5894116ae07c40bc86470c8a05ac4a08975069e0114667868b122e0664090811f0196053c57588fd972214c42c68589076e23f2522c17903e2191c322816b128240fc5228b57964e017c260809f09d614648ea4a4592ea2ae41a780450eda245c0cc8121019626424bac34f008a1e9c0cf8be90bc238c42d585af1dda3ec4634494192822d5c7ff494196ae31ec0bc89411e4e07c4323864501862d5c81f8045148a19941428ca500da13a44ba853f1f3129160bc89411ecd25d629f8f9292832d5c63d81f102f21914793864701862d5c81f804502d6250404f853f1caa199c52e8a0f18a622fc4628bad168625d43a985251e9a29127cccf9904db09b45284f999c22314a7c9cda914053c9e5ab8ccf18f6250633281f102f2191432380c316ae40fc0228e551c223b8429f873f08ca116c18489410d42437c141827f1b1307fc11d4b5782d607c40bc864516ae362479387b9228e) (q (ReplayFast.packedGroup 6 0x107c0bc421180a6034432282310e62147c10889070d3a027c32384190b0d11c60a685de8833140475b8cba8463154c108c0d1120e1a7404f865282f33c144b040d180a60344319915100a6034438080d10c66014c8a88211149203443198a770c6a27d4568805302f242843988a61153a1ccc23d851c82f3084452480d10c6629dc31a89f515a232840298ae50e0e1cc454e847b08321ccc2388a610e1612440bc823088e328bc2388ad088331b4c3c58419205d1c1e10880d10e0e014c5458797157618cc68247178f1e454a385c6d507ca1e2a329c089060114765178471965a2d44601421181a218cc0298653042216f42d68af88423014c068863308e21c2c28e82108e171b1c33e8eab0e2e197483c825b0e623e94384cb4f01011c0628e886100a6147438082108a3b147434f47018d8e19f487e447180a611c42d680d10c6616f457c46538d1e2182238c0d10c66014c23886530f161c043c586d30daa1cc457c85890bc605b40a691388ca7014c39880d10c661e5c57c447180a60344650865308321c1c385847107ce0f942ee85870a52148c43644718e620efc319863508e222f4590873313ca15ac384470b80a61cc4068863315f11c2668d89e90636288220cc6c70cfa1062383c0d10d6f328429f465381a218cc029879708c2034465085890a8a05dc8144419a06a05ae32e88ef0c090346029816b1e8e03420f8c4e90a7d0346068805302d607c46478fdb1d6620ac0978b4083e303440298ae508321cc40f887070f2e027c718441981a2014c0b58ae507de0fc42488b15205d0da626387b282d7014c0b5878f22a640e4029878f07f108e61c186b6846b20ac83c41f18f1605e6363902e82d7435c068c05302d605e42d680d10e622fcc295841882f3154c068c05302d61e6406885ad1b2e45ba068c05302d61e648a987311fae1d34029816b0f321cc40688a9902f216b46cb8fba82f303440298731218505ae029817902d61d5c325416b80a605ac39881f082f3014c5ae816b82d608e40bc80530ca616b42c48d9717ae161c09a812f0c9606842f187090e02137c3c5889300da0da40eb82348ca7014c0b587310e1513de006800f110905ae029816b0eae13dc2a9416b82d613de27b864100a608e48a9865289ef014c27b85ad22dd08e6029823911ca1904029878f0ca7034439988fd1c4a23145a1888b0e9a2b4c50a8a3113ee30c43298c1891fb2b6c5078a5d0712411a472c0530f2e13da445c74d15910df6398805282f3014c1be8179111622ae2d683f89117014c1be817922a62d72436cfa309991d5e2958fee8e172f5c4b044f79fbe014a11cc707013e1e5c11c437d80a61e3c0bccd1101a3014c36380d10e0e1c2c384882b0d0205e427b837d07be247227bc5ad033a178a1bec05304621cc41be85c1082a0f94575885f0a810fd61a7843686fb1cc41be8aea82f30344341805307ea05e42d68f6482f3034441583f5025e014c36387310d0619940bc8f65162a16342e1890d099218844c68dcf001a098419188850c823a7c27b462187de2fbc04143f581a21c1c02983f50b5a44fa1fac3f50aa72d7402943f581a220ac02987310cfe19940bc837d0b5a098432083f50e9e1ccc71c43f5a03229021bec589025243ba068d0d901a10c062c490290a8907c63208bf283c7132431040d181a219040b5c0530e622fca068c0530c9603440b581e30f321b1c11891270e62197478d90a90f15078e36387990462449c72b83f50a422f9c8c384c91cfa002c472416b80a61b1c1ef83010cb6476c26083971a390346029886102d6014c39880d082d705e40b5805323b604bc36387310cba3acc2c4825b0b86432a0b5c05302d6019c363882304ee306a0b5c0530602078c3638d9100d61ccc5f390790cba461c71c84c902d607c41be41e380a60c041da86c71b22078c0358f69049a1b1c399877920f238e477e858922d60df21fac6c70f2e14ac4b2430180a61b1c785417982f20c048ae882a8603027c29f817884731cc4589423187ce07c62e1878a82f3014c0bc8b5c82d71e1c399816a838b03b401b417980a61b1c2d687971ca21e2c89f9079206a19740bc83df074a3d5c477864b05d608e444541798f2e1b1c2d687330f163c8481a865d099205ae2c4916b06d20fd2029c17900a607c457381c5157e08c4180907b151e05ac50b85530a8214fc22484e9234e415435083d90729154e02981c5157e41ec86c8a8e82d705ac02981f102f2191c0e28abf04620c0457386451892412a180c053038a2afc573816b0602245c2b98a8f1c16412a145cb4318e21acc306828b0de50c0611881c502d605e404f830100a6071480b44db84a6250459288ca8463014c0e28abf03e22b2c0bc8ae315ce05ac3dc823115ba136c8bf8d6f089215cc75444db95ce0dfe1bf8e16846329945658e23142e314c45f8bad12f208c2156c0b3055908c67db8ea8838b07c4029817915ce05ac3228647038a25d43d389db1a2a15bc55041c58b9e07c40298acb15aa05e45718ae712de26dc0b586450932191c10b8a65038a2b7433386ab0462154c50b917f18a630746b78b971d2e231445e81bf09a631c45a18b210de63114157843d09b5154e56e8a6515c62b2c57385530a7e2f5c22489db065e35ba2a9ca6515ce41b45478ca515962b8c56e8667073e) (ReplayFast.packedGroup 6 0xc5460744a9876e12a42228501092d23463d48d968fc31c9c54747bf957a1d2c55f478f850201b2069c0a9029e034a0adc78f02b615042c4853f029e027c48b91a68c932a545028a5313d23e5c54c43199416199c507415b82b61c9c0ad878f063219243cf87690eca2e340a885888c93056c18c872b14e10c660ad878f063219243cf87690eca0a143df83b302aa17823dfc76916ce2c9a324c15b0e56056c53687e106321e3c0ad86490c7a23444be906d1e321efa4bec935148523460ad86490c7a25f2324c78f02b619243ce8cd904ce30ec3b243198f1e056c50e88d102b61e3c50e89f3150a0c644dd4a1d8f3e1da43b28a29008128363cf83f893e7056c3c789d10c921f844be89f3141a1cac3df4a0d8f3e1da46be804093e71e845e249e58aba295a3dfc7bf149a278450c91c914691efe3df8abf13da28948e48a568f7f1efc4f2875313f127964f28aa1239228824f2c9e503e62cb44238b4317723ad24f2c55d143d1efe5328a531436278c6cc8d090b3a1efa4e8c79d1eb12736521874f15a526ee8e68ab491832304691498995e229ea4c0c727234925f68ce8ae292eb2b843578ae892e302248c448d18c86234211cc66d0471259654787d98fb22a824b0cc5d1595253689586ab15b9216600690888f1f056c3c7872721711ff68078aca8fc31cb40ad478f82b61c9c67b406180c22af227bc00b09ed1c1e3a587271d691c067468ad48c9b1cac858416f819a0d340b744b58ea628da21fc7a90c7a18fc0248353033e047c2f28eed02f647021c8c19f023e3bb40bd8432807306c401c437d8abe28da18cc72b02b50b5e7bf800d0016003c45d855f120906ae0b885e482d70c34509415b82d6056c80f40dd81ba0c6417d415b82b632840b58a4901a22b7c568805303561a14850860514c22e3c509837705ae27d469e897485af1a143028701039e3c9426088e4835705ac0ad8ca100a63bf458a85890b0e13040d586dd092204cc09482d6835703441c8864d00a6161c2608589162a3bf40d5816b02b61cc44b28c911a9604a41be84908723014c2c384c10b122c5477e81ab02d6056c65083910dba1244094870100d90e4626089651922195c094812d092223341f2839086fb0f94669878a85af233403681d31b0906ae0ad8ca105ae1c1c0b5837d03550b5e0b58ae501a2253402941ab8c7643da0adc16b203e056c02986e512c1056e0b5901f12c20b5c029878f087e05ac16b805315a22b1c0688a4915be0df454e8a6114260ddc36e86db0922056c35489af12ce24642c485870f6604a4260865503561ccc036809f145e41f4131853f0782216454589710ffa2f4c305844f08aa22743e28baf07021f8221fc96105ae12d421f47b39dfa1eca25ac78f00a510fe0b582d700a62b440688adf06fa2a745248a6114260ddc5638665013e19bc33886dd0db612440ad86a9135e259c48c8efd0b12161c09984b5119a06ac3998a2f20fa0f0429f8a8b12e221643fe860b113a2ebc5b683810bd61f8421f87c490b30abc0fb84090c1a2da442c49798eaa2922156c0b905590b5e0b58a4905ae40724bac733145d25c607080b31d5d25968b5851d09210b5e4b0805305ae1eec5ae496182d6435a488cb990ed917e652f8a2d165a27ca0b5c05302d61eec2fc837d15f524361d7847091fb297418b8a2a91db2a5c3558a9a8bf317e402991370a7e2d72472cb8b0b120a04404c15100d917e60b580530bf21eee3c883f88bf3014c2fc816b0eee0fe23c7c7771c451c2e6ec8a248dcb1e4c62c44dd8e06130432d44d989b213722fcc05302d60b5c5ae447183ae45a216bc58921de3bf42c381290982245c8b5416b82d63442118c089010e1b920bcc809017505ae029816b0dba08c40bc80d1120e1eec650873105ae1c2c436860504ea074c59287b285af003c005907482d7014c118817908e2241c650816b05ae1ccc4728e390d0e1a243cd8bf082d73284043816b0d1221b216bc053046205e40688471120e3284399873111ca17e464886891dfa161c2c48657205205340a8812d1e7e1784178873f0f361dec45f88c5117a0b5c5b99155175e1e3c5a18b2105120aa40d5874f11da07a4521898313c227f451a8a1905f6363c07087fd1805239632d816b0982132428e858891171b6c666486d9e2a161a430c19b0bbd11c6118817919421c0431d80d121d2161c2c484c10a5e11c403647bb9942352c383864c8f6739ac040478f8e9e28ea385cc910caa04a42c54707943a1c060ec8d848463014c1188b5c8a3b45f48108082846305e46a580530e622be20bcc0d100a619140bc82310e02194c02980d10c8a05e4118851d0e0316248a185e102da0c02118c05316ba0344380870704621b9404390ee84631c1c11885868e0f014c0bc878b1df643ba380c08921dd154e263894882f3154c02981790ca71cc483346339b1a36f44c6455380a605e428ec73121390ee648d82770771128e0b8817b023d107e005800d1cea2212108c3431c0d05e606881790d3a43620bcc0d10c8a05e410885888453225c4628c52842343bc0b684a282f3014c06886470c8a08443dd873102f208a220cc2c7085d08a639882290dba105476482318caa4362114d0ef1dfa16246f3816d026604a4260808100da45ac1289191058e0a14114842e82f31eec1f387330836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3322014c691136a12a4014825b036606dc1cd872d04260a8c1528b86873726d4809839b073a246c67f8f64836726d42548691005207843df825b037207340e8872d036607b433284e3163233fc2c581351cd233841ba88b911a61d2c3b08591151d234e46988950e9617bc56548b9a3962ba20f0c25b00220e7c76f8f5b06e204bc48b8f73221e06ca014c9b509521cb438381e100520bac178834d01a60dc41b682591e1e0ff2014c8930736130445c8e87026e27942c7802923a907864da8a2903c2237c1418281221e0daa514c9b503ae22e4743813713ca3d9401485cb23aa09ac260889293cb2d7c35348b9899222e435384e91dfa379c68785ca917313246264707873e388c383874305d51c1e38381e10506443c7b1470783ae2f2c34588b88d231c9c34846ff80d2019c35146918d223f9234dce8911951a4634d89b509521bfc34886310bfe119c66c469b936a12a434d8fe50f6e0d3467e8cd88dff0d3438346878d0e1bfa383c8931db60bb40ee80c900d91a6e38386490e5a0e7c5e58b8d0d321a6c09781ed17363a4412a88ed96a60ff2324c68517951816302809f0c0112a63938649154232243248aa1095226d468386851716078c6198f4c84bf3a8c12f43c7878e0abc20646498c9206a44da483188fa182a324c55d0c911f863188df68f1b04bc1b9464989522a14324878d11b223b45288a8110621f823c6c4a90c921e3454288ed8d5e1f82418c59d11d91e363938a51151e227c4228a851406263c47d872d143e1af4305847d14cd1c1e3c68f488c932a246308830895328a459d89e51676333454985710e0e333454d8a970c922a843578b3b00c212a44f48b231a8130ce2608c111a2912a65348a93095230ca68ace89123d12a655084a91a0f1d4454c4ccd936a06a42ae8b3a8953190c66684a896771c1c3248a7d150a2a0459d8a8e987b3a2c61e4b3b95121abc2ce8a51131e23ec47688d9108a227c5dd86bd08fa36dc533c3cb06162cda476cf311b6d192669f8061136a1e343b285110cca1c1c0d48a670f1a341c54b8a9b15322cec4768a691a2a1922683c55d14cd33d615786f294cf1e345428a89150e1aac5338d07116a1bc468a909094cf227c53e8a8719ea1aac5338d071a2b33cc7f24b4187e21c22310c621026e2d02384c13511f2021c2e18d130e1127964f28a529a27132486246218dba096431084c90cc51c1e4da80610f3a38da030c70700c133f631b874899a71d2c518498199a627f44c085ad19fa45ca674c7a90a561d247428ee899a7334c4c085ad19d233f63cf8e2320d933a667e898099a726042d68e1a936b26d45754c4783b62b6c51bc24504820a5c10a4a29940a28dc50149b59f561c9c51487271b4e15744da4a378aba28224dac72721d922de19f8f9491631e7c6a7435186a233a2380c6371a091086565868515b90df6096815884571ea431e87490a562f843928601001a09ec11581de80cb311c66985ad00ca1c02107c63f14ad01966238cd30b5a16ac2d78065147628e45268f2306fa1eb48d590ff1e3226d458b8ebd1482083c3328285164e344c5b384e909ce108451b437d8512293451c82d9146a46ac3cf87650ed20a141d9813f02aa0df4332879f149a260c479893b105a179c523850f0d5e41b43428a410de222d44588895113e2df42f68c450d7a16946d54065988e334c2d685ab1a2a019478c906c884316ac2f390eb08421d243218c030b1a125c00988b680cb1e7c3b28769050a0b6464f83b302aa345c7c6879f0cca1d4c8368a650d0a2b2c03289f90c8634121abc7490e5a0d5a68bc79f0eca19fc8364d15988e334c67ec5ad19f934462958cb71a13011c7744d05805a1d2267ec74f216d2f863d4863d0a562f8262ec2c318b9334e6238cd31f5523be477865c99a71c9c7f282d919a624d2676c353011932a6005800f1951334e66c8ccd808a190c69385cb02fa05cc15c4b3b8d562cea45dc00b001e003445d4ca9801a2412636c6ab150d31863ce8e6298bf139c2984c5d8c7e1c72624c2c703b22e3a623cc47189226048a38bc115cd31264c090d6988f26045754c458ce233b261dc045231d222e099888a827b004409e4c29865a39ba427c79f19f90e9e1d3884e929b1bac4a64bf58f4e3af45fa8b26966f0be407180e1166d00860108ebe982b44d429f4c0f801e317a45cc8b900d9230618588c09117222c810413d9e8604f2601c5d71ea910fe21f89f2930b0c7c4c248f187b623c25f8c6571a2d2f9e3d58d969673096c59c441f801e107a236c3db08d913e603584f88c431b743104713858e1c4a4a6c60912990976097825c978b0d7c8574bc18b5a1eea5ccc2d920f92e4639e8e66898b022c26249018f123e22221c44312012e3e1a78c4696e7024c04a840e96db1a143004b2d8d622c2235fc3cd0d7e1dd2506c1f70c1926064c08a0d0e5633644c08b69165a056c254c4a90d0a17fc300846711c912a62c38c6509512da6393906c96cf138c3504b518a0212c259dc66718c12cb64c0879d07f12c7656d81db048a0904160821495e31eb43a44adb83aa3b5a55ad005153d02de05b830f167529c61a6874894db19f42ff8601218237ca52bc3550e91291634f91bb0bfd28a63a98aa0943b462c477866093e71eb46a349bb8b0e16241db8fbd008a0ae42ed84b292fb) (ReplayFast.packedGroup 6 0x243d482d701f633c41c9834705da10741ec843f0722034c1b88cb711bd0e464f983910c7e012221fc7a9068e10741ec83dd072633c42ab81d503ba034c869858d21821f8220ec393162210cc0cf80d281f70b5c004802904e21ea407d83dd07b20f6c65b8049087e15e434890330d923c3424985230b561c8c20e85e281f70024014827101f62724004881101f5114e1b3858c81f7002401480fb05ae32dc3968049087e1a443748b630af103ee004802904e20b5c2298cb70092217c3968923087e1a445a780fb198a15e4249883d130a184c03584b88927148c3d48bb5013e3f042f18493033a1be4036443f887e16bc24a49239ca2247242fc02908a609c43d489f30e5a1a445a7885f01f633142bc85230e461c6c16586a509733f0425c892290bf1a4462385790a463c3438d46918b5616bc2bc445380521ea43188cb708a614a47a88691135a3532348c5291ea21a7c388819d025e217c0ac44538e361a7c0ce85e685af00a4004845305ae09c4348903296c30db41b5812f026e237c7b949c98d9640ca4c0c259170d2046014827120660964408865c913720f44c048118f1a20aa16bc0290012114c39682d7102214a42918ccd07fa002c007800d1f0e3cf444d48118f52177227cc2832105114e014800904e213e4408835f0e5a114c3a589c8948b22846e749c9951e29ec5328acb1466285c4fc838913a22d82450cb01131a003c4ce88a11b192616420877f002a0034491c49320b10b5e2d585af05ad15e669288bb0af232a2374c089188e1ba2450c9851191204600480290f5218fc4e48009005209c43d4872d0c7e295c49185ab0b5e2914161804309f220441df8e691f7e0a7c62e886b047e0a0c036812f06e20dd44b28c4f11421d2c34948a191422882408c2710f5220424fdc28303c92046161863f13f6317443588111d4e0dcc12c883c948b3dfc4508ca8924700a400487a90c7e295c021892305862e7c1a58243048a07f40eb8b4f14892e7e00489230586021c01487a90c7e295c021872d09f209c45cf8e691f7e3174435823f05063d943524b9f8012248c01487a90c7e295c0218271058618fc4fd8c5d10d61624408c12f00da1c1c40849fb810e022c1508c3506e60dac11f812f2191248e01480090f5218fc49189c986961d22491c02900121ea431f8a570e5a09c4491864f0a462e7a4c0c70706d5248e6668028805b00b450b4693953e2a3450a80b713b1185e5a780fb0302064475344f9805200243d486310e5a26042d585af13f6248c30b89c909f239a414c829f177a1c7434981ec89f32f5409780d30d3e13e4036852917be2ef25eac36d06e6224c14a8bbc94db0a64391492393f600a44c085af0b561cb400486310f5229c453682d7124639a414c8bbd0e3a1a7c097858d2182133400a8d58924709c45ea812f124643244d64bd586e609542c690c11ab127ee004802904e21cb44c087a90c62295c02189fb0b5e16ac3278bd51fd625925eac67d1d652e7e2f187210b1126064c08008948b3f0404149c98c621ea41ab49818c6216240978a448c9f263462d8f7f19523e1c6c68d2517aa373a004c0290e7a0024032c06513010af615e8d50801300a400487ad17b6341a30bcf7f194e22ea2abc9f306a6067c7768639009112561a9819f1dd90e463d68353072108de1298c910cc1002668d90330012166c68d90b10e5a345401485ab092a16bc3cf87690eca0e8c1cf8f4d09c63a245cf80d70aae34dc2c6836506ce1b8486f800d136a0d5464d8749046e04722abd08f0c2e23642ab4617a15a225430b89c91c7e193c5344d1b8052341c68bc79f0a2134560148cd91a0f42c43a590b299b31e7c7a44b3999b217fc271806c8b170d4c7b841e19dfa2d3c8eb81e10b1500260148c33001240cc5a7858721d23d94683800d16723a7414090e29a271a247b24d079dfa3a1a66cc603050617fa666c135206131866698a32988f311c09a8b4f11f20202623c0870112344a619c79f0ed21d947a684e70bb9244e78b8a168fd7244c4af89a70fd52dae4858957133e1faa5a9c21504852cee1018242966304bc591d06106e12b3e5698a1514c627dc5b58a30859f1c9438d829b059d114e5468ac914f2114c6174a93896212bc2728530950328d44f08b23143128b617c8d45236928a68cf87531c1e1dd24fdc6390696311a4f7c20705a5277e895855711b2236c44f8c710c16296c4ef8acc936b26d485249df959e27bc4eec667184926d63fe912b136a1d445668b2313e12746185831313b926d64fd8a2b143628b47cb89de86330c6450848d386160be23b0c3fd06d5155e2ab87511aed00a639580288e130a6c1214707850a0ef2324c2811d3914462888764836731340f0858c80531c9c0d98aa1005226d42ae8c8883671c9c0d98029136a15763d08bda8953131c2c641e1825e3242014c72700522a846838029154212a44da8c8913a21924383864913a20782014c72700523fa42ae8eb50b231d4455b4557a2561dd2014c9b5095200a42c887270aad164612d86911f861b24006813506e22cc44494557936a12a401486910b2204dc2ab8fe5017e03a40564591936a12a401486910e5a164485546918d9609647e14591899212a401489b51bce003c1fe823500d23cf2014c72700510e6e310800d20821c220d9c7bf0aba)) (q (ReplayFast.packedGroup 6 0xb240eb82448d07074c300464f971a01b43b682810c010d9e1b3877f0ed9186e3c983f885e703341794617801a0954820836a8c271c9c8a8460386923cca2eccca51c89175e0dd8768850f2b2450a8c1913ed0896163842f044a0a1a2c5c72704c1155e564905d232513e61c487cc8317062c20544c388da3bb225ec107152512e62e085c3001d0da62e086db06d1124e005800f006911b67ea81a488a727bc61a8708887f03042a1441d947615a44e043ab9176159484f43919c3e198a002c0050a7d0d9636c866285af298c1e58a3084bf097c1b942bd8e520192150c2530d06197214fcd95159509ce30d871e849701a4659422b849e0dc2107c48708ba24c2032c72700c907b63218355186d06ae3d4820e81f701ac7b240658e560022014d11306d60dcc13e84c2801300a439e80650052002407d81ab19da18f468885ab17cd06ae01480fb0f5a00241a881ab19e20e4c1a3846d1eee33f421c82ed11be067c0698370835700a407d87ad17b600240d583dd07b63f240d9c5ab0a3e17720d5c02901f61eb400483510aba06ac0d9869d03da16ac2d78fc9045608cc04f874511e23d4427585e7097a300a119c7ad06a227cc684422b8a4a175c7a882bd166201b20f6c0fb00521eb4004855d035606cc34e86e1169e35f47a8858906d604d409788e100da0eac1258e87087e3f220d9c0fb00521574664872d083a06cc2d58fc904b22f2407f837319ba162c4b28c890ac607863a589d8836700a400480fb0f5a35f448e41ab805203ec3d6800906a218dc4f98047035606cc2d585af1dd214942eb8f51086a0dac14a8273198106ce3d6863706a235f47a8858909260dac097845d125201b41ca8e0483571a1c48e40fb8052002407d87a90c7a14ac39681ab036633a42d588d0835707b42d781aa836706cc014800901f618f43d4872d0e9209c4295822b11a216ac2d78ee903c218f467982330c9e1c8c39282a1113508ae3d488d10b5616bc115869f025e20b40aa836c836700a400480fb0c7a1ea4396852b036623442d781ed9cd229b41fe41b38052002407d863d0f521cb43a482710a56107446885ab1dd206cc0f0c357022a20b20d9c63d19e608cc32786cb0e4503ee01480fb0e5a06cc0f090330f3e2f620f0c0291a2e07841b281ed11261a9c033894109f107b626091d31cd20ff414f866283c31a1c1b2868903da096432b91d307f906ce39681b301f600a40f08b61073e224c81988b918c2130474482d70cca1d2c56a8ae314ca27e473d86a917de232c77e898119bd0b5e2608e891822078c74341e181f600a466c90330d0e3cf20d9c0fb00520024321872d06961d243cf8cc903660b5c0f08ab486cb40d488783fd0b5e3d920d9c0fb00520024321834b0e921e7c39690330052190c1a587490f3e33240d9841d21d212e40f0c74b0fb106ce321834b0e921e7c819864306961d243cf8a9f083a43a425c900481f70d7c004802901f61cb422981b305ae0e441b2857903c20b521b2c79f0ed21d947a6836516bd0e46014800901f61cb40d982d708a60d7c68b839083671cb407d83bf001200a40d990070e96155a229c72d01f60efc0148cd908a615e43a58ad515c629945198a1713f20e2415a81f3118115e65698ae914622b3c4fb8975172a211a2abca8f154229945198a1713b60e2405b4453805203ec3968cd900120b5c803874b12c90b5e022835509460ff404584b883c319a4895874b15922b845318a15187a27da07dc029001203ec0d98cc90fb23fac07d8029001206cc66487d90052002407d81b303c209643968caf18c21d2c22940fb83c2021c045872d01f60d7c004802905ae0e4425cc643008a295c1aa8ee90bb63bb216bc72d01f600a4004879f0ed21d942888cf306ea19944da8a65159628cc50b89f913a232320f0c029001207840d9872d05ae3f242d5851f09720db439085de89733e042ef445394c60f2c349443f8a3e120c7d1912885af06cc21f41e18e5a03ec1af80090052078416b839191721d2c16a42d78052190c0228a5706aa0b4c4dd910b042907863cf8c330a2233cc2d585af1b9e3e1c006800b114106ce3cf876907463d342928e8281f700a4004863719b203ec0d9804706ae07840458ee90baa2d3c16b41e1836603ec0148cd9001218dc0f0872d0426114c32785ab169e0e420f0c0fb0052336439681e0836700a466c84b9206609642ab81b31792020a0d9c4c90365155e7898bee89730024014872d01f6336431b81e108a6193c2d58b4f097215e40e786ff0aae180c6418467111e01b22bccc950971155e37f870689732c3c22e808488a7336421fc5af026a185a0f0c41d0c9e16ac0f0441d8b5e311a07dc02919b2002431b80fb199a1074045843f05ae004c09b8b231d460dcc1de8069099a114a16bc4b904aa0dac1b982d7025e1c1c300443f811609644c082a5087e2f2425c443f887e338225ccd5908ba020a21fc2d70f69107631b872d19b233341098fc90b562d3c1c888b121d23f220f0c4c703c10e4620e843f0926117423385fd07220212249c9ad0c0510fe4d68600883b107430185ff0dfe432220ec45d08ce021416b86010723223c35142d792521e3486440fb8e5a18dc014804514ae0d5407d80871dda17645a780ff203503ee1698215039e320c47b8244801300a439e80650052) (q (ReplayFast.packedGroup 6 0x16f43938785013a1b5429f8d710266119423487170e4e00a43978799058a0f94068871d0d4a0e548ba40298e4e16f44aa853f1f5a04cc22d80831ae245d4099809d0daa170c2e085bd0e2e1c9c1f78617025e095438383bd1cb600a404f82bf041207f438f8359094a3bb208dcc3b06b2046a07ec97b1c7a25da04ec09d0b5a16248a4814d013a16b42c384c10e4e04cc6a587bb0b123bf458a815b17ae14fc2a0844901fa2d040b687330bc21ddc3cd916b0cca435c41e904c81fb03f424890291e7a0f7c1f68c0f16b618ca0adc14d013a16b42c481331a961eec58a8efd01fa1c9c29f844902b602040b685df094a02742d687bb029a2c545a081330b1205b42f0879b076a177c28787271a96435c0ba886d0b0e150439980af1bc22bd408f873f06b222fc4628bad175e31c41cd86a90caa446c15586f50b1646520adcdcf18d213dc2488c5b001a1cc420f8035123e303c2b7889718323494462888318a62fa44c640fd810e1b74334878c813b04cc29f846908ca02740d1814d01fa069c0ad837d0d4d069e00887b3034d068e39381330a7e03f4397809d08ca116c0a681a3094e020437f825103a21cc430c899512a9129e29f809d01fa068c3938133029a116c4838491001a3b320d1c14d0266116c23281a3120e11a404386210dba020c8be86a7050614b42c441a38e4e186c381804117ae245c27980cf0e660bc417681cd06b903f604e81330a7e11940a685bd0b82170c0d180c700161b743998ee101fa02b42c2812d00da34a41bec285050631020d3c0c70dca1c0c0208ee1034e0df448b41a38b8617042de81330a7e116c39381a32332323a0d1c14d026614fc22d8465013a129c2e185c108d21c9c36e808322fa1ccc353827f050a0a0c33487790f0e3b3c5eb869105e2068c21a8c3e894f1de4711415b9116162204ec15b013a45242c4415b8b7a1c9c4aa8ee1013904e639f88bf117a2eb459085ed05f6289a04ec14d094e241c3938613029a04cc29f845b013a020439981391682129c39787270e62056a37fd0270b11056e0ad846908ca112470584bd00da011486b8d31117e2eb44e6839b0d5235d469888bf175e1bfc3da8a0a8dff34c44628b43117e2eb469791b10be21f3463b83831af10e6e6c8866510210276398809d0e6204cc29f84651c1601b439384690272129c397845b089205341cd815b10a10e6e310839b1d8d04e6099853f094e119422d814d07f2162409c8129122e1ddc8b54139894e162429f813308ca053409c8e0b1bd904e603686a30271129e37f8727029a14fc224813308d2116c39787d90fc2170c2e085bd08ca382c03684a710a312f401a8045001a1ccc86b91871a62199441ec8bf175a20462f68a410e9e2b22253c1330a7e1194705806d0e4e0534224846908b61cbc3ec87e10b8617042de809f094e191c332828304fe435c7fe895d001a07f42f6823b112e0c245f147e18b8216f4310839b12ba323a3ecc7270b7a14fc4aa8133029a116c39785c30b8216f470589170eca027c3be84bd22fa00d221fc43f12a91ed65208ac90706464a1adc35b04791e36043862102711bfe39385bd12a91be65cc8af514251a46041824d1f9d19a6034806712921a9c264918286d318ec7ae41a198e63bfc4de414d82660da42d685891a961eec2c3869d0a7e322c04f80890a3e14042ee85df09621e6c0a6909903410da629f8369226917ce1a78c7886d30da4393847d97ae184a1b4c1331a960da439385f315b23f643938ac714262b6456f8667135e246409985890c3614fc2c388d5025e112464583671e9a13b4398873306d62a743978a2f17320efc56885ed0d5622445e98b2108fa2cda20ac7310829184e39889548be70da42c38c6502661c9c29f844921ba3a6c645824f01161cc428087330e5e184c34e809f0be62cfc4aa45f38cd234c430c88bf03722eb42f988508c27161c099853f21ba322c39787330e6213b474d824f0892235430d8f4d15ea0dac3b6873f077e199445f88c5117a2eb45a18b210bda2ffc5618ac51216267c4ab8a271582296478e86ab10610da60998d4b06d1162e5708a110706291a1b4c53f1ae204cc232845b0e4e0da456c89790b86170474488cd0c2e3d347ec44b99126185a1fdc7270b7a2c4a1b4cc150b8617042de836909720fea1b4c3690e4e16f48ac436987de0da42c58f510c2604dc1b64613826617042e18f510c2e0264041458b91aa04ca211c42308523bb21b4c72706d219a42de873315ea1cfc45f8bad0a7e11242f68ffc86d30da4099851d8eda23547a643698d3a170c2e08133013223542668f4d1d12185c04141338e4e04cc28e86130f762b941b491028a3b1c9c0998a7715761cc42b28a9c86d304cc34887270c420da4180cb41092104ce30986910e5e1c9c2c48b151dfa161c26081330d8e034438486f9060219f428e86fe82671e3434886130b163bf42c4872f0f6a056c3ec886d02661a2434180808fb3184c87787b58c261a4458a85890c4204d43988fa48f1b1a442c58b150c26161c260852f0b123a4c30983010b16458c3488b150c423e92384cefd0b0e16242608129105645aa180d14106011bfe47786008df30a847b246e98afa22ea351c68d1da51a4e0ab864e8d231cc4309858b0f761c9c7ed8ff30e9a184c2c587bb20ad162e398858a8d0f) (ReplayFast.packedGroup 6 0x43d2181c0eb01e203cc07680e9069e0114181810903321a44634849708b200dc0e68c628d23022c79b801508b20854389806c860703ac5eb82110c8603c41a780451186032420c8459014e07346318c690e6233248728303060b15cc3df43038b62330a075c34f04220c140758bd70d22032408483030c861ccc2ac4303875243e41168303085d1a465eb82110c860d3c67588c2860b2f5c1088643069e01141828ceb1dd919a60148052860b08441a78193118603241824559999243942b08428860b05ec20c817d0c86330c57542ff839a0ea47f8421181d20d3c0228211011203c40778193163a1b0c17f801518a90bfe1a782110326230c06486c301e203a4077804501123ba451b81d705d201b429284e70eda01860308aea84230844074834f008a033405f80c902120c1405382ff095e120c2428c6901fe13961608b3a860b00540e68adb17ba0034182848918950bfe0538459074a01b416382fe81d30d3c022862f0c3a03a4634848b0ab202fc39b873501fd03a6317834f008a3694074817b032602044618487019212c425784e508330e9420c806c8c3b0814160824285ff1874121842f05fe085230ec08b010e0b04121848d085d15661a78045118612c4257819909ca125e1d28f9b00d910a66448aa0860b00dc07f8223839a07fc1204211869e01141768211048610944614211869e230c1a782ef044607341768211008a067c0c98429023a011418282050c3a081c28c84b0860b0c1410a808b054a21ac5498559092e194e00980fe8c5b03a40c98cca8c4318942ff461b819e0d3479a81208c331cac3ed46178ada2a82309c79f0ec917d62b489da8b5b0bb476d80cf050601b22c5c2bd156112e60328a3c894f00a451e436782ae2e320a7c02920660a7c2c383f90b12053c2ec8c65005214fc2a084491916387c27091a71d3614048088283072a106c76d8de120d61d4455b856715321cd42ad8053021612c20a7c0290a7e150464584e1234e053c044808b1e9a0d9c3b0429f894e12e414f858b0b5216b45fa90668b5b352c2ec90568b17162c2d645d188ce193a2e1c75120da22a40d445ad88fa333c73f416182c2057c17c458b8972162c73f857d1a9645c22c5c4b90052370225cc0291ff600a47f6829f0bea16b42e880290972162c89580290dc21d4455b8a2b159a3b144f88567153216fc2dd85210582184c16c83430b85184e0148a0f06221cfc5cb88c503d241b463883db1fee0aa4332827915ae235435045f5853e17642d4847d179a17663d385f48b5b16b42e8c47d0ea244c22d6c5ad1572159c39a8a9a8b5b16b42c545c3805214fc2a0862d1f5a3fdc27486e305061fcc78445ad8e6a16b22e0cbd712a116b63a890c28b1700a45198add1596162c84a831d17ae276a2c5ce651add129e0148ffa853f00a48198557053e129c0148f490f7216a4014858b1ff5129e29f862d08d63eb4650812f0c9d0a7e253829f15be2a242b98561157216a454d429f80523fb40148ffb094e0a7c2d4858ba0be1d4423e429f853e155e014906c88fb00a435d429f80521ee42cd87650cca1da41cf87b90ed20dd414f8557150e257c4d38ad9145623f45618a0f08fa21322abc5570ea22b2a2abcff915ea1cfc60e88bf175e1d447dc8a8f12de285c15682dc894f00a425384b9a07e2b8a253c0291fda166c014853f08920a7e824915f053e1d4456c8a5d060336f45bf8f30853f41248af829f1b261ab41e58ad911fa36f445f88c7175a1f4c77b85ec84cb175c29f40298e4e09942d684b9120e00a42ab84a70601155e01482650f220c06572830122050c5618a89d6860300a425c8621060100a625c82650b5a241c014452d84fe0a1421a40298972162c014852d094e155a2c5c4b904ca16b4483858a8b7b003c42c458b897200a413287910a5a155e398909d20cd14b60148621168232a439890808a1f143c63e4521801e002c00688c889e7278c19889c2897312e481784b90e6200a43a6905e897312e457280290ca512e65e08264894f22ac13244a58c162dec6de447d855a1f321fac19307e910fe1bb8360883f1acc506441583e6087a1fdc5d10de90e6e5c7837d836208521bcca21062228121acc34905d50b2e4178812857f15844a542658e4e00a45ae420986ea1f320fec31715f9069e40781c683470de4204826506c104ce342894516d902763b485d90ec900a6099809d0eae00a208dc7971b2d00a60148b150e4e068c08d809d0d8e1c2420a84908347046c2c480290c42021c845411b823604cc29f845b0e4e170c2e085bd2265046e04e81330a7e116c2e185bd00521c9c4aa8ee11c16463404140d1886a044421840298e4e11f401487270266027406887170a7e11a4232811b0b0e1e648b38c8b0a422fac38d82cb0d49056e0228118823714fc89a80290e660d7c099853f08d21124393809d0e2e03442c38589191614043978135025e14843988fbd12aa046c25880af008a30bc7ed8af50e7e22fc5d68baf1a06155a08dc1a5023500a639385bd12aa2f5c014414d808a08fa068c62901a100a62e085c30052002c0ad814d2299056e01485bd0e4e10fa0a6c013013a1c5c09981371d120fbc1b684cd0a4e138c6aa824a8053170c2e085bd0e4e1e140a680290b82170c099846508b6020c25c914c829b0fec014c5c30b82)))) (q (q (ReplayFast.packedGroup 6 0x3c006800b006a190c4f744f7a3923e1a248c0170e5201944cc40b58c7a02d2215cef9050a112a074c52519ad005e2488691001a002c00780e9002e13dc7a587350b3626743988f870dce1abc007800d00161cfc45e87530ea22df443988650a4210ac3ba44f789221a44006800b001e03a400b803b006a31a47bf8fa512ba15842b789051a4a2f5c6e786a50e7e1a6c0cf88bf118a2c0408f8119175a2ebc5a1833b015e032c6c686bb095e12ac16f85250372070c03684f70c4a36144ce907f0a411a96352898d09223dfc2b78d25001a003c0058561120a25743488541015e032c3e684f906ea0ddc46e88731df21db41fe891710820daa352c98d09223dfc2b78d25001a003c0058561120a3e9434880e9007600d4352833f066e2c046e7873f117e2eb46a58885038644546e184ae8d7711242348c2711091a962488f7f0ade3494006800f00161584482895d1f4a1a440748017006a31a4103811f023a0c1c0c1819b019a0efc6e7873f118e1f4c2058f91081a0dd446e82ab056a352c441853f0eda08ec232891705061a82348c00d001e002c01a8c6906121a444c6831706460cbc4758dcf1a4a1ce408e8f7f019a431a348c309001a003c005803518d21a44441869b0e72363418e83111a4a373c08e8be9006e0334230469b801e0034005803518d23dfc4ae856f17d23492348c309001a003c005803518d20cc418d8d2511d6047c39c8eb881d3124407487350d3503a6348849101d2003c006800b117615f484f8fa51dde3d2a074c491001a003c005803b006a12bc258852b213e25742b98f4b120a11a439c873101d11a6e006800f001600ec01a8fa512ba14ac31484b08d2319a44cc463380ce094c41144938d123c2a215c029077e2e1c129842b00da130432d868b1f9110ae0148f87077e01a46058fc681d3427c7c3849101d61ba4248800f001a002c6c6803b08561cfc319831b06220c744418dcf01d23492215c00f001a002c4428449117e231c5d687d30bda17c43a9866510e63f1c0dc8d8d001a124c248800f040e002c5e58dcf0622070c441823f04820aac215898d07963bd2215c39908561dba316c3cb05f21dd406c859b094a11dc2ad437d808a33cc1aa84c30112021c77487191e0e0df4122462191c2012c11d461da2ba2cd22f9cee91a4e17721a8c7ad06a1172e0f1869a8b93265c01489b68b8f28cc2e2c0291445149e2748b268a1b05f408f44df94ca00a452a44cf86e20dac0bb8e68895b36745e28e0e894725b4548448b9d462d241b6448791261194581447594ca285c7818ae888cf0ddc5d8888688b33d341b6443d948e2eec521442d8ea22aa2211ca550796288a20cc60b154d0e6e8bb806c866724c46119068860719bc61042ff951e15dc2c58ae684e7019455842698d0601b2112c1f305f508460ee806c840310f424041ed8bde1bcc03f826904321ec20f2d1a3157d045e2d88f7482130104079c4650a8d03b60be80ea81a3090c12082c703c901860368b8d195500e6022834f0c3a0b347d78b8f040e064c01c828304ea0a0425182248073011401b82cd069e3ebc5c7820100c2064c03681e501a200e4243845d095a03b41fa843902f6055c08b40ed8e1a1882068c34f017a18b2030c06900d6149c0f284670d3e09cc2564053869e01141cd8242806f00dc2f98045069e047405f8be9019a034402980f3032603b4030855b090a3d2a079c053006e3dd407984cf008a18bc24584b10a3201b40eb82c7171d03ce04580370be6064c1a7804501e6190c3968cf3084610b47ad8b5281e700dc022834f023a03345f48aea80a7034401b8045069e04740668be900a6349c31786430cd23cbc2e28aea80a700dc2f98193008a0d3c08e80bf17d203ac0768333008a0d3c01b85f3032603b45f480eb099e014c07440ed839a318c00640e9808a0d3c01b811d017e033439a873901d2190c334886481d32c74625405381d600540078b710e6a1cc439585c900a628dc7d0841681a300dc2f98193008a0d3c08e80bf019a133c5f483a905fe23a406880ed01d242ec03640ed890a120c075c5c70052172a068c0eb006e01141a7811d017e033426782ff11d217cc0c98483001e0b042428be901a212340f68aea81a301141a78037023a02fc06684cf05fe23a42428be90be6064c241800f05820ea406887a115d503ae022834f006e047405f80cd099e0bfc47483a917d2156c074806d03ae0b1c65c8b8e81d3116425784ab0c82146462f876c806f0d3c02280e9042218ec321866901d62f5c07684cf06060ea417f8037090a2f94175810903ae08b4036842f08b203cc20c84aa86070c0c23a80f381d603c407680e90422190c33484cf027603cc1a780450e62137c16082a304761c4c0e6806d006e116425f8fd089bf31a41ff848907260dc4129825b00da00dc22c8ce288eb0c0c108864301d203ac31d8bd701e203b4320834f008a1a7426f80370d22073423a8fd3076e318c634873119924394370850d0b620c1226fc4cf01d603cc5eb80e90422190c334863b008a00542428419095611641d2806d03ae1c4c8928214899f0d3c06484978332230a20cc475088e137c27d84ce860703ac07880ed069e01141818691090a12ac7cf834f0832230c0cc849688330d3c064810908311a4601b81cd18c631a424484ab0a32) (q (ReplayFast.packedGroup 6 0x3fc2a080cb1ad5072e0e5824483c315a40f044bd9c3e322c27d804516a10ba64ed8aa10ad22afa15cc15705020ba41d941a98a7e1504065877881ff1d1c014903320da15743bb80810ec21e7c0d482bd0e3a14fc2a084491f5a02bc0978137026a37840d287790f0a1cac25e87511532159453982b90e5a03fa3c2c7670f0a2b0c4f881c30be20c7c6b447858ece1d444fc8ae315960c7c33381c31ad217b23bcc46b171a3d3a3bbca5d0ea229923b3ca0f0ea2285a3b0c00505791d5e6858aae8e8f1c9c151c42d1561084e151821283c307844ed47458ea627023a1c6db0dba002a391c67f0cb90b963b482e50a810f1652a83c514791c76600879d1c6e19fc5b440ad815a00ea152cf5f15510a5e15282970e391c7e4c1893b00f11c663338c25116a1f3c0478f971426281c38c844918591c6629f82bc8e2f00a44f542c5858a0f9421b47138e9627e2388c7a70edd1c36565802915491a4e0bf80ea8b733be41d88b8d089516de064833705d90e0e2db83828423084417544218cfa3532168c43308720a6416843838b72002a192c7a91a0909a652685e90ca210842ff846b04d22ba42a08693171509a619289db0a82032c0608268864b29341c1860103721c344fc8d051a9629ec16c832505b620ec5c989350f521eb4571803f14c91c36386870f8bfe1804235846303b2073c036843b887600ea386ca4d0bd21944210c42123651b2e22185050cb91b2636486cb00151c2678a8de6840f1ac462886f08113022410346ed8f8211343ef46e98a7e2a32338c65d0a0a1982261c3e919b509a629f8dad08d6324413488ca897b2a844c483ab8c860eac50b86710dd22a3c395872d1a0a1e743d086ed0e521c2402284c3011212f429f47098c860eac50b872b154219c437fc5f5157d1bb61d58a170c861cac5508671157e0d542fa46e98a66162a1d5c64306961d24395879f0f3a1ba454787290e5a352c56a83ab11aa0102374c79f1b3e2afa338c79f1a0907b6622867103d91b86643836c82ef0dc41b5817707f91b467be85411b5a0316062803a8d9f3bf45a7803a8d03096c1b8445387ce0f9400542d385a6021c229462b93aa15bc54d42a98016082c12b86d9055115d65c890d08ae3271c2ba45238a462a2c2308cbd237a29f2291c52308c232f42bb91bd14d1148e53b855f0ae2428c54e439b87ba002a116c22d08710b0e1a18d21074a0e6a12ec4e90a8906460c887351b99064631586c503220b0c12e86810a521c7a094c1290b1909760c886c50d9e175438685230cba2ac43848efd22fa162412e800b049a01b2367c73515422b9c0c882c30c561b1438f882b0ac215bc5478e0b13b50b0e38782c90d8a0b0c370865a85870b0c0058c571561064631586c515ce1b4416482c30d9e01b40c8800b0e6a148c550856f0bce066c4ed46cf8d0214a438d41918da218ac57386c503221b3c38d419190561c440c885e68da31b4457346e19e2a2ac2368c6c50c561c8c367c52b14f61cd47fa46c38da21b3c00546bb8f4e2c9c21944d589aa31f2352c02915550d6e0148aac829b05341ad402b808a00aa26fc75309bd180e31d86028d2300bc01885f985f624da2dec34f173916b631d8bbe8a630d1c57845218dda103a27bcb810bd912466368a8887571c9c0408541075602248148490875718242a080cf075601ac585853109ee0bac8bb8283008e1d9c3a08ee889ef18242a080cf075601ac2988e850e8a3ba2248c541019e0eac0638b0b0102026401d8f5b008e074417583470c121da43b68d390e8e19943468d2b0ffa13dc4ef8cb5092113de7a08ae289231824514912b11b2236c540884518e21bc42fc43ab80da07c43b6420781160ff2040cbd90f3e020415e872b1a69059e3ba86af155502065e58081171a033c6c38006810302045ec8bcb0f3a02140f886a0810b457448b40838a7e150427486e281032f2c5ec839f00d61d0c2d6403b810a020c040800a806b1a146fa402b8a5619042584017859a1904656400b802e1cb400b800b00561c9c7c3400b89ee349410385bd0016003400780170e563dfc01a8ced092a0eaa015c00b001a003c00b84910e563dfc6c684f71a4a081c2de803b006a14841a683551b9e2c04348909f0aca22ec31e84af089211a444287530e96005c007800d0016215c01581670e522672348c0170a4213dc692834d06aa002c006800f040e16f43d48729148a1d2c63a88dc8a4313dc69282070b7a005c248800f001a002c01a8c690e52047c08e80cd0e96054c46e81a50f4606ac63a8a4489ef081c2de800b001a003c00b872b1efe00ec01a856d0ad222ec05a909e840f005c3958f7f09ee22ec1038565213e1c9c3cf8fc8840f1a4427b88bb0dd6005c248800f001a002c01a8c69040e1d2439687290e4e1cac6c6899d1f0e1b9c7bf847b0d5e15942b6909f1a4a047c08e8495019a060c057898d07fa373c1e5830b19021d440f9852108ce220c43986390c422e1a348c4f711761bac00b84910d221cac7bf85650ada427c69285410a7e04447d98f8c8d231d0c00b44f78dd61a4427b469b80522662348c491002e0034007800b007600d43a287270e561d0c5498fc9000a150442785cd0222178227bc017092213dc4c687271f921e84002899889ef005c394899d0dd610043488b010e5a1c9c27b8d8c8d23) (ReplayFast.packedGroup 6 0x18f43d4852b0a86044c03584e9059d044e2a181130a4e18f43d487490a5620b42ee8115032a066c69380b5001611045f0869f08e5150e3d4852b0c7a1d24293881f0a1304542f341138a4e18f43d487490a5614242a18113103d14263d4863d0e561ca429387490a56142405a81130a811426083808b0a123e0a293c52b0f5218f402387290e5617ca17fc2ff14f502763cf85270a7e175c04e46138f3e14fc3b4861309d201023e0cd050d6e2ac23ddc74f0e521cb416a40bf817e02b238bc71713f1037655080dd14651ed64a68ad48f671b1432e47a18f322c8c2c4858d0a06002a3ccc13516a91e2e1d4820b05d50ec63c58b8d019e0ec46cd478b8f321e2c48847998a8a1e2e23587028f0f1acc596471f8f521d22376c337124d1a26060811c8c5b121422d8e708b97141c28085868b6b16c42da800a8b7b16fc2dd800a87c724d409943e187c20f8c005455787061e2a0bac55702ea00422abc0ab02ea04ea29dc62f0cd113c64fe81331492458450c44b9833e1ebc2de433d867a2bc2253c60103ba075436841338e5204ca20ec0d90aa109f635784f08267129c13e871d026509f65268a4719de292c51e8a430d5e1cb425c8ca30f3e28fc0638a43150209f4395841c8a4f1e7c29f87690a4e1d9213ec02900ca1d1c29d9173013f382c1aa80ff0aba14fc2a09175122e0ae41d9809f04fa2db412280451c3d14ee01480c722e513c618f89a88677067c19d8436854b1904649400d82660034134c557054904ce52591a5005225a2006c133149a003422541339a5a00341478613149204cc3d181fb0eda09a44fe8703098246f467c426985b2327c29d41338eca0036147800d02661cb45244133801a1ccc526867f03f628e42b09104801b28641348a490d121a14520867f0b9e199448b813f001a1e44099400d948e28d439f88bf175a17b446387d3117a2c845be88c518e2307450c89831276293425681fb001a28b47658a3902d213c422a8020826709a45248a190d1219fc51a81330b962932099c73f117a2df42e781fb001a166c0994269922e1e7c3b481570e4e29341348d2c8b9700a44b48a4b0ed20dd4711844b0cca1a1448b8157148227f44c1893b0e4e1ccc5248af50e7e30743e688bf175a17b422482ad0a8a28e221ec157122d04ce2008d2d0ee241b48d58efd0e7a1d4c51c857b21b615844e08a3b0e6a1ce46738a430cd228642568133220211cc4f0873f008a231425984af168614ac21e453b8ea646ac38189fd0c26292451c87a70f4628d452383230e7e22f45be8b210ac228ec39a87391486286426ec6af0c5904ce09988e50b52470a0fdc7530ee241b469691ab03f628fc26e876d06ea0a3c51a854122ca172c26083230a75172e05791650f9a130429dc70313f913761478a350cca030c48b8a411c16270419783d38e7e22fc04dcbad013507ee69691ab0ea61dc483685cf0e7a16048ba854113821304065891702bf404429d400d947e46ac3b8906d16b20f2c3ba8401001a27f451f91ab1a5a1dc4836868905ea291c1e984dd1482172c39f88bf175a311446387d30d6a0f2c4798983127607ec40b881b0e3e3bdc06f815f11ce17f226ec133171606e44dc41fb8d5e0f2c39f88bf117a231c5d68b210fa63ab477b807f183207ea006ca3f235634b43b8906d0d120bd4479898312761dac1478a47146a12b45148f310d521ad426e8665001a245c520813f0e7e307445f88c5117a231c5d68c7116421f4c2f68a2d1d5a3b2c224807f1f1e28e4594845501be0082344c317051e28d232bc0b305bd10f623b843c8bfb17bc2f681bf0dd9172e57a8dba8ab31e6c66a45238a82032c6d68b8d1efa1a0c06041ed80b607b21becced06f913fe01485ca89b700a426d4467805231320f2c1e515cd04de1858466801300a400440c79e3203fa01dc0c7007504ae095803a826304c401d40f581ea00ea05ec0bd00750306060803a817f02fc01d40d7826e00ea054c0a90075004e00980d68277004c09d4011802204ea07bc01101ed12560228b0488c7030c3448c910d0a1b442a0808302ae1a044b48aae8877030c3938ab085af067427f42578e4e3cba107c2d715d1082e21c8495086504b6096803a81871a9401486852349003606a86a5001a1cd40149108801b030c64890e9001a04a412b400d8d1243a40618f150cae0034105853f0bfa06da061c6a51922083c21d84c908c6030a107c0d50ab200ec264820f0a45156664880d50d0a04b42c480290b52156206ac68901aa004436882bc81ab324406a872922ba0192134c5410579095e005825706c90356648872900ca382c2a086a500521a1406a86b7235609a450b46a58f0e1a9415e47879a26324401487870b5216bc2d5800b04b23f343cc8ae7154215846e2479d837221323cccd130f0e16bc2d58c91001609647e685a90d0a1d2c572878f953e15846c1478780521e1c6ef80290f0e1a943c7874b1f6d1e3e0148cd08f1b23e47c28b188d4b324409786a48f0f1a14648812f157a2b942b98a8d0d4b163432b8fcd0a81186e0cf85de892b0a647bb43538e560d4c24a450d86ea35aa24ac19f092a1434727434d8d4a3caa0b7c0cd069a012430d8b030e5605bc23589270f1e0bba3c2ce1f12b2242432d4779861a35823b0c1f3061a3902243c487124d1d1e5eb80648abb))) (q (ReplayFast.packedGroup 6 0x150429f80af089213dc23a41cb800603741d58a170696162c8ae818d227646920c6c8d500d9037606e858a805b018c00187a90c7e00b43a440dd95620374565818d01aa03fa0c6c0030c0a073c0ec86d081bb018c29f85e901fe387c87491751bce46f40058aa101ba199409bcedd09fd018e394858b01fe000c0318acb0c72118c38740638e56162c09b80ff000617a40c683ab156214fc70f85870b1a45d467f812f1632018c06b418d826e1cac550858b157e000c29f85410aca29ec22d846505d2382c679814100da0b1c3db41418c860d5470580450182072c03641378b161c748198ab1000632dc5328abf0a8202bc0a08a4d22ea130426483b513b6063409b8a17019e09cc03641378e5a04dc51942738e520d2c39682ad04e50ed665b871d17ae382c06083b5105601b4164911a828315040a089db1c1620ac0f18b471d660304005825b026a3c3c1b943e98a22328a1c8ce0b0d3d0dfe2b08a9086a70b141c143418daa0e0c369800b0c021e5c0cb91a8867b0c44192c7331445091e2b58a90807b091c01e431f888614fa173c541131d0b562b58992857b00a44a74141957e1cac0a042ad8052000c55f863f0e562a841be85f484e718fc5eb80430d0d00b6001834b0059098e06b8370849304d45a641eb95ce2afc70b8ae7157e384c0f28ae302de07ac12488bd164223145a188bf15d219b45738abf142e37341318c1913f1098e574874f149a2ac45d68ae70b02276c022834f0e7228cc84a826301b20bec0f490331c322b9c2f48609174219a40dc866b01a1098e022874f149a2ac45d68ae70e6a047456a8669174218b40dc80c10cd63f82124cae7157e15cc2c08dcd151e276c5eb873921a908e61ed918b0982247201fc03f0c0907ae5738abf1c2e2b2c0f5853e838307045df421b9bce03ac2c341ef96ee1bda0f5cae7157e385c5738e15157d05be0b7909714f607ac5748ae7157e16042b989db151e352c56581ef08922f5c8bf821396961cfa0f7ca651606285c8bf8c6709f107ae84b8a7b02de2ba45738ae3157e19b456585731a962a3a0e0c6250cd105be558816f0f722b9c1bf8abe82df05bc5268a6515ce2afc50b917f06ee41ec72f8a8e82df1ee40b7851115b905be3dc8ae702de3d24565416f94ca2b8c0b78bd9142d05be33389b712de0c8c39f8d6f183a22fc2248baf17460b740578545055a2a3a094c1570252132405640498502055c036403f839e0764036812d0b1100f636586608007000c1f48048800701240018a170e5205bc532803f0e3a18f4574872d07122b2c56a89f9038628cc5d99157107611245c98b430ec2340401e8477095d00fe0b78a650b162b2c3948ad513f2000c50b8ae3056a00fc6e3416f81fe05bc78c8ae882df01240018a170f7618f43d58d0480071ca400141418ad22a82001c72b00061d1c55840039542000c37f409b8a8214fc0658063922e2bfa024c0031ae500fe0f9830d03861de46d14003813629ec2c580030e5a05bc4ed872b0c2d000e04d8a7b13f2000c571872915aa1c745748049142e0c943188acb03861cac550847b0c2e276c3968a3306a63404532889d175e2eca001c6eb01fe000c56588b1007e1eb40a080630e5210ec0f5892903821cb474c41c19dba197428286e7054e3a740e088f883d7000c56581eb007d0506031803f00062b2c0a081d503d71d04300414181fe000c21d8aca80c703fc0018acb087603fc0318ab1057a150415e81e30181018e04d8618807f1cb404d8a7b00062b2c2c5872b0c2e276c0b787c1142d000e07f8651013629ec4fc80490b9e24844b7821315d21e7c68b828f0ed2388c0998a6506ea285c15a81c3063e24e441d8835175e225c5c98b211096216c031803f0436276c396872b146612b45508c7f03d607bc20380d901c2060c08c87bd0006055c4038829076620cc1318141049210fa109c09b0c9a026c375866d0eb21cac550853f089217a407f8a7b0e521e141738ad4822b0b3c26740dd889217a453d825907221aa436c909281371ca41f4809b0f3e1eb43d482d501fe285c8d28f2f00ca15048ae853f0e5a119422d806d1e7a00ec129821303a206da04dc72915aa27e41f48acb022a18f457180ff0472285c3968a3303e6388c574866d0e5609cc5eb89db01ba026c42142398e520fa408a863d0472132c16ac9f914ca0c7c5718acb15d219b482d4239822a18f407f828f0e5a28cc57183e915961ca44fc8ae904720b5208ac72915aa0454298833d0682285a1f4c7290a1203fa1a0c60906820d7c1f4847305ab2ba416c80ff05aa142621d8637177e09ca1a0c60906822ba43cf84cb800a2ac21a0c6090eb20d040898e98868304cc51989f905b20d043808acb04722b8c239c63d06490d063d6893482ef19743308505099504560bb87650e5a1ca40bb81150a3e14943a481130e4e095c4e283408883346437343418e5a03fc74c802d11261e6474e800a82ef044c0bb8749068229c43938729005a11043a5857888830d5c1f4cd1701fd0016002806486af1d4c0994177822a149408987270e520d5c39685390276352c0328f2e82771a743538067050609e414282f107d20dac267817706e24144496808701522fc409d43e982663a643a7903a859f0dac1f583e9001504562ee8749022a142402341159a4e1ca43958ee88227) (q (ReplayFast.packedGroup 6 0xd544c78d5b06710d56049809501fa17241d5885d081a261c2b9835513350eae07e8ba6852303f414842d583960b5439a8993075626ac1dac0fd012a01cc038806f00a2024c0268097009e15844c78d4b11aa2dac39f88c5118e31c43e986f7081a19943368987202226ca1d5c73513261cbc4db8567133609c419c42d593160b54053897f01fa17241aa8987072f36f45d48dd086ab0ab419cc74b1365072e0e580a712fe17241e5898701fa02444bb809500e601c40378051009a025c027898f0ae615842bd899b132625cc39a84b9121e26ac3578b790e7d072e053897f0b920f2c4c380fd00e601c40378051009a013c1d589b3055a356c4cd89ab0ace1cfc4c988c50e6a31c40e542e79e9a3be2095c12b00d90ab63d38bda814f1ce44c98561131e029c4c382ad12f603f404a809305ce231c3e98b73081a0d541ba8377077e26cc4c1876d06d60db4186c27901050b9e07e873e814f02444bb83390886266c39c89930ade15842b58973131e029c4c540fd81fa266c173897b0622110c4bf42e781fa0f4a162c5290f5e0b141c185e281fb03f44c38317064625fc4bd82ad8e72264c2b082ad05cd03f607e8993061a262c2c1857712e6263c39c897f06222f5c4bd430d812225dc186897f06220c744bd803712e50c3607e8993012225dc1868973008a1f5a186c09112ee0ca42bd897b131e087e46a82c281fb0c2404889770ade15842b58973131e262c01b897b062225fc053c09112ee011465f819f0242032c29f846508b601b405382c703fe466a048c415135e0244193831b065a0cc44bd897f130e25cc07e89930ac215ac156898f131603cc37641cb921e025404b86af0de903f620a89af01220cc44b9832d130e0c6c4bf832712f6101c1da8d6713350246048843b12e502460378071009e01cc02680510396243c04a8091082a26bc18680fd13661cfc4628b93043e07cc4bf88c70fa60e5c0dc843f0e72261c4c9856b0ace262c33d899a887f2dcc1aa83750b3e25ea21dc415135e15bc4c9806f00e2013c039804d00a2072c4878095012210544d7873f118a2e4c10f81f31bc90c362e4806f00e2013c039804d00a2072c4878415135e26ac148c6af04e73a546ff40fd81fa25ec139876b133509ce20a89af0fa210544d780fd12f609cc0378071009e01cc02680510396243c04a8091082a26bc10f81f312fe0a440dc82eb066e38aa07ec415135e085c16c843b118a2e4c07e830d12fe10fc3d1899b0887159c700443f8b921d4c7a48982887736d420ac5c900de01c40278073009a01440e5890f075626cc38e89ab0d5e37fc45a889f186236e21d5c74b0b910d561c48b72861b01bc038804f00e6013402881cb121e0254048830d08290ba6032899685ab15f44cd41cb86a2072c0dc82d5072d072e0e5835505d226ca1c8c58312e615dc1c8898e86ab1ca44d7835512f60c9c1d5843f1356013c039805100e2013403781cb0fd610ec31281c087570eac4d5843f864e013c039805100e201340378df116d6070c1cb43ab864e013c039805100e2013403781cb0fd60eac21dc07300e201bc028804d009e2dac71e8bb718dd0d561a8835506120c6c4bf82ef080f0ab47004355880e0ab41aa440783960ba44d982f104e70dd41d48273130d0ba6027807300a201c4026806f0e9a1faa0e5c1cb05d21ca44d787370e6a25fc4c9831b072e06e42b0856b055a263c4c588d5217903ce07983a487a7266c1dac5730b02263c5eb89728757025404b83970e7e06e4462860118e22f1a174c9870e5226bc174872f136d072e4bd804f00a201bc0388073009a072c5b581c3075507be0f7873e83970ed40e586010186265a1dac97b03720eae1a88327072f1cfc5ba829086ab1cd44c943518e5226ba16ac31b05a90ba6196809501261cfc46387d3081a0f2c16ac73712fd09ce39f8ba916e5072e027805100de01c4039804d03962dac10b8095012e1ca439b8735135e25fc4c9831b0ad6262c31489ab0e7e23144638c7117261f4c6ff86f701fa0a4433681b9136609cc17882ad8ac215bc4c780cd12e509ce0498375075214844c341cb8c4618944d781c193161cd416a4137a30a40c207dc03b0a81014e3ac8cf71fc23cbc0e58053038204da029c75919ee3f841398f2f055a014c174800315ce03ec67083db21d23e1a174c00315ce1d647978fe119ee014c17480fb9ea211f407d42e98eb23cbc7f080c319ee09cc0e5882b05d20d447b28cdf04b20f6c1b54351899241a41ca89010b0d0d0e061918113c90ba606b837104f227920e5c1cb1e5d0ab62d783dd188d09ce0298da1151d07062608f5100da08e41248ce509b5014e3ac8f2f1fc233dc00181c100a607ac41581cb825e0e5c3d0405380a629ec0018ae70eb23cbc7f08cf703823334874800b07b615ac55089810caa46f20c8c3430fe5014e67b8fe10eb23cbc0e0866500062b9c02989f903222b2c60c8a170c2a276c19883d2838308e409b84c1098e3d44124800a8323030c0e040538eb23cbc7f08cf700062b9c0e58abf03d619041668e5303223d44890827307b6014c82542739ca634720e5c7591e5e3f8467b8ccd21d23e1c1ed88d512390376163806c80c704bc3d0402d951e41cc001c58b000603741d58ae9005a2b8c6a58acb0cda018c1a88a6503961cb4519830b05b2) (ReplayFast.packedGroup 6 0xe4c242848900160f6c591836b04aa035a039c03300522f5c1828cc8806700cc1a28be5162e0ea41a2873d019201cc1758f530eda04c42c3828316cd01ce58b875902620a7a019c073068a19941d4803317ca0bac0648b8d03721cfc45f8bad1e5101ce1d4876c806f027c079873d15d600dc1a2819f0f3601ec03983a50a4a1562039c2d1041601cc219912507061782098c3a9074e35aa04fc09f01e62bba093ce23085903ce06680f31ed5027e04f8bd701fb2a44053c56114fd027e0cf80a719860e9475e809f01fa3db400540fd874a09248d2409f833e029c66183a51d7a0d140cf8cc3074a027c8d240a797ae1cf433d80a7053e0a3c83340a78e962bca04fc3db06d60a542174097946202463a585c680672f5c019831b0e1600cc18d809100623182049c19f068a0bac0ee8cc31edd0246019831b0b8901ee3cd819f06a60b8a039c43904fe0b42019c03717ae279c2b0857313d227b40cf803113ee1c4c3cd85b30bc100c60cf8037068a1e9c6bd878a805f02440188967005e256c0198933062201ea019c03300e604c2048c03112ce00bc4ad873f117a2c8439b869080f71cdc49b40738062259c017895b0ade1cd44a540718f2210ac77c8bd70a7e382c0dd83b28067251c0188967057e00bc39a895a806300bc394895a805f01c44a5872b12ce024c018802f012e24dc03d896300e600cc4528311062e0c6c18e8849126624fc497892b05fa00dc49d89430c2a15dc4a3407b812e24dc03d892b063a049a03dc097126e01ec4a9812706220c5c18d8933127e24bc01b809e80f7025c49b807b006200bc07e8847118a0bf449d873f06120c4418b831b126624fc4978393171101ee053893300f6259c0488152813f15f44a14091813e1e9c3cd809112d5054e4a985730b02251c098cbd71255049e39f88c501fb2d0c61c409f80f601c44a58031005e03f404f88bd1642025c2fc40fd927e259c18b8dae814f01ec4b380711296029c1888dae814f01c44a5809f117a2c8439c8690806700c401986af1baa1cfa04fc07b0e7e259a04bc0711c05025648d825b0771024e15e896e80f701c4395894a80e3253c038896700f6159c4a9407b80e2259c03d807112ce024c4b5802912de15240188033012a258c3578611057e22745a18947175a23146a5853f0bb2255c224893f0bda314c3a9866512662f2c49d409580e2259c049896b0f46454c7254093805202463a5896e80f715ac4a14071805225bc304807100f600163cf800480cb1ea403285410a5620b40d9815304663a0a038c02912de01c44408b4300e6258c38e807b8e9625aa039c03100664712038c02912de254c2ce802f00661542037c8d50a82179c03680cb1e21014609680ac809f049c6b5404d84b6094c0988127097e01b201ccaab0e3a2ab2013c8e113f6197200bc5c90672009c00b89af012225dc0268997018e03fc1f4803912e61d1c2ae809f1e9a1d8c2a0809b1822030201cc0391326005c4d78997009a03fc1f4879f0ad2266a026c027002e0ba44d74039802e1cac4d7402786a2005e01c81e901fa1cfc45e8b21014e25fc03d803903d203f4027805100de01c4039804d0e7e23145a180170fd6172460989a3118e1f4c1cb8987004e26ac04889770e6a264c2b7856712e612e44cd401781fa1cfc45e8b21007207a4053897f002e260c59e85c8802f03f401c81e9014e1cfc45e8b2112fe005c03dc3bf05ed005e027805100de01c4039804d01fa00e40f48017121e2e5c35480a717de260410a4017804e26ac07e873f118e1f4c362809112ee1cbc39a89b713260e5c2b389871336005c0e5402781fa013c028806f00e201cc026802716d61cfc46387d3117a2c844628c71012a025c37b86650cce19b44d389b30126268c39789b7072e261c07e80a712fe00e40f489b7167a01ec4c1409384e61aa401c80a70c120a5a013c039014e03f404989ab03de070401389a70e7e23146388dff0d520a5e14e865c804f024c4d5806f00e2013c039804d00a20704487803903d2025404b86ab004e2caa0e0c1c10e6a0d544c941ef8cca024c4d580fd012a025c0f7409380e601c40378051009a013c049867d0d1e1fac3a689b281270b544c383b5012225dc31a803903d2029c4bf80fd012a024c1a089b7052e0efc206885d108a348c5e7897a86830b544c3809112ee18d41e98e8f12f50a5e3cb82970aae1b341d5821485ab0ed404889770c6a00e405387af080e26dc16a8ee3052e1b3410a81b106810b560488977076a1ebc20389b705aa0e42203c3b5012225dc31a87af059a2ef4203833887230e444c544078d1e2c9c60443d3807207a4053897f072e0f2c84d885c876b266c2b98db1131d0eae0d88600872f029c4bf80fd012a024c1e5840c86ab15846a5898e84e703f413942d58c8214ac6498383002e1b4c811800a85230b3416a40398b9200e43a98982839715ac4c5403983960efc048897705221cd44c9856b0ade262c4b9862f076a26ac30f803906a90a460e583bf05220d564c380a712fe03f41cb429180de01c40278073009a014448781cb014e1cf41ed83dd07be002c4db873b052226ac1aa899b0f5e20821aac09112ee0b342be8581131625cc16ac34f1e0d072e07e809500e601c403780510126013402781cb05aa243c2e4829113560eac42e840d130e))))) (q (q (q (ReplayFast.packedGroup 6 0x150429f8e0b0f72119422d8b3500da0304094876c81c30cfc461408d9e5e1d5c04689810aad02363ac8f2f0eae25a41f883ef00161b6c27683ed14460f7c52a83bf12061d3479680050e5e1cc43bd8aad154e2a4488089eb011a2a94071834d01c2029a071c67d0c6a196c27d871a81c31d64796874d12060efc797896907be29541f68a2307e20fbc00584ed000a2ab43978aa70e622a440468aa5220227ac18b873f117e22f44638baf16421f4c17c82f71dce128c07181f503ee050403c8a07101e0e240e482da811b0c5c6de88bf118a22f44638bad16862c843e982f905ee023407080e303ee20c403c8063101e22bc360866d183a3b9c772813b1dd507063988a9080e701cc40c81f883772c9c38841b38c3a30220d5c17f1ac5062e3338a58804b0734012416b9c16245a0a0c0cd0692076c1774119838a0462094c1ff1e01049e4e7856f1529021e09a80871d460db412f8129077903fe5738b9715a903262d5858709f6177a05bc6b319e9027606b858c810334bc4fa816b145d00be3c98bda800b050438e87270e5600140178d2b0192000c396872901fe34b40408aa71522281c55586af1e3229542118f3111b2211444f88d30a9a2eea01cc387031500be0178141051e03fa017c09d000a29fc01781ab000a032439380030e561cb439e8a551522108c0a0879f0072049c503827d13d633cc4e580b706ea2452093c727000600140a0879f024d06ae04e872b000a2a440028a6b0abe29fa0bbc065001102763938003000a027438e8f2c813b02740a0415383e201b204ec1530a821e7c30987650ed210f404e4153828215043cf876906ce1d920a0c00504ad00be3948005154d005e01780170f0d04ee00b802f0bf904de00b81ec8263005c181407d802e00bc03e412d805e005c5944113802e1ec2083c0170f85035600b8a66818f00bc00b821c816b005c2cc40a9802e00bc15b4093802e00bc78f408d805e005c78e4085802e00bc3e34021802e00bc010407b805e1f1203cc02f002e2c22039c02f002e1fb2032c017005e1fa2031c02f002e1f2a02ec02f002e1f8a028c02f002e01e2023c0170f9100fe00b87e48077005c02e4033802e1f7a004c0170fb9001607f803f0e4e000c031803b000a01441ab4005808e00fc01987290e5643a4004853f000a1c9c27486a7050a01943738655054e34748ba4065807e00cc3948005008e1cac004853f09d21a9c13f82850e4e018c01d854100061e144ac81411bc21e848d5403b8e561ca4004853f22ba0d2c01d84e9082e3b3a01dc34b0e561ca4004915d006643a42a080050e4e43640f184670a6200ec26081cd1eb63b6c22083b880c7011c01f80330e521cac87480090a7e1504002872700c6457403281e308ce00ec260806d03a211046c840658e4e1cb439484e900da0a1414182eb068e04ea031c047007e00cc394872b21d2002429f8541000a1c9c00187530266333400582591f9a0144274806d050a0d0c68e8bf1054e2522028c7290e5643a40048ccd001609640198541000a1c9c0f18467206a3a7411c865d0982122c02484410151011e01f80330e521cac87480090a7e1504002872701aa1adc235870f0c0a129c49480490cba1b9c74e91a480671cac39480090a7e00cc06a86b71b5a11ac210870f094e24a403d40338e561ca40048033035618fc38f8065069624f2019c72b0e52002429f80471c1601cc0198e1c808f1cac39480090a7e43a40838047016a24f470f915d1bce1b245d5403f8e561ca4004803f00a21c9c07f88d500c6000c3a3874b210d018e042870280a31cac3948009007e235407f87270006018c04680510e5600fc39380930f7e1edc2148cf303c1024e394872d0e56002401f808d0c860df40499086811b01443958729001200fc46a80ff0e4e000c396808d138a018e1ab8063013d023639587290012150402880ff0e4e1c7449a8133026e1b2409a8f0f091501463958729001200fc46a80ff1a961c9c0638051011a24d40998f510a8204c43d08ced1bc1023639380c70e521cac004803f1a9603fc65b81312349014639380c7007e03fc8d2872b0e5200241a3808d018e352c098403f81fe044c39587290012030c302815303c62d1c10d84c100da00fc06781d500a204b40768588807f1cac39480090226030c0a98b47043613040f18605007e01b439381df07c63d94097869311f1054e08980c30c0a1c9c0ec81dd04ea074c1408b2504c60f8a09bc72b0e5200241508fc5025e32143d0411382261c9c3df872b0852000c2b2915a82631cac39480090e4e04c403584c10b1a3d94233821b19fe141c2748b190a8a2c3405441318e4e1cac394891d07b60f740058553098e4442089c72b0e52002438e80ff0a7e387c233858d02171a3404140c98e4e000c1ab872d012628c40648a2300c70e8c03140c98e5a024c51880c914461c7439480ff122e119a064c72d012628c451180ff0982027e351806c807f00fc0ec81cf01da161403680c50159024e393874b000501ee0bb865d0d9204dc3418708806700cc3644073835633b408940378a161732019c7a90e3a1c9c0ca85e10b5e3cba018c0370e6a0d1401b80730062067c5eb873d006616a43348cc3074a024c03d911705da042c25783b7237901ce0398033806600dc3988f2e80f700a401b91a50492) (ReplayFast.packedGroup 6 0x38639c803081631cc455840a3939600145568a552006288c18e819113d60894050c731094501ee0028aad0e62023a031c581139501766a58aa4807b10041af803d078a0f0403140478e72023a01fc0051aba2ab201ec005155a063c45f8baf17ee06e43a78aaf06460ddc16e88c70fa622f459088c516861fbc5d680e706be3b5420584091a9227ac157875504d200fc5528b6d0d0a375c313863b154e29ac023803d06c1011e0a1815d01460494402880100ba005c23c403f8306050c1bb8903037e00fc0d7836102ba028c0928803100a1ffc03d8047026211342f6403f800a2ab40578323120620a441387f5007e04c42f6844d08a201ec53580a1016230344e580e11445039e555835f01cd063e0028c531559061e00281d081cf28f43a78aaf01ce2a8c3d18c7504d1039e0fb8005155a0c8c2a4873f000a2ab451e837706461bac45f88bd118e2ebc59087d317ee0b743a9818715621ccc51183c1192e303476a84091bde086400c80a101ce063c41287fa83ef001455685cf011d01f603e896883e71d640f7c7331e5d07b60028aad062e357a0c2c37503720014556857b139606142cf8a22830b0014556857b139615dc53582f5006229546de88c518e222fc5d68903071a15cc137866d0cee00cc43c81ed184a061463e41ed86ea06e41ac89ea83c30014556873f1b7a0c8c1978a23140e272c5eb873901f9077e0148005155a15ac53581dd8ac207666a58a7e83ab2fd455741d3945e287c2bd89be83a3023c55641cb8cc219744b885051869031629f854108ca031403640bb88d62c0a05bc22f09e500260048005155a1cfc4628c71016e231c3e98b4314fe16542c989031b96051c0e480331c6a0acc358840f00ca201c2bd80ba8393182400b80790de213bc20c4147918e1f4c45e8b21079205842054009800a2ab40048a7f0cca1d7c336873f117e2ebc55289eb000a2ab42bb853714d618ec74782dd140d02365e886f080fb1d647978d0b0f2e1b1c046401f8af629fa004c1cb065a0ad439f88c70fa62314638801b00121d6c612401b871a051a004c32d0e7e2314638801f056a2e4c00d8009079e0f24031c3251561007e33984d48037006c00f822080130a4c196873f118e1f4c4628b9318e20ad46e581d100a20174031806510aa202c43e874f001219d41c58c7d0e9a1d2c207851700fa0f5c05d81f30391074635886b5154e073e3978ab083970cb439f88c70fa60ad43ae840882f300cc0bc41c98662362a0dac00515a106961a78cc6832b069432f411f81420be2077c19501de047a009c01303890696263800a8327051401dc517007621f20bac15102e905ce3068e351dd5057e1f383f4829f0d14179414182820a3c1d48f6b1e3215fa003c6e5051e3c646ad8ff718b21a1448b868b1a42033c161841b000e237c76f4141851e3c646ad857f0252098209ecd3b1a5a2932094c14102d61b941478f191fee04f40948a3c828305ac372828f1e321db42a08ff706ea02bc0a08739126a13c20a0c34f18b23c643b6853f0a82109c593845f08d613840608661143a06d411e87350c8904f609e813b0281047606081c5023905066b588d5164d04f6372828f126904ee065813a8253382c8ba8d6b09822c9a071c157050a054a064c0e30e7a1db40648575019635ac59a873f117e2eb47328bff0ad629cc5378d6f14e9049e5658add1ade2b8a064c0c90a7d03ae2b789ca8193199407184490192245c0658213024d032622d84e90892023c3b487a30cca038c77c8ca501d61a840608279028204a406087590e7a08ac09e814f059e172c064810f0e6e19a4258414188923be428f85d51916161c0a081298e7e22fc5d685ed12c103ae093862b1ade2a642b789d281c702bc39e80e306ea055c6a5853f1efa15d41d78523194238ec3e68a0481c71cf46a5853f0aea148c2fb876c811f1cf45758af9011e159c0718d4b1565038e39e80e312a204a40758aea828304f411540f3864e03ca09dc34f092d04a639e8aeb0a7e1cf44aa8aeb02522be423291968253023c2b389ed154604a4014808f0ace1efa094caf90e7a2bac6a58955008a04a429d853f0a82116c060813b097a086c6938586827700a4033806b122e09446c8876502be08d43d987051dd104a66a1808e81c71cf48ac8aea811f1cf44aa8aeb15f2023c2e08a210622352c0718a951aea04a2071c53f0a8202bc51080e308ca050409d919682830c446a58a9508922a6c39f87cd117e0dd45d685ed0cca19b43b68a9e81c71cf4071413b85920114188873f0f9a22fc45e8375175e2c8416f81b9171e08fc52981e907120f5454f8aa10d2e306a094c9e901e7070c5c240e38a762a42047c73d15d614fc07189e901e6294c39e8af915d611a404740f38e7a2bac4aa8af9025203cc4a8412995f62a5439e80e315d627a4075c3271c19023e54a8541011e22fc5d7832d0e7a255457580af019a25440e182de81c72a4439e895515f2011419f8aeb1c1614ec07580ed01c6002c077849481db011419f80ed00da13f422d812903fe43ec3444129848209ec12140ed88ca146425940eb8406090c15d818c81c71cf457c853b15d625547058045067e038c00584e50349038e57c873d12aa0cfc022853b01d600a45508aeb0326038c64440eb9a4e03b40758173023d038e022833f07f2)) (q (ReplayFast.packedGroup 6 0x81436c8021004e0532027c1810ea628f47a6804e81c30dd40028aad003e295418b80c90a81029e0028aad003e29545118317002e029c55785df0bba060c3c8873f1562231c21187d30ea2102c55483751faa35aa053ca231a962a9400f8a5500122aac00d8ab10f2e1b34649855680371d647964017802e01f400d4021813203ea00dc01b155d005e00b8ab10e6600145568021152238ec00f8a551556288c00d8aaf00122a946a58005155a008407e401b802e2ac4010801b152101c677c844b01c6150200dc01f000a2ab42b0856f14fe01c44e54017800a2ab40108a910ad629ac3a580a7155e006c00b853f08b61d445548d2d17de3d8c06240a381360302045c2cf02ea0dca010c5b315623cb4010808b011b1dac503408b8042007c52a803d04e228f2010cd5f0b662ac400f8a550796166c01088bd16fa028a00dc59b003e29540028aad077e05fc00d808b01c2023455885cd0e72288c18b87d50147059c051408d81c22aac00d878107e60fbc5118a3d011a03ac552408d811a052a075c01f14aa28f401e8a0700122abc711826881c3006c1df8005155a03843c083f3144603ac535852b054a1cbc4f59101154d03ae0028aad01c216cc12340e18036022c0bf85cd003e2ac439c83f704e23cb200dc17f077e007c1c185b5193a0ff4548801b155609c4797401b8b36006c00f8a55000a2ab41918a0701c2029a00dc6eb000a2ab4558873f117a2df40b3801a802f005c3c18ab0811b007c52a85b91e9200de503803d1479005e00b8d2c80430014556801f1b7a295200bcf2d002e14442164017803e29540028aad0efa2ac409e8f2f085a005c1968323065e27ac503849d1395005e3be8f2f0f462ac4354859b003e295400b88bd16fa3cc451187390e6e25c401b401f803e2ac401087a71e59008600f813d17b63cba00fc01f000a2ab42d98a9101d604ac00f83830dbe2a9c0028aad05361e243cd86a9033e0cec21b8a23069e3b144f5401f8042281c0028aad011a2ac419e808d156204ac0cb8aa5000a2ab40108a07003e2aac0b98aa70e7e23145a1879b0d521ccc511841f1d8a041c557815f0e8600bc134415f851e08c2083c9eb000a2ab439f88bf175a31144628c71175e1aa420089030cda393468586f30bda134c36d86dd0556041c005815f071e272a0cbc08d156200145568731152238ec0468ab10e622a4400281dd155905ce0e7808d9e5a2d5c0028aad0042281c3a58aaf0f4e023400b83291c8e272a046c74b155e02340ce81a6811b19943a58aaf0f4e007c555812b0d522314638808c803f04ac00f81730df61bf43d78695166a2c9c0ce84350bc60646153817f0a16002a00fc173000a2ab40c88a6b0a561ebc66a89cb1ab6007a0c8c191035e065c00284990c9601f455787af0ede06ec2948725084a39820d7c005155a06bc25c815c835f01f455787af0ede0e640dd812b054e06f40e481af08220b140bf83fe839301f455787af08261dba0dec07d155e1ebc09583e10a161dbc20981ae832f04ac361819700fa2abc73081ba835f1ebc41b81ba832301f40ea417380fa2aba095c12b155e0ab4134812b051e2aba095c7591e5e342c0b9879b0aae26044b4404d84b2094c026800b0976131409540dd8f4e2c9c35d8431033a03720c2ca6b0e72091a0b9c1731e5e06140c88ebc834f245c21641918f4e41da0c2c173030a04f40c7c3db073506163d3851b164e1da20b9c3df07ce0f9451e800b029605cc28d8b271df105ce1f283830f363b442f1414b8e9e2aba010c021155601f40a5415d8b06272a051c735154d00860a587591e5e0084552873103be2a42010c005155a052c01084010e7e22fc45e8bad16421cbc5538ba1037225a41c98e790145052e2898aae822701ac0a98b070a7d02862928cd4804300840508a7f000a2ab40f98a23063a036a073cb1b01f503860028aad065e036a050c0210142001455685610aee15ec5488a6b01c2272a050c005155a29540f6837e804300145568021140d00fe01f8aa280430c440f98a2280371cdc5534017800a3922004c005155a0c5c481866d01ce049400d873f112e31c45a1800103ea22fc45e85ed0bde310c30788cf164206f417b83c9002e219c05088f50012136401085330936115a050c38d080600cc26986f6804319b40028aad01ce31c463e89eb0dee225c2f7807f0042281c0dc85ed0e962ac408988bd16421ccc511831705f60bdc2018009132a0282089c005155a31ac29a89cb132a29fa073c8c503c1036e5eb89ca804319b419181bf1839006e0028aad0cda36f445f8bad024a17bc4628c711686081c14588bd1642233c18b8903003631f437b82b30042136447a82b10806281c0e380e705f220344e580db00c900863368dbd117e2eb42f788c505162d0c63888cf062e044c3ae8147039200840d341138cda23d4158838d0225006e0028aad0cda36f445f8bad024a17bc4628c711686081c2f6828b117a2c8446783171206134c00d88f50cf20ac41c6811300662d141e48078803719b40028aad1b7a22fc5d681250bda134c2f788c50516231c3e98b4318e20c5c3ae81470392203c40a802102e600243778533081e006c2e98596804336f44628c710cda2d0c10388bd164222fc5d68317188a13e40a58020824b2a9c3ac872f1e5d039e0c28bd714fd) (q (ReplayFast.packedGroup 6 0x23e482888ec814f00140538ae5015a0364469884510ba102c08289d9038a1e3a053c0050f9a2b92051c005142a2b941ba8e58813700a48d2809b0cb20dcc0c885888137163c01491a50f1a0272049c4c90b19023645f88c5175a2d0c2f684490665022e09a812f09921a9411b918b00da12dc005407d800a00a48d2812f01ae078c41580c30cca1b3c264813515ca01ec546807d153e194c07c8fd70ad62f5c8748cdf14f20a1c12c853b0406011419f866301a20b4a03ec00509922b948de8555157a24c42be845b14f101ee002802915d22b94299857320ce46f473f406380c601c639c8a3280c72ba40318ae31ab629944ed8003062e2f5c50b806f117e2ebc2a080af01960b7459a8c1e80df1cfc001406393b62ba4001873917ae285c84a80631596150405780cb0f9a2e3460f4063942e17a437589db15d2000c2a0853f015e032c22487cd0a1a049a01ec22d041500960148024805f2e0c003402781ae001a00dc0c70616103c1e3838502ed00460998a488007000c573400981461502003c005155a0024551801114aa006c5578027140e00f4191802f147a22fc01282a30ae615f42c0808f14fe29ac4e58511000e1ee40b58fb5154a301c0e189eb0c8218b406081c502b602b40b6846c809f070c60c80f305b60524098403f8eda3dec7a640378bde2ff4096402f800a2ab40088c5314a9009e0028aad00122a8c2b9858101b629fa00fc337008216dc1084011800a2ab40048aa31ada006c557801f1ab60014556801100122a8c027812900c5007e00d8aaf003e00bc151401f9ebe2aa400d8aaf0dca04f200dc759004d00460028aad0012023c6af82f500122a8c0028aad002200c40314011801200fa003c0251e5e00140048011027a096c288800707b20fac3dc86c90e45001e002801b154e04f400f88bd16fa23145a1851104b62ac400883bf00121cec01b8aab02ce1ee45dd859b07ba001c094847701ee156a027c009030d00460088027804a3cba008c027004a006c0088aab006f19fc330865d0a0a0c7a00fc005155a002400f873e80232ac43758d2d17de338447c897107460042013c02504b604f200fc01f008e288a012c00900f5007e0028aad062e0c7418d831114aa272c4f58a07075207340a7401b8012001455680178e6a023a004c01b0012357c558801f004a0bd400b8037154d006e3988008802f1cd4004c005155a0dfc0028aad003629ac00480b1048d00260028aad0012288c00d81848013007c52a8025004e2a940048aaf0ea22aa400b8a07009e245c5e58d2c809f005c503915d14fd005e00f8a55000a2ab41e58025062e009c552873f117a2df43a88aa914fe00245578b21117e2eb437582f50036005c2e78903007a31144698a3d01b2013c6b5805d094613742a0855b154e123c7bc405d80d2032c2a3809b08dd013e45e8b2111a6231c3e988bf175e0dd47a6840b05ba051c2688103028605e2013c005155a007c52a831714fe009c503803d0e7e28f445f8baf0e961d445578aa90d0a2e2c1ba8f4d05b611ac5974027803629ac0028aad14fe2f5c0ae4025803e2954555807d155e09c451e803d0119006e53f8017004e2a9c012804f00362aaa027c005155a007c52a8a23062e1cfc45e8b21006e2ac402787311522017451e803d12fa036c503405d8d521aac554805d07e20fbc34d851f00ba0fc400f8a550ef601c40378aaf09260024552405d97de2e1c1298098809f0014556801f14aa0c5c39f88c516862ac42528c3108ee27ac0e0883108fe240c0028aad003e295418b873f117a2c8455881c1012628f42b789cb008a03a41738aaf0012017201bc005155a295451183170e7e22f45908b7d08461abc18084a505f213742a78a90804b009c5538a7f014e076401280370eae112c55887530a3a28f201bc1ef154e009401b844b01322ac43b68753147a2f2c7a683a304b63b74232891b039614142a381b717da1b9c4d281e7011622da01bc01f14aa01ac03381f3155e35ac38183a1006d009607080250d1a0a1413c8aaf0e96013a012c0e1154a2aac0f78665000a2ab400f8a550d16245c3998ab10d5e02640128c2913d5026604c80c4804b001455680e30a8e00942248a07045217b2071c6e302ae033c340803681c31a74652815308560a8a027cab10e9e3a0451e40278e6e1824013862f13d604940278aae804f29fc01380a701c2007c3048125155e005c2258ab107ee1d44554876d03123d341fe8171198503860028aad003e2954511831715561cfc45e8b210c12049455783bf0e6a2a4407087511552245c8ae816b140e235c4e540e18c12352c5528125155e2ac477c879101c603ac2eb8546814f005c00dc6b9155e006c08d8ab0804f007c52a8a2314fe352c552802713d6013c557800900fb01f4555404f800a2ab400f8a5514460c5c00b86b915561cfc46288c718e21f4c0e7801f14aa0ad40028aad14460c5c00b84231aae10341ba81830eda177c332850e804f0014556801f14aa288c18b87350c12049439f8aaf117a2c843978ab10846009c06c8fbd181a234c51e8b9b140d009e6a58aa51446029c2958aab0c12049455787511552009c28880ea804f0014556801f14aa029c2118d4b14460c5c39f8751155218240928aaf118e1f4c292851f002e1cd42ed80e108120aac02789990552) (ReplayFast.packedGroup 6 0xf4012809b03420374099817118c200ac094915e8057026c0d0802b00922892009c8e30025037604d81a10056023a024c57302e900f6099808101360684184802b0c820a4402282cd048a06c451280450136023c2b98a1f0c5a0472015c081008a026c0998309033e00ac0ae8121007a149406e804914661e6c0ad8433058e055c7a883ba8093026c0ae851f005600f4040804502662fa40cf830902fa03c4024800a82fb02040998309008a2fa40cf8eed02fa3ef40e5415d834204cc0ae81cf02e10126160804882bb0684099815d07063aea0e7c19f19a606ae3d385e6809310dc3d38cd2807b0c2404080450266067c0908be902f63bb40d5804916de12ac30d81710b6216d4669848d05821e9c7d9803c8093020409983090a4a147c0058453058205c4246803d848608ec0248cd30f4e00f20d5c081008a0c24099819f17d205ec77684890aaa002c2468453058205c412184a119a61e9c2f2402b8342020409981cf0a2a00ac0d582908417028c3b442058f6a2b8a0fecf4f03f507de01381ca83e7070c00541ef8386177a0f6c30f010d07ae2228df883cf15b404941e586ee0042061c2ed05e2076c06141e383b645a47bd8040817702ec00f41e18236352c062412d825a07520efc54103b307740ec853e83bb054c8a5800683b335c464591070395075600181d18ea202720c5ca5f031629720e7c1a1097202020aec0810f360f94160815b86123a840d040fd83fa026c18980be81db1bcc26b86f481d304cc6ee814f026634cc0ae89ff0652270c07485490ad6293c3208045005614ac77484831a1a15240c0886101d903a60ad89ff0652270c699813302ba053c18480e901fa377402280ef001615240e7844903a211a40c041d194b6297c52c81d103a7070c0a941d1804a06f44a68ef314b9073e2a4851f0956120c2808d0d02a503a60e789ff0652270c6998045029e11dc07484df146a003c1738f4d14ca1db43a8816b14b9073e09987390301015e02284ab1ce6149428f86211e9a0b3a02ac05700a9001e2c6800683971624003412f825e001a09ac135000d07262df8006838b16bc00341c38b56001a0e0c5a9000d06f62638006835f16ec00341a78992001a09bc4c1000d015602a8136833b1ab438c419780d20b5a0cac7a305c90646822800283131ce40144187866a088a0c2c63b1891013612d804c83070de404841819c4e029a0bfc227002105e647e809c82ef28040494175a19e02320b9cfcb013905c684a800282df418c04e416da2fe000a0b3caf70135057e711800e81fb04cc69989ff0652270c39c8a53040601140ae830901fa0c1c2b08a511a9618842a0853f0196116c0c6919121f503f614c80fd0485057639b813282b7293c099873910d1054e2c3800681fb03f4003414f811e1ce4099414d8b7a001a0a5c58f000d05268958b9718f504f63a98010800b00140e94133800a1be2040c005010103fe00280fe825b00141ad412b800a05ba092c0050ae9046e0028570820f00140f24105800a4022081c005051903f6002866881f700145cc40f9800a439207bc005197503d6002903681e700147a240eb800a42fa071c00504c103860028ff681b700147ee40d7800a0832068c0051c510316002857e818700141ae40bf800a27d2058c005157502b60028918814f001453040a3800a1ee204ec00515b1026e0028a2e812b001456f4093800a29da048c005153902360028a8a811700145094087800a275a03ec0050c8901ee0028ac680a700143234029800a2baa00ac0051ec228bc18a8a60801f003c3ab80292065003e0038029234a021c09a800f01ae096c00a8663170e24945f884c7031e2fb41fe4015810e00a48d28135001e035c09780150caa161c7c28ce1050a020c03d401598222d1c036800b0c923462007cefd000a00a40078003234a021c045809315d2132409781e30cca20ac1a681eb00a6337c532825906ca198c56a86a918521c5c00a873f1b7a02448bf8a33050a11c200ac665099223140468b4300da182c2748dfa801f00a48d280870116024c2648015026a04bc3a586cf03c61994415834d00fa22fc4628bad168617b422484471a1e11dc0078bbb04b20d94569407d800a00a48d2808715ca0054367807d026a1cfc048830900d641a42858191186a3cf4183891306223182049cac90e961c3203dc0050052439423e8cc90e9601ea048c4c90b0e001401491a5010e04bc03684c903c613a487280910e9601ec374409180da078c274853f08f9021e0498029234a1e8404d8029234a02743a580a3012a00a48d2809b013a1d2c051800306ea285c04380a701620242043c029234a026c04e874b0146092c36784a9015a130c005817f02fa021a056c00509521b3c014874b142e299404880bf00da055c05680d902fa002c12c8373077e234c42488c721a902fe12982850cb9028e0148052813b001404d8029234a2b940628a63013a0cbc191831713b2285451880a7018602fa04ec029018a026c8d280a3012b224c1ce84c1012a0272062c09b005246947a884c116320272051c09b0052469405184c3014e030c056815709161c1c1b183eb0329030e0028029234a026c0538ae521f603d44ec856f153d029e58c88f9098e2fb2051c00514c6285457283750052083c51880a3014e02c63ce8029234a)))) (q (q (ReplayFast.packedGroup 6 0x1ac3b68ca50039026604c8009024a36b42a085230a7e030406585f70bf6035c7be916d036d02ee0558b8b0eda02ec0978b8c8133150429f8e1f03ba026429f85d70012387c2a080af004203e400381c301920dd47a6876308be045c3bb876706461f32064c76d061a0b3a04cc13902120084035c0ab019e35aa020c32301d1007600e806b09d215146f089a50dc1007603682791bd60dc2004c0250082002400e87a30a56179c0cd8b350ec900760048041003a150446a853f0196116c06080990a8214fc22d80c101962354036805d122e094432e81c10e6a072c4b890288133077c0368f4d049e0dac0e08089099a054a00ec099003a000c004804100ba04f204cc1d5003b0024020802100be007450b8d4b01b6150405780cb041235aa02ec8d502d63d3a00ec041001200742a088d50196245c0fe401d83be0084004805f0a8223547a680c88013065400480410006074409e81a9023d00260208021003a150406580991ad6245c0048c9f076609dc338852f0382177c89e81ca803b026400e802117160dd402f8541015e1f34736401d81320104080802100be173c299873f117a231c59087d30276285c5328a3300ba12b452688d306ee221c3e6814310661fdc00e405d80ba3ea46b5413b813201040fd811f80ba0022089c1171e9900266b58f4d0012096c0894117826e150476e80c08133010404c80f38352077a04cc02100be1cfc45f8bad0132036e73281908133008402f85410a7e02bc22480db0ea22b0c08f85ec808303cc02087a30a563a0c2f3815504cd0106079802100be0264053809b0006045c0208090822f022c0438c2b10862ebc3a8809d0a8202bc03381e505b902660108041013102de7a681211d621db204cd04d016e22f2033cde100ce055c1d089a50131019e6b5868100ce026205bcb21021200842a08de1000e072c0de81c50016045c0fd80b6822f02ac59141098042010e29f85411bc2010a079c02100820492067ce21005d02ee021853e815702ac7a640418a8207046f081ca804302ec0208020816f29944ed80b7146502ee0848020816f29344be8aa0804304ec0128bd700421502021c0071ae2072a010c021019e02ec0ec4021819e010c05b80210a7e235403681c103b203cc11581531342045c64540e784162cd43b640bb81762f2a05bc0e7016e0322079c24f04560b3c390851f03dd01f655b8751157d010e09d802500861ce402186ed0249010e0218bd70249010e07380b702b206cc29f844902b6049c0738bd702b606cc02180b70eda07c4090828304fe1cd4079807d047e07a40a4415b8a82033c7a9415997ae0312020c39f008204dc0ee8540827745746b541398a8214fc70f81dc82130e7c0ef40e7825a15040678d6b073e010409b81dc819b1b2479c40bb8ed22cd405140b7861204e405d8bd7016e033446a80430a7e039c0f8846b03fe07340c3823b0e6e01f438a8764819b02ec09c830900821bb417682eb019e01b40eb80b6817704e405380cd0176021c19581e3017d033605381390276056405f832b010e033408486ec82b304ec09c8309121a0564067818c82b30424176413b814e0c242a080cd010e0cac05f853f1c3e0774003913b01062f2a09ccbd7002904ce07e88ad014d02ae2a08de10156001a08fc6650eda0824096401d823e0072090c6a101e301b42a081570ed9038613581f2802f038400b839903f502ae270853e802f03843b680ab002e07ec078810d1a963294090818f035e023a090c76d023a0c34761411d800e1dfc1b7410d8eda35ac345812f005e140c0c7845881e302ac0fd80170eda03c40858d6b0d1604bc22c410b8ea205ca055c76d0b3616740e580ab01f22e3409781fa81f338840a940ab8eda072c0a9810b09c607ac332875103f62a640978d4b0a7e01b42ad85410892116c141873901b22684055810d111e121c00981e90271005e0e5877503f604bc6b58017225503c607081fb031e06bc07140e18ee2028c13281fa81bb1d943b4828502a6072c5b288088163157c0464081825e020460b802680bf04cc02f8b17001d02060d3865a80bf004c0078081016204cc02f8b56810300940b8800f0026017c2e780e1027901a68c5800b038a054a015c65b026e01b2009c013001e00ac188805f026601a40bb857d16ae2822034c05f026623548084013810200ac188805f01e204cc184817501ba28542bb81770ae615845048183033e32fc461801300d206ea06ec02b0622009473b405f82660204078805f001e0b3459a87a501b903c601581a103da022a02fc02500bd02f60cf80f10d39017e0b8811d026603e43a88753013a004448b805f033202f208ec02b06220094489802b0622009408e876681e31e9c07886a109ce06aa08ec11d010200ac1888133122e04ec0ba828f1b5102f6097868102b202f40d38006823b00ac1888177023a04840408133033e1e9c07887a70356065c273806c824300ac1888025122504762be8a0881e30b1c14290a681bb0eb40d24097837a054a030c12f039501260de81d28057026c0d0813300c2067c06e802b0102025c3d390a70582012206ec02b02ee026c06e8c610ad61cc40c140dd82662c9c01581770136068409985770afa287c512853f033e1e9c7d94061944a026c015857d02ed01260b385b50bc100f61d680608057) (q (ReplayFast.packedGroup 6 0x8e01380548033022c004808d00f6025405380ad00aa003401381b500320c2419080fb01a2021c05f804501de008c27685a30d7a11fc081800b114622dc3f3841c8047003402a830901f60114077802301a2009c24c85cf001200cc44e860b177211dc0f48057076e054c01781c3122e4752019c5a5175a2ebc01940238512008c35f4033988a0c2c184805100ca010440d887700b20e1c05c851705c206e40df81f91772227c45a86f50556101411d87750406008e2cd80970015006601381b50b4a02b42e787590032168c76086bd08fe3cc444e88a3113e2eb443f8baf0fce22d42b18c450aa2010c5fd8033016a1fe4072865701660b7429e84030bd61bca00cc0ad004e06d424c85cf0046210c42d889d1166182c5dc883101aa013c1e682af003205141c2803a809f1694032854b0eea0efc7b1804f113220fc5fd8131184a1bcc0348072809f019443b84990b9e31140208059027e145c48b806d0dea149409b84eb056a112403981ad0be1008e2d28bad175e31145fd8041055e1afc01d88b5113e008a021c4550cde17b201dc0ed0075010603c8065006604c422a85ec8047152c30540218002025402a86af004e06d2000c0090302010c6c0805d008601bc0108055001a12642e78081117e231445e88c7175a2ebc6388b4316fa2c842b088ff140a01045fd8027152e182c5cb800100ee081c27a84ef02620c043ba8d530dea1fc4201912e80032e5c5a1860b0fa6008c03a83cf0eea05940b48163163e029420680a9056a04c43f8886f03f200042404023972e008c35f828b0b4e2224098402380460214180404380de008402a800d0932173c00488fb150629f402e8a0300821cfc45f88c5117a231c5d68c7116862df459087d3188a16940138a85172e1af441880d500460f3415786f501da064a011c73f117e2ebc5d68065009e01cc03f8043004501be01080550d5e01c403740818ac21cfc1918a0480e31abc013904280df00240138a8480bb01541cf8bcb1ad61a34097806f1646038202ac269001a12642e7800900ba1524040800315ba2a3c5718acb0cce01540b6873f024e231422a873518e22d0c3da8ad50de2182c103809280ab0204532800300ba1524006849905b21cd402a831700e1015656a8ae30f6a2b74565866700061cfc60e812701fe22fc46281ad175a31c45a1805513ba182c10381c705960802040c05d01021cd404e812d03160c64020873f117a2df4590903f0ea22b3426e8852813b0024006805d01021cd424c903f03a2027410b912b0a923f9c3a88a5d15862b34507804118a630745cb88bf118a22f40df8bad18e22d0c1458b7d164217b45dd820709ba113c24081f9103a21d204ec105013e029c04e807b033a02fa04fc7511586283c60c89f081033014006805d0e6a44ac81f81d10a9212642e780090ea22a1c5618acd010222fc4628bad18e22d0c2f686f11776081c22a80938402145c438887a81032a1c39f88a702f101a6201802280bb0754029c009078600245e6402b90ee027a010c0091c650046342804c801b0084006800300a61d4c03580108043003401040278162009c0e281c30c6600ac00583a3025e2c8a006c009001a46da026c069007d0036006800922590036006801d079601342bb8de2809b002464c40278db21b5c04981c500150036029808100ba00245f980ab117a2df43a98775001a166c01f81cb012e04dc0d3804d025e009c7a68917022a249201dc03b0de90176004801d00ba23643e78dbd19310176004911f0eea166c02e40b1812618cc03740938db21b5c0058135029604dc32a8f4e81030024029809301020072057c06b013102ae2bb8dbd1bc5027e0988517018e1bda040c0810aee12d204cc753001900ae48b802a81272fcc88f80818d5218cc0e0806f82a604dc0d38f4d00da07dc097868080d304dc38140498d0a01243b68069026e3d32035c1c100bb00fc0e58137025e027a029c00902de00243a882fe807f07040a940218126024400480b0803b2fcc004c025001200fc0754009804a0074029868f1f6a0084004805d007e0074029868f0eda023c64f806b0392053413486c90cba0934078406b8396054c0a889b080c71d4c51f403f803a014c347803e80bb0074029868f1be22fe43b6828101e1014e004801d0146353c7a48268803b009400e4043870e04c200ec01d008600840b68a17149a29941bb8e5d00dd010e021801d0279010e0108009029e00740ef8541015e07ec3a9867f13fa08243b6401d8012014c00e80090042010c46a85411e9a032c07340538a22014c051401d82720074004875900ba000c704806280bb002400e80f90392053402e851104b2028c066867f026e3d3a02ec0090215014e33f876d1e9a001e09b8007010204d4364401d81c600260048733032a002439c8009003a008402980eb0042002400e80530a8202bc0fd8a1714ca05b444640538a7e116c23285411a963d343b6806700ba030439b80b702420324141827f0a3e070c0a985df03d6044408784b11b12014a033c53f08ca019c6f080b6803b008404c8009003a04e40358dad0a82148c29f80c10196035c2fd8f7d036e09440ef406b810e079c048401d803a06a405d401d81220254001809300f600742a0853f01961cdc22481b50d5e33ec332812d0eda2bfc089401d8156) (ReplayFast.packedGroup 5 0x2fd43b4828516ce2c9c0ee825c800300940004005950a279c2488ec4800300140758009000a000400387532029001e000800902fd0016002800b0cfe001c0058863000900463a9817e801b24d40bf400b83aa0004004901500160024667400b800201f2002c00500160004051812b0a2204f2002c00b0002028c6a78001001209b40058001014604ac00480111cfe00140098573029e1cfc45e8b7d1506023c0068c988027264473f40058012000409580051cfe15cc6e44011801600040518e22801b23ec1e58317060236f45e185a1118a231c0af8c710fa6280c6bf80390036031c1fd400b800204ac0e880010012170c09540058e6a023c000c00116b2075400280010f46070406e4005803a000429587a30ed21d9459a81550bcd000600a80010e72004a000c00b002612b439a8001013228cc56a910113f10006008800b001a000400980190d0a002431d8c950eda2db42ff8375193e0ae40dc845d0c9e055401080f5000a213470d4021808a0462008c0010026004400cc2690017000402480130e72003400980010046006402f800b0265006601180270042009c0118013225640fc00c8c7b0e7e22f45be8b2109ba457a013c0130002003431d81c1007e072c09785d11671008e39a8012804328cc56a89f9040a3b1200cca1b14b63b144f1400b873e002431d860303b6030c0698b9b06e22c8c0448ba500960a74005823f02f6156c24f83691d22181a009c013002b000c04c800100920752009c00907860264000804900a500060008003004604f2000c00d00aa000401080130e7203a400a88ad1666009a009c0010e72008402a8001001a004c00c8027922e0132010c055000200840578a648043000439c8023004e2934000873f117a2c844628b431466303406c80210e6a2b5430584770382156a010c00d0002002439f88bd1642008c0138a4d1466325c60684ad15962a3c49088c70fa6231463888bf0fde2ebc5d6802b0932173c658873515aa07d435881c10396048c77b81a30bda17bc0108161028e037c1bd8036804301e4010880f07023baa015cae3004f0264011c00100d60152000c009000200b2010c0650082016c01540018002026200cc015166603f2000c055001a000405680a7012a01ec048802100ba022c00c88d911b62254422889f18e2008c0da860b177220c435e847703d2035404d8027011601ec053800906120c840688087017e011402b862108920edc2f686650cc1009e0568091113e06d441880a70116211435e80d5013602545dc81e90c1611dc44a8c451072002404684990b9e2fec01d82ab056a02fc07b833f008a015c11d844915d9))) (q (ReplayFast.packedGroup 4 0x1c006800108c2061431d8018802b002c00a80f300350056000801517162c9c23581370069006e005800703c1006601e8b8a802b1a1400085ad0281004e00380468023001c00a400b800e011c000800b002200c40038bd708c1004600980071cfe00440ef8cce8023001c0098011000e002c00ac0010252023a009c009201e002400580070002005400c80010732004c3b687510cca306450740158016001c0008015003300c430a8460802b002402f80070e7e22f45be8e7f0002005400bc5730f2900560008399000e005c3b683bf194a04741ca80828017001c0058a250b0226fa005c0070236002c68f80070e7e22f45be801500c6005c1e88de8802b001c004877280271d444f8400b800e046c00380c50026002c0fd4013843e0002005c0670a8100260008399021a01846b5400780022fd4000828f0012001c547857b13b615dc53d801504d100260008bf50012001c39c80010f4e2f6c85a90f08013002400c912b00263a94009800700021e9c005801b0039004e000802100260e6404c4021800e0004156801d9fce15ec3a2401980020a3c39a801880370d140cf878a8033001c5f980f720de00560008399033e1e9c38880a119aa1a8428f818f0a59004e00080bd0e21002e156800080130a3c000400780021e9c5ed828f0eca) (q (ReplayFast.packedGroup 2 0x2c0938e652029002e00280070016004480a400b800e414c002c0010016006c00283a9001a007c34c876c801b006c00080050062002c00383b108c100160028015000e0622002c019002a001c00b800d00521c2c2b987350009005e006906f0002006400a8016803300340038590801b002c00480150036) (ReplayFast.packedGroup 1 0xf00022c5c012800503aa001400180090279001601280050016001c0839014801700140039015001600140038dc08017004c002800700be)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  intro h44 h45 h52 h58 h59 h61 h64 h110 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,Z4051,Z928,Z928⟩,Z1587,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z308 71),Z3721,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z4115,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1768,Z2782⟩,⟨⟨Z527,Z3920,Z527,Z527⟩,(R u123 Z1366 123),(R u71 Z1997 71),Z2891⟩,⟨⟨Z735,Z3986,Z735,Z735⟩,Z1487,(R u44 Z2242 44),Z3247⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3512,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z977 u52 52),Z4067,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1625,Z2674⟩,⟨⟨(R u1 Z370 1),Z3789,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),Z4131,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1831,Z2802⟩,⟨⟨(R Z579 u108 108),Z3937,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1387,Z2043,Z2909⟩,⟨⟨Z786,Z4002,Z786,Z786⟩,Z1516,Z2392,Z3303⟩⟩,⟨⟨⟨Z163,Z3572,Z163,Z163⟩,⟨Z1001,Z4083,Z1001,Z1001⟩,(R u65 Z1670 65),Z2692⟩,⟨⟨Z451,Z3860,Z451,Z451⟩,⟨Z1194,Z4147,Z1194,Z1194⟩,Z1886,Z2830⟩,⟨⟨(R u6 Z635 6),Z3954,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1411,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),(R u123 Z3083 123)⟩,⟨⟨Z856,Z4018,Z856,Z856⟩,Z1535,Z2422,Z3319⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3619,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1054 u69 69),Z4099,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z490,Z3898,Z490,Z490⟩,⟨(R (R Z1294 u25 25) u58 58),Z4163,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u70 Z1938 70),Z2853⟩,⟨⟨(R u7 Z694 7),Z3970,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1449 u25 25),(R u44 Z2226 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z894,Z4034,Z894,Z894⟩,Z1565,(R (R Z2484 u108 108) u110 110),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z4055,Z935,Z935⟩,(R Z1609 u64 64),Z2594⟩,⟨⟨(R u71 Z312 71),Z3750,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4119,Z1110,Z1110⟩,Z1777,Z2786⟩,⟨⟨Z554,Z3924,Z554,Z554⟩,Z1375,(R u71 Z2003 71),Z2897⟩,⟨⟨Z751,Z3990,Z751,Z751⟩,Z1494,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3524,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z986,Z4071,Z986,Z986⟩,Z1629,Z2679⟩,⟨⟨(R u65 Z399 65),Z3816,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1158,(R Z4135 u45 45),Z1158,Z1158⟩,(R Z1846 u108 108),Z2806⟩,⟨⟨Z610,Z3942,Z610,Z610⟩,Z1391,Z2051,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z791,Z4006,Z791,Z791⟩,Z1520,Z2409,Z3307⟩⟩,⟨⟨⟨Z189,Z3579,Z189,Z189⟩,⟨(R Z1027 u5 5),Z4087,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,Z2696⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨Z1202,Z4151,Z1202,Z1202⟩,Z1895,Z2835⟩,⟨⟨(R u6 Z650 6),Z3958,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,Z2170,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z868,Z4022,Z868,Z868⟩,Z1540,Z2432,Z3325⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3635,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4103,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1733,Z2755⟩,⟨⟨Z501,Z3904,Z501,Z501⟩,⟨Z1312,Z4167,Z1312,Z1312⟩,(R u70 Z1950 70),Z2858⟩,⟨⟨(R u7 Z704 7),Z3974,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,(R u44 Z2230 44),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z898,Z4038,Z898,Z898⟩,Z1571,Z2541,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,Z4059,Z948,Z948⟩,Z1614,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3775,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),(R Z4123 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1795,Z2791⟩,⟨⟨Z565,Z3928,Z565,Z565⟩,Z1379,Z2019,Z2901⟩,⟨⟨Z769,Z3994,Z769,Z769⟩,Z1505,Z2341,Z3293⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3550,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z993,Z4075,Z993,Z993⟩,Z1635,Z2684⟩,⟨⟨Z424,Z3826,Z424,Z424⟩,⟨Z1174,(R Z4139 u45 45),Z1174,Z1174⟩,(R Z1850 u108 108),Z2812⟩,⟨⟨Z618,Z3946,Z618,Z618⟩,Z1395,Z2061,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u65 Z821 65),Z4010,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2413,Z3311⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3603,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z4091,Z1037,Z1037⟩,Z1705,Z2700⟩,⟨⟨Z468,Z3875,Z468,Z468⟩,⟨Z1212,Z4155,Z1212,Z1212⟩,Z1905,Z2839⟩,⟨⟨(R u70 Z667 70),(R Z3962 u45 45),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1419,(R (R Z2196 u41 41) u59 59),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z876,Z4026,Z876,Z876⟩,Z1547,Z2444,Z3335⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3645,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),Z4107,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1743,Z2766⟩,⟨⟨Z507,Z3910,Z507,Z507⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1967 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3978,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2234 44),Z3211⟩,⟨⟨Z905,Z4043,Z905,Z905⟩,Z1576,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3388⟩⟩⟩,⟨⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨Z952,Z4063,Z952,Z952⟩,Z1619,Z2630⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3783,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1144 71),Z4127,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,Z2796⟩,⟨⟨(R Z575 u108 108),Z3933,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1383,Z2038,Z2905⟩,⟨⟨Z777,(R Z3998 u45 45),Z777,Z777⟩,Z1511,(R Z2353 u45 45),Z3299⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3566,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z997,Z4079,Z997,Z997⟩,Z1639,Z2688⟩,⟨⟨Z440,Z3830,Z440,Z440⟩,⟨Z1186,Z4143,Z1186,Z1186⟩,Z1880,Z2817⟩,⟨⟨(R Z627 u69 69),Z3950,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1406,(R u44 Z2132 44),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z845,Z4014,Z845,Z845⟩,Z1531,Z2418,Z3315⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3614,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1045,Z4095,Z1045,Z1045⟩,Z1720,Z2742⟩,⟨⟨Z474,Z3883,Z474,Z474⟩,⟨Z1269,Z4159,Z1269,Z1269⟩,(R u6 Z1923 6),Z2845⟩,⟨⟨(R Z682 u110 110),Z3966,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1423,(R u123 Z2216 123),Z3158⟩,⟨⟨Z884,Z4030,Z884,Z884⟩,Z1561,Z2471,Z3352⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3690,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z4111,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1752,Z2771⟩,⟨⟨Z522,Z3916,Z522,Z522⟩,(R (R Z1345 u25 25) u59 59),(R u7 Z1978 7),Z2886⟩,⟨⟨(R u71 Z727 71),Z3982,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1483,(R u44 Z2238 44),(R u123 Z3243 123)⟩,⟨⟨Z919,Z4047,Z919,Z919⟩,Z1583,Z2580,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3445,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,Z4052,Z929,Z929⟩,Z1589,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z309 71),Z3722,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),Z4116,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1773,Z2783⟩,⟨⟨Z528,(R Z3921 u45 45),Z528,Z528⟩,(R u123 Z1367 123),(R u71 Z1999 71),Z2892⟩,⟨⟨Z739,Z3987,Z739,Z739⟩,Z1488,(R u44 Z2243 44),(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3515,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z978,(R Z4068 u45 45),Z978,Z978⟩,Z1626,Z2675⟩,⟨⟨(R u1 Z373 1),Z3791,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),(R Z4132 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1837,Z2803⟩,⟨⟨Z580,Z3938,Z580,Z580⟩,Z1388,Z2045,Z2910⟩,⟨⟨Z787,Z4003,Z787,Z787⟩,Z1517,Z2399,Z3304⟩⟩,⟨⟨⟨Z164,Z3574,Z164,Z164⟩,⟨Z1002,Z4084,Z1002,Z1002⟩,(R u65 Z1673 65),Z2693⟩,⟨⟨Z453,Z3861,Z453,Z453⟩,⟨Z1196,Z4148,Z1196,Z1196⟩,Z1889,Z2832⟩,⟨⟨(R u6 Z644 6),Z3955,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1412,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u123 Z3085 123)⟩,⟨⟨Z860,Z4019,Z860,Z860⟩,Z1537,Z2424,Z3320⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3620,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1057,Z4100,Z1057,Z1057⟩,Z1727,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z493,Z3900,Z493,Z493⟩,⟨(R Z1295 u58 58),Z4164,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1941 70),Z2854⟩,⟨⟨(R u7 Z695 7),Z3971,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,(R u44 Z2227 44),Z3199⟩,⟨⟨Z895,Z4035,Z895,Z895⟩,Z1566,(R Z2485 u110 110),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,Z4056,Z937,Z937⟩,(R Z1610 u64 64),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3754,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),Z4120,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1778,Z2787⟩,⟨⟨Z555,Z3925,Z555,Z555⟩,Z1376,(R u71 Z2004 71),Z2898⟩,⟨⟨Z755,Z3991,Z755,Z755⟩,Z1496,(R (R Z2326 u110 110) u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z88,Z3546,Z88,Z88⟩,⟨Z988,Z4072,Z988,Z988⟩,Z1631,Z2680⟩,⟨⟨(R u65 Z405 65),Z3817,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1163,(R Z4136 u45 45),Z1163,Z1163⟩,(R Z1847 u108 108),Z2807⟩,⟨⟨Z612,Z3943,Z612,Z612⟩,Z1392,Z2054,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z792,Z4007,Z792,Z792⟩,Z1522,Z2410,Z3308⟩⟩,⟨⟨⟨Z190,Z3589,Z190,Z190⟩,⟨Z1032,Z4088,Z1032,Z1032⟩,Z1696,Z2697⟩,⟨⟨Z460,Z3868,Z460,Z460⟩,⟨Z1204,Z4152,Z1204,Z1204⟩,(R Z1900 u69 69),Z2836⟩,⟨⟨(R u6 Z651 6),Z3959,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,(R u44 Z2175 44),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z872,(R Z4023 u45 45),Z872,Z872⟩,Z1541,Z2433,Z3328⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3639,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1071 6),(R Z4104 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1736,Z2758⟩,⟨⟨Z503,Z3906,Z503,Z503⟩,(R (R Z1317 u89 89) u122 122),(R Z1952 u110 110),Z2859⟩,⟨⟨(R u7 Z706 7),Z3975,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2231 44),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨Z900,(R Z4039 u45 45),Z900,Z900⟩,Z1572,Z2560,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,Z4060,Z949,Z949⟩,Z1616,(R u123 Z2625 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3776,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1130 7),Z4124,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1796,Z2792⟩,⟨⟨Z567,Z3929,Z567,Z567⟩,Z1380,Z2025,Z2902⟩,⟨⟨Z771,Z3995,Z771,Z771⟩,Z1508,Z2346,Z3294⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3551,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z994,Z4076,Z994,Z994⟩,Z1636,Z2685⟩,⟨⟨Z431,Z3827,Z431,Z431⟩,⟨Z1178,Z4140,Z1178,Z1178⟩,(R Z1851 u108 108),Z2813⟩,⟨⟨Z619,Z3947,Z619,Z619⟩,Z1402,Z2117,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u65 Z824 65),Z4011,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,Z2414,Z3312⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3610,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1039,Z4092,Z1039,Z1039⟩,Z1707,(R u61 Z2702 61)⟩,⟨⟨Z469,Z3876,Z469,Z469⟩,⟨Z1213,Z4156,Z1213,Z1213⟩,(R u6 Z1918 6),Z2840⟩,⟨⟨(R u70 Z670 70),Z3963,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1420,(R u123 Z2213 123),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z878,Z4027,Z878,Z878⟩,Z1552,Z2450,Z3339⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3649,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1086 70),Z4108,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1744,Z2767⟩,⟨⟨Z510,Z3911,Z510,Z510⟩,(R Z1321 u122 122),(R u7 Z1968 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3979,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2235 44),(R u61 Z3227 61)⟩,⟨⟨Z907,Z4044,Z907,Z907⟩,Z1578,(R (R Z2566 u49 49) u58 58),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3505,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z973 u52 52),Z4064,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1620,Z2639⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3784,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1146 71),Z4128,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1800,Z2797⟩,⟨⟨(R Z576 u108 108),Z3934,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1384,Z2039,Z2906⟩,⟨⟨Z778,Z3999,Z778,Z778⟩,Z1512,Z2382,Z3300⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3568,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,Z4080,Z998,Z998⟩,Z1640,Z2689⟩,⟨⟨Z443,Z3854,Z443,Z443⟩,⟨Z1190,Z4144,Z1190,Z1190⟩,Z1881,Z2819⟩,⟨⟨(R Z628 u69 69),Z3951,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1407,Z2135,(R u123 Z3050 123)⟩,⟨⟨Z847,Z4015,Z847,Z847⟩,Z1532,Z2419,Z3316⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3615,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1048,Z4096,Z1048,Z1048⟩,Z1721,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z480,Z3884,Z480,Z480⟩,⟨(R (R Z1291 u25 25) u58 58),Z4160,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u6 Z1924 6),Z2846⟩,⟨⟨Z686,Z3967,Z686,Z686⟩,Z1424,(R (R Z2218 u105 105) u108 108),(R u61 Z3166 61)⟩,⟨⟨Z886,Z4031,Z886,Z886⟩,Z1562,Z2481,Z3353⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3691,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),Z4112,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1754,Z2777⟩,⟨⟨Z524,Z3917,Z524,Z524⟩,(R (R Z1346 u25 25) u59 59),(R u71 Z1988 71),Z2888⟩,⟨⟨(R u71 Z729 71),Z3983,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1484,(R u44 Z2239 44),(R u123 Z3244 123)⟩,⟨⟨Z921,Z4048,Z921,Z921⟩,Z1584,Z2583,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z4053,Z931,Z931⟩,Z1592,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z310 71),Z3743,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),Z4117,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1774,Z2784⟩,⟨⟨(R u44 Z540 44),(R Z3922 u45 45),(R u44 Z540 44),(R u44 Z540 44)⟩,(R u123 Z1368 123),(R u71 Z2000 71),Z2893⟩,⟨⟨Z745,Z3988,Z745,Z745⟩,Z1492,Z2317,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3517,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z979,Z4069,Z979,Z979⟩,Z1627,Z2676⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3792,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1155 71),(R Z4133 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1838,Z2804⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3940,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1389,Z2048,Z2911⟩,⟨⟨Z789,Z4004,Z789,Z789⟩,Z1518,Z2401,Z3305⟩⟩,⟨⟨⟨Z187,Z3575,Z187,Z187⟩,⟨Z1003,Z4085,Z1003,Z1003⟩,(R u65 Z1679 65),Z2694⟩,⟨⟨Z454,Z3862,Z454,Z454⟩,⟨Z1198,Z4149,Z1198,Z1198⟩,Z1890,Z2833⟩,⟨⟨(R u6 Z647 6),Z3956,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1413,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u123 Z3087 123)⟩,⟨⟨Z863,Z4020,Z863,Z863⟩,Z1538,Z2425,Z3321⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3623,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1060 6),Z4101,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1730,Z2753⟩,⟨⟨Z495,Z3901,Z495,Z495⟩,⟨Z1306,Z4165,Z1306,Z1306⟩,(R u70 Z1944 70),Z2855⟩,⟨⟨(R u7 Z701 7),Z3972,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,(R u44 Z2228 44),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z896,Z4036,Z896,Z896⟩,Z1569,(R Z2486 u108 108),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z939,Z4057,Z939,Z939⟩,(R Z1612 u64 64),(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3756,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),Z4121,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1780,Z2788⟩,⟨⟨Z556,Z3926,Z556,Z556⟩,Z1377,Z2005,Z2899⟩,⟨⟨Z758,Z3992,Z758,Z758⟩,Z1497,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3291⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3547,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z990,Z4073,Z990,Z990⟩,Z1633,Z2681⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3823,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1168,(R Z4137 u45 45),Z1168,Z1168⟩,Z1848,Z2808⟩,⟨⟨Z613,Z3944,Z613,Z613⟩,Z1393,Z2059,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u1 Z795 1),Z4008,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,Z2411,Z3309⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3591,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,Z4089,Z1034,Z1034⟩,Z1699,Z2698⟩,⟨⟨Z463,Z3872,Z463,Z463⟩,⟨Z1207,Z4153,Z1207,Z1207⟩,(R Z1901 u69 69),Z2837⟩,⟨⟨(R u70 Z661 70),Z3960,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R u44 Z2179 44),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z873,Z4024,Z873,Z873⟩,Z1543,Z2434,Z3331⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3641,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1073 6),Z4105,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1741,Z2764⟩,⟨⟨Z504,Z3907,Z504,Z504⟩,(R (R Z1318 u89 89) u122 122),Z1958,Z2863⟩,⟨⟨(R u71 Z714 71),Z3976,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2232 44),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z902,Z4040,Z902,Z902⟩,Z1573,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3498,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z4061,Z950,Z950⟩,Z1617,Z2627⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3778,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1139 71),Z4125,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1797,Z2793⟩,⟨⟨Z570,Z3930,Z570,Z570⟩,Z1381,Z2028,Z2903⟩,⟨⟨Z772,Z3996,Z772,Z772⟩,Z1509,Z2348,Z3297⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3563,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,Z4077,Z995,Z995⟩,Z1637,Z2686⟩,⟨⟨Z433,Z3828,Z433,Z433⟩,⟨Z1181,Z4141,Z1181,Z1181⟩,Z1852,Z2814⟩,⟨⟨Z622,Z3948,Z622,Z622⟩,Z1403,(R u44 Z2128 44),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u65 Z830 65),Z4012,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1529,Z2415,Z3313⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3611,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1041,(R Z4093 u45 45),Z1041,Z1041⟩,Z1710,Z2729⟩,⟨⟨Z471,Z3880,Z471,Z471⟩,⟨Z1214,Z4157,Z1214,Z1214⟩,(R u6 Z1920 6),Z2841⟩,⟨⟨(R u70 Z673 70),Z3964,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,Z2214,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z880,Z4028,Z880,Z880⟩,Z1558,Z2469,Z3341⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3651,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),Z4109,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1745,Z2768⟩,⟨⟨Z516,Z3912,Z516,Z516⟩,Z1322,(R u7 Z1976 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3980,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,(R u44 Z2236 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z913,Z4045,Z913,Z913⟩,Z1581,(R (R Z2567 u52 52) u58 58),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3506,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z975 u52 52),Z4065,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1621,(R u123 Z2640 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3786,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z4129,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1828,Z2800⟩,⟨⟨(R Z577 u108 108),Z3935,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1385,Z2040,Z2907⟩,⟨⟨Z781,Z4000,Z781,Z781⟩,Z1513,Z2388,Z3301⟩⟩,⟨⟨⟨Z141,Z3569,Z141,Z141⟩,⟨Z999,(R Z4081 u45 45),Z999,Z999⟩,(R u1 Z1644 1),Z2690⟩,⟨⟨Z448,Z3858,Z448,Z448⟩,⟨Z1191,Z4145,Z1191,Z1191⟩,Z1883,Z2823⟩,⟨⟨(R Z631 u69 69),Z3952,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1408,(R (R Z2142 u41 41) u58 58),Z3052⟩,⟨⟨Z852,Z4016,Z852,Z852⟩,Z1533,Z2420,Z3317⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3616,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z4097,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1722,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z484,Z3896,Z484,Z484⟩,⟨(R (R Z1292 u25 25) u58 58),Z4161,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1925 6),Z2847⟩,⟨⟨(R u7 Z688 7),Z3968,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1426,(R u44 Z2224 44),(R u61 Z3168 61)⟩,⟨⟨Z889,Z4032,Z889,Z889⟩,Z1563,(R (R Z2482 u108 108) u110 110),Z3372⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3696,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),Z4113,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,Z2780⟩,⟨⟨Z525,Z3918,Z525,Z525⟩,(R (R Z1348 u25 25) u59 59),(R u71 Z1991 71),Z2889⟩,⟨⟨(R u71 Z730 71),Z3984,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1485,(R u44 Z2240 44),Z3245⟩,⟨⟨Z925,Z4049,Z925,Z925⟩,Z1585,Z2586,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,(R Z4054 u45 45),Z933,Z933⟩,Z1608,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4118,Z1105,Z1105⟩,Z1775,Z2785⟩,⟨⟨Z548,Z3923,Z548,Z548⟩,(R Z1369 u89 89),(R u71 Z2002 71),Z2896⟩,⟨⟨Z749,Z3989,Z749,Z749⟩,Z1493,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3521,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z984,Z4070,Z984,Z984⟩,Z1628,Z2677⟩,⟨⟨(R u65 Z396 65),Z3810,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1156 71),(R Z4134 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1841,Z2805⟩,⟨⟨Z609,Z3941,Z609,Z609⟩,Z1390,Z2049,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z790,Z4005,Z790,Z790⟩,Z1519,(R Z2404 u45 45),Z3306⟩⟩,⟨⟨⟨Z188,Z3577,Z188,Z188⟩,⟨Z1004,Z4086,Z1004,Z1004⟩,(R (R Z1687 u105 105) u113 113),Z2695⟩,⟨⟨Z457,Z3864,Z457,Z457⟩,⟨Z1200,Z4150,Z1200,Z1200⟩,Z1892,Z2834⟩,⟨⟨(R u6 Z648 6),Z3957,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1414,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3096⟩,⟨⟨Z866,Z4021,Z866,Z866⟩,Z1539,Z2430,Z3324⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3633,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4102,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1731,Z2754⟩,⟨⟨Z496,Z3902,Z496,Z496⟩,⟨Z1307,Z4166,Z1307,Z1307⟩,(R u70 Z1947 70),Z2857⟩,⟨⟨(R u7 Z703 7),Z3973,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R u44 Z2229 44),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z897,Z4037,Z897,Z897⟩,Z1570,(R (R Z2487 u108 108) u110 110),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z4058,Z947,Z947⟩,(R Z1613 u64 64),(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z315,Z3763,Z315,Z315⟩,⟨(R u7 Z1127 7),Z4122,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1789,Z2790⟩,⟨⟨Z564,Z3927,Z564,Z564⟩,Z1378,Z2011,Z2900⟩,⟨⟨Z761,Z3993,Z761,Z761⟩,Z1500,(R (R Z2328 u105 105) u125 125),Z3292⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3548,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z992,Z4074,Z992,Z992⟩,Z1634,Z2683⟩,⟨⟨Z421,Z3825,Z421,Z421⟩,⟨Z1172,(R Z4138 u45 45),Z1172,Z1172⟩,(R Z1849 u108 108),Z2811⟩,⟨⟨Z616,Z3945,Z616,Z616⟩,Z1394,Z2060,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u1 Z798 1),Z4009,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,Z2412,Z3310⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3598,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z4090,Z1035,Z1035⟩,Z1701,Z2699⟩,⟨⟨Z466,Z3874,Z466,Z466⟩,⟨Z1210,Z4154,Z1210,Z1210⟩,(R Z1902 u69 69),Z2838⟩,⟨⟨(R u70 Z664 70),(R Z3961 u45 45),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,Z2188,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z875,Z4025,Z875,Z875⟩,Z1544,Z2435,Z3333⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3642,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z4106,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1742,Z2765⟩,⟨⟨Z506,Z3908,Z506,Z506⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1965 7),Z2869⟩,⟨⟨(R u71 Z717 71),Z3977,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1478 u125 125),(R u44 Z2233 44),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z903,Z4042,Z903,Z903⟩,Z1575,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3500,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z4062,Z951,Z951⟩,Z1618,(R u123 Z2629 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3780,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1142 71),Z4126,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1798,Z2794⟩,⟨⟨Z574,Z3932,Z574,Z574⟩,Z1382,Z2033,Z2904⟩,⟨⟨Z775,(R Z3997 u45 45),Z775,Z775⟩,Z1510,(R Z2351 u45 45),Z3298⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3564,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z996,Z4078,Z996,Z996⟩,Z1638,Z2687⟩,⟨⟨Z437,Z3829,Z437,Z437⟩,⟨Z1184,Z4142,Z1184,Z1184⟩,Z1879,Z2815⟩,⟨⟨Z625,Z3949,Z625,Z625⟩,Z1404,(R u44 Z2130 44),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4013,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1530,Z2416,Z3314⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3613,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,Z4094,Z1043,Z1043⟩,Z1715,Z2736⟩,⟨⟨Z472,Z3881,Z472,Z472⟩,⟨Z1215,Z4158,Z1215,Z1215⟩,(R u6 Z1921 6),Z2844⟩,⟨⟨(R u70 Z676 70),Z3965,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1422,(R u123 Z2215 123),(R u61 (R Z3129 u45 45) 61)⟩,⟨⟨Z882,Z4029,Z882,Z882⟩,Z1560,Z2470,Z3351⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3689,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),Z4110,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2770⟩,⟨⟨Z521,Z3914,Z521,Z521⟩,(R (R Z1344 u25 25) u59 59),(R u7 Z1977 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3981,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1482,(R u44 Z2237 44),(R u123 Z3242 123)⟩,⟨⟨Z916,Z4046,Z916,Z916⟩,Z1582,Z2579,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3509,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z976 u52 52),Z4066,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1623,(R Z2643 u113 113)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3787,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z4130,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1829,Z2801⟩,⟨⟨(R Z578 u108 108),Z3936,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1386,Z2042,Z2908⟩,⟨⟨Z784,Z4001,Z784,Z784⟩,Z1514,Z2390,Z3302⟩⟩,⟨⟨⟨Z161,Z3570,Z161,Z161⟩,⟨Z1000,Z4082,Z1000,Z1000⟩,(R (R Z1661 u41 41) u49 49),Z2691⟩,⟨⟨Z450,Z3859,Z450,Z450⟩,⟨Z1193,Z4146,Z1193,Z1193⟩,Z1884,Z2824⟩,⟨⟨Z633,Z3953,Z633,Z633⟩,Z1409,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z854,Z4017,Z854,Z854⟩,Z1534,Z2421,Z3318⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3617,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4098,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,(R Z2750 u125 125)⟩,⟨⟨Z486,Z3897,Z486,Z486⟩,⟨(R (R Z1293 u25 25) u58 58),Z4162,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1935 70),Z2850⟩,⟨⟨(R u7 Z691 7),Z3969,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,(R u44 Z2225 44),Z3178⟩,⟨⟨Z892,Z4033,Z892,Z892⟩,Z1564,(R (R Z2483 u108 108) u110 110),Z3373⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3708,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),(R Z4114 u45 45),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,Z2781⟩,⟨⟨Z526,Z3919,Z526,Z526⟩,Z1365,(R u71 Z1993 71),Z2890⟩,⟨⟨(R u71 Z732 71),Z3985,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R u44 Z2241 44),Z3246⟩,⟨⟨Z926,Z4050,Z926,Z926⟩,Z1586,(R (R Z2588 u113 113) u122 122),Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
